"""pytest suite for verifier A.   python -m pytest -q tests"""

import json
import os
import random
import sys
from fractions import Fraction

import pytest

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.join(HERE, os.pardir)
for p in (ROOT, os.path.join(ROOT, "controls"), os.path.join(ROOT, "bench")):
    sys.path.insert(0, p)

import verify  # noqa: E402
import bruteforce  # noqa: E402
import gen  # noqa: E402
import run_controls  # noqa: E402
import stress  # noqa: E402


def adj_of(n, E):
    a = [set() for _ in range(n)]
    for u, v in E:
        a[u].add(v)
        a[v].add(u)
    return a


def test_controls():
    ok, rows = run_controls.run_all(verbose=False)
    assert ok, [r for r in rows if r[6] != "PASS"]


def test_kuratowski_kinds():
    for fn, kind in (("k5.json", "K5"), ("k33.json", "K3,3"), ("k5_subdivided.json", "K5")):
        with open(os.path.join(ROOT, "controls", fn), "rb") as fh:
            v = verify.verify(fh.read())
        assert v["planarity_certificate"]["type"] == "kuratowski"
        assert v["planarity_certificate"]["kind"] == kind


def test_stress_bruteforce():
    rng = random.Random(4242)
    for i in range(300):
        d, why = stress.one(rng, 18)
        assert d is None, (why, gen.dumps(d))
        if i % 10 == 0:
            d, why = stress.nonplanar_one(rng, 18)
            assert d is None, (why, gen.dumps(d))


def test_dp_any_elimination_order():
    """Bucket elimination is exact for every order, not just min-fill."""
    rng = random.Random(7)
    for _ in range(60):
        n = rng.randint(1, 14)
        E = gen.random_planar(n, rng, 0.9)
        A = adj_of(n, E)
        w = gen.rand_weights(n, rng)
        order = list(range(n))
        rng.shuffle(order)
        B, S, col = verify.max_bipartite_dp(n, A, w, order)
        assert verify.is_proper(A, S, col)
        assert B == bruteforce.max_bipartite(n, E, w) == sum(w[v] for v in S)


def test_dp_and_bb_agree_mid_size():
    rng = random.Random(99)
    for _ in range(6):
        n = rng.randint(25, 40)
        E = gen.random_triangulation(n, rng, flips=30 * n)
        A = adj_of(n, E)
        w = gen.rand_weights(n, rng, rng.choice(["unit", "mixed", "big"]))
        assert verify.max_bipartite_dp(n, A, w)[0] == verify.max_bipartite_bb(n, A, w)[0]


def test_odd_cycle_from_walk():
    # figure-eight walk: triangle 0-1-2 and 4-cycle 0-3-4-5 glued at 0 (length 7)
    walk = [0, 1, 2, 0, 3, 4, 5, 0]
    assert verify.odd_cycle_from_walk(walk) == [0, 1, 2]
    walk = [0, 3, 4, 5, 0, 1, 2, 0]
    assert verify.odd_cycle_from_walk(walk) == [0, 1, 2]


def test_min_odd_cycle_prefers_light_long_cycle():
    # triangle 0,1,2 heavy; C5 0,3,4,5,6 light, sharing vertex 0
    E = [(0, 1), (1, 2), (2, 0), (0, 3), (3, 4), (4, 5), (5, 6), (6, 0)]
    X = [Fraction(1, 10), Fraction(1), Fraction(1)] + [Fraction(1, 10)] * 4
    w, cyc = verify.min_odd_cycle(7, adj_of(7, E), X)
    assert w == Fraction(1, 2) and sorted(cyc) == [0, 3, 4, 5, 6]


def test_broken_dp_is_caught(monkeypatch):
    """A DP that ignores edge conflicts must yield ERROR, never a verdict."""
    orig = verify.max_bipartite_dp

    def broken(n, adj, W, order=None):
        return sum(W), list(range(n)), {v: 0 for v in range(n)}

    monkeypatch.setattr(verify, "max_bipartite_dp", broken)
    with open(os.path.join(ROOT, "controls", "k4_gw_third.json"), "rb") as fh:
        raw = fh.read()
    with pytest.raises(verify.VerifierError):
        verify.verify(raw)
    monkeypatch.setattr(verify, "max_bipartite_dp", orig)


def test_disagreement_is_caught(monkeypatch):
    def low_bb(n, adj, W):
        return 0, [], 1

    monkeypatch.setattr(verify, "max_bipartite_bb", low_bb)
    with open(os.path.join(ROOT, "controls", "c5_unit.json"), "rb") as fh:
        raw = fh.read()
    with pytest.raises(verify.VerifierError):
        verify.verify(raw)


def test_cli_one_json_line(tmp_path):
    import subprocess
    p = tmp_path / "w.json"
    p.write_text(json.dumps(gen.witness(3, [(0, 1), (1, 2), (2, 0)], [1, 1, 1],
                                        [Fraction(1, 3)] * 3)))
    out = subprocess.run([sys.executable, os.path.join(ROOT, "verify.py"), str(p)],
                         capture_output=True, text=True)
    lines = out.stdout.strip().splitlines()
    assert len(lines) == 1 and json.loads(lines[0])["status"] == "NOT_VIOLATED"
