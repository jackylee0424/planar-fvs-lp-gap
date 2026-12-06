#!/usr/bin/env python3
"""Write the control witnesses and expected.json.

Expected values come from closed forms (stated per control) or from
bruteforce.py, never from verify.py.

    python make_controls.py
"""

import json
import os
import random
import sys
from fractions import Fraction as F

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import bruteforce  # noqa: E402

CLAIM = "gw-bip-violation"


def fs(x):
    x = F(x)
    return str(x.numerator) if x.denominator == 1 else "%d/%d" % (x.numerator, x.denominator)


def wit(n, edges, w, x, note=None):
    d = {"claim": CLAIM, "n": n, "edges": [list(e) for e in edges],
         "weights": [str(t) for t in w], "lp_point": [fs(t) for t in x]}
    if note:
        d["note"] = note
    return d


def cycle(n, off=0):
    return [(off + i, off + (i + 1) % n) for i in range(n)]


def complete(n):
    return [(i, j) for i in range(n) for j in range(i + 1, n)]


K4 = complete(4)
CONTROLS = {}


def add(name, d, expected, args=(), raw=None, brute=True):
    """expected: dict of verdict fields; with brute=True the brute-force
    summary fields are added (and must agree with any closed form given)."""
    exp = dict(expected)
    if brute and raw is None:
        b = bruteforce.summary(d)
        for k, v in b.items():
            if k in exp and exp[k] != v:
                raise SystemExit("closed form and brute force disagree on %s/%s: %r vs %r"
                                 % (name, k, exp[k], v))
            exp[k] = v
    fn = name + ".json"
    with open(os.path.join(HERE, fn), "w", encoding="utf-8", newline="\n") as fh:
        fh.write(raw if raw is not None else json.dumps(d))
    CONTROLS[name] = {"file": fn, "args": list(args), "expected": exp}


def main():
    # --- SPEC: K4 (GW's 3/2 example).  Closed form: odd cycles of K4 are its
    # 4 triangles; B = 2 (3 vertices contain a triangle), tau = 2; x = 1/3 is
    # feasible, lp = 4/3 (= tau*, since summing the 4 triangle constraints
    # gives 3 x(V) >= 4); gap = 3/2, not > 3/2.
    k4 = wit(4, K4, [1] * 4, [F(1, 3)] * 4, "K4, GW example, gap exactly 3/2")
    add("k4_gw_third", k4, {"status": "NOT_VIOLATED", "planar": True, "simple": True,
                            "total": "4", "max_bipartite": "2", "tau": "2",
                            "lp_value": "4/3", "gap": "3/2", "lp_feasible": True,
                            "min_odd_cycle_weight": "1"})
    # positive control of the VIOLATED branch: same witness, threshold 4/3
    add("k4_gw_threshold_4_3", k4, {"status": "VIOLATED", "gap": "3/2",
                                     "threshold": "4/3"}, args=["--test-threshold", "4/3"])
    # K4 with weights 2,1,1,1 and x on the triangle cover {1,2,3}=1/2, x0=1/2:
    # closed form: tau = 2 (delete two of 1,2,3: every triangle has two of
    # them), lp = (2+1+1+1)/2 = 5/2, gap 4/5.
    add("k4_weighted_half", wit(4, K4, [2, 1, 1, 1], [F(1, 2)] * 4),
        {"status": "NOT_VIOLATED", "tau": "2", "lp_value": "5/2", "gap": "4/5"})
    # --- SPEC: C5 unit, x = 1/5: tau = 1, lp = 1, gap = 1.
    add("c5_unit", wit(5, cycle(5), [1] * 5, [F(1, 5)] * 5),
        {"status": "NOT_VIOLATED", "total": "5", "max_bipartite": "4", "tau": "1",
         "lp_value": "1", "gap": "1", "lp_feasible": True, "min_odd_cycle_weight": "1"})
    # C5 weights 1,1,1,1,100 with x = 1/4 off the heavy vertex: tau = 1, lp = 1.
    add("c5_heavy", wit(5, cycle(5), [1, 1, 1, 1, 100], [F(1, 4)] * 4 + [0]),
        {"status": "NOT_VIOLATED", "tau": "1", "lp_value": "1", "gap": "1",
         "min_odd_cycle_weight": "1"})
    # --- SPEC: bipartite graphs: tau = 0.
    q3 = [(a, b) for a in range(8) for b in range(a + 1, 8) if bin(a ^ b).count("1") == 1]
    add("cube_q3_x0", wit(8, q3, [3, 1, 4, 1, 5, 9, 2, 6], [0] * 8),
        {"status": "NOT_VIOLATED", "total": "31", "max_bipartite": "31", "tau": "0",
         "lp_value": "0", "gap": None, "lp_feasible": True, "min_odd_cycle_weight": None})
    grid = [(i * 4 + j, i * 4 + j + 1) for i in range(3) for j in range(3)] + \
           [(i * 4 + j, (i + 1) * 4 + j) for i in range(2) for j in range(4)]
    add("grid3x4_third", wit(12, grid, list(range(12)), [F(1, 3)] * 12),
        {"status": "NOT_VIOLATED", "tau": "0", "lp_value": "22", "gap": "0"})
    add("single_vertex", wit(1, [], [7], [0]),
        {"status": "NOT_VIOLATED", "tau": "0", "gap": None, "m": 0})
    add("all_zero_weights", wit(4, K4, [0] * 4, [F(1, 3)] * 4),
        {"status": "NOT_VIOLATED", "tau": "0", "lp_value": "0", "gap": None})
    # --- SPEC: K5 (not planar): INVALID with a Kuratowski certificate.
    add("k5", wit(5, complete(5), [1] * 5, [F(1, 3)] * 5),
        {"status": "INVALID", "planar": False, "simple": True, "max_bipartite": "2",
         "tau": "3"})
    k33 = [(a, b) for a in range(3) for b in range(3, 6)]
    add("k33", wit(6, k33, [1] * 6, [0] * 6),
        {"status": "INVALID", "planar": False, "tau": "0"})
    # K5 with every edge subdivided once (n = 15): still non-planar
    sub = []
    n5 = 5
    for i, (a, b) in enumerate(complete(5)):
        sub += [(a, n5 + i), (n5 + i, b)]
    add("k5_subdivided", wit(15, sub, [1] * 15, [F(1, 3)] * 15),
        {"status": "INVALID", "planar": False})
    # --- SPEC: infeasible x.
    add("c5_x_sixth", wit(5, cycle(5), [1] * 5, [F(1, 6)] * 5),
        {"status": "INVALID", "planar": True, "lp_feasible": False,
         "min_odd_cycle_weight": "5/6", "tau": "1", "lp_value": "5/6", "gap": "6/5"})
    add("k4_x_zero_on_one", wit(4, K4, [1] * 4, [F(1, 3)] * 3 + [0]),
        {"status": "INVALID", "lp_feasible": False, "min_odd_cycle_weight": "2/3"})
    # --- odd wheel W5 (hub 0 + C5), unit: tau = 2 (brute force); x = 1/3.
    w5 = [(0, i) for i in range(1, 6)] + cycle(5, 1)
    add("wheel5_third", wit(6, w5, [1] * 6, [F(1, 3)] * 6),
        {"status": "NOT_VIOLATED", "tau": "2", "lp_value": "2", "gap": "1"})
    # disjoint C5 + K4: tau adds (1 + 2 = 3)
    add("c5_plus_k4", wit(9, cycle(5) + [(5 + a, 5 + b) for a, b in K4], [1] * 9,
                          [F(1, 5)] * 5 + [F(1, 3)] * 4),
        {"status": "NOT_VIOLATED", "tau": "3", "lp_value": "7/3", "gap": "9/7"})
    # --- random planar graphs, n <= 18, brute force only
    sys.path.insert(0, os.path.join(HERE, os.pardir, "bench"))
    import gen
    rng = random.Random(20261205)
    for k in range(10):
        n = [8, 10, 12, 14, 16, 18, 18, 18, 17, 15][k]
        E = gen.random_triangulation(n, rng) if k % 2 else gen.random_planar(n, rng, 0.85)
        w = gen.rand_weights(n, rng, ["unit", "small", "mixed", "big"][k % 4])
        x = gen.rand_x(n, rng)
        mw, _ = bruteforce.min_odd_cycle(n, E, x)
        if mw:
            x = [t / mw for t in x]          # feasible and tight
        if k == 9:
            x = [t * F(9, 10) for t in x]    # infeasible
        add("random_planar_%d_n%d" % (k, n), wit(n, E, w, x),
            {"status": "INVALID" if k == 9 else "NOT_VIOLATED", "planar": True})
    # --- parser and hypothesis rejections (all INVALID)
    base = wit(3, cycle(3), [1, 1, 1], [F(1, 3)] * 3)
    bad = {
        "bad_float_weight": json.dumps(base).replace('"weights": ["1"', '"weights": [1.0'),
        "bad_rational_weight": json.dumps(base).replace('"weights": ["1"', '"weights": ["1/2"'),
        "bad_negative_x": json.dumps(base).replace('"lp_point": ["1/3"', '"lp_point": ["-1/3"'),
        "bad_zero_denominator": json.dumps(base).replace('"lp_point": ["1/3"', '"lp_point": ["1/0"'),
        "bad_leading_zero": json.dumps(base).replace('"weights": ["1"', '"weights": ["01"'),
        "bad_unknown_key": json.dumps(dict(base, extra=1)),
        "bad_missing_lp_point": json.dumps({k: v for k, v in base.items() if k != "lp_point"}),
        "bad_weight_count": json.dumps(dict(base, weights=["1", "1"])),
        "bad_duplicate_key": json.dumps(base)[:-1] + ', "n": 3}',
        "bad_edge_range": json.dumps(dict(base, edges=[[0, 1], [1, 3]])),
        "bad_n_bool": json.dumps(dict(base, n=True)),
        "bad_claim": json.dumps(dict(base, claim="something-else")),
        "bad_not_json": "{not json",
    }
    for name, raw in bad.items():
        add(name, None, {"status": "INVALID"}, raw=raw)
    add("bad_self_loop", dict(base, edges=[[0, 1], [1, 2], [2, 0], [1, 1]]),
        {"status": "INVALID", "simple": False}, brute=False)
    add("bad_repeated_edge", dict(base, edges=[[0, 1], [1, 2], [2, 0], [1, 0]]),
        {"status": "INVALID", "simple": False}, brute=False)
    with open(os.path.join(HERE, "expected.json"), "w", encoding="utf-8", newline="\n") as fh:
        json.dump(CONTROLS, fh, indent=1, sort_keys=True)
        fh.write("\n")
    print("wrote %d controls" % len(CONTROLS))


if __name__ == "__main__":
    main()
