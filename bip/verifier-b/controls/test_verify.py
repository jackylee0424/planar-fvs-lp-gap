import json
from fractions import Fraction

import pytest

from run_controls import EXPECTED, HERE, check, run


@pytest.mark.parametrize("name", EXPECTED)
def test_control(name):
    check(name)


@pytest.mark.parametrize("patch", [
    {"edges": [[0,0]]}, {"edges": [[1,0],[0,1]]}, {"edges": [[0,5]]},
    {"edges": [[False,1]]}, {"weights": [1]*5}, {"lp_point": ["1/0"]*5},
    {"lp_point": [0.2]*5}, {"lp_point": ["-1"]*5}, {"typo": None}
])
def test_invalid(tmp_path, patch):
    g = json.loads((HERE / "c5.json").read_bytes())
    path = tmp_path / "input.json"
    path.write_text(json.dumps(g | patch))
    out = run(path)
    assert out["status"] == "INVALID"
    if patch.get("edges") in ([[0,0]], [[1,0],[0,1]]):
        assert out["simple"] is False


def test_tiny_deficit_with_zero_arcs(tmp_path):
    d = 10**80+1
    x = Fraction(d-1,d)
    g = json.loads((HERE / "c5.json").read_bytes())
    path = tmp_path / "input.json"
    path.write_text(json.dumps(g | {"lp_point": [str(x)] + ["0"]*4}))
    out = run(path)
    assert out["status"] == "INVALID" and out["min_odd_cycle"] == str(x)


def test_wide_bag_fallback(tmp_path):
    # Complete graph K12 has elimination width 11. Every pair is bipartite
    # and every triple contains a triangle, so take the two largest weights.
    g = json.loads((HERE / "k5.json").read_bytes())
    g.update(n=12, edges=[[u,v] for u in range(12) for v in range(u)],
             weights=list(map(str,range(12))), lp_point=["1/3"]*12)
    path = tmp_path / "wide.json"
    path.write_text(json.dumps(g))
    out = run(path)
    assert out["status"] == "INVALID" and out["max_bipartite"] == 21
