"""Run stored expectations through the public CLI. No third-party packages."""
import hashlib
import json
import subprocess
import sys
from fractions import Fraction
from itertools import combinations
from pathlib import Path

HERE = Path(__file__).resolve().parent
EXPECTED = json.loads((HERE / "expected.json").read_text())


def run(path):
    result = subprocess.run([sys.executable, str(HERE.parent / "verify.py"), str(path)],
                            capture_output=True, text=True, check=True)
    return json.loads(result.stdout)


def check(name):
    path = HERE / (name + ".json")
    g = json.loads(path.read_bytes())
    out = run(path)
    for field, value in EXPECTED[name].items():
        assert out[field] == value, (name, field, value, out[field])
    assert out["sha256"] == hashlib.sha256(path.read_bytes()).hexdigest()
    assert Fraction(out["margin"]) == Fraction(out["lhs"]) - Fraction(out["rhs"])
    selected = out["maximising_set"]
    left, right = map(set, out["colour_classes"])
    assert left.isdisjoint(right) and sorted(left | right) == sorted(selected)
    assert sum(int(g["weights"][v]) for v in selected) == out["max_bipartite"]
    edges = {tuple(sorted(e)) for e in g["edges"]}
    assert all(not ({a,b} <= left or {a,b} <= right) for a,b in edges)
    cert = out["planarity_certificate"]
    if out["planar"]:
        faces = cert["faces_by_boundary_walk"]
        darts = [(a, f[(i+1)%len(f)]) for f in faces if len(f)>1 for i,a in enumerate(f)]
        assert sorted(darts) == sorted(list(edges) + [(b,a) for a,b in edges])
        # Independently assemble each component and check sphere characteristic.
        parts = [{v} for v in range(g["n"])]
        for a,b in edges:
            joined = [p for p in parts if a in p or b in p]
            parts = [p for p in parts if p not in joined] + [set.union(*joined)]
        for p in parts:
            assert len(p)-sum(a in p for a,b in edges)+sum(set(f)<=p for f in faces) == 2
    else:
        paths = cert["paths"]
        ends = {p[i] for p in paths for i in (0,-1)}
        inner = [v for p in paths for v in p[1:-1]]
        assert len(inner) == len(set(inner)) and ends.isdisjoint(inner)
        assert all(tuple(sorted(e)) in edges for p in paths for e in zip(p,p[1:]))
        pairs = {tuple(sorted((p[0],p[-1]))) for p in paths}
        if cert["subdivision"] == "K5":
            assert len(ends)==5 and pairs == set(combinations(sorted(ends),2))
        else:
            assert cert["subdivision"] == "K3,3" and len(ends)==6
            assert any(pairs == {tuple(sorted((a,b))) for a in s for b in ends-set(s)}
                       for s in combinations(ends,3))
    return out


if __name__ == "__main__":
    for name in EXPECTED:
        out = check(name)
        print(name, out["status"], out["max_bipartite"], out["tau"], out["lp_value"], out["gap"])
