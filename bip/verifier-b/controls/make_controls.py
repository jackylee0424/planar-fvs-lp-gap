"""Rebuild fixtures independently of verifier B."""
import json
import random
from fractions import Fraction
from itertools import combinations
from pathlib import Path

HERE = Path(__file__).resolve().parent


def write(path, obj):
    path.write_text(json.dumps(obj, indent=2) + "\n")


def witness(n, edges, w, x):
    return dict(claim="gw-bip-violation", n=n, edges=[list(e) for e in sorted(edges)],
                weights=list(map(str, w)), lp_point=list(map(str, x)))


def brute(g):
    n = g["n"]
    adj = [0] * n
    for a, b in g["edges"]:
        adj[a] |= 1 << b
        adj[b] |= 1 << a
    w = list(map(int, g["weights"]))
    best = 0
    for mask in range(1 << n):
        todo = mask
        sides = [0, 0]
        valid = True
        while todo and valid:
            wave = todo & -todo
            c = 0
            while wave:
                sides[c] |= wave
                todo &= ~wave
                reach = 0
                while wave:
                    bit = wave & -wave
                    reach |= adj[bit.bit_length()-1]
                    wave ^= bit
                if reach & sides[c]:
                    valid = False
                    break
                wave = reach & todo
                c ^= 1
        if valid:
            best = max(best, sum(w[v] for v in range(n) if mask >> v & 1))
    return best


def main():
    expected = {}

    def control(name, g, minimum, planar=True):
        best = brute(g)
        total = sum(map(int, g["weights"]))
        tau = total - best
        lp = sum((int(w)*Fraction(x) for w, x in zip(g["weights"], g["lp_point"])), Fraction())
        feasible = minimum is None or Fraction(minimum) >= 1
        expected[name] = dict(n=g["n"], m=len(g["edges"]), simple=True, planar=planar,
                              total=total, max_bipartite=best, tau=tau, lp_value=str(lp),
                              gap=str(tau/lp) if lp else None, min_odd_cycle=minimum,
                              lp_feasible=feasible, status="NOT_VIOLATED" if planar and feasible else "INVALID")
        write(HERE / (name + ".json"), g)

    tetra = list(combinations(range(4), 2))
    edges = tetra + [(v, i) for i, pair in enumerate(tetra, 4) for v in pair]
    control("gw_triangles", witness(10, edges, [1]*10, ["1/2"]*4+[0]*6), "1")
    cycle = [(i, (i+1)%5) for i in range(5)]
    control("c5", witness(5, cycle, [1]*5, ["1/5"]*5), "1")
    control("infeasible", witness(5, cycle, [1]*5, ["1/5"]*4+["1/6"]), "29/30")
    control("bipartite", witness(7, [(0,1),(1,2),(2,3),(3,0),(3,4),(5,6)], [2]*7, [0]*7), None)
    control("k5", witness(5, combinations(range(5),2), [1]*5, ["1/3"]*5), "1", False)
    # A subdivided K3,3 with a pendant edge and an isolated vertex.
    edges = [(u,v) for u in range(3) for v in range(3,6) if (u,v)!=(0,3)]
    control("kuratowski", witness(10, edges+[(0,6),(6,7),(7,3),(3,8)], range(10), [0]*10), None, False)
    for n in [10, 14, 18]:
        rng = random.Random(900+n)
        faces = [(0,1,2)]
        edges = set(combinations(range(3),2))
        for u in range(3,n):
            tri = faces.pop(rng.randrange(len(faces)))
            edges.update((v,u) for v in tri)
            faces.extend((a,b,u) for a,b in combinations(tri,2))
        # Keep the seed triangle, so uniform thirds attain minimum exactly 1.
        edges = {e for e in sorted(edges) if max(e)<3 or rng.randrange(5)}
        control("random"+str(n), witness(n, edges, [rng.randrange(12) for _ in range(n)], ["1/3"]*n), "1")
    write(HERE / "expected.json", expected)


if __name__ == "__main__":
    main()
