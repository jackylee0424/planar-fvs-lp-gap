"""Integer straight-line plane drawing of the gw-bip witness for the Lean certificate (`posList`).
de Fraysseix-Pach-Pollack grid drawing from networkx (exact integers), then scaled and
jittered until the exact conditions checked in Lean hold:
  gen: for every edge uv and vertex w != u, v: orient(P u, P v, P w) != 0;
  sep: for every two disjoint edges uv, xy: one lies strictly on one side of the other's line;
  injective.
Usage (needs networkx; from bip/lean): python -I gen/gen_drawing.py ../witness/cand-002-n88.json gen/drawing.json"""
import json, random, sys
import networkx as nx
d = json.load(open(sys.argv[1], encoding="utf-8"))
n = d["n"]; E = [tuple(e) for e in d["edges"]]
G = nx.Graph(); G.add_nodes_from(range(n)); G.add_edges_from(E)
ok, emb = nx.check_planarity(G)
assert ok
pos0 = nx.combinatorial_embedding_to_pos(emb)
def orient(a, b, c): return (b[0]-a[0])*(c[1]-a[1]) - (b[1]-a[1])*(c[0]-a[0])
def good(P):
    if len(set(P)) != n: return False
    for u, v in E:
        for w in range(n):
            if w != u and w != v and orient(P[u], P[v], P[w]) == 0: return False
    for (u, v) in E:
        for (x, y) in E:
            if len({u, v, x, y}) < 4: continue
            a, b = orient(P[u], P[v], P[x]), orient(P[u], P[v], P[y])
            c, e = orient(P[x], P[y], P[u]), orient(P[x], P[y], P[v])
            if not ((a > 0 and b > 0) or (a < 0 and b < 0) or (c > 0 and e > 0) or (c < 0 and e < 0)):
                return False
    return True
rng = random.Random(88)
P0 = [tuple(pos0[i]) for i in range(n)]
print("FPP grid ok as is:", good(P0))
for K in [1, 2, 4, 8, 16, 32]:
    for t in range(200):
        J = K // 4
        P = [(K * x + rng.randint(-J, J), K * y + rng.randint(-J, J)) for x, y in P0] if J else P0
        if good(P):
            json.dump([list(p) for p in P], open(sys.argv[2], "w"))
            print("scale", K, "try", t, "max coord", max(max(abs(a), abs(b)) for a, b in P))
            sys.exit(0)
sys.exit("no drawing found")
