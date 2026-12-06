"""Find an induced forest of 14 vertices in G29 and list it in a leaf-removal order (every vertex
has at most one neighbour later in the list), for `ForestCert`. Usage: find_forest.py G.json"""
import json, random, sys
d = json.load(open(sys.argv[1], encoding="utf-8")); n = d["n"]
adj = [set() for _ in range(n)]
for u, v in d["edges"]: adj[u].add(v); adj[v].add(u)
def is_forest(S):
    S = set(S); par = {v: v for v in S}
    def f(x):
        while par[x] != x: par[x] = par[par[x]]; x = par[x]
        return x
    for u in S:
        for v in adj[u]:
            if v in S and u < v:
                a, b = f(u), f(v)
                if a == b: return False
                par[a] = b
    return True
rng = random.Random(1)
best = []
for t in range(200000):
    order = list(range(n)); rng.shuffle(order); S = []
    for v in order:
        if is_forest(S + [v]): S.append(v)
    if len(S) > len(best): best = S
    if len(best) >= 14: break
assert len(best) == 14 and is_forest(best)
rem = set(best); out = []
while rem:
    v = min(x for x in rem if len(adj[x] & rem) <= 1); out.append(v); rem.remove(v)
print(json.dumps(out))
