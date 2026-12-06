"""Add, for every failing leaf of bb3, a shortest cycle of G[tot]; iterate. Usage: grow_cycles.py G.json cycles.json"""
import json, sys, subprocess
from collections import deque
d = json.load(open(sys.argv[1], encoding="utf-8")); n = d["n"]
adj = [set() for _ in range(n)]
for u, v in d["edges"]: adj[u].add(v); adj[v].add(u)
def shortest_cycle(S):
    best = None
    for s in sorted(S):
        dist = {s: 0}; par = {s: None}; q = deque([s])
        while q:
            x = q.popleft()
            for y in sorted(adj[x] & S):
                if y not in dist: dist[y] = dist[x] + 1; par[y] = x; q.append(y)
                elif par[x] != y:
                    px = [x]; py = [y]
                    while par[px[-1]] is not None: px.append(par[px[-1]])
                    while par[py[-1]] is not None: py.append(par[py[-1]])
                    if set(px[:-1]) & set(py[:-1]): continue
                    c = px[::-1] + py[:-1]
                    if best is None or len(c) < len(best): best = c
    return best
import os; here = os.path.dirname(os.path.abspath(__file__))
cl = json.load(open(sys.argv[2]))
for it in range(40):
    out = subprocess.run([sys.executable, "-I", here + "/bb3.py", sys.argv[1], sys.argv[2], "all"], capture_output=True, text=True).stdout
    print(it, len(cl), out.strip(), flush=True)
    fails = json.load(open("fails.json"))
    if not fails: break
    have = {frozenset(c) for c in cl}
    for t in fails:
        m = int(t, 16); S = {i for i in range(n) if m >> i & 1}
        c = shortest_cycle(S)
        assert c and all(c[i-1] in adj[c[i]] for i in range(len(c))) and len(set(c)) == len(c)
        if frozenset(c) not in have: have.add(frozenset(c)); cl.append(c)
    json.dump(cl, open(sys.argv[2], "w"))
