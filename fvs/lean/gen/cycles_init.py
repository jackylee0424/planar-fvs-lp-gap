"""All cycles of length <= L (canonical vertex lists), sorted by length. Usage: cycles_init.py G.json L out.json"""
import json, sys
d = json.load(open(sys.argv[1], encoding="utf-8")); n = d["n"]; L = int(sys.argv[2])
adj = [set() for _ in range(n)]
for u, v in d["edges"]: adj[u].add(v); adj[v].add(u)
cyc = set()
def dfs(path):
    s = path[0]
    if len(path) >= 3 and s in adj[path[-1]] and path[1] < path[-1]: cyc.add(tuple(path))
    if len(path) == L: return
    for y in sorted(adj[path[-1]]):
        if y > s and y not in path: dfs(path + [y])
for s in range(n): dfs([s])
json.dump([list(c) for c in sorted(cyc, key=lambda c: (len(c), c))], open(sys.argv[3], "w"))
print(len(cyc))
