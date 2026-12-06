"""Exact Python mirror of the Lean checker `GwFvs.chk` (see GwFvs/Check.lean), for node counts.
Usage (from lean/): python -I gen/bb3.py ../witness/G29.json gen/cycles.json"""
import json, sys
sys.setrecursionlimit(10000)
d = json.load(open(sys.argv[1], encoding="utf-8"))
n = d["n"]; E = [tuple(e) for e in d["edges"]]; D = 14
ALL = len(sys.argv) > 3
cl = json.load(open(sys.argv[2]))
adj = [0] * n
for u, v in E: adj[u] |= 1 << v; adj[v] |= 1 << u
masks = [sum(1 << v for v in c) for c in cl]
def popc(m): return bin(m).count("1")
def single(r): return r & (r - 1) == 0
def pair(r): return single(r & (r - 1))
st = {"nodes": 0, "work": 0, "fail": []}
def chk(fuel, cs, inM, und):
    st["nodes"] += 1
    if fuel == 0: return False
    tot = inM | und
    ins = [c for c in cs if c & tot == c]
    st["work"] += len(cs) + 4 * len(ins)
    if any(c & inM == c for c in ins): return True
    k = 0; used = 0
    for c in [c for c in ins if single(c & und)] + [c for c in ins if pair(c & und)] + ins:
        if c & und & used == 0: used |= c & und; k += 1
    if popc(tot) <= D + k: return True
    pk = next((c for c in ins if single(c & und)), None)
    if pk is None: pk = next((c for c in ins if pair(c & und)), None)
    if pk is None:
        if not ins: st["fail"].append(tot); return False
        pk = ins[0]
    r = pk & und
    best = -1; v = 0
    for i in range(n):
        if (r >> i) & 1:
            dg = popc(adj[i] & tot)
            if dg > best: best = dg; v = i
    b = 1 << v
    a = chk(fuel - 1, ins, inM | b, und ^ b)
    if not a and not ALL: return False
    c2 = chk(fuel - 1, ins, inM, und ^ b)
    return a and c2
ok = chk(n + 1, masks, 0, (1 << n) - 1)
print("ok", ok, "nodes", st["nodes"], "work", st["work"], "fails", len(st["fail"]))
json.dump([hex(t) for t in st["fail"]], open("fails.json", "w"))
