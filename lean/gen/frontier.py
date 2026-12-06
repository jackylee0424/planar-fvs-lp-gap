"""Run the exact mirror of `GwFvs.chk` (as bb3.py), record the search tree, and cut it into
subtrees of at most S nodes (subtrees of < 100 nodes stay in the top part). Writes frontier.json: a list of [inM, und, fuel, size] for the
subtree roots (in left-to-right order) and reports the number of top nodes above them.
Usage: python -I frontier.py G.json cycles.json S out.json"""
import json, sys
sys.setrecursionlimit(10000)
d = json.load(open(sys.argv[1], encoding="utf-8"))
n = d["n"]; E = [tuple(e) for e in d["edges"]]; D = 14
cl = json.load(open(sys.argv[2])); S = int(sys.argv[3])
adj = [0] * n
for u, v in E: adj[u] |= 1 << v; adj[v] |= 1 << u
masks = [sum(1 << v for v in c) for c in cl]
popc = lambda m: bin(m).count("1")
single = lambda r: r & (r - 1) == 0
pair = lambda r: single(r & (r - 1))
def chk(fuel, cs, inM, und):
    """returns (ok, tree) with tree = (inM, und, fuel, size, children)"""
    if fuel == 0: return False, (inM, und, fuel, 1, [])
    tot = inM | und
    ins = [c for c in cs if c & tot == c]
    if any(c & inM == c for c in ins): return True, (inM, und, fuel, 1, [])
    s1 = [c for c in ins if single(c & und)]; s2 = [c for c in ins if pair(c & und)]
    k = 0; used = 0
    for c in s1 + s2 + ins:
        if c & und & used == 0: used |= c & und; k += 1
    if popc(tot) <= D + k: return True, (inM, und, fuel, 1, [])
    pk = s1[0] if s1 else s2[0] if s2 else ins[0] if ins else None
    if pk is None: return False, (inM, und, fuel, 1, [])
    r = pk & und; best = 0; v = 0
    for i in range(n):
        if (r >> i) & 1 and best <= popc(adj[i] & tot):
            best = popc(adj[i] & tot) + 1; v = i
    b = 1 << v
    a, ta = chk(fuel - 1, ins, inM | b, und ^ b)
    if not a: return False, (inM, und, fuel, 1 + ta[3], [ta])
    c2, tb = chk(fuel - 1, ins, inM, und ^ b)
    return c2, (inM, und, fuel, 1 + ta[3] + tb[3], [ta, tb])
ok, T = chk(n + 1, masks, 0, (1 << n) - 1)
print("ok", ok, "nodes", T[3])
MIN = 100  # smaller subtrees stay in the top part
front = []; top = 0
def cut(t):
    global top
    if t[3] < MIN: top += t[3]; return
    if t[3] <= S: front.append([t[0], t[1], t[2], t[3]]); return
    top += 1
    for c in t[4]: cut(c)
cut(T)
print("frontier", len(front), "top nodes", top, "max size", max(f[3] for f in front))
json.dump(front, open(sys.argv[4], "w"))
