"""Pick negative controls for dev/NegControls.lean (mirror of chkG, as frontier.py).
Usage (from lean/): python -I gen/negctl.py ../witness/G29.json gen/cycles.json"""
import json, re, sys
sys.setrecursionlimit(10000)
d = json.load(open(sys.argv[1], encoding="utf-8")); n = d["n"]; E = d["edges"]
cl = json.load(open(sys.argv[2])); masks = [sum(1 << v for v in c) for c in cl]
adj = [0] * n
for u, v in E: adj[u] |= 1 << v; adj[v] |= 1 << u
popc = lambda m: bin(m).count("1"); single = lambda r: r & (r - 1) == 0; pair = lambda r: single(r & (r - 1))
cnt = [0]
def chk(D, fuel, cs, inM, und):
    cnt[0] += 1
    if fuel == 0: return False
    tot = inM | und; ins = [c for c in cs if c & tot == c]
    if any(c & inM == c for c in ins): return True
    s1 = [c for c in ins if single(c & und)]; s2 = [c for c in ins if pair(c & und)]
    k = 0; used = 0
    for c in s1 + s2 + ins:
        if c & und & used == 0: used |= c & und; k += 1
    if popc(tot) <= D + k: return True
    pk = s1[0] if s1 else s2[0] if s2 else ins[0] if ins else None
    if pk is None: return False
    r = pk & und; best = 0; v = 0
    for i in range(n):
        if (r >> i) & 1 and best <= popc(adj[i] & tot): best = popc(adj[i] & tot) + 1; v = i
    b = 1 << v
    return chk(D, fuel - 1, ins, inM | b, und ^ b) and chk(D, fuel - 1, ins, inM, und ^ b)
cnt[0] = 0; r = chk(13, 30, masks, 0, (1 << n) - 1); print("root D=13:", r, "nodes until failure", cnt[0])
chunks = re.findall(r"chkG \[\] 29 14 adjMasks (\d+) cycleMasks (\d+) (\d+) = true", open("GwFvs/Chunk0.lean", encoding="utf-8").read())
f, a, b = map(int, chunks[0])
cnt[0] = 0; print("chunk_0 ok:", chk(14, f, masks, a, b), "nodes", cnt[0])
for i in range(len(masks)):
    cnt[0] = 0
    if not chk(14, f, masks[:i] + masks[i + 1:], a, b):
        print("dropping cycle index", i, cl[i], "-> false after", cnt[0], "nodes"); break
