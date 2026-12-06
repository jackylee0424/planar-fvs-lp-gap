"""Pick parameters for dev/NegControls.lean: a Python mirror of `run` (GwBip/Elim.lean) on the
data in GwBip/Data.lean, re-run on corrupted certificates.
Usage (from bip/lean): python -I gen/negctl.py"""
import itertools
import re

src = open("GwBip/Data.lean", encoding="utf-8").read()


def lst(name):
    m = re.search(r"def " + name + r" : List [^:]*?:=\s*\[(.*?)\]\n\n", src, re.S)
    return m.group(1)


wts = [int(t) for t in lst("wts").replace("\n", " ").split(",")]
edges = [tuple(map(int, p)) for p in re.findall(r"\((\d+), (\d+)\)", lst("edges"))]
cert = [(int(v), [int(t) for t in sc.split(",") if t.strip()],
         [int(t) for t in nb.split(",") if t.strip()], int(T))
        for v, sc, nb, T in re.findall(r"⟨(\d+), \[([\d, ]*)\], \[([\d, ]*)\], (\d+)⟩", src)]
colL = [int(t) for t in lst("colL").replace("\n", " ").split(",")]
assert len(wts) == 88 and len(edges) == 210 and len(cert) == 88 and len(colL) == 88
look = lambda T, i: (T >> (12 * i)) & 4095


def enc(a, sc):
    r = 0
    for s in reversed(sc):
        r = r * 3 + a.get(s, 0)
    return r


def adj(v, q, E):
    return (v, q) in E or (q, v) in E


def run(W, E, B, cert):
    F = []
    for (v, sc, nb, T) in cert:
        Fv = [f for f in F if v in f[0]]
        if not all(set(f[0]) <= set([v] + sc) for f in Fv): return False, ("scope", v)
        if not set(nb) <= set(sc): return False, ("nb", v)
        if not all(adj(v, q, E) for q in nb): return False, ("adj", v)
        for digs in itertools.product(range(3), repeat=len(sc)):
            a = dict(zip(sc, digs))
            best = 0
            for x in range(3):
                if x and any(a[q] == x for q in nb): continue
                b = dict(a); b[v] = x
                best = max(best, (W[v] if x else 0) + sum(look(f[1], enc(b, f[0])) for f in Fv))
            if best > look(T, enc(a, sc)): return False, ("table", v)
        F = [f for f in F if v not in f[0]] + [(sc, T)]
    tot = sum(look(f[1], 0) for f in F)
    return (tot <= B and all(not f[0] for f in F)), ("final", tot)


print("honest, B = 2155:", run(wts, set(edges), 2155, cert))
print("B = 2154:", run(wts, set(edges), 2154, cert))
# corrupt one table entry: the last step with a nonempty scope, its largest entry minus 1
for k in range(len(cert) - 1, -1, -1):
    v, sc, nb, T = cert[k]
    if sc:
        vals = [look(T, i) for i in range(3 ** len(sc))]
        j = max(range(len(vals)), key=lambda i: vals[i])
        T2 = T - (1 << (12 * j))
        c2 = cert[:k] + [(v, sc, nb, T2)] + cert[k + 1:]
        print(f"table k={k} entry {j} ({vals[j]} -> {vals[j]-1}): new tab {T2}:", run(wts, set(edges), 2155, c2))
        break
# drop one constraint from nb
for k, (v, sc, nb, T) in enumerate(cert):
    if nb:
        c2 = cert[:k] + [(v, sc, nb[1:], T)] + cert[k + 1:]
        r = run(wts, set(edges), 2155, c2)
        if not r[0]:
            print(f"drop nb[0]={nb[0]} at k={k} (v={v}):", r); break
# raise the weight of one vertex in the optimal set S (a light one)
for v in range(88):
    if colL[v] and wts[v] < 88:
        W2 = wts[:]; W2[v] += 1
        print(f"weight of {v}: {wts[v]} -> {W2[v]}:", run(W2, set(edges), 2155, cert)); break
# colouring: flip the colour of the first vertex of S that has a neighbour in S
for v in range(88):
    if colL[v] and any(colL[q] for q in range(88) if adj(v, q, set(edges))):
        print("flip colour of vertex", v, colL[v], "->", 3 - colL[v]); break
