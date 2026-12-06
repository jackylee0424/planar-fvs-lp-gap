"""Write GwBip/Data.lean from the witness JSON plus certificate data (all certificate data is
untrusted: the Lean kernel re-checks it).

Usage (from bip/lean; standard library only):
  python -I gen/gen_data.py ../witness/cand-002-n88.json gen/drawing.json > GwBip/Data.lean

Certificates:
* `cert` (B(w) <= 2155): variable elimination for the CSP "state 0 = not in S, 1 / 2 = in S
  with colour 1 / 2; no edge with both ends in S and the same colour; maximise w(S)". Greedy
  min-fill order. Step for vertex v: scope sc (other vertices of the alive factors containing v
  plus the not yet eliminated neighbours of v), constraint list nb (neighbours of v in sc), and
  the table g(sc) = max_x [w(x) + sum of the combined factors], packed 12 bits per entry at index
  enc(sc, a) = sum_i a(sc[i]) 3^i.
* `colL`: an optimal assignment (traceback), i.e. an OCT T = {state 0} of weight tau and a proper
  2-colouring of the rest.
* `potT` (LP feasibility of x = light/3): for each source s, min(3, d_s(v, b)) packed 2 bits per
  entry at index 2 v + b, where d_s(v, b) is the least number of light vertices (with
  multiplicity, start excluded) on a walk from s to v of parity b. Lean checks d(s,0) = 0,
  d(s,1) >= 3 and the edge inequalities.
"""
import hashlib
import itertools
import json
import sys
from fractions import Fraction

sys.stdout.reconfigure(encoding="utf-8", newline="\n")
path = sys.argv[1]
raw = open(path, "rb").read()
sha = hashlib.sha256(raw).hexdigest()
d = json.loads(raw.decode("utf-8"))
n = d["n"]
E = [tuple(e) for e in d["edges"]]
w = [int(t) for t in d["weights"]]
x = [Fraction(t) for t in d["lp_point"]]
assert all(t in (Fraction(0), Fraction(1, 3)) for t in x)
light = [1 if t == Fraction(1, 3) else 0 for t in x]
nbr = [set() for _ in range(n)]
for u, v in E:
    assert u != v and v not in nbr[u]
    nbr[u].add(v); nbr[v].add(u)


def order_minfill():
    adj = [set(s) for s in nbr]
    alive = set(range(n))
    order = []
    while alive:
        best = None
        for v in sorted(alive):
            nb = adj[v] & alive
            fill = sum(1 for a, b in itertools.combinations(sorted(nb), 2) if b not in adj[a])
            key = (fill, len(nb), v)
            if best is None or key < best[0]:
                best = (key, v)
        v = best[1]
        nb = adj[v] & alive
        for a, b in itertools.combinations(nb, 2):
            adj[a].add(b); adj[b].add(a)
        alive.remove(v)
        order.append(v)
    return order


def enc(sc, a):
    r = 0
    for s in reversed(sc):
        r = r * 3 + a[s]
    return r


def best_x(v, Fv, nb, a):
    best, arg = -1, None
    for xv in range(3):
        if xv != 0 and any(a[q] == xv for q in nb):
            continue
        a[v] = xv
        val = (w[v] if xv else 0) + sum(f[1][enc(f[0], a)] for f in Fv)
        if val > best:
            best, arg = val, xv
    del a[v]
    return best, arg


order = order_minfill()
alive = []
steps = []
done = set()
for v in order:
    Fv = [f for f in alive if v in f[0]]
    rest = [f for f in alive if v not in f[0]]
    sc = set()
    for f in Fv:
        sc |= set(f[0])
    sc |= (nbr[v] - done)
    sc.discard(v)
    sc = sorted(sc)
    nb = sorted(nbr[v] & set(sc))
    tab = []
    for idx in range(3 ** len(sc)):
        a, t = {}, idx
        for s in sc:
            a[s] = t % 3; t //= 3
        tab.append(best_x(v, Fv, nb, a)[0])
    g = (sc, tab)
    alive = rest + [g]
    done.add(v)
    steps.append((v, sc, nb, tab, Fv))
assert all(len(f[0]) == 0 for f in alive)
B = sum(f[1][0] for f in alive)
tau = sum(w) - B
# traceback
a = {}
for v, sc, nb, tab, Fv in reversed(steps):
    _, a[v] = best_x(v, Fv, nb, dict(a))
S = [v for v in range(n) if a[v]]
assert sum(w[v] for v in S) == B
for u, v in E:
    assert not (a[u] and a[u] == a[v])
print(f"B = {B}, tau = {tau}, max scope {max(len(s[1]) for s in steps)}, "
      f"entries {sum(len(s[3]) for s in steps)}", file=sys.stderr)
assert max(max(s[3]) for s in steps) < 4096


def pack(vals, bits):
    r = 0
    for i, t in enumerate(vals):
        assert 0 <= t < (1 << bits)
        r |= t << (bits * i)
    return r


# potentials: 0-1 BFS on the double cover, capped at 3
potT = []
for s in range(n):
    INF = 10 ** 9
    dist = {(v, b): INF for v in range(n) for b in range(2)}
    dist[(s, 0)] = 0
    from collections import deque
    dq = deque([(s, 0)])
    while dq:
        u, b = dq.popleft()
        du = dist[(u, b)]
        for v in nbr[u]:
            nd = du + light[v]
            if nd < dist[(v, 1 - b)]:
                dist[(v, 1 - b)] = nd
                (dq.appendleft if light[v] == 0 else dq.append)((v, 1 - b))
    assert dist[(s, 1)] >= 3, (s, dist[(s, 1)])
    vals = [min(3, dist[(v, b)]) for v in range(n) for b in range(2)]
    potT.append(pack(vals, 2))

P = json.load(open(sys.argv[2]))
assert len(P) == n


def wrap(items, per, ind="   "):
    lines = []
    for i in range(0, len(items), per):
        lines.append(", ".join(items[i:i + per]))
    return (",\n" + ind).join(lines)


out = []
out.append(f"""import GwBip.Elim

/-!
# Data for the gw-bip witness (generated by `gen/gen_data.py`; do not edit by hand)

Witness: `bip/witness/cand-002-n88.json`
(sha256 {sha}).
`edges`, `wts` and `lightL` are copied from that file (`gen/check_data.py` re-checks them):
`lightL v = 3 x_v` (`x_v ∈ {{0, 1/3}}`). The rest is certificate data, re-checked by the kernel:
`posList` (integer straight-line plane drawing), `potT` (double-cover potentials for the LP
feasibility of `x`), `cert` (variable elimination tables for `B(w) ≤ {B}`) and `colL` (an OCT of
weight {tau} with a proper 2-colouring of its complement).
-/

namespace GwBip.W

/-- The {len(E)} edges of the witness graph (vertices `0, …, {n - 1}`), in the order of the JSON
file. -/
def edges : List (Nat × Nat) :=
  [""" + wrap([f"({u}, {v})" for u, v in E], 10) + "]\n")
out.append(f"/-- The vertex weights `w_0, …, w_{n - 1}` (total {sum(w)}). -/")
out.append("def wts : List Nat :=\n  [" + wrap([str(t) for t in w], 20) + "]\n")
out.append("/-- `lightL v = 3 x_v`: 1 on the vertices with `x_v = 1/3`, 0 on those with `x_v = 0`. -/")
out.append("def lightL : List Nat :=\n  [" + wrap([str(t) for t in light], 30) + "]\n")
out.append("/-- Integer coordinates of a straight-line plane drawing. -/")
out.append("def posList : List (Int × Int) :=\n  [" + wrap([f"({p}, {q})" for p, q in P], 8) + "]\n")
out.append("/-- Double-cover potentials, one packed number per source vertex. -/")
out.append("def potT : List Nat :=\n  [" + wrap([str(t) for t in potT], 1) + "]\n")
out.append(f"/-- The variable-elimination certificate ({len(steps)} steps). -/")
items = []
for v, sc, nb, tab, Fv in steps:
    items.append(f"⟨{v}, {json.dumps(sc)}, {json.dumps(nb)}, {pack(tab, 12)}⟩")
out.append("def cert : List Step :=\n  [" + wrap(items, 1) + "]\n")
out.append(f"/-- An optimal assignment: state 0 = in the OCT (weight {tau}), 1 / 2 = colour. -/")
out.append("def colL : List Nat :=\n  [" + wrap([str(a[v]) for v in range(n)], 30) + "]\n")
out.append("end GwBip.W")
print("\n".join(out))
