#!/usr/bin/env python3
"""Independent brute force for small instances (shares no code with
verify.py).  Standard library only, exact.

    B(w)  = max over pairs of disjoint independent sets I, J of w(I) + w(J)
            (a set induces a bipartite graph iff it is the union of two
            disjoint independent sets).  Computed as max over independent I
            of w(I) + MWIS(V - I), with MWIS(mask) for all 2^n masks.
    min x-weight odd cycle: exhaustive DFS over simple cycles (each cycle
            rooted at its smallest vertex), pruned by the current best.

    python bruteforce.py witness.json    -> prints a JSON summary
"""

import json
import sys
from fractions import Fraction


def max_bipartite(n, edges, w):
    nb = [0] * n
    for a, b in edges:
        nb[a] |= 1 << b
        nb[b] |= 1 << a
    full = 1 << n
    mwis = [0] * full
    for mask in range(1, full):
        low = mask & -mask
        v = low.bit_length() - 1
        rest = mask ^ low
        take = w[v] + mwis[rest & ~nb[v]]
        mwis[mask] = take if take > mwis[rest] else mwis[rest]
    # enumerate independent sets I by extending in increasing vertex order
    best = 0
    stack = [(0, 0, 0)]  # (I, weight, next vertex)
    while stack:
        I, wi, k = stack.pop()
        val = wi + mwis[(full - 1) & ~I]
        if val > best:
            best = val
        for v in range(k, n):
            if not (nb[v] & I):
                stack.append((I | (1 << v), wi + w[v], v + 1))
    return best


def min_odd_cycle(n, edges, x):
    nbrs = [[] for _ in range(n)]
    for a, b in edges:
        nbrs[a].append(b)
        nbrs[b].append(a)
    best = [None, None]

    def dfs(s, path, onpath, wt):
        v = path[-1]
        for u in nbrs[v]:
            if u == s and len(path) >= 3 and len(path) % 2 == 1:
                if best[0] is None or wt < best[0]:
                    best[0], best[1] = wt, list(path)
            elif u > s and u not in onpath:
                nw = wt + x[u]
                if best[0] is not None and nw >= best[0]:
                    continue
                onpath.add(u)
                path.append(u)
                dfs(s, path, onpath, nw)
                path.pop()
                onpath.discard(u)

    for s in range(n):
        dfs(s, [s], {s}, x[s])
    return best[0], best[1]


def frac(s):
    if "/" in s:
        p, q = s.split("/")
        return Fraction(int(p), int(q))
    return Fraction(int(s))


def fs(x):
    return str(x.numerator) if x.denominator == 1 else "%d/%d" % (x.numerator, x.denominator)


def summary(d):
    n = d["n"]
    edges = [tuple(e) for e in d["edges"]]
    w = [int(s) for s in d["weights"]]
    x = [frac(s) for s in d["lp_point"]]
    B = max_bipartite(n, edges, w)
    tau = sum(w) - B
    mw, cyc = min_odd_cycle(n, edges, x)
    lpv = sum(wi * xi for wi, xi in zip(w, x))
    return {"total": str(sum(w)), "max_bipartite": str(B), "tau": str(tau),
            "min_odd_cycle_weight": None if mw is None else fs(mw),
            "lp_feasible": mw is None or mw >= 1, "lp_value": fs(lpv),
            "gap": None if lpv == 0 else fs(Fraction(tau) / lpv)}


if __name__ == "__main__":
    with open(sys.argv[1], encoding="utf-8") as fh:
        print(json.dumps(summary(json.load(fh)), sort_keys=True))
