#!/usr/bin/env python3
"""Stand-alone exact check of the BIP witnesses (Python 3.8+, standard library only).

    python check.py                     # self-test, then checks the three files in witness/
    python check.py path/to/W.json      # any witness file(s) in the same format
    python check.py --no-self-test ...  # skip the self-test

A witness W.json is {"claim": "gw-bip-violation", "n", "edges", "weights", "lp_point", "note"}:
a graph G on 0..n-1, integer vertex weights w >= 0 (strings) and a point x >= 0 (strings "p" or
"p/q").  With integer arithmetic and fractions.Fraction only, this script checks:

  1. the graph is simple (no loops, no repeated edges in either orientation);
  2. it is planar, from W.embedding.json:
       a. "rotation" is a cyclic order of the neighbours at every vertex; we trace its faces
          and check Euler's formula V - E + F = 2 on every connected component.  A rotation
          system satisfying Euler's formula is an embedding in the sphere, so G is planar;
       b. if present, "drawing" gives integer coordinates of a straight-line plane drawing,
          checked with exact orientation tests;
  3. B(w), the largest weight of a vertex set S inducing a bipartite subgraph, exactly, by a
     tree-decomposition DP (below), run on two elimination orders that must agree.  The
     maximising set and its 2-colouring are recovered and re-checked;
  4. tau_w(G) = w(V) - B(w) is the minimum weight of an odd cycle transversal: T meets every
     odd cycle iff G - T is bipartite;
  5. x is feasible for the odd-cycle LP (x >= 0 and x(C) >= 1 for every odd cycle C): the
     least x-weight of an odd cycle is computed exactly on the bipartite double cover (below);
  6. so tau*_w(G) <= sum_v w_v x_v, and tau / tau* >= tau / (w . x); this ratio is compared
     with 3/2 (Goemans-Williamson, IPCO 1996, Conjecture 8, BIP part).

B(w) by variable elimination (bucket elimination, a DP over a tree decomposition).  Every
vertex takes a state in {0 = deleted, 1 = colour 1, 2 = colour 2}; an assignment is valid if
no edge has both ends in the same colour, and its value is the weight of the non-deleted
vertices.  S induces a bipartite graph iff it has a proper 2-colouring, so B(w) is the largest
value of a valid assignment.  The value is a sum of per-vertex terms and the validity is a
conjunction of per-edge constraints, so it is maximised exactly by eliminating the vertices one
at a time in any order: eliminating v replaces all factors that mention v, together with the
constraints on the edges from v to vertices not yet eliminated, by one factor on the other
vertices they mention (the max over the state of v).  Each edge constraint is used exactly
once, at the elimination of its first endpoint.  The order only affects the running time (the
largest scope is the width of the decomposition).  The maximiser is recovered by
back-substitution.  The self-test compares the DP with brute force over all 2^n subsets.

Odd cycles via the double cover.  Its vertices are pairs (v, p), p in {0, 1}; each edge uv of
G gives arcs (u, p) -> (v, 1 - p) of length x_v.  A path from (s, 0) to (s, 1) is a closed
walk of odd length through s, and its length counts every vertex of the walk once per visit.
Dijkstra from (s, 0) for every s gives the least such length.  Every odd cycle is an odd closed
walk; conversely an odd closed walk that repeats a vertex splits there into two shorter closed
walks, one of them odd, of no larger length because x >= 0; repeating this ends at an odd
cycle.  So the minimum over odd closed walks equals the minimum over odd cycles.  The script
also extracts that odd cycle and re-checks it.

Exit status 0 iff the self-test passes and every witness checks out with ratio > 3/2.
"""
import hashlib
import heapq
import itertools
import json
import os
import random
import re
import sys
import time
from fractions import Fraction

GW_BOUND = Fraction(3, 2)
MAX_WIDTH = 12
HERE = os.path.dirname(os.path.abspath(__file__))
DEFAULT = [os.path.join(HERE, "witness", f) for f in
           ("cand-001-n90.json", "cand-002-n88.json", "cand-003-n75.json")]


class Invalid(Exception):
    pass


def require(cond, msg):
    if not cond:
        raise Invalid(msg)


def neighbours(n, edges):
    nb = [set() for _ in range(n)]
    for u, v in edges:
        nb[u].add(v)
        nb[v].add(u)
    return nb


def components(n, nb):
    seen, comps = [False] * n, []
    for s in range(n):
        if seen[s]:
            continue
        seen[s], comp, stack = True, [s], [s]
        while stack:
            u = stack.pop()
            for v in nb[u]:
                if not seen[v]:
                    seen[v] = True
                    comp.append(v)
                    stack.append(v)
        comps.append(comp)
    return comps


def two_colour(vertices, nb):
    """A proper 2-colouring {v: 0/1} of the induced subgraph, or None if it has an odd cycle."""
    S, col = set(vertices), {}
    for s in S:
        if s in col:
            continue
        col[s], stack = 0, [s]
        while stack:
            u = stack.pop()
            for v in nb[u]:
                if v in S:
                    if v not in col:
                        col[v] = 1 - col[u]
                        stack.append(v)
                    elif col[v] == col[u]:
                        return None
    return col


# ---------------------------------------------------------------- B(w): variable elimination

def elimination_order(n, nb, rule):
    """Greedy order on the interaction graph: rule "fill" (min fill-in, then min degree) or
    "degree" (min degree, then min fill-in); ties by vertex number."""
    g = [set(s) for s in nb]
    alive, order = set(range(n)), []
    while alive:
        def key(v):
            ns = list(g[v])
            fill = sum(1 for i in range(len(ns)) for j in range(i + 1, len(ns)) if ns[j] not in g[ns[i]])
            return (fill, len(ns), v) if rule == "fill" else (len(ns), fill, v)
        v = min(alive, key=key)
        ns = list(g[v])
        for a in ns:
            g[a] |= g[v]
            g[a].discard(a)
            g[a].discard(v)
        alive.discard(v)
        order.append(v)
    return order


def max_bipartite(n, nb, w, rule="fill"):
    """(B, colouring, width, entries): B = max weight of a vertex set inducing a bipartite
    graph; colouring[v] in {0 (deleted), 1, 2} attains it."""
    order = elimination_order(n, nb, rule)
    pos = {v: i for i, v in enumerate(order)}
    factors = []          # (scope tuple, table list indexed in base 3, None = infeasible)
    steps = []            # (v, scope, argmax table)
    width = entries = 0
    for v in order:
        mine = [f for f in factors if v in f[0]]
        factors = [f for f in factors if v not in f[0]]
        later = sorted(u for u in nb[v] if pos[u] > pos[v])
        scope = set(later)
        for sc, _ in mine:
            scope.update(sc)
        scope.discard(v)
        scope = tuple(sorted(scope))
        k = len(scope)
        require(k <= MAX_WIDTH, f"elimination width {k} exceeds {MAX_WIDTH}")
        width = max(width, k)
        idx = {u: i for i, u in enumerate(scope)}
        # for each factor, the place values of its scope variables (v gets its own slot)
        plan = []
        for sc, tab in mine:
            plan.append(([(idx[u] if u != v else -1, 3 ** j) for j, u in enumerate(sc)], tab))
        later_pos = [idx[u] for u in later]
        table, arg = [None] * 3 ** k, [0] * 3 ** k
        for i, a in enumerate(itertools.product((0, 1, 2), repeat=k)):
            a = a[::-1]       # a[j] is the state of scope[j]; index i = sum a[j] 3^j
            best = bestx = None
            for s in (0, 1, 2):
                if s and any(a[p] == s for p in later_pos):
                    continue
                val = w[v] if s else 0
                for places, tab in plan:
                    t = tab[sum((s if p < 0 else a[p]) * m for p, m in places)]
                    if t is None:
                        val = None
                        break
                    val += t
                if val is not None and (best is None or val > best):
                    best, bestx = val, s
            table[i], arg[i] = best, bestx if bestx is not None else 0
        entries += len(table)
        factors.append((scope, table))
        steps.append((v, scope, arg))
    require(all(not sc for sc, _ in factors), "internal error: non-empty final scope")
    require(all(tab[0] is not None for _, tab in factors), "internal error: no valid assignment")
    B = sum(tab[0] for _, tab in factors)
    colouring = [None] * n
    for v, scope, arg in reversed(steps):
        colouring[v] = arg[sum(colouring[u] * 3 ** j for j, u in enumerate(scope))]
    return B, colouring, width, entries


def brute_force_bipartite(n, nb, w):
    """max w(S) over all 2^n subsets S inducing a bipartite graph."""
    best = 0
    for mask in range(1 << n):
        S = [v for v in range(n) if mask >> v & 1]
        val = sum(w[v] for v in S)
        if val > best and two_colour(S, nb) is not None:
            best = val
    return best


# ---------------------------------------------------------------- odd cycles: double cover

def min_odd_cycle(n, nb, x):
    """(min x-weight of an odd cycle, one such cycle) or (None, None) if G is bipartite."""
    best, best_walk = None, None
    for s in range(n):
        dist = {(s, 0): Fraction(0)}
        prev = {}
        heap, cnt = [(Fraction(0), 0, (s, 0))], 1
        done = set()
        while heap:
            d, _, st = heapq.heappop(heap)
            if st in done:
                continue
            done.add(st)
            if st == (s, 1) or (best is not None and d >= best):
                break
            u, p = st
            for v in nb[u]:
                nst, nd = (v, 1 - p), d + x[v]
                if nst not in dist or nd < dist[nst]:
                    dist[nst], prev[nst] = nd, st
                    heapq.heappush(heap, (nd, cnt, nst))
                    cnt += 1
        if (s, 1) in done and (best is None or dist[(s, 1)] < best):
            walk, st = [s], (s, 1)
            while st != (s, 0):
                st = prev[st]
                walk.append(st[0])
            best, best_walk = dist[(s, 1)], walk[::-1]       # closed: walk[0] == walk[-1] == s
    if best is None:
        return None, None
    cyc = odd_cycle_in_walk(best_walk)
    require(sum(x[v] for v in cyc) <= best, "internal error: extracted odd cycle is heavier")
    return best, cyc


def odd_cycle_in_walk(walk):
    """An odd cycle (vertex list) on the vertices of the odd closed walk walk[0..k], walk[k] == walk[0]."""
    w = walk[:-1]                       # cyclic sequence of length k, k odd
    while True:
        first = {}
        for j, v in enumerate(w):
            if v in first:
                i = first[v]
                inner, outer = w[i:j], w[:i] + w[j:]
                w = inner if len(inner) % 2 else outer
                break
            first[v] = j
        else:
            return w


def is_odd_cycle(cyc, nb):
    k = len(cyc)
    return k >= 3 and k % 2 == 1 and len(set(cyc)) == k and \
        all(cyc[(i + 1) % k] in nb[cyc[i]] for i in range(k))


def brute_force_min_odd_cycle(n, nb, x):
    best = None
    for s in range(n):
        def dfs(u, path, onpath, wt):
            nonlocal best
            for v in nb[u]:
                if v == s and len(path) >= 3 and len(path) % 2 == 1:
                    best = wt if best is None else min(best, wt)
                elif v > s and v not in onpath:
                    onpath.add(v)
                    path.append(v)
                    dfs(v, path, onpath, wt + x[v])
                    path.pop()
                    onpath.discard(v)
        dfs(s, [s], {s}, x[s])
    return best


# ---------------------------------------------------------------- planarity

def check_rotation(n, edges, nb, rot):
    require(isinstance(rot, list) and len(rot) == n, "rotation system must list n vertices")
    for v in range(n):
        require(isinstance(rot[v], list) and all(type(u) is int for u in rot[v]), f"bad rotation at {v}")
        require(len(rot[v]) == len(set(rot[v])) and set(rot[v]) == nb[v],
                f"rotation at vertex {v} is not a cyclic order of its neighbours")
    pos = [{u: i for i, u in enumerate(rot[v])} for v in range(n)]
    # face tracing: the dart (u, v) is followed by (v, w), w the successor of u around v
    seen, faces = set(), []
    for u, v in edges:
        for dart in ((u, v), (v, u)):
            if dart in seen:
                continue
            face, d = [], dart
            while d not in seen:
                seen.add(d)
                face.append(d[0])
                a, b = d
                d = (b, rot[b][(pos[b][a] + 1) % len(rot[b])])
            require(d == dart, "face tracing did not close up")
            faces.append(face)
    comps = components(n, nb)
    for comp in comps:
        cs = set(comp)
        V = len(comp)
        E = sum(1 for u, v in edges if u in cs)
        F = sum(1 for face in faces if face[0] in cs) if E else 1
        require(V - E + F == 2, f"Euler fails on a component: V - E + F = {V - E + F}")
    return faces, len(comps)


def orient(p, q, r):
    return (q[0] - p[0]) * (r[1] - p[1]) - (q[1] - p[1]) * (r[0] - p[0])


def on_segment(p, q, r):
    """r lies on the closed segment pq (given orient(p, q, r) == 0)."""
    return min(p[0], q[0]) <= r[0] <= max(p[0], q[0]) and min(p[1], q[1]) <= r[1] <= max(p[1], q[1])


def check_drawing(n, edges, P):
    require(isinstance(P, list) and len(P) == n, "drawing must give n points")
    require(all(isinstance(p, list) and len(p) == 2 and all(type(c) is int for c in p) for p in P),
            "drawing coordinates must be integer pairs")
    require(len({tuple(p) for p in P}) == n, "two vertices share a point")
    for u, v in edges:
        for w in range(n):
            if w != u and w != v:
                require(not (orient(P[u], P[v], P[w]) == 0 and on_segment(P[u], P[v], P[w])),
                        f"vertex {w} lies on edge {u}-{v}")
    for i, (a, b) in enumerate(edges):
        for c, d in edges[i + 1:]:
            if len({a, b, c, d}) < 4:
                continue            # adjacent edges meet only at the endpoint (checked above)
            o1, o2 = orient(P[a], P[b], P[c]), orient(P[a], P[b], P[d])
            o3, o4 = orient(P[c], P[d], P[a]), orient(P[c], P[d], P[b])
            require(not (o1 * o2 < 0 and o3 * o4 < 0), f"edges {a}-{b} and {c}-{d} cross")
    return True


# ---------------------------------------------------------------- the instance

INT = re.compile(r"0|[1-9][0-9]*")
RAT = re.compile(r"(0|[1-9][0-9]*)(/[1-9][0-9]*)?")


def parse(data):
    require(isinstance(data, dict), "witness must be a JSON object")
    require(data.get("claim") == "gw-bip-violation", "claim must be \"gw-bip-violation\"")
    require(set(data) <= {"claim", "n", "edges", "weights", "lp_point", "note"}, "unknown key")
    n, E = data.get("n"), data.get("edges")
    require(type(n) is int and n >= 1, "bad n")
    require(isinstance(E, list), "edges must be a list")
    edges, keys = [], set()
    for e in E:
        require(isinstance(e, list) and len(e) == 2 and all(type(t) is int for t in e), f"bad edge {e!r}")
        u, v = e
        require(0 <= u < n and 0 <= v < n, f"edge {e} out of range")
        require(u != v, f"loop at {u}")
        k = (min(u, v), max(u, v))
        require(k not in keys, f"repeated edge {k}")
        keys.add(k)
        edges.append((u, v))
    W, X = data.get("weights"), data.get("lp_point")
    require(isinstance(W, list) and len(W) == n, "weights must list n entries")
    require(all(isinstance(t, str) and INT.fullmatch(t) for t in W), "weights must be integer strings >= 0")
    require(isinstance(X, list) and len(X) == n, "lp_point must list n entries")
    require(all(isinstance(t, str) and RAT.fullmatch(t) for t in X), "lp_point entries must be p or p/q >= 0")
    return n, edges, [int(t) for t in W], [Fraction(t) for t in X]


def evaluate(n, edges, w, x, rotation=None, drawing=None, out=None):
    """Check one instance; print a report if out is a list; return (ratio or None, facts)."""
    say = out.append if out is not None else (lambda s: None)
    nb = neighbours(n, edges)
    facts = {}
    if rotation is not None:
        faces, ncomp = check_rotation(n, edges, nb, rotation)
        lens = sorted({len(f) for f in faces})
        say(f"   planar        yes: rotation system, V - E + F = {n} - {len(edges)} + {len(faces)} = 2"
            f" ({ncomp} component{'s' if ncomp > 1 else ''}; face lengths {lens})")
    if drawing is not None:
        check_drawing(n, edges, drawing)
        say(f"   planar        yes: integer straight-line drawing, no crossings"
            f" ({len(edges) * (len(edges) - 1) // 2} edge pairs)")

    t0 = time.time()
    B, col, width, entries = max_bipartite(n, nb, w, "fill")
    B2, _, width2, _ = max_bipartite(n, nb, w, "degree")
    dt = time.time() - t0
    require(B == B2, f"the two elimination orders disagree: {B} vs {B2}")
    S = [v for v in range(n) if col[v]]
    require(sum(w[v] for v in S) == B, "internal error: recovered set has the wrong weight")
    require(all(not (col[u] and col[u] == col[v]) for u, v in edges),
            "internal error: recovered colouring is not proper")
    require(two_colour(S, nb) is not None, "internal error: recovered set is not bipartite")
    total = sum(w)
    tau = total - B
    T = [v for v in range(n) if not col[v]]
    say(f"   B(w)          {B}   max weight of an induced bipartite subgraph, by variable elimination"
        f" (min-fill order: width {width}, {entries} table entries; min-degree order, width {width2}:"
        f" same value; {dt:.1f} s)")
    say(f"                 attained by {len(S)} vertices; their 2-colouring re-checked proper")
    say(f"   tau_w(G)      {tau} = {total} - {B}   min weight odd cycle transversal,"
        f" attained by T = {T}")

    require(all(t >= 0 for t in x), "x must be >= 0")
    mo, cyc = min_odd_cycle(n, nb, x)
    if cyc is not None:
        require(is_odd_cycle(cyc, nb) and sum(x[v] for v in cyc) == mo,
                "internal error: extracted odd cycle fails its re-check")
    feasible = mo is None or mo >= 1
    lp = sum(Fraction(wv) * xv for wv, xv in zip(w, x))
    facts.update(B=B, tau=tau, total=total, min_odd=mo, feasible=feasible, lp=lp)
    say(f"   LP check      lightest odd cycle has x-weight {mo}"
        f" (double cover, Dijkstra from all {n} vertices; e.g. {cyc})"
        f" -> x is {'feasible' if feasible else 'INFEASIBLE'}")
    say(f"   LP value      sum_v w_v x_v = {lp}   so tau*_w(G) <= {lp}")
    if not feasible:
        return None, facts
    if lp == 0:
        require(tau == 0, "internal error: a feasible x of value 0 forces tau = 0")
        return None, facts
    ratio = Fraction(tau) / lp
    facts["ratio"] = ratio
    shown = f"{tau} / {lp}" if lp.denominator == 1 else f"{tau} / ({lp}) = {ratio}"
    say(f"   ratio         tau / tau* >= {shown} = {float(ratio):.6f}"
        f"   ({'>' if ratio > GW_BOUND else '<='} 3/2)")
    return ratio, facts


# ---------------------------------------------------------------- self-test

def named_graphs():
    def cycle(k):
        return k, [(i, (i + 1) % k) for i in range(k)]

    def complete(k):
        return k, [(i, j) for i in range(k) for j in range(i + 1, k)]

    cube = [(a, a ^ (1 << k)) for a in range(8) for k in range(3) if a < a ^ (1 << k)]
    octahedron = [(i, j) for i in range(6) for j in range(i + 1, 6) if j != i + 3]
    wheel = [(0, i) for i in range(1, 7)] + [(i, i % 6 + 1) for i in range(1, 7)]
    wheel5 = [(0, i) for i in range(1, 6)] + [(i, i % 5 + 1) for i in range(1, 6)]
    k33 = [(i, j) for i in range(3) for j in range(3, 6)]
    # (name, n, edges, B with unit weights) with B known by hand
    return [("C5", *cycle(5), 4), ("C7", *cycle(7), 6), ("K4", *complete(4), 2), ("K5", *complete(5), 2),
            ("K3,3", 6, k33, 6), ("octahedron", 6, octahedron, 4), ("cube", 8, cube, 8),
            ("wheel W6", 7, wheel, 6), ("wheel W5", 6, wheel5, 4),
            ("empty graph", 4, [], 4), ("path P6", 6, [(i, i + 1) for i in range(5)], 6)]


def rejects(fn, *args):
    try:
        fn(*args)
    except Invalid:
        return True
    return False


def all_rotations(nb):
    """Every rotation system of the graph (each vertex: every cyclic order of its neighbours)."""
    per_vertex = []
    for s in nb:
        s = sorted(s)
        per_vertex.append([[s[0]] + list(p) for p in itertools.permutations(s[1:])] if s else [[]])
    for choice in itertools.product(*per_vertex):
        yield list(choice)


def planarity_controls():
    k4 = [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]
    good_rot = [[1, 2, 3], [0, 3, 2], [0, 1, 3], [0, 2, 1]]
    require(not rejects(check_rotation, 4, k4, neighbours(4, k4), good_rot), "control: K4 rotation rejected")
    k5 = [(i, j) for i in range(5) for j in range(i + 1, 5)]
    k33 = [(i, j) for i in range(3) for j in range(3, 6)]
    tried = 0
    for n, E in ((5, k5), (6, k33)):          # non-planar: every rotation system must fail
        nb = neighbours(n, E)
        for rot in all_rotations(nb):
            require(rejects(check_rotation, n, E, nb, rot), "control: a K5/K3,3 rotation was accepted")
            tried += 1
    require(not rejects(check_drawing, 4, k4, [[0, 0], [6, 0], [3, 6], [3, 2]]), "control: K4 drawing rejected")
    require(rejects(check_drawing, 4, k4, [[0, 0], [4, 0], [4, 4], [0, 4]]), "control: crossing accepted")
    require(rejects(check_drawing, 4, k4, [[0, 0], [6, 0], [3, 6], [3, 0]]), "control: vertex on edge accepted")
    return tried


def instance_controls():
    """Closed-form instances run through evaluate(): (name, n, edges, w, x, expected facts)."""
    k4 = [(i, j) for i in range(4) for j in range(i + 1, 4)]
    c5 = [(i, (i + 1) % 5) for i in range(5)]
    # GW's K4 with x = 1/3: tau = 2, LP value 4/3, ratio exactly 3/2 (not > 3/2)
    r, f = evaluate(4, k4, [1] * 4, [Fraction(1, 3)] * 4)
    require(f["tau"] == 2 and f["lp"] == Fraction(4, 3) and r == GW_BOUND and f["min_odd"] == 1,
            "control: K4 with x = 1/3")
    # C5, unit weights, x = 1/5: tau = 1, LP value 1, ratio 1
    r, f = evaluate(5, c5, [1] * 5, [Fraction(1, 5)] * 5)
    require(f["tau"] == 1 and f["lp"] == 1 and r == 1, "control: C5 with x = 1/5")
    # C5 with x = 1/6: the odd cycle has x-weight 5/6, so x is infeasible
    r, f = evaluate(5, c5, [1] * 5, [Fraction(1, 6)] * 5)
    require(r is None and not f["feasible"] and f["min_odd"] == Fraction(5, 6), "control: infeasible x")
    # a bipartite graph (the cube): tau = 0, no odd cycle
    cube = [(a, a ^ (1 << k)) for a in range(8) for k in range(3) if a < a ^ (1 << k)]
    r, f = evaluate(8, cube, [3] * 8, [Fraction(0)] * 8)
    require(f["tau"] == 0 and f["min_odd"] is None, "control: bipartite graph")
    # K4 with the edge 0-3 subdivided by a heavy vertex 4 with x = 0: the two triangles through
    # 0-3 become 4-cycles; the odd cycles left are 012, 123 (x(C) = 1) and two 5-cycles (4/3)
    E = [(0, 1), (0, 2), (1, 2), (1, 3), (2, 3), (0, 4), (4, 3)]
    r, f = evaluate(5, E, [1, 1, 1, 1, 5], [Fraction(1, 3)] * 4 + [Fraction(0)])
    require(f["tau"] == 1 and f["min_odd"] == 1, "control: K4 with a heavy subdivision")
    return 5


def self_test(count=1000, seed=20261206):
    t0 = time.time()
    nrot = planarity_controls()
    ninst = instance_controls()
    for name, n, edges, b in named_graphs():
        nb = neighbours(n, edges)
        got = max_bipartite(n, nb, [1] * n)[0]
        got2 = max_bipartite(n, nb, [1] * n, "degree")[0]
        brute = brute_force_bipartite(n, nb, [1] * n)
        require(got == got2 == brute == b, f"self-test {name}: DP {got}/{got2}, brute force {brute}, expected {b}")
    rng = random.Random(seed)
    for t in range(count):
        n = rng.randint(1, 12)
        p = rng.choice([0.2, 0.35, 0.5, 0.7])
        edges = [(i, j) for i in range(n) for j in range(i + 1, n) if rng.random() < p]
        nb = neighbours(n, edges)
        w = [rng.choice([0, 1, 1, 2, 3, 7, 50]) for _ in range(n)]
        B, col, _, _ = max_bipartite(n, nb, w, rng.choice(["fill", "degree"]))
        S = [v for v in range(n) if col[v]]
        require(sum(w[v] for v in S) == B and two_colour(S, nb) is not None,
                f"self-test random graph {t}: recovered set wrong")
        brute = brute_force_bipartite(n, nb, w)
        require(B == brute, f"self-test random graph {t} (n = {n}): DP {B}, brute force {brute}")
        if n <= 9:
            x = [Fraction(rng.randint(0, 6), rng.choice([1, 2, 3, 6])) for _ in range(n)]
            mo, cyc = min_odd_cycle(n, nb, x)
            bf = brute_force_min_odd_cycle(n, nb, x)
            require(mo == bf, f"self-test random graph {t}: min odd cycle {mo}, brute force {bf}")
            require(cyc is None or (is_odd_cycle(cyc, nb) and sum(x[v] for v in cyc) == mo),
                    f"self-test random graph {t}: extracted odd cycle wrong")
    print(f"self-test     planarity: K4 accepted; all {nrot} rotation systems of K5 and K3,3 rejected;"
          f" crossing and degenerate drawings rejected")
    print(f"self-test     {ninst} closed-form instances (K4 at x = 1/3 gives exactly 3/2; C5; infeasible x;"
          f" bipartite; a subdivided edge)")
    print(f"self-test     DP = brute force = hand value on {len(named_graphs())} named graphs; DP = brute force"
          f" on {count} random weighted graphs with n <= 12; min odd cycle = brute force on those with"
          f" n <= 9 ({time.time() - t0:.1f} s)")


# ---------------------------------------------------------------- the witness files

def listed_sha256(path):
    sums = os.path.join(os.path.dirname(path), "SHA256SUMS")
    if not os.path.exists(sums):
        return None
    name = os.path.basename(path)
    with open(sums, encoding="utf-8") as f:
        for line in f:
            parts = line.split()
            if len(parts) == 2 and parts[1].lstrip("*") == name:
                return parts[0]
    return None


def check(path):
    raw = open(path, "rb").read()
    digest = hashlib.sha256(raw).hexdigest()
    print(f"== {os.path.relpath(path).replace(os.sep, '/')}")
    print(f"   sha256        {digest}")
    listed = listed_sha256(path)
    if listed is not None:
        require(listed == digest, "sha256 differs from SHA256SUMS")
        print("   sha256        matches SHA256SUMS")
    n, edges, w, x = parse(json.loads(raw.decode("utf-8")))
    nb = neighbours(n, edges)
    print(f"   graph         n = {n}, m = {len(edges)}, simple; total weight {sum(w)}")
    groups = {}
    for v in range(n):
        groups.setdefault(x[v], []).append(v)
    for xv, vs in sorted(groups.items()):
        ws = sorted({w[v] for v in vs})
        degs = sorted({len(nb[v]) for v in vs})
        print(f"   x = {str(xv):<9} on {len(vs)} vertices (weights {ws}, degrees {degs})")

    base = path[:-5] if path.endswith(".json") else path
    require(os.path.exists(base + ".embedding.json"), "no embedding file")
    with open(base + ".embedding.json", encoding="utf-8") as f:
        emb = json.load(f)
    out = []
    ratio, _ = evaluate(n, edges, w, x, emb["rotation"], emb.get("drawing"), out)
    for line in out:
        print(line)
    ok = ratio is not None and ratio > GW_BOUND
    print(f"   verdict       {'REFUTES' if ok else 'does not refute'} Goemans-Williamson Conjecture 8,"
          f" BIP part (rho_BIP = 3/2)")
    return ok


def main(argv):
    args = [a for a in argv if a != "--no-self-test"]
    try:
        if "--no-self-test" not in argv:
            self_test()
            print()
    except Invalid as e:
        print(f"SELF-TEST FAILED: {e}")
        return 1
    paths = args or DEFAULT
    result = {}
    for p in paths:
        try:
            result[p] = check(p)
        except (Invalid, KeyError, ValueError, OSError) as e:
            print(f"   INVALID: {e}")
            result[p] = False
        print()
    failed = [os.path.basename(p) for p, r in result.items() if not r]
    if failed:
        print("FAILED: " + ", ".join(failed))
        return 1
    print(f"ALL OK: {len(result)} witness(es) give tau/tau* > 3/2")
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
