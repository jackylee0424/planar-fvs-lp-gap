#!/usr/bin/env python3
"""Stand-alone exact check of the witness (Python 3.8+, standard library only).

    python check.py                     # self-test, then checks witness/G29.json
    python check.py path/to/W.json      # any witness file(s) in the same format
    python check.py --no-self-test ...  # skip the self-test

For a witness file W.json (unit vertex weights) this script checks, with
integer arithmetic and fractions.Fraction only:

  1. the graph is simple (no loops, no repeated edges in either orientation);
  2. if W.g6 exists, its graph6 string decodes to the same edge set;
  3. it is planar, twice over, from W.embedding.json:
       a. "rotation" is a cyclic order of the neighbours at every vertex; we
          trace its faces and check Euler's formula V - E + F = 2 on every
          connected component.  A rotation system satisfying Euler's formula
          is an embedding in the sphere, so the graph is planar;
       b. "drawing" gives integer coordinates; we check that the straight-line
          drawing is plane: distinct points, no vertex inside an edge, and no
          two edges meeting outside a common endpoint (exact integer
          orientation tests);
  4. a(G), the largest number of vertices inducing a forest, exactly, by a
     branch and bound (below), and the forest it returns is re-checked;
  5. tau(G) = n - a(G) is the minimum feedback vertex set: a vertex set
     meets every cycle iff its complement induces a forest;
  6. x = 1/3 on every vertex is feasible for the cycle LP
     (x >= 0, x(C) >= 1 for every cycle C): every cycle of a simple graph has
     at least 3 vertices.  So tau*(G) <= n/3, and tau / tau* >= 3 tau / n;
  7. prints that ratio and compares it with 3/2 (Goemans-Williamson,
     IPCO 1996, Conjecture 8, FVS part).

Branch and bound for a(G).  A node is a pair (F, U) of disjoint vertex sets:
F induces a forest and is kept, U is undecided, everything else is deleted.
Before branching, two safe rules are applied until nothing changes:
  - a vertex of U with two neighbours in one component of G[F] would close
    a cycle, so it is deleted;
  - a vertex of U with at most one neighbour in F + U lies on no cycle of
    G[F + U], so it can be kept.
Upper bound: every forest inside F + U misses at least one U-vertex of each
cycle of G[F + U]; for cycles whose U-parts are pairwise disjoint these are
distinct vertices.  So a <= |F| + |U| - p, with p the size of a greedy packing
of short cycles (all cycles of G with at most CYCLE_LEN vertices, listed once
at the start) by disjoint U-parts.  A node with bound <= the best forest found
so far is closed.  Otherwise it branches on a vertex v of U: keep v, or delete
v.  The bound and the rules only prune nodes that cannot beat the incumbent,
so the search is exact; the self-test compares it with brute force over all
2^n subsets on random and named small graphs.

Exit status 0 iff the self-test passes and every witness checks out with
ratio > 3/2.
"""
import hashlib
import json
import os
import random
import sys
import time
from fractions import Fraction

GW_BOUND = Fraction(3, 2)
CYCLE_LEN = 6
HERE = os.path.dirname(os.path.abspath(__file__))
DEFAULT = [os.path.join(HERE, "witness", "G29.json")]

try:
    popcount = int.bit_count            # Python 3.10+
except AttributeError:                  # pragma: no cover
    def popcount(x):
        return bin(x).count("1")


class Invalid(Exception):
    pass


def require(cond, msg):
    if not cond:
        raise Invalid(msg)


def bits(x):
    while x:
        b = x & -x
        yield b.bit_length() - 1
        x ^= b


# ---------------------------------------------------------------- forests

def find(parent, x):
    while parent[x] != x:
        parent[x] = parent[parent[x]]
        x = parent[x]
    return x


def induces_forest(vertices, edges):
    """True iff the vertex set induces an acyclic graph (union-find)."""
    parent = {v: v for v in vertices}
    for u, v in edges:
        if u in parent and v in parent:
            a, b = find(parent, u), find(parent, v)
            if a == b:
                return False
            parent[a] = b
    return True


def short_cycles(n, adj, maxlen):
    """Vertex masks of all cycles with at most maxlen vertices (each once)."""
    out = set()

    def extend(start, path_mask, last, length):
        for w in bits(adj[last]):
            if w == start and length >= 3:
                out.add(path_mask)
            elif w > start and not path_mask >> w & 1 and length < maxlen:
                extend(start, path_mask | 1 << w, w, length + 1)

    for s in range(n):
        extend(s, 1 << s, s, 1)
    return sorted(out, key=lambda c: (popcount(c), c))


def components(mask, adj):
    """Vertex masks of the connected components of G[mask]."""
    comps = []
    rest = mask
    while rest:
        comp = front = rest & -rest
        while front:
            nb = 0
            for v in bits(front):
                nb |= adj[v]
            front = nb & mask & ~comp
            comp |= front
        comps.append(comp)
        rest &= ~comp
    return comps


def max_induced_forest(n, adj, cycle_len=CYCLE_LEN):
    """Exact a(G) and a vertex mask attaining it, by branch and bound."""
    cycles = short_cycles(n, adj, cycle_len)
    best = [-1, 0]            # size, mask
    nodes = [0]

    def reduce(F, U):
        changed = True
        while changed:
            changed = False
            A = F | U
            comps = components(F, adj)
            for v in bits(U):
                nb = adj[v]
                if popcount(nb & A) <= 1:
                    F |= 1 << v
                    U &= ~(1 << v)
                    changed = True
                    break
                nbF = nb & F
                if nbF and any(popcount(nbF & c) >= 2 for c in comps):
                    U &= ~(1 << v)
                    changed = True
                    break
        return F, U

    def search(F, U, cyc):
        nodes[0] += 1
        F, U = reduce(F, U)
        A = F | U
        alive = [c for c in cyc if not c & ~A]
        used = 0
        packed = 0
        for c in sorted(alive, key=lambda c: popcount(c & U)):
            cu = c & U
            if not cu & used:
                used |= cu
                packed += 1
        if popcount(F) + popcount(U) - packed <= best[0]:
            return
        if not U:
            best[0], best[1] = popcount(F), F
            return
        # branch on the undecided vertex of largest degree in G[F + U]
        v = max(bits(U), key=lambda u: (popcount(adj[u] & A), -u))
        search(F | 1 << v, U & ~(1 << v), alive)
        search(F, U & ~(1 << v), alive)

    search(0, (1 << n) - 1, cycles)
    return best[0], best[1], nodes[0], len(cycles)


def brute_force_forest(n, edges):
    """a(G) over all 2^n subsets (for the self-test only)."""
    best = 0
    for S in range(1 << n):
        k = popcount(S)
        if k > best and induces_forest([v for v in range(n) if S >> v & 1], edges):
            best = k
    return best


# ---------------------------------------------------------------- planarity

def check_rotation(n, edges, adj, rot):
    require(isinstance(rot, list) and len(rot) == n, "rotation system must list n vertices")
    for v in range(n):
        require(isinstance(rot[v], list) and all(type(u) is int for u in rot[v]), f"bad rotation at {v}")
        require(len(rot[v]) == len(set(rot[v])) and set(rot[v]) == set(bits(adj[v])),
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
    comps = components((1 << n) - 1, adj)
    for comp in comps:
        V = popcount(comp)
        E = sum(1 for u, v in edges if comp >> u & 1)
        F = sum(1 for face in faces if comp >> face[0] & 1) if E else 1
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
                continue            # adjacent edges: they meet only at the endpoint (checked above)
            o1, o2 = orient(P[a], P[b], P[c]), orient(P[a], P[b], P[d])
            o3, o4 = orient(P[c], P[d], P[a]), orient(P[c], P[d], P[b])
            require(not (o1 * o2 < 0 and o3 * o4 < 0), f"edges {a}-{b} and {c}-{d} cross")
            # collinear touching is excluded by the vertex-on-edge test above
    return True


# ---------------------------------------------------------------- graph6

def graph6_edges(s):
    data = [ord(ch) - 63 for ch in s]
    require(data and all(0 <= x < 64 for x in data), "bad graph6 string")
    require(data[0] < 63, "graph6 with n >= 63 not supported here")
    n, bitlist = data[0], []
    for x in data[1:]:
        bitlist.extend((x >> k) & 1 for k in range(5, -1, -1))
    need = n * (n - 1) // 2
    require(len(bitlist) >= need and not any(bitlist[need:]), "graph6 length mismatch")
    E, i = set(), 0
    for j in range(1, n):
        for k in range(j):
            if bitlist[i]:
                E.add((k, j))
            i += 1
    return n, E


# ---------------------------------------------------------------- self-test

def named_graphs():
    def cycle(k):
        return k, [(i, (i + 1) % k) for i in range(k)]

    def complete(k):
        return k, [(i, j) for i in range(k) for j in range(i + 1, k)]

    petersen = [(i, (i + 1) % 5) for i in range(5)] + [(i, i + 5) for i in range(5)] + \
               [(5 + i, 5 + (i + 2) % 5) for i in range(5)]
    cube = [(a, a ^ (1 << k)) for a in range(8) for k in range(3) if a < a ^ (1 << k)]
    octahedron = [(i, j) for i in range(6) for j in range(i + 1, 6) if j != i + 3]
    wheel = [(0, i) for i in range(1, 7)] + [(i, i % 6 + 1) for i in range(1, 7)]
    k33 = [(i, j) for i in range(3) for j in range(3, 6)]
    # (name, n, edges, a(G)) with a(G) known by hand
    return [("C5", *cycle(5), 4), ("K4", *complete(4), 2), ("K5", *complete(5), 2),
            ("K3,3", 6, k33, 4), ("octahedron", 6, octahedron, 3), ("cube", 8, cube, 5),
            ("wheel W6", 7, wheel, 5), ("Petersen", 10, petersen, 7),
            ("empty graph", 4, [], 4), ("path P6", 6, [(i, i + 1) for i in range(5)], 6)]


def masks(n, edges):
    adj = [0] * n
    for u, v in edges:
        adj[u] |= 1 << v
        adj[v] |= 1 << u
    return adj


def rejects(fn, *args):
    try:
        fn(*args)
    except Invalid:
        return True
    return False


def planarity_controls():
    """The planarity checks accept planar certificates and reject bad ones."""
    k4 = [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]
    k5 = [(i, j) for i in range(5) for j in range(i + 1, 5)]
    k33 = [(i, j) for i in range(3) for j in range(3, 6)]
    good_rot = [[1, 2, 3], [0, 3, 2], [0, 1, 3], [0, 2, 1]]       # K4, from the drawing below
    require(not rejects(check_rotation, 4, k4, masks(4, k4), good_rot), "control: K4 rotation rejected")
    for n, E in ((5, k5), (6, k33)):                               # non-planar: every rotation fails
        adj = masks(n, E)
        rot = [sorted(bits(adj[v])) for v in range(n)]
        require(rejects(check_rotation, n, E, adj, rot), "control: a K5/K3,3 rotation was accepted")
    require(not rejects(check_drawing, 4, k4, [[0, 0], [6, 0], [3, 6], [3, 2]]),
            "control: plane drawing of K4 rejected")
    require(rejects(check_drawing, 4, k4, [[0, 0], [4, 0], [4, 4], [0, 4]]),
            "control: crossing drawing of K4 accepted")
    require(rejects(check_drawing, 4, k4, [[0, 0], [6, 0], [3, 6], [3, 0]]),
            "control: vertex on an edge accepted")
    require(rejects(check_drawing, 4, k4, [[0, 0], [6, 0], [3, 6], [0, 0]]),
            "control: repeated point accepted")


def self_test(count=500, seed=20261205):
    t0 = time.time()
    planarity_controls()
    for name, n, edges, a in named_graphs():
        got = max_induced_forest(n, masks(n, edges))[0]
        brute = brute_force_forest(n, edges)
        require(got == brute == a, f"self-test {name}: B&B {got}, brute force {brute}, expected {a}")
    rng = random.Random(seed)
    for t in range(count):
        n = rng.randint(1, 13)
        p = rng.choice([0.2, 0.35, 0.5, 0.7])
        edges = [(i, j) for i in range(n) for j in range(i + 1, n) if rng.random() < p]
        for cl in (3, CYCLE_LEN):            # small and default cycle lists
            got, S, _, _ = max_induced_forest(n, masks(n, edges), cl)
            verts = [v for v in bits(S)]
            require(len(verts) == got and induces_forest(verts, edges),
                    f"self-test random graph {t}: returned set is not a forest of size {got}")
            brute = brute_force_forest(n, edges)
            require(got == brute, f"self-test random graph {t} (n = {n}): B&B {got}, brute force {brute}")
    print(f"self-test     planarity checks: 7 controls (K5, K3,3, crossing and degenerate drawings rejected)")
    print(f"self-test     B&B = brute force = hand value on {len(named_graphs())} named graphs;"
          f" B&B = brute force on {count} random graphs with n <= 13 ({time.time() - t0:.1f} s)")


# ---------------------------------------------------------------- the witness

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
    data = json.loads(raw.decode("utf-8"))
    n, E = data["n"], data["edges"]
    require(type(n) is int and n >= 1, "bad n")
    require(isinstance(E, list), "edges must be a list")
    edges, keys = [], set()
    for e in E:
        require(isinstance(e, list) and len(e) == 2 and all(type(x) is int for x in e), f"bad edge {e!r}")
        u, v = e
        require(0 <= u < n and 0 <= v < n, f"edge {e} out of range")
        require(u != v, f"loop at {u}")
        k = (min(u, v), max(u, v))
        require(k not in keys, f"repeated edge {k}")
        keys.add(k)
        edges.append((u, v))
    require(data.get("weights") == ["1"] * n, "this checker handles unit weights only")
    adj = masks(n, edges)
    print(f"   graph         n = {n}, m = {len(edges)}, simple, unit weights")

    base = path[:-5] if path.endswith(".json") else path
    if os.path.exists(base + ".g6"):
        with open(base + ".g6", encoding="ascii") as f:
            g6 = f.read().strip()
        gn, gE = graph6_edges(g6)
        require(gn == n and gE == keys, "graph6 string encodes a different graph")
        print(f"   graph6        {os.path.basename(base)}.g6 decodes to the same {len(gE)} edges")

    require(os.path.exists(base + ".embedding.json"), "no embedding file")
    with open(base + ".embedding.json", encoding="utf-8") as f:
        emb = json.load(f)
    faces, ncomp = check_rotation(n, edges, adj, emb["rotation"])
    lens = sorted({len(f) for f in faces})
    print(f"   planar        yes: rotation system, V - E + F = {n} - {len(edges)} + {len(faces)} = 2"
          f" ({ncomp} component{'s' if ncomp > 1 else ''}; face lengths {lens})")
    if "drawing" in emb:
        check_drawing(n, edges, emb["drawing"])
        print(f"   planar        yes: integer straight-line drawing, no crossings"
              f" ({len(edges) * (len(edges) - 1) // 2} edge pairs)")

    t0 = time.time()
    a, S, nodes, ncyc = max_induced_forest(n, adj)
    F = list(bits(S))
    require(len(F) == a and induces_forest(F, edges), "internal error: returned forest re-check failed")
    print(f"   a(G)          {a}   largest induced forest, by branch and bound"
          f" ({nodes} nodes, {ncyc} cycles of length <= {CYCLE_LEN}, {time.time() - t0:.1f} s)")
    print(f"                 attained by {F}")
    tau = n - a
    print(f"   tau(G)        {tau} = {n} - {a}   minimum feedback vertex set (unit weights)"
          f"; n/2 = {Fraction(n, 2)}")
    tri = short_cycles(n, adj, 3)
    lp = Fraction(n, 3)
    print(f"   LP point      x = 1/3 on every vertex: feasible (simple graph, every cycle has >= 3 vertices;"
          f" {len(tri)} triangles, where x(C) = 1 exactly); value {lp}")
    ratio = Fraction(tau) / lp
    ok = ratio > GW_BOUND
    print(f"   ratio         tau / tau* >= {tau} / ({lp}) = {ratio} = {float(ratio):.6f}"
          f"   ({'>' if ok else '<='} 3/2)")
    print(f"   verdict       {'REFUTES' if ok else 'does not refute'} Goemans-Williamson Conjecture 8,"
          f" FVS part (rho_FVS = 3/2)")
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
