#!/usr/bin/env python3
"""Verifier A for BKKP Conjecture 1.2 (arXiv:2009.12189).

Claim checked (see ../SPEC.md): a simple, planar, triangle-free graph G with
nonnegative rational vertex weights y (not all zero) violates the conjecture
iff  y(V) / max_{F acyclic} y(F)  >  8/5.

Usage:
    python verify.py witness.json [--method auto|dp|bb|both] [--verbose]
    python verify.py witness.json --test-threshold 3/2     (test-only knob)

Prints exactly one JSON verdict on stdout.

Everything that decides the verdict is exact (Python integers and
fractions.Fraction).  Standard library only.

Components
  * strict parser (rejects floats, unknown or duplicate keys, bad shapes);
  * simplicity check (no loops, no repeated edges);
  * planarity: Demoucron-Malgrange-Pertuiset (DMP) embedding of every
    biconnected block, merged into one rotation system, then checked
    independently: every rotation is a cyclic permutation of the neighbours
    and face tracing gives V - E + F = 2 for every connected component.  For
    non-planar input, an edge-minimal non-planar subgraph is extracted and
    checked directly to be a subdivision of K5 or K3,3;
  * triangle-free: direct check over edges;
  * max_F y(F): two exact algorithms.
      - DP over a nice tree decomposition (states = which bag vertices are
        in the forest + how they are connected below); the decomposition is
        validated before use.
      - branch and bound (union-find of the included forest; bound from
        forced deletions, a cyclomatic fractional-knapsack bound and short
        cycle packing).
    --method auto (default) runs the DP when the decomposition width is at
    most DP_AUTO_WIDTH and cross-checks it with branch and bound under a
    node budget; wider graphs use branch and bound alone (complete, no
    budget).  Any disagreement is an ERROR.  The returned forest is
    re-checked to be acyclic and to have the claimed weight.
"""

import hashlib
import json
import sys
from collections import deque
from fractions import Fraction

THRESHOLD = Fraction(8, 5)
CLAIM = "bkkp-vaf-violation"
ALLOWED_KEYS = {"claim", "n", "edges", "weights", "note"}
REQUIRED_KEYS = {"claim", "n", "edges", "weights"}
# For inputs that already fail a hypothesis the ratio is informational and
# is only computed when the decomposition width is at most this.
INFO_RATIO_MAX_WIDTH = 9
DP_AUTO_WIDTH = 10
BB_CROSSCHECK_NODES = 30000
# wall-clock seconds of the last compute_max_forest call (not in the verdict,
# which stays deterministic)
LAST_TIMINGS = {}
BB_BRANCH = "static"

sys.setrecursionlimit(100000)


class InvalidWitness(Exception):
    pass


class VerifierError(Exception):
    pass


class BBNodeLimit(Exception):
    pass


def frac_str(x):
    x = Fraction(x)
    return str(x.numerator) if x.denominator == 1 else "%d/%d" % (x.numerator, x.denominator)


# ---------------------------------------------------------------------------
# Parsing
# ---------------------------------------------------------------------------

def _reject_constant(name):
    raise InvalidWitness("non-finite JSON constant %s" % name)


def _reject_float(s):
    raise InvalidWitness("JSON float %s not allowed" % s)


def _no_dup_pairs(pairs):
    d = {}
    for k, v in pairs:
        if k in d:
            raise InvalidWitness("duplicate JSON key %r" % k)
        d[k] = v
    return d


def _is_int(x):
    return isinstance(x, int) and not isinstance(x, bool)


def parse_rational(s):
    """Parse 'p' or 'p/q' (decimal digits, no sign, no leading zeros, q>0)."""
    if not isinstance(s, str):
        raise InvalidWitness("weight %r is not a string" % (s,))
    neg = s.startswith("-")
    body = s[1:] if neg else s
    parts = body.split("/")
    if len(parts) not in (1, 2):
        raise InvalidWitness("weight %r is not of the form p/q" % s)
    for i, p in enumerate(parts):
        if not p or not all("0" <= c <= "9" for c in p):
            raise InvalidWitness("weight %r is not of the form p/q" % s)
        if len(p) > 1 and p[0] == "0":
            raise InvalidWitness("weight %r has leading zeros" % s)
        if i == 1 and p == "0":
            raise InvalidWitness("weight %r has zero denominator" % s)
    num = int(parts[0])
    den = int(parts[1]) if len(parts) == 2 else 1
    if neg:
        raise InvalidWitness("weight %r is negative" % s)
    return Fraction(num, den)


def parse_witness(raw):
    try:
        text = raw.decode("utf-8")
    except UnicodeDecodeError:
        raise InvalidWitness("witness is not UTF-8")
    try:
        obj = json.loads(text, object_pairs_hook=_no_dup_pairs,
                         parse_float=_reject_float, parse_constant=_reject_constant)
    except json.JSONDecodeError as e:
        raise InvalidWitness("bad JSON: %s" % e)
    if not isinstance(obj, dict):
        raise InvalidWitness("top level is not a JSON object")
    keys = set(obj)
    if keys - ALLOWED_KEYS:
        raise InvalidWitness("unknown keys %s" % sorted(keys - ALLOWED_KEYS))
    if REQUIRED_KEYS - keys:
        raise InvalidWitness("missing keys %s" % sorted(REQUIRED_KEYS - keys))
    if obj["claim"] != CLAIM:
        raise InvalidWitness("claim must be %r" % CLAIM)
    if "note" in obj and not isinstance(obj["note"], str):
        raise InvalidWitness("note must be a string")
    n = obj["n"]
    if not _is_int(n) or n < 1:
        raise InvalidWitness("n must be a positive integer")
    edges = obj["edges"]
    if not isinstance(edges, list):
        raise InvalidWitness("edges must be a list")
    E = []
    for e in edges:
        if not isinstance(e, list) or len(e) != 2 or not all(_is_int(x) for x in e):
            raise InvalidWitness("edge %r is not a pair of integers" % (e,))
        u, v = e
        if not (0 <= u < n and 0 <= v < n):
            raise InvalidWitness("edge %r has an endpoint outside 0..n-1" % (e,))
        E.append((u, v))
    weights = obj["weights"]
    if not isinstance(weights, list) or len(weights) != n:
        raise InvalidWitness("weights must be a list of length n")
    Y = [parse_rational(s) for s in weights]
    return n, E, Y


def check_simple(n, E):
    """Return (simple, reason, adjacency as list of sets)."""
    adj = [set() for _ in range(n)]
    for u, v in E:
        if u == v:
            return False, "self-loop at %d" % u, None
        if v in adj[u]:
            return False, "repeated edge {%d,%d}" % (min(u, v), max(u, v)), None
        adj[u].add(v)
        adj[v].add(u)
    return True, None, adj


def scale_weights(Y):
    """Common denominator L and integer weights W = L*Y."""
    L = 1
    for y in Y:
        d = y.denominator
        L = L * d // _gcd(L, d)
    W = [y.numerator * (L // y.denominator) for y in Y]
    for w, y in zip(W, Y):
        if Fraction(w, L) != y:
            raise VerifierError("weight scaling failed")
    return L, W


def _gcd(a, b):
    while b:
        a, b = b, a % b
    return a


# ---------------------------------------------------------------------------
# Triangle-free
# ---------------------------------------------------------------------------

def find_triangle(n, adj):
    for u in range(n):
        for v in adj[u]:
            if v > u:
                common = adj[u] & adj[v]
                if common:
                    return [u, v, min(common)]
    return None


# ---------------------------------------------------------------------------
# Planarity
# ---------------------------------------------------------------------------

def biconnected_blocks(n, adj):
    """Edge sets of the biconnected blocks (Hopcroft-Tarjan, iterative)."""
    index = [-1] * n
    low = [0] * n
    counter = 0
    blocks = []
    estack = []
    for s in range(n):
        if index[s] != -1:
            continue
        index[s] = low[s] = counter
        counter += 1
        stack = [(s, -1, iter(sorted(adj[s])))]
        while stack:
            v, parent, it = stack[-1]
            advanced = False
            for w in it:
                if index[w] == -1:
                    estack.append((v, w))
                    index[w] = low[w] = counter
                    counter += 1
                    stack.append((w, v, iter(sorted(adj[w]))))
                    advanced = True
                    break
                elif w != parent and index[w] < index[v]:
                    estack.append((v, w))
                    if index[w] < low[v]:
                        low[v] = index[w]
            if advanced:
                continue
            stack.pop()
            if stack:
                u = stack[-1][0]
                if low[v] < low[u]:
                    low[u] = low[v]
                if low[v] >= index[u]:
                    block = []
                    while True:
                        e = estack.pop()
                        block.append(e)
                        if e == (u, v):
                            break
                    blocks.append(block)
    # every edge in exactly one block
    seen = set()
    for b in blocks:
        for u, v in b:
            key = (min(u, v), max(u, v))
            if key in seen:
                raise VerifierError("edge in two blocks")
            seen.add(key)
    if len(seen) != sum(len(a) for a in adj) // 2:
        raise VerifierError("block decomposition misses edges")
    return blocks


def _find_cycle(adj, verts):
    """Some cycle (vertex list) in a graph known to contain one."""
    root = verts[0]
    parent = {root: None}
    depth = {root: 0}
    q = deque([root])
    order = []
    while q:
        v = q.popleft()
        order.append(v)
        for w in sorted(adj[v]):
            if w not in parent:
                parent[w] = v
                depth[w] = depth[v] + 1
                q.append(w)
    for v in order:
        for w in sorted(adj[v]):
            if parent[v] != w and parent[w] != v:
                # non-tree edge v-w: cycle through the BFS tree
                a, b = v, w
                pa, pb = [a], [b]
                while depth[a] > depth[b]:
                    a = parent[a]
                    pa.append(a)
                while depth[b] > depth[a]:
                    b = parent[b]
                    pb.append(b)
                while a != b:
                    a = parent[a]
                    pa.append(a)
                    b = parent[b]
                    pb.append(b)
                # pa ends at lca, pb ends at lca
                return pa + pb[-2::-1]
    raise VerifierError("no cycle found in block")


def dmp_embed_block(block_edges):
    """Faces of a planar embedding of a 2-connected block, or None if the
    DMP algorithm gets stuck (which happens iff the block is non-planar)."""
    adj = {}
    for u, v in block_edges:
        adj.setdefault(u, set()).add(v)
        adj.setdefault(v, set()).add(u)
    verts = sorted(adj)
    cyc = _find_cycle(adj, verts)
    emb_v = set(cyc)
    emb_e = set()
    for i in range(len(cyc)):
        a, b = cyc[i], cyc[(i + 1) % len(cyc)]
        emb_e.add((min(a, b), max(a, b)))
    faces = [list(cyc), list(reversed(cyc))]
    all_e = set((min(u, v), max(u, v)) for u, v in block_edges)
    while len(emb_e) < len(all_e):
        frags = []  # (attachments frozenset, kind, data)
        for e in sorted(all_e - emb_e):
            if e[0] in emb_v and e[1] in emb_v:
                frags.append((frozenset(e), "chord", e))
        seen = set()
        for s in verts:
            if s in emb_v or s in seen:
                continue
            comp = {s}
            q = deque([s])
            seen.add(s)
            atts = set()
            while q:
                x = q.popleft()
                for y in adj[x]:
                    if y in emb_v:
                        atts.add(y)
                    elif y not in seen:
                        seen.add(y)
                        comp.add(y)
                        q.append(y)
            frags.append((frozenset(atts), "comp", comp))
        face_sets = [set(f) for f in faces]
        choice = None
        for atts, kind, data in frags:
            if len(atts) < 2:
                raise VerifierError("fragment with <2 attachments in a block")
            adm = [i for i, fs in enumerate(face_sets) if atts <= fs]
            if not adm:
                return None
            if len(adm) == 1:
                choice = (atts, kind, data, adm[0])
                break
            if choice is None:
                choice = (atts, kind, data, adm[0])
        atts, kind, data, fi = choice
        if kind == "chord":
            path = [data[0], data[1]]
        else:
            comp = data
            a, b = sorted(atts)[:2]
            prev = {}
            q = deque()
            for c in sorted(adj[a]):
                if c in comp:
                    prev[c] = a
                    q.append(c)
            end = None
            while q:
                x = q.popleft()
                if b in adj[x]:
                    end = x
                    break
                for y in sorted(adj[x]):
                    if y in comp and y not in prev:
                        prev[y] = x
                        q.append(y)
            if end is None:
                raise VerifierError("no path through fragment")
            rev = [b, end]
            while prev[rev[-1]] != a:
                rev.append(prev[rev[-1]])
            rev.append(a)
            path = rev[::-1]
        f = faces[fi]
        i = f.index(path[0])
        f = f[i:] + f[:i]
        j = f.index(path[-1])
        face1 = f[:j + 1] + path[-2:0:-1]
        face2 = f[j:] + [f[0]] + path[1:-1]
        faces[fi] = face1
        faces.append(face2)
        for k in range(len(path) - 1):
            a, b = path[k], path[k + 1]
            emb_e.add((min(a, b), max(a, b)))
        emb_v.update(path)
    return faces


def _block_rotation(faces):
    """Cyclic neighbour order at each vertex from consistently oriented faces:
    for consecutive u -> v -> w on a face, sigma_v(u) = w."""
    sigma = {}
    for f in faces:
        L = len(f)
        for i in range(L):
            u, v, w = f[i - 1], f[i], f[(i + 1) % L]
            d = sigma.setdefault(v, {})
            if u in d:
                raise VerifierError("dart used twice in block faces")
            d[u] = w
    rot = {}
    for v, d in sigma.items():
        start = min(d)
        seq = [start]
        x = d[start]
        while x != start:
            seq.append(x)
            x = d[x]
            if len(seq) > len(d):
                raise VerifierError("rotation is not a cycle")
        if len(seq) != len(d):
            raise VerifierError("rotation at %d is not a single cycle" % v)
        rot[v] = seq
    return rot


def check_rotation_system(n, adj, rotation):
    """Independent check that `rotation` is a planar embedding of the graph.
    Returns the number of faces; raises VerifierError otherwise."""
    nxt = {}
    for v in range(n):
        seq = rotation.get(v, [])
        if sorted(seq) != sorted(adj[v]) or len(set(seq)) != len(seq):
            raise VerifierError("rotation at %d is not a permutation of N(v)" % v)
        for i, u in enumerate(seq):
            nxt[(v, u)] = seq[(i + 1) % len(seq)]
    # face tracing: dart (u->v) is followed by (v -> sigma_v(u))
    face_of = {}
    nfaces = 0
    for u in range(n):
        for v in adj[u]:
            if (u, v) in face_of:
                continue
            d = (u, v)
            while d not in face_of:
                face_of[d] = nfaces
                a, b = d
                d = (b, nxt[(b, a)])
            if d != (u, v):
                raise VerifierError("face tracing is not a permutation")
            nfaces += 1
    # Euler per connected component
    comp = [-1] * n
    ncomp = 0
    for s in range(n):
        if comp[s] != -1:
            continue
        comp[s] = ncomp
        q = [s]
        while q:
            x = q.pop()
            for y in adj[x]:
                if comp[y] == -1:
                    comp[y] = ncomp
                    q.append(y)
        ncomp += 1
    V = [0] * ncomp
    E = [0] * ncomp
    F = [0] * ncomp
    for v in range(n):
        V[comp[v]] += 1
        E[comp[v]] += len(adj[v])
    face_comp = {}
    for (u, v), fid in face_of.items():
        face_comp[fid] = comp[u]
    for fid, c in face_comp.items():
        F[c] += 1
    total_faces = 0
    for c in range(ncomp):
        E[c] //= 2
        if E[c] == 0:
            F[c] = 1  # an isolated vertex: one face by convention
        if V[c] - E[c] + F[c] != 2:
            raise VerifierError("Euler check failed: V-E+F=%d in a component"
                                % (V[c] - E[c] + F[c]))
        total_faces += F[c]
    return total_faces, ncomp


def dmp_planar_rotation(n, adj):
    """A rotation system of a planar embedding, or None if non-planar
    according to DMP (unverified; callers verify both outcomes)."""
    m = sum(len(a) for a in adj) // 2
    if n >= 3 and m > 3 * n - 6:
        return None
    blocks = biconnected_blocks(n, adj)
    rotation = {v: [] for v in range(n)}
    for b in blocks:
        if len(b) == 1:
            u, v = b[0]
            rotation[u].append(v)
            rotation[v].append(u)
            continue
        faces = dmp_embed_block(b)
        if faces is None:
            return None
        rot = _block_rotation(faces)
        for v, seq in rot.items():
            rotation[v].extend(seq)
    return rotation


def _adj_from_edges(n, edges):
    adj = [set() for _ in range(n)]
    for u, v in edges:
        adj[u].add(v)
        adj[v].add(u)
    return adj


def kuratowski_subgraph(n, edges):
    """Edge-minimal non-planar subgraph (by deletion against the DMP test)."""
    cur = sorted((min(u, v), max(u, v)) for u, v in edges)
    keep = list(cur)
    for e in cur:
        trial = [f for f in keep if f != e]
        if dmp_planar_rotation(n, _adj_from_edges(n, trial)) is None:
            keep = trial
    return keep


def check_kuratowski(n, edges):
    """Check directly that `edges` form a subdivision of K5 or K3,3.
    Returns ('K5'|'K3,3', branch vertices) or raises VerifierError."""
    adj = _adj_from_edges(n, edges)
    used = [v for v in range(n) if adj[v]]
    deg = {v: len(adj[v]) for v in used}
    if any(d < 2 for d in deg.values()):
        raise VerifierError("Kuratowski candidate has a vertex of degree 1")
    branch = sorted(v for v in used if deg[v] >= 3)
    bset = set(branch)
    # walk paths between branch vertices through degree-2 vertices
    seen_edges = set()
    pairs = []
    for b in branch:
        for first in sorted(adj[b]):
            e0 = (min(b, first), max(b, first))
            if e0 in seen_edges:
                continue
            prev, cur = b, first
            seen_edges.add(e0)
            while cur not in bset:
                nb = [x for x in adj[cur] if x != prev]
                if len(nb) != 1:
                    raise VerifierError("bad subdivision path")
                prev, cur = cur, nb[0]
                seen_edges.add((min(prev, cur), max(prev, cur)))
            if cur == b:
                raise VerifierError("subdivision path is a loop")
            pairs.append((min(b, cur), max(b, cur)))
    if len(seen_edges) != len(set((min(u, v), max(u, v)) for u, v in edges)):
        raise VerifierError("Kuratowski candidate has extra edges or cycles")
    if len(set(pairs)) != len(pairs):
        raise VerifierError("subdivision has parallel branch paths")
    pset = set(pairs)
    if len(branch) == 5 and all(deg[v] == 4 for v in branch):
        if all((a, b) in pset for i, a in enumerate(branch) for b in branch[i + 1:]) \
                and len(pairs) == 10:
            return "K5", branch
    if len(branch) == 6 and all(deg[v] == 3 for v in branch) and len(pairs) == 9:
        # bipartition: neighbours (in branch graph) of branch[0] form one side
        side_b = sorted(set(x for p in pairs for x in p if branch[0] in p) - {branch[0]})
        side_a = sorted(set(branch) - set(side_b))
        if len(side_a) == 3 and len(side_b) == 3 and \
                all((min(a, b), max(a, b)) in pset for a in side_a for b in side_b):
            return "K3,3", side_a + side_b
    raise VerifierError("candidate is not a subdivision of K5 or K3,3")


def planarity(n, adj):
    """Returns (planar: bool, certificate dict).  Both answers certified."""
    rotation = dmp_planar_rotation(n, adj)
    edges = [(u, v) for u in range(n) for v in adj[u] if u < v]
    if rotation is not None:
        nf, nc = check_rotation_system(n, adj, rotation)
        return True, {"type": "embedding",
                      "check": "rotation system; V-E+F=2 in each of %d components" % nc,
                      "faces": nf,
                      "rotation": [rotation[v] for v in range(n)]}
    sub = kuratowski_subgraph(n, edges)
    kind, branch = check_kuratowski(n, sub)
    return False, {"type": "kuratowski", "kind": kind,
                   "branch_vertices": branch,
                   "edges": [list(e) for e in sub]}


# ---------------------------------------------------------------------------
# Forest checks
# ---------------------------------------------------------------------------

def induces_forest(adj, F):
    """Independent acyclicity check: |E(G[F])| == |F| - #components."""
    Fs = set(F)
    if len(Fs) != len(F):
        return False
    e = sum(1 for u in Fs for v in adj[u] if v in Fs) // 2
    comps = 0
    seen = set()
    for s in Fs:
        if s in seen:
            continue
        comps += 1
        seen.add(s)
        st = [s]
        while st:
            x = st.pop()
            for y in adj[x]:
                if y in Fs and y not in seen:
                    seen.add(y)
                    st.append(y)
    return e == len(Fs) - comps


# ---------------------------------------------------------------------------
# Tree decomposition
# ---------------------------------------------------------------------------

def elimination_order(n, adj, prio=None):
    """Min-fill elimination ordering (ties: min degree, then prio[v], then
    smallest id)."""
    if prio is None:
        prio = [0] * n
    g = [set(a) for a in adj]
    alive = set(range(n))
    order = []
    bags = {}
    while alive:
        best = None
        for v in sorted(alive):
            nb = sorted(g[v])
            fill = 0
            for i in range(len(nb)):
                gi = g[nb[i]]
                for j in range(i + 1, len(nb)):
                    if nb[j] not in gi:
                        fill += 1
            key = (fill, len(nb), prio[v], v)
            if best is None or key < best:
                best = key
        v = best[3]
        nb = sorted(g[v])
        for i in range(len(nb)):
            for j in range(i + 1, len(nb)):
                g[nb[i]].add(nb[j])
                g[nb[j]].add(nb[i])
        for a in nb:
            g[a].discard(v)
        alive.remove(v)
        order.append(v)
        bags[v] = frozenset(nb) | {v}
    return order, bags


TD_TRIES = 64
_TD_CACHE = {}


def best_elimination_order(n, adj):
    """Deterministic min-fill ordering plus TD_TRIES orderings with seeded
    random tie-breaking; keep the one with the smallest (width, sum 2^|bag|).
    Any ordering gives a valid decomposition (validated afterwards); the
    choice only affects speed."""
    import random
    rng = random.Random(20261205)
    best = None
    for t in range(TD_TRIES + 1):
        prio = None if t == 0 else [rng.random() for _ in range(n)]
        order, bags = elimination_order(n, adj, prio)
        cost = (max((len(b) for b in bags.values()), default=0),
                sum(1 << len(b) for b in bags.values()))
        if best is None or cost < best[0]:
            best = (cost, order, bags)
    return best[1], best[2]


def tree_decomposition(n, adj):
    """Rooted tree decomposition: (bags dict node->frozenset, parent dict,
    order of nodes children-first, root).  Nodes are vertices plus 'R'."""
    key = (n, tuple(tuple(sorted(a)) for a in adj))
    if key in _TD_CACHE:
        return _TD_CACHE[key]
    res = _tree_decomposition(n, adj)
    _TD_CACHE.clear()
    _TD_CACHE[key] = res
    return res


def _tree_decomposition(n, adj):
    order, bags = best_elimination_order(n, adj)
    pos = {v: i for i, v in enumerate(order)}
    parent = {}
    for v in order:
        rest = bags[v] - {v}
        parent[v] = min(rest, key=lambda x: pos[x]) if rest else "R"
    bags = dict(bags)
    bags["R"] = frozenset()
    nodes = order + ["R"]
    # validate the decomposition
    for u in range(n):
        for v in adj[u]:
            if u < v and not any(u in bags[t] and v in bags[t] for t in nodes):
                raise VerifierError("tree decomposition misses edge %d-%d" % (u, v))
    for x in range(n):
        cnt = sum(1 for t in nodes if x in bags[t])
        links = sum(1 for t in order if x in bags[t] and x in bags[parent[t]])
        if cnt == 0 or links != cnt - 1:
            raise VerifierError("bags of vertex %d are not connected" % x)
    width = max(len(bags[t]) for t in nodes) - 1
    return bags, parent, nodes, width


def nice_decomposition(n, adj, bags, parent, nodes):
    """Nice tree decomposition as a list of nodes, children before parents:
    ('leaf',(),[]), ('intro',bag,[c],v), ('forget',bag,[c],v),
    ('edge',bag,[c],(u,v)), ('join',bag,[c1,c2]).  Bags are sorted tuples.
    Every edge is introduced exactly once, just before its first endpoint
    is forgotten."""
    nice = []
    introduced = set()
    children = {t: [] for t in nodes}
    for t in nodes:
        if t != "R":
            children[parent[t]].append(t)
    top = {}

    def add(node):
        nice.append(node)
        return len(nice) - 1

    def forget(cur, curbag, x):
        for y in sorted(curbag):
            if y != x and y in adj[x]:
                e = (min(x, y), max(x, y))
                if e not in introduced:
                    introduced.add(e)
                    cur = add(("edge", tuple(sorted(curbag)), [cur], e))
        curbag = curbag - {x}
        cur = add(("forget", tuple(sorted(curbag)), [cur], x))
        return cur, curbag

    for t in nodes:
        target = bags[t]
        branches = []
        for c in children[t]:
            cur, curbag = top[c], set(bags[c])
            for x in sorted(curbag - target):
                cur, curbag = forget(cur, curbag, x)
            for x in sorted(target - curbag):
                curbag = curbag | {x}
                cur = add(("intro", tuple(sorted(curbag)), [cur], x))
            branches.append(cur)
        if not branches:
            cur = add(("leaf", (), []))
            curbag = set()
            for x in sorted(target):
                curbag = curbag | {x}
                cur = add(("intro", tuple(sorted(curbag)), [cur], x))
            branches.append(cur)
        cur = branches[0]
        for b in branches[1:]:
            cur = add(("join", tuple(sorted(target)), [cur, b]))
        top[t] = cur
    root = top["R"]
    m = sum(len(a) for a in adj) // 2
    if len(introduced) != m:
        raise VerifierError("nice decomposition introduced %d of %d edges"
                            % (len(introduced), m))
    if nice[root][1] != ():
        raise VerifierError("root bag not empty")
    return nice, root


def _canon(s):
    mp = {}
    out = []
    for x in s:
        if x == 0:
            out.append(0)
        else:
            if x not in mp:
                mp[x] = len(mp) + 1
            out.append(mp[x])
    return tuple(out)


def max_forest_dp(n, adj, W):
    """Exact max weight of an induced forest, with a maximiser, by DP over a
    nice tree decomposition.  State at a node: tuple aligned with the sorted
    bag, 0 = vertex not in the forest, k>0 = id of its connectivity class in
    the partial forest built from the subtree (canonical first-appearance
    labels).  Value = max weight of the partial forest."""
    bags, parent, nodes, width = tree_decomposition(n, adj)
    nice, root = nice_decomposition(n, adj, bags, parent, nodes)
    tables = [None] * len(nice)
    for idx, node in enumerate(nice):
        kind = node[0]
        if kind == "leaf":
            tables[idx] = {(): (0, None)}
            continue
        bag = node[1]
        if kind == "intro":
            c = node[2][0]
            v = node[3]
            p = bag.index(v)
            T = {}
            wv = W[v]
            for s, (val, _) in tables[c].items():
                T[s[:p] + (0,) + s[p:]] = (val, s)
                big = (max(s) if s else 0) + 1
                T[_canon(s[:p] + (big,) + s[p:])] = (val + wv, s)
            tables[idx] = T
        elif kind == "forget":
            c = node[2][0]
            v = node[3]
            cbag = nice[c][1]
            p = cbag.index(v)
            T = {}
            for s, (val, _) in tables[c].items():
                t = _canon(s[:p] + s[p + 1:])
                old = T.get(t)
                if old is None or val > old[0]:
                    T[t] = (val, s)
            tables[idx] = T
        elif kind == "edge":
            c = node[2][0]
            u, v = node[3]
            iu, iv = bag.index(u), bag.index(v)
            T = {}
            for s, (val, _) in tables[c].items():
                a, b = s[iu], s[iv]
                if a and b:
                    if a == b:
                        continue  # the edge would close a cycle
                    t = _canon(tuple(a if x == b else x for x in s))
                else:
                    t = s
                old = T.get(t)
                if old is None or val > old[0]:
                    T[t] = (val, s)
            tables[idx] = T
        elif kind == "join":
            c1, c2 = node[2]
            k = len(bag)
            groups = {}
            for s2, (val2, _) in tables[c2].items():
                mask = tuple(1 if x else 0 for x in s2)
                groups.setdefault(mask, []).append((s2, val2))
            wbag = [W[v] for v in bag]
            T = {}
            for s1, (val1, _) in tables[c1].items():
                mask = tuple(1 if x else 0 for x in s1)
                g = groups.get(mask)
                if not g:
                    continue
                wS = sum(wbag[i] for i in range(k) if s1[i])
                # union-find on positions, initialised with the classes of s1
                first = {}
                base = list(range(k))
                for i in range(k):
                    x = s1[i]
                    if x:
                        if x in first:
                            base[i] = first[x]
                        else:
                            first[x] = i
                for s2, val2 in g:
                    par = list(base)

                    def find(i):
                        while par[i] != i:
                            par[i] = par[par[i]]
                            i = par[i]
                        return i
                    ok = True
                    last = {}
                    for i in range(k):
                        x = s2[i]
                        if x:
                            if x in last:
                                ra, rb = find(last[x]), find(i)
                                if ra == rb:
                                    ok = False
                                    break
                                par[rb] = ra
                            last[x] = i
                    if not ok:
                        continue
                    t = _canon(tuple(find(i) + 1 if s1[i] else 0 for i in range(k)))
                    val = val1 + val2 - wS
                    old = T.get(t)
                    if old is None or val > old[0]:
                        T[t] = (val, (s1, s2))
            tables[idx] = T
        else:
            raise VerifierError("unknown nice node %r" % kind)
    rt = tables[root]
    if () not in rt:
        raise VerifierError("DP root table empty")
    best = rt[()][0]
    # reconstruct
    member = {}
    stack = [(root, ())]
    while stack:
        idx, s = stack.pop()
        node = nice[idx]
        kind = node[0]
        if kind == "leaf":
            continue
        back = tables[idx][s][1]
        if kind == "intro":
            # a vertex is introduced once per branch; all must agree
            inside = bool(s[node[1].index(node[3])])
            if member.setdefault(node[3], inside) != inside:
                raise VerifierError("inconsistent membership of %d" % node[3])
            stack.append((node[2][0], back))
        elif kind in ("forget", "edge"):
            stack.append((node[2][0], back))
        else:
            stack.append((node[2][0], back[0]))
            stack.append((node[2][1], back[1]))
    if sorted(member) != list(range(n)):
        raise VerifierError("reconstruction did not reach every vertex")
    F = sorted(v for v, inside in member.items() if inside)
    stats = {"td_width": width, "nice_nodes": len(nice),
             "max_states": max(len(t) for t in tables)}
    return best, F, stats


# ---------------------------------------------------------------------------
# Branch and bound (second, independent exact algorithm)
# ---------------------------------------------------------------------------

def _knapsack_ceil(items, need):
    """ceil of the fractional-knapsack minimum cost to collect `need` units;
    items = list of (cost>=0, value>=1)."""
    if need <= 0:
        return 0
    items = sorted(items, key=lambda it: Fraction(it[0], it[1]))
    acc = Fraction(0)
    for cost, val in items:
        if val >= need:
            acc += Fraction(cost * need, val)
            need = 0
            break
        acc += cost
        need -= val
    if need > 0:
        raise VerifierError("knapsack bound infeasible")
    return -((-acc.numerator) // acc.denominator)


def max_forest_bb(n, adj, W, node_limit=None):
    """Exact max weight induced forest by branch and bound.

    A node fixes some vertices IN (kept in a union-find; G[IN] is a forest)
    and some OUT; the rest are undecided.  Safe reductions, applied to a
    fixpoint at every node:
      * an undecided vertex with two edges into one IN tree must be OUT;
      * an undecided vertex of weight 0 may be put OUT (removing a vertex
        from a forest keeps it a forest and does not lower the weight);
      * an undecided vertex with residual degree <= 1 (edges to IN trees
        plus edges to undecided vertices) may be put IN (it can never lie on
        a cycle, and its weight is >= 0).
    Bound: weight(IN) + weight(undecided) - LB, where LB is a lower bound on
    the weight of undecided vertices that every completion must delete.  On
    the residual multigraph R (IN trees contracted to undeletable nodes,
    undecided vertices kept) any deletion set X must make R - X acyclic, so
    for every piece H of R, sum_{x in X cap H} (deg_H(x) - 1) >= m_H - n_H + 1
    (cyclomatic count), whence the fractional-knapsack bound; bounds of pieces
    whose undecided vertices are disjoint add up.  LB is the larger of
      (a) the knapsack bound summed over the connected components of R, and
      (b) a greedy packing of short cycles of R (disjoint in undecided
          vertices; each contributes its cheapest undecided vertex) plus the
          knapsack bound of what remains.
    Branching: the undecided vertex of largest residual degree, IN first."""
    best = [-1, None]
    stats = {"bb_nodes": 0}
    # static order: BFS from a maximum-degree vertex, neighbours by degree
    order = []
    seenv = set()
    start = max(range(n), key=lambda v: (len(adj[v]), -v)) if n else 0
    for s0 in [start] + list(range(n)):
        if s0 in seenv or s0 >= n:
            continue
        seenv.add(s0)
        q = deque([s0])
        while q:
            x = q.popleft()
            order.append(x)
            for y in sorted(adj[x], key=lambda y: (-len(adj[y]), y)):
                if y not in seenv:
                    seenv.add(y)
                    q.append(y)
    pos = {v: i for i, v in enumerate(order)}

    def find(par, x):
        while par[x] != x:
            x = par[x]
        return x

    def knap_components(nodes_und, supers, radj):
        """Sum over components of the knapsack bound on the piece induced
        by nodes_und (undecided) and supers (contracted trees, ids >= n)."""
        allowed = set(nodes_und) | supers
        seen = set()
        lb = 0
        for s in nodes_und:
            if s in seen:
                continue
            comp = [s]
            seen.add(s)
            st = [s]
            while st:
                x = st.pop()
                for y in radj[x]:
                    if y in allowed and y not in seen:
                        seen.add(y)
                        comp.append(y)
                        st.append(y)
            nn = len(comp)
            items = []
            mm = 0
            for x in comp:
                if x < n:
                    d = sum(1 for y in radj[x] if y in allowed)
                    # edges are counted from their undecided ends: an
                    # undecided-undecided edge twice, an undecided-tree once
                    mm += sum(1 for y in radj[x] if y in allowed and y >= n)
                    mm += sum(1 for y in radj[x] if y in allowed and y < n and y > x)
                    if d >= 2:
                        items.append((W[x], d - 1))
            need = mm - nn + 1
            if need > 0:
                lb += _knapsack_ceil(items, need)
        return lb

    def bound(status, par, und):
        radj = {}
        supers = set()
        for u in und:
            lst = []
            for y in adj[u]:
                if status[y] == 0:
                    lst.append(y)
                elif status[y] == 1:
                    r = n + find(par, y)
                    lst.append(r)
                    supers.add(r)
                    radj.setdefault(r, []).append(u)
            radj[u] = lst
        lb_a = knap_components(und, supers, radj)
        # (b) greedy short-cycle packing
        avail = set(und)
        rset = {x: set(v) for x, v in radj.items()}
        lb_b = 0
        deg = {u: len(radj[u]) for u in und}
        for u in sorted(und, key=lambda x: (deg[x], -W[x], x)):
            if u not in avail:
                continue
            nb = sorted(y for y in rset[u] if y in avail or y >= n)
            bestcyc = None
            for i in range(len(nb)):
                a = nb[i]
                for j in range(i + 1, len(nb)):
                    b = nb[j]
                    cands = []
                    if b in rset[a]:
                        cands.append([u, a, b])
                    common = (rset[a] & rset[b]) - {u}
                    for c in common:
                        if c in avail or c >= n:
                            cands.append([u, a, b, c])
                    for cyc in cands:
                        und_part = [x for x in cyc if x < n]
                        val = min(W[x] for x in und_part)
                        if bestcyc is None or val > bestcyc[0]:
                            bestcyc = (val, und_part)
            if bestcyc is not None:
                lb_b += bestcyc[0]
                avail -= set(bestcyc[1])
        rest = [u for u in und if u in avail]
        lb_b += knap_components(rest, supers, radj)
        return max(lb_a, lb_b)

    def rec(status, par, w_in):
        stats["bb_nodes"] += 1
        if node_limit is not None and stats["bb_nodes"] > node_limit:
            raise BBNodeLimit()
        changed = True
        while changed:
            changed = False
            for u in range(n):
                if status[u] != 0:
                    continue
                roots = [find(par, y) for y in adj[u] if status[y] == 1]
                if len(set(roots)) < len(roots) or W[u] == 0:
                    status[u] = 2
                    changed = True
                    continue
                d = len(roots) + sum(1 for y in adj[u] if status[y] == 0)
                if d <= 1:
                    for r in roots:
                        par[r] = u
                    status[u] = 1
                    w_in += W[u]
                    changed = True
        und = [u for u in range(n) if status[u] == 0]
        if not und:
            if w_in > best[0]:
                best[0] = w_in
                best[1] = [v for v in range(n) if status[v] == 1]
            return
        w_und = sum(W[u] for u in und)
        if w_in + w_und <= best[0]:
            return
        if best[0] >= 0 and w_in + w_und - bound(status, par, und) <= best[0]:
            return

        if BB_BRANCH == "static":
            v = min(und, key=lambda u: pos[u])
        else:
            def rdeg(u):
                return sum(1 for y in adj[u] if status[y] != 2)
            v = max(und, key=lambda u: (rdeg(u), W[u], -u))
        # IN branch (feasible: after the reductions v has no two edges into one tree)
        st1 = list(status)
        p1 = list(par)
        for y in adj[v]:
            if status[y] == 1:
                p1[find(p1, y)] = v
        st1[v] = 1
        rec(st1, p1, w_in + W[v])
        st2 = list(status)
        st2[v] = 2
        rec(st2, list(par), w_in)

    rec([0] * n, list(range(n)), 0)
    return best[0], sorted(best[1]), stats


# ---------------------------------------------------------------------------
# Main
# ---------------------------------------------------------------------------

def compute_max_forest(n, adj, W, method, info_only):
    """Returns (best, forest, stats), or None if skipped (info_only and wide).

    method: 'auto' (default): DP when the decomposition width is at most
    DP_AUTO_WIDTH, cross-checked by branch and bound with a node budget;
    branch and bound alone (no budget) for wider graphs.
    'dp', 'bb', 'both': force the algorithm(s); 'both' always runs both."""
    stats = {}
    _, _, _, width = tree_decomposition(n, adj)
    stats["td_width"] = width
    if info_only and width > INFO_RATIO_MAX_WIDTH:
        return None
    run_dp = method in ("dp", "both") or (method == "auto" and width <= DP_AUTO_WIDTH)
    run_bb = method in ("bb", "both", "auto")
    bb_limit = BB_CROSSCHECK_NODES if (method == "auto" and run_dp) else None
    import time
    LAST_TIMINGS.clear()
    res = None
    if run_dp:
        t0 = time.time()
        best, F, st = max_forest_dp(n, adj, W)
        LAST_TIMINGS["dp"] = time.time() - t0
        stats.update({"dp_" + k: v for k, v in st.items()})
        stats["dp_value"] = best
        res = (best, F)
    if run_bb:
        t0 = time.time()
        try:
            bestb, Fb, st = max_forest_bb(n, adj, W, node_limit=bb_limit)
            LAST_TIMINGS["bb"] = time.time() - t0
        except BBNodeLimit:
            LAST_TIMINGS["bb_aborted"] = time.time() - t0
            stats["bb_value"] = None
            stats["bb_note"] = "cross-check skipped: node budget %d exhausted" % bb_limit
        else:
            stats.update(st)
            stats["bb_value"] = bestb
            if not induces_forest(adj, Fb) or sum(W[v] for v in Fb) != bestb:
                raise VerifierError("branch and bound returned an inconsistent forest")
            if res is not None and res[0] != bestb:
                raise VerifierError("DP (%d) and branch and bound (%d) disagree"
                                    % (res[0], bestb))
            if res is None:
                res = (bestb, Fb)
    best, F = res
    if not induces_forest(adj, F):
        raise VerifierError("maximising set does not induce a forest")
    if sum(W[v] for v in F) != best:
        raise VerifierError("maximising forest weight mismatch")
    stats["algorithms"] = [x for x, on in (("dp", run_dp), ("bb", stats.get("bb_value") is not None)) if on]
    return best, F, stats


def verify_bytes(raw, threshold=THRESHOLD, method="auto"):
    v = {"status": None, "n": None, "m": None, "simple": None, "planar": None,
         "triangle_free": None, "total": None, "max_forest": None, "ratio": None,
         "threshold": frac_str(threshold), "margin": None,
         "forest_attaining_max": None,
         "witness_sha256": hashlib.sha256(raw).hexdigest(),
         "reasons": [], "certificates": {}}
    if threshold != THRESHOLD:
        v["TEST_THRESHOLD_NOT_SPEC"] = True
    try:
        try:
            n, E, Y = parse_witness(raw)
        except InvalidWitness as e:
            v["status"] = "INVALID"
            v["reasons"].append("parse: %s" % e)
            return v
        v["n"] = n
        v["m"] = len(E)
        simple, why, adj = check_simple(n, E)
        v["simple"] = simple
        if not simple:
            v["status"] = "INVALID"
            v["reasons"].append("not simple: %s" % why)
            return v
        if all(y == 0 for y in Y):
            v["status"] = "INVALID"
            v["reasons"].append("all weights are zero (y must be nonzero)")
            return v
        planar, pcert = planarity(n, adj)
        v["planar"] = planar
        if not planar:
            v["reasons"].append("not planar: contains a subdivision of %s" % pcert["kind"])
        v["certificates"]["planarity"] = pcert
        tri = find_triangle(n, adj)
        v["triangle_free"] = tri is None
        if tri is not None:
            v["reasons"].append("triangle %s" % tri)
            v["certificates"]["triangle"] = tri
        hyp_ok = planar and tri is None
        L, W = scale_weights(Y)
        total = sum(W)
        res = compute_max_forest(n, adj, W, method, info_only=not hyp_ok)
        if (hyp_ok and method == "auto" and Fraction(total, res[0]) > threshold
                and res[2]["algorithms"] != ["dp", "bb"]):
            # a would-be violation is always confirmed by both algorithms
            # run to completion (no node budget, DP at any width)
            res = compute_max_forest(n, adj, W, "both", info_only=False)
            res[2]["note"] = "violation re-checked by DP and branch and bound"
        if res is not None:
            best, F, stats = res
            ratio = Fraction(total, best)
            v["total"] = frac_str(Fraction(total, L))
            v["max_forest"] = frac_str(Fraction(best, L))
            v["ratio"] = frac_str(ratio)
            v["margin"] = frac_str(ratio - threshold)
            v["forest_attaining_max"] = F
            v["certificates"]["max_forest"] = stats
            v["certificates"]["scale"] = str(L)
        else:
            v["total"] = frac_str(Fraction(total, L))
            v["reasons"].append("ratio not computed (hypotheses fail and graph is wide)")
        if not hyp_ok:
            v["status"] = "INVALID"
        elif Fraction(total, best) > threshold:
            v["status"] = "VIOLATED"
        else:
            v["status"] = "NOT_VIOLATED"
        return v
    except Exception as e:  # any internal failure is an ERROR, never a verdict
        v["status"] = "ERROR"
        v["reasons"].append("%s: %s" % (type(e).__name__, e))
        return v


def main(argv):
    args = argv[1:]
    method = "auto"
    threshold = THRESHOLD
    verbose = False
    paths = []
    i = 0
    while i < len(args):
        a = args[i]
        if a == "--method":
            method = args[i + 1]
            i += 2
            if method not in ("auto", "dp", "bb", "both"):
                print("bad --method", file=sys.stderr)
                return 2
            continue
        if a == "--test-threshold":
            threshold = parse_rational(args[i + 1])
            i += 2
            continue
        if a == "--verbose":
            verbose = True
            i += 1
            continue
        paths.append(a)
        i += 1
    if len(paths) != 1:
        print(__doc__, file=sys.stderr)
        return 2
    with open(paths[0], "rb") as fh:
        raw = fh.read()
    v = verify_bytes(raw, threshold=threshold, method=method)
    if not verbose:
        pc = v["certificates"].get("planarity")
        if pc and pc.get("type") == "embedding":
            pc = dict(pc)
            pc.pop("rotation", None)
            v["certificates"]["planarity"] = pc
    print(json.dumps(v, sort_keys=False))
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv))
