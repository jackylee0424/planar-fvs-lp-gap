#!/usr/bin/env python3
"""Verifier A for the BIP part of Goemans-Williamson Conjecture 8
(odd-cycle transversal LP gap in weighted planar graphs).  See ../SPEC.md.

    python verify.py witness.json [--method both|dp|bb] [--test-threshold p/q]

Prints exactly one JSON verdict on stdout.  Standard library only; every
quantity that decides the verdict is an exact integer or Fraction.

Components
  * strict parser (no floats, no unknown or duplicate keys);
  * simplicity (no loops, no repeated edges);
  * planarity, certified both ways: DMP embedding of each biconnected
    block, merged into a rotation system that is checked independently
    (each rotation a cyclic order of N(v); face tracing; V - E + F = 2 per
    component).  Non-planar: an edge-minimal non-planar subgraph checked
    directly to be a subdivision of K5 or K3,3.  (Adapted from
    targets/bkkp-vaf/verifier-a, re-read; see LOG.md.)
  * B(w) = max weight of a vertex set inducing a bipartite subgraph, by two
    exact methods that must agree:
      (1) dynamic programming over a tree decomposition (bucket / variable
          elimination along a min-fill order).  Each vertex takes a value
          in {out, in with colour 0, in with colour 1}; factors are the
          vertex weights and, for every edge, "not both in with the same
          colour".  An assignment satisfies all edge factors iff its "in"
          set S is properly 2-coloured by it, and S is bipartite iff such a
          colouring exists, so B(w) = max over assignments.  Absolute
          colours make component/parity bookkeeping unnecessary (LOG.md).
      (2) branch and bound on bitmasks (include / exclude), with forced
          exclusions and a weighted odd-cycle packing lower bound on the
          deletion cost.
    The maximising set and an explicit 2-colouring are re-checked.
  * LP feasibility: minimum x-weight odd cycle.  Bipartite double cover
    (v,p), arc (u,p)->(v,1-p) of weight (x_u + x_v)/2, exact Dijkstra from
    (s,0) to (s,1) for every s.  This gives the lightest odd closed walk
    through s; any odd closed walk contains an odd cycle on a sub-multiset
    of its vertices, which (x >= 0) weighs no more; cycles are walks.  So
    min over s = min x-weight odd cycle.  The cycle is extracted and
    re-checked to be an odd cycle of G with that weight.
"""

import hashlib
import heapq
import json
import random
import sys
from collections import deque
from fractions import Fraction

THRESHOLD = Fraction(3, 2)
CLAIM = "gw-bip-violation"
ALLOWED_KEYS = {"claim", "n", "edges", "weights", "lp_point", "note"}
REQUIRED_KEYS = {"claim", "n", "edges", "weights", "lp_point"}
# B(w) for a non-planar input is informational only; skip it above these.
NONPLANAR_B_MAX_N = 24
NONPLANAR_B_MAX_WIDTH = 9
# The DP costs about 3^(width+1) per bucket; refuse (ERROR) above this.
DP_MAX_WIDTH = 13

sys.setrecursionlimit(10000)


class InvalidWitness(Exception):
    pass


class VerifierError(Exception):
    pass


def fstr(x):
    x = Fraction(x)
    return str(x.numerator) if x.denominator == 1 else "%d/%d" % (x.numerator, x.denominator)


# ---------------------------------------------------------------------------
# Parsing
# ---------------------------------------------------------------------------

def _reject_float(s):
    raise InvalidWitness("JSON float %s not allowed" % s)


def _reject_constant(s):
    raise InvalidWitness("JSON constant %s not allowed" % s)


def _no_dup(pairs):
    d = {}
    for k, v in pairs:
        if k in d:
            raise InvalidWitness("duplicate key %r" % k)
        d[k] = v
    return d


def _is_int(x):
    return isinstance(x, int) and not isinstance(x, bool)


def _digits(p):
    return p != "" and all("0" <= c <= "9" for c in p) and (len(p) == 1 or p[0] != "0")


def parse_nonneg_rational(s, what, integer=False):
    """'p' or 'p/q' with decimal digits, no sign, no leading zeros, q > 0."""
    if not isinstance(s, str):
        raise InvalidWitness("%s %r is not a string" % (what, s))
    parts = s.split("/")
    if len(parts) > (1 if integer else 2) or not all(_digits(p) for p in parts):
        raise InvalidWitness("%s %r is not a non-negative %s" %
                             (what, s, "integer" if integer else "rational p/q"))
    if len(parts) == 2 and int(parts[1]) == 0:
        raise InvalidWitness("%s %r has zero denominator" % (what, s))
    return Fraction(int(parts[0]), int(parts[1]) if len(parts) == 2 else 1)


def parse_witness(raw):
    try:
        text = raw.decode("utf-8")
    except UnicodeDecodeError:
        raise InvalidWitness("witness is not UTF-8")
    try:
        obj = json.loads(text, object_pairs_hook=_no_dup,
                         parse_float=_reject_float, parse_constant=_reject_constant)
    except ValueError as e:
        if isinstance(e, InvalidWitness):
            raise
        raise InvalidWitness("bad JSON: %s" % e)
    if not isinstance(obj, dict):
        raise InvalidWitness("top level is not an object")
    if set(obj) - ALLOWED_KEYS:
        raise InvalidWitness("unknown keys %s" % sorted(set(obj) - ALLOWED_KEYS))
    if REQUIRED_KEYS - set(obj):
        raise InvalidWitness("missing keys %s" % sorted(REQUIRED_KEYS - set(obj)))
    if obj["claim"] != CLAIM:
        raise InvalidWitness("claim must be %r" % CLAIM)
    if "note" in obj and not isinstance(obj["note"], str):
        raise InvalidWitness("note must be a string")
    n = obj["n"]
    if not _is_int(n) or n < 1:
        raise InvalidWitness("n must be a positive integer")
    if not isinstance(obj["edges"], list):
        raise InvalidWitness("edges must be a list")
    E = []
    for e in obj["edges"]:
        if not (isinstance(e, list) and len(e) == 2 and all(_is_int(t) for t in e)):
            raise InvalidWitness("edge %r is not a pair of integers" % (e,))
        if not all(0 <= t < n for t in e):
            raise InvalidWitness("edge %r out of range 0..n-1" % (e,))
        E.append((e[0], e[1]))
    for key in ("weights", "lp_point"):
        if not isinstance(obj[key], list) or len(obj[key]) != n:
            raise InvalidWitness("%s must be a list of length n" % key)
    W = [int(parse_nonneg_rational(s, "weight", integer=True)) for s in obj["weights"]]
    X = [parse_nonneg_rational(s, "lp_point entry") for s in obj["lp_point"]]
    return n, E, W, X


def check_simple(n, E):
    adj = [set() for _ in range(n)]
    for u, v in E:
        if u == v:
            return False, "self-loop at %d" % u, None
        if v in adj[u]:
            return False, "repeated edge {%d,%d}" % (min(u, v), max(u, v)), None
        adj[u].add(v)
        adj[v].add(u)
    return True, None, adj


# ---------------------------------------------------------------------------
# Planarity (DMP embedding + Euler check, or Kuratowski subgraph)
# ---------------------------------------------------------------------------

def biconnected_blocks(n, adj):
    """Edge lists of the biconnected blocks (iterative Hopcroft-Tarjan)."""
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
                    low[v] = min(low[v], index[w])
            if advanced:
                continue
            stack.pop()
            if stack:
                u = stack[-1][0]
                low[u] = min(low[u], low[v])
                if low[v] >= index[u]:
                    block = []
                    while True:
                        e = estack.pop()
                        block.append(e)
                        if e == (u, v):
                            break
                    blocks.append(block)
    seen = set()
    for b in blocks:
        for u, v in b:
            k = (min(u, v), max(u, v))
            if k in seen:
                raise VerifierError("edge in two blocks")
            seen.add(k)
    if len(seen) != sum(len(a) for a in adj) // 2:
        raise VerifierError("block decomposition misses edges")
    return blocks


def _some_cycle(adj, root):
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
                return pa + pb[-2::-1]
    raise VerifierError("no cycle in a 2-connected block")


def dmp_embed_block(block_edges):
    """Oriented faces of a planar embedding of a 2-connected block, or None
    when DMP gets stuck (a fragment with no admissible face)."""
    adj = {}
    for u, v in block_edges:
        adj.setdefault(u, set()).add(v)
        adj.setdefault(v, set()).add(u)
    verts = sorted(adj)
    cyc = _some_cycle(adj, verts[0])
    emb_v = set(cyc)
    emb_e = set((min(cyc[i], cyc[i - 1]), max(cyc[i], cyc[i - 1])) for i in range(len(cyc)))
    faces = [list(cyc), list(reversed(cyc))]
    all_e = set((min(u, v), max(u, v)) for u, v in block_edges)
    while len(emb_e) < len(all_e):
        frags = []
        for e in sorted(all_e - emb_e):
            if e[0] in emb_v and e[1] in emb_v:
                frags.append((frozenset(e), "chord", e))
        seen = set()
        for s in verts:
            if s in emb_v or s in seen:
                continue
            comp = {s}
            seen.add(s)
            q = deque([s])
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
                raise VerifierError("fragment with < 2 attachments in a block")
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
        faces[fi] = f[:j + 1] + path[-2:0:-1]
        faces.append(f[j:] + [f[0]] + path[1:-1])
        for k in range(len(path) - 1):
            emb_e.add((min(path[k], path[k + 1]), max(path[k], path[k + 1])))
        emb_v.update(path)
    return faces


def _rotation_from_faces(faces):
    """sigma_v(u) = w for consecutive u -> v -> w on an oriented face."""
    sigma = {}
    for f in faces:
        L = len(f)
        for i in range(L):
            u, v, w = f[i - 1], f[i], f[(i + 1) % L]
            d = sigma.setdefault(v, {})
            if u in d:
                raise VerifierError("dart used twice")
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


def dmp_rotation(n, adj):
    """Rotation system of a planar embedding, or None (DMP says non-planar).
    Unverified here; planarity() certifies either answer."""
    m = sum(len(a) for a in adj) // 2
    if n >= 3 and m > 3 * n - 6:
        return None
    rotation = {v: [] for v in range(n)}
    for b in biconnected_blocks(n, adj):
        if len(b) == 1:
            u, v = b[0]
            rotation[u].append(v)
            rotation[v].append(u)
            continue
        faces = dmp_embed_block(b)
        if faces is None:
            return None
        for v, seq in _rotation_from_faces(faces).items():
            rotation[v].extend(seq)
    return rotation


def check_rotation_system(n, adj, rotation):
    """Independent check: rotation is a genus-0 embedding of the graph.
    Returns (faces, components); raises VerifierError otherwise."""
    nxt = {}
    for v in range(n):
        seq = rotation[v]
        if len(seq) != len(set(seq)) or set(seq) != adj[v]:
            raise VerifierError("rotation at %d is not a cyclic order of N(v)" % v)
        for i, u in enumerate(seq):
            nxt[(v, u)] = seq[(i + 1) % len(seq)]
    face_of = {}
    nf = 0
    for u in range(n):
        for v in adj[u]:
            if (u, v) in face_of:
                continue
            d = (u, v)
            while d not in face_of:
                face_of[d] = nf
                a, b = d
                d = (b, nxt[(b, a)])
            if d != (u, v):
                raise VerifierError("face tracing is not a permutation")
            nf += 1
    comp = [-1] * n
    nc = 0
    for s in range(n):
        if comp[s] == -1:
            comp[s] = nc
            stack = [s]
            while stack:
                x = stack.pop()
                for y in adj[x]:
                    if comp[y] == -1:
                        comp[y] = nc
                        stack.append(y)
            nc += 1
    V = [0] * nc
    E2 = [0] * nc
    F = [0] * nc
    for v in range(n):
        V[comp[v]] += 1
        E2[comp[v]] += len(adj[v])
    fc = {}
    for (u, _), fid in face_of.items():
        fc[fid] = comp[u]
    for c in fc.values():
        F[c] += 1
    for c in range(nc):
        Ec = E2[c] // 2
        Fc = F[c] if Ec else 1
        if V[c] - Ec + Fc != 2:
            raise VerifierError("Euler check failed in a component")
    return nf, nc


def _adj(n, edges):
    a = [set() for _ in range(n)]
    for u, v in edges:
        a[u].add(v)
        a[v].add(u)
    return a


def check_kuratowski(n, edges):
    """Check directly that `edges` form a subdivision of K5 or K3,3."""
    adj = _adj(n, edges)
    used = [v for v in range(n) if adj[v]]
    deg = {v: len(adj[v]) for v in used}
    if any(d < 2 for d in deg.values()):
        raise VerifierError("Kuratowski candidate has a degree-1 vertex")
    branch = sorted(v for v in used if deg[v] >= 3)
    bset = set(branch)
    seen = set()
    pairs = []
    for b in branch:
        for first in sorted(adj[b]):
            if (min(b, first), max(b, first)) in seen:
                continue
            prev, cur = b, first
            seen.add((min(b, first), max(b, first)))
            while cur not in bset:
                nb = [x for x in adj[cur] if x != prev]
                if len(nb) != 1:
                    raise VerifierError("bad subdivision path")
                prev, cur = cur, nb[0]
                seen.add((min(prev, cur), max(prev, cur)))
            if cur == b:
                raise VerifierError("subdivision path is a loop")
            pairs.append((min(b, cur), max(b, cur)))
    if len(seen) != len(edges):
        raise VerifierError("Kuratowski candidate has extra edges")
    if len(set(pairs)) != len(pairs):
        raise VerifierError("parallel branch paths")
    ps = set(pairs)
    if len(branch) == 5 and all(deg[v] == 4 for v in branch) and len(ps) == 10:
        return "K5", branch
    if len(branch) == 6 and all(deg[v] == 3 for v in branch) and len(ps) == 9:
        sb = sorted(set(x for p in pairs if branch[0] in p for x in p) - {branch[0]})
        sa = sorted(bset - set(sb))
        if len(sa) == 3 and len(sb) == 3 and \
                all((min(a, b), max(a, b)) in ps for a in sa for b in sb):
            return "K3,3", sa + sb
    raise VerifierError("candidate is not a subdivision of K5 or K3,3")


def planarity(n, adj):
    """(planar, certificate); both answers certified."""
    rot = dmp_rotation(n, adj)
    if rot is not None:
        nf, nc = check_rotation_system(n, adj, rot)
        return True, {"type": "embedding",
                      "check": "rotation system, V-E+F=2 in each of %d components" % nc,
                      "faces": nf, "rotation": [rot[v] for v in range(n)]}
    keep = sorted((u, v) for u in range(n) for v in adj[u] if u < v)
    for e in list(keep):
        trial = [f for f in keep if f != e]
        if dmp_rotation(n, _adj(n, trial)) is None:
            keep = trial
    kind, branch = check_kuratowski(n, keep)
    return False, {"type": "kuratowski", "kind": kind, "branch_vertices": branch,
                   "edges": [list(e) for e in keep]}


# ---------------------------------------------------------------------------
# B(w) method 1: DP over a tree decomposition (bucket elimination)
# ---------------------------------------------------------------------------
# Variable values: 0 = out, 1 = in with colour 0, 2 = in with colour 1.

def min_fill_order(n, adj, tries=32):
    """Min-fill elimination order (best of several seeded tie-breaks).  Any
    order is correct; the order only affects the running time."""
    rng = random.Random(8)
    best = None
    for t in range(tries + 1):
        prio = [0] * n if t == 0 else [rng.random() for _ in range(n)]
        g = [set(a) for a in adj]
        alive = set(range(n))
        order = []
        cost = 0
        width = 0
        while alive:
            bk = None
            for v in alive:
                nb = list(g[v])
                fill = sum(1 for i in range(len(nb)) for j in range(i + 1, len(nb))
                           if nb[j] not in g[nb[i]])
                key = (fill, len(nb), prio[v], v)
                if bk is None or key < bk:
                    bk = key
            v = bk[3]
            nb = list(g[v])
            for a in nb:
                g[a].update(nb)
                g[a].discard(a)
                g[a].discard(v)
            alive.discard(v)
            order.append(v)
            width = max(width, len(nb))
            cost += 3 ** (len(nb) + 1)
        if best is None or (width, cost) < best[0]:
            best = ((width, cost), order)
    return best[1], best[0][0]


def _broadcast(scope, vals, target):
    """Table `vals` over `scope` (digit i of the index = value of scope[i],
    base 3) expanded to a list over `target` (a superset)."""
    pos = {x: i for i, x in enumerate(scope)}
    proj = [0]
    for x in target:
        st = 3 ** pos[x] if x in pos else 0
        proj = [p + d * st for d in range(3) for p in proj]
    return [vals[p] for p in proj]


def max_bipartite_dp(n, adj, W, order=None):
    """Exact B(w) with a maximising assignment, by variable elimination."""
    if order is None:
        order, _ = min_fill_order(n, adj)
    if sorted(order) != list(range(n)):
        raise VerifierError("bad elimination order")
    pos = {v: i for i, v in enumerate(order)}
    NEG = -(sum(W) + 1)  # any conflicting assignment scores < 0 <= "out"
    buckets = [[] for _ in range(n)]

    def place(scope, vals):
        if scope:
            buckets[min(pos[x] for x in scope)].append((scope, vals))
        else:
            const.append(vals[0])

    const = []
    for v in range(n):
        place((v,), [0, W[v], W[v]])
    edge_tab = [0, 0, 0, 0, NEG, 0, 0, 0, NEG]  # index a + 3b: a == b != 0
    for u in range(n):
        for v in adj[u]:
            if u < v:
                place((u, v), edge_tab)
    argmax = {}
    for v in order:
        fs = buckets[pos[v]]
        rest = sorted(set(x for sc, _ in fs for x in sc) - {v})
        target = [v] + rest
        tot = [0] * (3 ** len(target))
        for sc, vals in fs:
            b = _broadcast(sc, vals, target)
            tot = [a + c for a, c in zip(tot, b)]
        msg = []
        arg = []
        for s in range(3 ** len(rest)):
            t0, t1, t2 = tot[3 * s], tot[3 * s + 1], tot[3 * s + 2]
            if t0 >= t1 and t0 >= t2:
                msg.append(t0)
                arg.append(0)
            elif t1 >= t2:
                msg.append(t1)
                arg.append(1)
            else:
                msg.append(t2)
                arg.append(2)
        argmax[v] = (rest, arg)
        place(tuple(rest), msg)
    value = sum(const)
    val = {}
    for v in reversed(order):
        rest, arg = argmax[v]
        idx = sum(val[x] * 3 ** i for i, x in enumerate(rest))
        val[v] = arg[idx]
    S = sorted(v for v in range(n) if val[v])
    colour = {v: val[v] - 1 for v in S}
    return value, S, colour


# ---------------------------------------------------------------------------
# B(w) method 2: branch and bound on bitmasks
# ---------------------------------------------------------------------------

def _bits(m):
    while m:
        b = m & -m
        yield b.bit_length() - 1
        m ^= b


def _odd_cycle_in(mask, nbr):
    """Vertex mask of some odd cycle of G[mask] (BFS layering), or 0."""
    rem = mask
    while rem:
        r = (rem & -rem).bit_length() - 1
        par = {r: -1}
        dep = {r: 0}
        layer = [r]
        seen = 1 << r
        while layer:
            nxt = []
            for v in layer:
                nv = nbr[v] & mask
                same = 0
                for u in _bits(nv & seen):
                    if dep[u] == dep[v]:
                        same = u + 1
                        break
                if same:
                    a, b = v, same - 1
                    cyc = (1 << a) | (1 << b)
                    while a != b:
                        a, b = par[a], par[b]
                        cyc |= (1 << a) | (1 << b)
                    return cyc
                for u in _bits(nv & ~seen):
                    par[u] = v
                    dep[u] = dep[v] + 1
                    seen |= 1 << u
                    nxt.append(u)
            layer = nxt
        rem &= ~seen
    return 0


def _colour_classes(S, nbr):
    """For bipartite G[S]: list of (colour-0 mask, colour-1 mask) per
    component, or None if G[S] is not bipartite."""
    out = []
    rem = S
    while rem:
        r = (rem & -rem).bit_length() - 1
        c = [1 << r, 0]
        frontier = 1 << r
        side = 0
        while frontier:
            new = 0
            for v in _bits(frontier):
                new |= nbr[v]
            new &= S
            if new & c[side]:
                return None
            side ^= 1
            new &= ~c[side]
            c[side] |= new
            frontier = new
        out.append((c[0], c[1]))
        rem &= ~(c[0] | c[1])
    return out


def max_bipartite_bb(n, adj, W):
    """Exact B(w) with a maximiser; also returns the number of nodes."""
    nbr = [sum(1 << u for u in adj[v]) for v in range(n)]
    best = [-1, 0]
    stats = {"nodes": 0}

    def wsum(m):
        return sum(W[v] for v in _bits(m))

    def rec(S, U, wS):
        stats["nodes"] += 1
        cls = _colour_classes(S, nbr)
        if cls is None:
            return
        # forced exclusions: u sees both colours of one component of S
        for u in _bits(U):
            N = nbr[u] & S
            if N and any((N & c0) and (N & c1) for c0, c1 in cls):
                U &= ~(1 << u)
        wU = wsum(U)
        if wS + wU <= best[0]:
            return
        R = S | U
        first = _odd_cycle_in(R, nbr)
        if not first:
            best[0], best[1] = wS + wU, R
            return
        # weighted odd-cycle packing: each odd cycle of G[S + {u : res > 0}]
        # must lose an undecided vertex; charge it the least residual weight
        res = {u: W[u] for u in _bits(U)}
        live = S | sum(1 << u for u in res if res[u] > 0)
        lb = 0
        cyc = first if first & ~live == 0 else _odd_cycle_in(live, nbr)
        while cyc and wS + wU - lb > best[0]:
            us = [u for u in _bits(cyc & U)]
            c = min(res[u] for u in us)
            lb += c
            for u in us:
                res[u] -= c
                if res[u] == 0:
                    live &= ~(1 << u)
            cyc = _odd_cycle_in(live, nbr)
        if wS + wU - lb <= best[0]:
            return
        cand = [u for u in _bits(first & U)]
        u = max(cand, key=lambda x: (bin(nbr[x] & R).count("1"), W[x], -x))
        rec(S | (1 << u), U & ~(1 << u), wS + W[u])
        rec(S, U & ~(1 << u), wS)

    rec(0, (1 << n) - 1, 0)
    S = sorted(_bits(best[1]))
    return best[0], S, stats["nodes"]


# ---------------------------------------------------------------------------
# Independent re-checks
# ---------------------------------------------------------------------------

def two_colouring(adj, S):
    """BFS 2-colouring of G[S] as {v: 0/1}, or None if not bipartite."""
    Ss = set(S)
    col = {}
    for s in sorted(Ss):
        if s in col:
            continue
        col[s] = 0
        q = deque([s])
        while q:
            v = q.popleft()
            for u in adj[v]:
                if u in Ss:
                    if u not in col:
                        col[u] = 1 - col[v]
                        q.append(u)
                    elif col[u] == col[v]:
                        return None
    return col


def is_proper(adj, S, colour):
    Ss = set(S)
    return set(colour) == Ss and all(colour[u] in (0, 1) for u in Ss) and \
        all(colour[u] != colour[v] for u in Ss for v in adj[u] if v in Ss)


# ---------------------------------------------------------------------------
# LP feasibility: minimum x-weight odd cycle
# ---------------------------------------------------------------------------

def min_odd_cycle(n, adj, X):
    """(weight, cycle) of a minimum x-weight odd cycle, or (None, None) if G
    is bipartite."""
    D = 1
    for x in X:
        D = D * x.denominator // _gcd(D, x.denominator)
    Xi = [int(x * D) for x in X]
    best = None
    for s in range(n):
        # Dijkstra on the double cover; state (v, p) encoded 2v + p
        dist = {2 * s: 0}
        prev = {2 * s: None}
        done = set()
        h = [(0, 2 * s)]
        goal = 2 * s + 1
        while h:
            d, st = heapq.heappop(h)
            if st in done:
                continue
            done.add(st)
            if st == goal:
                break
            v, p = st >> 1, st & 1
            for u in adj[v]:
                t = 2 * u + (1 - p)
                nd = d + Xi[v] + Xi[u]
                if t not in dist or nd < dist[t]:
                    dist[t] = nd
                    prev[t] = st
                    heapq.heappush(h, (nd, t))
        if goal not in done:
            continue
        if best is None or dist[goal] < best[0]:
            walk = []
            st = goal
            while st is not None:
                walk.append(st >> 1)
                st = prev[st]
            best = (dist[goal], walk[::-1])
    if best is None:
        return None, None
    d, walk = best
    if d % 2:
        raise VerifierError("odd doubled walk weight")
    wval = Fraction(d // 2, D)
    if len(walk) % 2 != 0 or walk[0] != walk[-1]:
        raise VerifierError("double-cover path is not an odd closed walk")
    cyc = odd_cycle_from_walk(walk)
    # re-check the certificate from scratch
    k = len(cyc)
    if k < 3 or k % 2 == 0 or len(set(cyc)) != k or \
            any(cyc[(i + 1) % k] not in adj[cyc[i]] for i in range(k)):
        raise VerifierError("extracted cycle is not an odd cycle")
    if sum(X[v] for v in cyc) != wval:
        raise VerifierError("odd cycle weight differs from the walk minimum")
    return wval, cyc


def odd_cycle_from_walk(walk):
    """Odd cycle (vertex list) inside a closed walk of odd length."""
    seq = walk[:-1]
    while True:
        first = {}
        rep = None
        for j, v in enumerate(seq):
            if v in first:
                rep = (first[v], j)
                break
            first[v] = j
        if rep is None:
            return seq
        i, j = rep
        inner = seq[i:j]              # closed walk of length j - i
        outer = seq[:i] + seq[j:]     # closed walk of length len - (j - i)
        seq = inner if (j - i) % 2 else outer


def _gcd(a, b):
    while b:
        a, b = b, a % b
    return a


# ---------------------------------------------------------------------------
# Main
# ---------------------------------------------------------------------------

def compute_B(n, adj, W, method):
    res = {}
    if method in ("dp", "both"):
        order, width = min_fill_order(n, adj)
        if width > DP_MAX_WIDTH:
            raise VerifierError("elimination width %d > %d: DP too large" % (width, DP_MAX_WIDTH))
        v, S, col = max_bipartite_dp(n, adj, W, order)
        if not is_proper(adj, S, col) or sum(W[u] for u in S) != v:
            raise VerifierError("DP maximiser fails its re-check")
        res["dp"] = (v, S)
    if method in ("bb", "both"):
        v, S, nodes = max_bipartite_bb(n, adj, W)
        if two_colouring(adj, S) is None or sum(W[u] for u in S) != v:
            raise VerifierError("B&B maximiser fails its re-check")
        res["bb"] = (v, S)
        res["bb_nodes"] = nodes
    vals = set(r[0] for k, r in res.items() if k in ("dp", "bb"))
    if len(vals) != 1:
        raise VerifierError("B(w) methods disagree: %s" %
                            {k: r[0] for k, r in res.items() if k in ("dp", "bb")})
    B = vals.pop()
    S = res["dp"][1] if "dp" in res else res["bb"][1]
    col = two_colouring(adj, S)
    if col is None or not is_proper(adj, S, col):
        raise VerifierError("maximising set is not bipartite")
    return B, S, col, res.get("bb_nodes")


def verify(raw, method="both", threshold=THRESHOLD):
    v = {"status": None, "claim": CLAIM, "threshold": fstr(threshold),
         "witness_sha256": hashlib.sha256(raw).hexdigest(), "method": method}
    try:
        n, E, W, X = parse_witness(raw)
    except InvalidWitness as e:
        v.update(status="INVALID", reason="parse: %s" % e)
        return v
    v["n"] = n
    v["m"] = len(E)
    simple, why, adj = check_simple(n, E)
    v["simple"] = simple
    if not simple:
        v.update(status="INVALID", reason="not simple: %s" % why, planar=None)
        return v
    planar, cert = planarity(n, adj)
    v["planar"] = planar
    v["planarity_certificate"] = cert
    total = sum(W)
    v["total"] = fstr(total)
    if planar or (n <= NONPLANAR_B_MAX_N and
                  min_fill_order(n, adj, tries=0)[1] <= NONPLANAR_B_MAX_WIDTH):
        B, S, col, nodes = compute_B(n, adj, W, method)
        v["max_bipartite"] = fstr(B)
        v["max_bipartite_set"] = S
        v["max_bipartite_colouring"] = [col[u] for u in S]
        v["bb_nodes"] = nodes
        tau = total - B
        v["tau"] = fstr(tau)
    else:
        tau = None
        v["max_bipartite"] = v["tau"] = None
    mw, cyc = min_odd_cycle(n, adj, X)
    v["min_odd_cycle_weight"] = None if mw is None else fstr(mw)
    v["min_odd_cycle"] = cyc
    lp_feasible = mw is None or mw >= 1
    v["lp_feasible"] = lp_feasible
    lpv = sum(Fraction(W[u]) * X[u] for u in range(n))
    v["lp_value"] = fstr(lpv)
    gap = None if tau is None or lpv == 0 else Fraction(tau) / lpv
    v["gap"] = None if gap is None else fstr(gap)
    if not planar:
        v.update(status="INVALID", reason="not planar (%s subdivision)" % cert["kind"])
    elif not lp_feasible:
        v.update(status="INVALID", reason="lp_point infeasible: odd cycle of x-weight %s < 1"
                 % fstr(mw))
    elif gap is not None and gap > threshold:
        v.update(status="VIOLATED", reason="gap %s > %s" % (fstr(gap), fstr(threshold)))
    else:
        v.update(status="NOT_VIOLATED",
                 reason="gap undefined (lp_value 0)" if gap is None
                 else "gap %s <= %s" % (fstr(gap), fstr(threshold)))
    return v


def main(argv):
    args = argv[1:]
    method = "both"
    threshold = THRESHOLD
    path = None
    i = 0
    while i < len(args):
        a = args[i]
        if a == "--method" and i + 1 < len(args) and args[i + 1] in ("both", "dp", "bb"):
            method = args[i + 1]
            i += 2
        elif a == "--test-threshold" and i + 1 < len(args):
            try:
                threshold = parse_nonneg_rational(args[i + 1], "threshold")
            except InvalidWitness as e:
                print(json.dumps({"status": "ERROR", "reason": "bad threshold: %s" % e}))
                return 2
            i += 2
        elif path is None and not a.startswith("--"):
            path = a
            i += 1
        else:
            print(json.dumps({"status": "ERROR", "reason": "usage: verify.py witness.json "
                              "[--method both|dp|bb] [--test-threshold p/q]"}))
            return 2
    try:
        with open(path, "rb") as fh:
            raw = fh.read()
        verdict = verify(raw, method, threshold)
    except Exception as e:  # noqa: BLE001 - any failure is an ERROR verdict
        verdict = {"status": "ERROR", "reason": "%s: %s" % (type(e).__name__, e)}
    print(json.dumps(verdict, sort_keys=True))
    return 0 if verdict["status"] != "ERROR" else 1


if __name__ == "__main__":
    sys.exit(main(sys.argv))
