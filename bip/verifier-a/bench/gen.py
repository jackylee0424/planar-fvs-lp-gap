"""Planar test-instance generators (planar by construction)."""

import json
import random
from fractions import Fraction


def random_triangulation(n, rng, flips=None):
    """Random maximal planar graph: stacked insertions into random faces,
    then random edge flips (a flip keeps a triangulation planar)."""
    if n < 3:
        return [(0, 1)] if n == 2 else []
    faces = {(0, 1, 2), (0, 2, 1)}
    for v in range(3, n):
        f = rng.choice(sorted(faces))
        faces.discard(f)
        a, b, c = f
        faces.update({(a, b, v), (b, c, v), (c, a, v)})
    edges = set()
    for a, b, c in faces:
        for u, w in ((a, b), (b, c), (c, a)):
            edges.add((min(u, w), max(u, w)))
    if flips is None:
        flips = 4 * n
    for _ in range(flips):
        u, w = rng.choice(sorted(edges))
        f1 = next(f for f in faces if _has_dart(f, u, w))
        f2 = next(f for f in faces if _has_dart(f, w, u))
        c = _third(f1, u, w)
        d = _third(f2, w, u)
        if c == d or (min(c, d), max(c, d)) in edges:
            continue
        deg_u = sum(1 for e in edges if u in e)
        deg_w = sum(1 for e in edges if w in e)
        if deg_u <= 3 or deg_w <= 3:
            continue
        faces.discard(f1)
        faces.discard(f2)
        edges.discard((min(u, w), max(u, w)))
        edges.add((min(c, d), max(c, d)))
        # f1 = (u, w, c) oriented, f2 = (w, u, d): new faces (c, u, d), (d, w, c)
        faces.update({(c, u, d), (d, w, c)})
    return sorted(edges)


def _has_dart(f, u, w):
    return any(f[i] == u and f[(i + 1) % 3] == w for i in range(3))


def _third(f, u, w):
    return next(x for x in f if x != u and x != w)


def random_planar(n, rng, keep=0.8):
    E = random_triangulation(n, rng)
    return [e for e in E if rng.random() < keep]


def grid(r, c, diag=False):
    idx = lambda i, j: i * c + j
    E = []
    for i in range(r):
        for j in range(c):
            if j + 1 < c:
                E.append((idx(i, j), idx(i, j + 1)))
            if i + 1 < r:
                E.append((idx(i, j), idx(i + 1, j)))
            if diag and i + 1 < r and j + 1 < c:
                E.append((idx(i, j), idx(i + 1, j + 1)))
    return E


def rand_weights(n, rng, kind="mixed"):
    if kind == "unit":
        return [1] * n
    if kind == "small":
        return [rng.randint(0, 5) for _ in range(n)]
    if kind == "big":
        return [rng.randint(0, 10 ** 6) for _ in range(n)]
    return [rng.choice([0, 1, 1, 2, 3, 5, 8, 13, 100]) for _ in range(n)]


def rand_x(n, rng, positive=True):
    lo = 1 if positive else 0
    return [Fraction(rng.randint(lo, 12), rng.randint(1, 12)) for _ in range(n)]


def fs(x):
    x = Fraction(x)
    return str(x.numerator) if x.denominator == 1 else "%d/%d" % (x.numerator, x.denominator)


def witness(n, edges, w, x, note=None):
    d = {"claim": "gw-bip-violation", "n": n, "edges": [list(e) for e in edges],
         "weights": [str(t) for t in w], "lp_point": [fs(t) for t in x]}
    if note:
        d["note"] = note
    return d


def dumps(d):
    return json.dumps(d)
