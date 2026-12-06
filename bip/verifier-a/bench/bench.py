#!/usr/bin/env python3
"""Timings of B(w) (DP and B&B separately) and of the whole verdict on hard
planar instances.

    python bench.py [n ...]        (default: 40 60)
"""

import os
import random
import sys
import time

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, os.pardir))
import verify  # noqa: E402
import gen  # noqa: E402


def instances(n, rng):
    yield "triangulation/unit", gen.random_triangulation(n, rng), [1] * n, n
    yield "triangulation/mixed", gen.random_triangulation(n, rng), gen.rand_weights(n, rng), n
    yield "triangulation/big", gen.random_triangulation(n, rng), gen.rand_weights(n, rng, "big"), n
    yield "planar 0.9/small", gen.random_planar(n, rng, 0.9), gen.rand_weights(n, rng, "small"), n
    for k in range(3):
        T = gen.random_triangulation(n, rng, flips=60 * n)
        yield "mixed-triang. %d/unit" % k, T, [1] * n, n
        yield "mixed-triang. %d/mixed" % k, T, gen.rand_weights(n, rng), n
    r = {40: 5, 60: 6}.get(n, 5)
    c = n // r
    yield "tri-grid %dx%d/unit" % (r, c), gen.grid(r, c, diag=True), [1] * (r * c), r * c
    yield "tri-grid %dx%d/mixed" % (r, c), gen.grid(r, c, diag=True), \
        gen.rand_weights(r * c, rng), r * c


def main(ns):
    rng = random.Random(2026)
    print("| instance | n | m | width | B | DP s | B&B s | B&B nodes | verdict s |")
    print("|---|---|---|---|---|---|---|---|---|")
    for n in ns:
        for name, E, w, nn in instances(n, rng):
            adj = [set() for _ in range(nn)]
            for a, b in E:
                adj[a].add(b)
                adj[b].add(a)
            t = time.time()
            order, width = verify.min_fill_order(nn, adj)
            B1, S1, _ = verify.max_bipartite_dp(nn, adj, w, order)
            t_dp = time.time() - t
            t = time.time()
            B2, S2, nodes = verify.max_bipartite_bb(nn, adj, w)
            t_bb = time.time() - t
            assert B1 == B2, (name, B1, B2)
            d = gen.witness(nn, E, w, [verify.Fraction(1, 3)] * nn)
            t = time.time()
            v = verify.verify(gen.dumps(d).encode())
            t_all = time.time() - t
            assert v["max_bipartite"] == str(B1) and v["status"] != "ERROR"
            print("| %s | %d | %d | %d | %d | %.2f | %.2f | %d | %.2f |" %
                  (name, nn, len(E), width, B1, t_dp, t_bb, nodes, t_all))
            sys.stdout.flush()


if __name__ == "__main__":
    main([int(a) for a in sys.argv[1:]] or [40, 60])
