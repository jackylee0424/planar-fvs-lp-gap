#!/usr/bin/env python3
"""Stress test: verify.py internals against controls/bruteforce.py on random
planar graphs (planar by construction), n <= 18.

    python stress.py [count] [seed] [nmax]
"""

import os
import random
import sys
import time

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, os.pardir))
sys.path.insert(0, os.path.join(HERE, os.pardir, "controls"))
import verify  # noqa: E402
import bruteforce  # noqa: E402
import gen  # noqa: E402


STATS = {}


def one(rng, nmax):
    n = rng.randint(1, nmax)
    kind = rng.random()
    if kind < 0.6:
        E = gen.random_planar(n, rng, keep=rng.choice([0.6, 0.8, 0.9, 1.0]))
    elif kind < 0.8:
        E = gen.random_triangulation(n, rng)
    else:
        r = rng.randint(1, 4)
        c = max(1, n // r)
        n = r * c
        E = gen.grid(r, c, diag=rng.random() < 0.5)
    rng.shuffle(E)
    E = [(b, a) if rng.random() < 0.5 else (a, b) for a, b in E]
    w = gen.rand_weights(n, rng, rng.choice(["unit", "small", "mixed", "big"]))
    xk = rng.choice(["pos", "zeros", "third", "tight", "below"])
    x = gen.rand_x(n, rng, positive=(xk != "zeros" or n > 10))
    if xk == "third":
        x = [verify.Fraction(1, 3)] * n
    elif xk in ("tight", "below"):
        mw, _ = bruteforce.min_odd_cycle(n, E, x)
        if mw:
            x = [t / mw for t in x]
            if xk == "below":
                x = [t * verify.Fraction(99, 100) for t in x]
    thr = rng.choice([verify.THRESHOLD, verify.Fraction(1), verify.Fraction(5, 4),
                      verify.Fraction(1, 2)])
    d = gen.witness(n, E, w, x)
    v = verify.verify(gen.dumps(d).encode(), "both", thr)
    b = bruteforce.summary(d)
    if v["planar"] is not True:
        return d, "planar: %s" % v["planar"]
    for k, val in b.items():
        if v.get(k) != val:
            return d, "field %s: verify %r vs brute %r" % (k, v.get(k), val)
    exp = "INVALID" if not b["lp_feasible"] else (
        "VIOLATED" if b["gap"] is not None and verify.Fraction(b["gap"]) > thr
        else "NOT_VIOLATED")
    if v["status"] != exp:
        return d, "status %s vs %s" % (v["status"], exp)
    STATS[v["status"]] = STATS.get(v["status"], 0) + 1
    return None, None


def nonplanar_one(rng, nmax):
    """A triangulation plus one more edge (m > 3n - 6): never planar."""
    n = rng.randint(6, nmax)
    E = gen.random_triangulation(n, rng)
    Es = set(E)
    cand = [(a, b) for a in range(n) for b in range(a + 1, n) if (a, b) not in Es]
    if not cand:
        return None, None
    E = E + [rng.choice(cand)]
    d = gen.witness(n, E, [1] * n, [verify.Fraction(1, 3)] * n)
    v = verify.verify(gen.dumps(d).encode(), "both")
    if v["status"] != "INVALID" or v["planar"] is not False or \
            v["planarity_certificate"]["type"] != "kuratowski":
        return d, "non-planar input not certified: %s" % v.get("reason")
    return None, None


if __name__ == "__main__":
    count = int(sys.argv[1]) if len(sys.argv) > 1 else 300
    seed = int(sys.argv[2]) if len(sys.argv) > 2 else 1
    nmax = int(sys.argv[3]) if len(sys.argv) > 3 else 18
    rng = random.Random(seed)
    t = time.time()
    fails = 0
    for i in range(count):
        d, why = one(rng, nmax)
        if d is None and i % 10 == 0:
            d, why = nonplanar_one(rng, nmax)
        if d is not None:
            fails += 1
            print("FAIL", i, why, gen.dumps(d))
    print("statuses:", STATS)
    print("stress: %d cases (+%d non-planar), %d failures, %.1fs" %
          (count, (count + 9) // 10, fails, time.time() - t))
    sys.exit(1 if fails else 0)
