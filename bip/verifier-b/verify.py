#!/usr/bin/env python3
"""Blind verifier B. See LOG.md for proofs and format conventions."""
import hashlib
import heapq
import json
import math
import re
import sys
from collections import deque
from fractions import Fraction
from itertools import combinations, product
from pathlib import Path

from planar import planarity


def clique_fallback(adj, weights):
    # Two copies of each vertex encode its possible colours. Compatible
    # assignments form cliques. Keep memory polynomial for very wide bags.
    n = len(adj)
    size = 2*n
    compatible = []
    for i in range(size):
        v, side = divmod(i, 2)
        compatible.append(sum(1 << j for j in range(size) if j//2 != v and
                              (j % 2 != side or j//2 not in adj[v])))
    best = 0
    winner = ()

    def visit(candidates, chosen, score):
        nonlocal best, winner
        if score > best:
            best, winner = score, chosen
        # Partition into independent classes. A clique can use at most the
        # heaviest vertex of each class. Store prefix bounds for branching.
        order = []
        bounds = []
        bound = 0
        while candidates:
            available = candidates
            largest = 0
            while available:
                bit = available & -available
                i = bit.bit_length()-1
                largest = max(largest, weights[i//2])
                order.append(i)
                bounds.append(bound+largest)
                candidates ^= bit
                available &= candidates & ~compatible[i]
            bound += largest
        prefix = sum(1 << i for i in order)
        for i, limit in zip(reversed(order), reversed(bounds)):
            if score+limit <= best:
                break
            prefix ^= 1 << i
            visit(prefix & compatible[i], chosen+(i,), score+weights[i//2])

    visit((1 << size)-1, (), 0)
    colour = dict.fromkeys(range(n), 0)
    for i in winner:
        colour[i//2] = 1+i%2
    return best, colour


def maximum_bipartite(adj, weights):
    # Bucket elimination. Each factor records the best weight contributed by
    # eliminated vertices for a fixed colouring of the remaining boundary.
    graph = {v: set(ns) for v, ns in enumerate(adj)}
    factors = []
    trace = []
    optimum = 0
    while graph:
        def priority(v):
            ns = graph[v]
            fill = sum(b not in graph[a] for a, b in combinations(ns, 2))
            return fill, len(ns), v

        v = min(graph, key=priority)
        bag = tuple(sorted(graph.pop(v)))
        if len(bag) > 10:
            optimum, colour = clique_fallback(adj, weights)
            return recolour(adj, weights, optimum, colour)
        for u in bag:
            graph[u].discard(v)
            graph[u].update(set(bag) - {u})
        active = [(scope, table) for scope, table in factors if v in scope]
        factors = [(scope, table) for scope, table in factors if v not in scope]
        order = (v,) + bag
        terms = [(tuple(order.index(u) for u in scope), table) for scope, table in active]
        neighbors = [i for i, u in enumerate(bag) if u in adj[v]]
        choices = {}
        values = {}
        for boundary in product(range(3), repeat=len(bag)):
            forbidden = {boundary[i] for i in neighbors}
            best = -1
            for colour in range(3):
                if colour and colour in forbidden:
                    continue
                assignment = (colour,) + boundary
                value = weights[v] if colour else 0
                for indices, table in terms:
                    value += table[tuple(assignment[i] for i in indices)]
                if value > best:
                    best = value
                    choices[boundary] = colour
            values[boundary] = best
        trace.append((v, bag, choices))
        if bag:
            factors.append((bag, values))
        else:
            optimum += values[()]
    colour = {}
    for v, bag, choices in reversed(trace):
        colour[v] = choices[tuple(colour[u] for u in bag)]
    return recolour(adj, weights, optimum, colour)


def recolour(adj, weights, optimum, colour):
    selected = sorted(v for v, c in colour.items() if c)
    # Re-colour from scratch, using only the induced edges.
    sides = {}
    for root in selected:
        if root in sides:
            continue
        sides[root] = 0
        queue = deque([root])
        while queue:
            u = queue.popleft()
            for v in adj[u]:
                if not colour[v]:
                    continue
                if v not in sides:
                    sides[v] = 1 - sides[u]
                    queue.append(v)
                elif sides[u] == sides[v]:
                    raise RuntimeError("induced set failed recolouring")
    if sum(weights[v] for v in selected) != optimum:
        raise RuntimeError("incorrect reconstructed weight")
    return optimum, selected, [sorted(v for v in sides if sides[v] == c) for c in (0, 1)]


def min_odd(adj, x):
    scale = math.lcm(*(q.denominator for q in x))
    costs = [int(q * scale) for q in x]
    best = None
    for root in range(len(adj)):
        start = 2 * root
        heap = [(0, start)]
        distances = {start: 0}
        while heap:
            d, s = heapq.heappop(heap)
            if best is not None and d >= best:
                break
            if distances[s] != d:
                continue
            if s == start + 1:
                best = d
                break
            for v in adj[s // 2]:
                t = 2 * v + 1 - s % 2
                cost = d + costs[v]
                if t not in distances or cost < distances[t]:
                    distances[t] = cost
                    heapq.heappush(heap, (cost, t))
    return None if best is None else Fraction(best, scale)


def require(condition, message):
    if not condition:
        raise ValueError(message)


def unique(pairs):
    obj = dict(pairs)
    require(len(obj) == len(pairs), "duplicate key")
    return obj


def verify(raw, out):
    obj = json.loads(raw, object_pairs_hook=unique)
    keys = {"claim", "n", "edges", "weights", "lp_point"}
    require(type(obj) is dict and keys <= obj.keys() <= keys | {"note"}, "incorrect fields")
    require(obj["claim"] == "gw-bip-violation" and isinstance(obj.get("note", ""), str), "claim or note")
    n = obj["n"]
    require(type(n) is int and n >= 0, "invalid n")
    require(type(obj["edges"]) is list, "edge list required")
    out.update(n=n, m=len(obj["edges"]))
    edges = set()
    for edge in obj["edges"]:
        require(type(edge) is list and len(edge) == 2 and
                all(type(u) is int and 0 <= u < n for u in edge), "invalid endpoints")
        u, v = sorted(edge)
        if u == v or (u, v) in edges:
            out["simple"] = False
            raise ValueError("loop or repeated edge")
        edges.add((u, v))
    out["simple"] = True
    vectors = []
    for name, pattern, parse in [("weights", r"[0-9]+", int),
                                  ("lp_point", r"[0-9]+(?:/[0-9]+)?", Fraction)]:
        data = obj[name]
        require(type(data) is list and len(data) == n, "wrong " + name + " length")
        require(all(type(a) is str and re.fullmatch(pattern, a) for a in data), "invalid " + name)
        vectors.append(list(map(parse, data)))
    weights, x = vectors
    planar, cert = planarity(n, edges)
    out.update(planar=planar, planarity_certificate=cert)
    adj = [set() for _ in range(n)]
    for u, v in edges:
        adj[u].add(v)
        adj[v].add(u)
    best, selected, classes = maximum_bipartite(adj, weights)
    minimum = min_odd(adj, x)
    feasible = minimum is None or minimum >= 1
    total = sum(weights)
    tau = total - best
    value = sum((w*q for w, q in zip(weights, x)), Fraction())
    margin = tau - Fraction(3, 2)*value
    status = "INVALID" if not planar or not feasible else "VIOLATED" if margin > 0 else "NOT_VIOLATED"
    out.update(total=total, max_bipartite=best, maximising_set=selected, colour_classes=classes,
               tau=tau, min_odd_cycle=None if minimum is None else str(minimum),
               lp_feasible=feasible, lp_value=str(value), gap=str(tau/value) if value else None,
               lhs=str(tau), rhs=str(tau-margin), margin=str(margin), status=status)


def main():
    fields = "n m simple planar planarity_certificate total max_bipartite maximising_set colour_classes tau min_odd_cycle lp_feasible lp_value gap"
    out = dict.fromkeys(fields.split())
    try:
        require(len(sys.argv) == 2, "usage: verify.py witness.json")
        raw = Path(sys.argv[1]).read_bytes()
        out["sha256"] = hashlib.sha256(raw).hexdigest()
        verify(raw, out)
    except (ValueError, ZeroDivisionError) as exc:
        out.update(status="INVALID", reason=str(exc))
    except Exception as exc:
        out.update(status="ERROR", reason=str(exc))
    print(json.dumps(out, sort_keys=True))


if __name__ == "__main__":
    main()
