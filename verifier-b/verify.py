#!/usr/bin/env python3
"""Verify one raw UTF-8 BKKP witness and print one JSON verdict."""
import hashlib
import json
import math
from fractions import Fraction
from pathlib import Path
import re
import sys

from forest import maximum
from planarity import certificate


def verify(raw):
    out = dict.fromkeys(("n", "m", "planar", "triangle_free", "total",
                         "max_forest", "ratio", "forest_attaining_max"))
    out.update(status="INVALID", witness_sha256=hashlib.sha256(raw).hexdigest())
    try:
        data = json.loads(raw.decode("utf-8"), parse_float=str_float)
        if not isinstance(data, dict) or data.get("claim") != "bkkp-vaf-violation":
            raise ValueError("incorrect or missing claim")
        n = data.get("n")
        if type(n) is not int or n < 0:
            raise ValueError("invalid vertex count")
        out["n"] = n
        edges = data.get("edges")
        if not isinstance(edges, list):
            raise ValueError("expected edge list")
        out["m"] = len(edges)
        adj = [set() for _ in range(n)]
        for edge in edges:
            if not isinstance(edge, list) or len(edge) != 2:
                raise ValueError("expected a vertex pair")
            u, v = edge
            if any(type(i) is not int or not 0 <= i < n for i in edge):
                raise ValueError("invalid endpoint")
            if u == v or v in adj[u]:
                raise ValueError("loop or duplicate edge")
            adj[u].add(v)
            adj[v].add(u)
        values = data.get("weights")
        if not isinstance(values, list) or len(values) != n:
            raise ValueError("expected one weight per vertex")
        weights = []
        for s in values:
            if not isinstance(s, str) or not re.fullmatch(r"[+-]?[0-9]+(?:/[0-9]+)?", s):
                raise ValueError("expected integer or fraction string")
            weights.append(Fraction(s))
        if min(weights, default=0) < 0 or not any(weights):
            raise ValueError("expected a nonzero nonnegative weight vector")
    except (ValueError, ZeroDivisionError) as exc:
        return dict(out, reason=str(exc))
    cert = certificate(adj)
    planar = "rotation_system" in cert
    tf = all(adj[u].isdisjoint(adj[v]) for u, v in edges)
    denominator = math.lcm(*(w.denominator for w in weights))
    scaled = [int(w * denominator) for w in weights]
    optimum, forest = maximum(adj, scaled)
    total = sum(scaled)
    status = "INVALID"
    if planar and tf:
        status = "VIOLATED" if 5*total > 8*optimum else "NOT_VIOLATED"
    return dict(out, **cert) | dict(status=status, planar=planar, triangle_free=tf,
        total=str(Fraction(total, denominator)), max_forest=str(Fraction(optimum, denominator)),
        ratio=str(Fraction(total, optimum)), forest_attaining_max=forest)


def str_float(token):
    raise ValueError("unexpected JSON floating-point number")


if __name__ == "__main__":
    raw = None
    try:
        if len(sys.argv) != 2:
            raise ValueError("usage: verify.py witness.json")
        raw = Path(sys.argv[1]).read_bytes()
        result = verify(raw)
    except Exception as exc:
        result = dict(status="ERROR", reason=str(exc),
                      witness_sha256=None if raw is None else hashlib.sha256(raw).hexdigest())
    print(json.dumps(result))
