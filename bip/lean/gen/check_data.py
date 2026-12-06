"""Re-parse GwBip/Data.lean and check it against the witness JSON: the header sha256 matches the
file, `edges` equals the JSON edge list in order, `wts` equals the JSON weights, and
`lightL[v] = 3 * lp_point[v]` (so `W.x = lightL / 3` is the JSON LP point).
Usage (from bip/lean): python -I gen/check_data.py ../witness/cand-002-n88.json GwBip/Data.lean"""
import hashlib
import json
import re
import sys
from fractions import Fraction

raw = open(sys.argv[1], "rb").read()
d = json.loads(raw.decode("utf-8"))
src = open(sys.argv[2], encoding="utf-8").read()


def lst(name):
    m = re.search(r"def " + name + r" : List [^:]*?:=\s*\[(.*?)\]\n\n", src, re.S)
    return m.group(1)


assert hashlib.sha256(raw).hexdigest() in src, "sha256 mismatch"
E = [list(map(int, p)) for p in re.findall(r"\((\d+), (\d+)\)", lst("edges"))]
assert E == d["edges"], "edges differ"
w = [int(t) for t in lst("wts").replace("\n", " ").split(",")]
assert w == [int(t) for t in d["weights"]], "weights differ"
L = [int(t) for t in lst("lightL").replace("\n", " ").split(",")]
assert [Fraction(t, 3) for t in L] == [Fraction(t) for t in d["lp_point"]], "LP point differs"
assert d["n"] == 88 == len(w) == len(L) and len(E) == 210
print("OK: n = 88, m = 210, edges, weights and LP point match", sys.argv[1])
