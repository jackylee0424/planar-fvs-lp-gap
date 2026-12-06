"""Cross-check the Lean data against the witness JSON (independent of gen_data.py).
Usage (from lean/): python -I gen/check_data.py ../witness/G29.json GwFvs/G29Data.lean
Checks: the sha256 recorded in the Lean header equals the JSON file's; the Lean `edges` list
equals the JSON edge list (same pairs, same order); n = 29, 80 edges, unit weights; the
`cycleMasks` are the masks of `cycles`; every listed cycle is a cycle of the JSON graph."""
import hashlib, json, re, sys
raw = open(sys.argv[1], "rb").read()
sha = hashlib.sha256(raw).hexdigest()
d = json.loads(raw.decode("utf-8"))
lean = open(sys.argv[2], encoding="utf-8").read()
assert f"(sha256 {sha})" in lean, "sha256 in header differs"
def block(name):
    m = re.search(r"def " + name + r" : [^\n]*:=\n  \[(.*?)\]\n\n", lean, re.S)
    assert m, name
    return m.group(1)
E_lean = [(int(a), int(b)) for a, b in re.findall(r"\((\d+), (\d+)\)", block("edges"))]
E_json = [tuple(e) for e in d["edges"]]
assert d["n"] == 29 and len(d["weights"]) == 29 and all(w == "1" for w in d["weights"])
assert E_lean == E_json and len(E_lean) == 80, "edge lists differ"
cyc = [[int(x) for x in c.split(",")] for c in re.findall(r"\[([\d, ]+)\]", block("cycles"))]
masks = [int(x) for x in block("cycleMasks").replace("\n", " ").split(",")]
assert masks == [sum(1 << v for v in c) for c in cyc]
adj = {frozenset(e) for e in E_json}
for c in cyc:
    assert len(set(c)) == len(c) >= 3 and all(frozenset((c[i - 1], c[i])) in adj for i in range(len(c)))
print("OK: sha256", sha, "| 80 edges identical in order | weights all 1 |", len(cyc), "cycles valid")
