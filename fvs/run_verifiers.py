#!/usr/bin/env python3
"""Replay the two blind verifiers on G29 (Python 3.8+, standard library only).

    python run_verifiers.py            # run both, compare with the recorded outputs
    python run_verifiers.py --record   # (re)write verifier-*/G29.output.json

verifier-a/ and verifier-b/ were written, blind to each other, for a different
claim: the Bonamy-Kardos-Kelly-Postle conjecture on triangle-free planar graphs
(see verifier-a/README.md).  They accept only witnesses whose "claim" field is
"bkkp-vaf-violation", so this script writes a copy of witness/G29.json with
that one field relabelled (a byte-level replacement; nothing else changes) to
a temporary file and runs both verifiers on it.

Their verdict is INVALID, as it must be: G29 has triangles, and the BKKP
claim is about triangle-free graphs.  The fields that matter here are
computed anyway and are checked below:

    n = 29, m = 80, planar = true, max_forest = 14 (unit weights),

and, for verifier A, that the only reasons for INVALID are triangles.
Exit status 0 iff both verifiers report these values and agree with the
recorded outputs in verifier-*/G29.output.json.
"""
import json
import os
import subprocess
import sys
import tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
WITNESS = os.path.join(HERE, "witness", "G29.json")
OURS, THEIRS = b'"claim": "planar-fvs-lp-gap"', b'"claim": "bkkp-vaf-violation"'


def induces_forest(vertices, edges):
    parent = {v: v for v in vertices}

    def find(x):
        while parent[x] != x:
            x = parent[x]
        return x

    for u, v in edges:
        if u in parent and v in parent:
            a, b = find(u), find(v)
            if a == b:
                return False
            parent[a] = b
    return True


def main(argv):
    record = "--record" in argv
    raw = open(WITNESS, "rb").read()
    if raw.count(OURS) != 1:
        print("witness/G29.json does not have the expected claim field")
        return 1
    relabelled = raw.replace(OURS, THEIRS)
    edges = [tuple(e) for e in json.loads(raw.decode("utf-8"))["edges"]]
    ok = True
    with tempfile.TemporaryDirectory() as tmp:
        path = os.path.join(tmp, "G29-relabelled.json")
        with open(path, "wb") as f:
            f.write(relabelled)
        for name in ("verifier-a", "verifier-b"):
            script = os.path.join(HERE, name, "verify.py")
            proc = subprocess.run([sys.executable, script, path], capture_output=True, text=True)
            try:
                out = json.loads(proc.stdout)
            except ValueError:
                print(f"{name}: no JSON verdict (exit {proc.returncode})\n{proc.stdout}{proc.stderr}")
                ok = False
                continue
            forest = out.get("forest_attaining_max") or []
            checks = {
                "n = 29": out.get("n") == 29,
                "m = 80": out.get("m") == 80,
                "planar": out.get("planar") is True,
                "max_forest = 14": out.get("max_forest") == "14",
                "its forest re-checked": len(set(forest)) == 14 and induces_forest(forest, edges),
                "INVALID only for triangles": out.get("triangle_free") is False and
                    all(r.startswith("triangle") for r in out.get("reasons", ["triangle"])),
            }
            print(f"{name}: status {out.get('status')}, n = {out.get('n')}, m = {out.get('m')},"
                  f" planar = {str(out.get('planar')).lower()},"
                  f" triangle_free = {str(out.get('triangle_free')).lower()},"
                  f" max_forest = {out.get('max_forest')}, forest {forest}")
            print(f"            input sha256 {out.get('witness_sha256')} (the relabelled copy)")
            bad = [k for k, v in checks.items() if not v]
            if bad:
                print(f"            FAILED: {', '.join(bad)}")
                ok = False
            recorded = os.path.join(HERE, name, "G29.output.json")
            if record:
                with open(recorded, "w", encoding="utf-8", newline="\n") as f:
                    f.write(proc.stdout.strip() + "\n")
                print(f"            recorded to {name}/G29.output.json")
            else:
                with open(recorded, encoding="utf-8") as f:
                    same = json.load(f) == out
                print(f"            {'identical to' if same else 'DIFFERS from'} {name}/G29.output.json")
                ok = ok and same
    print("ALL OK: both verifiers give planar, max induced forest 14" if ok else "FAILED")
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
