#!/usr/bin/env python3
"""Replay the two blind verifiers on the three BIP witnesses (Python 3.8+, standard library only).

    python run_verifiers.py            # run both, compare with each other and with the recorded outputs
    python run_verifiers.py --record   # (re)write verifier-*/<witness>.output.json

verifier-a/ (Claude Opus 5.5) and verifier-b/ (GPT-6.2 Astra) were written blind to each other
from the same frozen specification of the claim "gw-bip-violation", which is the claim label
of the witness files, so they run on witness/*.json unchanged.

Verifier A is run with `--method dp`: its exact tree-decomposition DP for B(w).  Its default
mode, `--method both`, also runs a branch and bound as a cross-check and requires the two to
agree; that branch and bound did not finish within 50 minutes on the n = 90 witness, so the
certification of these witnesses uses DP mode (see verifier-a/README.md).

For every witness this script checks that both verifiers report status VIOLATED and that they
agree on every exact field (n, m, simple, planar, total, max_bipartite, tau, lp_feasible,
lp_value, gap and the least x-weight of an odd cycle), and compares each output with the
recorded verifier-*/<witness>.output.json.  Exit status 0 iff all of this holds.
"""
import json
import os
import subprocess
import sys
import time
from fractions import Fraction

HERE = os.path.dirname(os.path.abspath(__file__))
WITNESSES = ["cand-001-n90", "cand-002-n88", "cand-003-n75"]
VERIFIERS = {"verifier-a": ["--method", "dp"], "verifier-b": []}
# exact fields, and where each verifier reports them
FIELDS = {
    "n": ("n", "n"), "m": ("m", "m"), "simple": ("simple", "simple"), "planar": ("planar", "planar"),
    "total": ("total", "total"), "max_bipartite": ("max_bipartite", "max_bipartite"),
    "tau": ("tau", "tau"), "lp_feasible": ("lp_feasible", "lp_feasible"),
    "lp_value": ("lp_value", "lp_value"), "gap": ("gap", "gap"),
    "min odd cycle": ("min_odd_cycle_weight", "min_odd_cycle"),
}


def norm(v):
    """Integers and rationals may come as JSON numbers or strings; compare them as Fractions."""
    if isinstance(v, bool) or v is None:
        return v
    return Fraction(str(v))


def main(argv):
    record = "--record" in argv
    ok = True
    for name in WITNESSES:
        path = os.path.join(HERE, "witness", name + ".json")
        print(f"== witness/{name}.json")
        outs = {}
        for ver, flags in VERIFIERS.items():
            t0 = time.time()
            proc = subprocess.run([sys.executable, os.path.join(HERE, ver, "verify.py")] + flags + [path],
                                  capture_output=True, text=True)
            dt = time.time() - t0
            try:
                out = json.loads(proc.stdout)
            except ValueError:
                print(f"   {ver}: no JSON verdict (exit {proc.returncode})\n{proc.stdout}{proc.stderr}")
                ok = False
                continue
            outs[ver] = out
            idx = 0 if ver == "verifier-a" else 1
            f = {k: out.get(keys[idx]) for k, keys in FIELDS.items()}
            mode = " ".join(flags) or "default"
            print(f"   {ver} ({mode}, {dt:.1f} s): status {out.get('status')}, n = {f['n']}, m = {f['m']},"
                  f" planar = {str(f['planar']).lower()}, total = {f['total']}, B = {f['max_bipartite']},"
                  f" tau = {f['tau']}, min odd cycle = {f['min odd cycle']}, LP value = {f['lp_value']},"
                  f" gap = {f['gap']}")
            if out.get("status") != "VIOLATED":
                print("      FAILED: status is not VIOLATED")
                ok = False
            recorded = os.path.join(HERE, ver, name + ".output.json")
            if record:
                with open(recorded, "w", encoding="utf-8", newline="\n") as fh:
                    fh.write(proc.stdout.strip() + "\n")
                print(f"      recorded to {ver}/{name}.output.json")
            else:
                with open(recorded, encoding="utf-8") as fh:
                    same = json.load(fh) == out
                print(f"      {'identical to' if same else 'DIFFERS from'} {ver}/{name}.output.json")
                ok = ok and same
        if len(outs) == 2:
            a, b = outs["verifier-a"], outs["verifier-b"]
            diff = [k for k, (ka, kb) in FIELDS.items() if norm(a.get(ka)) != norm(b.get(kb))]
            if diff:
                print(f"   A and B DISAGREE on: {', '.join(diff)}")
                ok = False
            else:
                print(f"   A and B agree on all {len(FIELDS)} exact fields")
        print()
    print("ALL OK: both verifiers report VIOLATED with identical exact fields on all three witnesses"
          if ok else "FAILED")
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
