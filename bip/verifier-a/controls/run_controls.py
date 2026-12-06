#!/usr/bin/env python3
"""Run verify.py on every control in expected.json and compare fields.

    python run_controls.py        (exit code 0 iff every control passes)
"""

import json
import os
import subprocess
import sys
import time

HERE = os.path.dirname(os.path.abspath(__file__))
VERIFY = os.path.join(HERE, os.pardir, "verify.py")


def run_one(entry):
    cmd = [sys.executable, VERIFY, os.path.join(HERE, entry["file"])] + entry["args"]
    t = time.time()
    out = subprocess.run(cmd, capture_output=True, text=True)
    dt = time.time() - t
    try:
        return json.loads(out.stdout), dt
    except ValueError:
        return {"status": "NO_JSON", "stderr": out.stderr[-500:]}, dt


def run_all(verbose=True):
    with open(os.path.join(HERE, "expected.json"), encoding="utf-8") as fh:
        expected = json.load(fh)
    rows = []
    for name, entry in expected.items():
        got, dt = run_one(entry)
        exp = entry["expected"]
        bad = [k for k, v in exp.items() if got.get(k) != v]
        rows.append((name, exp.get("status"), got.get("status"), got.get("tau"),
                     got.get("lp_value"), got.get("gap"),
                     "PASS" if not bad else "FAIL " + ",".join(bad), dt))
    if verbose:
        print("| control | expected | got | tau | lp_value | gap | result | s |")
        print("|---|---|---|---|---|---|---|---|")
        for r in rows:
            print("| %s | %s | %s | %s | %s | %s | %s | %.2f |" % r)
        print("%d/%d pass" % (sum(r[6] == "PASS" for r in rows), len(rows)))
    return all(r[6] == "PASS" for r in rows), rows


if __name__ == "__main__":
    ok, _ = run_all()
    sys.exit(0 if ok else 1)
