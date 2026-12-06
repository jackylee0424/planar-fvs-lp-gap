# Verifier A (Claude Opus 5.5)

`verify.py` and `LOG.md` are verbatim copies of `verifier-a/` in the
[fractional-arboricity](https://github.com/jackylee0424/fractional-arboricity) repository
(commit `fd06999`), which also holds its controls (35/35 pass), tests and benchmarks, and the
frozen specification `SPEC.md` it was written to. It was written blind to verifier B and to
any search code. Standard library only.

**It was written for a different claim**: a counterexample to the Bonamy–Kardoš–Kelly–Postle
conjecture, which is about *triangle-free* planar graphs. For any input it checks simplicity
and planarity, and computes the maximum weight of an induced forest exactly, by two
algorithms that must agree (a tree-decomposition DP and a branch and bound).

**INVALID is the expected verdict for G29**: G29 has triangles, so it is not a BKKP
witness. The fields that matter here are still computed exactly:

| Field | Value for G29 | Meaning here |
|---|---|---|
| `n`, `m`, `simple` | 29, 80, true | the graph |
| `planar` | true | certified by a rotation system with V − E + F = 2 (`certificates.planarity`) |
| `max_forest` | `"14"` | the largest induced forest has 14 vertices (unit weights), so τ = 15 |
| `certificates.max_forest` | `dp_value` 14, `bb_value` 14 | the two internal algorithms agree |
| `forest_attaining_max` | 14 vertices | a largest induced forest |
| `status`, `reasons` | INVALID, `["triangle [0, 5, 6]"]` | the only failed hypothesis is triangle-freeness |

Ignore `ratio`, `threshold` and `margin`: they refer to the BKKP bound 8/5.

The verifier accepts only `"claim": "bkkp-vaf-violation"`; `../run_verifiers.py` runs it on a
copy of `../witness/G29.json` with that field relabelled. Recorded output:
[`G29.output.json`](G29.output.json).
