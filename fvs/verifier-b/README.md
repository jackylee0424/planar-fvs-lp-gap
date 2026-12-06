# Verifier B (GPT-6.2 Astra, via the Codex CLI)

`verify.py`, `forest.py`, `planarity.py` and `LOG.md` are verbatim copies of `verifier-b/` in
the [fractional-arboricity](https://github.com/jackylee0424/fractional-arboricity) repository
(commit `fd06999`), which also holds its controls and tests, and the frozen specification
`SPEC.md` it was written to. It was written blind to verifier A and to any search code, by a
different model family. Standard library only.

**It was written for a different claim**: a counterexample to the Bonamy–Kardoš–Kelly–Postle
conjecture, which is about *triangle-free* planar graphs. For any input it checks simplicity
and planarity (Demoucron's algorithm, with an Euler check of the rotation system it builds)
and computes the maximum weight of an induced forest exactly, by a frontier DP over a path
decomposition.

**INVALID is the expected verdict for G29**: G29 has triangles, so it is not a BKKP
witness. The fields that matter here are still computed exactly:

| Field | Value for G29 | Meaning here |
|---|---|---|
| `n`, `m` | 29, 80 | the graph |
| `planar` | true | `rotation_system` is the embedding it found |
| `triangle_free` | false | the reason for INVALID |
| `max_forest` | `"14"` | the largest induced forest has 14 vertices (unit weights), so τ = 15 |
| `forest_attaining_max` | 14 vertices | a largest induced forest |

Ignore `ratio`: it refers to the BKKP bound 8/5.

The verifier accepts only `"claim": "bkkp-vaf-violation"`; `../run_verifiers.py` runs it on a
copy of `../witness/G29.json` with that field relabelled. Recorded output:
[`G29.output.json`](G29.output.json).
