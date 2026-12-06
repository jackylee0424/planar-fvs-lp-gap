# Verifier A (Claude Opus 5.5)

`verify.py`, `LOG.md`, `controls/`, `tests/` and `bench/` are verbatim copies of verifier A from
our working repository. It was written for this claim, `"gw-bip-violation"`, from the frozen
specification [`../SPEC.md`](../SPEC.md), blind to verifier B and to all search code.
Standard library only. (The `targets/bkkp-vaf/verifier-a` mentioned in `verify.py` and
`LOG.md` is verifier A of the
[fractional-arboricity](https://github.com/jackylee0424/fractional-arboricity) project, whose
planarity code was adapted.)

For a witness it checks simplicity and planarity (Demoucron–Malgrange–Pertuiset, certified by
a rotation system with V − E + F = 2, or by a Kuratowski subgraph), computes B(w) exactly, and
finds the lightest odd cycle under `x` on the bipartite double cover.

**DP mode.** B(w) has two exact methods: a tree-decomposition DP (variable elimination over
the states deleted / colour 0 / colour 1) and a branch and bound. The default `--method both`
runs both and requires them to agree. On these witnesses the branch and bound is the
bottleneck: at n ≈ 90 it did not finish within 50 minutes, and on the n = 75 witness not within
20 minutes (a re-run while preparing this repository). The certification uses
`--method dp` (0.2 s), which agrees with verifier B on every exact field. This was recorded as
an amendment to the specification before any announcement (`../SPEC.md`, amendment 1). The DP
was tested against the branch and bound on 200 random planar graphs with n = 20 to 60, and
against brute force on 8000 random planar graphs with n ≤ 18 (`LOG.md`). The same bound is
also proved in Lean (`../lean/`), by a kernel-checked variable-elimination certificate, and
re-computed by `../check.py`.

| Field | `cand-001-n90` | `cand-002-n88` | `cand-003-n75` |
|---|---|---|---|
| `status` | VIOLATED | VIOLATED | VIOLATED |
| `n`, `m`, `simple`, `planar` | 90, 213, true, true | 88, 210, true, true | 75, 183, true, true |
| `total` = w(V) | 2199 | 2199 | 8511 |
| `max_bipartite` = B(w) | 2155 | 2155 | 8287 |
| `tau` | 44 | 44 | 224 |
| `min_odd_cycle_weight`, `lp_feasible` | 1, true | 1, true | 1, true |
| `lp_value`, `gap` | 29, 44/29 | 29, 44/29 | 149, 224/149 |

Recorded outputs: `cand-*.output.json`, written by `../run_verifiers.py --record`.

```sh
python verify.py --method dp ../witness/cand-002-n88.json   # one witness, DP mode
python controls/run_controls.py                            # its 41 controls
```
