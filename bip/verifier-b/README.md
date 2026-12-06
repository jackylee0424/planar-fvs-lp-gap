# Verifier B (GPT-6.2 Astra, via the Codex CLI)

`verify.py`, `planar.py`, `LOG.md`, `controls/` and `benchmarks/` are verbatim copies of
verifier B from our working repository. It was written for this claim, `"gw-bip-violation"`,
from the frozen specification [`../SPEC.md`](../SPEC.md), blind to verifier A and to all search
code, by a different model family. Standard library only.

For a witness it checks simplicity and planarity (its own face-extension embedding algorithm,
with an Euler check of the rotation system, or a Kuratowski subgraph), computes B(w) exactly by
variable elimination over the states deleted / red / blue along a greedy min-fill order (with a
maximum-weight-clique fallback above width 10, not used here), and finds the lightest odd
cycle under `x` by Dijkstra on the bipartite double cover. Proofs and conventions: `LOG.md`.

| Field | `cand-001-n90` | `cand-002-n88` | `cand-003-n75` |
|---|---|---|---|
| `status` | VIOLATED | VIOLATED | VIOLATED |
| `n`, `m`, `simple`, `planar` | 90, 213, true, true | 88, 210, true, true | 75, 183, true, true |
| `total` = w(V) | 2199 | 2199 | 8511 |
| `max_bipartite` = B(w) | 2155 | 2155 | 8287 |
| `tau` | 44 | 44 | 224 |
| `min_odd_cycle`, `lp_feasible` | 1, true | 1, true | 1, true |
| `lp_value`, `gap` | 29, 44/29 | 29, 44/29 | 149, 224/149 |

`lhs` = τ, `rhs` = (3/2)·`lp_value` and `margin` = `lhs` − `rhs` (1/2 in all three cases).
Recorded outputs: `cand-*.output.json`, written by `../run_verifiers.py --record`.

```sh
python verify.py ../witness/cand-002-n88.json   # one witness
python controls/run_controls.py                 # its 9 controls
```
