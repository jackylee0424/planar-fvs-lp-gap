# The BIP witnesses

Three planar simple graphs with integer vertex weights and an LP point, each giving
τ_w/τ*_w > 3/2 for the odd-cycle transversal LP. Each is a planar *signed* graph `H` of
Naserasr–Pham–Pujol–Zhou's construction (arXiv:2505.16808), as rebuilt by us from the paper's
figures, with every positive edge subdivided by one heavy vertex (the reduction is in the
top-level `README.md`). The vertices with `x = 1/3` are the vertices of `H`; the vertices with
`x = 0` are the heavy subdivision vertices, each of degree 2.

| File | n | m | vertices of `H` (weights) | heavy vertices (weight) | τ | Σ w·x | τ/τ* ≥ |
|---|---|---|---|---|---|---|---|
| `cand-001-n90.json` | 90 | 213 | 66 (1, 2, 3; total 87) | 24 (88) | 44 | 29 | 44/29 ≈ 1.5172 |
| `cand-002-n88.json` | 88 | 210 | 64 (1, 2, 3; total 87) | 24 (88) | 44 | 29 | 44/29 ≈ 1.5172 |
| `cand-003-n75.json` | 75 | 183 | 57 (1 to 24; total 447) | 18 (448) | 224 | 149 | 224/149 ≈ 1.5034 |

- `cand-001-n90`: `H` is the K₃-base graph `Ĝ` (three copies of the gadget, 66 vertices).
- `cand-002-n88`: the same with the three `z` vertices identified (NPPZ, Remark 7), 64
  vertices. This is the witness of the Lean proof.
- `cand-003-n75`: the smallest we found. As `cand-002`, with a smaller completion of the
  positive faces, and one of the three gadget copies stripped of all its stacks (57 vertices).

Format: `{"claim": "gw-bip-violation", "n", "edges": [[u, v], …], "weights": ["p", …],
"lp_point": ["p/q", …], "note"}`, vertices `0 … n−1`, weights non-negative integers and LP
point entries non-negative rationals, all as strings.

| File | Contents |
|---|---|
| `cand-*.json` | the witnesses (byte-identical to the files certified by the two verifiers) |
| `cand-*.embedding.json` | `rotation`: a cyclic order of the neighbours at every vertex (a planar embedding, taken from verifier A's planarity certificate); for `cand-002-n88` also `drawing`, integer coordinates of a straight-line plane drawing (the same as in the Lean proof, `../lean/gen/drawing.json`) |
| `SHA256SUMS` | `sha256sum -c SHA256SUMS` checks the six files |

The embeddings are untrusted certificates: `../check.py` traces the faces of each rotation
system and checks Euler's formula, and checks the drawing for crossings.
