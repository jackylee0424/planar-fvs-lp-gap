# The witness G29

`G_29` of Cames van Batenburg, Goedgebeur and Jooken (arXiv:2608.23260, Section 2): a planar
graph with 29 vertices and 80 edges whose largest induced forest has 14 vertices. It is
[House of Graphs entry 57246](https://houseofgraphs.org/graphs/57246), "A 29-vertex
counterexample to Albertson-Berman that is edge-critical". The graph is theirs.

| File | Contents |
|---|---|
| `G29.json` | `{"claim": "planar-fvs-lp-gap", "n": 29, "edges": [[u, v], …], "weights": ["1", …], "note": …}`, vertices `0 … 28`, unit weights |
| `G29.g6` | the graph6 string of House of Graphs entry 57246; vertex `i` of `G29.json` is vertex `i` of this string |
| `G29.embedding.json` | `rotation`: a cyclic order of the neighbours at every vertex (a planar embedding); `drawing`: integer coordinates of a straight-line plane drawing (the same as in the Lean proof) |
| `SHA256SUMS` | `sha256sum -c SHA256SUMS` checks the three files |

`../check.py` decodes `G29.g6` and checks that it gives the same edge set as
`G29.json`, and checks both planarity certificates.

**The `claim` label.** The two verifiers in `../verifier-a/` and `../verifier-b/` were written for
another claim and accept only `"claim": "bkkp-vaf-violation"`. Their recorded outputs
(`../verifier-*/G29.output.json`) were produced by `../run_verifiers.py`, which runs them on a copy
of `G29.json` with only that field relabelled (sha256 of the copy:
`5868e441b5ef39d5b8d99667582e1db3152955fc9526ca4c8240b3d8361e5eb3`). Graph and weights are
identical.
