# Verifier B session, 2026-12-05

Implemented independently from the frozen SPEC. All session files are in this lane. Run from this directory with Python 3.12:

```sh
python3 verify.py controls/gw_triangles.json
python3 controls/run_controls.py
python3 -m pytest -q -p no:cacheprovider controls
python3 verify.py benchmarks/tri60.json
```

## Correctness

* Planarity. Embed each connected component separately starting from a single vertex. In any extending embedding each unembedded connected piece, including all its attachment edges, occupies one current face. A pending chord obeys the same condition. A piece with one attachment permits extending by a pendant edge. With two or more attachments choose any simple interior path joining two. Enumerate every eligible face and every occurrence of its endpoints on the boundary, including repeated cut vertices. A pendant edge gives a doubled boundary traversal. A joining path splits the boundary into two walks. The order of processing pieces and the choice of path cannot lose an extension, since any full embedding restricts to one of the enumerated placements. Each extension consumes at least one edge. The density shortcut is Euler's simple planar edge bound. Final walks are checked for complete dart coverage, one cyclic neighbor permutation at every vertex and Euler characteristic two separately in each component. For an isolated vertex the sole face lists the vertex. Upon rejection, greedily remove edges that preserve nonplanarity. Planarity is hereditary, so one pass gives an inclusion-minimal obstruction. Kuratowski's theorem implies it is a subdivision. Trace the actual paths and check internally disjoint interiors and the exact K5 or K3,3 endpoint pairs.
* Maximum bipartite weight. Assign each vertex one of deleted, red or blue. An edge forbids equal nonzero colours. Eliminate vertices in greedy minimum-fill order. For each assignment to the surviving neighbors, maximize the vertex reward plus every previously generated factor containing the eliminated vertex, subject to its original edges to surviving vertices. This gives exactly the best contribution of the eliminated region conditional on that boundary, by induction. Fill edges carry dependency only. Every reward and constraint enters once. Add empty-boundary optima and reverse the recorded maximizing choices, then independently recolour the selected induced graph and check its weight. Above bag width ten, restart on the full graph as a maximum-weight clique problem on compatible vertex-colour pairs. Reverse-prefix branching covers all cliques by their last vertex. A prefix partition into independent sets bounds its clique weight by the sum of the maximum weight in each class. This fallback avoids exceptionally large ternary tables.
* Minimum odd cycle. Scale rationals by their denominator LCM and charge each arc its destination's scaled weight. On a closed walk this counts each vertex visit once. In the double cover edges flip parity, so Dijkstra from a root's even to its odd copy minimizes odd closed walk cost at that root. Splitting a nonsimple odd closed walk at a repeated vertex leaves at least one odd closed subwalk of no greater cost by nonnegativity. Iteration gives an odd cycle. Every odd cycle is itself such a walk, proving equality of the global minima. A finite incumbent permits ignoring distances at least that large. Compare exact costs, including equality at one.
* The comparison fields use lhs = tau, rhs = 3 lp_value / 2, and margin = lhs − rhs. Positive margin is sufficient only after checking all hypotheses. Feasible zero LP value forces tau zero because deleting all zero-weight vertices then meets every odd cycle.

## Controls and timing

The fixture generator uses no verifier imports. It exhausts all subsets on every listed control, testing bipartiteness by bit-frontier colouring. The LP expectations use closed forms. For GW each cycle visits at least two original vertices and an edge triangle attains two. For the random triangulation subgraphs the retained seed triangle attains three uniform thirds. The K3,3 subdivision lengthens an edge by two and stays bipartite. Pytest also exercises strict parsing, loops, reversed duplicates, an 80-digit denominator, and a complete graph triggering the clique fallback. All nine stored controls and all 20 pytest cases passed.

| Control | B | tau | LP | gap | status |
|---|---:|---:|---:|---:|---|
| GW triangles | 7 | 3 | 2 | 3/2 | NOT_VIOLATED |
| C5 | 4 | 1 | 1 | 1 | NOT_VIOLATED |
| Infeasible C5 | 4 | 1 | 29/30 | 30/29 | INVALID |
| Bipartite | 14 | 0 | 0 | undefined | NOT_VIOLATED |
| K5 | 2 | 3 | 5/3 | 9/5 | INVALID |
| K3,3 subdivision | 45 | 0 | 0 | undefined | INVALID |
| Random 10 | 39 | 20 | 59/3 | 60/59 | NOT_VIOLATED |
| Random 14 | 73 | 16 | 89/3 | 48/89 | NOT_VIOLATED |
| Random 18 | 85 | 28 | 113/3 | 84/113 | NOT_VIOLATED |

Benchmarks are seeded maximal planar graphs built from triangulated rectangular grids, capped at the perimeter and refined in three faces, with integer weights 1 through 99 and uniform thirds. Three sequential fresh CLI runs each, CPython 3.12.3, elapsed milliseconds including startup and verdict parsing.

| n | edges | total | B | tau | elapsed ms |
|---:|---:|---:|---:|---:|---|
| 40 | 114 | 2092 | 1666 | 426 | 78, 75, 76 |
| 60 | 174 | 2846 | 2133 | 713 | 509, 528, 535 |

## SPEC ambiguities and limits

The SPEC leaves vertex indexing, certificate key names, disconnected face encoding, zero-denominator gaps, empty odd-cycle minima, and field availability on malformed inputs unspecified. This verifier uses zero-based labels, per-component spherical face walks, null for undefined gap or absent odd cycle, and null for unavailable required fields. Scalar integral quantities use JSON integers. Rational fields use reduced strings even when integral. The LP point uses the witness example's string representation, accepting unsigned integers or numerator/denominator. Certificates can differ across verifiers when optima or embeddings are nonunique. The GW control uses one auxiliary vertex per K4 edge and retains the six original edges, as described in the repository source notes.

Neither the exhaustive face-extension algorithm nor exact optimization has a practical worst-case runtime guarantee at n = 60. The two measured graphs are reproducible performance examples. The SPEC supplies an equality control and no known strict planar positive control. No search, cross-verifier comparison or counterexample claim was made.
