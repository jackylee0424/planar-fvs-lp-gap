# Verifier A: GW Conjecture 8, BIP part. Log

Author: Claude Opus 5.5 (sub-agent), 2026-12-05. Written blind: I did not
read `../verifier-b/` or `../search/`. Standard library only, Python 3.12.

## Run

    python verify.py witness.json [--method both|dp|bb] [--test-threshold p/q]
    python controls/run_controls.py        # 41 controls, exit 0 iff all pass
    python controls/make_controls.py       # regenerates controls + expected.json
    python -m pytest -q tests              # 10 tests (controls, stress, mutations)
    python bench/stress.py [count] [seed] [nmax]   # vs brute force, n <= 18
    python bench/bench.py [n ...]          # timings, default n = 40 60

`--method both` (default) is the only mode that certifies; `dp` / `bb`
alone are for debugging. `--test-threshold` exists only so that a control
can exercise the VIOLATED branch; the threshold is echoed in the verdict.

## Design

- **Parser.** Strict: no floats, unknown or duplicate keys, wrong lengths,
  signs, leading zeros, zero denominators. Weights must be integer strings
  (SPEC: "integer weights"); `lp_point` entries are `p` or `p/q`
  (non-reduced fractions such as `2/4` are accepted and reduced).
- **Simplicity.** Loops and repeated edges (including `[u,v]` with
  `[v,u]`) give `simple: false`, INVALID.
- **Planarity** (adapted from `targets/bkkp-vaf/verifier-a/`, re-read line
  by line before reuse): DMP on each biconnected block, rotation system
  merged, then checked independently (each rotation a cyclic order of
  N(v), face tracing is a permutation of darts, V − E + F = 2 in every
  component). If DMP fails: edge-deletion to an edge-minimal non-planar
  subgraph, checked structurally to be a subdivision of K5 or K3,3. A DMP
  bug can only cause ERROR, never a wrong planar/non-planar answer.
- **B(w), method 1: tree-decomposition DP** as bucket (variable)
  elimination along a min-fill order (best of 33 seeded tie-breaks). Each
  vertex takes a value in {out, in/colour 0, in/colour 1}; factors are the
  unary weights and, per edge, a penalty when both ends are in with the
  same colour. The maximiser is recovered by back-substitution and its
  colouring re-checked to be proper.
- **B(w), method 2: branch and bound** on bitmasks: include/exclude
  branching on a vertex of an odd cycle of G[S ∪ U]; forced exclusion of
  undecided vertices adjacent to both colour classes of one component of
  G[S]; leaf when G[S ∪ U] is bipartite; upper bound w(S) + w(U) − (weighted
  odd-cycle packing: each odd cycle of G[S ∪ {u : residual > 0}] is charged
  the least residual among its undecided vertices; valid because every
  deletion set hits each such cycle in an undecided vertex). The maximiser
  is re-checked by BFS 2-colouring.
- The two values must be equal, else ERROR. The reported set and colouring
  come from the DP and are re-checked by an independent BFS 2-colouring.
- **LP feasibility.** Double cover, arc (u,p)→(v,1−p) of weight
  x_u + x_v (scaled to integers, so a closed walk weighs twice its vertex
  sum), Dijkstra from (s,0) to (s,1) for every s. The minimiser walk is cut
  at repeated vertices, keeping the odd part, down to an odd cycle; that
  cycle is re-checked (distinct vertices, consecutive adjacent, odd length
  ≥ 3) and its x-weight must equal the walk minimum, else ERROR.

### Why the DP has no component/parity bookkeeping (deliberate deviation)

The brief suggested tracking, for in-set bag vertices, components and
relative colour parity through forgotten vertices. With **absolute**
colours in the state this is unnecessary: a set S induces a bipartite
graph iff some χ: S → {0,1} is proper, so B(w) = max over pairs (S, χ)
with χ proper, and properness is a conjunction of per-edge constraints,
each seen in exactly one bucket. Variable elimination maximises a sum of
local factors exactly (distributive law), for any elimination order. An
odd cycle through forgotten vertices cannot sneak in: it would need some
edge with equal colours at both ends, which that edge's factor forbids.
The component-plus-relative-parity state is a quotient that also stores
connectivity, and has more states (Σ over partitions of 2^(k − blocks), e.g.
11 vs 8 for three in-set vertices). Tested: exactness under random
elimination orders against brute force (`test_dp_any_elimination_order`).

## Controls (all pass, 41/41)

Expected values are closed forms (stated in `make_controls.py`) and/or
`controls/bruteforce.py` (no shared code: B(w) as max over independent I of
w(I) + MWIS(V − I) with an all-masks MWIS table; min odd cycle by DFS over
simple cycles). Where both exist they are checked to agree at generation.

| control | expected | got | tau | lp_value | gap |
|---|---|---|---|---|---|
| k4_gw_third (K4, unit, x = 1/3) | NOT_VIOLATED | NOT_VIOLATED | 2 | 4/3 | 3/2 |
| k4_gw_threshold_4_3 (same, threshold 4/3) | VIOLATED | VIOLATED | 2 | 4/3 | 3/2 |
| k4_weighted_half | NOT_VIOLATED | NOT_VIOLATED | 2 | 5/2 | 4/5 |
| c5_unit (x = 1/5) | NOT_VIOLATED | NOT_VIOLATED | 1 | 1 | 1 |
| c5_heavy | NOT_VIOLATED | NOT_VIOLATED | 1 | 1 | 1 |
| cube_q3_x0 (bipartite) | NOT_VIOLATED | NOT_VIOLATED | 0 | 0 | null |
| grid3x4_third (bipartite) | NOT_VIOLATED | NOT_VIOLATED | 0 | 22 | 0 |
| single_vertex | NOT_VIOLATED | NOT_VIOLATED | 0 | 0 | null |
| all_zero_weights (K4) | NOT_VIOLATED | NOT_VIOLATED | 0 | 0 | null |
| k5 | INVALID (K5 cert.) | INVALID | 3 | 5/3 | 9/5 |
| k33 | INVALID (K3,3 cert.) | INVALID | 0 | 0 | null |
| k5_subdivided (n = 15) | INVALID (K5 cert.) | INVALID | 0 | 5 | 0 |
| c5_x_sixth (min odd cycle 5/6) | INVALID | INVALID | 1 | 5/6 | 6/5 |
| k4_x_zero_on_one (min 2/3) | INVALID | INVALID | 2 | 1 | 2 |
| wheel5_third | NOT_VIOLATED | NOT_VIOLATED | 2 | 2 | 1 |
| c5_plus_k4 (disconnected) | NOT_VIOLATED | NOT_VIOLATED | 3 | 7/3 | 9/7 |
| random_planar_0..8 (n 8–18, tight x) | NOT_VIOLATED | NOT_VIOLATED | brute | brute | brute |
| random_planar_9_n15 (x scaled 9/10) | INVALID | INVALID | 8 | 589041/15400 | 123200/589041 |
| 16 malformed / non-simple inputs | INVALID | INVALID | – | – | – |

## Stress and differential runs

- `bench/stress.py` vs brute force, random planar graphs (stacked
  triangulations + flips, edge-deleted subgraphs, grids with/without
  diagonals), n ≤ 18, five LP-point families (positive, with zeros, 1/3,
  scaled to be exactly tight, scaled 99/100 so infeasible), random
  thresholds: 3000 cases (seed 11) and 5000 cases (seed 31), plus 800
  triangulation-plus-one-edge inputs that must be certified non-planar.
  0 failures. Status mix in the 5000 run: 3939 NOT_VIOLATED, 892 INVALID,
  169 VIOLATED (lowered thresholds). Every field compared: total,
  max_bipartite, tau, min_odd_cycle_weight, lp_feasible, lp_value, gap.
- DP vs B&B, 200 random planar graphs, n = 20–60: all agree (max width 7).
- Mutation tests: a DP that ignores conflicts, and a B&B returning a wrong
  value, both end in ERROR.

## Timings (one core, Windows host, `bench/bench.py`, x = 1/3)

| instance | n | m | width | B | DP s | B&B s | B&B nodes | verdict s |
|---|---|---|---|---|---|---|---|---|
| triangulation/unit | 40 | 114 | 4 | 28 | 0.03 | 0.02 | 595 | 0.06 |
| mixed-triang. 0/unit | 40 | 114 | 5 | 25 | 0.03 | 0.17 | 4331 | 0.20 |
| mixed-triang. 2/unit | 40 | 114 | 7 | 25 | 0.04 | 0.15 | 3665 | 0.18 |
| tri-grid 5x8/mixed | 40 | 95 | 6 | 620 | 0.03 | 0.02 | 549 | 0.05 |
| triangulation/unit | 60 | 174 | 5 | 40 | 0.07 | 2.91 | 33623 | 3.37 |
| triangulation/big | 60 | 174 | 5 | 23392125 | 0.09 | 1.13 | 8217 | 1.21 |
| planar 0.9/small | 60 | 155 | 5 | 116 | 0.08 | 1.42 | 10049 | 1.55 |
| mixed-triang. 1/unit | 60 | 174 | 7 | 40 | 0.10 | 5.03 | 56625 | 5.25 |
| mixed-triang. 2/unit | 60 | 174 | 5 | 38 | 0.09 | 9.03 | 91161 | 9.09 |
| tri-grid 6x10/unit | 60 | 149 | 8 | 40 | 0.12 | 0.15 | 1367 | 0.29 |
| tri-grid 6x10/mixed | 60 | 149 | 8 | 957 | 0.13 | 0.42 | 4323 | 0.54 |

Worst seen: n = 60 random triangulation, unit weights, B&B 27 s
(290k nodes); 12 such graphs ran 0.7–27 s. Non-uniform weights are much
faster for B&B. The DP is ≤ 0.15 s throughout. B&B is the bottleneck
on unit-weight maximal planar graphs.

## Limitations

- B&B is exponential; unit-weight triangulations at n = 60 take seconds to
  ~30 s, larger n or adversarial instances may take much longer.
- The DP refuses (ERROR) when the min-fill width exceeds 13 (3^14 table
  entries per bucket). No planar test graph exceeded width 8.
- For non-planar inputs, B(w) is computed only when n ≤ 24 and width ≤ 9
  (informational), else `max_bipartite`/`tau` are null.
- Planarity reuses DMP code adapted from bkkp-vaf verifier A (same model
  family). Both answers are certified by independent checks, so a shared
  bug could only cause ERROR, but it is not an independent algorithm.
- Generators produce planar graphs by construction; brute force does not
  re-test planarity.
- Lean: none (this is a verifier, not a claim).

## SPEC ambiguities (not patched)

1. SPEC header says frozen 2026-12-06; today is 2026-12-05.
2. "K₄ with triangles: GW's own example" does not say which graph or
   weights. Used K4 itself (its odd cycles are its four triangles), unit
   weights, x = 1/3: gap exactly 3/2, so NOT_VIOLATED; VIOLATED reached
   only with `--test-threshold 4/3`. If GW's example is a different graph
   (e.g. K4 with extra triangles glued on), it is not covered.
3. `gap` when `lp_value` = 0 is undefined in the SPEC. I emit
   `gap: null`, status NOT_VIOLATED if feasible. (A feasible x with
   Σ w x = 0 forces τ = 0: supp(x) meets every odd cycle and has weight 0.)
4. Integer outputs (`total`, `max_bipartite`, `tau`) are emitted as
   strings like the rationals; `n`, `m` as JSON integers. Field names
   beyond the SPEC list: `planarity_certificate`, `max_bipartite_set`,
   `max_bipartite_colouring`, `min_odd_cycle`, `min_odd_cycle_weight`,
   `bb_nodes`, `threshold`, `reason`, `witness_sha256`, `method`.
5. Status precedence for several failures: parse → simple → planar →
   lp_feasible. The fields that can be computed are still reported.
6. The SPEC does not say whether `lp_point` may be non-reduced (`2/4`) or
   whether weights may be rationals; I accept the former and reject the
   latter. Verifier B may differ on these edge cases.
