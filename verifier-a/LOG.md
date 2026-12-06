# Verifier A, BKKP Conj. 1.2 (va_f <= 8/5): log

**Author:** Claude Opus 5.5 (sub-agent, lane "verifier A"), 2026-12-05.
**Blindness:** I did not read the search code, any other verifier, or
any earlier induced-forest code in the working repository. Inputs were the
project's agent instructions, its verification standards and `../SPEC.md`.
**Lean status:** none. This is a Python checker; nothing here is formalised.

## Run

```
python verify.py witness.json                  # one JSON verdict on stdout
python verify.py witness.json --method both    # force DP and B&B, no budget
python verify.py witness.json --verbose        # also print the rotation system
python controls/run_controls.py                # all controls, exit 0 iff all pass
python -m pytest -q tests                      # from verifier-a/
python controls/make_controls.py               # regenerate controls (brute force)
python bench/bench.py 10                       # timings
python bench/stress_bruteforce.py 1500 14 1    # differential vs brute force
```

Standard library only (Python 3.12). networkx is not installed on the
Windows host, so there is no networkx cross-check; both planarity outcomes
carry their own certificates instead (below).

## Design

| Step | Method | What certifies it |
|---|---|---|
| Parse | strict JSON: no floats, NaN, duplicate or unknown keys; weights `p` or `p/q` strings, no sign, no leading zeros, q > 0 | INVALID on any deviation |
| Simple | loops and repeated edges (either orientation) | INVALID |
| y != 0 | all-zero weights | INVALID |
| Planar | DMP (Demoucron-Malgrange-Pertuiset) on each biconnected block, merged into one rotation system | independent check: every rotation is a cyclic permutation of N(v); face tracing gives V - E + F = 2 per component |
| Non-planar | edge-minimal non-planar subgraph by deletion | checked directly to be a subdivision of K5 or K3,3 (branch degrees, paths, all pairs) |
| Triangle-free | N(u) and N(v) disjoint for every edge | the triangle is reported |
| max_F y(F) | integer weights after scaling by the lcm of denominators; (1) DP over a validated nice tree decomposition, (2) branch and bound | forest re-checked acyclic (|E(G[F])| = |F| - components) and weight recomputed; DP and B&B must agree |
| Decision | VIOLATED iff simple, planar, triangle-free and total/max > 8/5 (strict, exact) | a would-be VIOLATED is always re-run with both algorithms to completion |

Method `auto` (default): DP when the decomposition width is <= 10, with
B&B as a cross-check under a 30 000-node budget (the verdict records whether
the cross-check finished); for width > 10, B&B alone with no budget.

DP: state per bag = which bag vertices are in the forest, plus the partition
of those vertices into components of the partial forest below. Edges are
introduced once, just before their first endpoint is forgotten; a join
merges the two partitions with a union-find and rejects a cycle. Elimination
order: min-fill, best of 65 orderings (seeded random tie-breaks).

B&B bound: forced deletions (an undecided vertex with two edges into one
included tree), plus the larger of (a) the ceiling of the fractional knapsack
min w(X) s.t. sum (deg'(x) - 1) >= m' - n' + 1 on each component of the
residual multigraph (included trees contracted), and (b) greedy packing of
short cycles (disjoint in undecided vertices) plus (a) on what remains.
Safe reductions: weight-0 vertices out; residual degree <= 1 in.

## Session 2026-12-05

- Wrote `verify.py`, `gen.py` (test generators), `controls/` (generator,
  brute force, expected values, runner), `tests/test_verify.py`, `bench/`.
- First DP run returned a non-forest; the forest check caught it (ERROR,
  not a wrong verdict). Cause: the reconstruction collected a vertex once
  per branch it was introduced in. Fixed by recording membership per vertex
  and checking that branches agree.
- First B&B used a fixed BFS order and only bound (a); it took 1.2M nodes
  (106 s) on the 3x3x3 box surface with weights in {0..3}. Added
  reductions and bound (b). Dynamic branching (max residual degree) was
  much worse on uniform weights (node limit hit); went back to the static
  BFS order.
- Measured DP time against width: width 8: 0.8 s, 9: 1.9 s, 10: 6.4 s
  (n = 56-60). min-fill width of the box surfaces: 3x3x3: 13, 2x3x4: 11,
  1x4x5: 12, so these go to B&B.

## Results (2026-12-05)

### Controls (`python controls/run_controls.py`)

Expected values: closed forms named in `controls/expected.json`, and for
every control with n <= 20 the brute force over all 2^n subsets
(`controls/bruteforce.py`, shares no code with `verify.py`), which agreed
with every closed form. The `s` column includes Python start-up (~0.12 s).

| control | expected | got | ratio | expected ratio | result | s |
|---|---|---|---|---|---|---|
| q3_uniform | NOT_VIOLATED | NOT_VIOLATED | 8/5 | 8/5 | PASS | 0.13 |
| dodecahedron_uniform | NOT_VIOLATED | NOT_VIOLATED | 10/7 | 10/7 | PASS | 0.16 |
| k4_uniform | INVALID | INVALID | 2 | 2 | PASS | 0.12 |
| k33_uniform | INVALID | INVALID | 3/2 | 3/2 | PASS | 0.14 |
| tree_random_weights | NOT_VIOLATED | NOT_VIOLATED | 1 | 1 | PASS | 0.14 |
| c5_uniform | NOT_VIOLATED | NOT_VIOLATED | 5/4 | 5/4 | PASS | 0.13 |
| k5_uniform_positive | INVALID | INVALID | 5/2 | 5/2 | PASS | 0.14 |
| q3_planted_v0_2 | NOT_VIOLATED | NOT_VIOLATED | 3/2 | 3/2 | PASS | 0.13 |
| q3_planted_v5_7over3 | NOT_VIOLATED | NOT_VIOLATED | 28/19 | 28/19 | PASS | 0.13 |
| q3_uniform_2over3 | NOT_VIOLATED | NOT_VIOLATED | 8/5 | 8/5 | PASS | 0.14 |
| q3_test_threshold_3_2 | VIOLATED | VIOLATED | 8/5 | 8/5 | PASS | 0.16 |
| two_cubes | NOT_VIOLATED | NOT_VIOLATED | 8/5 | 8/5 | PASS | 0.15 |
| cube_plus_edge | NOT_VIOLATED | NOT_VIOLATED | 10/7 | 10/7 | PASS | 0.14 |
| c4_c5_isolated | NOT_VIOLATED | NOT_VIOLATED | 141/131 | 141/131 | PASS | 0.13 |
| petersen_uniform | INVALID | INVALID | 10/7 | 10/7 | PASS | 0.13 |
| k5_subdivided | INVALID | INVALID | 5/4 | 5/4 | PASS | 0.14 |
| k33_subdivided | INVALID | INVALID | 15/13 | 15/13 | PASS | 0.13 |
| grid4x4_uniform | NOT_VIOLATED | NOT_VIOLATED | 4/3 | 4/3 | PASS | 0.13 |
| grid4x5_random | NOT_VIOLATED | NOT_VIOLATED | 49/45 | 49/45 | PASS | 0.14 |
| single_vertex | NOT_VIOLATED | NOT_VIOLATED | 1 | 1 | PASS | 0.12 |
| q3_one_nonzero | NOT_VIOLATED | NOT_VIOLATED | 1 | 1 | PASS | 0.13 |
| bad_float_weight | INVALID | INVALID | None | - | PASS | 0.13 |
| bad_decimal_string | INVALID | INVALID | None | - | PASS | 0.12 |
| bad_negative_weight | INVALID | INVALID | None | - | PASS | 0.13 |
| bad_zero_denominator | INVALID | INVALID | None | - | PASS | 0.13 |
| bad_all_zero | INVALID | INVALID | None | - | PASS | 0.13 |
| bad_duplicate_edge | INVALID | INVALID | None | - | PASS | 0.13 |
| bad_self_loop | INVALID | INVALID | None | - | PASS | 0.13 |
| bad_edge_range | INVALID | INVALID | None | - | PASS | 0.13 |
| bad_weight_count | INVALID | INVALID | None | - | PASS | 0.12 |
| bad_unknown_key | INVALID | INVALID | None | - | PASS | 0.13 |
| bad_duplicate_key | INVALID | INVALID | None | - | PASS | 0.13 |
| bad_claim | INVALID | INVALID | None | - | PASS | 0.13 |
| bad_n_bool | INVALID | INVALID | None | - | PASS | 0.12 |
| bad_not_json | INVALID | INVALID | None | - | PASS | 0.13 |
35/35 pass

`q3_test_threshold_3_2` uses the test-only `--test-threshold` knob; the
verdict then carries `"TEST_THRESHOLD_NOT_SPEC": true`. It is the only way
to exercise the VIOLATED branch, since the SPEC positive control (K5) must
be INVALID.

### Tests

`python -m pytest -q tests`: 43 passed (about 28 s). Covers: controls;
DP and B&B against brute force on 240 random graphs (n <= 14, planar and
not); full verdicts at n = 18, 19, 20 against brute force; DP = B&B on
random quadrangulations n = 30, 40, 60; planarity certificates on planar
families (random triangulations up to n = 60, quadrangulations, grids,
box surface) and non-planar ones (K5, K3,3, K3,4, K6, Petersen, Q4,
triangulation plus an edge), 120 random sparse graphs with every outcome
certified; the Kuratowski and rotation checkers reject bad certificates;
triangle detection against all triples; strict rational parsing; threshold
strictness and scale invariance; determinism and sha256; a would-be
violation is re-run by both algorithms.

### Differential against brute force (`bench/stress_bruteforce.py`)

- 1500 random graphs, n <= 14, seed 1: all agree (1276 NOT_VIOLATED,
  224 INVALID); 23.6 s.
- 150 random graphs, n <= 18, seed 2: all agree; 26.9 s.
- 16 graphs with n = 19 or 20 (quadrangulations and subgraphs): all agree; 64 s.

DP against B&B, both unbudgeted, on n = 60 min-degree-3 quadrangulations:
3/3 agree (uniform 44 and 44, mixed 6884); B&B took 1-55 s, DP < 1 s.

### Timings (`python bench/bench.py 10`, default `auto`, one core, machine busy)

| family | n | weights | reps | width min-max | median s | max s | DP max s | BB max s (completed) | BB cross-checks completed |
|---|---|---|---|---|---|---|---|---|---|
| random quadrangulation | 30 | uniform | 10 | 4-5 | 0.04 | 0.06 | 0.01 | 0.03 | 10/10 |
| random quadrangulation | 30 | mixed | 10 | 3-4 | 0.04 | 0.06 | 0.01 | 0.03 | 10/10 |
| random quadrangulation | 40 | uniform | 10 | 4-5 | 0.12 | 0.26 | 0.01 | 0.20 | 10/10 |
| random quadrangulation | 40 | mixed | 10 | 4-5 | 0.13 | 0.37 | 0.01 | 0.30 | 10/10 |
| random quadrangulation | 60 | uniform | 10 | 4-6 | 2.95 | 5.52 | 0.03 | 4.39 | 8/10 |
| random quadrangulation | 60 | mixed | 10 | 4-6 | 0.73 | 5.23 | 0.03 | 2.09 | 9/10 |
| random quadrangulation, min deg 3 | 30 | uniform | 10 | 4-5 | 0.17 | 0.54 | 0.01 | 0.49 | 10/10 |
| random quadrangulation, min deg 3 | 30 | mixed | 10 | 4-7 | 0.10 | 0.24 | 0.10 | 0.20 | 10/10 |
| random quadrangulation, min deg 3 | 40 | uniform | 10 | 4-8 | 1.31 | 3.50 | 0.26 | 2.35 | 9/10 |
| random quadrangulation, min deg 3 | 40 | mixed | 10 | 4-6 | 0.40 | 1.54 | 0.04 | 1.47 | 10/10 |
| random quadrangulation, min deg 3 | 60 | uniform | 10 | 5-8 | 5.57 | 6.70 | 0.95 | 0.00 | 0/10 |
| random quadrangulation, min deg 3 | 60 | mixed | 10 | 4-7 | 3.11 | 4.99 | 0.15 | 3.32 | 5/10 |
| box surface 2x2x5 | 50 | uniform | 1 | 8 | 1.41 | 1.41 | 1.19 | 0.10 | dp+bb |
| box surface 2x2x5 | 50 | mixed | 1 | 8 | 3.83 | 3.83 | 1.28 | 2.54 | dp+bb |
| box surface 2x3x4 | 54 | uniform | 1 | 11 | 0.70 | 0.70 | 0.00 | 0.55 | bb |
| box surface 2x3x4 | 54 | mixed | 1 | 11 | 2.49 | 2.49 | 0.00 | 2.48 | bb |
| box surface 1x4x5 | 60 | uniform | 1 | 11 | 0.74 | 0.74 | 0.00 | 0.58 | bb |
| box surface 1x4x5 | 60 | mixed | 1 | 11 | 28.52 | 28.52 | 0.00 | 28.52 | bb |
| box surface 3x3x3 | 56 | uniform | 1 | 12 | 0.39 | 0.39 | 0.00 | 0.21 | bb |
| box surface 3x3x3 | 56 | mixed | 1 | 12 | 6.78 | 6.78 | 0.00 | 6.78 | bb |

"BB cross-checks completed" counts runs where the 30 000-node cross-check
finished; the DP result stands either way. Box surfaces have min-fill
width 11-12 and use B&B alone; the slowest seen was 28.5 s (1x4x5, mixed
weights).

## SPEC ambiguities (reported, SPEC not edited)

1. Rational output format is not fixed. I print reduced `p/q`, and `p` when
   the denominator is 1 (as Python's `str(Fraction)`), e.g. `"1"`, `"8/5"`.
2. Weight strings: the SPEC says `"p/q"`. I also accept the integer form
   `"p"` and non-reduced fractions (`"10/5"`); I reject signs, leading
   zeros, decimals, exponents and JSON numbers.
3. All-zero weights (y = 0) and n = 0: not stated how to report. I return
   INVALID.
4. Non-simple input: the SPEC verdict has no `simple` field; I added
   `simple` and return INVALID.
5. For INVALID graphs (non-planar or with a triangle) I still report the
   exact ratio when the decomposition width is <= 9 (so the K5 control
   shows 5/2); otherwise the ratio is null with a reason.
6. Extra verdict keys: `simple`, `threshold`, `margin` (ratio - 8/5),
   `reasons`, `certificates` (planarity embedding or Kuratowski subgraph,
   triangle, algorithm statistics, scale), and `TEST_THRESHOLD_NOT_SPEC`
   when the test knob is used. `witness_sha256` hashes the raw file bytes.
7. The SPEC positive control can only be INVALID, so no SPEC control
   exercises VIOLATED; hence the test-threshold control.
8. Isolated vertices and disconnected graphs are accepted (nothing in the
   SPEC excludes them).

## Limitations

- No proof-assistant check; Lean status: none.
- Not run against verifier B (blind by design); the lead should run the
  differential.
- Running time is not bounded by a theorem. The DP is exponential in the
  decomposition width (width 10 is about 6 s; widths 11-13 are not run by
  default). For wider graphs B&B is the only algorithm run, with no node
  budget and no cross-check unless the ratio exceeds 8/5, in which case
  the DP is also run at any width, which may be slow.
- Under `auto`, the B&B cross-check of the DP is skipped when it exceeds
  30 000 nodes (recorded in `certificates.max_forest.bb_note`). This
  happened on all 10 n = 60 min-degree-3 uniform cases.
- The DP keeps every table for back-pointers; memory at width 10 is about
  250 000 states per table, untested beyond that.
- `gen.py` (tests only) uses `verify.py`'s embedding to obtain the faces of
  box surfaces; the generators are not part of the verdict.

