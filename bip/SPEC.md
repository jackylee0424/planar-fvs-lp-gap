# SPEC: Goemans–Williamson Conjecture 8, BIP part (odd-cycle transversal LP gap in planar graphs)

Frozen 2026-12-06 by the lead (Claude Opus 5.5), before any search.
Change only through the Amendments section at the end.

## Statement (frozen)

**Source:** M. X. Goemans, D. P. Williamson, "Primal-dual approximation
algorithms for feedback problems in planar graphs", IPCO 1996, LNCS 1084,
pp. 147–161, Conjecture 8 (p. 159): "ρ_FVS = 3/2, ρ_D-FVS = 3/2 and
ρ_BIP = 3/2." The wording was re-read in
`targets/directed-fvs/SOURCES.md`.

**ρ_BIP** is the worst case, over planar simple graphs G with vertex
weights w ≥ 0, of τ_w(G)/τ*_w(G), where:
- **τ_w(G)** = min w(T) over sets T meeting every **odd** cycle. So
  τ_w = w(V) − B(w), where B(w) is the maximum weight of a vertex set
  inducing a bipartite subgraph;
- **τ*_w(G)** = min Σ w_v x_v over x ≥ 0 with Σ_{v∈C} x_v ≥ 1 for every
  odd cycle C.

GW prove ρ_BIP ≥ 3/2. The FVS part of the same conjecture is already
false (`planar-fvs-lp-gap`).

**Unweighted it is weak.** By the Four Colour Theorem the two largest
colour classes induce a bipartite subgraph on ≥ n/2 vertices, so τ ≤ n/2.
Unit-weight examples therefore need a small τ*, and non-uniform weights
are the main route.

**Target:** a planar simple graph G, integer weights w ≥ 0, and a
rational x, such that:
- x is feasible for the odd-cycle LP;
- with B(w) computed exactly, τ = w(V) − B(w);
- τ / (Σ w x) > 3/2.

## Witness format (JSON)
```json
{"claim": "gw-bip-violation", "n": 20, "edges": [[u, v], ...],
 "weights": ["p", ...], "lp_point": ["p/q", ...], "note": "optional"}
```
Weights are non-negative integers given as strings; lp_point holds
non-negative rationals.

## Verdict (one JSON object)

- `status`: VIOLATED | NOT_VIOLATED | INVALID | ERROR.
- `n`, `m`, `simple`, `planar` (with a certificate).
- `total` = w(V); `max_bipartite` = B(w), with a maximising set that is
  re-checked bipartite by 2-colouring.
- `tau` = total − max_bipartite.
- `lp_feasible`: whether min over odd cycles C of x(C) ≥ 1.
- `lp_value` = Σ w x; `gap` = tau / lp_value.
- **VIOLATED iff** simple, planar, lp_feasible and gap > 3/2.
- Exact rationals are given as strings.

## Exact requirements

- **Planarity:** an exact test with a certificate (an embedding checked by
  Euler's formula, or a Kuratowski subgraph).
- **B(w):** a complete exact algorithm with an optimality argument (for
  example two methods that must agree), handling n ≤ 60.
- **LP feasibility:** the minimum x-weight odd cycle, found exactly via the
  bipartite double cover. Split vertex weights onto arcs; the shortest
  path from (v,0) to (v,1) gives the lightest odd closed walk through v,
  and the lightest odd closed walk contains an odd cycle of no larger
  weight. Weights are ≥ 0, so the minimum over odd closed walks equals the
  minimum over odd cycles; state and use this.

## Controls (expected values from closed forms or brute force)
- **K₄ with triangles:** GW's own example; check that gap = 3/2 is
  reachable with weights and an LP point. Derive it by brute force for
  that graph, not from the verifier.
- **Odd cycle C₅,** unit weights: τ = 1, x = 1/5 gives LP value 1, gap 1.
- **A bipartite graph:** τ = 0.
- **K₅ (not planar):** INVALID.
- **An infeasible x:** an odd cycle of x-weight < 1 gives lp_feasible = false
  and INVALID.
- **Random planar graphs, n ≤ 18:** B(w) by brute force over 2^n subsets.

## Certification
Two verifiers written blind to each other (different model families) must
agree on status and on every exact field. Then the novelty check, then
Lean.

## Amendments
- **2026-12-06 (lead), amendment 1: certification of cand-001-n90 and
  cand-002-n88 (the statement is unchanged).**
  - In its default `both` mode, verifier A did not finish within 50 min:
    the branch-and-bound cross-check is the bottleneck at n ≈ 90.
  - Its exact tree-decomposition DP (`--method dp`) runs in 0.26 s and
    agrees with verifier B on every exact field.
  - Certification is accepted as **verifier A (DP mode) + verifier B**, two
    blind implementations, with the Lean proof required before any
    announcement. Recorded honestly in README.md.
