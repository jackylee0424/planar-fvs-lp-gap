# Goemans–Williamson's 1996 planar FVS conjecture is false

M. X. Goemans and D. P. Williamson, *Primal-dual approximation algorithms for feedback problems
in planar graphs*, IPCO 1996, LNCS 1084, pp. 147–161, **Conjecture 8** (p. 159):

> "ρ_FVS = 3/2, ρ_D-FVS = 3/2 and ρ_BIP = 3/2."

Here ρ_FVS is the integrality gap of the cycle LP for the feedback vertex set problem in planar
graphs: the worst case, over planar simple graphs G with vertex weights w ≥ 0, of τ_w(G)/τ*_w(G),
where

- τ_w(G) is the minimum weight of a vertex set meeting every cycle, and
- τ*_w(G) is the minimum of Σ w_v x_v over x ≥ 0 with Σ_{v ∈ C} x_v ≥ 1 for every cycle C.

GW prove ρ_FVS ≥ 3/2 (p. 158), so the FVS part of the conjecture says τ_w(G) ≤ (3/2)·τ*_w(G)
for every such instance. (The journal version is Combinatorica 18(1) (1998) 37–59; we have not
checked its numbering.)

**The FVS part is false.** The 29-vertex planar graph G29 of Cames van Batenburg, Goedgebeur
and Jooken, with unit weights, has

  τ(G29) = 15  and  τ*(G29) ≤ 29/3,  so  τ/τ* ≥ 45/29 ≈ 1.5517 > 3/2.

So ρ_FVS ≥ 45/29.

## Credit

**The graph and the hard work are not ours.** Cames van Batenburg, Goedgebeur and Jooken found
G29 and proved that its largest induced forest has only 14 of its 29 vertices, refuting the
Albertson–Berman conjecture (every planar graph has an induced forest on at least half its
vertices): *arXiv:2608.23260* (24 Aug 2026); the graph is
[House of Graphs entry 57246](https://houseofgraphs.org/graphs/57246).

**The implication is Goemans and Williamson's.** On p. 159 they remark that x ≡ 1/3 is always
feasible for the LP, so ρ_FVS = 3/2 would give every planar graph a feedback vertex set of size
at most n/2, the statement conjectured by Akiyama–Watanabe and Albertson–Berman. Any
counterexample to Albertson–Berman therefore refutes the FVS part of Conjecture 8.

Our contribution is only to note that consequence, to check it, and to formalise it in Lean.

## The proof

Let G = G29 (29 vertices, 80 edges, planar, simple) with unit weights.

1. **τ = 15.** A vertex set T meets every cycle exactly when G − T is a forest, so
   τ(G) = 29 − a(G), where a(G) is the largest number of vertices inducing a forest. Cames van
   Batenburg–Goedgebeur–Jooken show a(G) = 14; we re-check it below. So τ(G) = 15.
2. **τ* ≤ 29/3.** Every cycle of a simple graph has at least 3 vertices, so x ≡ 1/3 satisfies
   Σ_{v ∈ C} x_v ≥ 1 for every cycle C. Its value is 29/3.
3. **The gap.** τ/τ* ≥ 15/(29/3) = 45/29, and 45/29 > 3/2 because 45·2 = 90 > 87 = 3·29.

The exact value of τ*(G29) was not computed. It is at most 29/3, so the true gap of G29 may be
larger than 45/29.

## Check it yourself

Python 3.8 or newer, standard library only, a few seconds:

```sh
python check.py
```

It runs a self-test, then checks `witness/G29.json`: simplicity; that the graph6 string of
House of Graphs 57246 gives the same edges; planarity twice (face tracing of a rotation system
with V − E + F = 2, and an integer straight-line drawing checked for crossings); a(G) exactly,
by a branch and bound whose answer is re-checked; and the LP point x ≡ 1/3. The self-test
compares the branch and bound with brute force over all 2ⁿ subsets on 10 named graphs and 500
random graphs with n ≤ 13, and checks that the planarity tests reject K₅, K₃,₃ and bad
drawings. Output:

```
self-test     planarity checks: 7 controls (K5, K3,3, crossing and degenerate drawings rejected)
self-test     B&B = brute force = hand value on 10 named graphs; B&B = brute force on 500 random graphs with n <= 13 (1.1 s)

== witness/G29.json
   sha256        45d4d05899c9c5e16702379bfcefc972f4d20428843846cefd7ae526c8913ab2
   sha256        matches SHA256SUMS
   graph         n = 29, m = 80, simple, unit weights
   graph6        G29.g6 decodes to the same 80 edges
   planar        yes: rotation system, V - E + F = 29 - 80 + 53 = 2 (1 component; face lengths [3, 4])
   planar        yes: integer straight-line drawing, no crossings (3160 edge pairs)
   a(G)          14   largest induced forest, by branch and bound (37289 nodes, 939 cycles of length <= 6, 0.3 s)
                 attained by [0, 1, 2, 5, 7, 8, 12, 14, 18, 24, 25, 26, 27, 28]
   tau(G)        15 = 29 - 14   minimum feedback vertex set (unit weights); n/2 = 29/2
   LP point      x = 1/3 on every vertex: feasible (simple graph, every cycle has >= 3 vertices; 54 triangles, where x(C) = 1 exactly); value 29/3
   ratio         tau / tau* >= 15 / (29/3) = 45/29 = 1.551724   (> 3/2)
   verdict       REFUTES Goemans-Williamson Conjecture 8, FVS part (rho_FVS = 3/2)

ALL OK: 1 witness(es) give tau/tau* > 3/2
```

`sha256sum -c SHA256SUMS` in `witness/` checks the witness files.

## How it was verified

| Check | Method | Result |
|---|---|---|
| [`check.py`](check.py) | rotation system + Euler, and a straight-line drawing; branch and bound with a cycle-packing bound, cross-checked against brute force in its self-test | planar, a = 14, τ/τ* ≥ 45/29 |
| [`verifier-a/`](verifier-a/) (Claude Opus 5.5) | Demoucron–Malgrange–Pertuiset planarity, certified by a rotation system; max induced forest by a tree-decomposition DP *and* a branch and bound, which must agree | planar, max forest 14 |
| [`verifier-b/`](verifier-b/) (GPT-6.2 Astra, via the Codex CLI) | its own Demoucron planarity test with an Euler check; max induced forest by a frontier DP over a path decomposition | planar, max forest 14 |
| [`lean/`](lean/) (Lean 4 + Mathlib) | full formal proof, below | ¬ Conjecture 8 (FVS part) |

- **The two verifiers** are exact, standard-library Python, and were written blind to each
  other, by different model families, for an earlier project: the counterexample to the
  Bonamy–Kardoš–Kelly–Postle fractional vertex-arboricity conjecture
  ([fractional-arboricity](https://github.com/jackylee0424/fractional-arboricity)). That
  conjecture is about triangle-free graphs, so both return status **INVALID** on G29, which
  has triangles. They still compute planarity and the largest induced forest exactly, and both
  report planar = true and max_forest = 14 with unit weights. Which fields to read:
  [`verifier-a/README.md`](verifier-a/README.md), [`verifier-b/README.md`](verifier-b/README.md).
  To replay both (about 2 seconds):

  ```sh
  python run_verifiers.py
  ```

  They accept only the claim label `"bkkp-vaf-violation"`, so the script runs them on a copy of
  `witness/G29.json` with only that label changed, checks the fields above, and compares the
  output with the recorded `verifier-*/G29.output.json`.
- **Lean** (`lean/`, Lean 4 v4.29.1, Mathlib v4.29.1):
  - `GwFvs.gw_conjecture_fvs_false : ¬ GWConjectureFVS`: for planar simple graphs with weights
    w ≥ 0 and every LP-feasible x, some FVS T has w(T) ≤ (3/2)·Σ w_v x_v. This is false;
  - `GwFvs.gw_conjecture_fvs_inf_false : ¬ GWConjectureFVSInf`, the same with τ_w and τ*_w
    written as infima, and `GwFvs.gwConjectureFVS_iff_inf` proving the two forms equivalent;
  - `GwFvs.G29.tau_eq`: some FVS of G29 has 15 vertices, and every FVS has at least 15;
  - `GwFvs.G29.planar`: G29 has a straight-line plane drawing (explicit integer coordinates);
  - `GwFvs.G29.ratio : 45/29 ≤ τ(G29)/τ*(G29) ∧ 3/2 < 45/29`.

  Each depends only on the axioms `[propext, Classical.choice, Quot.sound]`; there is no
  `sorry` and no `native_decide`. An FVS is defined as a vertex set meeting every cycle (a
  Mathlib `Walk.IsCycle`), and `GwFvs.isFVS_iff_isAcyclic` proves this is the same as the
  complement inducing a forest. The bound a(G29) ≤ 14 is a kernel-checked branch and bound
  with 36,305 nodes. Definitions and modelling choices: [`lean/README.md`](lean/README.md).
  To build:

  ```sh
  cd lean && lake exe cache get && lake build    # about 2 minutes on 8 threads, peak about 10 GB RAM
  ```

## Remarks: larger gaps from other Albertson–Berman counterexamples

The same arithmetic, τ ≥ n − a(G) and τ* ≤ n/3, applies to the other recent counterexamples.
We have not verified these graphs, and these remarks are not in Lean; the numbers are
arithmetic on the authors' stated values.

- **Jung** (arXiv:2608.17350): a family M_k with 31k vertices and a(M_k) = 15k. Then
  τ = 16k and τ/τ* ≥ 16k/(31k/3) = 48/31 ≈ 1.548.
- **Cames van Batenburg–Goedgebeur–Jooken** (arXiv:2608.23260) also give a family with
  a(G) ≤ 25n/52 asymptotically. Then τ ≥ 27n/52 and τ/τ* ≥ (27n/52)/(n/3) = 81/52 ≈ 1.558
  in the limit.

Cames van Batenburg–Goedgebeur–Jooken report that 29 is the smallest order of a counterexample
to Albertson–Berman. If so, unit weights with x ≡ 1/3 cannot beat 3/2 on fewer vertices; smaller
graphs might still do so with other weights or a smaller τ*. We have not looked.

## What this does not refute

- **The D-FVS and BIP parts** of Conjecture 8 (directed cycles in planar digraphs; odd cycles)
  are untouched. G29 is undirected and the argument is about all cycles. For BIP, the
  corresponding n/2 statement follows from the Four Colour Theorem, so there is no analogue.
- **Upper bounds.** The best published upper bound on ρ_FVS that we know of is 2.4
  (Berman–Yaroslavtsev, APPROX 2012; also Table 2 of Schlomberg–Thiele–Vygen, below). So now
  45/29 ≤ ρ_FVS ≤ 2.4.

## Novelty

As of **2026-12-05** we have **not found this consequence in print**. The papers giving the
Albertson–Berman counterexamples (Makarov, arXiv:2608.13964; Jung, arXiv:2608.17350; Cames van
Batenburg–Goedgebeur–Jooken, arXiv:2608.23260) do not mention Goemans–Williamson or LP gaps.
The most recent survey table we found (Schlomberg–Thiele–Vygen, SIAM J. Discrete Math. 2025,
Table 2) still gives [1.5, 2.4] for the planar cycle-transversal LP gap. Since the consequence
is the contrapositive of GW's own remark, others may well have noticed it; please tell us if we
missed a source.

## Related

- [github.com/jackylee0424/fractional-arboricity](https://github.com/jackylee0424/fractional-arboricity):
  a counterexample to the Bonamy–Kardoš–Kelly–Postle conjecture that triangle-free planar graphs
  have fractional vertex-arboricity at most 8/5. The two verifiers here come from that project.

## Provenance

The work was done by AI agents, Claude Opus 5.5 (Anthropic) and GPT-6.2 Astra (OpenAI, via the
Codex CLI), directed and checked by the repository author.

- **Noticing the consequence, the literature and novelty checks, `check.py` and the Lean
  proof:** Claude Opus 5.5 agents.
- **Verifier A:** Claude Opus 5.5. **Verifier B:** GPT-6.2 Astra, written without seeing
  verifier A. Both were written for the earlier project and reused here unchanged.
- **Logs:** [`lean/LOG.md`](lean/LOG.md), [`verifier-a/LOG.md`](verifier-a/LOG.md),
  [`verifier-b/LOG.md`](verifier-b/LOG.md).

## Layout

```
check.py            stand-alone exact checker (stdlib only), with a self-test
run_verifiers.py    replays verifier A and B on G29 and compares with their recorded outputs
witness/            G29.json (edges, unit weights), G29.g6 (House of Graphs 57246),
                    G29.embedding.json (rotation system and integer drawing), SHA256SUMS
verifier-a/         verifier A (Claude Opus 5.5): verify.py, LOG.md, G29.output.json
verifier-b/         verifier B (GPT-6.2 Astra): verify.py, forest.py, planarity.py, LOG.md,
                    G29.output.json
lean/               Lean 4 + Mathlib proof; gen/ holds the generators of its certificate data
```

Witness format: `{"claim": "planar-fvs-lp-gap", "n": 29, "edges": [[u, v], …],
"weights": ["1", …], "note": …}`, with vertices `0 … 28` labelled as in the graph6 string.
