# Goemans–Williamson's 1996 planar feedback conjectures: the FVS and BIP parts are false

M. X. Goemans and D. P. Williamson, *Primal-dual approximation algorithms for feedback problems
in planar graphs*, IPCO 1996, LNCS 1084, pp. 147–161, **Conjecture 8** (p. 159):

> "ρ_FVS = 3/2, ρ_D-FVS = 3/2 and ρ_BIP = 3/2."

Each ρ is the integrality gap of a cycle-hitting LP on planar graphs: the worst case, over
planar simple graphs G with vertex weights w ≥ 0, of τ_w(G)/τ*_w(G), where for a family 𝒞 of
cycles

- τ_w(G) is the minimum weight of a vertex set meeting every cycle in 𝒞, and
- τ*_w(G) is the minimum of Σ w_v x_v over x ≥ 0 with Σ_{v ∈ C} x_v ≥ 1 for every C ∈ 𝒞.

For **FVS** (feedback vertex set) 𝒞 is all cycles; for **BIP** (bipartization, odd cycle
transversal) 𝒞 is the odd cycles; for **D-FVS** G is a planar digraph and 𝒞 is its directed
cycles. GW prove ρ_FVS ≥ 3/2 (p. 158) and ρ_BIP ≥ 3/2. Each part of the conjecture includes
the claim τ_w(G) ≤ (3/2)·τ*_w(G) for every instance, and that is what we refute for FVS and
BIP. (The journal version is Combinatorica 18(1) (1998) 37–59; we have not checked
its numbering.)

| Part | Status | Witness | Gap τ/τ* ≥ | Graph from | Our part |
|---|---|---|---|---|---|
| FVS | **false** | G29, n = 29, unit weights ([`fvs/`](fvs/)) | 45/29 ≈ 1.5517 | Cames van Batenburg–Goedgebeur–Jooken | noting GW's remark applies; checks; Lean |
| BIP | **false** | n = 88 and 90, weighted ([`bip/`](bip/)) | 44/29 ≈ 1.5172 | Naserasr–Pham–Pujol–Zhou (signed graphs) | the reduction; the rebuild and search; checks; Lean |
| BIP | false | n = 75, weighted (the smallest we found) | 224/149 ≈ 1.5034 | the same, shrunk | |
| D-FVS | **open** | none | | | our searches found exactly 3/2 |

Both refutations are machine-checked: a stand-alone exact checker (standard-library Python),
two independent verifiers written blind to each other by different model families, and a Lean
4 + Mathlib proof that depends only on the standard axioms.

## 1. The FVS part is false

The 29-vertex planar graph G29 of Cames van Batenburg, Goedgebeur and Jooken, with unit
weights, has

  τ(G29) = 15  and  τ*(G29) ≤ 29/3,  so  τ/τ* ≥ 45/29 ≈ 1.5517 > 3/2.

So ρ_FVS ≥ 45/29.

### Credit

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

### The proof

Let G = G29 (29 vertices, 80 edges, planar, simple) with unit weights.

1. **τ = 15.** A vertex set T meets every cycle exactly when G − T is a forest, so
   τ(G) = 29 − a(G), where a(G) is the largest number of vertices inducing a forest. Cames van
   Batenburg–Goedgebeur–Jooken show a(G) = 14; we re-check it below. So τ(G) = 15.
2. **τ* ≤ 29/3.** Every cycle of a simple graph has at least 3 vertices, so x ≡ 1/3 satisfies
   Σ_{v ∈ C} x_v ≥ 1 for every cycle C. Its value is 29/3.
3. **The gap.** τ/τ* ≥ 15/(29/3) = 45/29, and 45/29 > 3/2 because 45·2 = 90 > 87 = 3·29.

The exact value of τ*(G29) was not computed. It is at most 29/3, so the true gap of G29 may be
larger than 45/29.

### Check it yourself

Python 3.8 or newer, standard library only, a few seconds:

```sh
cd fvs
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

`sha256sum -c SHA256SUMS` in `fvs/witness/` checks the witness files.

### How it was verified

| Check | Method | Result |
|---|---|---|
| [`fvs/check.py`](fvs/check.py) | rotation system + Euler, and a straight-line drawing; branch and bound with a cycle-packing bound, cross-checked against brute force in its self-test | planar, a = 14, τ/τ* ≥ 45/29 |
| [`fvs/verifier-a/`](fvs/verifier-a/) (Claude Opus 5.5) | Demoucron–Malgrange–Pertuiset planarity, certified by a rotation system; max induced forest by a tree-decomposition DP *and* a branch and bound, which must agree | planar, max forest 14 |
| [`fvs/verifier-b/`](fvs/verifier-b/) (GPT-6.2 Astra, via the Codex CLI) | its own Demoucron planarity test with an Euler check; max induced forest by a frontier DP over a path decomposition | planar, max forest 14 |
| [`fvs/lean/`](fvs/lean/) (Lean 4 + Mathlib) | full formal proof, below | ¬ Conjecture 8 (FVS part) |

- **The two verifiers** are exact, standard-library Python, and were written blind to each
  other, by different model families, for an earlier project: the counterexample to the
  Bonamy–Kardoš–Kelly–Postle fractional vertex-arboricity conjecture
  ([fractional-arboricity](https://github.com/jackylee0424/fractional-arboricity)). That
  conjecture is about triangle-free graphs, so both return status **INVALID** on G29, which
  has triangles. They still compute planarity and the largest induced forest exactly, and both
  report planar = true and max_forest = 14 with unit weights. Which fields to read:
  [`fvs/verifier-a/README.md`](fvs/verifier-a/README.md),
  [`fvs/verifier-b/README.md`](fvs/verifier-b/README.md). To replay both (about 2 seconds):

  ```sh
  cd fvs
  python run_verifiers.py
  ```

  They accept only the claim label `"bkkp-vaf-violation"`, so the script runs them on a copy of
  `witness/G29.json` with only that label changed, checks the fields above, and compares the
  output with the recorded `verifier-*/G29.output.json`.
- **Lean** (`fvs/lean/`, Lean 4 v4.29.1, Mathlib v4.29.1):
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
  with 36,305 nodes. Definitions and modelling choices: [`fvs/lean/README.md`](fvs/lean/README.md).
  To build:

  ```sh
  cd fvs/lean && lake exe cache get && lake build    # about 2 minutes on 8 threads, peak about 10 GB RAM
  ```

### Remarks: larger gaps from other Albertson–Berman counterexamples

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

**Upper bound.** The best published upper bound on ρ_FVS that we know of is 2.4
(Berman–Yaroslavtsev, APPROX 2012; also Table 2 of Schlomberg–Thiele–Vygen, below). So now
45/29 ≤ ρ_FVS ≤ 2.4.

## 2. The BIP part is false

For BIP the analogue of the FVS argument fails: by the Four Colour Theorem the two largest
colour classes of a planar graph induce a bipartite subgraph on at least n/2 vertices, so with
unit weights τ ≤ n/2 and x ≡ 1/3 never beats 3/2. Weights are needed, and the odd cycles must
be made scarce. Our witnesses do this with planar *signed* graphs.

There is a planar simple graph G on 88 vertices, with integer vertex weights w (total 2199),
and an LP point x (1/3 on 64 vertices, 0 on the other 24), such that

  τ_w(G) = 44  and  τ*_w(G) ≤ Σ w_v x_v = 29,  so  τ/τ* ≥ 44/29 ≈ 1.5172 > 3/2.

So ρ_BIP ≥ 44/29. A second witness on 90 vertices gives the same 44/29, and a third on 75
vertices gives 224/149 ≈ 1.5034. The files are in [`bip/witness/`](bip/witness/).

### The reduction (ours)

A *signed graph* (H, σ) labels each edge + or −. A cycle is *unbalanced* if it has an odd
number of − edges, and a vertex set is *balanced* if it induces no unbalanced cycle. Switching
at a vertex (flipping the signs of all edges at it) does not change which cycles are
unbalanced. The *fractional balanced chromatic number* χ_fb(H) is the least total weight of a
fractional cover of V(H) by balanced sets; by LP duality it equals the largest value of
y(V(H))/B_y(H) over weights y ≥ 0, where B_y(H) is the largest y-weight of a balanced set.
An ordinary graph is the all-negative case, where unbalanced means odd and balanced means
bipartite.

**Lemma.** Let (H, σ) be a planar signed graph without parallel edges, and y ≥ 0 integer
weights on V(H). Subdivide every + edge by a new *heavy* vertex of weight Y = y(V(H)) + 1, and
call the result G. Put x = 1/3 on V(H) and x = 0 on the heavy vertices. Then

  τ_w(G)/τ*_w(G) ≥ 3·(1 − B_y(H)/y(V(H))),

so if y attains χ_fb(H), the gap is at least 3·(1 − 1/χ_fb(H)), and **any planar signed simple
graph with χ_fb > 2 refutes the BIP part.**

*Proof.*
1. G is planar (a subdivision of a planar graph) and simple (H has no parallel edges).
2. A cycle of H with p positive and q negative edges becomes a cycle of G of length
   2p + q, which is odd iff q is odd. Every cycle of G through a heavy vertex uses both its
   edges, so the odd cycles of G are exactly the images of the unbalanced cycles of H.
3. A set T ⊆ V(H) meets every odd cycle of G iff V(H) − T is balanced in H. V(H) itself is
   such a set, of weight y(V(H)) < Y, and any set containing a heavy vertex weighs at least Y.
   So no optimal T uses a heavy vertex, and τ_w(G) = y(V(H)) − B_y(H).
4. An unbalanced cycle of H has at least 3 vertices (H has no parallel edges, so no 2-cycles),
   so every odd cycle of G has at least 3 vertices of H, and x is LP-feasible. Its value is
   y(V(H))/3 ≥ τ*_w(G).
5. Divide. ∎

On unsigned planar graphs χ_fb ≤ 2 by the Four Colour Theorem, so the route needs signs.
Acyclic 5-colourings (Borodin) give χ_fb ≤ 5/2 for every planar signed graph (two colour
classes induce a forest, which is balanced), so this route cannot go beyond 3·(1 − 2/5) = 9/5.

### The signed graphs (Naserasr–Pham–Pujol–Zhou)

**The signed graphs are not ours.** Naserasr, Pham, Pujol and Zhou (NPPZ),
*arXiv:2505.16808* (May 2025; J. Graph Theory 2026, doi:10.1002/jgt.70047), constructed planar
signed simple graphs with χ_fb > 2. Their stated values:

- Theorem 6: a planar signed simple graph `Ĝ` (on a K₃ base, with three copies of a 10-vertex
  gadget W, stacked and completed) has χ_fb > 2; no exact value is given;
- Theorem 14: a graph `Ĝ₁` (on a K₄ base) has χ_fb = 172/85;
- Theorem 13: sup χ_fb ≥ 83/41, as a limit; they have no concrete graph attaining it.

**Our witnesses** are built on our own rebuild of `Ĝ` from the paper's figures (we did not
build `Ĝ₁`):

| File | H | n | m | weights | τ | Σ w x | Gap |
|---|---|---|---|---|---|---|---|
| `cand-001-n90.json` | `Ĝ`, 66 vertices | 90 | 213 | 1, 2, 3 on H (total 87); 24 heavy of 88 | 44 | 29 | 44/29 ≈ 1.5172 |
| `cand-002-n88.json` | `Ĝ` with the three `z` identified (NPPZ, Remark 7), 64 vertices | 88 | 210 | the same | 44 | 29 | 44/29 |
| `cand-003-n75.json` | the same with a smaller completion, and one gadget copy stripped of its stacks, 57 vertices | 75 | 183 | 1 to 24 on H (total 447); 18 heavy of 448 | 224 | 149 | 224/149 ≈ 1.5034 |

- **87/43 is our number, not NPPZ's.** The weights y on `Ĝ` come from our floating-point
  column generation, which gave χ_fb(`Ĝ`) ≈ 87/43 for our rebuild. NPPZ state no value for
  `Ĝ`. The certified gap 44/29 = 3·(1 − 43/87) is checked directly on G and does not depend on
  that computation. (By weak duality, the witness does certify χ_fb ≥ 87/43 for our rebuild.)
- **NPPZ's own values** would give, through the same lemma, 3·(1 − 85/172) = 261/172 ≈ 1.5174
  from `Ĝ₁` and 3·(1 − 41/83) = 126/83 ≈ 1.5181 in the limit. We have not built these graphs or
  checked these values; the lemma also needs them to have no parallel edges.
- **Smaller witnesses.** Removing any one type of stack or completion uniformly from all three
  gadget copies drops the x ≡ 1/3 value to exactly 3/2. Greedily removing them from one copy
  only gave `cand-003-n75`; removing that copy's completions too gives exactly 3/2. An
  exhaustive search of all signed triangulations on at most 10 vertices found no gadget of the
  same kind on fewer than 10 vertices, and on 10 vertices only W and its relatives. These are
  search results, not proofs of minimality.

### Check it yourself

Python 3.8 or newer, standard library only, a few seconds:

```sh
cd bip
python check.py
```

It runs a self-test, then checks the three witnesses: the sha256 sums; simplicity; planarity
(face tracing of a stored rotation system with V − E + F = 2, and for `cand-002-n88` also an
integer straight-line drawing checked for crossings); B(w), the largest weight of an induced
bipartite subgraph, exactly, by a tree-decomposition DP (variable elimination over the states
deleted / colour 1 / colour 2) on two elimination orders that must agree, with the maximiser
recovered and its 2-colouring re-checked; τ = w(V) − B(w); and LP feasibility of x, by the
least x-weight of an odd cycle, computed exactly with Dijkstra on the bipartite double cover
(the odd cycle found is extracted and re-checked). The self-test compares the DP with brute
force over all 2ⁿ subsets on 11 named graphs and 1000 random weighted graphs with n ≤ 12, and
the odd-cycle minimum with an enumeration of all cycles; it checks that every one of the 7840
rotation systems of K₅ and K₃,₃ is rejected; and it runs closed-form instances (GW's K₄ with
x ≡ 1/3 gives exactly 3/2; C₅; an infeasible x; a bipartite graph). Output (one witness shown):

```
self-test     planarity: K4 accepted; all 7840 rotation systems of K5 and K3,3 rejected; crossing and degenerate drawings rejected
self-test     5 closed-form instances (K4 at x = 1/3 gives exactly 3/2; C5; infeasible x; bipartite; a subdivided edge)
self-test     DP = brute force = hand value on 11 named graphs; DP = brute force on 1000 random weighted graphs with n <= 12; min odd cycle = brute force on those with n <= 9 (1.6 s)

== witness/cand-002-n88.json
   sha256        71cbc6703b35a6831998ca2790a0f07ad92e9d1e5c5b4a261ccba8fa3201883d
   sha256        matches SHA256SUMS
   graph         n = 88, m = 210, simple; total weight 2199
   x = 0         on 24 vertices (weights [88], degrees [2])
   x = 1/3       on 64 vertices (weights [1, 2, 3], degrees [3, 5, 7, 8, 9, 12, 14])
   planar        yes: rotation system, V - E + F = 88 - 210 + 124 = 2 (1 component; face lengths [3, 4, 5])
   planar        yes: integer straight-line drawing, no crossings (21945 edge pairs)
   B(w)          2155   max weight of an induced bipartite subgraph, by variable elimination (min-fill order: width 5, 4468 table entries; min-degree order, width 5: same value; 0.0 s)
                 attained by 59 vertices; their 2-colouring re-checked proper
   tau_w(G)      44 = 2199 - 2155   min weight odd cycle transversal, attained by T = [0, 2, 5, 7, 8, 9, 10, 11, 13, 16, 17, 19, 21, 22, 23, 25, 27, 28, 30, 32, 33, 35, 36, 38, 39, 41, 42, 45, 56]
   LP check      lightest odd cycle has x-weight 1 (double cover, Dijkstra from all 88 vertices; e.g. [0, 1, 2]) -> x is feasible
   LP value      sum_v w_v x_v = 29   so tau*_w(G) <= 29
   ratio         tau / tau* >= 44 / 29 = 1.517241   (> 3/2)
   verdict       REFUTES Goemans-Williamson Conjecture 8, BIP part (rho_BIP = 3/2)

...
ALL OK: 3 witness(es) give tau/tau* > 3/2
```

The other two witnesses give B(w) = 2155, τ = 44, value 29 (`cand-001-n90`) and B(w) = 8287,
τ = 224, value 149 (`cand-003-n75`), each with lightest odd cycle exactly 1.
`sha256sum -c SHA256SUMS` in `bip/witness/` checks the witness and embedding files.

### How it was verified

| Check | Method | Result |
|---|---|---|
| [`bip/check.py`](bip/check.py) | rotation system + Euler (and a drawing for n = 88); B(w) by a tree-decomposition DP on two orders, cross-checked against brute force in its self-test; lightest odd cycle on the double cover | all three: planar, τ and value as above, x feasible |
| [`bip/verifier-a/`](bip/verifier-a/) (Claude Opus 5.5), `--method dp` | DMP planarity certified by a rotation system; B(w) by a tree-decomposition DP; lightest odd cycle on the double cover | all three VIOLATED, same fields |
| [`bip/verifier-b/`](bip/verifier-b/) (GPT-6.2 Astra, via the Codex CLI) | its own face-extension planarity test with an Euler check; B(w) by variable elimination; lightest odd cycle on the double cover | all three VIOLATED, same fields |
| [`bip/lean/`](bip/lean/) (Lean 4 + Mathlib) | full formal proof for the n = 88 witness, below | ¬ Conjecture 8 (BIP part) |

- **The two verifiers** were written for this claim, from a frozen specification
  ([`bip/SPEC.md`](bip/SPEC.md)), blind to each other and to the search code, by different
  model families. Both report status **VIOLATED** on all three witnesses and agree on every
  exact field (n, m, simplicity, planarity, w(V), B(w), τ, the lightest odd cycle, LP
  feasibility, LP value, gap). To replay both (about 2 seconds):

  ```sh
  cd bip
  python run_verifiers.py
  ```

  It checks the verdicts, compares the two verifiers field by field, and compares each output
  with the recorded `verifier-*/cand-*.output.json`.
- **Caveat: verifier A runs in DP mode.** Its default mode computes B(w) by its DP *and* by a
  branch and bound that must agree. The branch and bound did not finish within 50 minutes at
  n ≈ 90 (nor within 20 minutes at n = 75), so the certification uses `--method dp`, the DP alone (0.2 s). This was recorded as
  amendment 1 of the specification before any announcement. The B(w) values are therefore
  confirmed by two independent DPs (A's and B's), by `bip/check.py`, by the search code (a MIP
  with lazy odd-cycle cuts and a MaxSAT model), and by the Lean proof for n = 88.
- **Lean** (`bip/lean/`, Lean 4 v4.29.1, Mathlib v4.29.1):
  - `GwBip.gw_conjecture_bip_false : ¬ GWConjectureBIP`: for planar simple graphs with weights
    w ≥ 0 and every LP-feasible x, some odd cycle transversal T has
    w(T) ≤ (3/2)·Σ w_v x_v. This is false (also `gw_conjecture_bip_rat_false`, over ℚ);
  - `GwBip.gw_conjecture_bip_inf_false : ¬ GWConjectureBIPInf`, the same with τ_w and τ*_w
    written as infima, and `GwBip.gwConjectureBIP_iff_inf` proving the two forms equivalent;
  - `GwBip.W.tau_eq`, `GwBip.W.oct_ge`: an odd cycle transversal of weight 44 exists, and
    every one has weight at least 44;
  - `GwBip.W.planar`, `GwBip.W.lp_feasible`, and
    `GwBip.W.ratio : 44/29 ≤ τ_w/τ*_w ∧ 3/2 < 44/29`.

  Each depends only on the axioms `[propext, Classical.choice, Quot.sound]`; there is no
  `sorry` and no `native_decide`. An odd cycle transversal is defined as a vertex set meeting
  every odd cycle (a Mathlib `Walk.IsCycle` of odd length), and `GwBip.isOCT_iff_colorable`
  proves this is the same as the complement inducing a 2-colourable graph. The bound
  B(w) ≤ 2155 is a kernel-checked variable-elimination certificate (88 steps, largest scope 5);
  LP feasibility is checked by potentials on the double cover. Definitions and modelling
  choices: [`bip/lean/README.md`](bip/lean/README.md). To build:

  ```sh
  cd bip/lean && lake exe cache get && lake build    # about 1 minute on 8 threads, peak about 6.5 GB RAM
  ```

**Upper bound.** The best published upper bound on ρ_BIP that we know of is 2.4
(Berman–Yaroslavtsev, via Table 2 of Schlomberg–Thiele–Vygen). So now 44/29 ≤ ρ_BIP ≤ 2.4.

## 3. The D-FVS part remains open

We have not refuted the directed part, ρ_D-FVS = 3/2. Our searches (weighted ascent over
planar digraphs, orientations of triangulations, and structured families) found nothing above
exactly 3/2. The best is 3/2 itself, from K₄ with triangles. The planar digraphs of
Knauer–Valicov–Wenger (*Planar digraphs without large acyclic sets*, J. Graph Theory 85 (2017),
arXiv:1504.06726), with unit weights, have τ = (n − 1)/2 for n = 2f + 1, and our exact
computations for f = 2, …, 12 fit τ* = (6f + 2)/9 − 1/(9·2^(f−1)) > (n − 1)/3. So their gap
stays below 3/2, and if the formula holds for all f it tends to 3/2 from below
(9f/(6f + 2) + o(1)). These are negative search results, not proofs.

## Novelty

- **FVS.** As of **2026-12-05** we have **not found this consequence in print**. The papers
  giving the Albertson–Berman counterexamples (Makarov, arXiv:2608.13964; Jung,
  arXiv:2608.17350; Cames van Batenburg–Goedgebeur–Jooken, arXiv:2608.23260) do not mention
  Goemans–Williamson or LP gaps. The most recent survey table we found
  (Schlomberg–Thiele–Vygen, below) still gives [1.5, 2.4] for the planar cycle-transversal LP
  gap. Since the consequence is the contrapositive of GW's own remark, others may well have
  noticed it.
- **BIP.** As of **2026-12-06** we have found **no statement that ρ_BIP > 3/2**, and no paper
  connecting fractional balanced colourings of signed planar graphs with odd cycle transversal
  LP gaps. The published lower bound is GW's 3/2: Schlomberg–Thiele–Vygen, *Packing cycles in
  planar and bounded-genus graphs*, arXiv:2207.00450 (v2, Feb 2023; also SODA 2023), Table 2,
  row C_odd: [1.5, 2.4]. NPPZ (arXiv v1) do not mention odd cycle transversals,
  bipartization, Goemans–Williamson or LP gaps. We did not read the J. Graph Theory version of
  NPPZ or a journal version of Schlomberg–Thiele–Vygen. Recent work on
  planar odd cycle transversals that we checked (Lokshtanov–Panolan–Saurabh–Xue–Zehavi,
  arXiv:2407.09356; Puhlmann–Schlomberg, arXiv:2512.22865; Hu–Li–Wang, arXiv:2610.30719, which
  studies the edge version, an integral polyhedron for planar graphs) does not address this
  gap.

Please tell us if we missed a source.

## Related

- [github.com/jackylee0424/fractional-arboricity](https://github.com/jackylee0424/fractional-arboricity):
  a counterexample to the Bonamy–Kardoš–Kelly–Postle conjecture that triangle-free planar graphs
  have fractional vertex-arboricity at most 8/5. The two FVS verifiers come from that project.
- [github.com/jackylee0424/star-dichromatic-planar](https://github.com/jackylee0424/star-dichromatic-planar):
  counterexamples to Hochstättler–Steiner's planar star dichromatic conjecture for digirth 6, 7
  and 8, from the same search on planar digraphs as our D-FVS attempts.

## Provenance

The work was done by AI agents, Claude Opus 5.5 (Anthropic) and GPT-6.2 Astra (OpenAI, via the
Codex CLI), directed and checked by the repository author.

- **FVS.** Noticing the consequence, the literature and novelty checks, `fvs/check.py` and the
  Lean proof: Claude Opus 5.5 agents. Verifier A: Claude Opus 5.5. Verifier B: GPT-6.2 Astra,
  written without seeing verifier A. Both were written for the earlier project and reused
  here unchanged.
- **BIP.** The reduction from signed graphs, the rebuild of NPPZ's construction, the search
  and the shrinking: a Claude Opus 5.5 search agent; the lead agent re-derived the reduction.
  The specification, `bip/check.py`, the novelty check and the Lean proof: Claude Opus 5.5
  agents. Verifier A: Claude Opus 5.5. Verifier B: GPT-6.2 Astra, written without seeing
  verifier A. The search code (HiGHS MIP, RC2 MaxSAT, networkx) is not included; nothing here
  depends on it.
- **Logs:** [`fvs/lean/LOG.md`](fvs/lean/LOG.md), [`fvs/verifier-a/LOG.md`](fvs/verifier-a/LOG.md),
  [`fvs/verifier-b/LOG.md`](fvs/verifier-b/LOG.md), [`bip/lean/LOG.md`](bip/lean/LOG.md),
  [`bip/verifier-a/LOG.md`](bip/verifier-a/LOG.md), [`bip/verifier-b/LOG.md`](bip/verifier-b/LOG.md).
  They are copied from our working repository; paths such as `targets/…` in them refer to it.

## Layout

```
fvs/                  the FVS part
  check.py            stand-alone exact checker (stdlib only), with a self-test
  run_verifiers.py    replays verifier A and B on G29 and compares with their recorded outputs
  witness/            G29.json (edges, unit weights), G29.g6 (House of Graphs 57246),
                      G29.embedding.json (rotation system and integer drawing), SHA256SUMS
  verifier-a/         verifier A (Claude Opus 5.5): verify.py, LOG.md, G29.output.json
  verifier-b/         verifier B (GPT-6.2 Astra): verify.py, forest.py, planarity.py, LOG.md,
                      G29.output.json
  lean/               Lean 4 + Mathlib proof; gen/ holds the generators of its certificate data
bip/                  the BIP part
  SPEC.md             the frozen specification both verifiers were written to (with amendment 1)
  check.py            stand-alone exact checker (stdlib only), with a self-test
  run_verifiers.py    replays verifier A (DP mode) and B on the three witnesses, compares them
                      with each other and with their recorded outputs
  witness/            cand-001-n90.json, cand-002-n88.json, cand-003-n75.json, their
                      *.embedding.json (rotation systems; a drawing for n = 88), SHA256SUMS
  verifier-a/         verifier A (Claude Opus 5.5): verify.py, LOG.md, controls/, tests/, bench/,
                      cand-*.output.json
  verifier-b/         verifier B (GPT-6.2 Astra): verify.py, planar.py, LOG.md, controls/,
                      benchmarks/, cand-*.output.json
  lean/               Lean 4 + Mathlib proof (witness n = 88); gen/ holds its data generators
```

FVS witness format: `{"claim": "planar-fvs-lp-gap", "n": 29, "edges": [[u, v], …],
"weights": ["1", …], "note": …}`, vertices `0 … 28` labelled as in the graph6 string. BIP
witness format: `{"claim": "gw-bip-violation", "n", "edges", "weights": ["p", …],
"lp_point": ["p/q", …], "note"}` ([`bip/witness/README.md`](bip/witness/README.md)).
