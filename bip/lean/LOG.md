# LOG: Lean proof that GW Conjecture 8 (BIP part, ρ_BIP = 3/2) is false

Agent: Claude Opus 5.5 (sub-agent of the lead), 2026-12-05. Lean 4.29.1, Mathlib v4.29.1 (same
toolchain and manifest as `../../fvs/lean/`). Built on Linux (WSL) in a scratch directory
outside the repository, with the Mathlib packages hard-linked from an existing cache (no
network, no Mathlib rebuild). At most 8 Lean threads.

## Design decisions

- **Statement**: `IsOCT` via Mathlib `Walk.IsCycle` + `Odd c.length` (GW's "meets every odd
  cycle"), with `isOCT_iff_colorable` (complement induces a 2-colourable graph) proved. LP over
  `ℝ` plus a `ℚ` variant; infimum-free main form `GWConjectureBIP` and the `sInf` ratio form
  `GWConjectureBIPInf`, proved equivalent as in the FVS proof. Planarity definition copied
  verbatim from the FVS proof.
- **Odd closed walk ⇒ odd cycle** (`exists_odd_cycle`): not in Mathlib v4.29.1
  (`two_colorable_iff_forall_loop_even` is, but with closed walks). Strong induction on the
  length: the walk is `u → v ⇝ u`; if `v ⇝ u` is a path the walk is a cycle (the closing edge
  `uv` on the path would force length 2), else split at a repeated vertex with
  `takeUntil`/`dropUntil` into two shorter closed walks, one odd.
- **τ ≥ 44: variable elimination instead of branch and bound.** The search code found its B&B
  (bipcore, not published here) hopeless at this size with near-uniform weights, and the FVS proof's cycle-certificate
  B&B would need an odd-cycle list and a huge tree. Verifier A's tree-decomposition DP takes
  0.26 s, so I used a DP certificate: the CSP "state 0 / colour 1 / colour 2 per vertex, no
  monochromatic edge inside S, maximise w(S)" over **all 88 vertices** (heavy vertices are
  just more variables), greedy min-fill order. Max scope 5, 4468 table entries; Python finds
  B = 2155 in well under a second (`gen/gen_data.py`).
  - The kernel *checks* tables given as data rather than computing them (lazy kernel
    evaluation would recompute nested factors). Soundness (`run_sound`) uses only the upper
    bound invariant; tables are opaque (`look T (enc a sc)`), so no encoding lemmas were
    needed: `chkAll` enumerates the scope by functional update and `chkAll_sound` gives the
    inequality at `fun u => if u ∈ sc then a u else 0`, which agrees with `a` on the scope.
  - Constraints are only those listed in `nb` (each checked to be an edge); dropping
    constraints can only make the check fail, never unsound.
- **LP feasibility**: per-source double-cover potentials capped at 3 (2-bit packed), 88
  sources × 210 edges × 4 inequalities. Avoids rotating cycles to a light start vertex.
- **Kernel data on `Nat`, not `Fin`.** First attempt kept the FVS proof's `List (Fin 88 × Fin 88)`
  edge list and `decide` on Mathlib-level propositions (`edges.Nodup ∧ …`,
  `∀ e ∈ edges, ∀ f ∈ edges, … → SepZ …`, `G.edgeFinset.card = 210`). With 210 edges this did
  not scale: `edges_simple` alone ran 154 s / 27 GB and failed; the whole `Witness.lean`
  reached 31 GB after 3.5 min and was killed. Rewritten with the edge list as
  `List (Nat × Nat)` and own Boolean checkers (`simpleB`, `injB`, `genB`, `sepB`, `allLt`,
  `sumLt`, `memP`, `nodupN`) with soundness lemmas (`PlanarB.lean`); all kernel evaluations
  then take 49 s together (`Checks.lean`, core Lean only). The statement
  `G.edgeFinset.card = 210` was dropped (replaced by `edges_simple`: 210 pairs, no loops,
  no duplicates in either order).

## Milestones

### M1: certificates (Python)

- `gen/gen_data.py`: B(w) = 2155, τ = 44 (agrees with verifiers A and B); traceback colouring
  `colL` re-checked valid with w(S) = 2155; potentials: every source has odd-return distance
  ≥ 3 light vertices.
- `gen/gen_drawing.py` (networkx 3): FPP layout not in general position as is;
  scale 8 with jitter works (try 26), max coordinate 1378.

### M2: proofs

- `ElimSound.lean`, `OddCycle.lean`, `Equiv.lean`, `Pot.lean`, `PlanarB.lean`, `Witness.lean`,
  `Main.lean`. No `sorry` at any point in the committed files.

### M3: full build (done)

Clean build (`rm -rf .lake/build/lib/lean/GwBip* .lake/build/ir/GwBip*`, `GWBIP_JOBS=8`):
**66 s wall, 96 s CPU, peak RSS 6.4 GB**. Per file: `Checks.lean` 49 s (all `decide +kernel`
evaluations), everything else ≤ 7 s. No warnings.

`#print axioms` (`GwBip/Axioms.lean`, from the build log):

```
'GwBip.gw_conjecture_bip_false' depends on axioms: [propext, Classical.choice, Quot.sound]
'GwBip.gw_conjecture_bip_rat_false' depends on axioms: [propext, Classical.choice, Quot.sound]
'GwBip.gw_conjecture_bip_inf_false' depends on axioms: [propext, Classical.choice, Quot.sound]
'GwBip.W.gap' depends on axioms: [propext, Classical.choice, Quot.sound]
'GwBip.W.ratio' depends on axioms: [propext, Classical.choice, Quot.sound]
'GwBip.W.planar' depends on axioms: [propext, Classical.choice, Quot.sound]
'GwBip.W.lp_feasible' depends on axioms: [propext, Classical.choice, Quot.sound]
'GwBip.W.oct_ge' depends on axioms: [propext, Classical.choice, Quot.sound]
'GwBip.W.tau_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'GwBip.isOCT_iff_colorable' depends on axioms: [propext, Classical.choice, Quot.sound]
'GwBip.exists_odd_cycle' depends on axioms: [propext, Classical.choice, Quot.sound]
'GwBip.gwConjectureBIP_iff_inf' depends on axioms: [propext, Classical.choice, Quot.sound]
```

`grep` of `GwBip/`, `dev/`, `GwBip.lean` for `sorry`, `native_decide`, `ofReduceBool`,
`axiom`, `implemented_by`, `extern`, `admit`: no hits (other than `#print axioms`).

`gen/check_data.py`: "OK: n = 88, m = 210, edges, weights and LP point match".

### Negative controls (done)

`dev/NegControls.lean` (38 s, 7.9 GB): all accepted by the kernel, i.e. each corrupted
certificate is rejected (parameters from `gen/negctl.py`, a Python mirror of `run`):
- bound 2154 instead of 2155: `run … = false`; and `¬ ∀ T, IsOCT G T → 45 ≤ w(T)` (from `T44`);
- one table entry lowered by 1 (step 86, entry 0, 2155 → 2154): `false`;
- one constraint dropped (first neighbour of step 0): `false`; a fake neighbour added: `false`;
- weight of vertex 1 raised from 1 to 2: `false`; last step dropped (order not complete): `false`;
- LP point with `x_0 = 0`: `allPot … = false`; the all-zero potential: `potOk … = false`;
- the OCT colouring with vertex 1 recoloured: `validB … = false`;
- drawing with vertices 0/87 or 0/1 swapped: `sepB … = false`; vertex 2 on the midpoint of edge
  (0, 1): `genB … = false`; two equal points: `injB … = false`;
- edge list plus a reversed duplicate, a loop, or an out-of-range vertex: `simpleB … = false`;
- the definitions are not vacuous on `G`: `¬ IsOCT G ∅`, `¬ IsOddCycleLPFeasible G 0`.

## Open

- Second-model referee of the statement file and of `run_sound` / `exists_odd_cycle`.
- (Done by the lead after this log: README status and notes in the working repository.)
