# Lean proof: Goemans–Williamson Conjecture 8, BIP part (`ρ_BIP = 3/2`), is false

**Status (2026-12-05): complete.** `GwBip.gw_conjecture_bip_false : ¬ GWConjectureBIP` builds
with Lean 4.29.1 + Mathlib v4.29.1, with no `sorry`, no `native_decide`, no
`Lean.ofReduceBool`; `#print axioms` shows only `propext`, `Classical.choice`, `Quot.sound`.
Measurements: `LOG.md`.

The conjecture (Goemans–Williamson, *Primal-dual approximation algorithms for feedback problems
in planar graphs*, IPCO 1996, LNCS 1084, **Conjecture 8**, p. 159): "ρ_FVS = 3/2, ρ_D-FVS = 3/2
and ρ_BIP = 3/2". Only the BIP part is formalised here (the FVS part: `../../fvs/lean/`). The
quoted wording and page references are in the top-level `README.md`.

The witness is `../witness/cand-002-n88.json` (n = 88, m = 210, integer weights,
total 2199): Naserasr–Pham–Pujol–Zhou's signed planar graph `Ĝ` (arXiv:2505.16808, the three
`z` vertices identified) with each positive edge subdivided by a heavy vertex of weight 88
(construction: the top-level `README.md`). The signed graph is theirs; the conjecture is GW's;
the reduction from signed graphs is ours.

## Main theorems

```lean
-- GwBip/Main.lean
theorem GwBip.gw_conjecture_bip_false      : ¬ GWConjectureBIP      -- weights, LP points in ℝ
theorem GwBip.gw_conjecture_bip_rat_false  : ¬ GWConjectureBIPRat   -- the same in ℚ
theorem GwBip.gw_conjecture_bip_inf_false  : ¬ GWConjectureBIPInf   -- τ_w ≤ (3/2) τ*_w, as infima
theorem GwBip.W.gap :
    ((∃ T, IsOCT W.G T ∧ ∑ v ∈ T, W.wN v = 44) ∧ ∀ T, IsOCT W.G T → 44 ≤ ∑ v ∈ T, W.wN v) ∧
    IsOddCycleLPFeasible W.G W.x ∧ ∑ v, W.w v * W.x v = 29 ∧ (3 / 2 : ℝ) < 44 / 29
theorem GwBip.W.ratio : (44 / 29 : ℝ) ≤ octWeight W.G W.w / lpValue W.G W.w ∧ (3 / 2 : ℝ) < 44 / 29
-- GwBip/Equiv.lean
theorem GwBip.gwConjectureBIP_iff_inf : GWConjectureBIP ↔ GWConjectureBIPInf
-- GwBip/OddCycle.lean
theorem GwBip.isOCT_iff_colorable (G) (T) :
    IsOCT G T ↔ (G.induce ((univ \ T : Finset V) : Set V)).Colorable 2
theorem GwBip.exists_odd_cycle : ∀ n {u} (w : G.Walk u u), w.length = n → Odd n →
    ∃ x (c : G.Walk x x), c.IsCycle ∧ Odd c.length ∧ ∀ y ∈ c.support, y ∈ w.support
-- GwBip/Witness.lean
theorem GwBip.W.planar      : IsPlanar W.G
theorem GwBip.W.lp_feasible : IsOddCycleLPFeasible W.G W.x
theorem GwBip.W.oct_ge      : IsOCT W.G T → 44 ≤ ∑ v ∈ T, W.wN v
theorem GwBip.W.bip_le      : (G.induce S).Coloring (Fin 2) → ∑ v ∈ S, W.wN v ≤ 2155   -- B(w) ≤ 2155
```

## Definitions (`GwBip/Statement.lean`, meant to be audited on its own)

```lean
def IsPlaneDrawing (G : SimpleGraph V) (p : V → ℝ × ℝ) : Prop := ...   -- verbatim from the FVS proof
def IsPlanar (G : SimpleGraph V) : Prop := ∃ p, IsPlaneDrawing G p

def IsOCT (G : SimpleGraph V) (T : Finset V) : Prop :=
  ∀ (u : V) (c : G.Walk u u), c.IsCycle → Odd c.length → ∃ v ∈ c.support, v ∈ T

def IsOddCycleLPFeasible [CommRing R] [PartialOrder R] [DecidableEq V] (G) (x : V → R) : Prop :=
  (∀ v, 0 ≤ x v) ∧
  ∀ (u : V) (c : G.Walk u u), c.IsCycle → Odd c.length → 1 ≤ ∑ v ∈ c.support.toFinset, x v

def GWConjectureBIP : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V), IsPlanar G →
    ∀ w : V → ℝ, (∀ v, 0 ≤ w v) → ∀ x : V → ℝ, IsOddCycleLPFeasible G x →
      ∃ T : Finset V, IsOCT G T ∧ ∑ v ∈ T, w v ≤ (3 / 2) * ∑ v, w v * x v

noncomputable def octWeight (G) (w : V → ℝ) : ℝ := sInf {r | ∃ T, IsOCT G T ∧ r = ∑ v ∈ T, w v}
noncomputable def lpValue (G) (w : V → ℝ) : ℝ :=
  sInf {r | ∃ x : V → ℝ, IsOddCycleLPFeasible G x ∧ r = ∑ v, w v * x v}
def GWConjectureBIPInf : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V), IsPlanar G →
    ∀ w : V → ℝ, (∀ v, 0 ≤ w v) → octWeight G w ≤ (3 / 2) * lpValue G w
```

(`GWConjectureBIPRat` is `GWConjectureBIP` with `ℚ` for `ℝ`.)

### Why these are faithful to GW

- **Instances.** GW restrict to planar simple graphs (p. 148) with non-negative vertex weights
  (p. 157). `SimpleGraph` is simple; weights are any `w ≥ 0`.
- **Planarity.** As in the FVS proof (`../../fvs/lean/`): `IsPlanar` asks for a straight-line plane drawing, which is a
  plane drawing, so the formal conjecture quantifies over (by Fáry, exactly) the planar graphs.
  A refutation only needs `IsPlanar G → G planar`, which is immediate.
- **Odd cycles and OCT.** GW's BIP is the hitting-cycle problem with 𝒞 = the odd cycles
  (p. 147): find `T` meeting every odd cycle, equivalently making `G − T` bipartite. A cycle of
  `G` is the vertex set of a Mathlib `Walk.IsCycle`; it is odd iff the walk has odd length
  (a cycle has as many vertices as edges). `IsOCT` is exactly "meets every odd cycle", and
  `isOCT_iff_colorable` proves it equals "`G.induce (univ \ T)` is 2-colourable" (bipartite).
  The proof needs `exists_odd_cycle` (every odd closed walk contains an odd cycle on its
  vertices), not in Mathlib v4.29.1, proved here by strong induction on the length.
- **The LP.** (IP) is `min Σ w_i x_i` s.t. `Σ_{i ∈ C} x_i ≥ 1` for all `C ∈ 𝒞`, `x ∈ {0,1}`; the
  relaxation replaces `x ∈ {0,1}` by `x ≥ 0` (pp. 151, 157). `IsOddCycleLPFeasible` is this
  feasibility condition with `C` the vertex set of an odd cycle.
- **ρ_BIP.** GW define `ρ_P` as the worst-case ratio over non-negatively weighted planar
  instances of the problem optimum to the LP optimum (p. 157), and prove `ρ_BIP ≥ 3/2`. So
  `ρ_BIP = 3/2` is equivalent to `τ_w ≤ (3/2) τ*_w` for every instance: `GWConjectureBIPInf`
  literally (`octWeight` = `τ_w`, `lpValue` = `τ*_w`), proved equivalent to the infimum-free
  `GWConjectureBIP` (`gwConjectureBIP_iff_inf`; same argument as in the FVS proof: the OCT minimum is
  attained, the LP set is nonempty via `x ≡ 1/3` and bounded below by 0). No division appears,
  so `τ*_w = 0` causes no trouble.
- **The witness gap.** `W.G` with weights `W.w`: every OCT has weight `≥ 44` (and one has
  exactly 44), while `W.x` (1/3 on the 64 vertices of `Ĝ`, 0 on the 24 heavy subdivision
  vertices) is feasible with value 29. So `τ/τ* ≥ 44/29 ≈ 1.517 > 3/2`. The exact `τ*_w`
  (≤ 29) is not computed; `W.ratio` uses `1 ≤ τ* ≤ 29`.

## How the proof works

- **(a) Planarity** (`W.planar`): integer coordinates `posList` from networkx's
  de Fraysseix–Pach–Pollack layout, scaled by 8 and jittered (`gen/gen_drawing.py`, needs networkx).
  Boolean checks on `Nat`/`Int` data (`injB`, `genB`: 210 × 88 collinearity tests, `sepB`:
  210 × 210 separation tests) are evaluated by the kernel; `isPlanar_of_checks`
  (`PlanarB.lean`) reduces them to `isPlaneDrawing_of_cert` copied from the FVS proof.
- **(b) LP feasibility** (`W.lp_feasible`): for each source vertex `s` a packed potential
  `π_s(v, b) ∈ {0..3}` on the bipartite double cover (`potT`, from 0-1 BFS with cost
  `ℓ(v) = 3x_v` on entering `v`, capped at 3). The kernel checks `π_s(s,0) = 0`,
  `π_s(s,1) ≥ 3` and `π_s(q, 1−b) ≤ π_s(p, b) + ℓ(q)` along every edge in both directions
  (`allPot`). `pot_walk` (induction along a walk) turns this into: every odd closed walk at `s`
  has `Σ_{y ∈ support.tail} ℓ(y) ≥ 3`. On a cycle, `support.tail` lists each vertex once, so
  `Σ_{v ∈ C} x_v ≥ 1` (`sum_toFinset_support`).
- **(c) Every OCT has weight ≥ 44** (`W.oct_ge`): the complement `S` of an OCT is 2-colourable
  (`isOCT_iff_colorable`), and a 2-colouring gives a *valid assignment* `a : ℕ → {0,1,2}`
  (0 = not in `S`, else colour + 1; no edge with both ends in the same colour). `run`
  (`Elim.lean`, core Lean only) checks a **variable-elimination certificate** for
  `max_a w(S) ≤ 2155`: 88 steps along a greedy min-fill order (largest scope 5, 4468 table
  entries in all, tables packed 12 bits per entry). For each eliminated vertex `v` the kernel
  checks, for all `3^|sc|` assignments of the new scope, that the certificate table is at
  least `max_x [w(v,x) + Σ combined factors]` over the states `x` of `v` compatible with its
  listed neighbours (each verified adjacent). `run_sound` (`ElimSound.lean`) proves by the
  invariant "weight of eliminated vertices ≤ Σ alive factors" that every valid assignment has
  weight ≤ 2155; it does not depend on how the order, scopes or tables were found. The
  elimination order is checked to be a permutation of `0..87`. Then
  `w(T) = 2199 − w(S) ≥ 44`. No special treatment of the heavy vertices is needed.
- **τ = 44 exactly** (`W.tau_eq`): the traceback assignment `colL` is checked valid, and its
  zero set `T44` has weight 44; its complement is properly 2-coloured, so `T44` is an OCT.
- **(d) Arithmetic**: `Σ w x = 87/3 = 29`, `44 > (3/2)·29 = 43.5`.

## Data

- `GwBip/Data.lean` is generated by `gen/gen_data.py` from
  `../witness/cand-002-n88.json`
  (sha256 `71cbc6703b35a6831998ca2790a0f07ad92e9d1e5c5b4a261ccba8fa3201883d`, recorded in the
  file header). `gen/check_data.py` re-parses the Lean file and checks: the header sha256
  matches the JSON file, `edges` equals the JSON edge list in order, `wts` the JSON weights,
  and `lightL / 3` the JSON LP point.
- The graph is `W.G : SimpleGraph (Fin 88)`, `u ~ v ↔ u ≠ v ∧ ((u,v) ∈ edges ∨ (v,u) ∈ edges)`.
  `W.edges_simple` (kernel): 210 pairs, endpoints `< 88`, no loops, no pair listed twice.
- Certificate data (`posList`, `potT`, `cert`, `colL`, `gen/drawing.json`) is untrusted: the
  kernel re-checks all of it.

## Build

Needs [elan](https://github.com/leanprover/elan) (it installs the toolchain pinned in
`lean-toolchain`, Lean v4.29.1). From this directory:

```sh
lake exe cache get    # downloads prebuilt Mathlib v4.29.1 (a few GB)
lake build            # about 1 minute with 8 threads once Mathlib is downloaded
```

The build prints the `#print axioms` output of `GwBip/Axioms.lean`; every theorem should depend
only on `[propext, Classical.choice, Quot.sound]`.

Notes:

- **Time and memory.** A clean build of the `GwBip` files with 8 threads took about 66 s wall
  (96 s CPU), with a peak of about 6.4 GB; almost all of it is `GwBip/Checks.lean` (the
  `decide +kernel` evaluations, 49 s). Set `LEAN_NUM_THREADS` to use fewer threads.
- **Stack.** The kernel evaluation is deeply recursive. The lakefile passes
  `--tstack=4000000`; if a build fails with a stack overflow on Linux or macOS, run
  `ulimit -s unlimited` first.
- It was built and tested on Linux (WSL) only.

Negative controls (after a build, from this directory; about 40 s and 8 GB):

```sh
lake env lean --tstack=4000000 dev/NegControls.lean
```

Regenerating the data, from this directory (the drawing needs networkx; everything else is
standard library):

```sh
python -I gen/gen_drawing.py ../witness/cand-002-n88.json gen/drawing.json   # needs networkx
python -I gen/gen_data.py ../witness/cand-002-n88.json gen/drawing.json > GwBip/Data.lean
python -I gen/check_data.py ../witness/cand-002-n88.json GwBip/Data.lean
python -I gen/negctl.py     # parameters of dev/NegControls.lean
```

`gen_data.py` reproduces the committed `GwBip/Data.lean` byte for byte from the committed
`gen/drawing.json` (the drawing itself depends on a random jitter).

## Caveats

- Only the BIP part of Conjecture 8 is refuted here (FVS: `../../fvs/lean/`; D-FVS
  untouched). "Conjecture 8" is the IPCO 1996 numbering; the Combinatorica 1998 version
  was not read.
- The trusted base is Lean's kernel, including its GMP-accelerated `Nat` operations used by
  `decide +kernel`; no compiler (`native_decide`) is trusted.
- The Lean proof is about the edge list, weights and LP point in the JSON file; that this graph
  is the NPPZ construction (realised as in the top-level `README.md`) is not part of the proof and not
  needed for the refutation.
- One proof, one author (Claude Opus 5.5). It has not been refereed by a second model. The
  facts it proves about the witness (planar, `τ = 44`, `x` feasible with value 29) agree with
  the two independent verifiers and with `../check.py`. The novelty check (top-level
  `README.md`) is separate from this proof.
