import Mathlib

/-!
# Goemans–Williamson, Conjecture 8, the BIP part: `ρ_BIP = 3/2`

Source: M. X. Goemans, D. P. Williamson, *Primal-dual approximation algorithms for feedback
problems in planar graphs*, IPCO 1996 (LNCS 1084, pp. 147–161), **Conjecture 8** (p. 159):

> ρ_FVS = 3/2, ρ_D-FVS = 3/2 and ρ_BIP = 3/2.

`ρ_BIP` is the worst-case ratio, over all non-negatively vertex-weighted planar simple graphs,
between the minimum weight `τ_w` of a vertex set meeting every **odd** cycle (an *odd cycle
transversal*, OCT; the complement induces a bipartite graph) and the optimum `τ*_w` of the LP
relaxation `min Σ w_v x_v` subject to `x ≥ 0` and `Σ_{v ∈ C} x_v ≥ 1` for every odd cycle `C`
(GW §6, p. 157, with 𝒞 = odd cycles). GW prove `ρ_BIP ≥ 3/2`, so the conjecture is equivalent
to `ρ_BIP ≤ 3/2`, i.e. to `τ_w(G) ≤ (3/2) · τ*_w(G)` for every planar simple graph `G` and all
weights `w ≥ 0`.

This file only contains definitions; it is meant to be audited on its own. The refutation is
`GwBip.gw_conjecture_bip_false` in `GwBip/Main.lean`.

* **Graphs**: Mathlib's `SimpleGraph` on a finite vertex type (no loops, no multiple edges).
* **Planar** (`IsPlanar`): a straight-line plane drawing exists. Copied verbatim from
  `fvs/lean/GwFvs/Statement.lean` in this repository (itself from `lean/Bkkp/Statement.lean` of
  the fractional-arboricity repository). A straight-line plane drawing is a plane drawing, so
  `IsPlanar G` implies planarity; conversely Fáry's theorem gives every finite simple planar
  graph one.
* **Odd cycles**: a Mathlib `Walk.IsCycle` (closed, length ≥ 3, no repeated vertex or edge) of
  odd length. Its vertex set is `c.support.toFinset`; the cycle has as many vertices as edges,
  so "odd length" is "odd number of vertices".
* **OCT** (`IsOCT G T`): `T` meets the vertex set of every odd cycle. `GwBip.isOCT_iff_colorable`
  (in `GwBip/OddCycle.lean`) proves this is the same as `G.induce (univ \ T)` being 2-colourable,
  i.e. bipartite.
* **The odd-cycle LP** (`IsOddCycleLPFeasible G x`): `x ≥ 0` and `Σ_{v ∈ V(C)} x_v ≥ 1` for every
  odd cycle `C`.
* **The conjecture** (`GWConjectureBIP`): for every planar simple graph, all weights `w ≥ 0` and
  every feasible LP point `x`, some OCT `T` has `w(T) ≤ (3/2) · Σ_v w_v x_v`. Taking the infimum
  over `x`, this says `τ_w ≤ (3/2) τ*_w`. `GWConjectureBIPInf` is that ratio form with `τ_w`,
  `τ*_w` as infima (`octWeight`, `lpValue`); `GwBip.gwConjectureBIP_iff_inf` (`GwBip/Equiv.lean`)
  proves the two forms equivalent. `GWConjectureBIPRat` has rational weights and LP points. All
  three are refuted.
-/

namespace GwBip

open Finset

variable {V : Type*}

/-! ### Planarity (verbatim from `GwFvs/Statement.lean`) -/

/-- `p` is a straight-line plane drawing of `G`: injective on vertices, no vertex on the
segment of an edge not containing it, and segments of different edges meet only in common
endpoints. -/
def IsPlaneDrawing (G : SimpleGraph V) (p : V → ℝ × ℝ) : Prop :=
  Function.Injective p ∧
  (∀ u v w, G.Adj u v → w ≠ u → w ≠ v → p w ∉ segment ℝ (p u) (p v)) ∧
  (∀ u v x y, G.Adj u v → G.Adj x y → s(u, v) ≠ s(x, y) →
    segment ℝ (p u) (p v) ∩ segment ℝ (p x) (p y) ⊆ ({p u, p v} : Set (ℝ × ℝ)) ∩ {p x, p y})

/-- `G` is planar: it has a straight-line plane drawing (equivalent to planarity for finite
simple graphs by Fáry's theorem). -/
def IsPlanar (G : SimpleGraph V) : Prop :=
  ∃ p : V → ℝ × ℝ, IsPlaneDrawing G p

/-! ### Odd cycle transversals and the odd-cycle LP -/

/-- `T` is an odd cycle transversal: it meets (the vertex set of) every odd cycle of `G`. -/
def IsOCT (G : SimpleGraph V) (T : Finset V) : Prop :=
  ∀ (u : V) (c : G.Walk u u), c.IsCycle → Odd c.length → ∃ v ∈ c.support, v ∈ T

/-- `x` is feasible for the LP relaxation of the odd-cycle formulation: `x ≥ 0` and every odd
cycle has `x`-weight at least 1 (summing over its vertex set). -/
def IsOddCycleLPFeasible {R : Type*} [CommRing R] [PartialOrder R] [DecidableEq V]
    (G : SimpleGraph V) (x : V → R) : Prop :=
  (∀ v, 0 ≤ x v) ∧
  ∀ (u : V) (c : G.Walk u u), c.IsCycle → Odd c.length → 1 ≤ ∑ v ∈ c.support.toFinset, x v

/-! ### The conjecture -/

/-- **Goemans–Williamson Conjecture 8, BIP part, nontrivial direction** (`ρ_BIP ≤ 3/2`): for
every planar simple graph `G`, every non-negative vertex weighting `w` and every feasible point
`x` of the odd-cycle LP, some odd cycle transversal `T` has `w(T) ≤ (3/2) Σ_v w_v x_v`. -/
def GWConjectureBIP : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V), IsPlanar G →
    ∀ w : V → ℝ, (∀ v, 0 ≤ w v) → ∀ x : V → ℝ, IsOddCycleLPFeasible G x →
      ∃ T : Finset V, IsOCT G T ∧ ∑ v ∈ T, w v ≤ (3 / 2) * ∑ v, w v * x v

/-- `τ_w(G)`: the minimum weight of an odd cycle transversal. -/
noncomputable def octWeight (G : SimpleGraph V) (w : V → ℝ) : ℝ :=
  sInf {r | ∃ T : Finset V, IsOCT G T ∧ r = ∑ v ∈ T, w v}

/-- `τ*_w(G)`: the optimum of the LP relaxation of the odd-cycle formulation. -/
noncomputable def lpValue [Fintype V] [DecidableEq V] (G : SimpleGraph V) (w : V → ℝ) : ℝ :=
  sInf {r | ∃ x : V → ℝ, IsOddCycleLPFeasible G x ∧ r = ∑ v, w v * x v}

/-- **The same conjecture in ratio form**, `τ_w(G) ≤ (3/2) · τ*_w(G)` for every planar simple
graph and all weights `w ≥ 0`, with `τ_w`, `τ*_w` as infima. -/
def GWConjectureBIPInf : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V), IsPlanar G →
    ∀ w : V → ℝ, (∀ v, 0 ≤ w v) → octWeight G w ≤ (3 / 2) * lpValue G w

/-- The same with rational weights and rational LP points. -/
def GWConjectureBIPRat : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V), IsPlanar G →
    ∀ w : V → ℚ, (∀ v, 0 ≤ w v) → ∀ x : V → ℚ, IsOddCycleLPFeasible G x →
      ∃ T : Finset V, IsOCT G T ∧ ∑ v ∈ T, w v ≤ (3 / 2) * ∑ v, w v * x v

end GwBip
