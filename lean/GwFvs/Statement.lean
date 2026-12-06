import Mathlib

/-!
# Goemans–Williamson, Conjecture 8, the undirected FVS part: `ρ_FVS = 3/2`

Source: M. X. Goemans, D. P. Williamson, *Primal-dual approximation algorithms for feedback
problems in planar graphs*, IPCO 1996 (LNCS 1084, pp. 147–161), **Conjecture 8** (p. 159):

> ρ_FVS = 3/2, ρ_D-FVS = 3/2 and ρ_BIP = 3/2.

Here `ρ_FVS` is "the worst-case ratio between the value of the problem considered and the
optimum value of the linear programming relaxation of (IP)", taken "over all non-negatively
weighted planar instances" (§6, p. 157), where the instances are planar and simple (p. 148).
For FVS, (IP) is `min Σ w_i x_i` subject to `Σ_{i ∈ C} x_i ≥ 1` for every cycle `C` and
`x_i ∈ {0, 1}`; its LP relaxation replaces `x_i ∈ {0,1}` by `x_i ≥ 0` (pp. 151, 157).
GW prove `ρ_FVS ≥ 3/2` (p. 158), so the conjecture is equivalent to `ρ_FVS ≤ 3/2`, i.e. to
`τ_w(G) ≤ (3/2) · τ*_w(G)` for every planar simple graph `G` and weights `w ≥ 0`.

This file only contains definitions; it is meant to be audited on its own. The refutation is
`GwFvs.gw_conjecture_fvs_false` in `GwFvs/Main.lean`.

* **Graphs**: Mathlib's `SimpleGraph` on a finite vertex type (simple: no loops, no multiple
  edges).
* **Planar** (`IsPlanar`): a *straight-line plane drawing* exists (distinct points in `ℝ × ℝ`,
  no vertex on an edge it is not an endpoint of, two different edges meet only in common
  endpoints). A straight-line drawing is a plane drawing, so `IsPlanar G` implies planarity;
  conversely Fáry's theorem gives every finite simple planar graph such a drawing. Copied from
  `lean/Bkkp/Statement.lean` of the fractional-arboricity repository (github.com/jackylee0424/fractional-arboricity).
* **Cycles**: Mathlib's `Walk.IsCycle` (a closed walk of length ≥ 3 with no repeated vertex
  except the start/end and no repeated edge). The vertex set of a cycle `c` is
  `c.support.toFinset`. Every cycle `C` of `G` (as a subgraph) is the vertex set of such a walk,
  and conversely.
* **FVS** (`IsFVS G T`): `T` meets the vertex set of every cycle, exactly GW's "hitting cycle
  problem" with `𝒞` = all cycles (p. 147). `isFVS_iff_isAcyclic` (in `GwFvs/Fvs.lean`) proves
  this is the same as `G.induce (univ \ T)` being acyclic.
* **The cycle LP** (`IsCycleLPFeasible G x`): `x ≥ 0` and `Σ_{v ∈ V(C)} x_v ≥ 1` for every
  cycle `C`.
* **The conjecture** (`GWConjectureFVS`): for every planar simple graph, all weights `w ≥ 0`
  and every feasible LP point `x`, there is an FVS `T` with `w(T) ≤ (3/2) · Σ_v w_v x_v`.
  Taking the infimum over `x` this says `τ_w ≤ (3/2) τ*_w`, i.e. `ρ_FVS ≤ 3/2` (see
  `README.md`). `GWConjectureFVSInf` is the ratio form `τ_w ≤ (3/2) τ*_w` with `τ_w`, `τ*_w`
  as infima (`fvsWeight`, `lpValue`); `GwFvs.gwConjectureFVS_iff_inf` (`GwFvs/Equiv.lean`)
  proves the two forms equivalent. The variant `GWConjectureFVSRat` has rational weights and LP
  points. All three are refuted.
-/

namespace GwFvs

open Finset

variable {V : Type*}

/-! ### Planarity (as in `Bkkp/Statement.lean` of the fractional-arboricity repository) -/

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

/-! ### Feedback vertex sets and the cycle LP -/

/-- `T` is a feedback vertex set: it meets (the vertex set of) every cycle of `G`. -/
def IsFVS (G : SimpleGraph V) (T : Finset V) : Prop :=
  ∀ (u : V) (c : G.Walk u u), c.IsCycle → ∃ v ∈ c.support, v ∈ T

/-- `x` is feasible for the LP relaxation of the cycle formulation: `x ≥ 0` and every cycle
has `x`-weight at least 1 (summing over its vertex set). -/
def IsCycleLPFeasible {R : Type*} [CommRing R] [PartialOrder R] [DecidableEq V]
    (G : SimpleGraph V) (x : V → R) : Prop :=
  (∀ v, 0 ≤ x v) ∧
  ∀ (u : V) (c : G.Walk u u), c.IsCycle → 1 ≤ ∑ v ∈ c.support.toFinset, x v

/-! ### The conjecture -/

/-- **Goemans–Williamson Conjecture 8, FVS part, nontrivial direction** (`ρ_FVS ≤ 3/2`): for
every planar simple graph `G`, every non-negative vertex weighting `w` and every feasible point
`x` of the cycle LP, some feedback vertex set `T` has `w(T) ≤ (3/2) Σ_v w_v x_v`. -/
def GWConjectureFVS : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V), IsPlanar G →
    ∀ w : V → ℝ, (∀ v, 0 ≤ w v) → ∀ x : V → ℝ, IsCycleLPFeasible G x →
      ∃ T : Finset V, IsFVS G T ∧ ∑ v ∈ T, w v ≤ (3 / 2) * ∑ v, w v * x v

/-- `τ_w(G)`: the minimum weight of a feedback vertex set. -/
noncomputable def fvsWeight (G : SimpleGraph V) (w : V → ℝ) : ℝ :=
  sInf {r | ∃ T : Finset V, IsFVS G T ∧ r = ∑ v ∈ T, w v}

/-- `τ*_w(G)`: the optimum of the LP relaxation of the cycle formulation. -/
noncomputable def lpValue [Fintype V] [DecidableEq V] (G : SimpleGraph V) (w : V → ℝ) : ℝ :=
  sInf {r | ∃ x : V → ℝ, IsCycleLPFeasible G x ∧ r = ∑ v, w v * x v}

/-- **The same conjecture in ratio form**, `τ_w(G) ≤ (3/2) · τ*_w(G)` for every planar simple
graph and all weights `w ≥ 0`, with `τ_w`, `τ*_w` as infima. -/
def GWConjectureFVSInf : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V), IsPlanar G →
    ∀ w : V → ℝ, (∀ v, 0 ≤ w v) → fvsWeight G w ≤ (3 / 2) * lpValue G w

/-- The same with rational weights and rational LP points. -/
def GWConjectureFVSRat : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V), IsPlanar G →
    ∀ w : V → ℚ, (∀ v, 0 ≤ w v) → ∀ x : V → ℚ, IsCycleLPFeasible G x →
      ∃ T : Finset V, IsFVS G T ∧ ∑ v ∈ T, w v ≤ (3 / 2) * ∑ v, w v * x v

end GwFvs
