import GwBip.Checks
import GwBip.Equiv
import GwBip.Pot
import GwBip.PlanarB

/-!
# The witness graph: planarity, LP feasibility, `τ = 44`

`W.G` is the 88-vertex, 210-edge graph of `bip/witness/cand-002-n88.json`
(edge list in `GwBip/Data.lean`, copied verbatim; sha256 in its header), with weights `W.w`
(total 2199) and LP point `W.x = (lightL)/3` (`1/3` on 64 vertices, `0` on 24).

* `W.planar`: integer straight-line drawing (`posList`), checked by the kernel with the Boolean
  checks of `GwBip/PlanarB.lean` (injective; no vertex on a non-incident edge's line; any two
  disjoint edges separated by a line).
* `W.lp_feasible`: every odd cycle has `x`-weight `≥ 1`, from the double-cover potentials
  (`potOk_sound`): an odd closed walk visits light vertices at least 3 times.
* `W.oct_ge`: every OCT has weight `≥ 44`. Its complement `S` induces a 2-colourable graph
  (`isOCT_iff_colorable`); a 2-colouring of `G[S]` is a valid assignment for the
  variable-elimination certificate, so `w(S) ≤ 2155 = B(w)` (`run_sound`, `W.cert_ok`).
* `W.T44_oct`, `W.T44_weight`: an OCT of weight exactly 44 (its complement is properly
  2-coloured by `colL`); together `W.tau_eq`.
* `W.lp_value`: `Σ w x = 29`.
-/

namespace GwBip.W

open Finset

/-- The witness graph on `Fin 88`: `u ~ v` iff `u ≠ v` and `(u, v)` or `(v, u)` is listed in
`edges`. -/
def G : SimpleGraph (Fin 88) where
  Adj u v := u ≠ v ∧ ((u.val, v.val) ∈ edges ∨ (v.val, u.val) ∈ edges)
  symm := fun _ _ ⟨h1, h2⟩ => ⟨h1.symm, h2.symm⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance : DecidableRel G.Adj := fun u v =>
  inferInstanceAs (Decidable (u ≠ v ∧ ((u.val, v.val) ∈ edges ∨ (v.val, u.val) ∈ edges)))

/-- The vertex weights (in `ℕ`). -/
def wN (v : Fin 88) : ℕ := wts.getD v.val 0

/-- `3 x_v`. -/
def ℓ (v : Fin 88) : ℕ := lightL.getD v.val 0

/-- The vertex weights. -/
noncomputable def w (v : Fin 88) : ℝ := (wN v : ℝ)

/-- The LP point: `1/3` on the 64 light vertices, `0` on the 24 heavy ones. -/
noncomputable def x (v : Fin 88) : ℝ := (ℓ v : ℝ) / 3

theorem sumLt_eq (f : ℕ → ℕ) : ∀ n, sumLt f n = ∑ i ∈ range n, f i
  | 0 => rfl
  | n + 1 => by rw [sum_range_succ, ← sumLt_eq f n]; simp only [sumLt, Nat.add_eq]; omega

theorem sum_fin_eq (f : ℕ → ℕ) : ∑ v : Fin 88, f v.val = sumLt f 88 := by
  rw [sumLt_eq, Fin.sum_univ_eq_sum_range]

/-- The edge list is simple: 210 pairs, endpoints `< 88`, no loops, no pair listed twice in
either order (so each listed pair is a different edge of `G`). -/
theorem edges_simple : edges.Nodup ∧ edges.length = 210 ∧
    ∀ e ∈ edges, e.1 < 88 ∧ e.2 < 88 ∧ e.1 ≠ e.2 ∧ (e.2, e.1) ∉ edges :=
  ⟨(simpleB_sound 88 edges simple_ok).1, by simpa using edges_length,
    (simpleB_sound 88 edges simple_ok).2⟩

theorem light_vals : (∀ v, ℓ v ≤ 1) ∧ ∑ v, ℓ v = 64 := by
  refine ⟨fun v => ?_, (sum_fin_eq (fun i => lightL.getD i 0)).trans light_count⟩
  have := (allLt_iff _ 88).1 light01 v.val v.2
  simpa [ℓ] using this

theorem total_weight : ∑ v, wN v = 2199 :=
  (sum_fin_eq (fun i => wts.getD i 0)).trans total_ok

theorem weight_light : ∑ v, wN v * ℓ v = 87 :=
  (sum_fin_eq (fun i => Nat.mul (wts.getD i 0) (lightL.getD i 0))).trans weight_light_ok

theorem weights_pos : ∀ v, 1 ≤ wN v := fun v => by
  have := (allLt_iff _ 88).1 weights_pos_ok v.val v.2
  simpa [wN] using this

/-! ### Planarity -/

theorem planar : IsPlanar G :=
  isPlanar_of_checks G edges posList (fun _ _ h => h.2) inj_ok gen_ok sep_ok

/-! ### Edges as natural numbers -/

theorem adj_edgesN {u v : Fin 88} (h : G.Adj u v) :
    (u.val, v.val) ∈ edges ∨ (v.val, u.val) ∈ edges := h.2

theorem edgesN_adj {p : ℕ × ℕ} (hp : p ∈ edges) :
    ∃ u v : Fin 88, G.Adj u v ∧ p = (u.val, v.val) := by
  obtain ⟨h1, h2, h3, -⟩ := edges_simple.2.2 p hp
  refine ⟨⟨p.1, h1⟩, ⟨p.2, h2⟩, ⟨fun h => h3 (congrArg Fin.val h), Or.inl hp⟩, rfl⟩

/-! ### LP feasibility of `x` -/

lemma sum_map_div3 {α : Type*} (f : α → ℕ) :
    ∀ l : List α, (l.map fun y => (f y : ℝ) / 3).sum = ((l.map f).sum : ℝ) / 3
  | [] => by simp
  | a :: l => by simp [sum_map_div3 f l, add_div]

/-- Every odd cycle of `G` has `x`-weight at least 1. -/
theorem lp_feasible : IsOddCycleLPFeasible G x := by
  refine ⟨fun v => by unfold x; positivity, fun u c hc hodd => ?_⟩
  have hlen : potT.length = 88 := by simpa using potT_length
  have hpot := allPot_sound lightL edges potT 0 pot_ok u.val (by rw [hlen]; exact u.2)
  rw [zero_add] at hpot
  have h3 := potOk_sound (G := G) Fin.val lightL edges (fun _ _ h => adj_edgesN h) hpot c hodd
  rw [sum_toFinset_support hc]
  unfold x
  rw [sum_map_div3 ℓ]
  have : (3 : ℝ) ≤ ((c.support.tail.map ℓ).sum : ℝ) := by exact_mod_cast h3
  linarith

/-- `Σ_v w_v x_v = 29`. -/
theorem lp_value : ∑ v, w v * x v = 29 := by
  have : ∑ v, w v * x v = ((∑ v, wN v * ℓ v : ℕ) : ℝ) / 3 := by
    rw [Nat.cast_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun v _ => ?_
    simp only [w, x, Nat.cast_mul]; ring
  rw [this, weight_light]; norm_num

/-! ### Every OCT has weight at least 44 -/

theorem order_nodup : (cert.map Step.v).Nodup := (nodupN_iff _).1 order_ok.1

theorem order_mem : ∀ i, i ∈ cert.map Step.v ↔ i < 88 := by
  intro i
  constructor
  · intro h
    have := (subN_iff _ _).1 order_ok.2.2 i h
    simpa using this
  · intro h
    exact (memN_iff _ _).1 ((allLt_iff _ 88).1 order_ok.2.1 i h)

/-- **`B(w) ≤ 2155`**: a vertex set `S` with a proper 2-colouring of `G[S]` has `w(S) ≤ 2155`. -/
theorem bip_le (S : Finset (Fin 88)) (C : (G.induce (S : Set (Fin 88))).Coloring (Fin 2)) :
    ∑ v ∈ S, wN v ≤ 2155 := by
  classical
  let a : ℕ → ℕ := fun i => if h : i < 88 then
    (if hS : (⟨i, h⟩ : Fin 88) ∈ S then (C ⟨⟨i, h⟩, hS⟩).val + 1 else 0) else 0
  have ha_lt : ∀ i, a i < 3 := by
    intro i; simp only [a]
    split
    · split
      · have := (C ⟨_, ‹_›⟩).2; omega
      · omega
    · omega
  have hval : Valid edges a := by
    refine ⟨ha_lt, fun p hp hp0 heq => ?_⟩
    obtain ⟨u, v, huv, rfl⟩ := edgesN_adj hp
    have hau : ∀ z : Fin 88, a z.val = if hS : z ∈ S then (C ⟨z, hS⟩).val + 1 else 0 := by
      intro z; dsimp only [a]; rw [dif_pos z.2]
    simp only at hp0 heq
    rw [hau u] at hp0 heq
    rw [hau v] at heq
    by_cases hu : u ∈ S
    · by_cases hv : v ∈ S
      · rw [dif_pos hu, dif_pos hv] at heq
        have hcol : C ⟨u, hu⟩ = C ⟨v, hv⟩ := Fin.ext (by omega)
        exact C.valid (by simpa using huv) hcol
      · rw [dif_pos hu, dif_neg hv] at heq; omega
    · rw [dif_neg hu] at hp0; exact hp0 rfl
  have hrun := run_sound cert_ok hval
  -- the weight over the elimination order is `w(S)`
  have hset : (cert.map Step.v).toFinset = Finset.range 88 := by
    ext i; simp [order_mem]
  have hsum : wsum wts a (cert.map Step.v) = ∑ v ∈ S, wN v := by
    unfold wsum
    rw [← List.sum_toFinset _ order_nodup, hset, ← Fin.sum_univ_eq_sum_range
      (fun i => wt wts i (a i)), ← Finset.sum_filter_add_sum_filter_not univ (· ∈ S)]
    have h1 : ∀ v : Fin 88, v ∈ S → wt wts v (a v) = wN v := by
      intro v hv
      have : a v.val ≠ 0 := by simp [a, v.2, hv]
      simp [wt, beq_f.2 this, wN]
    have h2 : ∀ v : Fin 88, v ∉ S → wt wts v (a v) = 0 := by
      intro v hv
      have : a v.val = 0 := by simp [a, v.2, hv]
      simp [wt, this]
    rw [Finset.sum_congr rfl (fun v hv => h1 v (Finset.mem_filter.1 hv).2),
      Finset.sum_congr rfl (fun v hv => h2 v (Finset.mem_filter.1 hv).2), sum_const_zero,
      add_zero, Finset.filter_mem_eq_inter, univ_inter]
  omega

/-- **Every odd cycle transversal of `G` has weight at least 44.** -/
theorem oct_ge (T : Finset (Fin 88)) (hT : IsOCT G T) : 44 ≤ ∑ v ∈ T, wN v := by
  obtain ⟨C⟩ := (isOCT_iff_colorable G T).1 hT
  have h1 := bip_le (univ \ T) (by simpa using C)
  have h2 := Finset.sum_sdiff (f := wN) (subset_univ T)
  rw [total_weight] at h2
  omega

/-! ### An OCT of weight exactly 44 -/

/-- The vertices in state 0 of `colL`. -/
def T44 : Finset (Fin 88) := univ.filter fun v => colL.getD v.val 0 = 0

theorem colL_lt : ∀ v : Fin 88, colL.getD v.val 0 < 3 := fun v => by
  have := (allLt_iff _ 88).1 col_lt v.val v.2
  simpa using this

theorem T44_weight : ∑ v ∈ T44, wN v = 44 := by
  have e := sum_fin_eq (fun i => if Nat.beq (colL.getD i 0) 0 then wts.getD i 0 else 0)
  rw [T44_ok] at e
  rw [T44, sum_filter, ← e]
  refine sum_congr rfl fun v _ => ?_
  beta_reduce
  by_cases h : colL.getD v.val 0 = 0
  · rw [if_pos h, if_pos (beq_t.2 h)]; rfl
  · rw [if_neg h, if_neg (by rw [beq_f.2 h]; simp)]

theorem T44_oct : IsOCT G T44 := by
  rw [isOCT_iff_colorable]
  have hv := (validB_iff _ _).1 col_ok
  have C : (G.induce ((univ \ T44 : Finset (Fin 88)) : Set (Fin 88))).Coloring Bool :=
    SimpleGraph.Coloring.mk (fun v => decide (colL.getD v.1.val 0 = 1)) (by
      intro u v huv
      have hu : colL.getD u.1.val 0 ≠ 0 := by
        have := u.2; simp [T44] at this; exact this
      have hv' : colL.getD v.1.val 0 ≠ 0 := by
        have := v.2; simp [T44] at this; exact this
      have hne : colL.getD u.1.val 0 ≠ colL.getD v.1.val 0 := by
        have huv' : G.Adj u.1 v.1 := by simpa using huv
        rcases adj_edgesN huv' with h | h
        · exact hv _ h hu
        · exact fun e => hv _ h hv' e.symm
      have h1 := colL_lt u.1; have h2 := colL_lt v.1
      intro e
      have e' : (colL.getD u.1.val 0 = 1 ↔ colL.getD v.1.val 0 = 1) := by simpa using e
      rcases (by omega : colL.getD u.1.val 0 = 1 ∨ colL.getD u.1.val 0 = 2) with h3 | h3 <;>
      rcases (by omega : colL.getD v.1.val 0 = 1 ∨ colL.getD v.1.val 0 = 2) with h4 | h4 <;>
      simp_all)
  simpa using C.colorable

/-- `τ_w(G) = 44`. -/
theorem tau_eq : (∃ T, IsOCT G T ∧ ∑ v ∈ T, wN v = 44) ∧ ∀ T, IsOCT G T → 44 ≤ ∑ v ∈ T, wN v :=
  ⟨⟨T44, T44_oct, T44_weight⟩, oct_ge⟩

/-! ### An odd cycle exists (so `τ* ≥ 1`) -/

theorem exists_odd_cycle_G : ∃ (u : Fin 88) (c : G.Walk u u), c.IsCycle ∧ Odd c.length := by
  have h01 : G.Adj 0 1 := ⟨by decide, Or.inl ((memP_iff _ _ _).1 tri_ok.1)⟩
  have h12 : G.Adj 1 2 := ⟨by decide, Or.inl ((memP_iff _ _ _).1 tri_ok.2.1)⟩
  have h20 : G.Adj 2 0 := ⟨by decide, Or.inr ((memP_iff _ _ _).1 tri_ok.2.2)⟩
  let t : G.Walk 0 0 := .cons h01 (.cons h12 (.cons h20 .nil))
  obtain ⟨u, c, hc, hco, -⟩ := exists_odd_cycle 3 t rfl (by decide)
  exact ⟨u, c, hc, hco⟩

end GwBip.W
