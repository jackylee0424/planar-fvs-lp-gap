import GwBip.Witness

/-!
# Goemans–Williamson Conjecture 8, BIP part, is false

On the planar graph `W.G` (88 vertices, 210 edges) with integer weights `W.w` (total 2199), the
point `W.x` (`1/3` on 64 vertices, `0` on 24) is feasible for the odd-cycle LP with value `29`,
but every odd cycle transversal has weight at least `44 > (3/2) · 29 = 43.5`. So
`τ_w / τ*_w ≥ 44/29 ≈ 1.517 > 3/2`, i.e. `ρ_BIP ≥ 44/29`.

* `gw_conjecture_bip_false`: the statement without infima (`GWConjectureBIP`);
* `gw_conjecture_bip_rat_false`: the same over `ℚ`;
* `gw_conjecture_bip_inf_false`: the ratio form `τ_w ≤ (3/2) τ*_w` with infima;
* `W.gap`, `W.ratio`: the explicit numbers.
-/

namespace GwBip

open Finset

/-- Every OCT of `W.G` costs more than `3/2` times the LP value of `W.x`. -/
theorem W.oct_gt (T : Finset (Fin 88)) (hT : IsOCT W.G T) :
    (3 / 2 : ℝ) * ∑ v, W.w v * W.x v < ∑ v ∈ T, W.w v := by
  have h := W.oct_ge T hT
  have h' : (44 : ℝ) ≤ ((∑ v ∈ T, W.wN v : ℕ) : ℝ) := by exact_mod_cast h
  rw [W.lp_value]
  simp only [W.w, ← Nat.cast_sum]
  linarith

/-- **Goemans–Williamson Conjecture 8 (IPCO 1996), BIP part, is false**: `ρ_BIP ≤ 3/2` fails. -/
theorem gw_conjecture_bip_false : ¬ GWConjectureBIP := by
  intro h
  obtain ⟨T, hT, hw⟩ := h (Fin 88) W.G W.planar W.w (fun v => Nat.cast_nonneg _) W.x
    W.lp_feasible
  exact absurd hw (not_le.2 (W.oct_gt T hT))

/-- The LP point over `ℚ`. -/
def W.xQ (v : Fin 88) : ℚ := (W.ℓ v : ℚ) / 3

theorem W.lp_feasible_rat : IsOddCycleLPFeasible W.G W.xQ := by
  refine ⟨fun v => by unfold W.xQ; positivity, fun u c hc hodd => ?_⟩
  have h := W.lp_feasible.2 u c hc hodd
  have e : ∑ v ∈ c.support.toFinset, W.x v = ((∑ v ∈ c.support.toFinset, W.xQ v : ℚ) : ℝ) := by
    rw [Rat.cast_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    simp [W.x, W.xQ]
  rw [e] at h
  exact_mod_cast h

theorem W.lp_value_rat : ∑ v, (W.wN v : ℚ) * W.xQ v = 29 := by
  have : ∑ v, (W.wN v : ℚ) * W.xQ v = ((∑ v, W.wN v * W.ℓ v : ℕ) : ℚ) / 3 := by
    rw [Nat.cast_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun v _ => ?_
    simp only [W.xQ, Nat.cast_mul]; ring
  rw [this, W.weight_light]; norm_num

/-- The same with rational weights and LP points. -/
theorem gw_conjecture_bip_rat_false : ¬ GWConjectureBIPRat := by
  intro h
  obtain ⟨T, hT, hw⟩ := h (Fin 88) W.G W.planar (fun v => (W.wN v : ℚ))
    (fun v => Nat.cast_nonneg _) W.xQ W.lp_feasible_rat
  rw [W.lp_value_rat, ← Nat.cast_sum] at hw
  have h1 : (44 : ℚ) ≤ ((∑ v ∈ T, W.wN v : ℕ) : ℚ) := by exact_mod_cast W.oct_ge T hT
  linarith

/-- The explicit gap: `τ_w(G) = 44`, the LP point `x` is feasible with value `29`, and
`44 / 29 > 3/2`. -/
theorem W.gap :
    ((∃ T, IsOCT W.G T ∧ ∑ v ∈ T, W.wN v = 44) ∧ ∀ T, IsOCT W.G T → 44 ≤ ∑ v ∈ T, W.wN v) ∧
    IsOddCycleLPFeasible W.G W.x ∧ ∑ v, W.w v * W.x v = 29 ∧ (3 / 2 : ℝ) < 44 / 29 :=
  ⟨W.tau_eq, W.lp_feasible, W.lp_value, by norm_num⟩

/-! ### The ratio form, with `τ_w` and `τ*_w` as infima -/

namespace W

/-- `τ_w(G) = 44`. -/
theorem octWeight_eq : octWeight G w = 44 := by
  apply IsLeast.csInf_eq
  refine ⟨⟨_, T44_oct, ?_⟩, ?_⟩
  · simp only [w, ← Nat.cast_sum, T44_weight]; norm_num
  · rintro r ⟨T, hT, rfl⟩
    have := oct_ge T hT
    simp only [w, ← Nat.cast_sum]
    exact_mod_cast this

/-- `τ*_w(G) ≥ 1` (some odd cycle has `x`-weight at least 1 and all weights are `≥ 1`), so the
ratio below is not `x/0`. -/
theorem one_le_lpValue : 1 ≤ lpValue G w := by
  apply le_csInf
  · exact ⟨_, x, lp_feasible, rfl⟩
  · rintro r ⟨y, hy, rfl⟩
    obtain ⟨u, c, hc, hco⟩ := exists_odd_cycle_G
    calc (1 : ℝ) ≤ ∑ v ∈ c.support.toFinset, y v := hy.2 u c hc hco
      _ ≤ ∑ v, y v := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun v _ _ => hy.1 v)
      _ ≤ ∑ v, w v * y v := by
        refine sum_le_sum fun v _ => ?_
        have : (1 : ℝ) ≤ w v := by unfold w; exact_mod_cast weights_pos v
        nlinarith [hy.1 v]

/-- `τ*_w(G) ≤ 29`, from `x`. -/
theorem lpValue_le : lpValue G w ≤ 29 := by
  rw [← lp_value]
  exact lpValue_le_of (fun v => Nat.cast_nonneg _) lp_feasible

/-- **The gap**: `τ_w(G) / τ*_w(G) ≥ 44/29 > 3/2`. -/
theorem ratio : (44 / 29 : ℝ) ≤ octWeight G w / lpValue G w ∧ (3 / 2 : ℝ) < 44 / 29 := by
  refine ⟨?_, by norm_num⟩
  rw [octWeight_eq, le_div_iff₀ (by linarith [one_le_lpValue])]
  linarith [lpValue_le]

end W

/-- **Goemans–Williamson Conjecture 8, BIP part, ratio form, is false.** -/
theorem gw_conjecture_bip_inf_false : ¬ GWConjectureBIPInf := by
  intro h
  have h1 := h (Fin 88) W.G W.planar W.w (fun v => Nat.cast_nonneg _)
  rw [W.octWeight_eq] at h1
  linarith [W.lpValue_le]

end GwBip
