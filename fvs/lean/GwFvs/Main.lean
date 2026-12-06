import GwFvs.Bound

/-!
# Goemans–Williamson Conjecture 8, FVS part, is false

On the planar graph `G29` with unit weights, `x ≡ 1/3` is feasible for the cycle LP with value
`29/3`, but every feedback vertex set has at least 15 vertices, and `15 > (3/2)·(29/3) = 29/2`.
So `τ(G29) / τ*(G29) ≥ 15 / (29/3) = 45/29 > 3/2`, i.e. `ρ_FVS ≥ 45/29 > 3/2`.

* `gw_conjecture_fvs_false`: the statement without infima (`GWConjectureFVS`);
* `gw_conjecture_fvs_rat_false`: the same over `ℚ`;
* `gw_conjecture_fvs_inf_false`: the ratio form `τ_w ≤ (3/2) τ*_w` with infima;
* `G29.gap`, `G29.ratio`: the explicit numbers.
-/

namespace GwFvs

open Finset

/-- On `G29` with unit weights, every FVS costs more than `3/2` times the LP value of
`x ≡ 1/3` (over any ordered field). -/
theorem G29.fvs_gt {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    (T : Finset (Fin 29)) (hT : IsFVS G29.G T) :
    (3 / 2 : R) * ∑ _v : Fin 29, (1 : R) * (1 / 3) < ∑ _v ∈ T, (1 : R) := by
  have h := G29.fvs_card_ge T hT
  have h' : (15 : R) ≤ (T.card : R) := by exact_mod_cast h
  simp only [one_mul, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  norm_num
  linarith

/-- **Goemans–Williamson Conjecture 8 (IPCO 1996), FVS part, is false**: `ρ_FVS ≤ 3/2` fails. -/
theorem gw_conjecture_fvs_false : ¬ GWConjectureFVS := by
  intro h
  obtain ⟨T, hT, hw⟩ := h (Fin 29) G29.G G29.planar (fun _ => 1) (fun _ => zero_le_one)
    (fun _ => 1 / 3) (isCycleLPFeasible_const G29.G)
  exact absurd hw (not_le.2 (G29.fvs_gt T hT))

/-- The same with rational weights and LP points. -/
theorem gw_conjecture_fvs_rat_false : ¬ GWConjectureFVSRat := by
  intro h
  obtain ⟨T, hT, hw⟩ := h (Fin 29) G29.G G29.planar (fun _ => 1) (fun _ => zero_le_one)
    (fun _ => 1 / 3) (isCycleLPFeasible_const G29.G)
  exact absurd hw (not_le.2 (G29.fvs_gt T hT))

/-- The explicit gap: `τ(G29) = 15`, the LP point `x ≡ 1/3` has value `29/3`, and
`15 / (29/3) = 45/29 > 3/2`. -/
theorem G29.gap :
    ((∃ T, IsFVS G29.G T ∧ T.card = 15) ∧ ∀ T, IsFVS G29.G T → 15 ≤ T.card) ∧
    IsCycleLPFeasible G29.G (fun _ => (1 / 3 : ℚ)) ∧
    ∑ _v : Fin 29, (1 / 3 : ℚ) = 29 / 3 ∧
    (15 : ℚ) / (29 / 3) = 45 / 29 ∧ (3 / 2 : ℚ) < 45 / 29 := by
  refine ⟨G29.tau_eq, isCycleLPFeasible_const G29.G, ?_, by norm_num, by norm_num⟩
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  norm_num

/-! ### The ratio form, with `τ_w` and `τ*_w` as infima -/

namespace G29

/-- `τ(G29) = 15` (unit weights). -/
theorem fvsWeight_eq : fvsWeight G (fun _ => 1) = 15 := by
  apply IsLeast.csInf_eq
  refine ⟨⟨_, fvs15.1, ?_⟩, ?_⟩
  · rw [sum_const, fvs15.2]; norm_num
  · rintro r ⟨T, hT, rfl⟩
    have := fvs_card_ge T hT
    rw [sum_const, nsmul_eq_mul, mul_one]
    exact_mod_cast this

theorem exists_cycle : ∃ (u : Fin 29) (c : G.Walk u u), c.IsCycle := by
  by_contra h
  push Not at h
  have := fvs_card_ge ∅ (fun u c hc => absurd hc (h u c))
  simp at this

/-- `τ*(G29) ≥ 1` (any cycle has `x`-weight at least 1), so the ratio below is not `x/0`. -/
theorem one_le_lpValue : 1 ≤ lpValue G (fun _ => 1) := by
  apply le_csInf
  · exact ⟨_, fun _ => 1 / 3, isCycleLPFeasible_const (R := ℝ) G, rfl⟩
  · rintro r ⟨x, hx, rfl⟩
    obtain ⟨u, c, hc⟩ := exists_cycle
    calc (1 : ℝ) ≤ ∑ v ∈ c.support.toFinset, x v := hx.2 u c hc
      _ ≤ ∑ v, x v := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun v _ _ => hx.1 v)
      _ = ∑ v, 1 * x v := by simp

/-- `τ*(G29) ≤ 29/3`, from `x ≡ 1/3`. -/
theorem lpValue_le : lpValue G (fun _ => 1) ≤ 29 / 3 := by
  apply csInf_le
  · refine ⟨0, ?_⟩
    rintro r ⟨x, hx, rfl⟩
    exact sum_nonneg fun v _ => by simpa using hx.1 v
  · refine ⟨fun _ => 1 / 3, isCycleLPFeasible_const (R := ℝ) G, ?_⟩
    simp only [one_mul, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    norm_num

/-- **The gap**: `τ(G29) / τ*(G29) ≥ 45/29 > 3/2`. -/
theorem ratio : (45 / 29 : ℝ) ≤ fvsWeight G (fun _ => 1) / lpValue G (fun _ => 1) ∧
    (3 / 2 : ℝ) < 45 / 29 := by
  refine ⟨?_, by norm_num⟩
  rw [fvsWeight_eq, le_div_iff₀ (by linarith [one_le_lpValue])]
  linarith [lpValue_le]

end G29

/-- **Goemans–Williamson Conjecture 8, FVS part, ratio form, is false.** -/
theorem gw_conjecture_fvs_inf_false : ¬ GWConjectureFVSInf := by
  intro h
  have h1 := h (Fin 29) G29.G G29.planar (fun _ => 1) (fun _ => zero_le_one)
  rw [G29.fvsWeight_eq] at h1
  linarith [G29.lpValue_le]

end GwFvs
