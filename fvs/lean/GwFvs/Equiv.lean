import GwFvs.Fvs

/-!
# The two forms of the conjecture are equivalent

`gwConjectureFVS_iff_inf : GWConjectureFVS ↔ GWConjectureFVSInf`: "for every feasible LP point
`x` some FVS `T` has `w(T) ≤ (3/2) Σ w x`" is the same as "`τ_w ≤ (3/2) τ*_w`" with `τ_w`
and `τ*_w` the infima `fvsWeight`, `lpValue`. (The minimum over FVSs is attained since there
are finitely many and `univ` is one; the LP set is nonempty since `x ≡ 1/3` is feasible, and
bounded below by 0 since `w, x ≥ 0`.)
-/

namespace GwFvs

open Finset

variable {V : Type*}

theorem isFVS_univ [Fintype V] (G : SimpleGraph V) : IsFVS G univ :=
  fun u c _ => ⟨u, c.start_mem_support, mem_univ u⟩

theorem fvsWeight_le [Fintype V] {G : SimpleGraph V} {w : V → ℝ} (hw : ∀ v, 0 ≤ w v)
    {T : Finset V} (hT : IsFVS G T) : fvsWeight G w ≤ ∑ v ∈ T, w v :=
  csInf_le ⟨0, by rintro r ⟨T, -, rfl⟩; exact sum_nonneg fun v _ => hw v⟩ ⟨T, hT, rfl⟩

theorem lpValue_le_of [Fintype V] [DecidableEq V] {G : SimpleGraph V} {w : V → ℝ}
    (hw : ∀ v, 0 ≤ w v) {x : V → ℝ} (hx : IsCycleLPFeasible G x) :
    lpValue G w ≤ ∑ v, w v * x v :=
  csInf_le ⟨0, by
    rintro r ⟨x, hx, rfl⟩
    exact sum_nonneg fun v _ => mul_nonneg (hw v) (hx.1 v)⟩ ⟨x, hx, rfl⟩

theorem gwConjectureFVS_iff_inf : GWConjectureFVS ↔ GWConjectureFVSInf := by
  constructor
  · intro h V _ _ G hP w hw
    have key : (2 / 3) * fvsWeight G w ≤ lpValue G w := by
      refine le_csInf ?_ ?_
      · exact ⟨_, fun _ => 1 / 3, isCycleLPFeasible_const (R := ℝ) G, rfl⟩
      rintro r ⟨x, hx, rfl⟩
      obtain ⟨T, hT, hTw⟩ := h V G hP w hw x hx
      have := fvsWeight_le hw hT
      linarith
    linarith
  · intro h V _ _ G hP w hw x hx
    classical
    obtain ⟨T, hT, hmin⟩ := (univ.filter fun T : Finset V => IsFVS G T).exists_min_image
      (fun T => ∑ v ∈ T, w v) ⟨univ, by simp [isFVS_univ]⟩
    refine ⟨T, (mem_filter.1 hT).2, ?_⟩
    have h1 : ∑ v ∈ T, w v ≤ fvsWeight G w := by
      refine le_csInf ?_ ?_
      · exact ⟨_, univ, isFVS_univ G, rfl⟩
      rintro r ⟨T', hT', rfl⟩
      exact hmin T' (mem_filter.2 ⟨mem_univ _, hT'⟩)
    have h2 := h V G hP w hw
    have h3 := lpValue_le_of hw hx
    linarith

end GwFvs
