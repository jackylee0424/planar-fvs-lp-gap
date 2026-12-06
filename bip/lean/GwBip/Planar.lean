import GwBip.Statement

/-!
# Straight-line drawings from an integer certificate

Copied from `fvs/lean/GwFvs/Planar.lean` in this repository, with only the namespace changed
(its geometric lemmas come from `lean/Bkkp/Planar.lean` of the fractional-arboricity repository,
github.com/jackylee0424/fractional-arboricity). `isPlaneDrawing_of_cert`: if integer points
`P v` are distinct, no vertex is collinear with an edge it is not on, and for every two disjoint
edges one edge lies strictly on one side of the line through the other, then
`v ↦ (P v : ℝ × ℝ)` is a straight-line plane drawing. `isPlaneDrawing_of_edges` states the
hypotheses over an edge list, for the kernel.
-/

namespace GwBip

variable {V : Type*}

/-- Twice the signed area of the triangle `a b c` (positive iff `a b c` turn left). -/
def orient (a b c : ℝ × ℝ) : ℝ :=
  (b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1)

/-- The same, on integer points. -/
def orientZ (a b c : ℤ × ℤ) : ℤ :=
  (b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1)

/-- The real point of an integer point. -/
def toR (a : ℤ × ℤ) : ℝ × ℝ := ((a.1 : ℝ), (a.2 : ℝ))

lemma orient_toR (a b c : ℤ × ℤ) : orient (toR a) (toR b) (toR c) = (orientZ a b c : ℝ) := by
  simp [orient, orientZ, toR]

/-- Points of a segment are collinear with its endpoints. -/
lemma orient_eq_zero_of_mem {a b z : ℝ × ℝ} (hz : z ∈ segment ℝ a b) : orient a b z = 0 := by
  obtain ⟨s, t, -, -, hst, rfl⟩ := hz
  obtain rfl : s = 1 - t := by linarith
  simp only [orient, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

/-- If `c` and `d` are strictly on the same side of the line `ab`, the segments are disjoint. -/
lemma not_mem_both_of_side {a b c d z : ℝ × ℝ}
    (h : (0 < orient a b c ∧ 0 < orient a b d) ∨ (orient a b c < 0 ∧ orient a b d < 0))
    (hz1 : z ∈ segment ℝ a b) (hz2 : z ∈ segment ℝ c d) : False := by
  have h0 := orient_eq_zero_of_mem hz1
  obtain ⟨s, t, hs, ht, hst, rfl⟩ := hz2
  have key : orient a b (s • c + t • d) = s * orient a b c + t * orient a b d := by
    obtain rfl : s = 1 - t := by linarith
    simp only [orient, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring
  rw [key] at h0
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have e1 : s * orient a b c = 0 := by nlinarith [mul_nonneg hs h1.le, mul_nonneg ht h2.le]
    have e2 : t * orient a b d = 0 := by nlinarith [mul_nonneg hs h1.le, mul_nonneg ht h2.le]
    rcases mul_eq_zero.1 e1 with e1 | e1 <;> rcases mul_eq_zero.1 e2 with e2 | e2 <;> linarith
  · have e1 : s * orient a b c = 0 := by
      nlinarith [mul_nonneg hs (neg_nonneg.2 h1.le), mul_nonneg ht (neg_nonneg.2 h2.le)]
    have e2 : t * orient a b d = 0 := by
      nlinarith [mul_nonneg hs (neg_nonneg.2 h1.le), mul_nonneg ht (neg_nonneg.2 h2.le)]
    rcases mul_eq_zero.1 e1 with e1 | e1 <;> rcases mul_eq_zero.1 e2 with e2 | e2 <;> linarith

/-- Two segments from a common endpoint `c` to non-collinear points meet only in `c`. -/
lemma eq_of_mem_of_mem {c a b z : ℝ × ℝ} (h : orient c a b ≠ 0)
    (hz1 : z ∈ segment ℝ c a) (hz2 : z ∈ segment ℝ c b) : z = c := by
  obtain ⟨s1, t1, -, -, h1, rfl⟩ := hz1
  obtain ⟨s2, t2, -, -, h2, e⟩ := hz2
  obtain rfl : s1 = 1 - t1 := by linarith
  obtain rfl : s2 = 1 - t2 := by linarith
  have e1 := congrArg Prod.fst e
  have e2 := congrArg Prod.snd e
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at e1 e2
  have ht : t1 * orient c a b = 0 := by
    simp only [orient]
    linear_combination (b.1 - c.1) * e2 - (b.2 - c.2) * e1
  have : t1 = 0 := by
    rcases mul_eq_zero.1 ht with h' | h'
    · exact h'
    · exact absurd h' h
  subst this
  simp

lemma side_of_Z {a b c d : ℤ × ℤ}
    (h : (0 < orientZ a b c ∧ 0 < orientZ a b d) ∨ (orientZ a b c < 0 ∧ orientZ a b d < 0)) :
    (0 < orient (toR a) (toR b) (toR c) ∧ 0 < orient (toR a) (toR b) (toR d)) ∨
    (orient (toR a) (toR b) (toR c) < 0 ∧ orient (toR a) (toR b) (toR d) < 0) := by
  simp only [orient_toR]; exact_mod_cast h

/-- Edge `uv` and edge `xy` are separated: one lies strictly on one side of the other's line. -/
def SepZ (u v x y : ℤ × ℤ) : Prop :=
  (0 < orientZ u v x ∧ 0 < orientZ u v y) ∨ (orientZ u v x < 0 ∧ orientZ u v y < 0) ∨
  (0 < orientZ x y u ∧ 0 < orientZ x y v) ∨ (orientZ x y u < 0 ∧ orientZ x y v < 0)

instance (u v x y : ℤ × ℤ) : Decidable (SepZ u v x y) := by unfold SepZ; infer_instance

lemma orientZ_swap (a b c : ℤ × ℤ) : orientZ b a c = - orientZ a b c := by
  simp only [orientZ]; ring

lemma SepZ.swap1 {u v x y : ℤ × ℤ} (h : SepZ u v x y) : SepZ v u x y := by
  unfold SepZ at *
  have h1 := orientZ_swap u v x
  have h2 := orientZ_swap u v y
  rcases h with h | h | h | h
  · right; left; constructor <;> linarith [h.1, h.2]
  · left; constructor <;> linarith [h.1, h.2]
  · right; right; left; exact ⟨h.2, h.1⟩
  · right; right; right; exact ⟨h.2, h.1⟩

lemma SepZ.symm {u v x y : ℤ × ℤ} (h : SepZ u v x y) : SepZ x y u v := by
  unfold SepZ at *
  rcases h with h | h | h | h
  · right; right; left; exact h
  · right; right; right; exact h
  · left; exact h
  · right; left; exact h

lemma SepZ.swap2 {u v x y : ℤ × ℤ} (h : SepZ u v x y) : SepZ u v y x :=
  (h.symm.swap1).symm

/-- The integer certificate for a straight-line plane drawing. -/
theorem isPlaneDrawing_of_cert (G : SimpleGraph V) (P : V → ℤ × ℤ)
    (hinj : Function.Injective P)
    (hgen : ∀ u v w, G.Adj u v → w ≠ u → w ≠ v → orientZ (P u) (P v) (P w) ≠ 0)
    (hsep : ∀ u v x y, G.Adj u v → G.Adj x y → u ≠ x → u ≠ y → v ≠ x → v ≠ y →
      SepZ (P u) (P v) (P x) (P y)) :
    IsPlaneDrawing G (fun v => toR (P v)) := by
  have hgenR : ∀ u v w, G.Adj u v → w ≠ u → w ≠ v →
      orient (toR (P u)) (toR (P v)) (toR (P w)) ≠ 0 := by
    intro u v w huv hwu hwv
    rw [orient_toR]
    exact_mod_cast hgen u v w huv hwu hwv
  -- two edges `c a`, `c b` with a common endpoint
  have hcommon : ∀ c a b z, G.Adj c a → a ≠ b → c ≠ b →
      z ∈ segment ℝ (toR (P c)) (toR (P a)) →
      z ∈ segment ℝ (toR (P c)) (toR (P b)) → z = toR (P c) := fun c a b z hca hab hcb h1 h2 =>
    eq_of_mem_of_mem (hgenR c a b hca (Ne.symm hcb) (Ne.symm hab)) h1 h2
  refine ⟨?_, ?_, ?_⟩
  · intro a b hab
    simp only [toR, Prod.mk.injEq] at hab
    exact hinj (Prod.ext (by exact_mod_cast hab.1) (by exact_mod_cast hab.2))
  · intro u v w huv hwu hwv hw
    have := orient_eq_zero_of_mem hw
    exact hgenR u v w huv hwu hwv this
  · intro u v x y huv hxy hne z ⟨h1, h2⟩
    have hu := huv.ne
    have hx := hxy.ne
    by_cases hux : u = x
    · subst hux
      have hvy : v ≠ y := fun h => hne (by rw [h])
      have := hcommon u v y z huv hvy hx h1 h2
      subst this; simp
    by_cases huy : u = y
    · subst huy
      have hvx : v ≠ x := fun h => hne (by rw [h, Sym2.eq_swap])
      rw [segment_symm] at h2
      have := hcommon u v x z huv hvx (Ne.symm hx) h1 h2
      subst this; simp
    by_cases hvx : v = x
    · subst hvx
      rw [segment_symm] at h1
      have := hcommon v u y z huv.symm (fun h => hne (by rw [h, Sym2.eq_swap])) hx h1 h2
      subst this; simp
    by_cases hvy : v = y
    · subst hvy
      rw [segment_symm] at h1 h2
      have := hcommon v u x z huv.symm (fun h => hne (by rw [h])) (Ne.symm hx) h1 h2
      subst this; simp
    exfalso
    have hs := hsep u v x y huv hxy hux huy hvx hvy
    rcases hs with h | h | h | h
    · exact not_mem_both_of_side (side_of_Z (Or.inl h)) h1 h2
    · exact not_mem_both_of_side (side_of_Z (Or.inr h)) h1 h2
    · exact not_mem_both_of_side (side_of_Z (Or.inl h)) h2 h1
    · exact not_mem_both_of_side (side_of_Z (Or.inr h)) h2 h1

/-- The same hypotheses, stated over an edge list `E` with `G.Adj u v → (u, v) ∈ E ∨ (v, u) ∈ E`
(each unordered pair needs to be checked in one orientation only). -/
theorem isPlaneDrawing_of_edges (G : SimpleGraph V) (P : V → ℤ × ℤ) (E : List (V × V))
    (hE : ∀ u v, G.Adj u v → (u, v) ∈ E ∨ (v, u) ∈ E)
    (hinj : Function.Injective P)
    (hgen : ∀ e ∈ E, ∀ w, w ≠ e.1 → w ≠ e.2 → orientZ (P e.1) (P e.2) (P w) ≠ 0)
    (hsep : ∀ e ∈ E, ∀ f ∈ E, e.1 ≠ f.1 → e.1 ≠ f.2 → e.2 ≠ f.1 → e.2 ≠ f.2 →
      SepZ (P e.1) (P e.2) (P f.1) (P f.2)) :
    IsPlaneDrawing G (fun v => toR (P v)) := by
  refine isPlaneDrawing_of_cert G P hinj (fun u v w huv hwu hwv => ?_)
    (fun u v x y huv hxy hux huy hvx hvy => ?_)
  · rcases hE u v huv with h | h
    · exact hgen _ h w hwu hwv
    · have := hgen _ h w hwv hwu
      rw [orientZ_swap]; simpa using this
  · rcases hE u v huv with h1 | h1 <;> rcases hE x y hxy with h2 | h2
    · exact hsep _ h1 _ h2 hux huy hvx hvy
    · exact (hsep _ h1 _ h2 huy hux hvy hvx).swap2
    · exact (hsep _ h1 _ h2 hvx hvy hux huy).swap1
    · exact (hsep _ h1 _ h2 hvy hvx huy hux).swap1.swap2

end GwBip
