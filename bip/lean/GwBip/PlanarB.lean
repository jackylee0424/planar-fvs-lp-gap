import GwBip.Planar
import GwBip.ElimSound

/-!
# Soundness of the Boolean graph and drawing checks

* `memP_iff`, `allLt_iff`, `nodupN_iff`, `simpleB_sound`: list utilities.
* `isPlanar_of_checks`: if the integer points `Q` pass `injB`, `genB` and `sepB` for an edge
  list `E` containing every edge of `G` (a graph on `Fin n`, vertex `v` drawn at `Q[v]`), then
  `G` has a straight-line plane drawing. Reduces to `isPlaneDrawing_of_cert` (from
  `GwFvs/Planar.lean`) as `isPlaneDrawing_of_edges` does there.
-/

namespace GwBip

theorem memP_iff (a b : Nat) : ∀ E : List (Nat × Nat), memP a b E = true ↔ (a, b) ∈ E
  | [] => by simp [memP]
  | e :: es => by
    simp only [memP, List.mem_cons]
    by_cases h : e.1 = a ∧ e.2 = b
    · have : (Nat.beq e.1 a && Nat.beq e.2 b) = true := by simp [h.1, h.2]
      simp only [this, if_true, true_iff]
      left; rw [← h.1, ← h.2]
    · have : (Nat.beq e.1 a && Nat.beq e.2 b) = false := by
        rw [Bool.eq_false_iff]; intro h'; simp at h'; exact h h'
      simp only [this, Bool.false_eq_true, if_false, memP_iff a b es]
      constructor
      · exact Or.inr
      · rintro (h' | h')
        · exact absurd (by rw [← h']; exact ⟨rfl, rfl⟩) h
        · exact h'

theorem allLt_iff (p : Nat → Bool) : ∀ n, allLt p n = true ↔ ∀ i < n, p i = true
  | 0 => by simp [allLt]
  | n + 1 => by
    simp only [allLt, Bool.and_eq_true, allLt_iff p n]
    constructor
    · rintro ⟨h1, h2⟩ i hi
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
      · exact h2 i hi
      · exact h1
    · intro h
      exact ⟨h n (by omega), fun i hi => h i (by omega)⟩

theorem nodupN_iff : ∀ l : List Nat, nodupN l = true ↔ l.Nodup
  | [] => by simp [nodupN]
  | x :: xs => by
    simp only [nodupN, Bool.and_eq_true, Bool.not_eq_true', List.nodup_cons, nodupN_iff xs]
    rw [Bool.eq_false_iff, Ne, memN_iff]

theorem simpleB_sound (n : Nat) : ∀ E : List (Nat × Nat), simpleB n E = true →
    E.Nodup ∧ ∀ e ∈ E, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2 ∧ (e.2, e.1) ∉ E
  | [], _ => by simp
  | e :: es, h => by
    simp only [simpleB, Bool.and_eq_true, Bool.not_eq_true', Nat.blt_eq] at h
    obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
    have ih := simpleB_sound n es h6
    have h4' : e ∉ es := by
      intro he; have := (memP_iff e.1 e.2 es).2 (by simpa using he); simp [this] at h4
    have h5' : (e.2, e.1) ∉ es := by
      intro he; have := (memP_iff e.2 e.1 es).2 he; simp [this] at h5
    have h3' : e.1 ≠ e.2 := by intro he; simp [he] at h3
    refine ⟨List.nodup_cons.2 ⟨h4', ih.1⟩, fun f hf => ?_⟩
    rcases List.mem_cons.1 hf with hfe | hf
    · subst hfe
      refine ⟨h1, h2, h3', fun hm => ?_⟩
      rcases List.mem_cons.1 hm with he | he
      · exact h3' (by have := congrArg Prod.fst he; simpa using this.symm)
      · exact h5' he
    · obtain ⟨a1, a2, a3, a4⟩ := ih.2 f hf
      refine ⟨a1, a2, a3, fun hm => ?_⟩
      rcases List.mem_cons.1 hm with he | he
      · -- `(f.2, f.1) = e`, so `(e.2, e.1) = f ∈ es`
        apply h5'
        have : (e.2, e.1) = f := by rw [← he]
        rw [this]; exact hf
      · exact a4 he

theorem orientI_eq (a b c : Int × Int) : orientI a b c = orientZ a b c := rfl

theorem sepI_iff (u v x y : Int × Int) : sepI u v x y = true ↔ SepZ u v x y := by
  simp only [sepI, SepZ, orientI_eq, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    or_assoc]

theorem genB_sound (Q : List (Int × Int)) (n : Nat) : ∀ E : List (Nat × Nat), genB Q n E = true →
    ∀ e ∈ E, ∀ w < n, w ≠ e.1 → w ≠ e.2 → orientZ (getQ Q e.1) (getQ Q e.2) (getQ Q w) ≠ 0
  | [], _ => by simp
  | e :: es, h => by
    simp only [genB, Bool.and_eq_true] at h
    intro f hf w hw h1 h2
    rcases List.mem_cons.1 hf with rfl | hf
    · have := (allLt_iff _ n).1 h.1 w hw
      simp only [Bool.or_eq_true, beq_t, h1, h2, false_or, Bool.not_eq_true',
        beq_eq_false_iff_ne, ne_eq] at this
      rw [← orientI_eq]; exact this
    · exact genB_sound Q n es h.2 f hf w hw h1 h2

theorem sepOne_sound (Q : List (Int × Int)) (e : Nat × Nat) : ∀ E : List (Nat × Nat),
    sepOne Q e E = true → ∀ f ∈ E, e.1 ≠ f.1 → e.1 ≠ f.2 → e.2 ≠ f.1 → e.2 ≠ f.2 →
      SepZ (getQ Q e.1) (getQ Q e.2) (getQ Q f.1) (getQ Q f.2)
  | [], _ => by simp
  | g :: gs, h => by
    simp only [sepOne, Bool.and_eq_true] at h
    intro f hf h1 h2 h3 h4
    rcases List.mem_cons.1 hf with rfl | hf
    · have := h.1
      simp only [Bool.or_eq_true, beq_t, h1, h2, h3, h4, false_or] at this
      exact (sepI_iff _ _ _ _).1 this
    · exact sepOne_sound Q e gs h.2 f hf h1 h2 h3 h4

theorem sepB_sound (Q : List (Int × Int)) (E : List (Nat × Nat)) : ∀ es : List (Nat × Nat),
    sepB Q E es = true → ∀ e ∈ es, ∀ f ∈ E, e.1 ≠ f.1 → e.1 ≠ f.2 → e.2 ≠ f.1 → e.2 ≠ f.2 →
      SepZ (getQ Q e.1) (getQ Q e.2) (getQ Q f.1) (getQ Q f.2)
  | [], _ => by simp
  | g :: gs, h => by
    simp only [sepB, Bool.and_eq_true] at h
    intro e he
    rcases List.mem_cons.1 he with rfl | he
    · exact sepOne_sound Q e E h.1
    · exact sepB_sound Q E gs h.2 e he

/-- **Planarity from the Boolean checks.** -/
theorem isPlanar_of_checks {n : Nat} (G : SimpleGraph (Fin n)) (E : List (Nat × Nat))
    (Q : List (Int × Int))
    (hE : ∀ u v, G.Adj u v → (u.val, v.val) ∈ E ∨ (v.val, u.val) ∈ E)
    (hinj : injB Q n = true) (hgen : genB Q n E = true) (hsep : sepB Q E E = true) :
    IsPlanar G := by
  have hgen' := genB_sound Q n E hgen
  have hsep' := sepB_sound Q E E hsep
  refine ⟨_, isPlaneDrawing_of_cert G (fun v => getQ Q v.val) ?_ ?_ ?_⟩
  · intro a b hab
    simp only at hab
    by_contra hne
    have hne' : a.val ≠ b.val := fun h => hne (Fin.ext h)
    rcases Nat.lt_or_gt_of_ne hne' with hlt | hlt
    · have := (allLt_iff _ _).1 ((allLt_iff _ n).1 hinj b.val b.2) a.val hlt
      simp [hab] at this
    · have := (allLt_iff _ _).1 ((allLt_iff _ n).1 hinj a.val a.2) b.val hlt
      simp [hab] at this
  · intro u v w huv hwu hwv
    have hwu' : w.val ≠ u.val := fun h => hwu (Fin.ext h)
    have hwv' : w.val ≠ v.val := fun h => hwv (Fin.ext h)
    rcases hE u v huv with h | h
    · exact hgen' _ h w.val w.2 hwu' hwv'
    · have := hgen' _ h w.val w.2 hwv' hwu'
      simp only at this
      rw [orientZ_swap]; simpa using this
  · intro u v x y huv hxy hux huy hvx hvy
    have hux' : u.val ≠ x.val := fun h => hux (Fin.ext h)
    have huy' : u.val ≠ y.val := fun h => huy (Fin.ext h)
    have hvx' : v.val ≠ x.val := fun h => hvx (Fin.ext h)
    have hvy' : v.val ≠ y.val := fun h => hvy (Fin.ext h)
    rcases hE u v huv with h1 | h1 <;> rcases hE x y hxy with h2 | h2
    · exact hsep' _ h1 _ h2 hux' huy' hvx' hvy'
    · exact (hsep' _ h1 _ h2 huy' hux' hvy' hvx').swap2
    · exact (hsep' _ h1 _ h2 hvx' hvy' hux' huy').swap1
    · exact (hsep' _ h1 _ h2 hvy' hvx' huy' hux').swap1.swap2

end GwBip
