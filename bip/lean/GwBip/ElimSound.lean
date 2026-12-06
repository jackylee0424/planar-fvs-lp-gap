import Mathlib
import GwBip.Elim

/-!
# Soundness of the variable-elimination checker

`run_sound`: if `run W E B [] steps = true`, then every valid assignment `a` (states `< 3`, no
edge of `E` with both ends in the same nonzero state) has
`Σ_{v ∈ steps.map Step.v} wt W v (a v) ≤ B`.

The invariant along the run is `acc ≤ Σ (alive factors at a)`, where `acc` is the weight of the
eliminated vertices. One step: the certificate table `g` dominates
`max_x [w(v,x) + Σ combined factors at a[v ↦ x]]` at every assignment of `0, 1, 2` to its scope
(`chkAll_sound`), in particular at the restriction of `a`, where `x = a v` is allowed because
`a` is valid. Nothing depends on the order of the steps, on how the tables are encoded, or on
the scopes being the "right" ones: wrong data only makes the check fail.
-/

namespace GwBip

@[simp] theorem beq_t {x y : Nat} : Nat.beq x y = true ↔ x = y :=
  ⟨Nat.eq_of_beq_eq_true, fun h => h ▸ Nat.beq_refl x⟩

@[simp] theorem beq_f {x y : Nat} : Nat.beq x y = false ↔ x ≠ y := by
  rw [← Bool.not_eq_true, beq_t]

/-- A valid assignment: states `0, 1, 2`; no edge has both ends in the same nonzero state. -/
def Valid (E : List (Nat × Nat)) (a : Nat → Nat) : Prop :=
  (∀ v, a v < 3) ∧ ∀ e ∈ E, a e.1 ≠ 0 → a e.1 ≠ a e.2

/-- The weight of the vertices of `l` that are in state `≠ 0`. -/
def wsum (W : List Nat) (a : Nat → Nat) (l : List Nat) : Nat := (l.map fun v => wt W v (a v)).sum

theorem memN_iff (x : Nat) : ∀ l, memN x l = true ↔ x ∈ l
  | [] => by simp [memN]
  | y :: ys => by
    simp only [memN, List.mem_cons]
    by_cases h : x = y
    · subst h; simp
    · have : Nat.beq x y = false := beq_f.2 h
      simp only [this, Bool.false_eq_true, if_false, memN_iff x ys, h, false_or]

theorem subN_iff (m : List Nat) : ∀ l, subN l m = true ↔ ∀ x ∈ l, x ∈ m
  | [] => by simp [subN]
  | x :: xs => by
    simp only [subN, List.mem_cons, forall_eq_or_imp]
    by_cases h : memN x m = true
    · rw [if_pos h, subN_iff m xs, ← memN_iff]; simp [h]
    · rw [if_neg h, ← memN_iff]; simp [h]

theorem upd_apply (a : Nat → Nat) (s d u : Nat) : upd a s d u = if u = s then d else a u := by
  unfold upd
  by_cases h : u = s
  · subst h; simp
  · have : Nat.beq u s = false := beq_f.2 h
    simp [this, h]

theorem enc_congr {a b : Nat → Nat} : ∀ l : List Nat, (∀ s ∈ l, a s = b s) → enc a l = enc b l
  | [], _ => rfl
  | s :: ss, h => by
    simp only [enc]
    rw [h s List.mem_cons_self, enc_congr ss fun t ht => h t (List.mem_cons_of_mem _ ht)]

theorem fval_congr {a b : Nat → Nat} (f : Factor) (h : ∀ s ∈ f.sc, a s = b s) :
    fval a f = fval b f := by
  unfold fval; rw [enc_congr _ h]

theorem sumF_congr {a b : Nat → Nat} :
    ∀ F : List Factor, (∀ f ∈ F, ∀ s ∈ f.sc, a s = b s) → sumF a F = sumF b F
  | [], _ => rfl
  | f :: fs, h => by
    simp only [sumF]
    rw [fval_congr f (h f List.mem_cons_self),
      sumF_congr fs fun g hg => h g (List.mem_cons_of_mem _ hg)]

theorem sumF_append (a : Nat → Nat) : ∀ F G : List Factor, sumF a (F ++ G) = sumF a F + sumF a G
  | [], G => by simp [sumF]
  | f :: fs, G => by
    simp only [List.cons_append, sumF, sumF_append a fs G, Nat.add_eq]; omega

theorem sumF_split (a : Nat → Nat) (v : Nat) :
    ∀ F : List Factor, sumF a F = sumF a (withV v F) + sumF a (withoutV v F)
  | [] => rfl
  | f :: fs => by
    simp only [withV, withoutV]
    split
    · simp only [sumF, Nat.add_eq]; rw [sumF_split a v fs]; omega
    · simp only [sumF, Nat.add_eq]; rw [sumF_split a v fs]; omega

theorem mem_withV {v : Nat} {f : Factor} : ∀ {F : List Factor}, f ∈ withV v F → f ∈ F
  | [], h => by simp [withV] at h
  | g :: gs, h => by
    simp only [withV] at h
    split at h
    · rcases List.mem_cons.1 h with h | h
      · exact h ▸ List.mem_cons_self
      · exact List.mem_cons_of_mem _ (mem_withV h)
    · exact List.mem_cons_of_mem _ (mem_withV h)

theorem scopesSub_iff (m : List Nat) :
    ∀ F : List Factor, scopesSub m F = true ↔ ∀ f ∈ F, ∀ s ∈ f.sc, s ∈ m
  | [] => by simp [scopesSub]
  | f :: fs => by
    simp only [scopesSub, List.mem_cons, forall_eq_or_imp]
    by_cases h : subN f.sc m = true
    · rw [if_pos h, scopesSub_iff m fs, ← subN_iff]; simp [h]
    · rw [if_neg h, ← subN_iff]; simp [h]

theorem okX_iff (a : Nat → Nat) (x : Nat) : ∀ nb, okX a x nb = true ↔ ∀ q ∈ nb, a q ≠ x
  | [] => by simp [okX]
  | q :: qs => by
    simp only [okX, List.mem_cons, forall_eq_or_imp]
    by_cases h : a q = x
    · simp [h]
    · have : Nat.beq (a q) x = false := beq_f.2 h
      simp [this, h, okX_iff a x qs]

theorem adjN_sound (E : List (Nat × Nat)) (v q : Nat) :
    adjN E v q = true → (v, q) ∈ E ∨ (q, v) ∈ E := by
  induction E with
  | nil => simp [adjN]
  | cons e es ih =>
    intro h
    simp only [adjN] at h
    split at h
    · rename_i hc
      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_t] at hc
      rcases hc with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · left; rw [← h1, ← h2]; exact List.mem_cons_self
      · right; rw [← h1, ← h2]; exact List.mem_cons_self
    · rcases ih h with h' | h'
      · exact Or.inl (List.mem_cons_of_mem _ h')
      · exact Or.inr (List.mem_cons_of_mem _ h')

theorem allAdj_sound (E : List (Nat × Nat)) (v : Nat) :
    ∀ nb, allAdj E v nb = true → ∀ q ∈ nb, (v, q) ∈ E ∨ (q, v) ∈ E
  | [], _ => by simp
  | q :: qs, h => by
    simp only [allAdj] at h
    split at h
    · rename_i hq
      intro r hr
      rcases List.mem_cons.1 hr with rfl | hr
      · exact adjN_sound E v r hq
      · exact allAdj_sound E v qs h r hr
    · exact absurd h (by simp)

/-- The exhaustive check over the states of `sc`. -/
theorem chkAll_sound (P : (Nat → Nat) → Bool) :
    ∀ (sc : List Nat) (env : Nat → Nat), chkAll P sc env = true →
      ∀ a : Nat → Nat, (∀ s, a s < 3) → P (fun u => if u ∈ sc then a u else env u) = true
  | [], env, h, a, _ => by simpa [chkAll] using h
  | s :: ss, env, h, a, ha => by
    simp only [chkAll, Bool.and_eq_true] at h
    obtain ⟨⟨h0, h1⟩, h2⟩ := h
    have key : ∀ d, chkAll P ss (upd env s d) = true → a s = d →
        P (fun u => if u ∈ s :: ss then a u else env u) = true := by
      intro d hd hs
      have := chkAll_sound P ss (upd env s d) hd a ha
      convert this using 2
      funext u
      rw [upd_apply]
      by_cases hu : u ∈ ss
      · simp [hu]
      · by_cases hus : u = s
        · subst hus; simp [hs]
        · simp [hu, hus]
    have := ha s
    rcases (by omega : a s = 0 ∨ a s = 1 ∨ a s = 2) with e | e | e
    · exact key 0 h0 e
    · exact key 1 h1 e
    · exact key 2 h2 e

theorem final_sound (a : Nat → Nat) : ∀ (F : List Factor) (B : Nat), final B F = true →
    sumF a F ≤ B
  | [], _, _ => by simp [sumF]
  | f :: fs, B, h => by
    unfold final at h
    rcases f with ⟨sc, tab⟩
    cases sc with
    | nil =>
      simp only at h
      split at h
      · rename_i hle
        have := final_sound a fs _ h
        simp only [sumF, fval, enc, Nat.add_eq]
        simp only [Nat.ble_eq] at hle
        simp only [Nat.sub_eq] at this
        omega
      · exact absurd h (by simp)
    | cons _ _ => exact absurd h (by simp)

/-- One elimination step. -/
theorem stepOk_sound {W : List Nat} {E : List (Nat × Nat)} {F : List Factor} {st : Step}
    (h : stepOk W E F st = true) {a : Nat → Nat} (ha : Valid E a) :
    wt W st.v (a st.v) + sumF a (withV st.v F) ≤ fval a ⟨st.sc, st.tab⟩ := by
  simp only [stepOk, Bool.and_eq_true] at h
  obtain ⟨⟨⟨hsc, hnb⟩, hadj⟩, hchk⟩ := h
  rw [scopesSub_iff] at hsc
  rw [subN_iff] at hnb
  have hA := allAdj_sound E st.v st.nb hadj
  set e : Nat → Nat := fun u => if u ∈ st.sc then a u else (fun _ => 0) u with he
  have hP := chkAll_sound _ st.sc (fun _ => 0) hchk a ha.1
  simp only [Nat.ble_eq] at hP
  rw [← he] at hP
  have hg : fval e ⟨st.sc, st.tab⟩ = fval a ⟨st.sc, st.tab⟩ :=
    fval_congr _ fun s hs => by simp [he, hs]
  -- the combined factors at `e[v ↦ a v]` equal those at `a`
  have hF : sumF (upd e st.v (a st.v)) (withV st.v F) = sumF a (withV st.v F) := by
    apply sumF_congr
    intro f hf s hs
    have := hsc f hf s hs
    rw [upd_apply]
    by_cases h1 : s = st.v
    · subst h1; simp
    · simp only [h1, if_false, he]
      rcases List.mem_cons.1 this with h2 | h2
      · exact absurd h2 h1
      · simp [h2]
  have hterm : wt W st.v (a st.v) + sumF a (withV st.v F) ≤
      term W st.v (withV st.v F) st.nb e (a st.v) := by
    unfold term
    by_cases h0 : a st.v = 0
    · rw [h0] at hF ⊢
      simp only [Nat.beq_refl, if_true]
      rw [hF]; simp [wt]
    · have hb : Nat.beq (a st.v) 0 = false := beq_f.2 h0
      have hok : okX e (a st.v) st.nb = true := by
        rw [okX_iff]
        intro q hq
        have heq : e q = a q := by simp [he, hnb q hq]
        rw [heq]
        rcases hA q hq with hq' | hq'
        · exact fun h' => ha.2 _ hq' h0 h'.symm
        · intro h'
          exact ha.2 _ hq' (by simp only; rw [h']; exact h0) h'
      rw [hb]
      simp only [Bool.false_eq_true, if_false, hok, if_true, Nat.add_eq]
      rw [hF]
  have hmax : term W st.v (withV st.v F) st.nb e (a st.v) ≤
      gval W st.v (withV st.v F) st.nb e := by
    unfold gval
    have := ha.1 st.v
    rcases (by omega : a st.v = 0 ∨ a st.v = 1 ∨ a st.v = 2) with h' | h' | h' <;> rw [h'] <;>
      omega
  rw [← hg]
  omega

/-- The run invariant. -/
theorem run_inv (W : List Nat) (E : List (Nat × Nat)) (B : Nat) (a : Nat → Nat)
    (ha : Valid E a) : ∀ (sts : List Step) (F : List Factor) (acc : Nat),
      run W E B F sts = true → acc ≤ sumF a F → acc + wsum W a (sts.map Step.v) ≤ B
  | [], F, acc, h, hacc => by
    have := final_sound a F B h
    simp [wsum]; omega
  | st :: sts, F, acc, h, hacc => by
    simp only [run, Bool.and_eq_true] at h
    have hs := stepOk_sound h.1 ha
    have hsplit := sumF_split a st.v F
    have happ := sumF_append a (withoutV st.v F) [⟨st.sc, st.tab⟩]
    have hIH := run_inv W E B a ha sts _ (acc + wt W st.v (a st.v)) h.2 (by
      rw [happ]; simp only [sumF, Nat.add_eq]; omega)
    simp only [wsum, List.map_cons, List.sum_cons] at hIH ⊢
    omega

/-- **Soundness of `run`.** -/
theorem run_sound {W : List Nat} {E : List (Nat × Nat)} {B : Nat} {sts : List Step}
    (h : run W E B [] sts = true) {a : Nat → Nat} (ha : Valid E a) :
    wsum W a (sts.map Step.v) ≤ B := by
  have := run_inv W E B a ha sts [] 0 h (by simp [sumF])
  omega

/-- The Boolean validity check. -/
theorem validB_iff (a : Nat → Nat) : ∀ E : List (Nat × Nat),
    validB a E = true ↔ ∀ e ∈ E, a e.1 ≠ 0 → a e.1 ≠ a e.2
  | [] => by simp [validB]
  | e :: es => by
    simp only [validB, Bool.and_eq_true, Bool.or_eq_true, beq_t, Bool.not_eq_true', beq_f,
      List.mem_cons, forall_eq_or_imp, validB_iff a es]
    tauto

end GwBip
