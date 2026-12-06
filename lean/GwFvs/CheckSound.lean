import GwFvs.Cycles

/-!
# Soundness of the branch and bound `chkG` (defined in `GwFvs/Defs.lean`)

* `IsCycleMask G c`: every induced forest misses a vertex of the bit mask `c`.
* `isCycleMask_of_cycOk`: the mask of a listed cycle is a cycle mask.
* `Good G D inM und`: every induced forest `F` with `inM ⊆ F ⊆ inM ∪ und` has at most `D`
  vertices.
* `chkG_sound`: if every pair in `front` is `Good`, every mask in `cs` is a cycle mask and
  `chkG` succeeds at `(inM, und)`, then `(inM, und)` is `Good`.
* `acyclic_card_le`: the root case `inM = ∅`, `und = everything`.
-/

namespace GwFvs

open Finset

variable {n : ℕ}

/-! ### Bit lemmas for the primitive operations -/

lemma tb_land (x y i : ℕ) : (Nat.land x y).testBit i = (x.testBit i && y.testBit i) :=
  Nat.testBit_land x y i

lemma tb_lor (x y i : ℕ) : (Nat.lor x y).testBit i = (x.testBit i || y.testBit i) :=
  Nat.testBit_lor x y i

lemma tb_xor (x y i : ℕ) : (Nat.xor x y).testBit i = (x.testBit i ^^ y.testBit i) :=
  Nat.testBit_xor x y i

lemma tb_bit (v i : ℕ) : (Nat.shiftLeft 1 v).testBit i = decide (v = i) := by
  have : Nat.shiftLeft 1 v = 2 ^ v := by
    change 1 <<< v = 2 ^ v
    rw [Nat.shiftLeft_eq, one_mul]
  rw [this, Nat.testBit_two_pow]

lemma sub_of_beq {c m : ℕ} (h : Nat.beq (Nat.land c m) c = true) {i : ℕ}
    (hc : c.testBit i = true) : m.testBit i = true := by
  have e := congrArg (fun x => x.testBit i) (Nat.eq_of_beq_eq_true h)
  simp only [tb_land, hc, Bool.true_and] at e
  exact e

lemma popc_eq : ∀ (k m : ℕ), popc k m = (univ.filter fun i : Fin k => m.testBit i = true).card
  | 0, m => by simp [popc]
  | k + 1, m => by
    rw [Fin.card_filter_univ_succ]
    have ih := popc_eq k (m / 2)
    have e : (univ.filter fun i : Fin k => m.testBit (i.succ : Fin (k + 1)) = true) =
        univ.filter fun i : Fin k => (m / 2).testBit i = true := by
      ext i; simp [Nat.testBit_succ]
    rw [e, ← ih]
    simp only [popc, Fin.val_zero, Nat.testBit_zero, decide_eq_true_eq]
    change m % 2 + popc k (m / 2) = _
    rcases Nat.mod_two_eq_zero_or_one m with h | h <;> simp [h, Nat.add_comm]

/-! ### List helpers -/

lemma mem_filterSub {tot c : ℕ} : ∀ {cs : List ℕ}, c ∈ filterSub tot cs →
    c ∈ cs ∧ Nat.beq (Nat.land c tot) c = true
  | [], h => by simp [filterSub] at h
  | d :: cs, h => by
    simp only [filterSub] at h
    split_ifs at h with hd
    · rcases List.mem_cons.1 h with rfl | h
      · exact ⟨List.mem_cons_self, hd⟩
      · exact ⟨List.mem_cons_of_mem _ (mem_filterSub h).1, (mem_filterSub h).2⟩
    · exact ⟨List.mem_cons_of_mem _ (mem_filterSub h).1, (mem_filterSub h).2⟩

lemma mem_filterP {p : ℕ → Bool} {c : ℕ} : ∀ {cs : List ℕ}, c ∈ filterP p cs → c ∈ cs
  | [], h => by simp [filterP] at h
  | d :: cs, h => by
    simp only [filterP] at h
    split_ifs at h
    · rcases List.mem_cons.1 h with rfl | h
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (mem_filterP h)
    · exact List.mem_cons_of_mem _ (mem_filterP h)

lemma anySub_true {m : ℕ} : ∀ {cs : List ℕ}, anySub m cs = true →
    ∃ c ∈ cs, Nat.beq (Nat.land c m) c = true
  | [], h => by simp [anySub] at h
  | d :: cs, h => by
    simp only [anySub] at h
    split_ifs at h with hd
    · exact ⟨d, List.mem_cons_self, hd⟩
    · obtain ⟨c, hc, h⟩ := anySub_true h
      exact ⟨c, List.mem_cons_of_mem _ hc, h⟩

lemma memFront_true {a b : ℕ} : ∀ {l : List (ℕ × ℕ)}, memFront a b l = true → (a, b) ∈ l
  | [], h => by simp [memFront] at h
  | p :: ps, h => by
    simp only [memFront] at h
    split_ifs at h with h1 h2
    · have e1 := Nat.eq_of_beq_eq_true h1
      have e2 := Nat.eq_of_beq_eq_true h2
      rw [show (a, b) = p from Prod.ext e1.symm e2.symm]
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (memFront_true h)
    · exact List.mem_cons_of_mem _ (memFront_true h)

/-! ### Cycle masks -/

/-- Every induced forest misses a vertex of the mask `c`. -/
def IsCycleMask (G : SimpleGraph (Fin n)) (c : ℕ) : Prop :=
  ∀ F : Finset (Fin n), IsAcyclicSet G F → ∃ i : Fin n, c.testBit i = true ∧ i ∉ F

lemma testBit_maskOf : ∀ (l : List (Fin n)) (i : Fin n), (maskOf l).testBit i = decide (i ∈ l)
  | [], i => by simp [maskOf]
  | v :: l, i => by
    simp only [maskOf, tb_lor, tb_bit, testBit_maskOf l i, List.mem_cons, Fin.ext_iff]
    by_cases h : v.val = i.val <;> simp [h, eq_comm]

theorem isCycleMask_of_cycOk (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] {l : List (Fin n)}
    (h : cycOk G l = true) : IsCycleMask G (maskOf l) := by
  intro F hF
  by_contra hall
  push Not at hall
  refine not_isAcyclic_of_cycOk G h (fun x hx => ?_) hF
  exact mem_coe.2 (hall x (by rw [testBit_maskOf]; simpa using hx))

/-! ### Soundness -/

/-- Every induced forest `F` with `inM ⊆ F ⊆ inM ∪ und` has at most `D` vertices. -/
def Good (G : SimpleGraph (Fin n)) (D inM und : ℕ) : Prop :=
  ∀ F : Finset (Fin n), IsAcyclicSet G F → (∀ i : Fin n, inM.testBit i = true → i ∈ F) →
    (∀ i ∈ F, inM.testBit i = true ∨ und.testBit i = true) → F.card ≤ D

/-- The packing bound. `A used` is the set of vertices of `tot = inM ∪ und` outside `used`. -/
lemma pack_le (G : SimpleGraph (Fin n)) (F : Finset (Fin n)) (hF : IsAcyclicSet G F)
    (inM und : ℕ) (hin : ∀ i : Fin n, inM.testBit i = true → i ∈ F) :
    ∀ (L : List ℕ) (used k : ℕ),
      (∀ c ∈ L, IsCycleMask G c ∧ Nat.beq (Nat.land c (Nat.lor inM und)) c = true) →
      pack und L used k ≤ k + ((univ.filter fun i : Fin n =>
        (Nat.lor inM und).testBit i = true ∧ used.testBit i = false) \ F).card
  | [], used, k, _ => by simp [pack]
  | c :: L, used, k, hL => by
    have hc := hL c List.mem_cons_self
    have hL' : ∀ c ∈ L, IsCycleMask G c ∧ Nat.beq (Nat.land c (Nat.lor inM und)) c = true :=
      fun c' h' => hL c' (List.mem_cons_of_mem _ h')
    simp only [pack]
    split_ifs with hd
    · obtain ⟨x, hxc, hxF⟩ := hc.1 F hF
      have hxtot := sub_of_beq hc.2 hxc
      have hxin : inM.testBit x = false := by
        cases hh : inM.testBit x
        · rfl
        · exact absurd (hin x hh) hxF
      have hxund : und.testBit x = true := by
        rw [tb_lor, hxin, Bool.false_or] at hxtot; exact hxtot
      have hxused : used.testBit x = false := by
        have e := congrArg (fun y => y.testBit x) (Nat.eq_of_beq_eq_true hd)
        simp only [tb_land, hxc, hxund, Bool.true_and, Nat.zero_testBit] at e
        exact e
      have ih := pack_le G F hF inM und hin L (Nat.lor used (Nat.land c und)) (Nat.succ k) hL'
      have hsub : ((univ.filter fun i : Fin n => (Nat.lor inM und).testBit i = true ∧
            (Nat.lor used (Nat.land c und)).testBit i = false) \ F) ⊂
          ((univ.filter fun i : Fin n =>
            (Nat.lor inM und).testBit i = true ∧ used.testBit i = false) \ F) := by
        rw [Finset.ssubset_iff_of_subset]
        · refine ⟨x, ?_, ?_⟩
          · simp [hxtot, hxused, hxF]
          · simp [tb_lor, tb_land, hxc, hxund]
        · intro i hi
          simp only [mem_sdiff, mem_filter, mem_univ, true_and, tb_lor, Bool.or_eq_false_iff]
            at hi ⊢
          exact ⟨⟨hi.1.1, hi.1.2.1⟩, hi.2⟩
      have := card_lt_card hsub
      omega
    · have ih := pack_le G F hF inM und hin L used k hL'
      exact ih

theorem chkG_sound (G : SimpleGraph (Fin n)) (front : List (ℕ × ℕ)) (D : ℕ) (adj : List ℕ)
    (hfront : ∀ p ∈ front, Good G D p.1 p.2) :
    ∀ (fuel : ℕ) (cs : List ℕ) (inM und : ℕ), (∀ c ∈ cs, IsCycleMask G c) →
      chkG front n D adj fuel cs inM und = true → Good G D inM und := by
  intro fuel
  induction fuel with
  | zero => intro cs inM und _ h; simp [chkG] at h
  | succ fuel ih =>
    intro cs inM und hcs h F hF hin hsub
    simp only [chkG] at h
    split_ifs at h with hm ha hb
    · exact hfront _ (memFront_true hm) F hF hin hsub
    · exfalso
      obtain ⟨c, hc, hci⟩ := anySub_true ha
      obtain ⟨hccs, -⟩ := mem_filterSub hc
      obtain ⟨x, hxc, hxF⟩ := hcs c hccs F hF
      exact hxF (hin x (sub_of_beq hci hxc))
    · -- the packing bound
      set ins := filterSub (Nat.lor inM und) cs
      have hins : ∀ c ∈ ins, IsCycleMask G c ∧
          Nat.beq (Nat.land c (Nat.lor inM und)) c = true := fun c hc =>
        ⟨hcs c (mem_filterSub hc).1, (mem_filterSub hc).2⟩
      have hL : ∀ c ∈ filterP (fun c => single (Nat.land c und)) ins ++
          filterP (fun c => pair (Nat.land c und)) ins ++ ins,
          IsCycleMask G c ∧ Nat.beq (Nat.land c (Nat.lor inM und)) c = true := by
        intro c hc
        simp only [List.mem_append] at hc
        rcases hc with (hc | hc) | hc
        · exact hins c (mem_filterP hc)
        · exact hins c (mem_filterP hc)
        · exact hins c hc
      have hp := pack_le G F hF inM und hin _ 0 0 hL
      have hb' := Nat.le_of_ble_eq_true hb
      have hA : (univ.filter fun i : Fin n =>
          (Nat.lor inM und).testBit i = true ∧ (0 : ℕ).testBit i = false) =
          univ.filter fun i : Fin n => (Nat.lor inM und).testBit i = true := by
        ext i; simp
      rw [hA] at hp
      have hFsub : F ⊆ univ.filter fun i : Fin n => (Nat.lor inM und).testBit i = true := by
        intro i hi
        simp only [mem_filter, mem_univ, true_and, tb_lor, Bool.or_eq_true]
        exact hsub i hi
      have hcard := card_sdiff_add_card_eq_card hFsub
      rw [← popc_eq] at hcard
      change popc n (Nat.lor inM und) ≤ D + pack und _ 0 0 at hb'
      omega
    · -- branching
      split at h
      · exact absurd h (by simp)
      · rename_i c _
        rw [Bool.and_eq_true] at h
        set v := pickV n (Nat.lor inM und) (Nat.land c und) adj 0 0 0
        have hins : ∀ c ∈ filterSub (Nat.lor inM und) cs, IsCycleMask G c :=
          fun c hc => hcs c (mem_filterSub hc).1
        by_cases hv : ∃ i ∈ F, i.val = v
        · obtain ⟨j, hjF, hjv⟩ := hv
          refine ih _ _ _ hins h.1 F hF (fun i hi => ?_) (fun i hi => ?_)
          · rw [tb_lor, tb_bit, Bool.or_eq_true, decide_eq_true_eq] at hi
            rcases hi with hi | hi
            · exact hin i hi
            · rw [show i = j from Fin.ext (hi.symm.trans hjv.symm)]; exact hjF
          · rw [tb_lor, tb_xor, tb_bit, Bool.or_eq_true]
            by_cases hij : v = i.val
            · left; simp [hij]
            · rcases hsub i hi with h' | h'
              · left; simp [h']
              · right; simp [h', hij]
        · push Not at hv
          refine ih _ _ _ hins h.2 F hF hin (fun i hi => ?_)
          rw [tb_xor, tb_bit]
          have hij : ¬ v = i.val := fun e => hv i hi e.symm
          rcases hsub i hi with h' | h'
          · left; exact h'
          · right; simp [h', hij]

/-- The root of the search: every induced forest has at most `D` vertices. -/
theorem acyclic_card_le (G : SimpleGraph (Fin n)) (front : List (ℕ × ℕ)) (D : ℕ)
    (adj : List ℕ) (hfront : ∀ p ∈ front, Good G D p.1 p.2) (fuel : ℕ) (cs : List ℕ)
    (hcs : ∀ c ∈ cs, IsCycleMask G c) (h : chkG front n D adj fuel cs 0 (2 ^ n - 1) = true)
    (F : Finset (Fin n)) (hF : IsAcyclicSet G F) : F.card ≤ D :=
  chkG_sound G front D adj hfront fuel cs 0 (2 ^ n - 1) hcs h F hF (by simp)
    (fun i _ => Or.inr (by simp [Nat.testBit_two_pow_sub_one, i.2]))

end GwFvs
