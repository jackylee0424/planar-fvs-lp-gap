import GwBip.Statement

/-!
# Odd closed walks, odd cycles and 2-colourability

* `exists_odd_cycle`: every closed walk of odd length contains (on its vertices) a cycle of odd
  length. By strong induction on the length: if the walk `u → v ⇝ u` has a path as its tail, it
  is a cycle (the closing edge cannot be on the path unless the walk has length 2); otherwise a
  repeated vertex splits it into two shorter closed walks, one of which has odd length.
* `isOCT_iff_colorable`: `T` meets every odd cycle iff `G.induce (univ \ T)` is 2-colourable
  (Mathlib's `two_colorable_iff_forall_loop_even` plus the above).
* `isOddCycleLPFeasible_const`: `x ≡ 1/3` is feasible (a cycle has ≥ 3 vertices).
* `sum_toFinset_support`: on a cycle, summing over the vertex set is summing over
  `support.tail` (each vertex once).
-/

namespace GwBip

open Finset SimpleGraph

variable {V : Type*}

/-- **An odd closed walk contains an odd cycle.** -/
theorem exists_odd_cycle {G : SimpleGraph V} [DecidableEq V] :
    ∀ (n : ℕ) {u : V} (w : G.Walk u u), w.length = n → Odd n →
      ∃ (x : V) (c : G.Walk x x), c.IsCycle ∧ Odd c.length ∧ ∀ y ∈ c.support, y ∈ w.support := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro u w hn hodd
  cases w with
  | nil => simp only [Walk.length_nil] at hn; subst hn; exact absurd hodd (by decide)
  | @cons _ v _ h p =>
    by_cases hp : p.IsPath
    · cases p with
      | nil => exact absurd h G.irrefl
      | @cons _ v' _ h' q =>
        by_cases hv' : v' = u
        · subst hv'
          have hq : q.IsPath := ((Walk.cons_isPath_iff _ _).1 hp).1
          have : q = Walk.nil := (Walk.isPath_iff_eq_nil q).1 hq
          subst this
          simp only [Walk.length_cons, Walk.length_nil] at hn
          subst hn
          exact absurd hodd (by decide)
        · refine ⟨u, Walk.cons h (Walk.cons h' q), ?_, hn ▸ hodd, fun y hy => hy⟩
          rw [Walk.cons_isCycle_iff]
          refine ⟨hp, fun he => ?_⟩
          rw [Walk.edges_cons, List.mem_cons] at he
          rcases he with he | he
          · rw [Sym2.eq_iff] at he
            rcases he with ⟨h1, -⟩ | ⟨h1, -⟩
            · exact h.ne h1
            · exact hv' h1.symm
          · have : v ∈ q.support := q.snd_mem_support_of_mem_edges he
            exact ((Walk.cons_isPath_iff _ _).1 hp).2 this
    · -- a repeated vertex `x` on `p`: split off a closed walk at `x`
      rw [Walk.isPath_def, List.nodup_iff_count_le_one] at hp
      push Not at hp
      obtain ⟨x, hx⟩ := hp
      have hxs : x ∈ p.support := List.count_pos_iff.1 (by omega)
      have hc1 := p.count_support_takeUntil_eq_one hxs
      have hcount : p.support.count x = (p.takeUntil x hxs).support.count x +
          (p.dropUntil x hxs).support.tail.count x := by
        conv_lhs => rw [← p.take_spec hxs]
        rw [Walk.support_append, List.count_append]
      have hx2 : x ∈ (p.dropUntil x hxs).support.tail := List.count_pos_iff.1 (by omega)
      have hsub2 : ∀ z ∈ (p.dropUntil x hxs).support, z ∈ p.support := fun z hz =>
        p.support_dropUntil_subset hxs hz
      have hsub1 : ∀ z ∈ (p.takeUntil x hxs).support, z ∈ p.support := fun z hz =>
        p.support_takeUntil_subset hxs hz
      have hlen : p.length = (p.takeUntil x hxs).length + (p.dropUntil x hxs).length := by
        conv_lhs => rw [← p.take_spec hxs]
        rw [Walk.length_append]
      generalize p.takeUntil x hxs = p1 at hsub1 hlen
      generalize p.dropUntil x hxs = p2 at hx2 hsub2 hlen
      cases p2 with
      | nil => simp at hx2
      | @cons _ y _ h2 q2 =>
        simp only [Walk.support_cons, List.tail_cons] at hx2
        have hsub3 : ∀ z ∈ (q2.takeUntil x hx2).support, z ∈ q2.support := fun z hz =>
          q2.support_takeUntil_subset hx2 hz
        have hsub4 : ∀ z ∈ (q2.dropUntil x hx2).support, z ∈ q2.support := fun z hz =>
          q2.support_dropUntil_subset hx2 hz
        have hlen2 : q2.length = (q2.takeUntil x hx2).length + (q2.dropUntil x hx2).length := by
          conv_lhs => rw [← q2.take_spec hx2]
          rw [Walk.length_append]
        generalize q2.takeUntil x hx2 = q3 at hsub3 hlen2
        generalize q2.dropUntil x hx2 = q4 at hsub4 hlen2
        let L : G.Walk x x := Walk.cons h2 q3
        let R : G.Walk u u := Walk.cons h (p1.append q4)
        have hL : L.length = q3.length + 1 := by simp [L]
        have hR : R.length = p1.length + q4.length + 1 := by simp [R, Walk.length_append]
        have hwl : (Walk.cons h p).length = p.length + 1 := by simp
        simp only [Walk.length_cons] at hlen
        have hsum : n = L.length + R.length := by rw [← hn, hwl, hlen, hL, hR, hlen2]; ring
        have hLsub : ∀ z ∈ L.support, z ∈ (Walk.cons h p).support := by
          intro z hz
          simp only [L, Walk.support_cons, List.mem_cons] at hz
          rcases hz with rfl | hz
          · exact List.mem_cons_of_mem _ hxs
          · exact List.mem_cons_of_mem _
              (hsub2 z (by simp only [Walk.support_cons]; exact List.mem_cons_of_mem _ (hsub3 z hz)))
        have hRsub : ∀ z ∈ R.support, z ∈ (Walk.cons h p).support := by
          intro z hz
          simp only [R, Walk.support_cons, List.mem_cons, Walk.mem_support_append_iff] at hz
          rcases hz with rfl | hz | hz
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (hsub1 z hz)
          · exact List.mem_cons_of_mem _
              (hsub2 z (by simp only [Walk.support_cons]; exact List.mem_cons_of_mem _ (hsub4 z hz)))
        rcases Nat.even_or_odd L.length with hLe | hLo
        · have hRo : Odd R.length := by
            rw [hsum] at hodd; exact (Nat.odd_add'.1 hodd).2 hLe
          obtain ⟨z, c, hc, hco, hcs⟩ := ih R.length (by omega) R rfl hRo
          exact ⟨z, c, hc, hco, fun y hy => hRsub y (hcs y hy)⟩
        · obtain ⟨z, c, hc, hco, hcs⟩ := ih L.length (by omega) L rfl hLo
          exact ⟨z, c, hc, hco, fun y hy => hLsub y (hcs y hy)⟩

/-- **OCT = complement of an induced bipartite subgraph.** -/
theorem isOCT_iff_colorable [Fintype V] [DecidableEq V] (G : SimpleGraph V) (T : Finset V) :
    IsOCT G T ↔ (G.induce ((univ \ T : Finset V) : Set V)).Colorable 2 := by
  set S : Set V := ((univ \ T : Finset V) : Set V)
  have hmemS : ∀ y, y ∈ S ↔ y ∉ T := fun y => by simp [S]
  rw [two_colorable_iff_forall_loop_even]
  constructor
  · intro h x w
    by_contra hev
    rw [Nat.not_even_iff_odd] at hev
    let w' := w.map (Embedding.induce (G := G) S).toHom
    have hl : w'.length = w.length := Walk.length_map _ _
    obtain ⟨z, c, hc, hco, hcs⟩ := exists_odd_cycle w'.length w' rfl (hl ▸ hev)
    obtain ⟨v, hv, hvT⟩ := h z c hc hco
    have := hcs v hv
    rw [Walk.support_map, List.mem_map] at this
    obtain ⟨y, -, rfl⟩ := this
    exact (hmemS _).1 y.2 hvT
  · intro h u c hc hco
    by_contra hne
    push Not at hne
    have hw : ∀ y ∈ c.support, y ∈ S := fun y hy => (hmemS y).2 (hne y hy)
    have hinj : Function.Injective (Embedding.induce (G := G) S).toHom :=
      (Embedding.induce (G := G) S).injective
    have e := h _ (c.induce S hw)
    have hl : (c.induce S hw).length = c.length := by
      rw [← Walk.length_map (Embedding.induce (G := G) S).toHom, Walk.map_induce]
      rfl
    rw [hl] at e
    exact (Nat.not_even_iff_odd.2 hco) e

/-- A cycle has at least three distinct vertices (from `GwFvs/Fvs.lean`). -/
theorem three_le_card_support [DecidableEq V] {G : SimpleGraph V} {u : V} {c : G.Walk u u}
    (hc : c.IsCycle) : 3 ≤ c.support.toFinset.card := by
  have h1 : c.support.tail.toFinset.card = c.length := by
    rw [List.toFinset_card_of_nodup hc.support_nodup, List.length_tail, Walk.length_support]
    rfl
  have h2 : c.support.tail.toFinset ⊆ c.support.toFinset := fun x hx => by
    rw [List.mem_toFinset] at hx ⊢
    exact List.mem_of_mem_tail hx
  have := card_le_card h2
  have := hc.three_le_length
  omega

/-- `x ≡ 1/3` is a feasible point of the odd-cycle LP (in any ordered field). -/
theorem isOddCycleLPFeasible_const {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    [DecidableEq V] (G : SimpleGraph V) :
    IsOddCycleLPFeasible G (fun _ : V => (1 / 3 : R)) := by
  refine ⟨fun _ => by positivity, fun u c hc _ => ?_⟩
  rw [sum_const, nsmul_eq_mul]
  have h3 : (3 : R) ≤ (c.support.toFinset.card : R) := by
    exact_mod_cast three_le_card_support hc
  calc (1 : R) = 3 * (1 / 3) := by norm_num
    _ ≤ (c.support.toFinset.card : R) * (1 / 3) := by gcongr

/-- On a cycle, the sum over the vertex set is the sum over `support.tail`. -/
theorem sum_toFinset_support {M : Type*} [AddCommMonoid M] [DecidableEq V] {G : SimpleGraph V}
    {u : V} {c : G.Walk u u} (hc : c.IsCycle) (f : V → M) :
    ∑ v ∈ c.support.toFinset, f v = (c.support.tail.map f).sum := by
  have hne : ¬ c.Nil := hc.not_nil
  have hu : u ∈ c.support.tail := c.end_mem_tail_support hne
  have : c.support.toFinset = c.support.tail.toFinset := by
    conv_lhs => rw [Walk.support_eq_cons]
    rw [List.toFinset_cons, Finset.insert_eq_of_mem (List.mem_toFinset.2 hu)]
  rw [this, List.sum_toFinset _ hc.support_nodup]

end GwBip
