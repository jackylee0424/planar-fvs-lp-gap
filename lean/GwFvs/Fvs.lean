import GwFvs.Statement

/-!
# Feedback vertex sets versus induced forests; the uniform LP point

* `isFVS_iff_isAcyclic`: `T` meets every cycle iff `G.induce (univ \ T)` is acyclic.
* `three_le_card_support`: a cycle has at least 3 distinct vertices.
* `isCycleLPFeasible_const`: `x ≡ 1/3` is feasible for the cycle LP (in any ordered field).
-/

namespace GwFvs

open Finset

variable {V : Type*}

/-- `F` induces a forest. -/
def IsAcyclicSet (G : SimpleGraph V) (F : Finset V) : Prop :=
  (G.induce (F : Set V)).IsAcyclic

/-- **FVS = complement of an induced forest.** -/
theorem isFVS_iff_isAcyclic [Fintype V] [DecidableEq V] (G : SimpleGraph V) (T : Finset V) :
    IsFVS G T ↔ IsAcyclicSet G (univ \ T) := by
  set S : Set V := ((univ \ T : Finset V) : Set V)
  have hinj : Function.Injective (SimpleGraph.Embedding.induce (G := G) S).toHom :=
    (SimpleGraph.Embedding.induce (G := G) S).injective
  constructor
  · intro h u c hc
    have hc' : (c.map (SimpleGraph.Embedding.induce S).toHom).IsCycle :=
      (SimpleGraph.Walk.map_isCycle_iff_of_injective hinj).2 hc
    obtain ⟨v, hv, hvT⟩ := h _ _ hc'
    rw [SimpleGraph.Walk.support_map, List.mem_map] at hv
    obtain ⟨w, -, rfl⟩ := hv
    have := w.2
    simp only [S, coe_sdiff, coe_univ, Set.mem_diff, Set.mem_univ, mem_coe, true_and] at this
    exact this hvT
  · intro h u c hc
    by_contra hne
    push Not at hne
    have hw : ∀ x ∈ c.support, x ∈ S := fun x hx => by
      simp only [S, coe_sdiff, coe_univ, Set.mem_diff, Set.mem_univ, mem_coe, true_and]
      exact hne x hx
    have hc' : (c.induce S hw).IsCycle := by
      rw [← SimpleGraph.Walk.map_isCycle_iff_of_injective hinj, SimpleGraph.Walk.map_induce]
      exact hc
    exact h _ hc'

/-- A cycle has at least three distinct vertices. -/
theorem three_le_card_support [DecidableEq V] {G : SimpleGraph V} {u : V} {c : G.Walk u u}
    (hc : c.IsCycle) : 3 ≤ c.support.toFinset.card := by
  have h1 : c.support.tail.toFinset.card = c.length := by
    rw [List.toFinset_card_of_nodup hc.support_nodup, List.length_tail,
      SimpleGraph.Walk.length_support]
    rfl
  have h2 : c.support.tail.toFinset ⊆ c.support.toFinset := fun x hx => by
    rw [List.mem_toFinset] at hx ⊢
    exact List.mem_of_mem_tail hx
  have := card_le_card h2
  have := hc.three_le_length
  omega

/-- `x ≡ 1/3` is a feasible point of the cycle LP. -/
theorem isCycleLPFeasible_const {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    [DecidableEq V] (G : SimpleGraph V) :
    IsCycleLPFeasible G (fun _ : V => (1 / 3 : R)) := by
  refine ⟨fun _ => by positivity, fun u c hc => ?_⟩
  rw [sum_const, nsmul_eq_mul]
  have h3 : (3 : R) ≤ (c.support.toFinset.card : R) := by
    exact_mod_cast three_le_card_support hc
  calc (1 : R) = 3 * (1 / 3) := by norm_num
    _ ≤ (c.support.toFinset.card : R) * (1 / 3) := by gcongr

end GwFvs
