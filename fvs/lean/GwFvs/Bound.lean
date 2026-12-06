import GwFvs.FrontGood
import GwFvs.Fvs

/-!
# `G29`: every FVS has at least 15 vertices, and one has exactly 15

* `acyclic_card_le`: every induced forest of `G29` has at most 14 vertices (the kernel-checked
  branch and bound: `top_ok` above the cut, `front_good` below it).
* `fvs_card_ge`: hence every feedback vertex set has at least 15 vertices.
* `forest14`, `fvs15`: an induced forest with 14 vertices, so an FVS with 15 (`τ(G29) = 15`).
  Acyclicity is shown by an ordering certificate (`ForestCert`, copied from
  `lean/Bkkp/Forest.lean` of
  the fractional-arboricity repository (github.com/jackylee0424/fractional-arboricity)).
-/

namespace GwFvs

open Finset

variable {V : Type*} [DecidableEq V]

/-- Every vertex of `l` has at most one `G`-neighbour later in `l`. -/
def ForestCert (G : SimpleGraph V) (l : List V) : Prop :=
  ∀ u ∈ l, ∀ a ∈ l, ∀ b ∈ l, G.Adj u a → G.Adj u b →
    l.idxOf u < l.idxOf a → l.idxOf u < l.idxOf b → a = b

instance [DecidableRel (G : SimpleGraph V).Adj] (l : List V) : Decidable (ForestCert G l) := by
  unfold ForestCert; infer_instance

theorem isAcyclic_of_forestCert {G : SimpleGraph V} {l : List V} (h : ForestCert G l) :
    IsAcyclicSet G l.toFinset := by
  intro v c hc
  set S : Set V := ((l.toFinset : Finset V) : Set V)
  have memS : ∀ x : S, x.val ∈ l := fun x => by simpa [S] using x.2
  let r : S → ℕ := fun x => l.idxOf x.val
  have hr : Function.Injective r := fun x y hxy =>
    Subtype.ext ((List.idxOf_inj (memS x)).1 hxy)
  -- the vertex of the cycle with the smallest index
  obtain ⟨u, hu, hmin⟩ := c.support.toFinset.exists_min_image r ⟨_, List.mem_toFinset.2 c.start_mem_support⟩
  rw [List.mem_toFinset] at hu
  have hc' := hc.rotate hu
  set c' := c.rotate u hu
  have hnil : ¬ c'.Nil := hc'.not_nil
  have hsub : ∀ x ∈ c'.support, x ∈ c.support := by
    intro x hx
    rw [SimpleGraph.Walk.support_eq_cons] at hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact hu
    · exact List.mem_of_mem_tail ((SimpleGraph.Walk.support_rotate c u hu).mem_iff.1 hx)
  have ha := c'.adj_snd hnil
  have hb := c'.adj_penultimate hnil
  have hamem : c'.snd ∈ c.support := hsub _ (c'.getVert_mem_support _)
  have hbmem : c'.penultimate ∈ c.support := hsub _ (c'.getVert_mem_support _)
  have hlt : ∀ x ∈ c.support, x ≠ u → r u < r x := fun x hx hne =>
    lt_of_le_of_ne (hmin x (by simpa using hx)) (fun e => hne (hr e).symm)
  have := h u.val (memS u) _ (memS c'.snd) _ (memS c'.penultimate) ha hb.symm
    (hlt _ hamem ha.ne.symm) (hlt _ hbmem hb.ne)
  exact hc'.snd_ne_penultimate (Subtype.ext this)

end GwFvs

namespace GwFvs.G29

open Finset

theorem acyclic_card_le (F : Finset (Fin 29)) (hF : IsAcyclicSet G F) : F.card ≤ 14 :=
  GwFvs.acyclic_card_le G front 14 adjMasks front_good 30 cycleMasks masks_ok top_ok F hF

theorem fvs_card_ge (T : Finset (Fin 29)) (hT : IsFVS G T) : 15 ≤ T.card := by
  have h := acyclic_card_le _ ((isFVS_iff_isAcyclic G T).1 hT)
  rw [card_sdiff_of_subset (subset_univ T), card_univ, Fintype.card_fin] at h
  have := card_le_univ T
  rw [Fintype.card_fin] at this
  omega

/-- An induced forest with 14 vertices, listed so that every vertex has at most one neighbour
later in the list (from `gen/find_forest.py`). -/
def forestList : List (Fin 29) := [6, 11, 18, 9, 1, 2, 8, 19, 22, 26, 23, 25, 15, 27]

theorem forest14 : IsAcyclicSet G forestList.toFinset ∧ forestList.toFinset.card = 14 :=
  ⟨isAcyclic_of_forestCert (by decide +kernel), by decide +kernel⟩

/-- The FVS of size 15: the complement of `forestList`. -/
theorem fvs15 : IsFVS G (univ \ forestList.toFinset) ∧ (univ \ forestList.toFinset).card = 15 := by
  refine ⟨(isFVS_iff_isAcyclic G _).2 ?_, by decide +kernel⟩
  rw [sdiff_sdiff_right_self, inf_eq_inter, univ_inter]
  exact forest14.1

/-- `τ(G29) = 15`: some FVS has 15 vertices and none has fewer. -/
theorem tau_eq : (∃ T, IsFVS G T ∧ T.card = 15) ∧ ∀ T, IsFVS G T → 15 ≤ T.card :=
  ⟨⟨_, fvs15⟩, fvs_card_ge⟩

end GwFvs.G29
