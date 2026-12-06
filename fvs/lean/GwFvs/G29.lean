import GwFvs.CheckSound
import GwFvs.Planar
import GwFvs.G29Data

/-!
# The graph `G29`: planarity and the cycle certificate

`G29` is the 29-vertex, 80-edge planar graph of Cames van Batenburg, Goedgebeur and Jooken
(arXiv:2608.23260, `G_29`; House of Graphs 57246), whose largest induced forest has 14
vertices. The edge list (`GwFvs/G29Data.lean`) is copied verbatim from
`witness/G29.json` (sha256 in that file's header).
-/

namespace GwFvs.G29

open Finset

/-- The simple graph on `Fin n` whose edges are the pairs in `edges` (in either order). -/
def graphOf {n : ℕ} (edges : List (Fin n × Fin n)) : SimpleGraph (Fin n) where
  Adj u v := u ≠ v ∧ ((u, v) ∈ edges ∨ (v, u) ∈ edges)
  symm := fun _ _ ⟨h1, h2⟩ => ⟨h1.symm, h2.symm⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance {n : ℕ} (edges : List (Fin n × Fin n)) : DecidableRel (graphOf edges).Adj :=
  fun u v => inferInstanceAs (Decidable (u ≠ v ∧ ((u, v) ∈ edges ∨ (v, u) ∈ edges)))

/-- The graph `G29`. -/
def G : SimpleGraph (Fin 29) := graphOf edges

instance : DecidableRel G.Adj := inferInstanceAs (DecidableRel (graphOf edges).Adj)

/-- No loops or repeated edges in the list, so `G29` has exactly 80 edges. -/
theorem edges_simple : edges.Nodup ∧ ∀ e ∈ edges, e.1 ≠ e.2 ∧ (e.2, e.1) ∉ edges := by
  decide +kernel

theorem card_edges : G.edgeFinset.card = 80 := by decide +kernel

/-! ### Planarity -/

/-- The integer drawing. -/
def pos (i : Fin 29) : ℤ × ℤ := posList.getD i.val (0, 0)

theorem pos_inj : Function.Injective pos := by
  intro a b h; revert a b h; decide +kernel

theorem pos_gen : ∀ e ∈ edges, ∀ w, w ≠ e.1 → w ≠ e.2 →
    orientZ (pos e.1) (pos e.2) (pos w) ≠ 0 := by
  decide +kernel

theorem pos_sep : ∀ e ∈ edges, ∀ f ∈ edges, e.1 ≠ f.1 → e.1 ≠ f.2 → e.2 ≠ f.1 → e.2 ≠ f.2 →
    SepZ (pos e.1) (pos e.2) (pos f.1) (pos f.2) := by
  decide +kernel

theorem planar : IsPlanar G :=
  ⟨_, isPlaneDrawing_of_edges G pos edges (fun _ _ h => h.2) pos_inj pos_gen pos_sep⟩

/-! ### The cycle certificate -/

theorem cycles_ok : cycles.all (cycOk G) = true := by decide +kernel

theorem masks_eq : cycleMasks = cycles.map maskOf := by decide +kernel

theorem masks_ok : ∀ c ∈ cycleMasks, IsCycleMask G c := by
  rw [masks_eq]
  intro c hc
  obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hc
  exact isCycleMask_of_cycOk G (List.all_eq_true.1 cycles_ok l hl)

/-- A subtree checked on its own is `Good`. -/
theorem good {fuel a b : ℕ} (h : chkG [] 29 14 adjMasks fuel cycleMasks a b = true) :
    Good G 14 a b :=
  chkG_sound G [] 14 adjMasks (by simp) fuel cycleMasks a b masks_ok h

end GwFvs.G29
