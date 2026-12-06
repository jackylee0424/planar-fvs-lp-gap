import GwFvs.Main

/-!
Negative controls: each certificate check *rejects* a corrupted certificate, so the checks are
not vacuous. Run after `lake build`, from `lean/`:
`lake env lean --tstack=4000000 dev/NegControls.lean`.
Parameters chosen with `gen/negctl.py`.
-/

open GwFvs GwFvs.G29

set_option maxHeartbeats 0
set_option maxRecDepth 100000

-- threshold 16 (forests of at most 13 vertices): the search fails (after 42 nodes)
example : chkG [] 29 13 adjMasks 30 cycleMasks 0 (2 ^ 29 - 1) = false := by decide +kernel
-- and the statement "every FVS has at least 16 vertices" is false (an FVS of 15 exists)
example : ¬ ∀ T, IsFVS G T → 16 ≤ T.card := fun h => by
  have := h _ fvs15.1; rw [fvs15.2] at this; omega

-- a dropped cycle certificate: without the triangle [1, 2, 3] (index 5) the subtree of
-- `chunk_0` fails (after 363 nodes)
example : chkG [] 29 14 adjMasks 23 (cycleMasks.eraseIdx 5) 4198433 532662174 = false := by
  decide +kernel
-- ... while the full list succeeds there
example : chkG [] 29 14 adjMasks 23 cycleMasks 4198433 532662174 = true := chunk_0

-- corrupted drawings: vertices 0 and 28 swapped, or 0 and 1 swapped: separation fails
example : ¬ (∀ e ∈ edges, ∀ f ∈ edges, e.1 ≠ f.1 → e.1 ≠ f.2 → e.2 ≠ f.1 → e.2 ≠ f.2 →
    let p := fun i => pos (Equiv.swap (0 : Fin 29) 28 i)
    SepZ (p e.1) (p e.2) (p f.1) (p f.2)) := by decide +kernel
example : ¬ (∀ e ∈ edges, ∀ f ∈ edges, e.1 ≠ f.1 → e.1 ≠ f.2 → e.2 ≠ f.1 → e.2 ≠ f.2 →
    let p := fun i => pos (Equiv.swap (0 : Fin 29) 1 i)
    SepZ (p e.1) (p e.2) (p f.1) (p f.2)) := by decide +kernel
-- vertex 2 moved to (123, 75), the midpoint of edge (0, 5): general position fails
example : ¬ (∀ e ∈ edges, ∀ w, w ≠ e.1 → w ≠ e.2 →
    let p := fun i => if i = (2 : Fin 29) then ((123, 75) : ℤ × ℤ) else pos i
    orientZ (p e.1) (p e.2) (p w) ≠ 0) := by decide +kernel

-- bad cycles: a non-cycle, a repeated vertex, a 2-cycle
example : cycOk G [1, 2, 3, 4] = false := by decide +kernel
example : cycOk G [1, 2, 1, 2] = false := by decide +kernel
example : cycOk G [1, 2] = false := by decide +kernel
-- a wrong mask list
example : cycleMasks ≠ (cycles.map maskOf).set 0 7 := by decide +kernel

-- the forest certificate rejects a cycle, and the forest plus one more vertex
example : ¬ ForestCert G [1, 2, 3] := by decide +kernel
example : ¬ ForestCert G (forestList ++ [0]) := by decide +kernel
