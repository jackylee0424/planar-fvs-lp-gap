import GwBip.Main

/-!
Negative controls: each certificate check *rejects* a corrupted certificate, so the checks are
not vacuous. Run after a build, from `bip/lean/`:
`lake env lean --tstack=4000000 dev/NegControls.lean`.
Parameters chosen with `gen/negctl.py` (a Python mirror of `run`) and checked there first.
-/

open GwBip GwBip.W

set_option maxHeartbeats 0
set_option maxRecDepth 100000

/-- A dummy step, for `List.getD`. -/
def dflt : Step := ⟨0, [], [], 0⟩

/-! ### The bound `B(w) ≤ 2155` -/

-- threshold 2154: the final sum (2155) exceeds it
example : run wts edges 2154 [] cert = false := by decide +kernel
-- and "every OCT has weight ≥ 45" is false (the OCT `T44` has weight 44)
example : ¬ ∀ T, IsOCT G T → 45 ≤ ∑ v ∈ T, wN v := fun h => by
  have := h _ T44_oct; rw [T44_weight] at this; omega

-- one table entry lowered by 1: entry 0 (2155 → 2154) of step 86 (vertex 22) fails
example : run wts edges 2155 []
    (cert.set 86 { cert.getD 86 dflt with tab := (cert.getD 86 dflt).tab - 1 }) = false := by
  decide +kernel

-- one constraint dropped: the first neighbour of step 0 (vertex 43); its table is then too low
example : run wts edges 2155 []
    (cert.set 0 { cert.getD 0 dflt with nb := (cert.getD 0 dflt).nb.tail }) = false := by
  decide +kernel

-- a claimed neighbour that is not one: vertex 43 is not adjacent to 0
example : run wts edges 2155 []
    (cert.set 0 { cert.getD 0 dflt with nb := 0 :: (cert.getD 0 dflt).nb }) = false := by
  decide +kernel

-- the weight of vertex 1 raised from 1 to 2: the certificate no longer covers it
example : run (wts.set 1 2) edges 2155 [] cert = false := by decide +kernel

-- the order must be a permutation: dropping the last step leaves a nonempty scope
example : run wts edges 2155 [] cert.dropLast = false := by decide +kernel

/-! ### The LP point -/

-- `x_0 = 0` instead of `1/3`: the triangle `0 1 2` then has `x`-weight 2/3, and the
-- potentials no longer pass
example : allPot (lightL.set 0 0) edges 0 potT = false := by decide +kernel
-- the uniform potential 0 fails (π(s, 1) ≥ 3 is not met)
example : potOk lightL edges 0 0 = false := by decide +kernel

/-! ### The OCT of weight 44 -/

-- vertex 1 recoloured (1 → 2): an edge inside the bipartite part becomes monochromatic
example : validB (fun i => (colL.set 1 2).getD i 0) edges = false := by decide +kernel

/-! ### The drawing and the edge list -/

-- vertices 0 and 87 swapped, or 0 and 1 swapped: separation fails
example : sepB ((posList.set 0 (getQ posList 87)).set 87 (getQ posList 0)) edges edges = false := by
  decide +kernel
example : sepB ((posList.set 0 (getQ posList 1)).set 1 (getQ posList 0)) edges edges = false := by
  decide +kernel
-- vertex 2 moved to (513, 22), the midpoint of edge (0, 1): general position fails
example : genB (posList.set 2 (513, 22)) 88 edges = false := by decide +kernel
-- two vertices at the same point
example : injB (posList.set 1 (getQ posList 0)) 88 = false := by decide +kernel
-- a repeated edge (in reverse order), a loop, an out-of-range vertex
example : simpleB 88 (edges ++ [(1, 0)]) = false := by decide +kernel
example : simpleB 88 (edges ++ [(5, 5)]) = false := by decide +kernel
example : simpleB 88 (edges ++ [(5, 88)]) = false := by decide +kernel

/-! ### The definitions are not vacuous on `G` -/

-- `G` has an odd cycle, so `∅` is not an OCT and `x ≡ 0` is not LP-feasible
example : ¬ IsOCT G ∅ := fun h => by
  obtain ⟨u, c, hc, hco⟩ := exists_odd_cycle_G
  obtain ⟨v, -, hv⟩ := h u c hc hco
  simp at hv
example : ¬ IsOddCycleLPFeasible G (fun _ => (0 : ℝ)) := fun h => by
  obtain ⟨u, c, hc, hco⟩ := exists_odd_cycle_G
  have := h.2 u c hc hco
  simp only [Finset.sum_const_zero] at this
  linarith
