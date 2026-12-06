import GwBip.Data

/-!
# The kernel checks of the certificates (core Lean only)

Each theorem is a `decide +kernel` evaluation of a Boolean checker from `GwBip/Elim.lean` on the
data of `GwBip/Data.lean`. Soundness of the checkers is proved in `GwBip/ElimSound.lean`,
`GwBip/Pot.lean` and `GwBip/PlanarB.lean`; the results are assembled in `GwBip/Witness.lean`.
-/

namespace GwBip.W

/-- The edge list is simple: endpoints `< 88`, no loops, no pair listed twice (either order). -/
theorem simple_ok : simpleB 88 edges = true := by decide +kernel

theorem edges_length : Nat.beq edges.length 210 = true := by decide +kernel

/-! ### The drawing -/

theorem inj_ok : injB posList 88 = true := by decide +kernel

theorem gen_ok : genB posList 88 edges = true := by decide +kernel

theorem sep_ok : sepB posList edges edges = true := by decide +kernel

/-! ### The LP point -/

theorem pot_ok : allPot lightL edges 0 potT = true := by decide +kernel

theorem potT_length : Nat.beq potT.length 88 = true := by decide +kernel

theorem light01 : allLt (fun i => Nat.ble (lightL.getD i 0) 1) 88 = true := by decide +kernel

theorem light_count : sumLt (fun i => lightL.getD i 0) 88 = 64 := by decide +kernel

/-! ### The weights -/

theorem total_ok : sumLt (fun i => wts.getD i 0) 88 = 2199 := by decide +kernel

theorem weight_light_ok : sumLt (fun i => Nat.mul (wts.getD i 0) (lightL.getD i 0)) 88 = 87 := by
  decide +kernel

theorem weights_pos_ok : allLt (fun i => Nat.ble 1 (wts.getD i 0)) 88 = true := by decide +kernel

/-! ### `B(w) ≤ 2155` -/

/-- The variable-elimination certificate passes. -/
theorem cert_ok : run wts edges 2155 [] cert = true := by decide +kernel

/-- The elimination order is a permutation of `0, …, 87`. -/
theorem order_ok : nodupN (cert.map Step.v) = true ∧
    allLt (fun i => memN i (cert.map Step.v)) 88 = true ∧
    subN (cert.map Step.v) (List.range 88) = true := by decide +kernel

/-! ### An OCT of weight 44 -/

/-- The assignment `colL` is valid (no edge with both ends in the same colour). -/
theorem col_ok : validB (fun i => colL.getD i 0) edges = true := by decide +kernel

theorem col_lt : allLt (fun i => Nat.blt (colL.getD i 0) 3) 88 = true := by decide +kernel

theorem T44_ok : sumLt (fun i => if Nat.beq (colL.getD i 0) 0 then wts.getD i 0 else 0) 88 = 44 := by
  decide +kernel

/-- A triangle `0 1 2`. -/
theorem tri_ok : memP 0 1 edges = true ∧ memP 1 2 edges = true ∧ memP 0 2 edges = true := by
  decide +kernel

end GwBip.W
