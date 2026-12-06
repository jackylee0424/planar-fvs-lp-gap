import GwBip.OddCycle
import GwBip.ElimSound

/-!
# Double-cover potentials bound the light-vertex count of odd closed walks

`potOk_sound`: let `idx : V → ℕ` number the vertices and `ℓ v = L[idx v]`. If the packed
potential `T` passes `potOk L E (idx s) T` (`π(s,0) = 0`, `π(s,1) ≥ 3`, and
`π(q, 1-b) ≤ π(p, b) + ℓ(q)` along every edge in both directions), then every closed walk of odd
length at `s` has `Σ_{y ∈ support.tail} ℓ y ≥ 3`. (`π(v, b)` is a lower bound on the `ℓ`-count of
walks from `s` to `v` of parity `b`, by induction along the walk.)
-/

namespace GwBip

open SimpleGraph

variable {V : Type*}

theorem edgesOk_sound (L : List Nat) (T : Nat) : ∀ E : List (Nat × Nat), edgesOk L T E = true →
    ∀ e ∈ E, pget T e.2 1 ≤ pget T e.1 0 + L.getD e.2 0 ∧
      pget T e.2 0 ≤ pget T e.1 1 + L.getD e.2 0 ∧
      pget T e.1 1 ≤ pget T e.2 0 + L.getD e.1 0 ∧
      pget T e.1 0 ≤ pget T e.2 1 + L.getD e.1 0
  | [], _ => by simp
  | e :: es, h => by
    simp only [edgesOk, Bool.and_eq_true, Nat.ble_eq, Nat.add_eq] at h
    intro f hf
    rcases List.mem_cons.1 hf with rfl | hf
    · exact ⟨h.1.1.1.1, h.1.1.1.2, h.1.1.2, h.1.2⟩
    · exact edgesOk_sound L T es h.2 f hf

/-- The potential inequality along a walk. -/
theorem pot_walk {G : SimpleGraph V} (idx : V → ℕ) (L : List Nat) (T : Nat)
    (hadj : ∀ u v, G.Adj u v → ∀ b, b < 2 →
      pget T (idx v) (1 - b) ≤ pget T (idx u) b + L.getD (idx v) 0) :
    ∀ {u v : V} (p : G.Walk u v) (b : ℕ), b < 2 →
      pget T (idx v) ((b + p.length) % 2) ≤
        pget T (idx u) b + (p.support.tail.map fun y => L.getD (idx y) 0).sum
  | _, _, .nil, b, hb => by simp [Nat.mod_eq_of_lt hb]
  | _, _, .cons h q, b, hb => by
    have ih := pot_walk idx L T hadj q (1 - b) (by omega)
    have he := hadj _ _ h b hb
    rw [Walk.support_cons, List.tail_cons, Walk.support_eq_cons q, List.map_cons, List.sum_cons]
    have : (b + (Walk.cons h q).length) % 2 = (1 - b + q.length) % 2 := by
      rw [Walk.length_cons]; omega
    rw [this]
    omega

/-- **Soundness of `potOk`.** -/
theorem potOk_sound {G : SimpleGraph V} (idx : V → ℕ) (L : List Nat) (E : List (Nat × Nat))
    (hE : ∀ u v, G.Adj u v → (idx u, idx v) ∈ E ∨ (idx v, idx u) ∈ E) {s : V} {T : Nat}
    (h : potOk L E (idx s) T = true) (c : G.Walk s s) (hodd : Odd c.length) :
    3 ≤ (c.support.tail.map fun y => L.getD (idx y) 0).sum := by
  simp only [potOk, Bool.and_eq_true, beq_t, Nat.ble_eq] at h
  obtain ⟨⟨h0, h1⟩, hed⟩ := h
  have hs := edgesOk_sound L T E hed
  have hadj : ∀ u v, G.Adj u v → ∀ b, b < 2 →
      pget T (idx v) (1 - b) ≤ pget T (idx u) b + L.getD (idx v) 0 := by
    intro u v huv b hb
    rcases hE u v huv with he | he
    · have := hs _ he
      rcases (by omega : b = 0 ∨ b = 1) with rfl | rfl
      · exact this.1
      · exact this.2.1
    · have := hs _ he
      rcases (by omega : b = 0 ∨ b = 1) with rfl | rfl
      · exact this.2.2.1
      · exact this.2.2.2
  have := pot_walk idx L T hadj c 0 (by omega)
  have hpar : (0 + c.length) % 2 = 1 := by rw [zero_add]; exact Nat.odd_iff.1 hodd
  rw [hpar] at this
  omega

/-- `allPot` gives `potOk` for every listed source. -/
theorem allPot_sound (L : List Nat) (E : List (Nat × Nat)) :
    ∀ (Ts : List Nat) (s : Nat), allPot L E s Ts = true →
      ∀ i, i < Ts.length → potOk L E (s + i) (Ts.getD i 0) = true
  | [], _, _, i, hi => by simp at hi
  | T :: Ts, s, h, i, hi => by
    simp only [allPot, Bool.and_eq_true] at h
    cases i with
    | zero => simpa using h.1
    | succ i =>
      have := allPot_sound L E Ts (s + 1) h.2 i (by simpa using hi)
      simpa [Nat.add_assoc, Nat.add_comm 1 i] using this

end GwBip
