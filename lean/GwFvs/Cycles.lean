import GwFvs.Fvs
import GwFvs.Defs

/-!
# Cycles given as vertex lists

`cycOk G l` (a Boolean, for the kernel) says that `l = [v₀, …, v_{k-1}]` is a cycle of `G`:
consecutive vertices and `v_{k-1} v₀` are adjacent, the vertices are distinct and `k ≥ 3`.
`not_isAcyclic_of_cycOk`: then no vertex set containing `l` induces a forest. The proof
builds the path `v₀ … v_{k-1}` and the one-edge path `v₀ v_{k-1}` in the induced graph; in a
forest they would be equal (`IsAcyclic.path_unique`), but their lengths differ.
-/

namespace GwFvs

open Finset

variable {V : Type*}

/-- The last vertex of `u :: l`. -/
def lastOr : V → List V → V
  | u, [] => u
  | _, v :: l => lastOr v l

theorem lastOr_mem : ∀ (u : V) (l : List V), lastOr u l ∈ u :: l
  | u, [] => by simp [lastOr]
  | _, v :: l => List.mem_cons_of_mem _ (lastOr_mem v l)

/-- Consecutive vertices of `u :: l` are adjacent. -/
def ChainAdj (G : SimpleGraph V) : V → List V → Prop
  | _, [] => True
  | u, v :: l => G.Adj u v ∧ ChainAdj G v l

/-- The walk `u, l₀, l₁, …`. -/
def pathOf (G : SimpleGraph V) : (u : V) → (l : List V) → ChainAdj G u l → G.Walk u (lastOr u l)
  | _, [], _ => SimpleGraph.Walk.nil
  | _, v :: l, h => SimpleGraph.Walk.cons h.1 (pathOf G v l h.2)

theorem support_pathOf (G : SimpleGraph V) :
    ∀ (u : V) (l : List V) (h : ChainAdj G u l), (pathOf G u l h).support = u :: l
  | _, [], _ => rfl
  | u, v :: l, h => by
    change u :: (pathOf G v l h.2).support = u :: v :: l
    rw [support_pathOf G v l h.2]

lemma nodup_attachWith' {l : List V} {p : V → Prop} {H : ∀ x ∈ l, p x} (h : l.Nodup) :
    (l.attachWith p H).Nodup :=
  List.Nodup.of_map Subtype.val (by simpa using h)

theorem not_isAcyclic_of_chain (G : SimpleGraph V) (S : Set V) (u : V) (l : List V)
    (h : ChainAdj G u l) (hc : G.Adj (lastOr u l) u) (hnd : (u :: l).Nodup)
    (hlen : 2 ≤ l.length) (hS : ∀ x ∈ u :: l, x ∈ S) : ¬ (G.induce S).IsAcyclic := by
  intro hA
  have hpS : ∀ x ∈ (pathOf G u l h).support, x ∈ S := by
    rw [support_pathOf]; exact hS
  have hlS : lastOr u l ∈ S := hS _ (lastOr_mem u l)
  have huS : u ∈ S := hS _ List.mem_cons_self
  let q : G.Walk u (lastOr u l) := SimpleGraph.Walk.cons hc.symm SimpleGraph.Walk.nil
  have hqS : ∀ x ∈ q.support, x ∈ S := by
    intro x hx
    simp only [q, SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.mem_cons,
      List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact huS
    · exact hlS
  have hp : ((pathOf G u l h).induce S hpS).IsPath := by
    rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_induce]
    exact nodup_attachWith' (by rw [support_pathOf]; exact hnd)
  have hq : (q.induce S hqS).IsPath := by
    rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_induce]
    refine nodup_attachWith' ?_
    simp only [q, SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
      List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil, and_true,
      not_false_eq_true]
    exact hc.ne.symm
  have e := hA.path_unique ⟨_, hp⟩ ⟨_, hq⟩
  have e2 := congrArg (fun r : (G.induce S).Path _ _ => r.1.support.length) e
  simp only [SimpleGraph.Walk.support_induce, List.length_attachWith, support_pathOf, q,
    SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.length_cons,
    List.length_nil] at e2
  omega

/-- Boolean form of `ChainAdj`. -/
def chainB (G : SimpleGraph V) [DecidableRel G.Adj] : V → List V → Bool
  | _, [] => true
  | u, v :: l => decide (G.Adj u v) && chainB G v l

theorem chainAdj_of_chainB (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∀ (u : V) (l : List V), chainB G u l = true → ChainAdj G u l
  | _, [], _ => trivial
  | _, v :: l, h => by
    simp only [chainB, Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨h.1, chainAdj_of_chainB G v l h.2⟩

/-- `l` is (the cyclic vertex sequence of) a cycle of `G`. -/
def cycOk [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] : List V → Bool
  | [] => false
  | u :: l => chainB G u l && decide (G.Adj (lastOr u l) u) && decide (u :: l).Nodup &&
      decide (2 ≤ l.length)

/-- A listed cycle inside `S` shows that `S` does not induce a forest. -/
theorem not_isAcyclic_of_cycOk [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {S : Set V} {l : List V} (h : cycOk G l = true) (hS : ∀ x ∈ l, x ∈ S) :
    ¬ (G.induce S).IsAcyclic := by
  match l, h with
  | u :: l, h =>
    simp only [cycOk, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
    exact not_isAcyclic_of_chain G S u l (chainAdj_of_chainB G u l h1) h2 h3 h4 hS

end GwFvs
