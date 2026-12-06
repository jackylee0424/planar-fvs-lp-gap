/-!
# Kernel checkers (core Lean only, no Mathlib)

This file only defines functions; their soundness is proved in `GwBip/ElimSound.lean`
(`run_sound`) and `GwBip/Pot.lean` (`potOk_sound`). It imports nothing beyond Lean's prelude so
that the files evaluating the checks in the kernel stay small. Only primitive `Nat` operations
(`Nat.land`, `Nat.shiftRight`, `Nat.beq`, `Nat.ble`, `Nat.add`, `Nat.mul`), which the kernel
evaluates with GMP acceleration, and own list recursions are used.

## Variable elimination (`run`): an upper bound on `B(w)`

Vertices are `Nat`s. An *assignment* `a : Nat → Nat` gives each vertex a state: `0` (not in
the set `S`) or `1`, `2` (in `S`, with that colour). It is *valid* for an edge list `E` if no
edge has both ends in `S` with the same colour; its value is `w(S)`.

A *factor* is a scope (a list of vertices) and a table (a natural number); its value at `a` is
the table entry `look tab (enc a sc)` (12-bit fields). `run` processes a list of steps, each
eliminating one vertex `v`: the alive factors whose scope contains `v` are replaced by one new
factor `g` (scope `sc`, table given by the certificate), and the kernel checks, for every
assignment of states `0, 1, 2` to `sc`, that `g` is at least
`max_x [w(v, x) + Σ (combined factors at a[v ↦ x])]`, the maximum over the states `x` of `v`
allowed by the constraints to the neighbours `nb` of `v`. At the end all factors have empty
scope, and the sum of their constants is compared with the claimed bound.
-/

namespace GwBip

/-- Membership in a list of `Nat`s. -/
def memN (x : Nat) : List Nat → Bool
  | [] => false
  | y :: ys => if Nat.beq x y then true else memN x ys

/-- Every element of `l` is in `m`. -/
def subN (l m : List Nat) : Bool :=
  match l with
  | [] => true
  | x :: xs => if memN x m then subN xs m else false

/-- The `i`-th 12-bit field of `T`. -/
def look (T i : Nat) : Nat := Nat.land (Nat.shiftRight T (Nat.mul 12 i)) 4095

/-- The index of the states of `sc` under `a`, in base 3. -/
def enc (a : Nat → Nat) : List Nat → Nat
  | [] => 0
  | s :: ss => Nat.add (a s) (Nat.mul 3 (enc a ss))

/-- A factor: a scope and a packed table. -/
structure Factor where
  sc : List Nat
  tab : Nat

/-- The value of a factor at an assignment. -/
def fval (a : Nat → Nat) (f : Factor) : Nat := look f.tab (enc a f.sc)

/-- The sum of the values of a list of factors. -/
def sumF (a : Nat → Nat) : List Factor → Nat
  | [] => 0
  | f :: fs => Nat.add (fval a f) (sumF a fs)

/-- `a` with vertex `s` set to state `d`. -/
def upd (a : Nat → Nat) (s d : Nat) : Nat → Nat := fun u => if Nat.beq u s then d else a u

/-- The weight contributed by vertex `v` in state `x`: `0` if `x = 0`, else `w_v`. -/
def wt (W : List Nat) (v x : Nat) : Nat := if Nat.beq x 0 then 0 else W.getD v 0

/-- No vertex of `nb` has state `x` under `a`. -/
def okX (a : Nat → Nat) (x : Nat) : List Nat → Bool
  | [] => true
  | q :: qs => if Nat.beq (a q) x then false else okX a x qs

/-- The candidate value of vertex `v` in state `x`, given the states `a` of the others. -/
def term (W : List Nat) (v : Nat) (Fv : List Factor) (nb : List Nat) (a : Nat → Nat)
    (x : Nat) : Nat :=
  if Nat.beq x 0 then sumF (upd a v 0) Fv
  else if okX a x nb then Nat.add (wt W v x) (sumF (upd a v x) Fv) else 0

/-- The maximum over the three states of `v`. -/
def gval (W : List Nat) (v : Nat) (Fv : List Factor) (nb : List Nat) (a : Nat → Nat) : Nat :=
  max (term W v Fv nb a 0) (max (term W v Fv nb a 1) (term W v Fv nb a 2))

/-- `P` holds for every way of setting the vertices of `sc` to states `0, 1, 2` in `a`. -/
def chkAll (P : (Nat → Nat) → Bool) : List Nat → (Nat → Nat) → Bool
  | [], a => P a
  | s :: ss, a => chkAll P ss (upd a s 0) && chkAll P ss (upd a s 1) && chkAll P ss (upd a s 2)

/-- The factors whose scope contains `v`, and the others. -/
def withV (v : Nat) : List Factor → List Factor
  | [] => []
  | f :: fs => if memN v f.sc then f :: withV v fs else withV v fs

def withoutV (v : Nat) : List Factor → List Factor
  | [] => []
  | f :: fs => if memN v f.sc then withoutV v fs else f :: withoutV v fs

/-- `q` is a neighbour of `v` in the edge list. -/
def adjN (E : List (Nat × Nat)) (v q : Nat) : Bool :=
  match E with
  | [] => false
  | e :: es => if (Nat.beq e.1 v && Nat.beq e.2 q) || (Nat.beq e.1 q && Nat.beq e.2 v) then true
      else adjN es v q

/-- One elimination step of the certificate. -/
structure Step where
  v : Nat
  sc : List Nat
  nb : List Nat
  tab : Nat

/-- The scopes of all factors in the list are contained in `m`. -/
def scopesSub (m : List Nat) : List Factor → Bool
  | [] => true
  | f :: fs => if subN f.sc m then scopesSub m fs else false

/-- All neighbours listed in `nb` are neighbours of `v`. -/
def allAdj (E : List (Nat × Nat)) (v : Nat) : List Nat → Bool
  | [] => true
  | q :: qs => if adjN E v q then allAdj E v qs else false

/-- The final check: all factors have empty scope and their constants sum to at most `B`. -/
def final (B : Nat) (F : List Factor) : Bool :=
  match F with
  | [] => true
  | f :: fs => match f.sc with
    | [] => if Nat.ble (look f.tab 0) B then final (Nat.sub B (look f.tab 0)) fs else false
    | _ :: _ => false

/-- The step check for step `st` on the alive factors `F`. -/
def stepOk (W : List Nat) (E : List (Nat × Nat)) (F : List Factor) (st : Step) : Bool :=
  scopesSub (st.v :: st.sc) (withV st.v F) && subN st.nb st.sc && allAdj E st.v st.nb &&
    chkAll (fun a => Nat.ble (gval W st.v (withV st.v F) st.nb a) (fval a ⟨st.sc, st.tab⟩))
      st.sc (fun _ => 0)

/-- The variable elimination checker. -/
def run (W : List Nat) (E : List (Nat × Nat)) (B : Nat) : List Factor → List Step → Bool
  | F, [] => final B F
  | F, st :: sts => stepOk W E F st && run W E B (withoutV st.v F ++ [⟨st.sc, st.tab⟩]) sts

/-! ## Double-cover potentials (`potOk`): the LP point -/

/-- The 2-bit potential of `(v, b)`. -/
def pget (T v b : Nat) : Nat := Nat.land (Nat.shiftRight T (Nat.mul 2 (Nat.add (Nat.mul 2 v) b))) 3

/-- The edge inequalities `π(q, 1-b) ≤ π(p, b) + ℓ(q)` (both directions, both parities). -/
def edgesOk (L : List Nat) (T : Nat) : List (Nat × Nat) → Bool
  | [] => true
  | e :: es =>
    Nat.ble (pget T e.2 1) (Nat.add (pget T e.1 0) (L.getD e.2 0)) &&
    Nat.ble (pget T e.2 0) (Nat.add (pget T e.1 1) (L.getD e.2 0)) &&
    Nat.ble (pget T e.1 1) (Nat.add (pget T e.2 0) (L.getD e.1 0)) &&
    Nat.ble (pget T e.1 0) (Nat.add (pget T e.2 1) (L.getD e.1 0)) && edgesOk L T es

/-- The potential `T` for source `s`: `π(s, 0) = 0`, `π(s, 1) ≥ 3`, edge inequalities. -/
def potOk (L : List Nat) (E : List (Nat × Nat)) (s T : Nat) : Bool :=
  Nat.beq (pget T s 0) 0 && Nat.ble 3 (pget T s 1) && edgesOk L T E

/-- `potOk` for the sources `s, s+1, …` with potentials `Ts`. -/
def allPot (L : List Nat) (E : List (Nat × Nat)) : Nat → List Nat → Bool
  | _, [] => true
  | s, T :: Ts => potOk L E s T && allPot L E (Nat.succ s) Ts

/-! ## Validity of an assignment -/

/-- No edge has both ends in state `x ≠ 0` with the same state. -/
def validB (a : Nat → Nat) : List (Nat × Nat) → Bool
  | [] => true
  | e :: es => (Nat.beq (a e.1) 0 || !Nat.beq (a e.1) (a e.2)) && validB a es

end GwBip

/-! ## Graph and drawing checks on `Nat` / `Int` data -/

namespace GwBip

/-- `(a, b)` occurs in the list. -/
def memP (a b : Nat) : List (Nat × Nat) → Bool
  | [] => false
  | e :: es => if Nat.beq e.1 a && Nat.beq e.2 b then true else memP a b es

/-- `p i` holds for all `i < n`. -/
def allLt (p : Nat → Bool) : Nat → Bool
  | 0 => true
  | n + 1 => p n && allLt p n

/-- No repetitions in a list of `Nat`s. -/
def nodupN : List Nat → Bool
  | [] => true
  | x :: xs => !memN x xs && nodupN xs

/-- The edge list is simple: endpoints `< n`, no loops, no pair listed twice in either order. -/
def simpleB (n : Nat) : List (Nat × Nat) → Bool
  | [] => true
  | e :: es => Nat.blt e.1 n && Nat.blt e.2 n && !Nat.beq e.1 e.2 && !memP e.1 e.2 es &&
      !memP e.2 e.1 es && simpleB n es

/-- Point `i` of the drawing. -/
def getQ (Q : List (Int × Int)) (i : Nat) : Int × Int := Q.getD i (0, 0)

/-- Twice the signed area of the triangle `a b c`. -/
def orientI (a b c : Int × Int) : Int :=
  (b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1)

/-- The points `0, …, n-1` are pairwise distinct. -/
def injB (Q : List (Int × Int)) (n : Nat) : Bool :=
  allLt (fun i => allLt (fun j => !(getQ Q i == getQ Q j)) i) n

/-- No vertex `w < n` other than its endpoints is collinear with an edge. -/
def genB (Q : List (Int × Int)) (n : Nat) : List (Nat × Nat) → Bool
  | [] => true
  | e :: es => allLt (fun w => Nat.beq w e.1 || Nat.beq w e.2 ||
      !(orientI (getQ Q e.1) (getQ Q e.2) (getQ Q w) == 0)) n && genB Q n es

/-- Edge `uv` and edge `xy` are separated: one lies strictly on one side of the other's line. -/
def sepI (u v x y : Int × Int) : Bool :=
  (decide (0 < orientI u v x) && decide (0 < orientI u v y)) ||
  (decide (orientI u v x < 0) && decide (orientI u v y < 0)) ||
  (decide (0 < orientI x y u) && decide (0 < orientI x y v)) ||
  (decide (orientI x y u < 0) && decide (orientI x y v < 0))

/-- Edge `e` is separated from every disjoint edge of the list. -/
def sepOne (Q : List (Int × Int)) (e : Nat × Nat) : List (Nat × Nat) → Bool
  | [] => true
  | f :: fs => (Nat.beq e.1 f.1 || Nat.beq e.1 f.2 || Nat.beq e.2 f.1 || Nat.beq e.2 f.2 ||
      sepI (getQ Q e.1) (getQ Q e.2) (getQ Q f.1) (getQ Q f.2)) && sepOne Q e fs

/-- Every two disjoint edges are separated (`es` is checked against all of `E`). -/
def sepB (Q : List (Int × Int)) (E : List (Nat × Nat)) : List (Nat × Nat) → Bool
  | [] => true
  | e :: es => sepOne Q e E && sepB Q E es

end GwBip

namespace GwBip

/-- `f 0 + f 1 + ⋯ + f (n-1)`. -/
def sumLt (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => Nat.add (f n) (sumLt f n)

end GwBip
