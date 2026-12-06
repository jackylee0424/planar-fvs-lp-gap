# Lean proof: Goemans–Williamson Conjecture 8, FVS part (`ρ_FVS = 3/2`), is false

**Status (2026-12-05): complete.** `GwFvs.gw_conjecture_fvs_false : ¬ GWConjectureFVS` builds
with Lean 4.29.1 + Mathlib v4.29.1, with no `sorry`, no `native_decide`, no
`Lean.ofReduceBool`; `#print axioms` shows only `propext`, `Classical.choice`, `Quot.sound`.
Measurements: `LOG.md`.

The conjecture (Goemans–Williamson, *Primal-dual approximation algorithms for feedback problems
in planar graphs*, IPCO 1996, LNCS 1084, **Conjecture 8**, p. 159): "ρ_FVS = 3/2, ρ_D-FVS = 3/2
and ρ_BIP = 3/2". Only the undirected FVS part is formalised and refuted here. The quoted
wording and page references are in the top-level `README.md`.

The witness is `G_29` of Cames van Batenburg–Goedgebeur–Jooken (arXiv:2608.23260; House of
Graphs 57246), a 29-vertex planar graph whose largest induced forest has 14 vertices (a
counterexample to the Albertson–Berman conjecture). The graph is theirs; GW themselves remark
(p. 159) that `ρ_FVS = 3/2` would give every planar graph an FVS of size at most `n/2`.

## Main theorems

```lean
-- GwFvs/Main.lean
theorem GwFvs.gw_conjecture_fvs_false      : ¬ GWConjectureFVS      -- weights, LP points in ℝ
theorem GwFvs.gw_conjecture_fvs_rat_false  : ¬ GWConjectureFVSRat   -- the same in ℚ
theorem GwFvs.gw_conjecture_fvs_inf_false  : ¬ GWConjectureFVSInf   -- τ_w ≤ (3/2) τ*_w, as infima
theorem GwFvs.G29.ratio : (45/29 : ℝ) ≤ fvsWeight G (fun _ => 1) / lpValue G (fun _ => 1) ∧
                          (3/2 : ℝ) < 45/29
theorem GwFvs.G29.gap :
    ((∃ T, IsFVS G29.G T ∧ T.card = 15) ∧ ∀ T, IsFVS G29.G T → 15 ≤ T.card) ∧
    IsCycleLPFeasible G29.G (fun _ => (1/3 : ℚ)) ∧ ∑ _v : Fin 29, (1/3 : ℚ) = 29/3 ∧
    (15 : ℚ) / (29/3) = 45/29 ∧ (3/2 : ℚ) < 45/29
-- GwFvs/Equiv.lean
theorem GwFvs.gwConjectureFVS_iff_inf : GWConjectureFVS ↔ GWConjectureFVSInf
-- GwFvs/Fvs.lean
theorem GwFvs.isFVS_iff_isAcyclic (G) (T) : IsFVS G T ↔ IsAcyclicSet G (univ \ T)
-- GwFvs/G29.lean, GwFvs/Bound.lean
theorem GwFvs.G29.planar       : IsPlanar G
theorem GwFvs.G29.fvs_card_ge  : IsFVS G T → 15 ≤ T.card
theorem GwFvs.G29.tau_eq       : (∃ T, IsFVS G T ∧ T.card = 15) ∧ ∀ T, IsFVS G T → 15 ≤ T.card
```

## Definitions (`GwFvs/Statement.lean`, meant to be audited on its own)

```lean
def IsPlaneDrawing (G : SimpleGraph V) (p : V → ℝ × ℝ) : Prop := ...   -- straight-line, as in fractional-arboricity
def IsPlanar (G : SimpleGraph V) : Prop := ∃ p, IsPlaneDrawing G p

def IsFVS (G : SimpleGraph V) (T : Finset V) : Prop :=
  ∀ (u : V) (c : G.Walk u u), c.IsCycle → ∃ v ∈ c.support, v ∈ T

def IsCycleLPFeasible [CommRing R] [PartialOrder R] [DecidableEq V] (G) (x : V → R) : Prop :=
  (∀ v, 0 ≤ x v) ∧ ∀ (u : V) (c : G.Walk u u), c.IsCycle → 1 ≤ ∑ v ∈ c.support.toFinset, x v

def GWConjectureFVS : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V), IsPlanar G →
    ∀ w : V → ℝ, (∀ v, 0 ≤ w v) → ∀ x : V → ℝ, IsCycleLPFeasible G x →
      ∃ T : Finset V, IsFVS G T ∧ ∑ v ∈ T, w v ≤ (3 / 2) * ∑ v, w v * x v

noncomputable def fvsWeight (G) (w : V → ℝ) : ℝ := sInf {r | ∃ T, IsFVS G T ∧ r = ∑ v ∈ T, w v}
noncomputable def lpValue (G) (w : V → ℝ) : ℝ :=
  sInf {r | ∃ x : V → ℝ, IsCycleLPFeasible G x ∧ r = ∑ v, w v * x v}
def GWConjectureFVSInf : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V), IsPlanar G →
    ∀ w : V → ℝ, (∀ v, 0 ≤ w v) → fvsWeight G w ≤ (3 / 2) * lpValue G w
```

(`GWConjectureFVSRat` is `GWConjectureFVS` with `ℚ` for `ℝ`.)

### Why these are faithful to GW

- **Instances.** GW restrict to planar simple graphs (p. 148) with non-negative vertex weights
  (p. 157). `SimpleGraph` is simple; weights are any `w ≥ 0`; unit weights are a special case.
- **Planarity.** `IsPlanar` asks for a straight-line plane drawing. Such a drawing is a plane
  drawing, so `IsPlanar G` implies planarity (this is the only direction a refutation needs:
  the formal conjecture quantifies over fewer graphs than GW's, so refuting it refutes theirs).
  By Fáry's theorem the two notions agree for finite simple graphs anyway.
- **Cycles and FVS.** GW's hitting-cycle problem with 𝒞 = all cycles asks for `F` meeting
  every cycle (p. 147). A cycle of `G` is the vertex set of a Mathlib `Walk.IsCycle` (closed,
  length ≥ 3, no repeated vertex or edge) and conversely, so `IsFVS` is exactly GW's notion;
  `isFVS_iff_isAcyclic` proves it equals "`G − T` is a forest".
- **The LP.** (IP) is `min Σ w_i x_i` s.t. `Σ_{i ∈ C} x_i ≥ 1` for all `C ∈ 𝒞`, `x ∈ {0,1}`;
  the relaxation replaces `x ∈ {0,1}` by `x ≥ 0` (pp. 151, 157). `IsCycleLPFeasible` is this
  feasibility condition with `C` the vertex set of the cycle.
- **ρ_FVS.** GW define `ρ_P` as the worst-case ratio of the optimum of the problem to the LP
  optimum over all non-negatively weighted planar instances (p. 157), and prove `ρ_FVS ≥ 3/2`
  (p. 158). So `ρ_FVS = 3/2` is equivalent to `ρ_FVS ≤ 3/2`, i.e. to `τ_w(G) ≤ (3/2) τ*_w(G)` for
  every instance. That is `GWConjectureFVSInf` literally (`fvsWeight` = `τ_w`, `lpValue` =
  `τ*_w`), and `gwConjectureFVS_iff_inf` proves it equivalent to the infimum-free
  `GWConjectureFVS` (the FVS minimum is attained; the LP set is nonempty and bounded below).
  Instances with `τ*_w = 0` cause no trouble in either form (no division).
- **The witness gap.** `G29` with unit weights: every FVS has ≥ 15 vertices (and one has
  exactly 15), while `x ≡ 1/3` is feasible with value `29/3`. So
  `τ/τ* ≥ 15/(29/3) = 45/29 ≈ 1.552 > 3/2`, hence `ρ_FVS ≥ 45/29`. The exact `τ*(G29)` (≤ 29/3)
  is not computed; `G29.ratio` uses `1 ≤ τ* ≤ 29/3`.

## How the proof works

- **(a) Planarity** (`G29.planar`, file `G29.lean`): integer coordinates `posList`, from
  networkx's de Fraysseix–Pach–Pollack layout scaled by 4 and jittered (`gen/gen_drawing.py`;
  the same coordinates are the `drawing` field of `../witness/G29.embedding.json`).
  The kernel checks injectivity, that no vertex is collinear with an edge it is not on
  (80 × 29 checks), and that for every two disjoint edges one lies strictly on one side of the
  other's line (80 × 80 pairs); `isPlaneDrawing_of_edges` (file `Planar.lean`, geometric
  lemmas copied from `lean/Bkkp/Planar.lean` of the fractional-arboricity repository) turns
  this into a drawing in
  `ℝ × ℝ`.
- **(b) LP feasibility** (`isCycleLPFeasible_const`, file `Fvs.lean`): a cycle walk has
  `support.tail` nodup of length `c.length ≥ 3`, so its vertex set has ≥ 3 elements.
- **(c) Every induced forest has ≤ 14 vertices** (`G29.acyclic_card_le`, file `Bound.lean`):
  - `chkG` (file `Defs.lean`, core Lean only) is a branch and bound over bit masks
    (`inM` = vertices in the forest, `und` = undecided). A node closes if a listed cycle lies in
    `inM`, or if `|inM ∪ und| ≤ 14 + k` with `k` a greedy packing of listed cycles inside
    `inM ∪ und` whose undecided parts are disjoint; otherwise it branches on a vertex of a
    listed cycle. `chkG_sound` (file `CheckSound.lean`) proves it sound for every branching
    choice and every list of cycle masks.
  - The 306 cycles (54 triangles, 91 four-cycles, and 25/72/44/16/4 cycles of length 5/6/7/8/9, from
    `gen/cycles_init.py` + `gen/grow_cycles.py`) are vertex lists; the kernel checks each is a
    cycle of `G29` (`cycOk`: consecutive adjacency, closing edge, distinct, length ≥ 3) and
    that `cycleMasks` are their masks. `not_isAcyclic_of_cycOk` (file `Cycles.lean`): a forest
    has unique paths, but a listed cycle gives two paths of different lengths between its first
    and last vertex.
  - The search tree has 36,305 nodes. To keep the kernel's caches small it is cut into 30
    subtrees of ≤ 2,000 nodes, each a separate `decide +kernel` theorem (`Chunk0..6.lean`,
    core Lean only), and the 53-node top part `top_ok` (`Front.lean`), which treats the subtree
    roots `front` as closed. `FrontGood.lean` lifts each subtree theorem to the semantic
    statement `Good`. All of this is generated by `gen/gen_chunks.py`.
- **τ = 15 exactly** (`G29.tau_eq`): an explicit 14-vertex induced forest
  (`gen/find_forest.py`), certified acyclic by a leaf-removal order (`ForestCert`, copied from
  `lean/Bkkp/Forest.lean` of the fractional-arboricity repository).

## Data

- `GwFvs/G29Data.lean` is generated by `gen/gen_data.py` from `../witness/G29.json`
  (sha256 `45d4d05899c9c5e16702379bfcefc972f4d20428843846cefd7ae526c8913ab2`, recorded in the
  file header). `gen/check_data.py` re-parses the Lean file and checks: the header sha256
  matches the JSON file, the 80 Lean edges equal the JSON edges in order, n = 29, all weights
  1, the masks match the cycles, and each cycle is a cycle of the JSON graph.
- `G29.edges_simple` and `G29.card_edges` (`G.edgeFinset.card = 80`) are kernel-checked.
- Certificate data (`gen/cycles.json`, `gen/drawing.json`, the forest list, the cut) is
  untrusted: the kernel re-checks all of it.

## Build

Needs [elan](https://github.com/leanprover/elan) (it installs the toolchain pinned in
`lean-toolchain`, Lean v4.29.1). From this directory:

```sh
lake exe cache get    # downloads prebuilt Mathlib v4.29.1 (a few GB)
lake build            # 1.5 to 2 minutes with 8 threads once Mathlib is downloaded
```

The build prints the `#print axioms` output of `GwFvs/Axioms.lean`; every theorem should depend
only on `[propext, Classical.choice, Quot.sound]`.

Notes:

- **Memory.** The seven `Chunk*.lean` files each run a large `decide +kernel`. Clean builds
  with 8 threads took 410 to 430 s CPU (91 s and 112 s wall), and the largest single Lean
  process peaked at 9.6 to 9.8 GB. Set `LEAN_NUM_THREADS` to use fewer threads.
- **Stack.** The kernel evaluation is deeply recursive. The lakefile passes
  `--tstack=4000000`. The publication build passed with the default 8 MB process stack; if
  a build fails with a stack overflow on Linux or macOS, run `ulimit -s unlimited` first.
- It was built and tested on Linux (WSL) only.

Negative controls (after a build, from this directory; about 10 s and 7 GB):

```sh
lake env lean --tstack=4000000 dev/NegControls.lean
```

Regenerating the data, from this directory (the drawing needs networkx; everything else is
standard library):

```sh
python -I gen/cycles_init.py ../witness/G29.json 4 gen/cycles.json   # 145 cycles of length 3, 4
python -I gen/grow_cycles.py ../witness/G29.json gen/cycles.json      # adds 161 (writes fails.json in cwd)
python -I gen/gen_drawing.py ../witness/G29.json gen/drawing.json     # needs networkx
python -I gen/gen_data.py ../witness/G29.json gen/cycles.json gen/drawing.json > GwFvs/G29Data.lean
python -I gen/gen_chunks.py ../witness/G29.json gen/cycles.json 2000 6000
python -I gen/check_data.py ../witness/G29.json GwFvs/G29Data.lean
```

The two cycle commands and `gen_chunks.py` reproduce the committed `gen/cycles.json` and
`GwFvs/Chunk*.lean`, `Front*.lean` byte for byte.

## Caveats

- Only the undirected FVS part of Conjecture 8 is refuted here. The BIP part is refuted separately
  (`../../bip/lean/`); the D-FVS part is untouched.
- "Conjecture 8" is the IPCO 1996 numbering; the Combinatorica 1998 version was not read.
- The trusted base is Lean's kernel, including its GMP-accelerated `Nat` operations used by
  `decide +kernel`; no compiler (`native_decide`) is trusted.
- The Lean proof is about the edge list in `../witness/G29.json`. That this edge list is the
  paper's `G_29` rests on House of Graphs entry 57246 (graph6 string in `../witness/G29.g6`);
  the refutation does not depend on it.
- One proof, one author (Claude Opus 5.5). The Lean statement has not been refereed by a second
  model. The facts it proves about `G29` (planar, `τ = 15`) agree with the two independent
  verifiers and with `../check.py`.
