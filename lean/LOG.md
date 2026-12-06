# LOG: Lean proof that GW Conjecture 8 (FVS part, ρ_FVS = 3/2) is false

Agent: Claude Opus 5.5 (sub-agent of the lead), 2026-12-05. Lean 4.29.1, Mathlib v4.29.1 (same
toolchain and package revisions as `lean/` of the fractional-arboricity repository). Built on
Linux (WSL) in a scratch copy of this directory, with the Mathlib packages hard-linked from an
existing build (no network, no Mathlib rebuild). At most 8 Lean threads.

(Lightly edited for publication: paths into the private working repository were removed. In
that repository the witness file was `G29-unit.json`, the same graph and weights as
`../witness/G29.json` with a different `claim` label and note, sha256 `c755285d…8091c`.)

## Design decisions

- **Statement**: `IsFVS` defined via cycles (GW's wording), with the equivalence to "complement
  induces a forest" proved (`isFVS_iff_isAcyclic`). LP over `ℝ` (plus a `ℚ` variant). Main
  form without infima (`GWConjectureFVS`); the ratio form with `sInf` (`GWConjectureFVSInf`)
  added later and proved equivalent (`gwConjectureFVS_iff_inf`).
- **Planarity**: the fractional-arboricity straight-line drawing definition, but the certificate hypotheses
  are stated over the edge list (80 × 29 collinearity checks, 80 × 80 separation checks)
  instead of over all `29³` triples / `29⁴` quadruples, which would be slow at n = 29.
- **Forest bound**: fractional-arboricity's `subsetCheck` (fixed vertex order, `List`-based sets, only
  4-cycles) does not scale to n = 29. Replaced by a bit-mask branch and bound (`chkG`) with
  cycle-based branching, a disjoint-residual packing bound, and a cycle certificate of
  arbitrary lengths (generic list-cycle lemma via `IsAcyclic.path_unique`).

## Milestones

### M1: node counts (Python mirrors, `gen/bb3.py`, later `gen/frontier.py`)

- Cycles of length ≤ 4 only (145): the search fails at 15,162 leaves whose remaining sets
  contain only longer cycles (also with all cycles up to 5 or 6: 9,736 / 2,502 failing leaves).
  So longer cycles are needed; adding a shortest cycle of each failing leaf's set, once, makes
  it succeed: 306 cycles, lengths 3..9.
- Branching heuristics (same cycle list): first cycle + first vertex ≈ 105k nodes; fewest
  undecided vertices ≈ 83k; fewest undecided + max degree into the current set ≈ 38k. The
  final rule (single-residual cycle, else two-residual, else first; max-degree vertex):
  **36,305 nodes**.

### M2: kernel cost

- First version (`&&&`, `==`, `decide`, `let`, Mathlib `List.filter`), whole tree in one
  `decide +kernel`: hit the 200k-heartbeat limit after 3 min 38 s with 29 GB RSS. Aborted.
- Measured on one 993-node subtree: 11 s (that version) → **4.5 s** with direct primitives
  (`Nat.land`, `Nat.beq`, `Nat.ble`, …, own list functions) and the cycle list inherited from the
  parent node (each child filters its parent's already-filtered list); without inheritance
  25 s. Memory ≈ 1.3 GB per 1,000 nodes inside one declaration, so the tree is cut.
- **Cut**: 30 subtrees of 100..1,913 nodes, one theorem each, 7 core-only files (no Mathlib
  import, so each Lean process stays small); a 53-node top part (`top_ok`) treats the subtree
  roots as closed (`memFront`). Soundness is one lemma (`chkG_sound`) with the `front`
  hypothesis; the subtree theorems use `front = []`.

### M3: full build (done)

Clean build (`rm -rf .lake/build`, 8 Lean threads): **91 s wall, 413 s CPU, peak RSS 9.8 GB**
(the largest single Lean process; machine shared with other jobs). Per file: chunks 35–61 s
each (in parallel), `G29.lean` 50 s (planarity and cycle checks), everything else < 6 s.
No warnings.

`#print axioms` (`GwFvs/Axioms.lean`, from the build log):

```
'GwFvs.gw_conjecture_fvs_false' depends on axioms: [propext, Classical.choice, Quot.sound]
'GwFvs.gw_conjecture_fvs_rat_false' depends on axioms: [propext, Classical.choice, Quot.sound]
'GwFvs.gw_conjecture_fvs_inf_false' depends on axioms: [propext, Classical.choice, Quot.sound]
'GwFvs.G29.gap' depends on axioms: [propext, Classical.choice, Quot.sound]
'GwFvs.G29.ratio' depends on axioms: [propext, Classical.choice, Quot.sound]
'GwFvs.G29.planar' depends on axioms: [propext, Classical.choice, Quot.sound]
'GwFvs.G29.fvs_card_ge' depends on axioms: [propext, Classical.choice, Quot.sound]
'GwFvs.G29.tau_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'GwFvs.isFVS_iff_isAcyclic' depends on axioms: [propext, Classical.choice, Quot.sound]
'GwFvs.gwConjectureFVS_iff_inf' depends on axioms: [propext, Classical.choice, Quot.sound]
```

`grep` of `GwFvs/`, `dev/`, `GwFvs.lean` for `sorry`, `native_decide`, `ofReduceBool`,
`axiom`, `implemented_by`, `extern`: no hits.

### Negative controls (done)

`dev/NegControls.lean` (10 s, 7.1 GB): all accepted by the kernel, i.e. each corrupted
certificate is rejected:
- threshold 16 (forests ≤ 13): `chkG … 13 … = false` at the root (fails after 42 nodes), and
  `¬ ∀ T, IsFVS G T → 16 ≤ T.card` (from the 15-vertex FVS);
- a dropped cycle certificate: removing the triangle `[1, 2, 3]` makes the subtree of `chunk_0`
  fail (`= false`, after 363 nodes), while the full list succeeds there;
- corrupted drawings: vertices 0↔28 or 0↔1 swapped (separation fails); vertex 2 moved onto the
  midpoint of edge (0, 5) (general position fails);
- bad cycles: `[1,2,3,4]` (not a cycle), `[1,2,1,2]` (repeated vertex), `[1,2]` (too short);
  a wrong mask list;
- the forest certificate rejects a triangle and the 14-forest plus vertex 0.

### Data cross-check (done)

`gen/check_data.py`: sha256 `c755285d…8091c` of `G29-unit.json` matches the Lean header; the
80 Lean edges equal the JSON edges in order; n = 29, unit weights; masks match; all 306 cycles
are cycles of the JSON graph. `gen/cycles_init.py` + `gen/grow_cycles.py` reproduce
`gen/cycles.json` byte for byte.

### Publication rebuild (done)

After the comment-only edits for publication, the project was built from scratch in a fresh
temporary directory (Mathlib packages hard-linked from an existing build; default 8 MB process
stack; 8 Lean threads): **112 s wall, 425 s CPU, peak RSS 9.6 GB**, no warnings, the same ten
`#print axioms` lines as above, and `dev/NegControls.lean` accepted (9 s).

## Not done

- Exact `τ*(G29)` (only `1 ≤ τ* ≤ 29/3` is proved; the gap could be larger than 45/29).
- No second-model referee of the Lean statement.
- (Publication) Only comments changed in the Lean sources: doc comments that named paths in the
  private repository now name this repository's files, and the data header of
  `GwFvs/G29Data.lean` names `witness/G29.json` and its sha256. No definition, theorem or
  certificate changed; the project was rebuilt from scratch afterwards (top-level `README.md`).
