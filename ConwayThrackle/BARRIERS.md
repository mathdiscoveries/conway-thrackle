# Trust Boundaries, Cited Literature Interfaces, and Open Scope (`ConwayThrackle`)

Every one of the **14 numbered claims** of the companion paper (`comparator.json`: `prop_f2`, `prop_rank`, `lem_loads`, `lem_loads3`, `lem_charge`, `cor_charge`, `lem_words`, `prop_core`, `lem_reduce`, `thm_c8`, `thm_theta`, `lem_bicyclic`, `lem_wall`, `thm_families`) plus **4 `SimpleGraph` well-formedness helpers** (`G21Fam.BWAdj.symm'`, `G21Fam.BWAdj.irrefl'`, `G13Fam.adjB_symm`, `G13Fam.adjB_irrefl`) is proved in `Solution.lean` and the audited `ConwayThrackle` proof library in pure-kernel Lean 4 (`v4.35.0`) + Mathlib (`v4.35.0`) with **zero `sorry`**, **zero `native_decide`**, and standard axioms (`propext`, `Classical.choice`, `Quot.sound`) only (`Challenge.lean` holds the intentional Palomar Comparator `sorry` placeholders against which Palomar Comparator checks `Solution.lean` in the submission pipeline). Local checks record `950` explicitly listed declarations audited in `ConwayThrackle/Verify.lean`, `143` theorems in `ConwayThrackle/Sanity.lean`, and local specification-comparison checks in `ConwayThrackle/receipt.json`; independent Palomar Comparator verification and automated editorial review are pending submission.

Generated and checked by AI systems. No human mathematician has yet refereed the proof.

## 1. Previously Outside Lean, Now Proved Unconditionally in Pure-Kernel Lean 4

- **Crossing-free straight-line plane drawings in `thm_families` (`ConwayThrackle/PlanarDrawings.lean`):**
  - Earlier versions omitted the `"plane"` clause of Theorem `thm:families` because Mathlib `v4.35.0` does not ship a general planar-embedding library.
  - `Challenge.lean` now defines `IsPlaneDrawing` (an injective vertex placement `pos : V → ℝ × ℝ` with no vertex lying on a non-incident edge segment and distinct edge segments meeting only at the image of a common endpoint) and `IsStraightLinePlanar`, and `PlanarDrawings.lean` proves `G21_isStraightLinePlanar` (for every `r : ℕ`, scaling integer brick-wall coordinates by `10` with strictly convex hexagons inside `[-2, 2] × [-2, 3]`) and `G13_isStraightLinePlanar` (for every `r : ℕ`, placing strictly convex hexagons inside `[-4, 4] × [-4, 4]` at `(20 i, 20 j)` with disjoint horizontal, vertical, and anti-diagonal link segments), both included directly inside `ConwayThrackle.thm_families`.
  - `Sanity.lean` calibrates both predicates affirmatively and negatively via `isPlaneDrawing_k4`, `not_isPlaneDrawing_k4_square` (crossing diagonals on the unit square), `isStraightLinePlanar_k4`, and `not_isStraightLinePlanar_k5` (an elementary barycentric proof that `K_5` admits no crossing-free straight-line drawing in `ℝ × ℝ`).

## 2. Cited Literature Interfaces (`external_literature_not_in_mathlib`)

In Lean, thrackleability is not defined geometrically: `ThrackleSetting` (in `Challenge.lean`) carries an abstract predicate `Thrackleable` on graphs whose only stated property is that it is closed under taking subgraphs, and no thrackle drawing is defined in Lean. `lem_reduce`, `thm_c8` and `thm_theta` hold for every such predicate that satisfies the cited interfaces (`PammerTheoremP`, `SimonNoFourCycle`, `SimonEmbedding`); they apply to actual thrackles through the theorems of Pammer and Simon that those interfaces state.

Nine of the 14 compared theorems (`prop_f2`, `prop_rank`, `lem_loads`, `lem_loads3`, `lem_charge`, `cor_charge`, `lem_bicyclic`, `lem_wall`, `thm_families`) and all 4 `SimpleGraph` helpers are **100% unconditional** in pure-kernel Lean 4. Five compared theorems (`lem_words`, `prop_core`, `lem_reduce`, `thm_c8`, `thm_theta`) take explicit, atomic interfaces for cited results rather than reproving continuous topological surface-embedding theory or computer-assisted 12-vertex enumeration inside Mathlib:

1. **`ConwayThrackle.PammerTheoremP` (Theorem P):**
   - **Used by:** `thm_c8`, `thm_theta`.
   - **Citation:** J. Pammer (2014), *Rotation systems and good drawings*, Master's thesis, Graz University of Technology, Observation 5.16 (`doi:10.3217/7hsbt-14135`), as stated in D. G. Simon (2026), `arXiv:2610.31589v2`, Theorem P.
   - **Statement:** Every finite `T`-thrackleable graph with `|V| <= 12` satisfies `|E| <= |V|`.
   - **Barrier class:** `external_literature_not_in_mathlib` (and `external_compute_scale`: computer-assisted exhaustive rotation-system verification up to `n = 12`).

2. **`ConwayThrackle.SimonNoFourCycle` (Theorem E(i)):**
   - **Used by:** `lem_reduce`, `thm_c8`, `thm_theta`.
   - **Citation:** L. Lovász, J. Pach, and M. Szegedy (1997), *On Conway's thrackle conjecture*, Discrete & Computational Geometry 18, 369–376, as stated in D. G. Simon (2026), `arXiv:2610.31589v2`, Theorem 2(i).
   - **Statement:** Every `T`-thrackleable graph contains no `4`-cycle.
   - **Barrier class:** `external_literature_not_in_mathlib` (relies on continuous Jordan-curve / topological drawing theory not in Mathlib `v4.35.0`).

3. **`ConwayThrackle.SimonLemmaS` (First five assertions of Lemma S):**
   - **Used by:** `lem_words`, `prop_core` (and via `SimonEmbedding` in `thm_c8`, `thm_theta`).
   - **Citation:** D. G. Simon (2026), *Conway's thrackle conjecture: a new upper bound of `4n/3`*, `arXiv:2610.31589v2`, Lemmas 3(i), 4, and 5.
   - **Statement:** On `E : CellularFaceWalks G`: even face degrees `>= 6`, injective facial walks for `deg <= 12`, no immediate backtracking along an edge, and vertex-disjoint boundaries of distinct hexagonal faces.
   - **Atomicity note:** The sixth assertion of Lemma S ("no edge has the same hexagonal face on both sides") is **not** assumed in `SimonLemmaS`; it is proved in Lean (`ConwayThrackle/FacialWords.lean`) from `short_simple`.
   - **Barrier class:** `external_literature_not_in_mathlib` (topological facial-walk properties of cellular parity embeddings of thrackles).

4. **`ConwayThrackle.SimonEmbedding` (Theorem E(ii)–(iii) with Lemma S):**
   - **Used by:** `thm_c8`, `thm_theta`.
   - **Citation:** L. Lovász, J. Pach, and M. Szegedy (1997), DCG 18, 369–376; G. Cairns and Y. Nikolayevsky (2009), *Generalized thrackle drawings of non-bipartite graphs*, DCG 41, 119–134; D. G. Simon (2026), `arXiv:2610.31589v2`, Theorem 2(ii)–(iii) and Lemmas 4–5.
   - **Statement:** Every finite connected `T`-thrackleable graph with `MinDegreeTwo` that is not a cycle admits `E : CellularFaceWalks G` with `E.chi = 2` if bipartite, `E.chi = 1` if non-bipartite, and `SimonLemmaS E`.
   - **Barrier class:** `external_literature_not_in_mathlib` (continuous surface-embedding construction on `S^2` and `RP^2`).

**Constructive witnesses and parameter checks (`Sanity.lean`):** The four literature interfaces are inhabited across distinct witnesses in `Sanity.lean`: the edgeless model `emptyThrackle` inhabits `PammerTheoremP`, `SimonNoFourCycle`, and `SimonEmbedding` for `lem_reduce`, `thm_c8`, and `thm_theta` (while `allThrackle` shows that all three fail in general), and the separate facial-walk examples `c7Walks` (on `C_7` in `RP^2`, for `lem_words`) and `emptyWalks` (on `Fin 1`, for `prop_core`) inhabit `SimonLemmaS` alongside `TwelveVertexProperty`. Across the `18` tracked declarations in `Challenge.lean` (`3` closed propositions `lem_loads`, `lem_loads3`, `thm_families` plus `15` binder-bearing declarations), `fidelity.json` leaves `external_hypotheses` empty (`[]`) and binds `9` hypothesis-satisfiability witnesses (`prop_rank`, `lem_charge`, `lem_words`, `prop_core`, `lem_reduce`, `thm_c8`, `thm_theta`, `lem_bicyclic`, `bwAdj_symm`) together with `6` parameter/binder-inhabitation checks (`prop_f2`, `cor_charge`, `lem_wall`, `adjB_symm`, `adjB_irrefl`, and `bwAdj_irrefl`, which instantiates only the coordinate parameters of `BWAdj.irrefl'` because its self-adjacency premise is impossible by design; none of the four interfaces uses a coarse `Hyp` bundle name).

## 3. Open Problems and Scope Outside the 14-Theorem Compared Specification

- **Conway's general thrackle conjecture:** Open and not claimed (for `n <= 12` it is Pammer's computer-assisted result of 2014; unrefereed December 2026 computer-assisted Zenodo preprints by Filković (`doi:10.5281/zenodo.24712139`) and Xiang (`doi:10.5281/zenodo.24792751`) report `m <= n` for `n <= 16` and `n <= 14`, respectively, leaving `n >= 17` open if verified).
- **Thrackleability of `θ(2, 4, 8)` and `DB(6, 6, 2)` and superseding December 2026 edge bounds:** `thm_theta` is conditional on excluding these subgraphs and does not decide in Lean whether either graph is thrackleable; the unrefereed December 2026 small-order censuses of Filković (`n <= 16`) and Xiang (`n <= 14`) would exclude both 13-vertex graphs if verified, and the unrefereed December 2026 edge bounds of Filković (`5/4` for `n >= 5`), Xiang (`5/4` for `n >= 5`), and Song (`87/70` for `n >= 6`, `doi:10.5281/zenodo.24785780`) supersede the restricted-class edge bounds of `thm_c8` and `thm_theta` on their respective domains if verified. The best bound found by December 24, 2026 is Filković's `6/5` for `n >= 6` (`doi:10.5281/zenodo.25576489`); the table in the top-level `README.md` lists the newer bounds.
- **Sharpness of `9/7` and handling `8`-cycles:** No local-method barrier family is constructed for `{C_8, θ(2, 4, 8), DB(6, 6, 2)}`-free graphs, and `thm_c8`/`thm_theta` apply strictly to `C_8`-free thrackles.
- **Additional compiled library modules:** Exploratory modules in `ConwayThrackle` (`Basic.lean`, `DischargingLadder.lean`, `HexDecBarrier.lean`, `BicyclicAndF2.lean`) are kernel-verified inside the `950`-declaration `Verify.lean` build but are outside the `14`-theorem `comparator.json` scope.
