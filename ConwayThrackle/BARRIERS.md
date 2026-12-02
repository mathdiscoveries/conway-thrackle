# Trust Boundaries, Cited Literature Interfaces, and Open Scope (`ConwayThrackle`)

Every one of the **14 numbered claims** of Draft 1 (`comparator.json`: `prop_f2`, `prop_rank`, `lem_loads`, `lem_loads3`, `lem_charge`, `cor_charge`, `lem_words`, `prop_core`, `lem_reduce`, `thm_c8`, `thm_theta`, `lem_bicyclic`, `lem_wall`, `thm_families`) plus the **4 `SimpleGraph` well-formedness helpers** in `Challenge.lean` (`G21Fam.BWAdj.symm'`, `G21Fam.BWAdj.irrefl'`, `G13Fam.adjB_symm`, `G13Fam.adjB_irrefl`) — **18/18** `Challenge.lean` theorems total — is proved in pure-kernel Lean 4 (`v4.35.0`) + Mathlib (`v4.35.0`) with **zero `sorry`**, **zero `native_decide`**, and standard axioms (`propext`, `Classical.choice`, `Quot.sound`) only (`950` verified declarations in `ConwayThrackle/Verify.lean`, `143` Sanity declarations: `15` non-vacuity witnesses + `67` positive tests + `61` negative tests; `14/14` Palomar Comparator PASS).

Generated and checked by AI systems. No human mathematician has yet refereed the proof.

## 1. Previously Outside Lean, Now Proved Unconditionally in Pure-Kernel Lean 4

- **Crossing-free straight-line plane drawings in `thm_families` (`ConwayThrackle/PlanarDrawings.lean`):**
  - Earlier drafts omitted the `"plane"` clause of Draft 1 Theorem `thm:families` because Mathlib `v4.35.0` does not ship a general planar-embedding library.
  - `Challenge.lean` now defines `IsPlaneDrawing` (an injective vertex placement `pos : V → ℝ × ℝ` with no vertex lying on a non-incident edge segment and distinct edge segments meeting only at the image of a common endpoint) and `IsStraightLinePlanar`, and `PlanarDrawings.lean` proves `G21_isStraightLinePlanar` (for every `r : ℕ`, scaling integer brick-wall coordinates by `10` with strictly convex hexagons inside `[-2, 2] × [-2, 3]`) and `G13_isStraightLinePlanar` (for every `r : ℕ`, placing strictly convex hexagons inside `[-4, 4] × [-4, 4]` at `(20 i, 20 j)` with disjoint horizontal, vertical, and anti-diagonal link segments), both included directly inside `ConwayThrackle.thm_families`.
  - `Sanity.lean` calibrates both predicates affirmatively and negatively via `isPlaneDrawing_k4`, `not_isPlaneDrawing_k4_square` (crossing diagonals on the unit square), `isStraightLinePlanar_k4`, and `not_isStraightLinePlanar_k5` (an elementary barycentric proof that `K_5` admits no crossing-free straight-line drawing in `ℝ × ℝ`).

## 2. Cited Literature Interfaces (`external_literature_not_in_mathlib`)

Nine of the 14 compared theorems (`prop_f2`, `prop_rank`, `lem_loads`, `lem_loads3`, `lem_charge`, `cor_charge`, `lem_bicyclic`, `lem_wall`, `thm_families`) and all 4 `SimpleGraph` helpers are **100% unconditional** in pure-kernel Lean 4. Five compared theorems (`lem_words`, `prop_core`, `lem_reduce`, `thm_c8`, `thm_theta`) take explicit, atomic published-literature interfaces rather than reproving continuous topological surface-embedding theory or computer-assisted 12-vertex enumeration inside Mathlib:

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
   - **Atomicity note:** The sixth assertion of Draft 1 Lemma S ("no edge has the same hexagonal face on both sides") is **not** assumed in `SimonLemmaS`; it is proved in Lean (`ConwayThrackle/FacialWords.lean`) from `short_simple`.
   - **Barrier class:** `external_literature_not_in_mathlib` (topological facial-walk properties of cellular parity embeddings of thrackles).

4. **`ConwayThrackle.SimonEmbedding` (Theorem E(ii)–(iii) with Lemma S):**
   - **Used by:** `thm_c8`, `thm_theta`.
   - **Citation:** L. Lovász, J. Pach, and M. Szegedy (1997), DCG 18, 369–376; G. Cairns and Y. Nikolayevsky (2009), *Generalized thrackle drawings of non-bipartite graphs*, DCG 41, 119–134; D. G. Simon (2026), `arXiv:2610.31589v2`, Theorem 2(ii)–(iii) and Lemmas 4–5.
   - **Statement:** Every finite connected `T`-thrackleable graph with `MinDegreeTwo` that is not a cycle admits `E : CellularFaceWalks G` with `E.chi = 2` if bipartite, `E.chi = 1` if non-bipartite, and `SimonLemmaS E`.
   - **Barrier class:** `external_literature_not_in_mathlib` (continuous surface-embedding construction on `S^2` and `RP^2`).

**Stronger-than-cited non-vacuity witnesses (`Sanity.lean`):** Even though those four structures interface cited external literature, `Sanity.lean` constructively inhabits ALL FOUR simultaneously alongside every remaining hypothesis of `lem_words`, `prop_core`, `lem_reduce`, `thm_c8`, and `thm_theta` (using `c7Walks` on `RP^2` and `emptyThrackle`, while separately proving that `PammerTheoremP`, `SimonNoFourCycle`, and `SimonEmbedding` all fail on `allThrackle`). Accordingly, `fidelity.json` leaves Ticket-52 non-vacuity-stripping `external_hypotheses` empty (`[]`) so that `check-lean -f` enforces and binds all **15/15** full, unstripped non-vacuity witnesses in `Sanity.lean` (none of the four interfaces uses a coarse `Hyp` bundle name).

## 3. Open Problems and Scope Outside the 14-Theorem Compared Specification

- **Conway's general thrackle conjecture (`m <= n` for `n >= 13`):** Open; not claimed.
- **Thrackleability of `θ(2, 4, 8)` and `DB(6, 6, 2)`:** Open; `thm_theta` is conditional on excluding these subgraphs and does not decide whether either graph is thrackleable.
- **Sharpness of `9/7` and handling `8`-cycles:** No local-method barrier family is constructed for `{C_8, θ(2, 4, 8), DB(6, 6, 2)}`-free graphs, and `thm_c8`/`thm_theta` apply strictly to `C_8`-free thrackles.
- **Additional compiled library modules & Shadow Unit AS25.2:** Exploratory modules in `ConwayThrackle` (`Basic.lean`, `DischargingLadder.lean`, `HexDecBarrier.lean`, `BicyclicAndF2.lean`) are kernel-verified inside the `950`-declaration `Verify.lean` build but are outside the `14`-theorem Draft 1 `comparator.json` scope; Shadow Unit AS25.2 computational extensions remain outside Lean.
