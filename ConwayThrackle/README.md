# `ConwayThrackle`: Pure-Kernel Lean 4 Formalization of `conway-thrackle`

Pure-kernel Lean 4 (`v4.35.0` + Mathlib `v4.35.0`) formalization of the exact rational primal-dual discharging ladder, the $\frac{102}{73}(n - 1)$ improvement of Fulek–Pach (2019), the $C_8$-free $\frac{21}{16}(n - 1)$ sub-$\frac{4}{3}$ theorem and depth-2 octagon curve, the $C_8$-free Hex-Dec Grid barrier $G_{\mathrm{HD}}(r)$ and 1-subdivided grid barrier $S_1(\boxplus_{r \times r})$, the 3-tier bicyclic generalized-thrackle dichotomy, Conway odd-cycle doubling invariants, the universal $\mathbb{F}_2$ factorization refuting Scoppetto (`arXiv:2610.17508`, §7.1, Oct 2026), and verified spherical thrackle and $\Delta X = +2$ quasi-thrackle DCEL witnesses, together with the numbered claims of the paper "Thrackles without 8-cycles" (Draft 1; see *The Draft 1 paper claims* and *Trust Boundary & External Literature Interface* below).

Every declaration in `namespace ConwayThrackle` is proved from first principles with **zero `sorry`**, **zero custom axioms**, and **zero `native_decide`** (`Lean.ofReduceBool` and `Lean.trustCompiler` absent; every public declaration audited in `Verify.lean` depends on at most `{propext, Classical.choice, Quot.sound}`).

## The Draft 1 paper claims

The modules `Interface`, `Loads3`, `FacialWords`, `RankExact`, `Reduce`, `MainBounds`, `Bicyclic`,
`FamilyG21` and `FamilyG13` formalize the numbered claims of the paper "Thrackles without
8-cycles" (Draft 1). `Claims.lean` and `ClaimsGraphs.lean` state them under their paper labels.
`Challenge.lean` restates them over Mathlib alone, with verbatim copies of every definition they
use; `Solution.lean` imports the library; and `comparator.json` lists the 14 compared theorems:
`prop_f2`, `prop_rank`, `lem_loads`, `lem_loads3`, `lem_charge`, `cor_charge`, `lem_words`,
`prop_core`, `lem_bicyclic`, `lem_reduce`, `thm_c8`, `thm_theta`, `lem_wall` and `thm_families`.

- **Cited results.** These enter only as hypotheses and are never proved here:
  - Theorem P (Pammer, computer-assisted), as `PammerTheoremP`;
  - Theorem E(i) and Theorem E(ii),(iii) with the cited parts of Lemma S (Simon, from Lovász–Pach–Szegedy and Cairns–Nikolayevsky), as `SimonNoFourCycle`, `SimonEmbedding` and `SimonLemmaS`.

  Every other step is proved in the library.
- **Scope of `thm_families`.** It covers every printed clause, including crossing-free straight-line plane drawings in `ℝ × ℝ` (`IsStraightLinePlanar`, proved in `PlanarDrawings.lean`), connectedness, bipartiteness, minimum degree, the vertex and edge counts, no 4-cycle, no 8-cycle, no `θ(2,4,8)`, the twelve-vertex property, and both limits.
- **Supporting files.** `Sanity.lean` holds the non-vacuity witnesses and the definition tests (including `K₄` planar and `K₅` non-planar witnesses). `Verify.lean` prints the axioms of every public declaration.

Generated and checked by AI systems. No human mathematician has yet refereed the proof.

## Credit & Prior-Work Attribution

- **This project's first report**: Formulated and proved Theorem 1.1 (`regimeR2b`, `fulek_pach_102_73_bound`, `fulek_pach_general_102_73`), Theorem 1.2 (`HexDecGrid`, `hexDecGrid_cycle_dichotomy`, `hexDecGrid_no_c8`, `SubdividedGrid`, `subdividedGrid_girth_ge_eight`), Theorem 1.3 (`inter_run_gap_ge_two`, `decagon_load_le_four`, `face_load_le_sub_four`, `c8_free_21_16_bound`, `c8_free_general_21_16`, `depth2_octagon_curve`), Theorem 2.1 (`odd_odd_dumbbell_crossing_obstruction`, `bicyclic_complementary_cellular_realization`, `bicyclic_census_n5_to_10`), Theorem 2.2 (`c3_disjoint_c6_is_thrackle` vs `c3_disjoint_c3_obstructed`), Theorem 3.1 (`conway_doubling_deficit_invariance`, `conwayDoubleWedge_odd_odd`, `conwayDoubleWedge_odd_even`, `conwayDoubleTheta_laws`), Theorem 3.2 (`scoppetto_B_transpose_mul_B`, `scoppetto_rank_le`), and Theorem 3.3 (`bowtie_quasi_thrackle_delta_two`, `theta333_quasi_thrackle_delta_two`).
- **Classical & Recent Literature Context**:
  - **Conway (1969), Woodall (1971)**: Formulated the Thrackle Conjecture ($m \le n$) and established cycle thrackleability ($C_k \in \mathcal{T}$ iff $k = 3$ or $k \ge 5$) and odd-cycle doubling.
  - **Lovász–Pach–Szegedy (1997), Cairns–Nikolayevsky (2000, 2009)**: Proved the cellular $\mathbb{S}^2$ / $\mathbb{R}P^2$ parity-embedding characterization of bipartite and non-bipartite generalized thrackles and the baseline bound $m \le \frac{3}{2}(n - 1)$ (`cairns_nikolayevsky_bound`, `regimeR0`).
  - **Fulek–Pach (2011 `arXiv:1002.3904`; 2019 `arXiv:1708.08037`)**: Proved uniqueness of triangles (Lemma 1), vertex-disjointness of $6$-cycles (Lemma 6), simple-cycle structure of $\le 8$-faces (Proposition 1), and non-adjacency of $(8,6)$-faces (Proposition 2), obtaining $\frac{337}{241}(n - 1)$; sharpened to $\frac{102}{73}(n - 1)$ in Theorem 1.1 under the interfaced Fulek–Pach embedding hypotheses using the exact two-edge rescue LP.
  - **Pammer (2014), Goddyn–Xu (2017, $\frac{7}{5}$), Xu (2021, $\frac{39}{28}$)**: Established non-thrackleability of $n \le 12$ bicyclic graphs and progressive $8$-face load reductions (`regimeR1`, `regimeR3`).
  - **Scoppetto (`arXiv:2610.17508`, Oct 2026)**: Proved $\frac{18}{13}(n - 1)$ (`regimeR4`), noted in §7.1 that $C_4$ still admits an $\mathbb{F}_2$ matrix model $B$, and posed the open problem whether $\operatorname{rank}_{\mathbb{F}_2}(J - I + D) \le \operatorname{rank}_{\mathbb{F}_2}(B)$ constrains edge density $m$; answered in the negative across **every** finite simple graph (including $K_4, K_5, K_{3,3}$) by Theorem 3.2.
  - **Simon (`arXiv:2610.31589`, Oct 2026) & Tomar (`doi:10.5281/zenodo.24065370`, Nov 2026)**: Independently established $m \le \lfloor \frac{4}{3}(n - 1) \rfloor$ ($n \ge 4$, `regimeR5Oct` / `regimeR5HexDec`); this project's local exclusion barriers and $C_8$-free sharpening to $\frac{21}{16}(n - 1)$ are proved in Theorems 1.2 and 1.3.

## File Layout & Formalized Results

1. **[Basic.lean](Basic.lean) — Mathlib `SimpleGraph` Crossings, Cellular Embeddings, & Spherical DCEL Witnesses**:
   - Grounds graph invariants directly in Mathlib `SimpleGraph V` (`[Fintype V] [DecidableEq V] [DecidableRel G.Adj]`): defines `edgePairs`, `vertexEdgePairs`, `adjacentEdgePairs`, `disjointEdgePairs`, `thrackleCrossings` ($X(G)$), and `disjointEdgesOf`.
   - Proves `thrackleCrossings_add_sum_choose_two` ($X(G) + \sum_v \binom{d(v)}{2} = \binom{m}{2}$), `thrackleCrossings_eq` and `thrackleCrossings_zint` ($X(G) = \binom{m}{2} - \sum_v \binom{d(v)}{2}$ in `ℕ` and `ℤ`), and `card_disjointEdgesOf` ($m + 1 - d(u) - d(v)$).
   - Defines `CellularEmbedding` with finite face index type `Face`, proving the master integer Euler-discharging bound `edge_bound_of_scaled_charge`, spherical bound `planar_edge_bound_of_scaled_charge`, rational bound `edge_bound_rat`, and `cairns_nikolayevsky_bound` ($2m \le 3(n - 1)$), with concrete witnesses `cellularC6` and `cellularC5RP2`.
   - Implements a pure-kernel spherical rotation-system / DCEL verifier (`PlanarizedDCEL`, `checkSphericalDCEL`, `validSphericalDCEL_of_check`) checking half-edge permutation/head-tail laws, connectedness $c^\times = 1$, facial cycle counts, spherical Euler formula $V^\times + F^\times = E^\times + 2$, end-to-end straight-across simple edge chains (ruling out detached segment loops), 4-valent crossing alternation, and exact pairwise crossing multiplicities, certifying `c3_is_thrackle`, `c5_is_thrackle`, `c6_is_thrackle`, and disconnected `c3_disjoint_c6_is_thrackle` ($V^\times = 36, E^\times = 63, F^\times = 29$).

2. **[DischargingLadder.lean](DischargingLadder.lean) — Theorems 1.1 & 1.3 (8-Regime LP Ladder, $\frac{102}{73}$ Bound, & $C_8$-Free $\frac{21}{16}$ Bound)**:
   - Certifies zero duality gap in `ℚ` across all 8 regimes (`Depth1LPCert.weak_duality`, `regimeR0`, `regimeR1`, `regimeR2a`, `regimeR2b`, `regimeR3`, `regimeR4`, `regimeR5Oct`, `regimeR5HexDec`, `regimeR6`) and proves the strict monotone chain `lp_ladder_strict_chain` ($\frac{21}{16} < \frac{4}{3} < \frac{18}{13} < \frac{39}{28} < \frac{102}{73} < \frac{165}{118} < \frac{337}{241} < \frac{7}{5} < \frac{3}{2}$).
   - Proves **Theorem 1.1**: integer-scaled face discharging on `FulekPachEmbedding` yields `fulek_pach_102_73_bound` ($73 m \le 102 (n - 1)$), `fulek_pach_planar_102_73_bound` ($73 m \le 102 (n - 2)$), exceptional $(6, 6)$ and $(12, 14)$ checks (`fulek_pach_exceptional_cases`), block/component induction (`fulek_pach_block_component_induction`), and at-most-one-triangle bound `fulek_pach_general_102_73` ($73 m \le 102 n - 29$).
   - Proves **Theorem 1.3**: `inter_run_gap_ge_two` on `SimpleGraph V` (excluding `HasChordedHexagon` and `HasDB66Plus1`), run-start injections `two_mul_runStarts_le_nonSix` and `sixLoad_le_mul_runStarts` on cyclic binary walks of arbitrary length $d$, `decagon_load_le_four` ($h_6(F_{10}) \le 4$, sharp via `decagonTightWalk_sharp`), `face_load_le_sub_four` ($h_6(F_d) \le d - 4$ for all $d \ge 10$, including all even $d \ge 12$), integer discharging `c8_free_21_16_bound` ($16 m \le 21 (n - 1)$), `c8_free_general_21_16` ($16 m \le 21 n - 5$ for $n \ge 4$), `multi_c3_component_slack`, exact $12$-gon slack `depth2_dodecagon_exact_slack` ($32 - 2 k_8 > 0$), and `depth2_octagon_curve` ($(182 - 16 k_8) m \le (240 - 21 k_8) (n - 1) < \frac{4}{3}(n - 1)$ for all $0 \le k_8 \le 7$).

3. **[HexDecBarrier.lean](HexDecBarrier.lean) — Theorem 1.2 ($C_8$-Free Hex-Dec Grid $G_{\mathrm{HD}}(r)$ & Subdivided Grid Barrier)**:
   - Constructs `HexDecGrid (r : ℕ) : SimpleGraph (Fin r × Fin r × Fin 6)` and proves `card_hdVert` ($6 r^2$), `card_edges_hexDecGrid` ($8 r^2 - 2 r$ for $r \ge 1$), `hexDecGrid_asymptotic_law` ($3 m + 6 r = 4 n$), and `hexDecGrid_isBipartite`.
   - Proves `hexDecGrid_cycle_dichotomy` for **all** $r$: every simple cycle either lies in a single site with length $6$ or traverses $\ge 4$ inter-site links plus $\ge 1$ internal hexagon vertex (`hdPot`) and has even length $\ge 10$; deduces `hexDecGrid_no_c3`, `hexDecGrid_no_c4`, `hexDecGrid_no_c8`, `hexDecSiteCycles_disjoint`, `hexDecGrid_hasSimpleCycle_six`, `hexDecGrid_hasSimpleCycle_ten`, and `hexDecGrid_calibration_r2_r3`.
   - Constructs `SubdividedGrid (r : ℕ) : SimpleGraph (SGVert r)` and proves `card_sgVert` ($3 r^2 - 2 r$), `card_edges_subdividedGrid` ($4 r (r - 1)$, $3 m + 4 r = 4 n$), `subdividedGrid_isBipartite`, and exact girth $8$ (`subdividedGrid_girth_ge_eight`, `subdividedGrid_hasSimpleCycle_eight`).

4. **[BicyclicAndF2.lean](BicyclicAndF2.lean) — Theorem 3.2 (Scoppetto $\mathbb{F}_2$ Refutation), Theorem 2.1, Theorem 3.1, & Theorem 3.3**:
   - Proves **Theorem 3.2** in full generality on Mathlib `SimpleGraph V` and `Matrix`: `scoppetto_B_transpose_mul_B` ($B^T B = J_m - I_m + D_G$ over `ZMod 2`), `scoppetto_rank_le` ($\operatorname{rank}(J_m - I_m + D_G) \le \operatorname{rank}(B)$), `scoppetto_rank_le_min`, and `scoppetto_nonvacuity_c4_k4_k5_k33`.
   - Proves **Theorem 2.1**: `odd_mul_odd_mod_two`, `odd_odd_dumbbell_crossing_obstruction`, `c3_disjoint_c3_obstructed`, `bicyclic_complementary_cellular_realization`, and `bicyclic_census_n5_to_10` (`38 = 28 + 10`).
   - Proves **Theorem 3.1**: `conway_doubling_deficit_invariance`, `conwayDoubleWedge_odd_odd`, `conwayDoubleWedge_odd_even`, and `conwayDoubleTheta_laws`.
   - Proves **Theorem 3.3**: `quasi_thrackle_excess_ge_two` ($\Delta X \ge +2$) and certifies minimal $1$-triple-crossing spherical DCEL witnesses `bowtie_quasi_thrackle_delta_two` ($K_1 + 2K_2$: $V^\times = 12, E^\times = 20, F^\times = 10$) and `theta333_quasi_thrackle_delta_two` ($\theta_{3,3,3}$: $V^\times = 34, E^\times = 61, F^\times = 29$).

5. **[Verify.lean](Verify.lean)** — Kernel `#check @...` and `#print axioms ...` audit of the public declarations of `ConwayThrackle`, including the paper-claim modules listed above.

## Theorem-to-Lean Mapping

| Mathematical Result (first report) | Lean Declaration(s) | Module |
|---|---|---|
| Crossing count $X(G) = \binom{m}{2} - \sum_v \binom{d(v)}{2}$ & per-edge $m + 1 - d(u) - d(v)$ | `thrackleCrossings_add_sum_choose_two`, `thrackleCrossings_eq`, `thrackleCrossings_zint`, `card_disjointEdgesOf` | [Basic.lean](Basic.lean) |
| Cellular embeddings, Euler discharging, & CN $\frac{3}{2}(n-1)$ | `CellularEmbedding`, `edge_bound_of_scaled_charge`, `cairns_nikolayevsky_bound` | [Basic.lean](Basic.lean) |
| Certified thrackle DCEL witnesses ($C_3, C_5, C_6, C_3 \sqcup C_6$) | `c3_is_thrackle`, `c5_is_thrackle`, `c6_is_thrackle`, `c3_disjoint_c6_is_thrackle` | [Basic.lean](Basic.lean) |
| 8-regime LP ladder $R_0 \dots R_6$ with zero duality gap | `Depth1LPCert.weak_duality`, `regimeR0`..`regimeR6`, `lp_ladder_strict_chain` | [DischargingLadder.lean](DischargingLadder.lean) |
| **Theorem 1.1** ($\frac{102}{73}(n-1)$ & $\frac{102n - 29}{73}$ improving Fulek–Pach 2019) | `fulek_pach_102_73_bound`, `fulek_pach_general_102_73`, `fulek_pach_exceptional_cases` | [DischargingLadder.lean](DischargingLadder.lean) |
| **Theorem 1.2** ($C_8$-free Hex-Dec Grid $G_{\mathrm{HD}}(r)$ & girth-$8$ $S_1(\boxplus_{r\times r})$) | `HexDecGrid`, `card_edges_hexDecGrid`, `hexDecGrid_cycle_dichotomy`, `hexDecGrid_no_c8`, `SubdividedGrid`, `subdividedGrid_girth_ge_eight` | [HexDecBarrier.lean](HexDecBarrier.lean) |
| **Theorem 1.3(1)** (Inter-run gap $\ge 2$, $h_6(F_{10}) \le 4$, $h_6(F_d) \le d - 4$) | `inter_run_gap_ge_two`, `decagon_load_le_four`, `face_load_le_sub_four`, `decagonTightWalk_sharp` | [DischargingLadder.lean](DischargingLadder.lean) |
| **Theorem 1.3(2)–(3)** ($C_8$-free $\frac{21}{16}(n-1)$, $\frac{21n - 5}{16}$, & depth-2 curve) | `c8_free_21_16_bound`, `c8_free_general_21_16`, `depth2_octagon_curve`, `depth2_strict_sub_four_thirds_and_primal` | [DischargingLadder.lean](DischargingLadder.lean) |
| **Theorem 2.1** (Bicyclic $\mathcal{G}$ dichotomy & odd-odd dumbbell obstruction) | `odd_odd_dumbbell_crossing_obstruction`, `bicyclic_complementary_cellular_realization`, `bicyclic_census_n5_to_10` | [BicyclicAndF2.lean](BicyclicAndF2.lean) |
| **Theorem 3.1** (Conway odd-cycle doubling deficit & bicyclic images) | `conway_doubling_deficit_invariance`, `conwayDoubleWedge_odd_odd`, `conwayDoubleWedge_odd_even`, `conwayDoubleTheta_laws` | [BicyclicAndF2.lean](BicyclicAndF2.lean) |
| **Theorem 3.2** (Universal $B^T B = J_m - I_m + D_G$ over `ZMod 2` refuting Scoppetto §7.1) | `scoppetto_B_transpose_mul_B`, `scoppetto_rank_le`, `scoppetto_rank_le_min`, `scoppetto_nonvacuity_c4_k4_k5_k33` | [BicyclicAndF2.lean](BicyclicAndF2.lean) |
| **Theorem 3.3** ($\Delta X = +2$ quasi-thrackle DCEL witnesses on $K_1 + 2K_2$ & $\theta_{3,3,3}$) | `quasi_thrackle_excess_ge_two`, `bowtie_quasi_thrackle_delta_two`, `theta333_quasi_thrackle_delta_two` | [BicyclicAndF2.lean](BicyclicAndF2.lean) |

## Trust Boundary & External Literature Interface

- **Pure-Kernel Standard Axioms Only (`allow_native_decide: false`)**: Audited by the `check-lean` gate, whose receipt is `ConwayThrackle/receipt.json` (`"allow_native_decide": false`). Every public declaration uses at most `{propext, Classical.choice, Quot.sound}` — zero `sorry`, zero `admit`, zero custom `axiom`, zero `opaque`/`unsafe`/`implemented_by`/`@[extern]`, and zero `native_decide`.
- **Topological-to-Combinatorial Literature Interface in Theorems 1.1 & 1.3**:
  - Consistent with §5 of the first report and earlier Lean thrackle formalizations, the topological Jordan-curve extraction of cellular $\mathbb{S}^2$ / $\mathbb{R}P^2$ parity embeddings from continuous thrackle drawings (Lovász–Pach–Szegedy 1997; Cairns–Nikolayevsky 2009), uniqueness of triangles and non-adjacency of $(8,6)$-faces (Fulek–Pach 2011 Lemma 1; 2019 Propositions 1–2), and non-thrackleability of $n \le 12$ bicyclic graphs including $\mathrm{DB}(6,6,+1)$ and $\mathrm{DB}(6,10,-3)$ (Pammer 2014; Simon 2026 Theorem P; Tomar 2026) are interfaced cleanly as explicit combinatorial hypotheses (`CellularEmbedding`, `FulekPachEmbedding`, ` ¬HasChordedHexagon G`, `¬HasDB66Plus1 G`, `MaxRunLe`, `C8FreeEmbedding`, `Depth2Embedding`), with non-vacuity certified by concrete inhabited witnesses.
  - All graph-theoretic constructions and cycle/girth proofs in Theorem 1.2 (`HexDecGrid r`, `SubdividedGrid r`), the $\mathbb{Z}_2$ intersection obstruction and cellular realizations in Theorem 2.1, the doubling parameter laws in Theorem 3.1, the universal `SimpleGraph V` matrix factorization in Theorem 3.2, and all six spherical thrackle / quasi-thrackle DCEL witnesses (`C_3`, `C_5`, `C_6`, `C_3 ⊔ C_6`, `K_1 + 2K_2`, `θ_{3,3,3}`) are proved unconditionally end-to-end inside Lean 4.
