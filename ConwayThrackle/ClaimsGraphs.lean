/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ConwayThrackle.Claims
public import ConwayThrackle.Bicyclic
public import ConwayThrackle.FamilyG21
public import ConwayThrackle.FamilyG13
public import ConwayThrackle.PlanarDrawings

import Mathlib.Tactic

/-!
# The graph-theoretic lemmas of the Draft 1 paper, under their paper labels

Each theorem of this module is one numbered statement of the paper, stated exactly as in the
frozen specification `Challenge.lean` and proved from the library:

* `lem_bicyclic` — Lemma `lem:bicyclic`: a connected graph with more edges than vertices
  contains a theta graph, two cycles with exactly one common vertex, or two vertex-disjoint
  cycles joined by a path.
* `lem_wall` — Lemma `lem:wall`: every cycle of the brick wall `W_r` has length `6` or at least
  `10`, and its `6`-cycles are its bricks.
* `thm_families` — Theorem `thm:families`: the families `G₂₁(r)` and `G₁₃(r)`, including every
  printed clause (connectedness, bipartiteness, crossing-free straight-line plane drawing in
  `ℝ × ℝ`, minimum degree, vertex and edge counts, excluded subgraphs, twelve-vertex property,
  and asymptotic edge-to-vertex density limits).

`twelveVertexProperty_of_witness_card` turns the families' bounds on the shapes of
`lem:bicyclic` (`G21_witness_card`, `G13_witness_card`) into the twelve-vertex property.
-/

@[expose] public section

namespace ConwayThrackle

open scoped SimpleGraph

/-- **Lemma `lem:bicyclic`.** A connected graph `K` with more edges than vertices contains, on
at most `|V(K)|` vertices, a theta graph, or two cycles with exactly one common vertex, or two
vertex-disjoint cycles joined by a path whose inner vertices lie on neither cycle. (The witness
lies in `K`, inside its vertex set `Finset.univ`; connectivity is not needed for the proof.) -/
theorem lem_bicyclic {W : Type*} [Fintype W] [DecidableEq W] (K : SimpleGraph W)
    [DecidableRel K.Adj] (hK : K.Connected) (hlt : Fintype.card W < K.edgeFinset.card) :
    BicyclicWitness K Finset.univ :=
  paper_bicyclic K hK hlt


/-- A graph in which every theta graph, figure-eight and dumbbell (`BicyclicWitness`) has at
least `13` vertices has the twelve-vertex property: a subgraph on a vertex set `S` with more
edges than vertices contains one of these shapes inside `S` (`bicyclic_of_card_lt`). -/
theorem twelveVertexProperty_of_witness_card {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (h : ∀ S : Finset V, BicyclicWitness G S → 13 ≤ S.card) : TwelveVertexProperty G := by
  intro S A hS hA hAS
  by_contra hlt
  have hW := bicyclic_of_card_lt G S A hA hAS (by omega)
  have hle : SimpleGraph.fromEdgeSet (A : Set (Sym2 V)) ≤ G := fun u v huv => by
    rw [SimpleGraph.fromEdgeSet_adj] at huv
    exact (SimpleGraph.mem_edgeSet G).mp (hA _ (Finset.mem_coe.mp huv.1))
  have := h S (bicyclicWitness_mono hle (Finset.Subset.refl S) hW)
  omega

/-- **Lemma `lem:wall`.** Every cycle of the brick wall `W_r` has length `6` or at least `10`,
and its `6`-cycles are its bricks: the vertex set of every `6`-cycle (an injective map
`Fin 6 → V` with cyclically consecutive vertices adjacent) is the set of the six points
`InBrick (2b + (y mod 2)) y` of a brick, with `b < 3r` and `y < 2r`. -/
theorem lem_wall (r : ℕ) :
    (∀ k, 3 ≤ k → SimpleGraph.cycleGraph k ⊑ brickWall r → k = 6 ∨ 10 ≤ k) ∧
    ∀ c : Fin 6 → G21Fam.BWVert r (fun _ _ => false), Function.Injective c →
      (∀ s, (brickWall r).Adj (c s) (c (cycNext (Nat.succ_pos 5) s))) →
      ∃ b y, b < 3 * r ∧ y < 2 * r ∧
        ∀ v, v ∈ Set.range c ↔ G21Fam.InBrick (2 * b + y % 2) y (G21Fam.vx v) (G21Fam.vy v) :=
  ⟨fun k hk h => (G21Fam.brickWall_lem_wall r).1 k
      ((hasSimpleCycle_iff_isContained (brickWall r) hk).mpr h),
    (G21Fam.brickWall_lem_wall r).2⟩

/-- **Theorem `thm:families`.** (i) For every `r ≥ 1` the graph `G₂₁(r)` is a connected bipartite
plane graph (admitting a crossing-free straight-line plane drawing in `ℝ × ℝ`), has minimum degree
at least `2`, `n = 32r² + 25r` vertices and `m = 42r² + 28r - 1` edges, contains no `4`-cycle and
no `8`-cycle, and every connected subgraph of it on at most `12` vertices has at most one cycle
(`TwelveVertexProperty`). (ii) For every `r ≥ 2` the graph `G₁₃(r)` is a connected bipartite plane
graph, has minimum degree at least `2`, `n = 10r² - 5r + 1` vertices and `m = 13r² - 9r + 2` edges,
contains no `4`-cycle, no `8`-cycle and no `θ(2,4,8)`, and has the twelve-vertex property. As
`r → ∞`, `m/n` tends to `21/16` for `G₂₁(r)` and to `13/10` for `G₁₃(r)`. -/
theorem thm_families :
    (∀ r : ℕ, 1 ≤ r →
      (G21 r).Connected ∧ (G21 r).IsBipartite ∧ IsStraightLinePlanar (G21 r) ∧
      MinDegreeTwo (G21 r) ∧
      Fintype.card (G21Vert r) = 32 * r ^ 2 + 25 * r ∧
      (G21 r).edgeFinset.card = 42 * r ^ 2 + 28 * r - 1 ∧
      (SimpleGraph.cycleGraph 4).Free (G21 r) ∧ (SimpleGraph.cycleGraph 8).Free (G21 r) ∧
      TwelveVertexProperty (G21 r)) ∧
    (∀ r : ℕ, 2 ≤ r →
      (G13 r).Connected ∧ (G13 r).IsBipartite ∧ IsStraightLinePlanar (G13 r) ∧
      MinDegreeTwo (G13 r) ∧
      Fintype.card (G13Vert r) = 10 * r ^ 2 - 5 * r + 1 ∧
      (G13 r).edgeFinset.card = 13 * r ^ 2 - 9 * r + 2 ∧
      (SimpleGraph.cycleGraph 4).Free (G13 r) ∧ (SimpleGraph.cycleGraph 8).Free (G13 r) ∧
      theta248.Free (G13 r) ∧ TwelveVertexProperty (G13 r)) ∧
    Filter.Tendsto
      (fun r : ℕ => ((42 * r ^ 2 + 28 * r - 1 : ℕ) : ℝ) / ((32 * r ^ 2 + 25 * r : ℕ) : ℝ))
      Filter.atTop (nhds (21 / 16)) ∧
    Filter.Tendsto
      (fun r : ℕ => ((13 * r ^ 2 - 9 * r + 2 : ℕ) : ℝ) / ((10 * r ^ 2 - 5 * r + 1 : ℕ) : ℝ))
      Filter.atTop (nhds (13 / 10)) := by
  refine ⟨fun r hr => ?_, fun r hr => ?_, tendsto_G21, tendsto_G13⟩
  · exact ⟨connected_G21 hr, isBipartite_G21 r, G21_isStraightLinePlanar r, minDegreeTwo_G21 r,
      card_G21Vert hr, card_edges_G21 hr, G21_cycleGraph4_free r, G21_cycleGraph8_free r,
      twelveVertexProperty_of_witness_card fun _ h => G21_witness_card h⟩
  · refine ⟨connected_G13 (by omega), isBipartite_G13 r, G13_isStraightLinePlanar r,
      minDegreeTwo_G13 r, card_G13Vert hr, card_edges_G13 hr, G13_cycleGraph4_free,
      G13_cycleGraph8_free, ?_,
      twelveVertexProperty_of_witness_card fun _ h => G13_witness_card h⟩
    rw [theta248_eq]
    exact G13_theta248_free

end ConwayThrackle
