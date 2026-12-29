/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ConwayThrackle

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Hypothesis-satisfiability witnesses, parameter checks, and definition tests for `Challenge.lean`

1. Across the 15 binder-bearing tracked declarations of `Challenge.lean` (`lem_loads`, `lem_loads3`,
   and `thm_families` are closed propositions), provides 9 hypothesis-satisfiability witnesses
   (`prop_rank`, `lem_charge`, `lem_words`, `prop_core`, `lem_reduce`, `thm_c8`, `thm_theta`,
   `lem_bicyclic`, `bwAdj_symm`) and 6 parameter/binder-inhabitation checks (`prop_f2`,
   `cor_charge`, `lem_wall`, `adjB_symm`, `adjB_irrefl`, and `bwAdj_irrefl`, which instantiates
   only the marking and coordinates of `BWAdj.irrefl'` because self-adjacency is impossible by
   design). `ConwayThrackle.Witnesses` supplies distinct models for the literature interfaces: the
   edgeless model `emptyThrackle` (for `lem_reduce`, `thm_c8`, `thm_theta`), the separate
   facial-walk examples `c7Walks` (`lem_words`) and `emptyWalks` (`prop_core`), and the face data
   `loadedWitnessRP2` (`lem_charge`, `cor_charge`).
2. Selected affirmative and negative definition tests (64 affirmative and 64 negative statements
   when classified by the full propositions) cover the graph, matrix, cyclic-word, facial-walk,
   subgraph, family, and straight-line planarity definitions of `Challenge.lean`, including tests
   on `K_4`, `C_4`, and short cyclic words (scalar `CellularEmbedding` has no separate
   positive/negative test pair in this module, and `LoadedEmbedding` is covered by the
   inhabitation witnesses above).
-/

public section

namespace ConwayThrackle.Sanity

open ConwayThrackle
open scoped SimpleGraph

/-! ### Hypothesis-satisfiability and binder-inhabitation checks -/

theorem prop_f2_nonvacuous :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : SimpleGraph V)
      (_ : DecidableRel G.Adj), True :=
  ⟨Fin 1, inferInstance, inferInstance, ⊥, inferInstance, trivial⟩

theorem prop_rank_nonvacuous :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : SimpleGraph V)
      (_ : DecidableRel G.Adj) (_ : 1 ≤ G.edgeFinset.card), True :=
  ⟨Fin 2, inferInstance, inferInstance, ⊤, inferInstance, by decide, trivial⟩

theorem lem_charge_nonvacuous :
    ∃ (E : LoadedEmbedding) (P T Q : ℕ) (_ : Q ≤ 6 * P + 6 * T)
      (_ : ∀ f, 10 ≤ E.faceDeg f → Q + T * E.sixEdges f ≤ P * E.faceDeg f), True :=
  ⟨loadedWitnessRP2, 0, 0, 0, Nat.zero_le _, fun _ _ => by simp, trivial⟩

theorem cor_charge_nonvacuous : ∃ (_ : LoadedEmbedding), True :=
  ⟨loadedWitnessRP2, trivial⟩

theorem lem_words_nonvacuous :
    ∃ (V : Type) (G : SimpleGraph V) (E : CellularFaceWalks G) (_ : SimonLemmaS E)
      (_ : TwelveVertexProperty G) (f : E.Face) (_ : 10 ≤ E.deg f), True :=
  ⟨Fin 7, c7Graph, c7Walks, simonLemmaS_c7Walks, twelveVertexProperty_c7, (),
    (by decide : 10 ≤ 14), trivial⟩

theorem prop_core_nonvacuous :
    ∃ (V : Type) (_ : Finite V) (G : SimpleGraph V) (E : CellularFaceWalks G)
      (_ : SimonLemmaS E) (_ : TwelveVertexProperty G)
      (_ : (SimpleGraph.cycleGraph 8).Free G), True :=
  ⟨Fin 1, inferInstance, ⊥, emptyWalks, simonLemmaS_emptyWalks, twelveVertexProperty_bot _,
    cycleGraph_free_bot 6 _, trivial⟩

theorem lem_reduce_nonvacuous :
    ∃ (T : ThrackleSetting) (_ : SimonNoFourCycle T)
      (Mem : {V : Type} → SimpleGraph V → Prop)
      (_ : ∀ {V : Type} (G : SimpleGraph V), Mem G → T.Thrackleable G)
      (_ : ∀ {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}, H ⊑ G → Mem G → Mem H)
      (c : ℚ) (_ : 5 / 4 ≤ c) (_ : c ≤ 4 / 3)
      (_ : ∀ {V : Type} [Finite V] (G : SimpleGraph V), Mem G → G.Connected →
        MinDegreeTwo G → ¬ IsCycleGraph G →
        (Nat.card G.edgeSet : ℚ) ≤ c * ((Nat.card V : ℚ) - 1))
      (V : Type) (_ : Finite V) (G : SimpleGraph V) (_ : Mem G) (_ : 5 ≤ Nat.card V), True :=
  ⟨emptyThrackle, noFourCycle_emptyThrackle, @ThrackleSetting.Thrackleable emptyThrackle,
    fun _ h => h, fun hHG h => emptyThrackle.of_isContained hHG h, 5 / 4, le_refl _,
    by norm_num, fun G hG hc hm _ => (emptyThrackle_core_vacuous G hG hc hm).elim,
    Fin 5, inferInstance, ⊥, emptyThrackle_bot _, by simp, trivial⟩

theorem thm_c8_nonvacuous :
    ∃ (T : ThrackleSetting) (_ : PammerTheoremP T) (_ : SimonNoFourCycle T)
      (_ : SimonEmbedding T) (V : Type) (_ : Finite V) (G : SimpleGraph V)
      (_ : T.Thrackleable G) (_ : 5 ≤ Nat.card V)
      (_ : (SimpleGraph.cycleGraph 8).Free G), True :=
  ⟨emptyThrackle, pammer_emptyThrackle, noFourCycle_emptyThrackle, embedding_emptyThrackle,
    Fin 5, inferInstance, ⊥, emptyThrackle_bot _, by simp, cycleGraph_free_bot 6 _, trivial⟩

theorem thm_theta_nonvacuous :
    ∃ (T : ThrackleSetting) (_ : PammerTheoremP T) (_ : SimonNoFourCycle T)
      (_ : SimonEmbedding T) (V : Type) (_ : Finite V) (G : SimpleGraph V)
      (_ : T.Thrackleable G) (_ : 5 ≤ Nat.card V)
      (_ : (SimpleGraph.cycleGraph 8).Free G) (_ : theta248.Free G), True :=
  ⟨emptyThrackle, pammer_emptyThrackle, noFourCycle_emptyThrackle, embedding_emptyThrackle,
    Fin 5, inferInstance, ⊥, emptyThrackle_bot _, by simp, cycleGraph_free_bot 6 _,
    free_bot_of_adj _ theta248_adj_zero_two, trivial⟩

/-! ### Pairs of edges, on `K_4` (`6` edges, `15` pairs, `12` sharing a vertex) -/

theorem vertexEdgePairs_k4 : (vertexEdgePairs k4Graph 0).card = 3 := by
  decide

theorem vertexEdgePairs_k4_ne : (vertexEdgePairs k4Graph 0).card ≠ 4 := by
  decide

theorem edgePairs_k4 : (edgePairs k4Graph).card = 15 := by
  decide

theorem edgePairs_k4_ne : (edgePairs k4Graph).card ≠ 6 := by
  decide

theorem adjacentEdgePairs_k4 : (adjacentEdgePairs k4Graph).card = 12 := by
  decide

theorem adjacentEdgePairs_k4_ne : (adjacentEdgePairs k4Graph).card ≠ 15 := by
  decide

theorem disjointEdgePairs_k4 : (disjointEdgePairs k4Graph).card = 3 := by
  decide

theorem disjointEdgePairs_k4_ne : (disjointEdgePairs k4Graph).card ≠ 0 := by
  decide

theorem disjointEdgePairSubtype_k4 : Fintype.card (DisjointEdgePairSubtype k4Graph) = 3 := by
  rw [card_disjointEdgePairSubtype]
  decide

theorem disjointEdgePairSubtype_k4_ne :
    Fintype.card (DisjointEdgePairSubtype k4Graph) ≠ 2 := by
  rw [card_disjointEdgePairSubtype]
  decide

/-! ### Scoppetto's matrices, on `K_4` -/

theorem scoppettoBv_k4 : scoppettoBv k4Graph 0 ⟨s(0, 1), by decide⟩ = 1 := by
  decide

theorem scoppettoBv_k4_ne : scoppettoBv k4Graph 2 ⟨s(0, 1), by decide⟩ ≠ 1 := by
  decide

theorem scoppettoBc_k4 :
    scoppettoBc k4Graph ⟨{s(0, 1), s(2, 3)}, by decide⟩ ⟨s(0, 1), by decide⟩ = 1 := by
  decide

theorem scoppettoBc_k4_ne :
    scoppettoBc k4Graph ⟨{s(0, 1), s(2, 3)}, by decide⟩ ⟨s(0, 2), by decide⟩ ≠ 1 := by
  decide

theorem scoppettoB_k4 : scoppettoB k4Graph (Sum.inl 0) ⟨s(0, 1), by decide⟩ = 1 := by
  decide

theorem scoppettoB_k4_ne : scoppettoB k4Graph (Sum.inl 2) ⟨s(0, 1), by decide⟩ ≠ 1 := by
  decide

theorem scoppettoJ_eq_one (e f : k4Graph.edgeSet) : scoppettoJ k4Graph e f = 1 :=
  rfl

theorem scoppettoJ_ne_zero (e f : k4Graph.edgeSet) : scoppettoJ k4Graph e f ≠ 0 := by
  show (1 : ZMod 2) ≠ 0
  decide

theorem edgeDegSum_k4 : edgeDegSum k4Graph ⟨s(0, 1), by decide⟩ = 6 := by
  decide

theorem edgeDegSum_k4_ne : edgeDegSum k4Graph ⟨s(0, 1), by decide⟩ ≠ 4 := by
  decide

theorem scoppettoD_k4 :
    scoppettoD k4Graph ⟨s(0, 1), by decide⟩ ⟨s(0, 1), by decide⟩ = 1 := by
  decide

theorem scoppettoD_k4_ne :
    scoppettoD k4Graph ⟨s(0, 1), by decide⟩ ⟨s(2, 3), by decide⟩ ≠ 1 := by
  decide

/-! ### The disjoint-edge graph and `sameParityCount` -/

theorem sameParityCount_c4' : sameParityCount c4Graph = 4 :=
  sameParityCount_c4

theorem sameParityCount_c4_ne : sameParityCount c4Graph ≠ 0 := by
  rw [sameParityCount_c4]
  decide

theorem disjointEdgeGraph_k4 :
    (disjointEdgeGraph k4Graph).Adj ⟨s(0, 1), by decide⟩ ⟨s(2, 3), by decide⟩ := by
  decide

theorem disjointEdgeGraph_k4_ne :
    ¬ (disjointEdgeGraph k4Graph).Adj ⟨s(0, 1), by decide⟩ ⟨s(1, 2), by decide⟩ := by
  decide

theorem componentIncidence_apply (v : Fin 4)
    (K : (disjointEdgeGraph k4Graph).ConnectedComponent) :
    componentIncidence k4Graph v K =
      ∑ e ∈ Finset.univ.filter (fun e => e ∈ K.supp), scoppettoBv k4Graph v e :=
  rfl

theorem componentIncidence_ne (v : Fin 4)
    (K : (disjointEdgeGraph k4Graph).ConnectedComponent) :
    componentIncidence k4Graph v K ≠ componentIncidence k4Graph v K + 1 :=
  zmod2_ne_add_one _

/-! ### Cyclic words -/

theorem cycNext_three : cycNext (d := 3) (Nat.zero_lt_succ 2) 2 = 0 := by
  decide

theorem cycNext_three_ne : cycNext (d := 3) (Nat.zero_lt_succ 2) 2 ≠ 2 := by
  decide

theorem cycPrev_three : cycPrev (d := 3) (Nat.zero_lt_succ 2) 0 = 2 := by
  decide

theorem cycPrev_three_ne : cycPrev (d := 3) (Nat.zero_lt_succ 2) 0 ≠ 0 := by
  decide

theorem cycShift_three : cycShift (d := 3) (Nat.zero_lt_succ 2) 1 4 = 2 := by
  decide

theorem cycShift_three_ne : cycShift (d := 3) (Nat.zero_lt_succ 2) 1 4 ≠ 1 := by
  decide

theorem sixLoad_one : sixLoad (fun i : Fin 3 => decide (i = 0)) = 1 := by
  decide

theorem sixLoad_ne : sixLoad (fun _ : Fin 3 => true) ≠ 2 := by
  decide

theorem noUnitGap_all_true : NoUnitGap (d := 3) (Nat.zero_lt_succ 2) (fun _ => true) := by
  unfold NoUnitGap
  decide

theorem not_noUnitGap : ¬ NoUnitGap (d := 3) (Nat.zero_lt_succ 2) (fun i => decide (i ≠ 1)) := by
  unfold NoUnitGap
  decide

theorem maxRunLe_all_false : MaxRunLe (d := 3) (Nat.zero_lt_succ 2) 0 (fun _ => false) := by
  unfold MaxRunLe
  decide

theorem not_maxRunLe : ¬ MaxRunLe (d := 3) (Nat.zero_lt_succ 2) 2 (fun _ => true) := by
  unfold MaxRunLe
  decide

theorem noDoubleGap_all_true : NoDoubleGap (d := 3) (Nat.zero_lt_succ 2) (fun _ => true) := by
  unfold NoDoubleGap
  decide

theorem not_noDoubleGap :
    ¬ NoDoubleGap (d := 4) (Nat.zero_lt_succ 3) (fun i => decide (i = 0 ∨ i = 3)) := by
  unfold NoDoubleGap
  decide

/-! ### Graph predicates and the excluded graphs -/

theorem minDegreeTwo_k4 : MinDegreeTwo (⊤ : SimpleGraph (Fin 4)) :=
  top4_minDegreeTwo

theorem not_minDegreeTwo_k1 : ¬ MinDegreeTwo (⊥ : SimpleGraph (Fin 1)) :=
  bot1_not_minDegreeTwo

theorem isCycleGraph_k3 : IsCycleGraph (⊤ : SimpleGraph (Fin 3)) :=
  top3_isCycleGraph

theorem not_isCycleGraph_k4 : ¬ IsCycleGraph (⊤ : SimpleGraph (Fin 4)) :=
  top4_not_isCycleGraph

theorem twelveVertexProperty_c7' : TwelveVertexProperty c7Graph :=
  twelveVertexProperty_c7

theorem not_twelveVertexProperty_k4 : ¬ TwelveVertexProperty (⊤ : SimpleGraph (Fin 4)) :=
  top4_not_twelveVertexProperty

theorem theta248Edges_mem : (0, 2) ∈ theta248Edges := by
  decide

theorem theta248Edges_not_mem : (0, 1) ∉ theta248Edges := by
  decide

theorem db662Edges_mem : (0, 12) ∈ db662Edges := by
  decide

theorem db662Edges_not_mem : (0, 2) ∉ db662Edges := by
  decide

theorem theta248_adj : theta248.Adj 0 2 :=
  theta248_adj_zero_two

theorem theta248_not_adj : ¬ theta248.Adj 0 1 :=
  theta248_not_adj_zero_one

theorem dumbbell662_adj : dumbbell662.Adj 0 1 :=
  dumbbell662_adj_zero_one

theorem dumbbell662_not_adj : ¬ dumbbell662.Adj 0 2 :=
  dumbbell662_not_adj_zero_two

/-! ### Facial walks and Lemma S -/

theorem faceSystem_deg_c7 : FaceSystem.deg c7Faces () = 14 :=
  rfl

theorem faceSystem_deg_ne_zero (F : FaceSystem (Fin 1)) (f : F.Face) : F.deg f ≠ 0 :=
  (F.deg_pos f).ne'

theorem pos_c7 : ∃ p : FaceSystem.Pos c7Faces, p.2.val = 13 :=
  ⟨⟨(), ⟨13, by decide⟩⟩, rfl⟩

theorem not_pos_c7 : ¬ ∃ p : FaceSystem.Pos c7Faces, 14 ≤ p.2.val := by
  rintro ⟨⟨f, i⟩, hi⟩
  have h := i.isLt
  change i.val < 14 at h
  change 14 ≤ i.val at hi
  omega

theorem sideEdge_c7 : FaceSystem.sideEdge c7Faces ⟨(), ⟨1, by decide⟩⟩ = s(0, 1) := by
  decide

theorem sideEdge_c7_ne : FaceSystem.sideEdge c7Faces ⟨(), ⟨1, by decide⟩⟩ ≠ s(1, 2) := by
  decide

theorem across_c7 : FaceSystem.across c7Faces ⟨(), ⟨0, by decide⟩⟩ = () :=
  rfl

theorem across_ne (F : FaceSystem (Fin 1)) (p : F.Pos) :
    (F.across p, (0 : ℕ)) ≠ ((F.opp p).1, 1) := fun h =>
  absurd (congrArg Prod.snd h) (by decide : ¬ ((0 : ℕ) = 1))

theorem word_c7 : FaceSystem.word c7Walks.toFaceSystem () (0 : Fin 14) = false :=
  c7Walks_word 0

theorem word_c7_ne : FaceSystem.word c7Walks.toFaceSystem () (0 : Fin 14) ≠ true := by
  rw [word_c7]
  decide

theorem cellularFaceWalks_c7 : ∃ E : CellularFaceWalks c7Graph, E.chi = 1 :=
  ⟨c7Walks, rfl⟩

theorem cellularFaceWalks_chi_ne {V : Type} {G : SimpleGraph V} (E : CellularFaceWalks G) :
    E.chi ≠ 3 := fun h => by
  rcases E.chi_valid with h' | h' <;> omega

theorem simonLemmaS_c7 : SimonLemmaS c7Walks :=
  simonLemmaS_c7Walks

theorem simonLemmaS_no_square {V : Type} {G : SimpleGraph V} (E : CellularFaceWalks G)
    (f : E.Face) (hf : E.deg f = 4) (hS : SimonLemmaS E) : False := by
  have := hS.deg_ge_six f
  omega

/-! ### Thrackleability and the cited results -/

theorem thrackleable_bot : ThrackleSetting.Thrackleable emptyThrackle (⊥ : SimpleGraph (Fin 5)) :=
  emptyThrackle_bot _

theorem not_thrackleable_top :
    ¬ ThrackleSetting.Thrackleable emptyThrackle (⊤ : SimpleGraph (Fin 2)) :=
  emptyThrackle_not_top

theorem pammer_empty : PammerTheoremP emptyThrackle :=
  pammer_emptyThrackle

theorem not_pammer_all : ¬ PammerTheoremP allThrackle :=
  not_pammer_allThrackle

theorem noFourCycle_empty : SimonNoFourCycle emptyThrackle :=
  noFourCycle_emptyThrackle

theorem not_noFourCycle_all : ¬ SimonNoFourCycle allThrackle :=
  not_noFourCycle_allThrackle

theorem embedding_empty : SimonEmbedding emptyThrackle :=
  embedding_emptyThrackle

theorem not_embedding_all : ¬ SimonEmbedding allThrackle :=
  not_embedding_allThrackle


/-! ### Subgraphs with two cycles (`lem:bicyclic`) -/

theorem lem_bicyclic_nonvacuous :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (K : SimpleGraph W)
      (_ : DecidableRel K.Adj) (_ : K.Connected) (_ : Fintype.card W < K.edgeFinset.card),
      True :=
  ⟨Fin 4, inferInstance, inferInstance, ⊤, inferInstance, top4_connected,
    by first | decide | decide +kernel | simp [SimpleGraph.card_edgeFinset_top_eq_card_choose_two],
    trivial⟩

/-- The edge `0 1` of `K_4` is a path with one edge. -/
theorem graphPath_top : Nonempty (GraphPath (⊤ : SimpleGraph (Fin 4)) 1) := by
  refine ⟨⟨![0, 1], ?_, ?_⟩⟩
  all_goals first
    | decide
    | decide +kernel
    | (intro i j h; fin_cases i <;> fin_cases j <;> simp_all)
    | (intro i; fin_cases i <;> simp)

/-- The empty graph has no path with an edge. -/
theorem not_graphPath_bot : ¬ Nonempty (GraphPath (⊥ : SimpleGraph (Fin 4)) 1) := by
  rintro ⟨P⟩
  exact absurd (P.adj 0) (by simp)

/-- The triangle `K_3` is a cycle with three edges. -/
theorem graphCycle_top : Nonempty (GraphCycle (⊤ : SimpleGraph (Fin 3)) 3) := by
  refine ⟨⟨Nat.le_refl 3, ![0, 1, 2], ?_, ?_⟩⟩
  all_goals first
    | decide
    | decide +kernel
    | (intro i j h; fin_cases i <;> fin_cases j <;> simp_all)
    | (intro i; fin_cases i <;> simp [cycNext])

/-- A cycle has distinct vertices, so `K_3` has no cycle with four edges. -/
theorem not_graphCycle_top_four : ¬ Nonempty (GraphCycle (⊤ : SimpleGraph (Fin 3)) 4) := by
  rintro ⟨C⟩
  exact absurd (Fintype.card_le_of_injective C.vert C.inj) (by simp)

/-- The paths `0 1`, `0 2 1` and `0 3 1` of `K_4` form a theta graph. -/
theorem hasThetaIn_top : HasThetaIn (⊤ : SimpleGraph (Fin 4)) Finset.univ := by
  refine ⟨1, 2, 2, ⟨![0, 1], ?_, ?_⟩, ⟨![0, 2, 1], ?_, ?_⟩, ⟨![0, 3, 1], ?_, ?_⟩, ?_⟩
  all_goals first
    | decide
    | decide +kernel
    | (intro i j h; fin_cases i <;> fin_cases j <;> simp_all)
    | (intro i; fin_cases i <;> simp)

/-- The empty graph contains no theta graph. -/
theorem not_hasThetaIn_bot : ¬ HasThetaIn (⊥ : SimpleGraph (Fin 4)) Finset.univ := by
  rintro ⟨a, b, c, P, Q, R, ha, -⟩
  exact absurd (P.adj ⟨0, by omega⟩) (by simp)

/-- The triangles `0 1 2` and `0 3 4` of `K_5` share exactly the vertex `0`. -/
theorem hasEightIn_top : HasEightIn (⊤ : SimpleGraph (Fin 5)) Finset.univ := by
  refine ⟨3, 3, ⟨Nat.le_refl 3, ![0, 1, 2], ?_, ?_⟩, ⟨Nat.le_refl 3, ![0, 3, 4], ?_, ?_⟩, 0, 0,
    ?_, ?_, fun _ => Finset.mem_univ _, fun _ => Finset.mem_univ _⟩
  all_goals first
    | decide
    | decide +kernel
    | (intro i j h; fin_cases i <;> fin_cases j <;> simp_all)
    | (intro i; fin_cases i <;> simp [cycNext])

/-- The empty graph contains no two cycles. -/
theorem not_hasEightIn_bot : ¬ HasEightIn (⊥ : SimpleGraph (Fin 4)) Finset.univ := by
  rintro ⟨k₁, k₂, C₁, -⟩
  exact absurd (C₁.adj ⟨0, by have := C₁.three_le; omega⟩) (by simp)

/-- The triangles `0 1 2` and `3 4 5` of `K_6`, joined by the edge `0 3`, form a dumbbell. -/
theorem hasDumbbellIn_top : HasDumbbellIn (⊤ : SimpleGraph (Fin 6)) Finset.univ := by
  refine ⟨3, 3, 1, ⟨Nat.le_refl 3, ![0, 1, 2], ?_, ?_⟩, ⟨Nat.le_refl 3, ![3, 4, 5], ?_, ?_⟩,
    ⟨![0, 3], ?_, ?_⟩, Nat.le_refl 1, ?_, ?_, ?_, ?_, fun _ => Finset.mem_univ _,
    fun _ => Finset.mem_univ _, fun _ => Finset.mem_univ _⟩
  all_goals first
    | decide
    | decide +kernel
    | exact Set.mem_range.mpr ⟨0, by decide⟩
    | exact Set.mem_range.mpr ⟨0, rfl⟩
    | (intro t h1 h2; exact absurd h2 (by omega))
    | (intro i j h; fin_cases i <;> fin_cases j <;> simp_all)
    | (intro i; fin_cases i <;> simp [cycNext])

/-- The empty graph contains no dumbbell. -/
theorem not_hasDumbbellIn_bot : ¬ HasDumbbellIn (⊥ : SimpleGraph (Fin 4)) Finset.univ := by
  rintro ⟨k₁, k₂, l, C₁, -⟩
  exact absurd (C₁.adj ⟨0, by have := C₁.three_le; omega⟩) (by simp)

/-- `K_4` contains one of the shapes of `lem:bicyclic` (a theta graph). -/
theorem bicyclicWitness_top : BicyclicWitness (⊤ : SimpleGraph (Fin 4)) Finset.univ :=
  Or.inl hasThetaIn_top

/-- The empty graph contains none of the shapes of `lem:bicyclic`. -/
theorem not_bicyclicWitness_bot : ¬ BicyclicWitness (⊥ : SimpleGraph (Fin 4)) Finset.univ :=
  fun h => h.elim not_hasThetaIn_bot fun h => h.elim not_hasEightIn_bot not_hasDumbbellIn_bot


/-! ### The brick wall and the families `G₂₁(r)`, `G₁₃(r)` (`lem:wall`, `thm:families`) -/

theorem lem_wall_nonvacuous : ∃ (_ : ℕ), True :=
  ⟨1, trivial⟩

/-- `(0, 0)` is a point of the brick wall `W_1`. -/
theorem wallPt_origin : G21Fam.WallPt 1 0 0 := by
  first | decide | (unfold G21Fam.WallPt; omega)

/-- The corner `(7, 0)` is cut off `W_1`. -/
theorem not_wallPt_corner : ¬ G21Fam.WallPt 1 7 0 := by
  first | decide | (unfold G21Fam.WallPt; omega)

/-- At a marked point, the attachment vertex in direction `4` has index `4`. -/
theorem port_marked : G21Fam.port (fun _ _ => true) 0 0 4 = 4 := by
  first | decide | rfl

/-- At an unmarked point, every attachment vertex has index `0`. -/
theorem port_unmarked_ne : G21Fam.port (fun _ _ => false) 0 0 4 ≠ 4 := by
  first | decide | simp [G21Fam.port]

/-- `W_1` has a vertex. -/
theorem bwVert_nonempty : Nonempty (G21Fam.BWVert 1 (fun _ _ => false)) :=
  ⟨G21Fam.ptV 0 0 (by first | decide | (unfold G21Fam.WallPt; omega))⟩

/-- `W_0` has no vertex. -/
theorem not_bwVert_zero : ¬ Nonempty (G21Fam.BWVert 0 (fun _ _ => false)) := by
  rintro ⟨v⟩
  have h := v.2.1
  unfold G21Fam.WallPt at h
  first | omega | (simp only [not_and] at h; omega)

/-- The vertex `(1, 0, 0)` of `W_1` has `x`-coordinate `1`. -/
theorem vx_ptV : G21Fam.vx (G21Fam.ptV (r := 1) (bl := fun _ _ => false) 1 0 (by decide)) = 1 :=
  rfl

/-- The vertex `(1, 0, 0)` of `W_1` does not have `x`-coordinate `0`. -/
theorem vx_ptV_ne :
    G21Fam.vx (G21Fam.ptV (r := 1) (bl := fun _ _ => false) 1 0 (by decide)) ≠ 0 := by
  first | decide | exact ne_of_eq_of_ne vx_ptV (by decide)

/-- The vertex `(1, 1, 0)` of `W_1` has `y`-coordinate `1`. -/
theorem vy_ptV : G21Fam.vy (G21Fam.ptV (r := 1) (bl := fun _ _ => false) 1 1 (by decide)) = 1 :=
  rfl

/-- The vertex `(1, 1, 0)` of `W_1` does not have `y`-coordinate `0`. -/
theorem vy_ptV_ne :
    G21Fam.vy (G21Fam.ptV (r := 1) (bl := fun _ _ => false) 1 1 (by decide)) ≠ 0 := by
  first | decide | exact ne_of_eq_of_ne vy_ptV (by decide)

/-- The vertex `(2, 0, 3)` of the blow-up of `W_1` at every point has hexagon index `3`. -/
theorem vk_mkV :
    G21Fam.vk (G21Fam.mkV (r := 1) (bl := fun _ _ => true) 2 0 3 (by decide) (by decide)
      (Or.inr rfl)) = 3 :=
  rfl

/-- A vertex `(x, y, 0)` has hexagon index `0`, not `1`. -/
theorem vk_ptV_ne :
    G21Fam.vk (G21Fam.ptV (r := 1) (bl := fun _ _ => false) 1 0 (by decide)) ≠ 1 := by
  first | decide | exact (by decide : (0 : ℕ) ≠ 1)

/-- `(0, 0)` and `(1, 0)` are joined by a horizontal edge of `W_r`. -/
theorem bwAdj_horizontal : G21Fam.BWAdj (fun _ _ => false) 0 0 0 1 0 0 := by
  first | decide | (unfold G21Fam.BWAdj; simp [G21Fam.port])

/-- No vertex is adjacent to itself. -/
theorem not_bwAdj_self : ¬ G21Fam.BWAdj (fun _ _ => false) 0 0 0 0 0 0 := by
  first | decide | (unfold G21Fam.BWAdj; simp [G21Fam.port])

/-- Hypothesis satisfiability of `BWAdj.symm'`: its hypothesis holds at the edge `bwAdj_horizontal`. -/
theorem bwAdj_symm_nonvacuous :
    ∃ (bl : ℕ → ℕ → Bool) (x : ℕ) (y : ℕ) (k : ℕ) (x' : ℕ) (y' : ℕ) (k' : ℕ)
      (_ : G21Fam.BWAdj bl x y k x' y' k'), True :=
  ⟨fun _ _ => false, 0, 0, 0, 1, 0, 0, bwAdj_horizontal, trivial⟩

/-- Binder inhabitation check for `BWAdj.irrefl'`: its parameters can be instantiated. -/
theorem bwAdj_irrefl_nonvacuous : ∃ (bl : ℕ → ℕ → Bool) (x : ℕ) (y : ℕ) (k : ℕ), True :=
  ⟨fun _ _ => false, 0, 0, 0, trivial⟩

/-- The edge from `(0, 0)` to `(1, 0)` of the blow-up of `W_1` at no point. -/
theorem blowWall_adj_horizontal :
    (G21Fam.blowWall 1 (fun _ _ => false)).Adj (G21Fam.ptV 0 0 (by decide))
      (G21Fam.ptV 1 0 (by decide)) :=
  bwAdj_horizontal

/-- The blow-up has no loop. -/
theorem not_blowWall_adj_self :
    ¬ (G21Fam.blowWall 1 (fun _ _ => false)).Adj (G21Fam.ptV 0 0 (by decide))
      (G21Fam.ptV 0 0 (by decide)) :=
  SimpleGraph.irrefl _

/-- The white point `(2, 0)` (`2 + 3 · 0 ≢ 0 mod 6`) is blown up in `G₂₁(r)`. -/
theorem blown21_two_zero : G21Fam.blown21 2 0 = true := by
  first | decide | rfl

/-- The white point `(0, 0)` (`0 + 3 · 0 ≡ 0 mod 6`) is not blown up. -/
theorem blown21_origin_ne : G21Fam.blown21 0 0 ≠ true := by
  first | decide | simp [G21Fam.blown21]

/-- The edge from `(0, 0)` to `(1, 0)` of the brick wall `W_1`. -/
theorem brickWall_adj_horizontal :
    (brickWall 1).Adj (G21Fam.ptV 0 0 (by decide)) (G21Fam.ptV 1 0 (by decide)) :=
  bwAdj_horizontal

/-- The brick wall has no loop. -/
theorem not_brickWall_adj_self :
    ¬ (brickWall 1).Adj (G21Fam.ptV 0 0 (by decide)) (G21Fam.ptV 0 0 (by decide)) :=
  SimpleGraph.irrefl _

/-- `G₂₁(1)` has `32 + 25 = 57` vertices. -/
theorem card_G21Vert_one : Fintype.card (G21Vert 1) = 57 := by
  rw [card_G21Vert (le_refl 1)]
  norm_num

/-- `G₂₁(1)` does not have `56` vertices. -/
theorem card_G21Vert_one_ne : Fintype.card (G21Vert 1) ≠ 56 := by
  rw [card_G21Vert_one]
  decide

/-- `G₂₁(1)` is connected. -/
theorem G21_one_connected : (G21 1).Connected :=
  connected_G21 (le_refl 1)

/-- `G₂₁(1)` contains no `4`-cycle. -/
theorem not_cycleGraph4_le_G21 : ¬ (SimpleGraph.cycleGraph 4 ⊑ G21 1) :=
  G21_cycleGraph4_free 1

/-- `(1, 1)` is one of the six points of the brick with lower left corner `(0, 0)`. -/
theorem inBrick_one_one : G21Fam.InBrick 0 0 1 1 := by
  first | (unfold G21Fam.InBrick; decide) | (unfold G21Fam.InBrick; omega)

/-- `(3, 0)` is not a point of the brick with lower left corner `(0, 0)`. -/
theorem not_inBrick_three : ¬ G21Fam.InBrick 0 0 3 0 := by
  first | (unfold G21Fam.InBrick; decide) | (unfold G21Fam.InBrick; omega)

/-- `G₁₃(2)` has `10 · 4 - 5 · 2 + 1 = 31` vertices. -/
theorem card_G13Vert_two : Fintype.card (G13Vert 2) = 31 := by
  rw [card_G13Vert (le_refl 2)]
  norm_num

/-- `G₁₃(2)` does not have `30` vertices. -/
theorem card_G13Vert_two_ne : Fintype.card (G13Vert 2) ≠ 30 := by
  rw [card_G13Vert_two]
  decide

/-- `equivSum` sends the hexagon vertex `q_t(i, j)` to `(i, j, t)` in the first summand. -/
theorem equivSum_hx : G13Vert.equivSum 1 (G13Vert.hx 0 0 0) = Sum.inl (0, 0, 0) :=
  rfl

/-- `equivSum` keeps the index `t` of a hexagon vertex. -/
theorem equivSum_hx_ne : G13Vert.equivSum 1 (G13Vert.hx 0 0 0) ≠ Sum.inl (0, 0, 1) := by
  first | decide | simp [G13Vert.equivSum]

/-- Consecutive vertices `q₀`, `q₁` of a hexagon are adjacent. -/
theorem adjB_hexagon : G13Fam.adjB 1 (G13Vert.hx 0 0 0) (G13Vert.hx 0 0 1) = true := by
  first | decide | rfl

/-- The vertices `q₀`, `q₂` of a hexagon are not adjacent. -/
theorem adjB_hexagon_ne : G13Fam.adjB 1 (G13Vert.hx 0 0 0) (G13Vert.hx 0 0 2) ≠ true := by
  first | decide | simp [G13Fam.adjB]

/-- Binder inhabitation check for `adjB_symm`: `G₁₃(1)` has vertices. -/
theorem adjB_symm_nonvacuous : ∃ (r : ℕ) (u : G13Vert r) (v : G13Vert r), True :=
  ⟨1, G13Vert.hx 0 0 0, G13Vert.hx 0 0 1, trivial⟩

/-- Binder inhabitation check for `adjB_irrefl`: `G₁₃(1)` has a vertex. -/
theorem adjB_irrefl_nonvacuous : ∃ (r : ℕ) (v : G13Vert r), True :=
  ⟨1, G13Vert.hx 0 0 0, trivial⟩

/-- `G₁₃(2)` is connected. -/
theorem G13_two_connected : (G13 2).Connected :=
  connected_G13 (by norm_num)

/-- `G₁₃(2)` contains no `4`-cycle. -/
theorem not_cycleGraph4_le_G13 : ¬ (SimpleGraph.cycleGraph 4 ⊑ G13 2) :=
  G13_cycleGraph4_free

/-! ### Plane straight-line drawings (`IsPlaneDrawing`, `IsStraightLinePlanar`) -/

/-- `k4PlanarPos` is a crossing-free straight-line plane drawing of `K₄`. -/
theorem isPlaneDrawing_k4 : IsPlaneDrawing (⊤ : SimpleGraph (Fin 4)) k4PlanarPos :=
  k4_isPlaneDrawing

/-- The unit-square drawing of `K₄` has crossing diagonals, so it is not a plane drawing. -/
theorem not_isPlaneDrawing_k4_square :
    ¬ IsPlaneDrawing (⊤ : SimpleGraph (Fin 4)) k4SquarePos :=
  not_k4_square_isPlaneDrawing

/-- `K₄` admits a crossing-free straight-line plane drawing. -/
theorem isStraightLinePlanar_k4 : IsStraightLinePlanar (⊤ : SimpleGraph (Fin 4)) :=
  k4_isStraightLinePlanar

/-- `K₅` admits no crossing-free straight-line plane drawing. -/
theorem not_isStraightLinePlanar_k5 : ¬ IsStraightLinePlanar (⊤ : SimpleGraph (Fin 5)) :=
  not_k5_isStraightLinePlanar

end ConwayThrackle.Sanity
