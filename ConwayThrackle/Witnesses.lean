/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ConwayThrackle.Claims

import Mathlib.Tactic.Lift

/-!
# Concrete witnesses for the hypotheses of the claims

The statements of `ConwayThrackle.Claims` are parameterized by abstract data: a thrackleability
predicate with the three cited results, a cellular embedding given by facial walks with the
cited assertions of Lemma S, and the twelve-vertex property. This module exhibits distinct
concrete instances (`emptyThrackle` for `PammerTheoremP`, `SimonNoFourCycle`, and `SimonEmbedding`,
and the separate facial-walk examples `c7Walks` and `emptyWalks` for `SimonLemmaS`), together with
the counter-instances (`allThrackle`) used by the hypothesis-satisfiability witnesses and
definition tests of `ConwayThrackle.Sanity`.

* `emptyThrackle`: the predicate "has no edge". It is closed under subgraphs and satisfies the
  three cited results; every edgeless graph is thrackleable for it.
* `allThrackle`: the predicate "any graph". It satisfies none of the three cited results
  (`K_4` has `6 > 4` edges, `C_4` contains `C_4`, and `K_4` has no embedding with faces of
  degree at least `6`).
* `c7Walks`: the `7`-cycle in the projective plane, one face of degree `14`; it has the cited
  assertions of Lemma S and `C_7` has the twelve-vertex property.
* `emptyWalks`: the one-vertex graph with no face.
-/

@[expose] public section

namespace ConwayThrackle

open Finset
open scoped SimpleGraph

/-! ### Thrackleability predicates -/

/-- The thrackleability predicate "has no edge". -/
def emptyThrackle : ThrackleSetting where
  Thrackleable := fun G => ∀ u v, ¬ G.Adj u v
  of_isContained := by
    rintro V W G H ⟨f⟩ hG u v huv
    exact hG _ _ (f.toHom.map_adj huv)

/-- The thrackleability predicate "any graph". -/
def allThrackle : ThrackleSetting where
  Thrackleable := fun _ => True
  of_isContained := fun _ _ => trivial

/-- A graph containing an edge of `H` is not edgeless. -/
theorem free_bot_of_adj {α β : Type*} (H : SimpleGraph α) {a b : α} (h : H.Adj a b) :
    H.Free (⊥ : SimpleGraph β) := by
  rintro ⟨f⟩
  exact f.toHom.map_adj h

theorem natCard_edgeSet_eq_zero_of_empty {V : Type} {G : SimpleGraph V}
    (hG : ∀ u v, ¬ G.Adj u v) : Nat.card G.edgeSet = 0 := by
  rw [Nat.card_eq_zero]
  left
  refine ⟨fun ⟨e, he⟩ => ?_⟩
  induction e using Sym2.ind with
  | _ u v => exact hG u v ((SimpleGraph.mem_edgeSet (G := G)).mp he)

theorem pammer_emptyThrackle : PammerTheoremP emptyThrackle where
  edges_le_vertices := by
    intro V _ G hG _
    have h0 : Nat.card G.edgeSet = 0 := natCard_edgeSet_eq_zero_of_empty hG
    omega

theorem cycleGraph_adj_zero_one (n : ℕ) : (SimpleGraph.cycleGraph (n + 2)).Adj 0 1 := by
  rw [SimpleGraph.cycleGraph_adj]
  right
  simp

theorem noFourCycle_emptyThrackle : SimonNoFourCycle emptyThrackle where
  no_c4 := by
    rintro V G hG ⟨f⟩
    exact hG _ _ (f.toHom.map_adj (cycleGraph_adj_zero_one 2))

theorem embedding_emptyThrackle : SimonEmbedding emptyThrackle where
  embedding := by
    intro V _ G hG hconn hmin _
    obtain ⟨v⟩ := hconn.nonempty
    obtain ⟨a, _, _, ha, _⟩ := hmin v
    exact (hG v a ha).elim

theorem emptyThrackle_bot (V : Type) : emptyThrackle.Thrackleable (⊥ : SimpleGraph V) :=
  fun _ _ h => h

theorem emptyThrackle_not_top : ¬ emptyThrackle.Thrackleable (⊤ : SimpleGraph (Fin 2)) :=
  fun h => h 0 1 (by decide)

theorem cycleGraph_free_bot (n : ℕ) (β : Type) :
    (SimpleGraph.cycleGraph (n + 2)).Free (⊥ : SimpleGraph β) :=
  free_bot_of_adj _ (cycleGraph_adj_zero_one n)

theorem theta248_adj_zero_two : theta248.Adj 0 2 := by
  rw [theta248, SimpleGraph.fromRel_adj]
  decide

theorem theta248_not_adj_zero_one : ¬ theta248.Adj 0 1 := by
  rw [theta248, SimpleGraph.fromRel_adj]
  decide

theorem dumbbell662_adj_zero_one : dumbbell662.Adj 0 1 := by
  rw [dumbbell662, SimpleGraph.fromRel_adj]
  decide

theorem dumbbell662_not_adj_zero_two : ¬ dumbbell662.Adj 0 2 := by
  rw [dumbbell662, SimpleGraph.fromRel_adj]
  decide

/-! ### The complete graph `K_4` -/

theorem top4_card_edgeSet : Nat.card (⊤ : SimpleGraph (Fin 4)).edgeSet = 6 := by
  rw [Nat.card_eq_fintype_card]
  decide

theorem top4_connected : (⊤ : SimpleGraph (Fin 4)).Connected := by
  refine ⟨fun u v => ?_⟩
  by_cases h : u = v
  · subst h
    exact SimpleGraph.Reachable.refl u
  · exact SimpleGraph.Adj.reachable h

theorem top4_minDegreeTwo : MinDegreeTwo (⊤ : SimpleGraph (Fin 4)) := by
  unfold MinDegreeTwo
  decide

theorem top4_not_isCycleGraph : ¬ IsCycleGraph (⊤ : SimpleGraph (Fin 4)) := by
  rintro ⟨-, h⟩
  have h0 := h 0
  rw [Set.ncard_eq_toFinset_card'] at h0
  revert h0
  decide

theorem not_pammer_allThrackle : ¬ PammerTheoremP allThrackle := by
  intro h
  have := h.edges_le_vertices (⊤ : SimpleGraph (Fin 4)) trivial (by simp)
  rw [top4_card_edgeSet] at this
  simp at this

theorem not_noFourCycle_allThrackle : ¬ SimonNoFourCycle allThrackle := by
  intro h
  exact h.no_c4 (SimpleGraph.cycleGraph 4) trivial ⟨SimpleGraph.Copy.id _⟩

/-- `K_4` has no embedding by facial walks whose faces all have degree at least `6`: the face
degrees sum to `2 m = 12`, so there are at most `2` faces, while Euler's formula
`4 - 6 + f = χ ≥ 1` needs at least `3`. -/
theorem top4_no_embedding (E : CellularFaceWalks (⊤ : SimpleGraph (Fin 4)))
    (hS : SimonLemmaS E) : False := by
  have hsum := E.handshake
  have h6 := Finset.card_nsmul_le_sum Finset.univ E.deg 6 (fun f _ => hS.deg_ge_six f)
  simp only [Finset.card_univ, smul_eq_mul] at h6
  have heul := E.euler
  have hchi := E.chi_valid
  rw [top4_card_edgeSet] at hsum heul
  rw [Nat.card_eq_fintype_card, Fintype.card_fin] at heul
  have h12 : Fintype.card E.Face * 6 ≤ 2 * 6 := h6.trans_eq hsum
  omega

theorem not_embedding_allThrackle : ¬ SimonEmbedding allThrackle := by
  intro h
  obtain ⟨E, -, -, hS⟩ := h.embedding (⊤ : SimpleGraph (Fin 4)) trivial top4_connected
    top4_minDegreeTwo top4_not_isCycleGraph
  exact top4_no_embedding E hS

/-! ### The triangle -/

theorem top3_isCycleGraph : IsCycleGraph (⊤ : SimpleGraph (Fin 3)) := by
  refine ⟨⟨fun u v => ?_⟩, fun v => ?_⟩
  · by_cases h : u = v
    · subst h
      exact SimpleGraph.Reachable.refl u
    · exact SimpleGraph.Adj.reachable h
  · rw [Set.ncard_eq_toFinset_card']
    revert v
    decide

theorem bot1_not_minDegreeTwo : ¬ MinDegreeTwo (⊥ : SimpleGraph (Fin 1)) := by
  unfold MinDegreeTwo
  decide

theorem bot1_not_isCycleGraph : ¬ IsCycleGraph (⊥ : SimpleGraph (Fin 1)) := by
  rintro ⟨-, h⟩
  have h0 := h 0
  rw [Set.ncard_eq_toFinset_card'] at h0
  revert h0
  decide

/-! ### The twelve-vertex property -/

theorem twelveVertexProperty_bot (V : Type*) : TwelveVertexProperty (⊥ : SimpleGraph V) := by
  intro S A _ hAE _
  rcases A.eq_empty_or_nonempty with h | ⟨e, he⟩
  · simp [h]
  · exact absurd (hAE e he) (by simp)

theorem top4_not_twelveVertexProperty : ¬ TwelveVertexProperty (⊤ : SimpleGraph (Fin 4)) := by
  intro h
  have := h Finset.univ (⊤ : SimpleGraph (Fin 4)).edgeFinset (by decide)
    (fun e he => SimpleGraph.mem_edgeFinset.mp he) (fun _ _ v _ => Finset.mem_univ v)
  revert this
  decide

/-! ### The `7`-cycle in the projective plane -/

/-- The `7`-cycle on `Fin 7`: `u` is adjacent to `u + 1 (mod 7)`. -/
abbrev c7Graph : SimpleGraph (Fin 7) :=
  SimpleGraph.fromRel fun u v => v.val = (u.val + 1) % 7

/-- One face of degree `14` whose boundary walk goes twice around `C_7`; the two sides of the
edge at position `i` are the positions `i` and `i + 7`. -/
def c7Faces : FaceSystem (Fin 7) where
  Face := Unit
  instFintypeFace := inferInstance
  instDecidableEqFace := inferInstance
  deg := fun _ => 14
  deg_pos := fun _ => Nat.zero_lt_succ 13
  walk := fun _ i => ⟨i.val % 7, Nat.mod_lt _ (Nat.zero_lt_succ 6)⟩
  opp := fun p => ⟨p.1, ⟨(p.2.val + 7) % 14, Nat.mod_lt _ (Nat.zero_lt_succ 13)⟩⟩

set_option maxRecDepth 20000 in
theorem c7Faces_sideEdge_mem : ∀ p : c7Faces.Pos, c7Faces.sideEdge p ∈ c7Graph.edgeSet := by
  decide

set_option maxRecDepth 20000 in
theorem c7Faces_opp_opp : ∀ p : c7Faces.Pos, c7Faces.opp (c7Faces.opp p) = p := by
  decide

set_option maxRecDepth 20000 in
theorem c7Faces_opp_ne : ∀ p : c7Faces.Pos, c7Faces.opp p ≠ p := by
  decide

set_option maxRecDepth 20000 in
theorem c7Faces_sideEdge_opp :
    ∀ p : c7Faces.Pos, c7Faces.sideEdge (c7Faces.opp p) = c7Faces.sideEdge p := by
  decide

set_option maxRecDepth 20000 in
theorem c7Faces_two_sides : ∀ p q : c7Faces.Pos,
    c7Faces.sideEdge p = c7Faces.sideEdge q → q = p ∨ q = c7Faces.opp p := by
  decide

set_option maxRecDepth 20000 in
theorem c7Faces_covers_adj : ∀ u v : Fin 7, c7Graph.Adj u v →
    ∃ p : c7Faces.Pos, c7Faces.sideEdge p = s(u, v) := by
  decide

theorem c7_card_edgeSet : Nat.card c7Graph.edgeSet = 7 := by
  rw [Nat.card_eq_fintype_card]
  decide

/-- `C_7` embedded in the projective plane with one face of degree `14`. -/
def c7Walks : CellularFaceWalks c7Graph where
  toFaceSystem := c7Faces
  chi := 1
  chi_valid := Or.inl rfl
  sideEdge_mem := c7Faces_sideEdge_mem
  opp_opp := c7Faces_opp_opp
  opp_ne := c7Faces_opp_ne
  sideEdge_opp := c7Faces_sideEdge_opp
  two_sides := c7Faces_two_sides
  covers := by
    intro e he
    induction e using Sym2.ind with
    | _ u v => exact c7Faces_covers_adj u v ((SimpleGraph.mem_edgeSet (G := c7Graph)).mp he)
  euler := by
    rw [c7_card_edgeSet, Nat.card_eq_fintype_card]
    decide

theorem c7Walks_deg (f : c7Walks.Face) : c7Walks.deg f = 14 := rfl

set_option maxRecDepth 20000 in
theorem c7Faces_no_return : ∀ (f : c7Faces.Face) (i : Fin (c7Faces.deg f)),
    c7Faces.walk f (cycPrev (c7Faces.deg_pos f) i) ≠
      c7Faces.walk f (cycNext (c7Faces.deg_pos f) i) := by
  decide

theorem simonLemmaS_c7Walks : SimonLemmaS c7Walks where
  deg_even := fun _ => ⟨7, rfl⟩
  deg_ge_six := fun _ => (by decide : 6 ≤ 14)
  short_simple := fun _ h => absurd h (by decide : ¬ (14 ≤ 12))
  no_return := c7Faces_no_return
  hex_disjoint := fun _ _ h => absurd h (by decide : ¬ (14 = 6))

/-- The endpoint `u` of an edge `s(u, u + 1)` of `C_7` (symmetric in its two arguments). -/
def c7Tail (u v : Fin 7) : Fin 7 :=
  if v.val = (u.val + 1) % 7 then u else if u.val = (v.val + 1) % 7 then v else min u v

theorem c7Tail_comm : ∀ u v : Fin 7, c7Tail u v = c7Tail v u := by
  decide

theorem c7Tail_mem : ∀ u v : Fin 7, c7Tail u v = u ∨ c7Tail u v = v := by
  decide

set_option maxRecDepth 20000 in
theorem c7Tail_inj : ∀ u v u' v' : Fin 7, c7Graph.Adj u v → c7Graph.Adj u' v' →
    c7Tail u v = c7Tail u' v' → s(u, v) = s(u', v') := by
  decide +kernel

/-- The map sending an edge `s(u, u + 1)` of `C_7` to `u`. -/
def c7TailSym : Sym2 (Fin 7) → Fin 7 :=
  Sym2.lift ⟨c7Tail, c7Tail_comm⟩

theorem twelveVertexProperty_c7 : TwelveVertexProperty c7Graph := by
  intro S A _ hAE hAS
  have hmaps : ∀ e ∈ A, c7TailSym e ∈ S := by
    intro e he
    induction e using Sym2.ind with
    | _ u v =>
      show c7Tail u v ∈ S
      rcases c7Tail_mem u v with h | h
      · rw [h]
        exact hAS _ he u (Sym2.mem_mk_left u v)
      · rw [h]
        exact hAS _ he v (Sym2.mem_mk_right u v)
  have hinj : Set.InjOn c7TailSym (A : Set (Sym2 (Fin 7))) := by
    intro e he e' he' heq
    induction e using Sym2.ind with
    | _ u v =>
      induction e' using Sym2.ind with
      | _ u' v' =>
        exact c7Tail_inj u v u' v' ((SimpleGraph.mem_edgeSet (G := c7Graph)).mp (hAE _ he))
          ((SimpleGraph.mem_edgeSet (G := c7Graph)).mp (hAE _ he')) heq
  exact Finset.card_le_card_of_injOn c7TailSym (fun e he => hmaps e he) hinj

theorem c7Walks_word (i : Fin 14) : c7Walks.word () i = false := rfl

/-! ### The one-vertex graph with no face -/

/-- The one-vertex graph `K_1` with the empty face system (`n = 1`, `m = 0`, no face,
`χ = 1`). -/
def emptyWalks : CellularFaceWalks (⊥ : SimpleGraph (Fin 1)) where
  Face := Empty
  instFintypeFace := inferInstance
  instDecidableEqFace := inferInstance
  deg := fun f => f.elim
  deg_pos := fun f => f.elim
  walk := fun f => f.elim
  opp := fun p => p.1.elim
  chi := 1
  chi_valid := Or.inl rfl
  sideEdge_mem := fun p => p.1.elim
  opp_opp := fun p => p.1.elim
  opp_ne := fun p => p.1.elim
  sideEdge_opp := fun p => p.1.elim
  two_sides := fun p => p.1.elim
  covers := by
    intro e he
    simp at he
  euler := by
    have h1 : Nat.card (⊥ : SimpleGraph (Fin 1)).edgeSet = 0 :=
      natCard_edgeSet_eq_zero_of_empty fun _ _ h => h
    rw [h1, Nat.card_eq_fintype_card]
    decide

theorem simonLemmaS_emptyWalks : SimonLemmaS emptyWalks where
  deg_even := fun f => f.elim
  deg_ge_six := fun f => f.elim
  short_simple := fun f => f.elim
  no_return := fun f => f.elim
  hex_disjoint := fun f => f.elim

/-! ### Small facts used by the definition tests -/

theorem zmod2_ne_add_one : ∀ x : ZMod 2, x ≠ x + 1 := by
  decide

/-- An edgeless graph is never connected with minimum degree two. -/
theorem emptyThrackle_core_vacuous {V : Type} (G : SimpleGraph V)
    (hG : emptyThrackle.Thrackleable G) (hc : G.Connected) (hm : MinDegreeTwo G) : False := by
  obtain ⟨v⟩ := hc.nonempty
  obtain ⟨a, _, _, ha, _⟩ := hm v
  exact hG v a ha

end ConwayThrackle
