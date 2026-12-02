/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ConwayThrackle.MainBounds
public import ConwayThrackle.RankExact

import Mathlib.Tactic

/-!
# The numbered claims of the Draft 1 paper, under their paper labels

Each theorem of this module is one numbered statement of the paper, stated exactly as in the
frozen specification `Challenge.lean` and proved from the library:

* `prop_f2`, `prop_rank` — Propositions `prop:f2` and `prop:rank` (ranks over `ZMod 2`);
* `lem_loads`, `lem_loads3` — the load bounds for cyclic words;
* `lem_charge`, `cor_charge` — the face-charge lemma and its three instances;
* `lem_words` — runs and gaps of facial words, from the cited assertions of Lemma S;
* `prop_core` — the core bounds for a cellular embedding with the cited properties of
  Lemma S, the twelve-vertex property and no `8`-cycle;
* `lem_reduce` — the reduction from connected graphs of minimum degree at least `2` that are
  not cycles to all graphs with `n ≥ 5`;
* `thm_c8`, `thm_theta` — the main theorems, for an abstract thrackleability predicate and the
  three cited results Theorem P, Theorem E(i) and Theorem E(ii),(iii) with Lemma S.

The excluded graphs `θ(2,4,8)` and `DB(6,6,2)` appear here as `theta248` and `dumbbell662`,
built with `SimpleGraph.fromRel` from the edge lists of `ConwayThrackle.Interface`; they are
equal to the graphs `theta248Graph` and `db662Graph` used in the proofs.
-/

@[expose] public section

namespace ConwayThrackle

open Finset Matrix
open scoped SimpleGraph

/-! ### The excluded graphs -/

set_option maxRecDepth 20000 in
theorem theta248_adj_iff : ∀ u v : Fin 13, theta248.Adj u v ↔ theta248Graph.Adj u v := by
  intro u v
  rw [theta248, SimpleGraph.fromRel_adj]
  show _ ↔ edgeListAdjBool 13 theta248Edges u v = true
  revert u v
  decide

set_option maxRecDepth 20000 in
theorem dumbbell662_adj_iff : ∀ u v : Fin 13, dumbbell662.Adj u v ↔ db662Graph.Adj u v := by
  intro u v
  rw [dumbbell662, SimpleGraph.fromRel_adj]
  show _ ↔ edgeListAdjBool 13 db662Edges u v = true
  revert u v
  decide

theorem theta248_eq : theta248 = theta248Graph :=
  SimpleGraph.ext (funext fun u => funext fun v => propext (theta248_adj_iff u v))

theorem dumbbell662_eq : dumbbell662 = db662Graph :=
  SimpleGraph.ext (funext fun u => funext fun v => propext (dumbbell662_adj_iff u v))

/-! ### Linear algebra over `ZMod 2` -/

/-- **Proposition `prop:f2`.** For every finite simple graph, Scoppetto's matrix `B` satisfies
`Bᵀ B = J - I + D` over `ZMod 2`, hence `rank (J - I + D) ≤ rank B`. -/
theorem prop_f2 {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    (scoppettoB G)ᵀ * scoppettoB G = scoppettoJ G - 1 + scoppettoD G ∧
    (scoppettoJ G - 1 + scoppettoD G).rank ≤ (scoppettoB G).rank :=
  paper_f2_identity G

/-- **Proposition `prop:rank`.** With `m ≥ 1` edges and `p = sameParityCount G`,
`rank (J - I + D) = m - p + 1` if `p ≥ 1`, and `m - 1` or `m` (for `m` odd or even) if
`p = 0`; `rank B = m - c + rank [B_v χ_1 ⋯ B_v χ_c]`, where `c` is the number of components of
the disjoint-edge graph; and if that graph is connected, `rank B = m` when some degree is odd
and `rank B = m - 1` otherwise. -/
theorem prop_rank {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hm : 1 ≤ G.edgeFinset.card) :
    ((scoppettoJ G - 1 + scoppettoD G).rank =
      if 1 ≤ sameParityCount G then G.edgeFinset.card - sameParityCount G + 1
      else if G.edgeFinset.card % 2 = 1 then G.edgeFinset.card - 1 else G.edgeFinset.card) ∧
    ((scoppettoB G).rank = G.edgeFinset.card -
      Fintype.card (disjointEdgeGraph G).ConnectedComponent + (componentIncidence G).rank) ∧
    ((disjointEdgeGraph G).Connected →
      (scoppettoB G).rank =
        if ∃ v, Odd (G.degree v) then G.edgeFinset.card else G.edgeFinset.card - 1) :=
  paper_rank G hm

/-! ### Cyclic words -/

/-- **Lemma `lem:loads`.** A cyclic binary word of length `d` with gaps at least `2` and `h`
ones satisfies: `h ≤ 4` if `d = 10` and runs are at most `2`; `h ≤ d - 4` if `d ≥ 10` and runs
are at most `6`; `h ≤ 3` if `d = 10` and runs are at most `1`; `h ≤ 6` if `d = 12` and runs are
at most `3`. -/
theorem lem_loads :
    (∀ isSix : Fin 10 → Bool, NoUnitGap (d := 10) (Nat.zero_lt_succ 9) isSix →
      MaxRunLe (d := 10) (Nat.zero_lt_succ 9) 2 isSix → sixLoad isSix ≤ 4) ∧
    (∀ (d : ℕ) (hd : 10 ≤ d) (isSix : Fin d → Bool),
      NoUnitGap (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 9) hd) isSix →
      MaxRunLe (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 9) hd) 6 isSix →
      sixLoad isSix ≤ d - 4) ∧
    (∀ isSix : Fin 10 → Bool, NoUnitGap (d := 10) (Nat.zero_lt_succ 9) isSix →
      MaxRunLe (d := 10) (Nat.zero_lt_succ 9) 1 isSix → sixLoad isSix ≤ 3) ∧
    (∀ isSix : Fin 12 → Bool, NoUnitGap (d := 12) (Nat.zero_lt_succ 11) isSix →
      MaxRunLe (d := 12) (Nat.zero_lt_succ 11) 3 isSix → sixLoad isSix ≤ 6) :=
  paper_word_loads

/-- **Lemma `lem:loads3`.** A cyclic binary word of length `d` with gaps at least `3` and `h`
ones satisfies: `h ≤ 2` if `d = 10` and runs are at most `1`; `h ≤ 6` if `d = 12` and runs are
at most `3`; `h ≤ d - 6` if `d ≥ 14` and runs are at most `6`. -/
theorem lem_loads3 :
    (∀ isSix : Fin 10 → Bool, NoUnitGap (d := 10) (Nat.zero_lt_succ 9) isSix →
      NoDoubleGap (d := 10) (Nat.zero_lt_succ 9) isSix →
      MaxRunLe (d := 10) (Nat.zero_lt_succ 9) 1 isSix → sixLoad isSix ≤ 2) ∧
    (∀ isSix : Fin 12 → Bool, NoUnitGap (d := 12) (Nat.zero_lt_succ 11) isSix →
      NoDoubleGap (d := 12) (Nat.zero_lt_succ 11) isSix →
      MaxRunLe (d := 12) (Nat.zero_lt_succ 11) 3 isSix → sixLoad isSix ≤ 6) ∧
    (∀ (d : ℕ) (hd : 14 ≤ d) (isSix : Fin d → Bool),
      NoUnitGap (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 13) hd) isSix →
      NoDoubleGap (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 13) hd) isSix →
      MaxRunLe (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 13) hd) 6 isSix →
      sixLoad isSix ≤ d - 6) :=
  paper_word_loads3

/-! ### Face charge -/

/-- **Lemma `lem:charge` (face charge).** If `Q ≤ 6P + 6T` and every face of degree `d ≥ 10`
with `h` six-edges satisfies `Q + T h ≤ P d`, then `(Q - 2P) m ≤ Q (n - χ)`. -/
theorem lem_charge (E : LoadedEmbedding) (P T Q : ℕ) (hhex : Q ≤ 6 * P + 6 * T)
    (hface : ∀ f, 10 ≤ E.faceDeg f → Q + T * E.sixEdges f ≤ P * E.faceDeg f) :
    ((Q : ℤ) - 2 * P) * E.m ≤ Q * ((E.n : ℤ) - E.chi) :=
  paper_loaded_bound E P T Q hhex hface

/-- **Corollary `cor:charge`.** The three instances `16 m ≤ 21 (n - χ)`,
`10 m ≤ 13 (n - χ)` and `7 m ≤ 9 (n - χ)` of the face-charge lemma, under the load bounds of
`lem_loads` and `lem_loads3`. -/
theorem cor_charge (E : LoadedEmbedding) :
    ((∀ f, E.faceDeg f = 10 → E.sixEdges f ≤ 4) →
      (∀ f, 12 ≤ E.faceDeg f → E.sixEdges f ≤ E.faceDeg f - 4) →
      16 * (E.m : ℤ) ≤ 21 * ((E.n : ℤ) - E.chi)) ∧
    ((∀ f, E.faceDeg f = 10 → E.sixEdges f ≤ 3) →
      (∀ f, E.faceDeg f = 12 → E.sixEdges f ≤ 6) →
      (∀ f, 14 ≤ E.faceDeg f → E.sixEdges f ≤ E.faceDeg f - 4) →
      10 * (E.m : ℤ) ≤ 13 * ((E.n : ℤ) - E.chi)) ∧
    ((∀ f, E.faceDeg f = 10 → E.sixEdges f ≤ 2) →
      (∀ f, E.faceDeg f = 12 → E.sixEdges f ≤ 6) →
      (∀ f, 14 ≤ E.faceDeg f → E.sixEdges f ≤ E.faceDeg f - 6) →
      7 * (E.m : ℤ) ≤ 9 * ((E.n : ℤ) - E.chi)) :=
  paper_face_charge E

/-! ### Facial words and the core -/

/-- **Lemma `lem:words` (runs and gaps).** For a cellular embedding with the cited assertions of
Lemma S of a graph with the twelve-vertex property, and a face `f` of degree `d ≥ 10`:
(i) consecutive six-edges have the same hexagon across them, and runs are at most `6`;
(ii) gaps are at least `2`; (iii) if `d = 10`, runs are at most `2`; (iv) without `θ(2,4,8)`,
runs are at most `1` when `d = 10` and at most `3` when `d = 12`; (v) without `DB(6,6,2)`, no
gap has length exactly `2`. -/
theorem lem_words {V : Type*} {G : SimpleGraph V} {E : CellularFaceWalks G}
    (hS : SimonLemmaS E) (h12 : TwelveVertexProperty G) (f : E.Face) (hf : 10 ≤ E.deg f) :
    ((∀ i, E.word f i = true → E.word f (cycNext (E.deg_pos f) i) = true →
        E.across ⟨f, i⟩ = E.across ⟨f, cycNext (E.deg_pos f) i⟩) ∧
      MaxRunLe (E.deg_pos f) 6 (E.word f)) ∧
    NoUnitGap (E.deg_pos f) (E.word f) ∧
    (E.deg f = 10 → MaxRunLe (E.deg_pos f) 2 (E.word f)) ∧
    (theta248.Free G →
      (E.deg f = 10 → MaxRunLe (E.deg_pos f) 1 (E.word f)) ∧
      (E.deg f = 12 → MaxRunLe (E.deg_pos f) 3 (E.word f))) ∧
    (dumbbell662.Free G → NoDoubleGap (E.deg_pos f) (E.word f)) := by
  rw [theta248_eq, dumbbell662_eq]
  exact paper_words hS h12 f hf

/-- **Proposition `prop:core`, for the cited embedding.** For a cellular embedding, with Euler
characteristic `χ`, of a graph `G` with the cited properties of Lemma S, the twelve-vertex
property and no `8`-cycle: `16 m ≤ 21 (n - χ)`; without `θ(2,4,8)`, `10 m ≤ 13 (n - χ)`;
without `θ(2,4,8)` and `DB(6,6,2)`, `7 m ≤ 9 (n - χ)`. (`paper_core` derives the statement for
a thrackleable graph from Theorem P and Theorem E with Lemma S.) -/
theorem prop_core {V : Type*} [Finite V] {G : SimpleGraph V} (E : CellularFaceWalks G)
    (hS : SimonLemmaS E) (h12 : TwelveVertexProperty G)
    (hC8 : (SimpleGraph.cycleGraph 8).Free G) :
    16 * (Nat.card G.edgeSet : ℤ) ≤ 21 * ((Nat.card V : ℤ) - E.chi) ∧
    (theta248.Free G →
      10 * (Nat.card G.edgeSet : ℤ) ≤ 13 * ((Nat.card V : ℤ) - E.chi)) ∧
    (theta248.Free G → dumbbell662.Free G →
      7 * (Nat.card G.edgeSet : ℤ) ≤ 9 * ((Nat.card V : ℤ) - E.chi)) := by
  rw [theta248_eq, dumbbell662_eq]
  exact core_bounds E hS h12 hC8

/-! ### The reduction and the main theorems -/

/-- **Lemma `lem:reduce`.** Let `𝒢` be a class of thrackleable graphs closed under subgraphs and
`5/4 ≤ c ≤ 4/3`. If every connected graph in `𝒢` of minimum degree at least `2` that is not a
cycle satisfies `m ≤ c (n - 1)`, then every graph in `𝒢` with `n ≥ 5` vertices does. -/
theorem lem_reduce (T : ThrackleSetting) (hE : SimonNoFourCycle T)
    (Mem : {V : Type} → SimpleGraph V → Prop)
    (hthr : ∀ {V : Type} (G : SimpleGraph V), Mem G → T.Thrackleable G)
    (hsub : ∀ {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}, H ⊑ G → Mem G → Mem H)
    (c : ℚ) (hc1 : 5 / 4 ≤ c) (hc2 : c ≤ 4 / 3)
    (hcore : ∀ {V : Type} [Finite V] (G : SimpleGraph V), Mem G → G.Connected →
      MinDegreeTwo G → ¬ IsCycleGraph G →
      (Nat.card G.edgeSet : ℚ) ≤ c * ((Nat.card V : ℚ) - 1))
    {V : Type} [Finite V] (G : SimpleGraph V) (hG : Mem G) (hn : 5 ≤ Nat.card V) :
    (Nat.card G.edgeSet : ℚ) ≤ c * ((Nat.card V : ℚ) - 1) :=
  paper_reduce T hE Mem hthr hsub c hc1 hc2 hcore G hG hn

/-- **Theorem `thm:c8`.** A thrackleable graph with `n ≥ 5` vertices, `m` edges and no
`8`-cycle satisfies `16 m ≤ 21 (n - 1)`, that is `m ≤ ⌊21 (n - 1) / 16⌋`. The cited inputs are
Theorem P, Theorem E(i) and Theorem E(ii),(iii) with Lemma S. -/
theorem thm_c8 (T : ThrackleSetting) (hP : PammerTheoremP T) (hE4 : SimonNoFourCycle T)
    (hE : SimonEmbedding T) {V : Type} [Finite V] (G : SimpleGraph V)
    (hG : T.Thrackleable G) (hn : 5 ≤ Nat.card V)
    (hC8 : (SimpleGraph.cycleGraph 8).Free G) :
    16 * Nat.card G.edgeSet ≤ 21 * (Nat.card V - 1) ∧
      Nat.card G.edgeSet ≤ 21 * (Nat.card V - 1) / 16 :=
  paper_c8 T hP hE4 hE G hG hn hC8

/-- **Theorem `thm:theta`.** A thrackleable graph with `n ≥ 5` vertices and `m` edges that
contains neither an `8`-cycle nor `θ(2,4,8)` satisfies `10 m ≤ 13 (n - 1)`; if it also contains
no `DB(6,6,2)`, then `7 m ≤ 9 (n - 1)`. The cited inputs are those of `thm_c8`. -/
theorem thm_theta (T : ThrackleSetting) (hP : PammerTheoremP T) (hE4 : SimonNoFourCycle T)
    (hE : SimonEmbedding T) {V : Type} [Finite V] (G : SimpleGraph V)
    (hG : T.Thrackleable G) (hn : 5 ≤ Nat.card V)
    (hC8 : (SimpleGraph.cycleGraph 8).Free G) (hθ : theta248.Free G) :
    10 * Nat.card G.edgeSet ≤ 13 * (Nat.card V - 1) ∧
      (dumbbell662.Free G → 7 * Nat.card G.edgeSet ≤ 9 * (Nat.card V - 1)) := by
  rw [theta248_eq] at hθ
  rw [dumbbell662_eq]
  exact paper_theta T hP hE4 hE G hG hn hC8 hθ

end ConwayThrackle
