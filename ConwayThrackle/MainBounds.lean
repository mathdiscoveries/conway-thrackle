/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ConwayThrackle.FacialWords
public import ConwayThrackle.Reduce

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.SplitIfs

/-!
# The edge bounds `21/16`, `13/10` and `9/7` (Proposition `prop:core`, Theorems `thm:c8` and
`thm:theta` of the Draft 1 paper)

The statements are parameterized by an abstract notion of thrackleability
(`ThrackleSetting`) and by the three cited results of the paper, each an atomic structure of
`ConwayThrackle.Interface`:

* `PammerTheoremP` — Theorem P (Pammer, Observation 5.16, as stated by Simon,
  arXiv:2610.31589v2, Theorem P; computer-assisted);
* `SimonNoFourCycle` — Theorem E(i) (arXiv:2610.31589v2, Theorem 2(i));
* `SimonEmbedding` — Theorem E(ii),(iii) with the cited assertions of Lemma S
  (arXiv:2610.31589v2, Theorem 2 and the proof of Lemmas 4 and 5).

Every other step is proved: the twelve-vertex property from Theorem P (below), the facial
words, loads and face charge (`ConwayThrackle.FacialWords`, `ConwayThrackle.Loads3`,
`ConwayThrackle.PaperDraft1`), and the reduction from the core to all graphs
(`ConwayThrackle.Reduce`).
-/

@[expose] public section

namespace ConwayThrackle

open Finset
open scoped SimpleGraph

/-- The Euler characteristic used in Proposition `prop:core`: `2` for a bipartite graph (an
embedding in the sphere) and `1` otherwise (a parity embedding in the projective plane). -/
noncomputable def coreChi {V : Type*} (G : SimpleGraph V) : ℕ := by
  classical exact if G.IsBipartite then 2 else 1

/-- **The twelve-vertex property** (paper, Section 3, after Theorem P). If Theorem P holds,
then every subgraph of a thrackleable graph with at most `12` vertices has at most as many
edges as vertices: the subgraph is thrackleable because thrackleability passes to subgraphs. -/
theorem twelveVertexProperty_of_pammer (T : ThrackleSetting) (hP : PammerTheoremP T)
    {V : Type} (G : SimpleGraph V) (hG : T.Thrackleable G) : TwelveVertexProperty G := by
  classical
  intro S A hS hAE hAS
  let H : SimpleGraph S :=
    { Adj := fun x y => x ≠ y ∧ s(x.1, y.1) ∈ A
      symm := ⟨fun x y h => ⟨h.1.symm, by rw [Sym2.eq_swap]; exact h.2⟩⟩
      loopless := ⟨fun x h => h.1 rfl⟩ }
  have hcopy : H ⊑ G := by
    refine ⟨⟨⟨Subtype.val, fun {x y} h => ?_⟩, Subtype.val_injective⟩⟩
    exact (SimpleGraph.mem_edgeSet (G := G)).mp (hAE _ h.2)
  have hthr : T.Thrackleable H := T.of_isContained hcopy hG
  have hcardS : Nat.card S = S.card := by simp
  have hle := hP.edges_le_vertices H hthr (by rw [hcardS]; exact hS)
  rw [hcardS] at hle
  -- every edge of `A` is the image of an edge of `H`
  have hsub : A ⊆ H.edgeFinset.image (Sym2.map Subtype.val) := by
    intro e he
    induction e using Sym2.ind with
    | _ u v =>
      have huv : u ≠ v := by
        have hG' := (SimpleGraph.mem_edgeSet (G := G)).mp (hAE _ he)
        exact G.ne_of_adj hG'
      have hu : u ∈ S := hAS _ he u (Sym2.mem_mk_left u v)
      have hv : v ∈ S := hAS _ he v (Sym2.mem_mk_right u v)
      rw [Finset.mem_image]
      refine ⟨s(⟨u, hu⟩, ⟨v, hv⟩), ?_, by simp⟩
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
      exact ⟨fun h => huv (congrArg Subtype.val h), he⟩
  calc A.card ≤ (H.edgeFinset.image (Sym2.map Subtype.val)).card := Finset.card_le_card hsub
    _ ≤ H.edgeFinset.card := Finset.card_image_le
    _ = Nat.card H.edgeSet := by
      rw [SimpleGraph.edgeFinset_card, Nat.card_eq_fintype_card]
    _ ≤ S.card := hle

/-- **Proposition `prop:core` (the core).** Let `G` be a connected thrackleable graph with
`n` vertices and `m` edges, of minimum degree at least `2`, that is not a cycle and contains no
`8`-cycle. Put `χ = 2` if `G` is bipartite and `χ = 1` otherwise. Then `16 m ≤ 21 (n - χ)`.
If `G` contains no `θ(2,4,8)`, then `10 m ≤ 13 (n - χ)`; if it contains neither `θ(2,4,8)`
nor `DB(6,6,2)`, then `7 m ≤ 9 (n - χ)`. The cited inputs are Theorem P and Theorem E with
Lemma S. -/
theorem paper_core (T : ThrackleSetting) (hP : PammerTheoremP T) (hE : SimonEmbedding T)
    {V : Type} [Finite V] (G : SimpleGraph V) (hG : T.Thrackleable G) (hconn : G.Connected)
    (hmin : MinDegreeTwo G) (hcyc : ¬ IsCycleGraph G)
    (hC8 : (SimpleGraph.cycleGraph 8).Free G) :
    16 * (Nat.card G.edgeSet : ℤ) ≤ 21 * ((Nat.card V : ℤ) - coreChi G) ∧
    (theta248Graph.Free G →
      10 * (Nat.card G.edgeSet : ℤ) ≤ 13 * ((Nat.card V : ℤ) - coreChi G)) ∧
    (theta248Graph.Free G → db662Graph.Free G →
      7 * (Nat.card G.edgeSet : ℤ) ≤ 9 * ((Nat.card V : ℤ) - coreChi G)) := by
  classical
  obtain ⟨E, hbip, hnbip, hS⟩ := hE.embedding G hG hconn hmin hcyc
  have hchi : E.chi = coreChi G := by
    unfold coreChi
    by_cases hb : G.IsBipartite
    · rw [if_pos hb]; exact hbip hb
    · rw [if_neg hb]; exact hnbip hb
  have h12 := twelveVertexProperty_of_pammer T hP G hG
  have hcore := core_bounds E hS h12 hC8
  rw [hchi] at hcore
  exact hcore

theorem coreChi_ge_one {V : Type*} (G : SimpleGraph V) : 1 ≤ coreChi G := by
  classical
  unfold coreChi
  split_ifs <;> omega

/-- The rational form of a core bound `a m ≤ b (n - χ)` with `χ ≥ 1`. -/
theorem rat_bound_of_core {a b m n χ : ℕ} (ha : 0 < a) (hχ : 1 ≤ χ)
    (h : (a : ℤ) * m ≤ b * ((n : ℤ) - χ)) :
    (m : ℚ) ≤ ((b : ℚ) / a) * ((n : ℚ) - 1) := by
  have hb : (0 : ℤ) ≤ b := by positivity
  have h1 : (a : ℤ) * m ≤ b * ((n : ℤ) - 1) := by
    have : (b : ℤ) * ((n : ℤ) - χ) ≤ b * ((n : ℤ) - 1) := by
      apply mul_le_mul_of_nonneg_left _ hb
      have : (1 : ℤ) ≤ χ := by exact_mod_cast hχ
      linarith
    linarith
  have h2 : (a : ℚ) * m ≤ b * ((n : ℚ) - 1) := by exact_mod_cast h1
  have ha' : (0 : ℚ) < a := by exact_mod_cast ha
  rw [div_mul_eq_mul_div, le_div_iff₀ ha']
  linarith

/-- The natural-number form `a m ≤ b (n - 1)` of a rational bound `m ≤ (b / a) (n - 1)`,
`n ≥ 1`. -/
theorem nat_bound_of_rat {a b m n : ℕ} (ha : 0 < a) (hn : 1 ≤ n)
    (h : (m : ℚ) ≤ ((b : ℚ) / a) * ((n : ℚ) - 1)) : a * m ≤ b * (n - 1) := by
  have ha' : (0 : ℚ) < a := by exact_mod_cast ha
  rw [div_mul_eq_mul_div, le_div_iff₀ ha'] at h
  have hcast : ((n - 1 : ℕ) : ℚ) = (n : ℚ) - 1 := by
    rw [Nat.cast_sub hn, Nat.cast_one]
  have : ((a * m : ℕ) : ℚ) ≤ ((b * (n - 1) : ℕ) : ℚ) := by
    push_cast
    rw [hcast]
    linarith
  exact_mod_cast this

/-- The class of thrackleable graphs that contain none of the graphs `H₁, …` listed by the
predicate `Excl` is closed under subgraphs. -/
theorem free_of_isContained {V W U : Type} {G : SimpleGraph V} {H : SimpleGraph W}
    {F : SimpleGraph U} (hHG : H ⊑ G) (hF : F.Free G) : F.Free H :=
  fun h => hF (h.trans hHG)

/-- Common shape of the three end-to-end bounds: a coefficient `b / a ∈ [5/4, 4/3]` obtained
from a core bound on a class of thrackleable graphs closed under subgraphs. -/
theorem bound_of_core_class (T : ThrackleSetting) (hE4 : SimonNoFourCycle T)
    (Mem : {V : Type} → SimpleGraph V → Prop)
    (hthr : ∀ {V : Type} (G : SimpleGraph V), Mem G → T.Thrackleable G)
    (hsub : ∀ {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}, H ⊑ G → Mem G → Mem H)
    (a b : ℕ) (ha : 0 < a) (hc1 : (5 / 4 : ℚ) ≤ (b : ℚ) / a) (hc2 : (b : ℚ) / a ≤ 4 / 3)
    (hcore : ∀ {V : Type} [Finite V] (G : SimpleGraph V), Mem G → G.Connected →
      MinDegreeTwo G → ¬ IsCycleGraph G →
      (a : ℤ) * Nat.card G.edgeSet ≤ b * ((Nat.card V : ℤ) - coreChi G))
    {V : Type} [Finite V] (G : SimpleGraph V) (hG : Mem G) (hn : 5 ≤ Nat.card V) :
    a * Nat.card G.edgeSet ≤ b * (Nat.card V - 1) := by
  have hrat := paper_reduce T hE4 Mem hthr hsub ((b : ℚ) / a) hc1 hc2
    (fun {V} _ G hM hc hm hcy => rat_bound_of_core ha (coreChi_ge_one G) (hcore G hM hc hm hcy))
    G hG hn
  exact nat_bound_of_rat ha (by omega) hrat

/-- **Theorem `thm:c8` (thrackles without `8`-cycles).** Let `G` be a thrackleable graph with
`n ≥ 5` vertices and `m` edges that contains no `8`-cycle. Then `16 m ≤ 21 (n - 1)`, that is,
`m ≤ ⌊21 (n - 1) / 16⌋`. The cited inputs are Theorem P, Theorem E(i) and Theorem E(ii),(iii)
with Lemma S; every other step is proved. -/
theorem paper_c8 (T : ThrackleSetting) (hP : PammerTheoremP T) (hE4 : SimonNoFourCycle T)
    (hE : SimonEmbedding T) {V : Type} [Finite V] (G : SimpleGraph V)
    (hG : T.Thrackleable G) (hn : 5 ≤ Nat.card V)
    (hC8 : (SimpleGraph.cycleGraph 8).Free G) :
    16 * Nat.card G.edgeSet ≤ 21 * (Nat.card V - 1) ∧
      Nat.card G.edgeSet ≤ 21 * (Nat.card V - 1) / 16 := by
  have h := bound_of_core_class T hE4
    (fun {V} G => T.Thrackleable G ∧ (SimpleGraph.cycleGraph 8).Free G)
    (fun G hM => hM.1)
    (fun hHG hM => ⟨T.of_isContained hHG hM.1, free_of_isContained hHG hM.2⟩)
    16 21 (by norm_num) (by norm_num) (by norm_num)
    (fun {V} _ G hM hc hm hcy => by
      have := paper_core T hP hE G hM.1 hc hm hcy hM.2
      exact_mod_cast this.1)
    G ⟨hG, hC8⟩ hn
  refine ⟨h, ?_⟩
  rw [Nat.le_div_iff_mul_le (by norm_num)]
  omega

/-- **Theorem `thm:theta` (further excluded subgraphs).** Let `G` be a thrackleable graph with
`n ≥ 5` vertices and `m` edges that contains neither an `8`-cycle nor `θ(2,4,8)`. Then
`10 m ≤ 13 (n - 1)`. If moreover `G` does not contain `DB(6,6,2)`, then `7 m ≤ 9 (n - 1)`.
The cited inputs are Theorem P, Theorem E(i) and Theorem E(ii),(iii) with Lemma S; every other
step is proved. -/
theorem paper_theta (T : ThrackleSetting) (hP : PammerTheoremP T) (hE4 : SimonNoFourCycle T)
    (hE : SimonEmbedding T) {V : Type} [Finite V] (G : SimpleGraph V)
    (hG : T.Thrackleable G) (hn : 5 ≤ Nat.card V)
    (hC8 : (SimpleGraph.cycleGraph 8).Free G) (hθ : theta248Graph.Free G) :
    10 * Nat.card G.edgeSet ≤ 13 * (Nat.card V - 1) ∧
      (db662Graph.Free G → 7 * Nat.card G.edgeSet ≤ 9 * (Nat.card V - 1)) := by
  refine ⟨?_, fun hDB => ?_⟩
  · exact bound_of_core_class T hE4
      (fun {V} G => T.Thrackleable G ∧ (SimpleGraph.cycleGraph 8).Free G ∧
        theta248Graph.Free G)
      (fun G hM => hM.1)
      (fun hHG hM => ⟨T.of_isContained hHG hM.1, free_of_isContained hHG hM.2.1,
        free_of_isContained hHG hM.2.2⟩)
      10 13 (by norm_num) (by norm_num) (by norm_num)
      (fun {V} _ G hM hc hm hcy => by
        have := paper_core T hP hE G hM.1 hc hm hcy hM.2.1
        exact_mod_cast this.2.1 hM.2.2)
      G ⟨hG, hC8, hθ⟩ hn
  · exact bound_of_core_class T hE4
      (fun {V} G => T.Thrackleable G ∧ (SimpleGraph.cycleGraph 8).Free G ∧
        theta248Graph.Free G ∧ db662Graph.Free G)
      (fun G hM => hM.1)
      (fun hHG hM => ⟨T.of_isContained hHG hM.1, free_of_isContained hHG hM.2.1,
        free_of_isContained hHG hM.2.2.1, free_of_isContained hHG hM.2.2.2⟩)
      7 9 (by norm_num) (by norm_num) (by norm_num)
      (fun {V} _ G hM hc hm hcy => by
        have := paper_core T hP hE G hM.1 hc hm hcy hM.2.1
        exact_mod_cast this.2.2 hM.2.2.1 hM.2.2.2)
      G ⟨hG, hC8, hθ, hDB⟩ hn

end ConwayThrackle
