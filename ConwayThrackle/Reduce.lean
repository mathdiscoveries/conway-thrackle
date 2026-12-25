/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ConwayThrackle.Interface
public import Mathlib.Combinatorics.SimpleGraph.Copy
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Data.Set.Card

import Mathlib.Tactic.Conv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto

/-!
# From the core to all graphs (`lem_reduce`)

This module proves Lemma `lem:reduce` of the Draft 1 paper (claim id `lem_reduce`): for a class
of thrackleable graphs closed under subgraphs and `5/4 ≤ c ≤ 4/3`, the bound `m ≤ c(n - 1)` for
the connected members of minimum degree at least `2` that are not cycles implies the same bound
for every member with `n ≥ 5` vertices.

The proof is a strong induction on vertex sets `S` of one finite graph without a `4`-cycle
(`reduce_core`), proving together the main bound `edgesIn S ≤ c (|S| - 1)` for `|S| ≥ 5` and the
weaker bound `edgesIn S ≤ c (|S| - 1) + (3 - 2c)` for `|S| ≥ 1` (`small_bound`). A vertex with at
most one neighbour in `S` is deleted; a disconnected `G[S]` is split into two parts closed under
adjacency; a connected `G[S]` of minimum degree two is a cycle (`|S|` edges) or is covered by the
core hypothesis. Theorem E(i) (`SimonNoFourCycle`) enters only through the four-vertex bound
`edgesIn_le_four`. The printed class form is `paper_reduce`.
-/

@[expose] public section

namespace ConwayThrackle

open Finset
open scoped SimpleGraph

section Core

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The number of edges of `G` with both ends in `S`. -/
def edgesIn (S : Finset V) : ℕ := (G.edgeFinset.filter fun e => ∀ v ∈ e, v ∈ S).card

/-- The number of neighbours of `v` in `S`. -/
def degIn (S : Finset V) (v : V) : ℕ := (S.filter (G.Adj v)).card

/-- The spanning subgraph of `G` keeping the edges with both ends in `S`. -/
def restrictTo (S : Finset V) : SimpleGraph V where
  Adj u v := G.Adj u v ∧ u ∈ S ∧ v ∈ S
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h => G.loopless.irrefl _ h.1⟩

instance (S : Finset V) : DecidableRel (restrictTo G S).Adj := fun u v =>
  inferInstanceAs (Decidable (G.Adj u v ∧ u ∈ S ∧ v ∈ S))

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
@[simp] theorem restrictTo_adj {S : Finset V} {u v : V} :
    (restrictTo G S).Adj u v ↔ G.Adj u v ∧ u ∈ S ∧ v ∈ S :=
  Iff.rfl

theorem edgeFinset_restrictTo (S : Finset V) :
    (restrictTo G S).edgeFinset = G.edgeFinset.filter fun e => ∀ v ∈ e, v ∈ S := by
  ext e
  induction e using Sym2.ind with
  | h a b => simp [SimpleGraph.mem_edgeFinset, restrictTo_adj]

theorem degree_restrictTo {S : Finset V} {v : V} (hv : v ∈ S) :
    (restrictTo G S).degree v = degIn G S v := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, degIn]
  congr 1
  ext u
  simp only [SimpleGraph.mem_neighborFinset, restrictTo_adj, Finset.mem_filter]
  tauto

theorem degree_restrictTo_of_notMem {S : Finset V} {v : V} (hv : v ∉ S) :
    (restrictTo G S).degree v = 0 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.card_eq_zero]
  ext u
  simp [SimpleGraph.mem_neighborFinset, restrictTo_adj, hv]

/-- Handshake inside `S`: twice the number of edges in `S` is the sum of the degrees in `S`. -/
theorem two_mul_edgesIn (S : Finset V) : 2 * edgesIn G S = ∑ v ∈ S, degIn G S v := by
  rw [edgesIn, ← edgeFinset_restrictTo, ← SimpleGraph.sum_degrees_eq_twice_card_edges]
  rw [← Finset.sum_subset (Finset.subset_univ S)]
  · exact Finset.sum_congr rfl fun v hv => degree_restrictTo G hv
  · intro v _ hv
    exact degree_restrictTo_of_notMem G hv

omit [Fintype V] in
theorem degIn_le {S : Finset V} {v : V} (hv : v ∈ S) : degIn G S v ≤ S.card - 1 := by
  rw [degIn, ← Finset.card_erase_of_mem hv]
  apply Finset.card_le_card
  intro u hu
  rw [Finset.mem_filter] at hu
  exact Finset.mem_erase.2 ⟨(G.ne_of_adj hu.2).symm, hu.1⟩

theorem two_mul_edgesIn_le (S : Finset V) : 2 * edgesIn G S ≤ S.card * (S.card - 1) := by
  rw [two_mul_edgesIn]
  calc ∑ v ∈ S, degIn G S v ≤ ∑ _v ∈ S, (S.card - 1) :=
        Finset.sum_le_sum fun v hv => degIn_le G hv
    _ = S.card * (S.card - 1) := by rw [Finset.sum_const, smul_eq_mul]

omit [Fintype V] in
theorem degIn_erase {S : Finset V} {v : V} (hv : v ∈ S) (u : V) :
    degIn G S u = degIn G (S.erase v) u + if G.Adj u v then 1 else 0 := by
  unfold degIn
  conv_lhs => rw [← Finset.insert_erase hv]
  rw [Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem (by simp)]
  · simp

/-- Deleting a vertex `v` of `S` removes exactly its `degIn G S v` edges. -/
theorem edgesIn_erase {S : Finset V} {v : V} (hv : v ∈ S) :
    edgesIn G S = edgesIn G (S.erase v) + degIn G S v := by
  have h1 := two_mul_edgesIn G S
  have h2 := two_mul_edgesIn G (S.erase v)
  rw [← Finset.add_sum_erase S _ hv] at h1
  have h3 : ∑ u ∈ S.erase v, degIn G S u =
      ∑ u ∈ S.erase v, degIn G (S.erase v) u + degIn G S v := by
    rw [Finset.sum_congr rfl fun u _ => degIn_erase G hv u, Finset.sum_add_distrib,
      ← Finset.card_filter]
    congr 2
    ext u
    simp only [Finset.mem_filter, Finset.mem_erase]
    constructor
    · rintro ⟨⟨-, hu⟩, h⟩
      exact ⟨hu, h.symm⟩
    · rintro ⟨hu, h⟩
      exact ⟨⟨(G.ne_of_adj h).symm, hu⟩, h.symm⟩
  omega

/-- If `A ⊆ S` is closed under adjacency inside `S`, the edges in `S` split between `A` and
`S \ A`. -/
theorem edgesIn_split {S A : Finset V} (hAS : A ⊆ S)
    (hcl : ∀ a ∈ A, ∀ b ∈ S, G.Adj a b → b ∈ A) :
    edgesIn G S = edgesIn G A + edgesIn G (S \ A) := by
  have h1 := two_mul_edgesIn G S
  have h2 := two_mul_edgesIn G A
  have h3 := two_mul_edgesIn G (S \ A)
  rw [← Finset.sum_sdiff hAS] at h1
  have hA : ∑ v ∈ A, degIn G S v = ∑ v ∈ A, degIn G A v := by
    refine Finset.sum_congr rfl fun v hv => ?_
    unfold degIn
    congr 1
    ext u
    simp only [Finset.mem_filter]
    exact ⟨fun h => ⟨hcl v hv u h.1 h.2, h.2⟩, fun h => ⟨hAS h.1, h.2⟩⟩
  have hB : ∑ v ∈ S \ A, degIn G S v = ∑ v ∈ S \ A, degIn G (S \ A) v := by
    refine Finset.sum_congr rfl fun v hv => ?_
    unfold degIn
    congr 1
    ext u
    simp only [Finset.mem_filter, Finset.mem_sdiff]
    refine ⟨fun h => ⟨⟨h.1, fun hu => ?_⟩, h.2⟩, fun h => ⟨h.1.1, h.2⟩⟩
    exact (Finset.mem_sdiff.1 hv).2 (hcl u hu v (Finset.mem_sdiff.1 hv).1 h.2.symm)
  omega

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
/-- Four distinct vertices `a, b, c, d` with `a ~ b ~ c ~ d ~ a` form a `4`-cycle. -/
theorem hasSimpleCycle_four {a b c d : V} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) (h1 : G.Adj a b) (h2 : G.Adj b c)
    (h3 : G.Adj c d) (h4 : G.Adj d a) : HasSimpleCycle G 4 := by
  have hba := hab.symm
  have hca := hac.symm
  have hda := had.symm
  have hcb := hbc.symm
  have hdb := hbd.symm
  have hdc := hcd.symm
  refine ⟨by norm_num, ![a, b, c, d], ?_, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  · intro s
    fin_cases s
    · exact h1
    · exact h2
    · exact h3
    · exact h4

/-- Without a `4`-cycle, four vertices span at most four edges. -/
theorem edgesIn_le_four (hC4 : ¬ HasSimpleCycle G 4) {S : Finset V} (hS : S.card = 4) :
    edgesIn G S ≤ 4 := by
  obtain ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, rfl⟩ := Finset.card_eq_four.1 hS
  have h2 := two_mul_edgesIn G {a, b, c, d}
  simp only [degIn, Finset.card_filter] at h2
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, hab, hac, had, hbc,
    hbd, hcd, or_self, not_false_eq_true, Finset.sum_singleton, SimpleGraph.irrefl,
    ite_false] at h2
  simp only [G.adj_comm b a, G.adj_comm c a, G.adj_comm d a, G.adj_comm c b, G.adj_comm d b,
    G.adj_comm d c] at h2
  split_ifs at h2 <;>
    first
    | omega
    | exact (hC4 (hasSimpleCycle_four G hab hac had hbc hbd hcd ‹G.Adj a b› ‹G.Adj b c›
        ‹G.Adj c d› (‹G.Adj a d›).symm)).elim
    | exact (hC4 (hasSimpleCycle_four G hab had hac hbd hbc hcd.symm ‹G.Adj a b› ‹G.Adj b d›
        (‹G.Adj c d›).symm (‹G.Adj a c›).symm)).elim
    | exact (hC4 (hasSimpleCycle_four G hac hab had hbc.symm hcd hbd ‹G.Adj a c›
        (‹G.Adj b c›).symm ‹G.Adj b d› (‹G.Adj a d›).symm)).elim

end Core

section Bounds

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

omit [Fintype V] [DecidableEq V] in
/-- Every vertex with two neighbours in `S` gives minimum degree two in `G[S]`. -/
theorem minDegreeTwo_induce {S : Finset V} (h : ∀ v ∈ S, 2 ≤ degIn G S v) :
    MinDegreeTwo (G.induce (S : Set V)) := by
  rintro ⟨v, hv⟩
  have h2 : 1 < (S.filter (G.Adj v)).card := h v (Finset.mem_coe.1 hv)
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 h2
  rw [Finset.mem_filter] at ha hb
  exact ⟨⟨a, Finset.mem_coe.2 ha.1⟩, ⟨b, Finset.mem_coe.2 hb.1⟩,
    fun e => hab (congrArg Subtype.val e), ha.2, hb.2⟩

omit [DecidableEq V] in
/-- A vertex with three neighbours in `S` shows that `G[S]` is not a cycle. -/
theorem not_isCycleGraph_induce {S : Finset V} {v : V} (hv : v ∈ S) (h : 3 ≤ degIn G S v) :
    ¬ IsCycleGraph (G.induce (S : Set V)) := by
  rintro ⟨-, h2⟩
  have hv' : v ∈ (S : Set V) := Finset.mem_coe.2 hv
  have hn := h2 ⟨v, hv'⟩
  have h3 : 2 < (S.filter (G.Adj v)).card := h
  obtain ⟨a, ha, b, hb, d, hd, hab, had, hbd⟩ := Finset.two_lt_card.1 h3
  rw [Finset.mem_filter] at ha hb hd
  have hlt : 2 < ((G.induce (S : Set V)).neighborSet ⟨v, hv'⟩).ncard := by
    rw [Set.two_lt_ncard_iff]
    exact ⟨⟨a, Finset.mem_coe.2 ha.1⟩, ⟨b, Finset.mem_coe.2 hb.1⟩, ⟨d, Finset.mem_coe.2 hd.1⟩,
      ha.2, hb.2, hd.2, fun e => hab (congrArg Subtype.val e),
      fun e => had (congrArg Subtype.val e), fun e => hbd (congrArg Subtype.val e)⟩
  omega

omit [Fintype V] [DecidableRel G.Adj] in
/-- If `G[S]` is not connected, `S` has a nonempty part `A`, with `S \ A` nonempty, that is
closed under adjacency inside `S`. -/
theorem exists_split_of_not_connected {S : Finset V} (hne : S.Nonempty)
    (hconn : ¬ (G.induce (S : Set V)).Connected) :
    ∃ A ⊆ S, A.Nonempty ∧ (S \ A).Nonempty ∧ ∀ a ∈ A, ∀ b ∈ S, G.Adj a b → b ∈ A := by
  classical
  obtain ⟨v0, hv0⟩ := hne
  have hv0' : v0 ∈ (S : Set V) := Finset.mem_coe.2 hv0
  let p : V → Prop := fun u =>
    ∃ hu : u ∈ (S : Set V), (G.induce (S : Set V)).Reachable ⟨v0, hv0'⟩ ⟨u, hu⟩
  have hmem : ∀ u, u ∈ S.filter p ↔ u ∈ S ∧ p u := fun u => Finset.mem_filter
  refine ⟨S.filter p, Finset.filter_subset _ _,
    ⟨v0, (hmem v0).2 ⟨hv0, hv0', SimpleGraph.Reachable.refl _⟩⟩, ?_, ?_⟩
  · by_contra hB
    rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hB
    apply hconn
    have : Nonempty (S : Set V) := ⟨⟨v0, hv0'⟩⟩
    refine ⟨fun x y => ?_⟩
    obtain ⟨-, _, hx⟩ := (hmem x.1).1 (hB (Finset.mem_coe.1 x.2))
    obtain ⟨-, _, hy⟩ := (hmem y.1).1 (hB (Finset.mem_coe.1 y.2))
    exact hx.symm.trans hy
  · intro a ha b hb hab
    obtain ⟨-, ha', hr⟩ := (hmem a).1 ha
    have hb' : b ∈ (S : Set V) := Finset.mem_coe.2 hb
    have hadj : (G.induce (S : Set V)).Adj ⟨a, ha'⟩ ⟨b, hb'⟩ := hab
    exact (hmem b).2 ⟨hb, hb', hr.trans hadj.reachable⟩

/-- The bound `edgesIn S ≤ c (|S| - 1) + (3 - 2c)` for `1 ≤ |S|`, given the main bound for `S`
when `|S| ≥ 5`. -/
theorem small_bound {c : ℚ} (hc1 : 5 / 4 ≤ c) (hc2 : c ≤ 4 / 3) (hC4 : ¬ HasSimpleCycle G 4)
    {T : Finset V} (hT : 1 ≤ T.card)
    (hmain : 5 ≤ T.card → (edgesIn G T : ℚ) ≤ c * ((T.card : ℚ) - 1)) :
    (edgesIn G T : ℚ) ≤ c * ((T.card : ℚ) - 1) + (3 - 2 * c) := by
  rcases le_or_gt 5 T.card with h5 | h5
  · have := hmain h5
    linarith
  rcases (show T.card = 4 ∨ T.card = 3 ∨ T.card = 2 ∨ T.card = 1 by omega)
    with h | h | h | h
  · have he : (edgesIn G T : ℚ) ≤ 4 := by exact_mod_cast edgesIn_le_four G hC4 h
    rw [h]
    push_cast
    linarith
  all_goals
    have he2 := two_mul_edgesIn_le G T
    rw [h] at he2
  · have he : (edgesIn G T : ℚ) ≤ 3 := by exact_mod_cast (by omega : edgesIn G T ≤ 3)
    rw [h]
    push_cast
    linarith
  · have he : (edgesIn G T : ℚ) ≤ 1 := by exact_mod_cast (by omega : edgesIn G T ≤ 1)
    rw [h]
    push_cast
    linarith
  · have he : (edgesIn G T : ℚ) ≤ 0 := by exact_mod_cast (by omega : edgesIn G T ≤ 0)
    rw [h]
    push_cast
    linarith

/-- The main bound `edgesIn S ≤ c (|S| - 1)` for `|S| ≥ 5`, by strong induction on `|S|`. -/
theorem main_bound (c : ℚ) (hc1 : 5 / 4 ≤ c) (hc2 : c ≤ 4 / 3) (hC4 : ¬ HasSimpleCycle G 4)
    (hcore : ∀ S : Finset V, (G.induce (S : Set V)).Connected →
      MinDegreeTwo (G.induce (S : Set V)) → ¬ IsCycleGraph (G.induce (S : Set V)) →
      (edgesIn G S : ℚ) ≤ c * ((S.card : ℚ) - 1)) :
    ∀ n : ℕ, ∀ S : Finset V, S.card = n → 5 ≤ n →
      (edgesIn G S : ℚ) ≤ c * ((n : ℚ) - 1) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro S hSn hn
  by_cases hlow : ∃ v ∈ S, degIn G S v ≤ 1
  · -- a vertex with at most one neighbour in `S`: delete it
    obtain ⟨v, hv, hdv⟩ := hlow
    have hE := edgesIn_erase G hv
    have hcard : (S.erase v).card + 1 = n := by
      rw [Finset.card_erase_of_mem hv]
      omega
    have hcardQ : ((S.erase v).card : ℚ) + 1 = n := by exact_mod_cast hcard
    have hEQ : (edgesIn G S : ℚ) ≤ edgesIn G (S.erase v) + 1 := by
      exact_mod_cast (by omega : edgesIn G S ≤ edgesIn G (S.erase v) + 1)
    rcases (show 5 ≤ (S.erase v).card ∨ (S.erase v).card = 4 by omega) with h5 | h4
    · have hIH := ih _ (by omega) (S.erase v) rfl h5
      have hring : c * ((n : ℚ) - 1) = c * (((S.erase v).card : ℚ) - 1) + c := by
        rw [← hcardQ]
        ring
      linarith
    · have h4' : (edgesIn G (S.erase v) : ℚ) ≤ 4 := by
        exact_mod_cast edgesIn_le_four G hC4 h4
      have hn5 : (n : ℚ) = 5 := by
        rw [← hcardQ, h4]
        norm_num
      rw [hn5]
      linarith
  push Not at hlow
  have hdeg2 : ∀ v ∈ S, 2 ≤ degIn G S v := hlow
  have hne : S.Nonempty := Finset.card_pos.1 (by omega)
  by_cases hconn : (G.induce (S : Set V)).Connected
  · by_cases hall2 : ∀ v ∈ S, degIn G S v = 2
    · -- every degree in `S` is two: `S` spans exactly `|S|` edges
      have h2 := two_mul_edgesIn G S
      rw [Finset.sum_congr rfl hall2, Finset.sum_const, smul_eq_mul, hSn] at h2
      have he : (edgesIn G S : ℚ) = n := by exact_mod_cast (by omega : edgesIn G S = n)
      have hn' : (5 : ℚ) ≤ n := by exact_mod_cast hn
      rw [he]
      nlinarith [mul_nonneg (sub_nonneg.2 (show (1 : ℚ) ≤ c by linarith)) (sub_nonneg.2 hn')]
    · -- the core case
      push Not at hall2
      obtain ⟨v, hv, hv2⟩ := hall2
      have h3 : 3 ≤ degIn G S v := by
        have := hdeg2 v hv
        omega
      have := hcore S hconn (minDegreeTwo_induce G hdeg2) (not_isCycleGraph_induce G hv h3)
      rw [hSn] at this
      exact this
  · -- `G[S]` is disconnected: split into two parts and use the small bound on each
    obtain ⟨A, hAS, hAne, hBne, hcl⟩ := exists_split_of_not_connected G hne hconn
    have hE := edgesIn_split G hAS hcl
    have hcard : (S \ A).card + A.card = n := by
      rw [Finset.card_sdiff_add_card_eq_card hAS, hSn]
    have hA1 : 1 ≤ A.card := Finset.card_pos.2 hAne
    have hB1 : 1 ≤ (S \ A).card := Finset.card_pos.2 hBne
    have hsmall : ∀ T : Finset V, 1 ≤ T.card → T.card < n →
        (edgesIn G T : ℚ) ≤ c * ((T.card : ℚ) - 1) + (3 - 2 * c) :=
      fun T hT1 hTn => small_bound G hc1 hc2 hC4 hT1 (fun h5 => ih _ hTn T rfl h5)
    have hA := hsmall A hA1 (by omega)
    have hB := hsmall (S \ A) hB1 (by omega)
    have hcardQ : ((S \ A).card : ℚ) + A.card = n := by exact_mod_cast hcard
    have hEQ : (edgesIn G S : ℚ) = edgesIn G A + edgesIn G (S \ A) := by exact_mod_cast hE
    have hring : c * ((n : ℚ) - 1) =
        c * ((A.card : ℚ) - 1) + c * (((S \ A).card : ℚ) - 1) + c := by
      rw [← hcardQ]
      ring
    linarith

/-- **Graph-theoretic core of `lem_reduce`.** In a finite graph without a `4`-cycle, if every
vertex set `S` spanning a connected induced subgraph of minimum degree at least `2` that is not a
cycle satisfies `edgesIn S ≤ c (|S| - 1)`, where `5/4 ≤ c ≤ 4/3`, then every vertex set with at
least `5` vertices does. -/
theorem reduce_core (c : ℚ) (hc1 : 5 / 4 ≤ c) (hc2 : c ≤ 4 / 3)
    (hC4 : ¬ HasSimpleCycle G 4)
    (hcore : ∀ S : Finset V, (G.induce (S : Set V)).Connected →
      MinDegreeTwo (G.induce (S : Set V)) → ¬ IsCycleGraph (G.induce (S : Set V)) →
      (edgesIn G S : ℚ) ≤ c * ((S.card : ℚ) - 1))
    (S : Finset V) (hS : 5 ≤ S.card) : (edgesIn G S : ℚ) ≤ c * ((S.card : ℚ) - 1) :=
  main_bound G c hc1 hc2 hC4 hcore S.card S rfl hS

/-- The edges of the induced subgraph `G[S]` are counted by `edgesIn G S`. -/
theorem natCard_edgeSet_induce (S : Finset V) :
    Nat.card (G.induce (S : Set V)).edgeSet = edgesIn G S := by
  rw [Nat.card_coe_set_eq,
    ← Set.ncard_image_of_injective _ (Sym2.map.injective Subtype.val_injective), edgesIn,
    ← Set.ncard_coe_finset]
  congr 1
  ext e
  induction e using Sym2.ind with
  | h x y =>
    simp only [Set.mem_image, Finset.coe_filter, Set.mem_ofPred_eq, SimpleGraph.mem_edgeFinset,
      SimpleGraph.mem_edgeSet, Sym2.mem_iff, forall_eq_or_imp, forall_eq]
    constructor
    · rintro ⟨e', he', hmap⟩
      induction e' using Sym2.ind with
      | h a b =>
        have hab : G.Adj a b := he'
        rw [Sym2.map_mk, Sym2.eq_iff] at hmap
        rcases hmap with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨hab, Finset.mem_coe.1 a.2, Finset.mem_coe.1 b.2⟩
        · exact ⟨hab.symm, Finset.mem_coe.1 b.2, Finset.mem_coe.1 a.2⟩
    · rintro ⟨hxy, hx, hy⟩
      exact ⟨s(⟨x, Finset.mem_coe.2 hx⟩, ⟨y, Finset.mem_coe.2 hy⟩), hxy, by simp⟩

theorem edgesIn_univ : edgesIn G Finset.univ = Nat.card G.edgeSet := by
  rw [edgesIn, Finset.filter_true_of_mem (fun _ _ v _ => Finset.mem_univ v),
    Nat.card_eq_fintype_card, SimpleGraph.edgeFinset_card]

end Bounds


/-! ### The printed class form -/

/-- **Lemma `lem:reduce`** (`lem_reduce`, from the core to all graphs). The printed statement:
"Let `𝒢` be a class of thrackleable graphs closed under taking subgraphs, and let `c` be a
rational number with `5/4 ≤ c ≤ 4/3`. If every connected graph in `𝒢` of minimum degree at
least `2` that is not a cycle satisfies `m ≤ c(n - 1)`, then every graph in `𝒢` with `n ≥ 5`
vertices satisfies `m ≤ c(n - 1)`."

Modelling: the class `𝒢` is a predicate `Mem` on graphs over types in `Type`; "closed under
taking subgraphs" is closure under containment `H ⊑ G` (which includes induced subgraphs on
vertex subsets); `n = Nat.card V` and `m = Nat.card G.edgeSet` for a finite vertex type. The only
property of thrackleability used is Theorem E(i) (`SimonNoFourCycle`: a thrackleable graph has
no `4`-cycle), as in the written proof. -/
theorem paper_reduce (T : ThrackleSetting) (hE : SimonNoFourCycle T)
    (Mem : {V : Type} → SimpleGraph V → Prop)
    (hthr : ∀ {V : Type} (G : SimpleGraph V), Mem G → T.Thrackleable G)
    (hsub : ∀ {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}, H ⊑ G → Mem G → Mem H)
    (c : ℚ) (hc1 : 5 / 4 ≤ c) (hc2 : c ≤ 4 / 3)
    (hcore : ∀ {V : Type} [Finite V] (G : SimpleGraph V), Mem G → G.Connected →
      MinDegreeTwo G → ¬ IsCycleGraph G →
      (Nat.card G.edgeSet : ℚ) ≤ c * ((Nat.card V : ℚ) - 1))
    {V : Type} [Finite V] (G : SimpleGraph V) (hG : Mem G) (hn : 5 ≤ Nat.card V) :
    (Nat.card G.edgeSet : ℚ) ≤ c * ((Nat.card V : ℚ) - 1) := by
  classical
  have : Fintype V := Fintype.ofFinite V
  have hC4 : ¬ HasSimpleCycle G 4 := fun h =>
    hE.no_c4 G (hthr G hG) ((hasSimpleCycle_iff_isContained G (by norm_num)).1 h)
  have hcore' : ∀ S : Finset V, (G.induce (S : Set V)).Connected →
      MinDegreeTwo (G.induce (S : Set V)) → ¬ IsCycleGraph (G.induce (S : Set V)) →
      (edgesIn G S : ℚ) ≤ c * ((S.card : ℚ) - 1) := by
    intro S hc hm hnc
    have h := hcore (G.induce (S : Set V)) (hsub ⟨SimpleGraph.Copy.induce G _⟩ hG) hc hm hnc
    rwa [natCard_edgeSet_induce, Nat.card_coe_set_eq, Set.ncard_coe_finset] at h
  have hcard : Nat.card V = (Finset.univ : Finset V).card := by
    rw [Finset.card_univ, Nat.card_eq_fintype_card]
  have h := reduce_core G c hc1 hc2 hC4 hcore' Finset.univ (by rw [← hcard]; exact hn)
  rwa [edgesIn_univ, ← hcard] at h

end ConwayThrackle
