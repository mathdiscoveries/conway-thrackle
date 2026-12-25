/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ConwayThrackle.Interface

import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.List.Chain
import Mathlib.Data.List.Cycle
import Mathlib.Tactic.Convert
import Mathlib.Tactic.Tauto

/-!
# Lemma 6 (`lem_bicyclic`): subgraphs with two cycles

Formalizes Lemma 6 of the paper (claim id `lem_bicyclic`): a connected graph `K` with more edges
than vertices contains, on at most `|V(K)|` vertices, a theta graph, or two cycles with exactly
one common vertex, or two vertex-disjoint cycles joined by a path whose inner vertices lie on
neither cycle. The three shapes are `HasThetaIn`, `HasEightIn` and `HasDumbbellIn` of
`ConwayThrackle.Interface`, collected in `BicyclicWitness`.

* `bicyclicWitness_mono`: a witness in a subgraph, inside a vertex set, is a witness in any
  supergraph, inside any larger vertex set.
* `bicyclic_of_card_lt`: for any vertex set `S` and any set `A` of edges of a graph with both
  ends in `S`, `|S| < |A|` gives a witness in the graph formed by `A`, inside `S`. No
  connectivity is assumed.
* `paper_bicyclic`: the printed statement.
* `GraphCycle.ofTwoPaths`, `theta_card_vertices` and `HasThetaIn.exists_cycles`: the cycle
  formed by two internally disjoint paths with common ends, the vertex count `a + b + c - 1` of
  a theta graph with paths of lengths `a`, `b`, `c`, and its three cycles.

The proof does not follow the paper's spanning-tree argument. It is an induction on `|S|`. A
vertex of `S` on at most one edge of `A` is deleted together with its edge. Otherwise every vertex
has two neighbours, so a longest path closes a cycle `C`. If every vertex of `C` has all its
neighbours among its two neighbours on `C`, then `C` carries at most `|C|` edges of `A` and is
deleted. Otherwise a vertex `c` of `C` has a third neighbour `w`: a chord gives a theta graph,
and otherwise a longest path from `c` through `w` that avoids `C` ends at a vertex whose second
neighbour closes a theta graph (back on `C`), a figure eight (at `c`) or a dumbbell (on the path).
Paths and cycles are built as lists and converted to the `Fin`-indexed shapes of the interface.
-/

@[expose] public section

namespace ConwayThrackle

open Finset

/-! ### Monotonicity -/

section Lift

variable {V : Type*} {G H : SimpleGraph V}

/-- A path of a subgraph `H ≤ G` is a path of `G` with the same vertices. -/
def GraphPath.liftLE {l : ℕ} (P : GraphPath H l) (hle : H ≤ G) : GraphPath G l where
  vert := P.vert
  inj := P.inj
  adj i := hle (P.adj i)

/-- A cycle of a subgraph `H ≤ G` is a cycle of `G` with the same vertices. -/
def GraphCycle.liftLE {k : ℕ} (C : GraphCycle H k) (hle : H ≤ G) : GraphCycle G k where
  three_le := C.three_le
  vert := C.vert
  inj := C.inj
  adj i := hle (C.adj i)

end Lift

/-- A theta graph, figure eight or dumbbell of a subgraph `H ≤ G` with all vertices in `S` is
one of `G` with all vertices in any `T ⊇ S`. -/
theorem bicyclicWitness_mono {V : Type*} {G H : SimpleGraph V} (hle : H ≤ G) {S T : Finset V}
    (hST : S ⊆ T) : BicyclicWitness H S → BicyclicWitness G T := by
  rintro (⟨a, b, c, P, Q, R, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, hP, hQ,
      hR⟩ | ⟨k₁, k₂, C₁, C₂, i₀, j₀, h1, h2, hC₁, hC₂⟩ |
      ⟨k₁, k₂, l, C₁, C₂, P, h1, h2, h3, h4, h5, hC₁, hC₂, hP⟩)
  · exact Or.inl ⟨a, b, c, P.liftLE hle, Q.liftLE hle, R.liftLE hle, h1, h2, h3, h4, h5, h6,
      h7, h8, h9, h10, h11, h12, h13, fun i => hST (hP i), fun i => hST (hQ i),
      fun i => hST (hR i)⟩
  · exact Or.inr (Or.inl ⟨k₁, k₂, C₁.liftLE hle, C₂.liftLE hle, i₀, j₀, h1, h2,
      fun i => hST (hC₁ i), fun j => hST (hC₂ j)⟩)
  · exact Or.inr (Or.inr ⟨k₁, k₂, l, C₁.liftLE hle, C₂.liftLE hle, P.liftLE hle, h1, h2, h3,
      h4, h5, fun i => hST (hC₁ i), fun j => hST (hC₂ j), fun t => hST (hP t)⟩)

/-! ### Paths and cycles from lists -/

section Lists

variable {V : Type*} {G : SimpleGraph V}

namespace BicyclicProof

/-- In a chain `L ++ [x]` with `L` starting at `x`, entry `j` of `L` is related to entry
`j + 1` taken cyclically. -/
theorem isChain_append_getElem_mod {R : V → V → Prop} {L : List V} {x : V}
    (hc : (L ++ [x]).IsChain R) (hx : ∀ h : 0 < L.length, L[0] = x) (j : ℕ)
    (hj : j < L.length) :
    R (L[j]'hj) (L[(j + 1) % L.length]'(Nat.mod_lt _ (by omega))) := by
  have h := hc.getElem j (by simp only [List.length_append, List.length_singleton]; omega)
  rw [List.getElem_append_left hj] at h
  rcases Nat.lt_or_ge (j + 1) L.length with hlt | hge
  · rw [List.getElem_append_left hlt] at h
    simpa only [Nat.mod_eq_of_lt hlt] using h
  · have hj1 : j + 1 = L.length := by omega
    rw [List.getElem_concat_length hj1] at h
    have hmod : (j + 1) % L.length = 0 := by rw [hj1, Nat.mod_self]
    simp only [hmod]
    rw [hx (by omega)]
    exact h

/-- `y :: (X ++ [c])` has no repeated entry exactly when `y ≠ c`, neither lies in `X`, and `X`
has no repeated entry. -/
theorem nodup_cons_append_singleton {y c : V} {X : List V} :
    (y :: (X ++ [c])).Nodup ↔ y ≠ c ∧ y ∉ X ∧ c ∉ X ∧ X.Nodup := by
  rw [List.nodup_cons, List.nodup_append]
  constructor
  · rintro ⟨h1, h2, -, h3⟩
    exact ⟨fun h => h1 (List.mem_append_right _ (List.mem_singleton.mpr h)),
      fun h => h1 (List.mem_append_left _ h),
      fun h => h3 c h c (List.mem_singleton.mpr rfl) rfl, h2⟩
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨fun h => ?_, h4, by simp, ?_⟩
    · rcases List.mem_append.mp h with h | h
      · exact h2 h
      · exact h1 (List.mem_singleton.mp h)
    · intro a ha b hb hab
      rw [List.mem_singleton] at hb
      rw [hab, hb] at ha
      exact h3 ha

/-- A predicate on lists that holds somewhere and only on lists of bounded length holds on a
list that cannot be extended at the front. -/
theorem exists_maximal_list {α : Type*} (Q : List α → Prop) (N : ℕ)
    (hN : ∀ L, Q L → L.length ≤ N) {L₀ : List α} (h₀ : Q L₀) :
    ∃ L, Q L ∧ ∀ y, ¬ Q (y :: L) := by
  suffices key : ∀ k (L : List α), N - L.length = k → Q L → ∃ L, Q L ∧ ∀ y, ¬ Q (y :: L) from
    key _ L₀ rfl h₀
  intro k
  induction k with
  | zero =>
    intro L hk hL
    refine ⟨L, hL, fun y hy => ?_⟩
    have := hN _ hy
    rw [List.length_cons] at this
    omega
  | succ k ih =>
    intro L hk hL
    by_cases h : ∃ y, Q (y :: L)
    · obtain ⟨y, hy⟩ := h
      exact ih (y :: L) (by rw [List.length_cons]; omega) hy
    · push Not at h
      exact ⟨L, hL, h⟩

end BicyclicProof

/-- The path through the entries of a duplicate-free list `L` of length `l + 1` whose
consecutive entries are adjacent. -/
def GraphPath.ofList (L : List V) (l : ℕ) (hl : L.length = l + 1) (hn : L.Nodup)
    (hc : L.IsChain G.Adj) : GraphPath G l where
  vert i := L[i.val]'(by have := i.isLt; omega)
  inj := by
    intro i j hij
    have h' : L[i.val]'(by have := i.isLt; omega) = L[j.val]'(by have := j.isLt; omega) := hij
    exact Fin.ext ((List.Nodup.getElem_inj_iff hn).mp h')
  adj i := by
    have hi := i.isLt
    exact hc.getElem i.val (by omega)

/-- The path `y, X, c` given by the list `y :: (X ++ [c])`. -/
def GraphPath.ofEnds (y c : V) (X : List V) (hn : (y :: (X ++ [c])).Nodup)
    (hc : (y :: (X ++ [c])).IsChain G.Adj) : GraphPath G (X.length + 1) :=
  GraphPath.ofList (y :: (X ++ [c])) (X.length + 1) (by simp) hn hc

namespace GraphPath

section OfEnds

variable {y c : V} {X : List V} {hn : (y :: (X ++ [c])).Nodup}
  {hc : (y :: (X ++ [c])).IsChain G.Adj}

theorem ofEnds_vert_zero : (ofEnds y c X hn hc).vert 0 = y := by
  simp [ofEnds, ofList]

theorem ofEnds_vert_last : (ofEnds y c X hn hc).vert (Fin.last _) = c := by
  simp [ofEnds, ofList]

theorem ofEnds_vert_mem (i : Fin (X.length + 1 + 1)) :
    (ofEnds y c X hn hc).vert i = y ∨ (ofEnds y c X hn hc).vert i = c ∨
      (ofEnds y c X hn hc).vert i ∈ X := by
  have h : (ofEnds y c X hn hc).vert i ∈ y :: (X ++ [c]) := List.getElem_mem _
  rcases List.mem_cons.mp h with h | h
  · exact Or.inl h
  · rcases List.mem_append.mp h with h | h
    · exact Or.inr (Or.inr h)
    · exact Or.inr (Or.inl (List.mem_singleton.mp h))

theorem ofEnds_eq_zero {i : Fin (X.length + 1 + 1)} (h : (ofEnds y c X hn hc).vert i = y) :
    i = 0 :=
  (ofEnds y c X hn hc).inj (h.trans ofEnds_vert_zero.symm)

theorem ofEnds_eq_last {i : Fin (X.length + 1 + 1)} (h : (ofEnds y c X hn hc).vert i = c) :
    i = Fin.last _ :=
  (ofEnds y c X hn hc).inj (h.trans ofEnds_vert_last.symm)

end OfEnds

/-- Two paths `y, X, c` and `y, X', c` with `X` and `X'` disjoint meet only at their ends. -/
theorem ofEnds_inter {y c : V} {X X' : List V} {hn : (y :: (X ++ [c])).Nodup}
    {hc : (y :: (X ++ [c])).IsChain G.Adj} {hn' : (y :: (X' ++ [c])).Nodup}
    {hc' : (y :: (X' ++ [c])).IsChain G.Adj} (d : ∀ v ∈ X, v ∉ X')
    (i : Fin (X.length + 1 + 1)) (j : Fin (X'.length + 1 + 1))
    (h : (ofEnds y c X hn hc).vert i = (ofEnds y c X' hn' hc').vert j) :
    (i = 0 ∧ j = 0) ∨ (i = Fin.last _ ∧ j = Fin.last _) := by
  by_cases hy : (ofEnds y c X hn hc).vert i = y
  · exact Or.inl ⟨ofEnds_eq_zero hy, ofEnds_eq_zero (h.symm.trans hy)⟩
  by_cases hcc : (ofEnds y c X hn hc).vert i = c
  · exact Or.inr ⟨ofEnds_eq_last hcc, ofEnds_eq_last (h.symm.trans hcc)⟩
  exfalso
  have h1 : (ofEnds y c X hn hc).vert i ∈ X := by
    rcases ofEnds_vert_mem (hn := hn) (hc := hc) i with h1 | h1 | h1
    · exact absurd h1 hy
    · exact absurd h1 hcc
    · exact h1
  have h2 : (ofEnds y c X' hn' hc').vert j ∈ X' := by
    rcases ofEnds_vert_mem (hn := hn') (hc := hc') j with h2 | h2 | h2
    · exact absurd (h.trans h2) hy
    · exact absurd (h.trans h2) hcc
    · exact h2
  exact d _ h1 (by rw [h]; exact h2)

end GraphPath

/-- The cycle through the entries of a duplicate-free list `x :: M`, where `M` has at least two
entries and `x :: (M ++ [x])` has consecutive entries adjacent. -/
def GraphCycle.ofList (x : V) (M : List V) (h2 : 2 ≤ M.length) (hn : (x :: M).Nodup)
    (hc : (x :: (M ++ [x])).IsChain G.Adj) : GraphCycle G (M.length + 1) where
  three_le := by omega
  vert i := (x :: M)[i.val]'i.isLt
  inj := by
    intro i j hij
    have h' : (x :: M)[i.val]'i.isLt = (x :: M)[j.val]'j.isLt := hij
    exact Fin.ext ((List.Nodup.getElem_inj_iff hn).mp h')
  adj i :=
    BicyclicProof.isChain_append_getElem_mod (L := x :: M) (x := x) hc (fun _ => by simp)
      i.val i.isLt

namespace GraphCycle

section OfList

variable {x : V} {M : List V} {h2 : 2 ≤ M.length} {hn : (x :: M).Nodup}
  {hc : (x :: (M ++ [x])).IsChain G.Adj}

theorem ofList_vert_zero : (ofList x M h2 hn hc).vert 0 = x := by
  simp [ofList]

theorem ofList_vert_mem (i : Fin (M.length + 1)) : (ofList x M h2 hn hc).vert i ∈ x :: M :=
  List.getElem_mem _

theorem ofList_eq_zero {i : Fin (M.length + 1)} (h : (ofList x M h2 hn hc).vert i = x) :
    i = 0 :=
  (ofList x M h2 hn hc).inj (h.trans ofList_vert_zero.symm)

theorem ofList_mem_range {v : V} : v ∈ Set.range (ofList x M h2 hn hc).vert ↔ v ∈ x :: M := by
  constructor
  · rintro ⟨i, rfl⟩
    exact ofList_vert_mem i
  · intro hv
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hv
    exact ⟨⟨j, hj⟩, rfl⟩

end OfList

end GraphCycle

/-! ### The three shapes from lists -/

namespace BicyclicProof

/-- Three paths `y, Xᵢ, c` with pairwise disjoint interiors, at most one of them a single edge,
form a theta graph. -/
theorem hasThetaIn_ofEnds {S : Finset V} {y c : V} {X₁ X₂ X₃ : List V}
    (hn₁ : (y :: (X₁ ++ [c])).Nodup) (hc₁ : (y :: (X₁ ++ [c])).IsChain G.Adj)
    (hn₂ : (y :: (X₂ ++ [c])).Nodup) (hc₂ : (y :: (X₂ ++ [c])).IsChain G.Adj)
    (hn₃ : (y :: (X₃ ++ [c])).Nodup) (hc₃ : (y :: (X₃ ++ [c])).IsChain G.Adj)
    (d₁₂ : ∀ v ∈ X₁, v ∉ X₂) (d₁₃ : ∀ v ∈ X₁, v ∉ X₃) (d₂₃ : ∀ v ∈ X₂, v ∉ X₃)
    (l₁₂ : 1 ≤ X₁.length ∨ 1 ≤ X₂.length) (l₁₃ : 1 ≤ X₁.length ∨ 1 ≤ X₃.length)
    (l₂₃ : 1 ≤ X₂.length ∨ 1 ≤ X₃.length) (hy : y ∈ S) (hcS : c ∈ S)
    (hX₁ : ∀ v ∈ X₁, v ∈ S) (hX₂ : ∀ v ∈ X₂, v ∈ S) (hX₃ : ∀ v ∈ X₃, v ∈ S) :
    HasThetaIn G S := by
  have hmem : ∀ {X : List V} {hn : (y :: (X ++ [c])).Nodup}
      {hc : (y :: (X ++ [c])).IsChain G.Adj}, (∀ v ∈ X, v ∈ S) →
      ∀ i, (GraphPath.ofEnds y c X hn hc).vert i ∈ S := by
    intro X hn hc hX i
    rcases GraphPath.ofEnds_vert_mem (hn := hn) (hc := hc) i with h | h | h
    · rw [h]; exact hy
    · rw [h]; exact hcS
    · exact hX _ h
  refine ⟨X₁.length + 1, X₂.length + 1, X₃.length + 1, GraphPath.ofEnds y c X₁ hn₁ hc₁,
    GraphPath.ofEnds y c X₂ hn₂ hc₂, GraphPath.ofEnds y c X₃ hn₃ hc₃, by omega, by omega,
    by omega, by omega, by omega, by omega, ?_, ?_, ?_, ?_, GraphPath.ofEnds_inter d₁₂,
    GraphPath.ofEnds_inter d₁₃, GraphPath.ofEnds_inter d₂₃, hmem hX₁, hmem hX₂, hmem hX₃⟩
  · rw [GraphPath.ofEnds_vert_zero, GraphPath.ofEnds_vert_zero]
  · rw [GraphPath.ofEnds_vert_zero, GraphPath.ofEnds_vert_zero]
  · rw [GraphPath.ofEnds_vert_last, GraphPath.ofEnds_vert_last]
  · rw [GraphPath.ofEnds_vert_last, GraphPath.ofEnds_vert_last]

/-- Two cycles `c :: M` and `c :: N` with `M` and `N` disjoint form a figure eight. -/
theorem hasEightIn_ofList {S : Finset V} {c : V} {M N : List V}
    (h2M : 2 ≤ M.length) (hnM : (c :: M).Nodup) (hcM : (c :: (M ++ [c])).IsChain G.Adj)
    (h2N : 2 ≤ N.length) (hnN : (c :: N).Nodup) (hcN : (c :: (N ++ [c])).IsChain G.Adj)
    (d : ∀ v ∈ M, v ∉ N) (hS : ∀ v ∈ c :: M, v ∈ S) (hS' : ∀ v ∈ c :: N, v ∈ S) :
    HasEightIn G S := by
  refine ⟨M.length + 1, N.length + 1, GraphCycle.ofList c M h2M hnM hcM,
    GraphCycle.ofList c N h2N hnN hcN, 0, 0, ?_, ?_, ?_, ?_⟩
  · rw [GraphCycle.ofList_vert_zero, GraphCycle.ofList_vert_zero]
  · intro i j h
    by_cases hx : (GraphCycle.ofList c M h2M hnM hcM).vert i = c
    · exact ⟨GraphCycle.ofList_eq_zero hx, GraphCycle.ofList_eq_zero (h.symm.trans hx)⟩
    exfalso
    have h1 := GraphCycle.ofList_vert_mem (h2 := h2M) (hn := hnM) (hc := hcM) i
    have h2 := GraphCycle.ofList_vert_mem (h2 := h2N) (hn := hnN) (hc := hcN) j
    rw [List.mem_cons] at h1 h2
    rcases h1 with h1 | h1
    · exact hx h1
    rcases h2 with h2 | h2
    · exact hx (h.trans h2)
    exact d _ h1 (by rw [h]; exact h2)
  · intro i
    exact hS _ (GraphCycle.ofList_vert_mem (h2 := h2M) (hn := hnM) (hc := hcM) i)
  · intro j
    exact hS' _ (GraphCycle.ofList_vert_mem (h2 := h2N) (hn := hnN) (hc := hcN) j)

/-- Two disjoint cycles `x₁ :: M₁` and `x₂ :: M₂` and a path `y, X, c` from one cycle to the
other whose interior `X` avoids both form a dumbbell. -/
theorem hasDumbbellIn_ofList {S : Finset V} {x₁ x₂ y c : V} {M₁ M₂ X : List V}
    (h2₁ : 2 ≤ M₁.length) (hn₁ : (x₁ :: M₁).Nodup) (hc₁ : (x₁ :: (M₁ ++ [x₁])).IsChain G.Adj)
    (h2₂ : 2 ≤ M₂.length) (hn₂ : (x₂ :: M₂).Nodup) (hc₂ : (x₂ :: (M₂ ++ [x₂])).IsChain G.Adj)
    (hnP : (y :: (X ++ [c])).Nodup) (hcP : (y :: (X ++ [c])).IsChain G.Adj)
    (d : ∀ v ∈ x₁ :: M₁, v ∉ x₂ :: M₂) (hy : y ∈ x₁ :: M₁) (hc : c ∈ x₂ :: M₂)
    (hX : ∀ v ∈ X, v ∉ x₁ :: M₁ ∧ v ∉ x₂ :: M₂) (hS₁ : ∀ v ∈ x₁ :: M₁, v ∈ S)
    (hS₂ : ∀ v ∈ x₂ :: M₂, v ∈ S) (hSX : ∀ v ∈ X, v ∈ S) : HasDumbbellIn G S := by
  refine ⟨M₁.length + 1, M₂.length + 1, X.length + 1, GraphCycle.ofList x₁ M₁ h2₁ hn₁ hc₁,
    GraphCycle.ofList x₂ M₂ h2₂ hn₂ hc₂, GraphPath.ofEnds y c X hnP hcP, by omega, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_⟩
  · intro i j h
    exact d _ (GraphCycle.ofList_vert_mem (h2 := h2₁) (hn := hn₁) (hc := hc₁) i)
      (by rw [h]; exact GraphCycle.ofList_vert_mem (h2 := h2₂) (hn := hn₂) (hc := hc₂) j)
  · rw [GraphPath.ofEnds_vert_zero, GraphCycle.ofList_mem_range]
    exact hy
  · rw [GraphPath.ofEnds_vert_last, GraphCycle.ofList_mem_range]
    exact hc
  · intro t ht0 htl
    have hX' : (GraphPath.ofEnds y c X hnP hcP).vert t ∈ X := by
      rcases GraphPath.ofEnds_vert_mem (hn := hnP) (hc := hcP) t with h | h | h
      · have := GraphPath.ofEnds_eq_zero h
        rw [this] at ht0
        simp at ht0
      · have := GraphPath.ofEnds_eq_last h
        rw [this] at htl
        simp at htl
      · exact h
    rw [GraphCycle.ofList_mem_range, GraphCycle.ofList_mem_range]
    exact hX _ hX'
  · intro i
    exact hS₁ _ (GraphCycle.ofList_vert_mem (h2 := h2₁) (hn := hn₁) (hc := hc₁) i)
  · intro j
    exact hS₂ _ (GraphCycle.ofList_vert_mem (h2 := h2₂) (hn := hn₂) (hc := hc₂) j)
  · intro t
    rcases GraphPath.ofEnds_vert_mem (hn := hnP) (hc := hcP) t with h | h | h
    · rw [h]; exact hS₁ _ hy
    · rw [h]; exact hS₂ _ hc
    · exact hSX _ h

/-- A cycle `c :: (M₁ ++ y :: M₂)` and an ear `y, U, c` whose interior avoids the cycle form a
theta graph, provided the ear is not a single edge between neighbours on the cycle. -/
theorem hasThetaIn_of_cycle_ear {S : Finset V} {c y : V} {M₁ M₂ U : List V}
    (hn : (c :: (M₁ ++ y :: M₂)).Nodup) (hc : (c :: ((M₁ ++ y :: M₂) ++ [c])).IsChain G.Adj)
    (h2 : 1 ≤ M₁.length + M₂.length) (hnU : (y :: (U ++ [c])).Nodup)
    (hcU : (y :: (U ++ [c])).IsChain G.Adj) (hU : ∀ v ∈ U, v ∉ M₁ ∧ v ∉ M₂)
    (hlen : 1 ≤ U.length ∨ (1 ≤ M₁.length ∧ 1 ≤ M₂.length))
    (hS : ∀ v ∈ c :: (M₁ ++ y :: M₂), v ∈ S) (hSU : ∀ v ∈ U, v ∈ S) : HasThetaIn G S := by
  have hn' := hn
  rw [List.nodup_cons, List.nodup_middle, List.nodup_cons, List.nodup_append] at hn'
  obtain ⟨hcM, hyM, hM₁, hM₂, hM₁₂⟩ := hn'
  simp only [List.mem_append, List.mem_cons, not_or] at hcM hyM
  obtain ⟨hcM₁, hcy, hcM₂⟩ := hcM
  obtain ⟨hyM₁, hyM₂⟩ := hyM
  have hc₁ : (y :: (M₂ ++ [c])).IsChain G.Adj := by
    have e : c :: ((M₁ ++ y :: M₂) ++ [c]) = (c :: M₁) ++ (y :: (M₂ ++ [c])) := by simp
    rw [e] at hc
    exact hc.right_of_append
  have hc₂ : (y :: (M₁.reverse ++ [c])).IsChain G.Adj := by
    have e : c :: ((M₁ ++ y :: M₂) ++ [c]) = (c :: (M₁ ++ [y])) ++ (M₂ ++ [c]) := by simp
    rw [e] at hc
    have h1 := hc.left_of_append
    have e2 : y :: (M₁.reverse ++ [c]) = (c :: (M₁ ++ [y])).reverse := by simp
    rw [e2, List.isChain_reverse]
    exact h1.imp fun _ _ h => h.symm
  have hn₁ : (y :: (M₂ ++ [c])).Nodup :=
    nodup_cons_append_singleton.mpr ⟨fun h => hcy h.symm, hyM₂, hcM₂, hM₂⟩
  have hn₂ : (y :: (M₁.reverse ++ [c])).Nodup :=
    nodup_cons_append_singleton.mpr ⟨fun h => hcy h.symm, by rwa [List.mem_reverse],
      by rwa [List.mem_reverse], List.nodup_reverse.mpr hM₁⟩
  refine hasThetaIn_ofEnds hn₁ hc₁ hn₂ hc₂ hnU hcU ?_ ?_ ?_ ?_ ?_ ?_ (hS y (by simp))
    (hS c (by simp)) ?_ ?_ hSU
  · intro v hv hv'
    exact hM₁₂ v (List.mem_reverse.mp hv') v hv rfl
  · intro v hv hvU
    exact (hU v hvU).2 hv
  · intro v hv hvU
    exact (hU v hvU).1 (List.mem_reverse.mp hv)
  · rw [List.length_reverse]; omega
  · omega
  · rw [List.length_reverse]; omega
  · intro v hv
    exact hS v (by simp [hv])
  · intro v hv
    exact hS v (by simp [List.mem_reverse.mp hv])

/-- Rotating a cycle `x :: M` to start at any of its vertices `t`. -/
theorem rotate_cycle_list {R : V → V → Prop} {x t : V} {M : List V} (h2 : 2 ≤ M.length)
    (hn : (x :: M).Nodup) (hc : (x :: (M ++ [x])).IsChain R) (ht : t ∈ x :: M) :
    ∃ M' : List V, 2 ≤ M'.length ∧ (t :: M').Nodup ∧ (t :: (M' ++ [t])).IsChain R ∧
      ∀ v, v ∈ t :: M' ↔ v ∈ x :: M := by
  obtain ⟨l1, l2, e⟩ := List.append_of_mem ht
  have hrot : (x :: M) ~r (t :: (l2 ++ l1)) := by
    rw [e]
    exact List.isRotated_append
  refine ⟨l2 ++ l1, ?_, hrot.nodup_iff.mp hn, ?_, fun v => hrot.mem_iff.symm⟩
  · have := hrot.perm.length_eq
    simp only [List.length_cons] at this
    omega
  · have hC : Cycle.Chain R ((x :: M : List V) : Cycle V) := (Cycle.chain_coe_cons R x M).mpr hc
    rw [Cycle.coe_eq_coe.mpr hrot] at hC
    exact (Cycle.chain_coe_cons R t (l2 ++ l1)).mp hC

/-! ### Graphs of minimum degree two -/

/-- In a graph whose edges lie in `S` and whose vertices in `S` have two neighbours, a longest
path closes a cycle. -/
theorem exists_cycle_list (H : SimpleGraph V) (S : Finset V)
    (hS : ∀ v w, H.Adj v w → v ∈ S) (hdeg : ∀ v ∈ S, ∀ u, ∃ w, H.Adj v w ∧ w ≠ u)
    (hne : S.Nonempty) :
    ∃ (x : V) (M : List V), 2 ≤ M.length ∧ (x :: M).Nodup ∧
      (x :: (M ++ [x])).IsChain H.Adj ∧ ∀ v ∈ x :: M, v ∈ S := by
  classical
  obtain ⟨v₀, hv₀⟩ := hne
  have hQN : ∀ L : List V, (L ≠ [] ∧ L.Nodup ∧ L.IsChain H.Adj ∧ ∀ v ∈ L, v ∈ S) →
      L.length ≤ S.card := by
    intro L hL
    rw [← List.toFinset_card_of_nodup hL.2.1]
    exact Finset.card_le_card (fun v hv => hL.2.2.2 v (List.mem_toFinset.mp hv))
  have hQ0 : ([v₀] : List V) ≠ [] ∧ ([v₀] : List V).Nodup ∧ ([v₀] : List V).IsChain H.Adj ∧
      ∀ v ∈ ([v₀] : List V), v ∈ S :=
    ⟨List.cons_ne_nil _ _, by simp, List.IsChain.singleton v₀,
      fun v hv => by rw [List.mem_singleton.mp hv]; exact hv₀⟩
  obtain ⟨L, ⟨hL0, hnL, hcL, hSL⟩, hmax⟩ := exists_maximal_list
    (fun L : List V => L ≠ [] ∧ L.Nodup ∧ L.IsChain H.Adj ∧ ∀ v ∈ L, v ∈ S) S.card hQN hQ0
  obtain ⟨x, rest, rfl⟩ := List.exists_cons_of_ne_nil hL0
  have hxS : x ∈ S := hSL x (List.mem_cons_self ..)
  have hext : ∀ w, H.Adj x w → w ∈ x :: rest := by
    intro w hxw
    by_contra hw
    have hSw : ∀ v ∈ w :: x :: rest, v ∈ S := by
      intro v hv
      rcases List.mem_cons.mp hv with h | h
      · rw [h]; exact hS _ _ hxw.symm
      · exact hSL v h
    exact hmax w ⟨List.cons_ne_nil _ _, List.nodup_cons.mpr ⟨hw, hnL⟩,
      List.IsChain.cons_cons hxw.symm hcL, hSw⟩
  rcases rest with _ | ⟨z, rest⟩
  · exfalso
    obtain ⟨w, hxw, hwx⟩ := hdeg x hxS x
    exact hwx (List.mem_singleton.mp (hext w hxw))
  · obtain ⟨w, hxw, hwz⟩ := hdeg x hxS z
    have hwrest : w ∈ rest := by
      rcases List.mem_cons.mp (hext w hxw) with h | h
      · exact absurd h hxw.ne.symm
      rcases List.mem_cons.mp h with h | h
      · exact absurd h hwz
      exact h
    obtain ⟨r1, r2, rfl⟩ := List.append_of_mem hwrest
    have hpre : (x :: z :: (r1 ++ [w])) <+: (x :: z :: (r1 ++ w :: r2)) := ⟨r2, by simp⟩
    refine ⟨x, z :: (r1 ++ [w]), ?_, List.Nodup.sublist hpre.sublist hnL, ?_,
      fun v hv => hSL v (hpre.sublist.subset hv)⟩
    · simp only [List.length_cons, List.length_append]
      omega
    · have h1 : ((x :: z :: r1) ++ [w]).IsChain H.Adj := hcL.prefix ⟨r2, by simp⟩
      have h2 : ([w] ++ [x]).IsChain H.Adj := by simpa using hxw.symm
      have h3 := h1.append_overlap h2 (by simp)
      have e : x :: ((z :: (r1 ++ [w])) ++ [x]) = (x :: z :: r1) ++ [w] ++ [x] := by simp
      rw [e]
      exact h3

/-- A vertex `c` of a cycle `c :: M` with a neighbour `w` off the cycle, in a graph of minimum
degree two on `S`, gives a theta graph, figure eight or dumbbell: grow a longest path from `c`
through `w` avoiding the cycle and close it at its far end. -/
theorem bicyclic_of_ear (H : SimpleGraph V) (S : Finset V)
    (hS : ∀ v w, H.Adj v w → v ∈ S) (hdeg : ∀ v ∈ S, ∀ u, ∃ w, H.Adj v w ∧ w ≠ u)
    {c w : V} {M : List V} (h2 : 2 ≤ M.length) (hn : (c :: M).Nodup)
    (hc : (c :: (M ++ [c])).IsChain H.Adj) (hMS : ∀ v ∈ c :: M, v ∈ S) (hcw : H.Adj c w)
    (hw : w ∉ c :: M) : BicyclicWitness H S := by
  classical
  have hQN : ∀ L : List V, (L.Nodup ∧ L.IsChain H.Adj ∧ (∀ v ∈ L, v ∈ S) ∧
      ∃ U, L = U ++ [c] ∧ U ≠ [] ∧ ∀ v ∈ U, v ∉ c :: M) → L.length ≤ S.card := by
    intro L hL
    rw [← List.toFinset_card_of_nodup hL.1]
    exact Finset.card_le_card (fun v hv => hL.2.2.1 v (List.mem_toFinset.mp hv))
  have hQ0 : ([w, c] : List V).Nodup ∧ ([w, c] : List V).IsChain H.Adj ∧
      (∀ v ∈ ([w, c] : List V), v ∈ S) ∧
      ∃ U, ([w, c] : List V) = U ++ [c] ∧ U ≠ [] ∧ ∀ v ∈ U, v ∉ c :: M := by
    refine ⟨?_, ?_, ?_, [w], rfl, by simp, ?_⟩
    · simp [hcw.ne.symm]
    · simpa using hcw.symm
    · intro v hv
      rcases List.mem_cons.mp hv with h | h
      · rw [h]; exact hS _ _ hcw.symm
      · rw [List.mem_singleton.mp h]; exact hS _ _ hcw
    · intro v hv
      rw [List.mem_singleton.mp hv]
      exact hw
  obtain ⟨L, ⟨hnL, hcL, hSL, U, rfl, hU0, hUT⟩, hmax⟩ := exists_maximal_list
    (fun L : List V => L.Nodup ∧ L.IsChain H.Adj ∧ (∀ v ∈ L, v ∈ S) ∧
      ∃ U, L = U ++ [c] ∧ U ≠ [] ∧ ∀ v ∈ U, v ∉ c :: M) S.card hQN hQ0
  obtain ⟨u, U', rfl⟩ := List.exists_cons_of_ne_nil hU0
  have huS : u ∈ S := hSL u (by simp)
  have hpne : U' ++ [c] ≠ [] := by simp
  obtain ⟨y, huy, hyp⟩ := hdeg u huS ((U' ++ [c]).head hpne)
  have hyu : y ≠ u := huy.ne.symm
  have hUT' : ∀ v ∈ u :: U', v ∉ M := fun v hv hvM => hUT v hv (List.mem_cons_of_mem c hvM)
  by_cases hyL : y ∈ (u :: U') ++ [c]
  · have hy' : y ∈ U' ∨ y = c := by
      rcases List.mem_append.mp hyL with h | h
      · rcases List.mem_cons.mp h with h | h
        · exact absurd h hyu
        · exact Or.inl h
      · exact Or.inr (List.mem_singleton.mp h)
    rcases hy' with hyU' | hyc
    · -- the far end sees an earlier vertex of the path: a dumbbell
      obtain ⟨V1, V2, rfl⟩ := List.append_of_mem hyU'
      have hV1 : 1 ≤ V1.length := by
        rcases V1 with _ | ⟨a, V1⟩
        · exfalso
          apply hyp
          simp
        · simp
      have hnD : (u :: (V1 ++ [y])).Nodup := by
        refine List.Nodup.sublist ?_ hnL
        exact List.IsPrefix.sublist ⟨V2 ++ [c], by simp⟩
      have hcD : (u :: ((V1 ++ [y]) ++ [u])).IsChain H.Adj := by
        have h1 : ((u :: V1) ++ [y]).IsChain H.Adj := hcL.prefix ⟨V2 ++ [c], by simp⟩
        have h2' : ([y] ++ [u]).IsChain H.Adj := by simpa using huy.symm
        have h3 := h1.append_overlap h2' (by simp)
        have e : u :: ((V1 ++ [y]) ++ [u]) = (u :: V1) ++ [y] ++ [u] := by simp
        rw [e]
        exact h3
      have hsuf : (y :: (V2 ++ [c])) <:+ (u :: (V1 ++ y :: V2)) ++ [c] :=
        ⟨u :: V1, by simp⟩
      have hnP : (y :: (V2 ++ [c])).Nodup := List.Nodup.sublist hsuf.sublist hnL
      have hcP : (y :: (V2 ++ [c])).IsChain H.Adj := hcL.suffix hsuf
      have hnL' : ((u :: (V1 ++ [y])) ++ (V2 ++ [c])).Nodup := by
        have e : (u :: (V1 ++ y :: V2)) ++ [c] = (u :: (V1 ++ [y])) ++ (V2 ++ [c]) := by simp
        rw [← e]
        exact hnL
      have hdisj := (List.nodup_append.mp hnL').2.2
      have hmemU : ∀ v ∈ u :: (V1 ++ [y]), v ∈ u :: (V1 ++ y :: V2) := by
        intro v hv
        simp only [List.mem_cons, List.mem_append] at hv ⊢
        tauto
      refine Or.inr (Or.inr (hasDumbbellIn_ofList (M₁ := V1 ++ [y]) (X := V2) ?_ hnD hcD h2 hn
        hc hnP hcP ?_ (by simp) (by simp) ?_ ?_ hMS ?_))
      · simp only [List.length_append, List.length_singleton]
        omega
      · intro v hv hvC
        exact hUT v (hmemU v hv) hvC
      · intro v hv
        exact ⟨fun hv' => hdisj v hv' v (List.mem_append_left _ hv) rfl,
          hUT v (by simp [hv])⟩
      · intro v hv
        exact hSL v (List.mem_append_left _ (hmemU v hv))
      · intro v hv
        exact hSL v (by simp [hv])
    · -- the far end sees `c`: a figure eight
      have hU' : 1 ≤ U'.length := by
        rcases U' with _ | ⟨a, U'⟩
        · exfalso
          apply hyp
          simp [hyc]
        · simp
      have huc : H.Adj u c := by
        rw [← hyc]
        exact huy
      have hnN : (c :: u :: U').Nodup :=
        (List.nodup_append_comm.mp hnL : ([c] ++ (u :: U')).Nodup)
      have hcN : (c :: ((u :: U') ++ [c])).IsChain H.Adj := List.IsChain.cons_cons huc.symm hcL
      refine Or.inr (Or.inl (hasEightIn_ofList (N := u :: U') h2 hn hc ?_ hnN hcN ?_ hMS ?_))
      · simp only [List.length_cons]
        omega
      · intro v hv hvN
        exact hUT' v hvN hv
      · intro v hv
        rcases List.mem_cons.mp hv with h | h
        · rw [h]
          exact hMS c (List.mem_cons_self ..)
        · exact hSL v (List.mem_append_left _ h)
  · -- the far end sees the cycle away from `c`: a theta graph
    have hyT : y ∈ c :: M := by
      by_contra hyT
      refine hmax y ⟨List.nodup_cons.mpr ⟨hyL, hnL⟩, List.IsChain.cons_cons huy.symm hcL, ?_,
        y :: u :: U', rfl, by simp, ?_⟩
      · intro v hv
        rcases List.mem_cons.mp hv with h | h
        · rw [h]
          exact hS _ _ huy.symm
        · exact hSL v h
      · intro v hv
        rcases List.mem_cons.mp hv with h | h
        · rw [h]
          exact hyT
        · exact hUT v h
    have hyc : y ≠ c := fun h => hyL (by rw [h]; simp)
    have hyM : y ∈ M := by
      rcases List.mem_cons.mp hyT with h | h
      · exact absurd h hyc
      · exact h
    obtain ⟨M₁, M₂, rfl⟩ := List.append_of_mem hyM
    refine Or.inl (hasThetaIn_of_cycle_ear (U := u :: U') hn hc ?_
      (List.nodup_cons.mpr ⟨hyL, hnL⟩) (List.IsChain.cons_cons huy.symm hcL) ?_
      (Or.inl ?_) hMS ?_)
    · simp only [List.length_append, List.length_cons] at h2
      omega
    · intro v hv
      have := hUT v hv
      exact ⟨fun h => this (by simp [h]), fun h => this (by simp [h])⟩
    · simp only [List.length_cons]
      omega
    · intro v hv
      exact hSL v (List.mem_append_left _ hv)

/-- In a graph whose edges lie in `S` and whose vertices in `S` have two neighbours, either one
of the three shapes occurs on `S`, or some nonempty `T ⊆ S` (the vertex set of a cycle that is a
whole component) has every vertex adjacent only to at most two vertices of `T`. -/
theorem bicyclic_or_isolated (H : SimpleGraph V) (S : Finset V)
    (hS : ∀ v w, H.Adj v w → v ∈ S) (hdeg : ∀ v ∈ S, ∀ u, ∃ w, H.Adj v w ∧ w ≠ u)
    (hne : S.Nonempty) :
    BicyclicWitness H S ∨ ∃ T : Finset V, T ⊆ S ∧ T.Nonempty ∧
      ∀ t ∈ T, ∃ p ∈ T, ∃ q ∈ T, ∀ w, H.Adj t w → w = p ∨ w = q := by
  classical
  obtain ⟨x, M, h2, hn, hc, hMS⟩ := exists_cycle_list H S hS hdeg hne
  by_cases hiso : ∀ t ∈ x :: M, ∃ p ∈ x :: M, ∃ q ∈ x :: M, ∀ w, H.Adj t w → w = p ∨ w = q
  · right
    refine ⟨(x :: M).toFinset, fun v hv => hMS v (List.mem_toFinset.mp hv),
      ⟨x, List.mem_toFinset.mpr (List.mem_cons_self ..)⟩, ?_⟩
    intro t ht
    obtain ⟨p, hp, q, hq, h⟩ := hiso t (List.mem_toFinset.mp ht)
    exact ⟨p, List.mem_toFinset.mpr hp, q, List.mem_toFinset.mpr hq, h⟩
  · left
    push Not at hiso
    obtain ⟨t, ht, hall⟩ := hiso
    obtain ⟨M', h2', hn', hc', hmem⟩ := rotate_cycle_list h2 hn hc ht
    have hM'ne : M' ≠ [] := by
      intro h
      rw [h] at h2'
      simp at h2'
    obtain ⟨w, htw, hwp, hwq⟩ := hall (M'.getLast hM'ne)
      ((hmem _).mp (List.mem_cons_of_mem t (List.getLast_mem hM'ne)))
      (M'.head hM'ne) ((hmem _).mp (List.mem_cons_of_mem t (List.head_mem hM'ne)))
    have hMS' : ∀ v ∈ t :: M', v ∈ S := fun v hv => hMS v ((hmem v).mp hv)
    by_cases hw : w ∈ t :: M'
    · -- a chord
      have hwt : w ≠ t := htw.ne.symm
      have hwM : w ∈ M' := by
        rcases List.mem_cons.mp hw with h | h
        · exact absurd h hwt
        · exact h
      obtain ⟨M₁, M₂, rfl⟩ := List.append_of_mem hwM
      have hM₁ : 1 ≤ M₁.length := by
        rcases M₁ with _ | ⟨a, M₁⟩
        · exfalso
          apply hwq
          simp
        · simp
      have hM₂ : 1 ≤ M₂.length := by
        rcases M₂ with _ | ⟨a, M₂⟩
        · exfalso
          apply hwp
          simp
        · simp
      exact Or.inl (hasThetaIn_of_cycle_ear (U := []) hn' hc' (by omega) (by simp [hwt])
        (by simpa using htw.symm) (by simp) (Or.inr ⟨hM₁, hM₂⟩) hMS' (by simp))
    · exact bicyclic_of_ear H S hS hdeg h2' hn' hc' hMS' htw hw

/-- If every vertex of `T` lies on edges of `A` only to at most two vertices of `T`, then at most
`|T|` edges of `A` meet `T` (double counting). -/
theorem card_touching_le (A B : Finset (Sym2 V)) (hdiag : ∀ e ∈ A, ¬ e.IsDiag) (T : Finset V)
    (hBA : ∀ e ∈ B, e ∈ A ∧ ∃ v ∈ T, v ∈ e)
    (hT : ∀ t ∈ T, ∃ p ∈ T, ∃ q ∈ T, ∀ w, s(t, w) ∈ A → w = p ∨ w = q) :
    B.card ≤ T.card := by
  classical
  have hB : ∀ e ∈ B, ∃ a b, a ≠ b ∧ a ∈ T ∧ b ∈ T ∧ e = s(a, b) := by
    intro e he
    obtain ⟨heA, v, hvT, hve⟩ := hBA e he
    obtain ⟨w, rfl⟩ := Sym2.mem_iff_exists.mp hve
    obtain ⟨p, hp, q, hq, hpq⟩ := hT v hvT
    have hvw : v ≠ w := fun h => hdiag _ heA (Sym2.mk_isDiag_iff.mpr h)
    refine ⟨v, w, hvw, hvT, ?_, rfl⟩
    rcases hpq w heA with h | h
    · rw [h]; exact hp
    · rw [h]; exact hq
  have hdeg : ∀ t ∈ T, (B.filter (fun e => t ∈ e)).card ≤ 2 := by
    intro t ht
    obtain ⟨p, -, q, -, hpq⟩ := hT t ht
    have hsub : B.filter (fun e => t ∈ e) ⊆ {s(t, p), s(t, q)} := by
      intro e he
      rw [Finset.mem_filter] at he
      obtain ⟨heB, hte⟩ := he
      obtain ⟨w, rfl⟩ := Sym2.mem_iff_exists.mp hte
      rcases hpq w (hBA _ heB).1 with h | h
      · rw [h]; exact Finset.mem_insert_self _ _
      · rw [h]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    exact (Finset.card_le_card hsub).trans Finset.card_le_two
  have hpair : ∀ e ∈ B, (T.filter (fun t => t ∈ e)).card = 2 := by
    intro e he
    obtain ⟨a, b, hab, ha, hb, rfl⟩ := hB e he
    have h : T.filter (fun t => t ∈ s(a, b)) = {a, b} := by
      ext t
      simp only [Finset.mem_filter, Sym2.mem_iff, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · exact fun h => h.2
      · rintro (h | h)
        · rw [h]; exact ⟨ha, Or.inl rfl⟩
        · rw [h]; exact ⟨hb, Or.inr rfl⟩
    rw [h]
    exact Finset.card_pair_eq_two_iff.mpr hab
  have hswap : ∑ e ∈ B, (T.filter (fun t => t ∈ e)).card =
      ∑ t ∈ T, (B.filter (fun e => t ∈ e)).card := by
    simp only [Finset.card_filter]
    exact Finset.sum_comm
  have h1 : ∑ e ∈ B, (T.filter (fun t => t ∈ e)).card = 2 * B.card := by
    rw [Finset.sum_congr rfl hpair, Finset.sum_const, smul_eq_mul, mul_comm]
  have h2 : ∑ t ∈ T, (B.filter (fun e => t ∈ e)).card ≤ 2 * T.card := by
    calc ∑ t ∈ T, (B.filter (fun e => t ∈ e)).card ≤ ∑ _t ∈ T, 2 := Finset.sum_le_sum hdeg
      _ = 2 * T.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  omega

/-- The edge set `A` read as a graph: `v` and `w` are adjacent exactly when `s(v, w) ∈ A`. -/
theorem fromEdgeSet_adj_iff {A : Finset (Sym2 V)} (hdiag : ∀ e ∈ A, ¬ e.IsDiag) (v w : V) :
    (SimpleGraph.fromEdgeSet (A : Set (Sym2 V))).Adj v w ↔ s(v, w) ∈ A := by
  rw [SimpleGraph.fromEdgeSet_adj, Finset.mem_coe]
  constructor
  · exact fun h => h.1
  · intro h
    refine ⟨h, fun hvw => hdiag _ h ?_⟩
    rw [hvw]
    exact Sym2.mk_isDiag_iff.mpr rfl

/-- The induction behind `bicyclic_of_card_lt`, on `n = |S|`. -/
theorem bicyclic_core (n : ℕ) : ∀ (S : Finset V) (A : Finset (Sym2 V)), S.card = n →
    (∀ e ∈ A, ¬ e.IsDiag) → (∀ e ∈ A, ∀ v ∈ e, v ∈ S) → S.card < A.card →
    BicyclicWitness (SimpleGraph.fromEdgeSet (A : Set (Sym2 V))) S := by
  classical
  refine Nat.strong_induction_on n ?_
  intro n ih S A hSn hdiag hAS hlt
  -- deleting a nonempty `T ⊆ S` that meets at most `|T|` edges keeps more edges than vertices
  have reduce : ∀ T : Finset V, T ⊆ S → T.Nonempty → ∀ B : Finset (Sym2 V),
      (∀ e ∈ A, ∀ v ∈ T, v ∈ e → e ∈ B) → B.card ≤ T.card →
      BicyclicWitness (SimpleGraph.fromEdgeSet (A : Set (Sym2 V))) S := by
    intro T hTS hTne B hB hBT
    -- the edges of `A` missing `T`, fixed once as a local so that every count below refers to
    -- the same finset
    obtain ⟨F, hF⟩ : ∃ F : Finset (Sym2 V), ∀ e, e ∈ F ↔ e ∈ A ∧ ∀ v ∈ T, v ∉ e :=
      ⟨A.filter (fun e => ∀ v ∈ T, v ∉ e), fun e => Finset.mem_filter⟩
    have hsub : A ⊆ B ∪ F := by
      intro e he
      by_cases h : ∀ v ∈ T, v ∉ e
      · exact Finset.mem_union_right _ ((hF e).mpr ⟨he, h⟩)
      · push Not at h
        obtain ⟨v, hvT, hve⟩ := h
        exact Finset.mem_union_left _ (hB e he v hvT hve)
    have hcard1 : A.card ≤ B.card + F.card := by
      refine (Finset.card_le_card hsub).trans ?_
      convert Finset.card_union_le B F
    have hTS' : (S \ T).card = S.card - T.card := Finset.card_sdiff_of_subset hTS
    have hT0 : 0 < T.card := Finset.card_pos.mpr hTne
    have hTle : T.card ≤ S.card := Finset.card_le_card hTS
    have hW := ih (S \ T).card (by omega) (S \ T) F rfl
      (fun e he => hdiag e ((hF e).mp he).1)
      (fun e he v hv => Finset.mem_sdiff.mpr ⟨hAS e ((hF e).mp he).1 v hv,
        fun hvT => ((hF e).mp he).2 v hvT hv⟩)
      (by omega)
    refine bicyclicWitness_mono ?_ (fun x hx => (Finset.mem_sdiff.mp hx).1) hW
    apply SimpleGraph.fromEdgeSet_mono
    intro e he
    exact ((hF e).mp (Finset.mem_coe.mp he)).1
  have hadj := fromEdgeSet_adj_iff hdiag
  by_cases hlow : ∃ v ∈ S, (A.filter (fun e => v ∈ e)).card ≤ 1
  · -- a vertex on at most one edge
    obtain ⟨v, hvS, hv⟩ := hlow
    refine reduce {v} (Finset.singleton_subset_iff.mpr hvS) (Finset.singleton_nonempty v)
      (A.filter (fun e => v ∈ e)) ?_ (by rw [Finset.card_singleton]; exact hv)
    intro e he w hw hwe
    rw [Finset.mem_singleton.mp hw] at hwe
    exact Finset.mem_filter.mpr ⟨he, hwe⟩
  push Not at hlow
  have hdeg : ∀ v ∈ S, ∀ u, ∃ w, (SimpleGraph.fromEdgeSet (A : Set (Sym2 V))).Adj v w ∧
      w ≠ u := by
    intro v hv u
    obtain ⟨e₁, he₁, e₂, he₂, h12⟩ := Finset.one_lt_card.mp (hlow v hv)
    obtain ⟨e, he, hne⟩ : ∃ e ∈ A.filter (fun e => v ∈ e), e ≠ s(v, u) := by
      by_cases h : e₁ = s(v, u)
      · exact ⟨e₂, he₂, fun h' => h12 (h.trans h'.symm)⟩
      · exact ⟨e₁, he₁, h⟩
    rw [Finset.mem_filter] at he
    obtain ⟨w, rfl⟩ := Sym2.mem_iff_exists.mp he.2
    exact ⟨w, (hadj v w).mpr he.1, fun hwu => hne (by rw [hwu])⟩
  have hSadj : ∀ v w, (SimpleGraph.fromEdgeSet (A : Set (Sym2 V))).Adj v w → v ∈ S :=
    fun v w h => hAS _ ((hadj v w).mp h) v (Sym2.mem_mk_left v w)
  have hSne : S.Nonempty := by
    obtain ⟨e, he⟩ := Finset.card_pos.mp (show 0 < A.card by omega)
    exact ⟨e.out.1, hAS e he _ (Sym2.out_fst_mem e)⟩
  rcases bicyclic_or_isolated _ S hSadj hdeg hSne with hW | ⟨T, hTS, hTne, hT⟩
  · exact hW
  · -- a cycle that is a whole component
    refine reduce T hTS hTne (A.filter (fun e => ∃ v ∈ T, v ∈ e)) ?_ ?_
    · intro e he v hvT hve
      exact Finset.mem_filter.mpr ⟨he, v, hvT, hve⟩
    · refine card_touching_le A _ hdiag T (fun e he => Finset.mem_filter.mp he) ?_
      intro t ht
      obtain ⟨p, hp, q, hq, h⟩ := hT t ht
      exact ⟨p, hp, q, hq, fun w hw => h w ((hadj t w).mpr hw)⟩

end BicyclicProof

end Lists

/-! ### The lemma -/

/-- **Lemma 6** (`lem_bicyclic`), in the form used by the twelve-vertex arguments: if `S` is a
set of vertices and `A` a set of edges of `G` with both ends in `S`, and `|S| < |A|`, then the
graph formed by the edges `A` contains, with all its vertices in `S`, a theta graph, two cycles
with exactly one common vertex, or two vertex-disjoint cycles joined by a path whose inner
vertices lie on neither cycle. No connectivity is assumed: some part of the subgraph has more
edges than vertices. -/
theorem bicyclic_of_card_lt {V : Type*} [DecidableEq V] (G : SimpleGraph V) (S : Finset V)
    (A : Finset (Sym2 V)) (hA : ∀ e ∈ A, e ∈ G.edgeSet) (hAS : ∀ e ∈ A, ∀ v ∈ e, v ∈ S)
    (hlt : S.card < A.card) : BicyclicWitness (SimpleGraph.fromEdgeSet (A : Set (Sym2 V))) S :=
  BicyclicProof.bicyclic_core S.card S A rfl
    (fun e he => G.not_isDiag_of_mem_edgeSet (hA e he)) hAS hlt

/-- **Lemma 6** (`lem_bicyclic`), as printed: "A connected graph `K` with more edges than
vertices contains, on at most `|V(K)|` vertices, a theta graph, or two cycles with exactly one
common vertex, or two vertex-disjoint cycles joined by a path whose inner vertices lie on neither
cycle." The witness lies in `K`, so it has at most `|V(K)|` vertices; connectivity is not used. -/
theorem paper_bicyclic {W : Type*} [Fintype W] [DecidableEq W] (K : SimpleGraph W)
    [DecidableRel K.Adj] (hK : K.Connected) (hlt : Fintype.card W < K.edgeFinset.card) :
    BicyclicWitness K Finset.univ := by
  have h := bicyclic_of_card_lt K Finset.univ K.edgeFinset
    (fun e he => SimpleGraph.mem_edgeFinset.mp he) (fun _ _ _ _ => Finset.mem_univ _)
    (by rw [Finset.card_univ]; exact hlt)
  rwa [SimpleGraph.coe_edgeFinset, SimpleGraph.fromEdgeSet_edgeSet] at h

/-! ### Two paths with common ends form a cycle; theta graphs -/

section TwoPaths

variable {V : Type*} {G : SimpleGraph V}

theorem GraphPath.vert_congr {l : ℕ} (P : GraphPath G l) {m m' : ℕ} (hm : m < l + 1)
    (hm' : m' < l + 1) (h : m = m') : P.vert ⟨m, hm⟩ = P.vert ⟨m', hm'⟩ := by
  subst h
  rfl

theorem GraphPath.adj_succ {l : ℕ} (P : GraphPath G l) {m m' : ℕ} (hm : m < l + 1)
    (hm' : m' < l + 1) (h : m' = m + 1) : G.Adj (P.vert ⟨m, hm⟩) (P.vert ⟨m', hm'⟩) := by
  subst h
  exact P.adj ⟨m, by omega⟩

namespace BicyclicProof

/-- Vertex `k` of the closed walk that runs along `P` and back along `Q`. -/
def twoPathsVert {a b : ℕ} (P : GraphPath G a) (Q : GraphPath G b) (k : ℕ) : V :=
  if h : k ≤ a then P.vert ⟨k, by omega⟩ else Q.vert ⟨a + b - k, by omega⟩

theorem twoPathsVert_of_le {a b k : ℕ} (P : GraphPath G a) (Q : GraphPath G b) (h : k ≤ a) :
    twoPathsVert P Q k = P.vert ⟨k, by omega⟩ := by
  rw [twoPathsVert, dite_eq_left h]

theorem twoPathsVert_of_lt {a b k : ℕ} (P : GraphPath G a) (Q : GraphPath G b) (h : a < k) :
    twoPathsVert P Q k = Q.vert ⟨a + b - k, by omega⟩ := by
  rw [twoPathsVert, dite_eq_right (show ¬ k ≤ a by omega)]

theorem twoPaths_one_le {a b : ℕ} (P : GraphPath G a) (Q : GraphPath G b) (hab : 3 ≤ a + b)
    (h0 : P.vert 0 = Q.vert 0) (hl : P.vert (Fin.last a) = Q.vert (Fin.last b)) :
    1 ≤ a ∧ 1 ≤ b := by
  constructor
  · by_contra h
    have ha : a = 0 := by omega
    subst ha
    have e : Q.vert 0 = Q.vert (Fin.last b) :=
      h0.symm.trans ((congrArg P.vert (Fin.ext (by simp))).trans hl)
    have := congrArg Fin.val (Q.inj e)
    simp at this
    omega
  · by_contra h
    have hb : b = 0 := by omega
    subst hb
    have e : P.vert 0 = P.vert (Fin.last a) :=
      h0.trans ((congrArg Q.vert (Fin.ext (by simp))).trans hl.symm)
    have := congrArg Fin.val (P.inj e)
    simp at this
    omega

theorem twoPathsVert_injective {a b : ℕ} (P : GraphPath G a) (Q : GraphPath G b)
    (hPQ : ∀ i j, P.vert i = Q.vert j → (i = 0 ∧ j = 0) ∨ (i = Fin.last a ∧ j = Fin.last b)) :
    Function.Injective (fun i : Fin (a + b) => twoPathsVert P Q i.val) := by
  intro i j hij
  have hij' : twoPathsVert P Q i.val = twoPathsVert P Q j.val := hij
  have hi := i.isLt
  have hj := j.isLt
  apply Fin.ext
  have cross : ∀ m n : ℕ, m ≤ a → a < n → n < a + b →
      twoPathsVert P Q m ≠ twoPathsVert P Q n := by
    intro m n hm hn1 hn2 h
    rw [twoPathsVert_of_le P Q hm, twoPathsVert_of_lt P Q hn1] at h
    rcases hPQ _ _ h with ⟨_, h2⟩ | ⟨_, h2⟩
    · have := congrArg Fin.val h2
      simp at this
      omega
    · have := congrArg Fin.val h2
      simp at this
      omega
  rcases Nat.lt_or_ge a i.val with hia | hia <;> rcases Nat.lt_or_ge a j.val with hja | hja
  · rw [twoPathsVert_of_lt P Q hia, twoPathsVert_of_lt P Q hja] at hij'
    have := congrArg Fin.val (Q.inj hij')
    simp at this
    omega
  · exact absurd hij'.symm (cross _ _ hja hia hi)
  · exact absurd hij' (cross _ _ hia hja hj)
  · rw [twoPathsVert_of_le P Q hia, twoPathsVert_of_le P Q hja] at hij'
    have := congrArg Fin.val (P.inj hij')
    simpa using this

theorem twoPathsVert_adj {a b : ℕ} (P : GraphPath G a) (Q : GraphPath G b) (hab : 3 ≤ a + b)
    (h0 : P.vert 0 = Q.vert 0) (hl : P.vert (Fin.last a) = Q.vert (Fin.last b))
    (k : ℕ) (hk : k < a + b) :
    G.Adj (twoPathsVert P Q k) (twoPathsVert P Q ((k + 1) % (a + b))) := by
  obtain ⟨ha, hb⟩ := twoPaths_one_le P Q hab h0 hl
  have hzero : P.vert ⟨0, by omega⟩ = Q.vert ⟨0, by omega⟩ := h0
  have hend : ∀ (h : k < a + 1), k = a → P.vert ⟨k, h⟩ = Q.vert ⟨b, by omega⟩ := by
    intro h hka
    rw [P.vert_congr h (by omega : a < a + 1) hka]
    exact hl
  rcases Nat.lt_or_ge (k + 1) (a + b) with hk1 | hk1
  · rw [Nat.mod_eq_of_lt hk1]
    rcases Nat.lt_or_ge k a with hka | hka
    · rw [twoPathsVert_of_le P Q (by omega : k ≤ a),
        twoPathsVert_of_le P Q (by omega : k + 1 ≤ a)]
      exact P.adj_succ _ _ rfl
    · rcases Nat.lt_or_ge a k with hak | hak
      · rw [twoPathsVert_of_lt P Q hak, twoPathsVert_of_lt P Q (by omega : a < k + 1)]
        exact SimpleGraph.Adj.symm (Q.adj_succ _ _ (by omega))
      · have hka' : k = a := le_antisymm hak hka
        rw [twoPathsVert_of_le P Q hak, twoPathsVert_of_lt P Q (by omega : a < k + 1),
          hend _ hka']
        exact SimpleGraph.Adj.symm (Q.adj_succ _ _ (by omega))
  · have hk1' : k + 1 = a + b := by omega
    rw [hk1', Nat.mod_self, twoPathsVert_of_le P Q (Nat.zero_le a), hzero]
    rcases Nat.lt_or_ge a k with hak | hak
    · rw [twoPathsVert_of_lt P Q hak]
      exact SimpleGraph.Adj.symm (Q.adj_succ _ _ (by omega))
    · have hka' : k = a := by omega
      rw [twoPathsVert_of_le P Q hak, hend _ hka']
      exact SimpleGraph.Adj.symm (Q.adj_succ _ _ (by omega))

end BicyclicProof

/-- Two paths `P` and `Q` with `a` and `b` edges, `a + b ≥ 3`, between the same two vertices and
meeting only at their ends form a cycle with `a + b` edges: along `P`, then back along `Q`. Its
vertex set is the union of theirs (`GraphCycle.ofTwoPaths_mem_range`). -/
def GraphCycle.ofTwoPaths {a b : ℕ} (P : GraphPath G a) (Q : GraphPath G b) (hab : 3 ≤ a + b)
    (h0 : P.vert 0 = Q.vert 0) (hl : P.vert (Fin.last a) = Q.vert (Fin.last b))
    (hPQ : ∀ i j, P.vert i = Q.vert j → (i = 0 ∧ j = 0) ∨ (i = Fin.last a ∧ j = Fin.last b)) :
    GraphCycle G (a + b) where
  three_le := hab
  vert i := BicyclicProof.twoPathsVert P Q i.val
  inj := BicyclicProof.twoPathsVert_injective P Q hPQ
  adj i := BicyclicProof.twoPathsVert_adj P Q hab h0 hl i.val i.isLt

theorem GraphCycle.ofTwoPaths_mem_range {a b : ℕ} {P : GraphPath G a} {Q : GraphPath G b}
    {hab : 3 ≤ a + b} {h0 : P.vert 0 = Q.vert 0}
    {hl : P.vert (Fin.last a) = Q.vert (Fin.last b)}
    {hPQ : ∀ i j, P.vert i = Q.vert j → (i = 0 ∧ j = 0) ∨ (i = Fin.last a ∧ j = Fin.last b)}
    {v : V} :
    v ∈ Set.range (GraphCycle.ofTwoPaths P Q hab h0 hl hPQ).vert ↔
      v ∈ Set.range P.vert ∨ v ∈ Set.range Q.vert := by
  obtain ⟨ha, hb⟩ := BicyclicProof.twoPaths_one_le P Q hab h0 hl
  constructor
  · rintro ⟨i, rfl⟩
    show BicyclicProof.twoPathsVert P Q i.val ∈ Set.range P.vert ∨
      BicyclicProof.twoPathsVert P Q i.val ∈ Set.range Q.vert
    rcases Nat.lt_or_ge a i.val with h | h
    · rw [BicyclicProof.twoPathsVert_of_lt P Q h]
      exact Or.inr ⟨_, rfl⟩
    · rw [BicyclicProof.twoPathsVert_of_le P Q h]
      exact Or.inl ⟨_, rfl⟩
  · rintro (⟨i, rfl⟩ | ⟨j, rfl⟩)
    · have hi := i.isLt
      refine ⟨⟨i.val, by omega⟩, ?_⟩
      show BicyclicProof.twoPathsVert P Q i.val = P.vert i
      exact BicyclicProof.twoPathsVert_of_le P Q (by omega)
    · have hj := j.isLt
      by_cases hj0 : j.val = 0
      · refine ⟨⟨0, by omega⟩, ?_⟩
        show BicyclicProof.twoPathsVert P Q 0 = Q.vert j
        rw [BicyclicProof.twoPathsVert_of_le P Q (Nat.zero_le a)]
        exact h0.trans (Q.vert_congr (by first | omega | simp) hj hj0.symm)
      · by_cases hjb : j.val = b
        · refine ⟨⟨a, by omega⟩, ?_⟩
          show BicyclicProof.twoPathsVert P Q a = Q.vert j
          rw [BicyclicProof.twoPathsVert_of_le P Q le_rfl]
          exact hl.trans (Q.vert_congr (by omega) hj hjb.symm)
        · refine ⟨⟨a + b - j.val, by omega⟩, ?_⟩
          show BicyclicProof.twoPathsVert P Q (a + b - j.val) = Q.vert j
          rw [BicyclicProof.twoPathsVert_of_lt P Q (k := a + b - j.val) (by omega)]
          exact Q.vert_congr _ hj (by omega)

/-- A theta graph whose three paths have `a`, `b` and `c` edges has exactly `a + b + c - 1`
vertices. -/
theorem theta_card_vertices [DecidableEq V] {a b c : ℕ} (P : GraphPath G a)
    (Q : GraphPath G b) (R : GraphPath G c) (ha : 1 ≤ a) (hPQ0 : P.vert 0 = Q.vert 0)
    (hPR0 : P.vert 0 = R.vert 0) (hPQl : P.vert (Fin.last a) = Q.vert (Fin.last b))
    (hPRl : P.vert (Fin.last a) = R.vert (Fin.last c))
    (hPQ : ∀ i j, P.vert i = Q.vert j → (i = 0 ∧ j = 0) ∨ (i = Fin.last a ∧ j = Fin.last b))
    (hPR : ∀ i j, P.vert i = R.vert j → (i = 0 ∧ j = 0) ∨ (i = Fin.last a ∧ j = Fin.last c))
    (hQR : ∀ i j, Q.vert i = R.vert j → (i = 0 ∧ j = 0) ∨ (i = Fin.last b ∧ j = Fin.last c)) :
    (Finset.univ.image P.vert ∪ Finset.univ.image Q.vert ∪ Finset.univ.image R.vert).card =
      a + b + c - 1 := by
  have huw : P.vert 0 ≠ P.vert (Fin.last a) := by
    intro h
    have := congrArg Fin.val (P.inj h)
    simp at this
    omega
  have hcP : (Finset.univ.image P.vert).card = a + 1 := by
    rw [Finset.card_image_of_injective _ P.inj, Finset.card_univ, Fintype.card_fin]
  have hcQ : (Finset.univ.image Q.vert).card = b + 1 := by
    rw [Finset.card_image_of_injective _ Q.inj, Finset.card_univ, Fintype.card_fin]
  have hcR : (Finset.univ.image R.vert).card = c + 1 := by
    rw [Finset.card_image_of_injective _ R.inj, Finset.card_univ, Fintype.card_fin]
  have hPQi : Finset.univ.image P.vert ∩ Finset.univ.image Q.vert =
      {P.vert 0, P.vert (Fin.last a)} := by
    ext v
    simp only [Finset.mem_inter, Finset.mem_image, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨i, rfl⟩, ⟨j, hj⟩⟩
      rcases hPQ i j hj.symm with ⟨h, -⟩ | ⟨h, -⟩
      · rw [h]; exact Or.inl rfl
      · rw [h]; exact Or.inr rfl
    · rintro (h | h)
      · rw [h]; exact ⟨⟨0, rfl⟩, ⟨0, hPQ0.symm⟩⟩
      · rw [h]; exact ⟨⟨Fin.last a, rfl⟩, ⟨Fin.last b, hPQl.symm⟩⟩
  have hPQRi : (Finset.univ.image P.vert ∪ Finset.univ.image Q.vert) ∩
      Finset.univ.image R.vert = {P.vert 0, P.vert (Fin.last a)} := by
    ext v
    simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨i, rfl⟩ | ⟨j, rfl⟩, ⟨k, hk⟩⟩
      · rcases hPR i k hk.symm with ⟨h, -⟩ | ⟨h, -⟩
        · rw [h]; exact Or.inl rfl
        · rw [h]; exact Or.inr rfl
      · rcases hQR j k hk.symm with ⟨h, -⟩ | ⟨h, -⟩
        · rw [h]; exact Or.inl hPQ0.symm
        · rw [h]; exact Or.inr hPQl.symm
    · rintro (h | h)
      · rw [h]; exact ⟨Or.inl ⟨0, rfl⟩, ⟨0, hPR0.symm⟩⟩
      · rw [h]; exact ⟨Or.inl ⟨Fin.last a, rfl⟩, ⟨Fin.last c, hPRl.symm⟩⟩
  have hpair : ({P.vert 0, P.vert (Fin.last a)} : Finset V).card = 2 :=
    Finset.card_pair_eq_two_iff.mpr huw
  have e1 := Finset.card_union_add_card_inter (Finset.univ.image P.vert)
    (Finset.univ.image Q.vert)
  have e2 := Finset.card_union_add_card_inter
    (Finset.univ.image P.vert ∪ Finset.univ.image Q.vert) (Finset.univ.image R.vert)
  rw [hPQi, hpair, hcP, hcQ] at e1
  rw [hPQRi, hpair, hcR] at e2
  omega

/-- A theta graph on `S` whose paths have `a`, `b` and `c` edges gives cycles of lengths
`a + b`, `a + c` and `b + c`, and `a + b + c - 1 ≤ |S|`. -/
theorem HasThetaIn.exists_cycles [DecidableEq V] {S : Finset V} (h : HasThetaIn G S) :
    ∃ a b c : ℕ, 1 ≤ a ∧ 1 ≤ b ∧ 1 ≤ c ∧ (2 ≤ a ∨ 2 ≤ b) ∧ (2 ≤ a ∨ 2 ≤ c) ∧
      (2 ≤ b ∨ 2 ≤ c) ∧ HasSimpleCycle G (a + b) ∧ HasSimpleCycle G (a + c) ∧
      HasSimpleCycle G (b + c) ∧ a + b + c - 1 ≤ S.card := by
  obtain ⟨a, b, c, P, Q, R, ha, hb, hc, hab, hac, hbc, hPQ0, hPR0, hPQl, hPRl, hPQ, hPR, hQR,
    hPS, hQS, hRS⟩ := h
  refine ⟨a, b, c, ha, hb, hc, hab, hac, hbc,
    (GraphCycle.ofTwoPaths P Q (by omega) hPQ0 hPQl hPQ).hasSimpleCycle,
    (GraphCycle.ofTwoPaths P R (by omega) hPR0 hPRl hPR).hasSimpleCycle,
    (GraphCycle.ofTwoPaths Q R (by omega) (hPQ0.symm.trans hPR0) (hPQl.symm.trans hPRl)
      hQR).hasSimpleCycle, ?_⟩
  rw [← theta_card_vertices P Q R ha hPQ0 hPR0 hPQl hPRl hPQ hPR hQR]
  apply Finset.card_le_card
  intro v hv
  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hv
  rcases hv with (⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩
  · exact hPS i
  · exact hQS i
  · exact hRS i

end TwoPaths

end ConwayThrackle
