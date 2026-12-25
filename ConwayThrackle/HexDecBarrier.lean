/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ConwayThrackle.DischargingLadder
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Theorem 1.2: $C_8$-Free Hex-Dec Grid $G_{\mathrm{HD}}(r)$ and 1-Subdivided Grid Barrier

Formalizes Theorem 1.2 of the `conway-thrackle` finding on genuine Mathlib `SimpleGraph`s:

1. **Hex-Dec Grid `HexDecGrid (r : ℕ) : SimpleGraph (Fin r × Fin r × Fin 6)`**:
   - Exact vertex count $n = 6 r^2$ (`card_hdVert`) and exact edge count $m = 8 r^2 - 2 r$ for
     all $r \ge 1$ (`card_edges_hexDecGrid`), satisfying $3 m + 6 r = 4 n$ (`hexDecGrid_asymptotic_law`,
     so $m / n = \frac{4}{3} - \frac{1}{3 r} \to \frac{4}{3}$).
   - Explicit 2-coloring `hdColor` (`hexDecGrid_isBipartite`), proving every cycle has even length.
   - Complete simple-cycle classification (`hexDecGrid_cycle_dichotomy`): for every $r$, any simple
     cycle in `HexDecGrid r` is **either** confined to a single site `(i, j)` with exact length $6$,
     **or** traverses at least $4$ inter-site link edges ($2$ horizontal and $2$ vertical) plus at
     least $1$ internal degree-$2$ hexagon vertex (`t ∈ {1, 4}` via potential `hdPot`) and has even
     length $\ge 10$.
   - Immediate corollaries: `HexDecGrid r` contains **no $C_3$, no $C_4$, and no $C_8$** (no cycle
     of length $\le 9$ other than its $r^2$ pairwise vertex-disjoint site $6$-cycles), while for
     $r \ge 2$ every internal plaquette forms a genuine $10$-cycle (`hexDecGrid_hasSimpleCycle_ten`).
   - Explicit calibrations at $r = 2$ ($n = 24, m = 28$) and $r = 3$ ($n = 54, m = 66$).
2. **1-Subdivided Square Grid `SubdividedGrid (r : ℕ)` ($S_1(\boxplus_{r \times r})$)**:
   - Constructed on `SGVert r` with exact vertex count $n = 3 r^2 - 2 r$ (`card_sgVert`), exact
     edge count $m = 4 r (r - 1)$ (`card_edges_subdividedGrid`, $3 m + 4 r = 4 n$), bipartiteness
     (`subdividedGrid_isBipartite`), and exact girth $8$ for all $r \ge 2$
     (`subdividedGrid_girth_ge_eight`, `subdividedGrid_hasSimpleCycle_eight`).
-/

@[expose] public section

namespace ConwayThrackle

open Finset

/-! ### Simple Cycles on Mathlib `SimpleGraph V` -/

/-- `HasSimpleCycle G k` asserts that `G` contains a simple cycle of exact length `k ≥ 3`:
an injective map `c : Fin k → V` with cyclic adjacency `G.Adj (c s) (c (cycNext s))`. -/
def HasSimpleCycle {V : Type*} (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ (hk : 3 ≤ k) (c : Fin k → V), Function.Injective c ∧
    ∀ s : Fin k, G.Adj (c s) (c (cycNext (by omega : 0 < k) s))

/-- Every simple cycle in a 2-colored (`Fin 2`) graph has even length. -/
theorem even_of_coloring_two_cycle {V : Type*} {G : SimpleGraph V}
    (col : G.Coloring (Fin 2)) {k : ℕ} (hcyc : HasSimpleCycle G k) :
    Even k := by
  rcases hcyc with ⟨hk, c, _, hadj⟩
  have hstep : ∀ m : ℕ, m ≤ k →
      (col (c ⟨m % k, Nat.mod_lt _ (by omega)⟩)).val =
        ((col (c ⟨0, by omega⟩)).val + m) % 2 := by
    intro m hm
    induction m with
    | zero =>
      simp only [Nat.zero_mod, Nat.add_zero]
      exact (Nat.mod_eq_of_lt (col (c ⟨0, by omega⟩)).isLt).symm
    | succ m ih =>
      have hprev := ih (by omega)
      let sm : Fin k := ⟨m % k, Nat.mod_lt _ (by omega)⟩
      have hne : col (c sm) ≠ col (c (cycNext (by omega : 0 < k) sm)) :=
        col.valid (hadj sm)
      have hnext_eq : cycNext (by omega : 0 < k) sm =
          ⟨(m + 1) % k, Nat.mod_lt _ (by omega)⟩ := by
        ext
        simp only [cycNext, sm]
        rw [Nat.add_mod (m % k) 1 k, Nat.mod_mod, ← Nat.add_mod]
      rw [hnext_eq] at hne
      have hv1 := (col (c sm)).isLt
      have hv2 := (col (c ⟨(m + 1) % k, Nat.mod_lt _ (by omega)⟩)).isLt
      have hval_ne : (col (c sm)).val ≠
          (col (c ⟨(m + 1) % k, Nat.mod_lt _ (by omega)⟩)).val :=
        fun heq => hne (Fin.ext heq)
      dsimp only [sm] at hval_ne hv1
      omega
  have hk0 := hstep k le_rfl
  simp only [Nat.mod_self] at hk0
  have hv0 := (col (c ⟨0, by omega⟩)).isLt
  have hev : k % 2 = 0 := by omega
  exact ⟨k / 2, by omega⟩

theorem cycNext_ne_self_of_ge_two {k : ℕ} (hk : 2 ≤ k) (s : Fin k) :
    cycNext (by omega : 0 < k) s ≠ s := by
  intro heq
  have hval : (s.val + 1) % k = s.val := congrArg Fin.val heq
  have hs := s.isLt
  by_cases hlast : s.val + 1 = k
  · rw [hlast, Nat.mod_self] at hval; omega
  · rw [Nat.mod_eq_of_lt (by omega)] at hval; omega

theorem cycNext_cycNext_ne_self_of_ge_three {k : ℕ} (hk : 3 ≤ k) (s : Fin k) :
    cycNext (by omega : 0 < k) (cycNext (by omega : 0 < k) s) ≠ s := by
  intro heq
  have hval : (s.val + 2) % k = s.val := by
    have h1 := congrArg Fin.val heq
    simp only [cycNext] at h1
    rw [Nat.add_mod ((s.val + 1) % k) 1 k, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc] at h1
    exact h1
  have hs := s.isLt
  by_cases hlt : s.val + 2 < k
  · rw [Nat.mod_eq_of_lt hlt] at hval; omega
  · have h2 : s.val + 2 = k + (s.val + 2 - k) := by omega
    rw [h2, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at hval
    omega

theorem cycPrev_ne_cycNext_of_ge_three {k : ℕ} (hk : 3 ≤ k) (s : Fin k) :
    cycPrev (by omega : 0 < k) s ≠ cycNext (by omega : 0 < k) s := by
  intro heq
  have h1 := congrArg (cycNext (by omega : 0 < k)) heq
  rw [cycNext_cycPrev] at h1
  exact cycNext_cycNext_ne_self_of_ge_three hk s h1.symm

/-! ### Part 1: Hex-Dec Grid $G_{\mathrm{HD}}(r)$ on `Fin r × Fin r × Fin 6` -/

/-- Vertex type of the Hex-Dec Grid $G_{\mathrm{HD}}(r)$: site `(i, j) ∈ Fin r × Fin r` and hexagon
corner `t ∈ Fin 6`. -/
abbrev HDVert (r : ℕ) := Fin r × Fin r × Fin 6

theorem card_hdVert (r : ℕ) : Fintype.card (HDVert r) = 6 * r ^ 2 := by
  simp only [HDVert, Fintype.card_prod, Fintype.card_fin]
  ring

/-- Cyclic adjacency inside a single $6$-cycle `Fin 6`. -/
def hexStepAdjBool (t₁ t₂ : Fin 6) : Bool :=
  Nat.beq ((t₁.val + 1) % 6) t₂.val || Nat.beq ((t₂.val + 1) % 6) t₁.val

/-- Executable `Bool` adjacency relation of the Hex-Dec Grid $G_{\mathrm{HD}}(r)$. -/
def hexDecAdjBool (r : ℕ) (u v : HDVert r) : Bool :=
  (Nat.beq u.1.val v.1.val && Nat.beq u.2.1.val v.2.1.val && hexStepAdjBool u.2.2 v.2.2) ||
  (Nat.beq (u.1.val + 1) v.1.val && Nat.beq u.2.1.val v.2.1.val &&
    Nat.beq u.2.2.val 0 && Nat.beq v.2.2.val 3) ||
  (Nat.beq (v.1.val + 1) u.1.val && Nat.beq v.2.1.val u.2.1.val &&
    Nat.beq v.2.2.val 0 && Nat.beq u.2.2.val 3) ||
  (Nat.beq u.1.val v.1.val && Nat.beq (u.2.1.val + 1) v.2.1.val &&
    Nat.beq u.2.2.val 2 && Nat.beq v.2.2.val 5) ||
  (Nat.beq v.1.val u.1.val && Nat.beq (v.2.1.val + 1) u.2.1.val &&
    Nat.beq v.2.2.val 2 && Nat.beq u.2.2.val 5)

private theorem hexDecAdjBool_eq_true_iff (r : ℕ) (u v : HDVert r) :
    hexDecAdjBool r u v = true ↔
      (u.1 = v.1 ∧ u.2.1 = v.2.1 ∧
        ((u.2.2.val + 1) % 6 = v.2.2.val ∨ (v.2.2.val + 1) % 6 = u.2.2.val)) ∨
      (u.1.val + 1 = v.1.val ∧ u.2.1 = v.2.1 ∧ u.2.2.val = 0 ∧ v.2.2.val = 3) ∨
      (v.1.val + 1 = u.1.val ∧ v.2.1 = u.2.1 ∧ v.2.2.val = 0 ∧ u.2.2.val = 3) ∨
      (u.1 = v.1 ∧ u.2.1.val + 1 = v.2.1.val ∧ u.2.2.val = 2 ∧ v.2.2.val = 5) ∨
      (v.1 = u.1 ∧ v.2.1.val + 1 = u.2.1.val ∧ v.2.2.val = 2 ∧ u.2.2.val = 5) := by
  unfold hexDecAdjBool hexStepAdjBool
  simp only [Bool.or_eq_true, Bool.and_eq_true, Nat.beq_eq, and_assoc, or_assoc]
  refine or_congr ⟨fun ⟨h1, h2, h3⟩ => ⟨Fin.ext h1, Fin.ext h2, h3⟩,
    fun ⟨h1, h2, h3⟩ => ⟨congrArg Fin.val h1, congrArg Fin.val h2, h3⟩⟩ ?_
  refine or_congr ⟨fun ⟨h1, h2, h3, h4⟩ => ⟨h1, Fin.ext h2, h3, h4⟩,
    fun ⟨h1, h2, h3, h4⟩ => ⟨h1, congrArg Fin.val h2, h3, h4⟩⟩ ?_
  refine or_congr ⟨fun ⟨h1, h2, h3, h4⟩ => ⟨h1, Fin.ext h2, h3, h4⟩,
    fun ⟨h1, h2, h3, h4⟩ => ⟨h1, congrArg Fin.val h2, h3, h4⟩⟩ ?_
  refine or_congr ⟨fun ⟨h1, h2, h3, h4⟩ => ⟨Fin.ext h1, h2, h3, h4⟩,
    fun ⟨h1, h2, h3, h4⟩ => ⟨congrArg Fin.val h1, h2, h3, h4⟩⟩ ?_
  exact ⟨fun ⟨h1, h2, h3, h4⟩ => ⟨Fin.ext h1, h2, h3, h4⟩,
    fun ⟨h1, h2, h3, h4⟩ => ⟨congrArg Fin.val h1, h2, h3, h4⟩⟩

theorem hexDecAdjBool_symm (r : ℕ) (u v : HDVert r) :
    hexDecAdjBool r u v = hexDecAdjBool r v u := by
  rw [Bool.eq_iff_iff, hexDecAdjBool_eq_true_iff, hexDecAdjBool_eq_true_iff]
  constructor <;>
  · rintro (⟨h1, h2, h3 | h3⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ |
      ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩)
    · exact Or.inl ⟨h1.symm, h2.symm, Or.inr h3⟩
    · exact Or.inl ⟨h1.symm, h2.symm, Or.inl h3⟩
    · exact Or.inr (Or.inr (Or.inl ⟨h1, h2, h3, h4⟩))
    · exact Or.inr (Or.inl ⟨h1, h2, h3, h4⟩)
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨h1, h2, h3, h4⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, h2, h3, h4⟩)))

theorem hexDecAdjBool_irrefl (r : ℕ) (u : HDVert r) :
    hexDecAdjBool r u u = false := by
  rw [Bool.eq_false_iff]
  intro h
  rw [hexDecAdjBool_eq_true_iff] at h
  have ht := u.2.2.isLt
  rcases h with ⟨_, _, h1 | h1⟩ | ⟨h1, _, _, _⟩ | ⟨h1, _, _, _⟩ |
    ⟨_, h1, _, _⟩ | ⟨_, h1, _, _⟩ <;> omega

/-- **Hex-Dec Grid $G_{\mathrm{HD}}(r)$** as a Mathlib `SimpleGraph (HDVert r)`. -/
def HexDecGrid (r : ℕ) : SimpleGraph (HDVert r) where
  Adj u v := hexDecAdjBool r u v = true
  symm := ⟨fun u v h => by rwa [hexDecAdjBool_symm] at h⟩
  loopless := ⟨fun u h => by rw [hexDecAdjBool_irrefl] at h; exact Bool.noConfusion h⟩

instance instDecidableRelHexDecGrid (r : ℕ) : DecidableRel (HexDecGrid r).Adj :=
  fun u v => inferInstanceAs (Decidable (hexDecAdjBool r u v = true))

theorem hexDecGrid_adj_iff (r : ℕ) (u v : HDVert r) :
    (HexDecGrid r).Adj u v ↔
      (u.1 = v.1 ∧ u.2.1 = v.2.1 ∧
        ((u.2.2.val + 1) % 6 = v.2.2.val ∨ (v.2.2.val + 1) % 6 = u.2.2.val)) ∨
      (u.1.val + 1 = v.1.val ∧ u.2.1 = v.2.1 ∧ u.2.2.val = 0 ∧ v.2.2.val = 3) ∨
      (v.1.val + 1 = u.1.val ∧ v.2.1 = u.2.1 ∧ v.2.2.val = 0 ∧ u.2.2.val = 3) ∨
      (u.1 = v.1 ∧ u.2.1.val + 1 = v.2.1.val ∧ u.2.2.val = 2 ∧ v.2.2.val = 5) ∨
      (v.1 = u.1 ∧ v.2.1.val + 1 = u.2.1.val ∧ v.2.2.val = 2 ∧ u.2.2.val = 5) :=
  hexDecAdjBool_eq_true_iff r u v

/-- Explicit 2-coloring `(i, j, t) ↦ t mod 2` of `HexDecGrid r`. -/
def hdColor (r : ℕ) (u : HDVert r) : Fin 2 :=
  ⟨u.2.2.val % 2, Nat.mod_lt _ (by omega)⟩

theorem hdColor_ne_of_adj {r : ℕ} {u v : HDVert r} (hadj : (HexDecGrid r).Adj u v) :
    hdColor r u ≠ hdColor r v := by
  rw [hexDecGrid_adj_iff] at hadj
  intro heq
  have hmod : u.2.2.val % 2 = v.2.2.val % 2 := congrArg Fin.val heq
  have hu6 := u.2.2.isLt
  have hv6 := v.2.2.isLt
  rcases hadj with ⟨_, _, hhex⟩ | ⟨_, _, h0, h3⟩ | ⟨_, _, h0, h3⟩ |
    ⟨_, _, h2, h5⟩ | ⟨_, _, h2, h5⟩
  · rcases hhex with h1 | h2 <;> omega
  · omega
  · omega
  · omega
  · omega

/-- Proper `Fin 2`-coloring of `HexDecGrid r`. -/
def hexDecColoring (r : ℕ) : (HexDecGrid r).Coloring (Fin 2) :=
  SimpleGraph.Coloring.mk (hdColor r) (fun hadj => hdColor_ne_of_adj hadj)

/-- `HexDecGrid r` is bipartite for all $r$. -/
theorem hexDecGrid_isBipartite (r : ℕ) : (HexDecGrid r).IsBipartite :=
  ⟨hexDecColoring r⟩

/-! ### Exact Edge Count $m = 8 r^2 - 2 r$ via Disjoint Edge-Family Decomposition -/

/-- Intra-site hexagon edges of `HexDecGrid r` ($6 r^2$ edges). -/
def hdHexEdges (r : ℕ) : Finset (Sym2 (HDVert r)) :=
  (Finset.univ : Finset (HDVert r)).image fun u =>
    s(u, (u.1, u.2.1, ⟨(u.2.2.val + 1) % 6, Nat.mod_lt _ (by omega)⟩))

/-- Horizontal inter-site link edges of `HexDecGrid r` ($(r - 1) r$ edges). -/
def hdHorizEdges (r : ℕ) : Finset (Sym2 (HDVert r)) :=
  (Finset.univ : Finset (Fin (r - 1) × Fin r)).image fun p =>
    s((⟨p.1.val, by omega⟩, p.2, ⟨0, by omega⟩),
      (⟨p.1.val + 1, by omega⟩, p.2, ⟨3, by omega⟩))

/-- Vertical inter-site link edges of `HexDecGrid r` ($r (r - 1)$ edges). -/
def hdVertEdges (r : ℕ) : Finset (Sym2 (HDVert r)) :=
  (Finset.univ : Finset (Fin r × Fin (r - 1))).image fun p =>
    s((p.1, ⟨p.2.val, by omega⟩, ⟨2, by omega⟩),
      (p.1, ⟨p.2.val + 1, by omega⟩, ⟨5, by omega⟩))

theorem card_hdHexEdges (r : ℕ) : (hdHexEdges r).card = 6 * r ^ 2 := by
  rw [hdHexEdges, Finset.card_image_of_injective]
  · rw [Finset.card_univ, card_hdVert]
  · intro u v heq
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨rfl, _⟩ | ⟨h1, h2⟩
    · rfl
    · have ht1 : u.2.2.val = (v.2.2.val + 1) % 6 := congrArg (fun x : HDVert r => x.2.2.val) h1
      have ht2 : (u.2.2.val + 1) % 6 = v.2.2.val := congrArg (fun x : HDVert r => x.2.2.val) h2
      have hv6 := v.2.2.isLt
      omega

theorem card_hdHorizEdges (r : ℕ) : (hdHorizEdges r).card = (r - 1) * r := by
  rw [hdHorizEdges, Finset.card_image_of_injective]
  · simp [Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
  · intro p q heq
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨h1, _⟩ | ⟨h1, _⟩
    · have hi : p.1.val = q.1.val := congrArg (fun x : HDVert r => x.1.val) h1
      have hj : p.2 = q.2 := congrArg (fun x : HDVert r => x.2.1) h1
      exact Prod.ext (Fin.ext hi) hj
    · have ht : (0 : ℕ) = 3 := congrArg (fun x : HDVert r => x.2.2.val) h1
      omega

theorem card_hdVertEdges (r : ℕ) : (hdVertEdges r).card = r * (r - 1) := by
  rw [hdVertEdges, Finset.card_image_of_injective]
  · simp [Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
  · intro p q heq
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨h1, _⟩ | ⟨h1, _⟩
    · have hi : p.1 = q.1 := congrArg (fun x : HDVert r => x.1) h1
      have hj : p.2.val = q.2.val := congrArg (fun x : HDVert r => x.2.1.val) h1
      exact Prod.ext hi (Fin.ext hj)
    · have ht : (2 : ℕ) = 5 := congrArg (fun x : HDVert r => x.2.2.val) h1
      omega

theorem hexDecGrid_edgeFinset_eq_union (r : ℕ) :
    (HexDecGrid r).edgeFinset = hdHexEdges r ∪ hdHorizEdges r ∪ hdVertEdges r := by
  ext e
  induction e using Sym2.ind with
  | _ u v =>
    simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, hexDecGrid_adj_iff,
      mem_union, hdHexEdges, hdHorizEdges, hdVertEdges, mem_image, mem_univ, true_and, Sym2.eq_iff]
    constructor
    · rintro (⟨hi, hj, hhex⟩ | ⟨hi, hj, h0, h3⟩ | ⟨hi, hj, h0, h3⟩ |
        ⟨hi, hj, h2, h5⟩ | ⟨hi, hj, h2, h5⟩)
      · left; left
        rcases hhex with h1 | h2
        · refine ⟨u, Or.inl ⟨rfl, Prod.ext hi (Prod.ext hj (Fin.ext h1))⟩⟩
        · refine ⟨v, Or.inr ⟨rfl, Prod.ext hi.symm (Prod.ext hj.symm (Fin.ext h2))⟩⟩
      · left; right
        have hr : u.1.val < r - 1 := by have := v.1.isLt; omega
        refine ⟨(⟨u.1.val, hr⟩, u.2.1), Or.inl ⟨?_, ?_⟩⟩
        · exact Prod.ext rfl (Prod.ext rfl (Fin.ext h0.symm))
        · exact Prod.ext (Fin.ext hi) (Prod.ext hj (Fin.ext h3.symm))
      · left; right
        have hr : v.1.val < r - 1 := by have := u.1.isLt; omega
        refine ⟨(⟨v.1.val, hr⟩, v.2.1), Or.inr ⟨?_, ?_⟩⟩
        · exact Prod.ext rfl (Prod.ext rfl (Fin.ext h0.symm))
        · exact Prod.ext (Fin.ext hi) (Prod.ext hj (Fin.ext h3.symm))
      · right
        have hr : u.2.1.val < r - 1 := by have := v.2.1.isLt; omega
        refine ⟨(u.1, ⟨u.2.1.val, hr⟩), Or.inl ⟨?_, ?_⟩⟩
        · exact Prod.ext rfl (Prod.ext rfl (Fin.ext h2.symm))
        · exact Prod.ext hi (Prod.ext (Fin.ext hj) (Fin.ext h5.symm))
      · right
        have hr : v.2.1.val < r - 1 := by have := u.2.1.isLt; omega
        refine ⟨(v.1, ⟨v.2.1.val, hr⟩), Or.inr ⟨?_, ?_⟩⟩
        · exact Prod.ext rfl (Prod.ext rfl (Fin.ext h2.symm))
        · exact Prod.ext hi (Prod.ext (Fin.ext hj) (Fin.ext h5.symm))
    · rintro ((⟨w, hw⟩ | ⟨p, hp⟩) | ⟨p, hp⟩)
      · left
        rcases hw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨rfl, rfl, Or.inl rfl⟩
        · exact ⟨rfl, rfl, Or.inr rfl⟩
      · right
        rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inl ⟨rfl, rfl, rfl, rfl⟩
        · exact Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩)
      · right; right; right
        rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inl ⟨rfl, rfl, rfl, rfl⟩
        · exact Or.inr ⟨rfl, rfl, rfl, rfl⟩

/-- **Exact Edge Count of `HexDecGrid r`**: for every $r \ge 1$,
$|E(G_{\mathrm{HD}}(r))| = 8 r^2 - 2 r$. -/
theorem card_edges_hexDecGrid {r : ℕ} (hr : 1 ≤ r) :
    (HexDecGrid r).edgeFinset.card = 8 * r ^ 2 - 2 * r := by
  have hd_hh : Disjoint (hdHexEdges r) (hdHorizEdges r) := by
    rw [Finset.disjoint_left]
    intro e he1 he2
    rw [hdHexEdges, mem_image] at he1
    rw [hdHorizEdges, mem_image] at he2
    rcases he1 with ⟨u, _, rfl⟩
    rcases he2 with ⟨p, _, hp⟩
    rw [Sym2.eq_iff] at hp
    rcases hp with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
    · have hi1 := congrArg (fun x : HDVert r => x.1.val) h1
      have hi2 := congrArg (fun x : HDVert r => x.1.val) h2
      dsimp only at hi1 hi2
      omega
  have hd_uv : Disjoint (hdHexEdges r ∪ hdHorizEdges r) (hdVertEdges r) := by
    rw [Finset.disjoint_left]
    intro e he1 he2
    rw [hdVertEdges, mem_image] at he2
    rcases he2 with ⟨q, _, hq⟩
    rw [mem_union] at he1
    rcases he1 with he_hex | he_hor
    · rw [hdHexEdges, mem_image] at he_hex
      rcases he_hex with ⟨u, _, rfl⟩
      rw [Sym2.eq_iff] at hq
      rcases hq with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      · have hj1 := congrArg (fun x : HDVert r => x.2.1.val) h1
        have hj2 := congrArg (fun x : HDVert r => x.2.1.val) h2
        dsimp only at hj1 hj2
        omega
    · rw [hdHorizEdges, mem_image] at he_hor
      rcases he_hor with ⟨p, _, hp⟩
      have heq := hp.trans hq.symm
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      · have hj1 := congrArg (fun x : HDVert r => x.2.1.val) h1
        have hj2 := congrArg (fun x : HDVert r => x.2.1.val) h2
        dsimp only at hj1 hj2
        omega
  rw [hexDecGrid_edgeFinset_eq_union, Finset.card_union_of_disjoint hd_uv,
    Finset.card_union_of_disjoint hd_hh, card_hdHexEdges, card_hdHorizEdges, card_hdVertEdges]
  have hle : 2 * r ≤ 8 * r ^ 2 := by nlinarith
  zify [hr, hle]
  ring

/-- Asymptotic $\frac{4}{3}$ identity: $3 m + 6 r = 4 n$ on `HexDecGrid r` ($r \ge 1$). -/
theorem hexDecGrid_asymptotic_law {r : ℕ} (hr : 1 ≤ r) :
    3 * (HexDecGrid r).edgeFinset.card + 6 * r = 4 * Fintype.card (HDVert r) := by
  rw [card_edges_hexDecGrid hr, card_hdVert]
  have hle : 2 * r ≤ 8 * r ^ 2 := by nlinarith
  zify [hle]
  ring

/-! ### Cycle Dichotomy on `HexDecGrid r`: No $C_3$, No $C_4$, No $C_8$, and Girth $6$ -/

/-- No injective $4$-cycle exists inside a single $6$-cycle `Fin 6`. -/
theorem no_four_cycle_in_fin6 :
    ¬ ∃ f : Fin 4 → Fin 6, Function.Injective f ∧
      ∀ s : Fin 4, hexStepAdjBool (f s) (f (cycNext (by omega : 0 < 4) s)) = true := by
  rintro ⟨f, hinj, hadj⟩
  have h01 := hadj ⟨0, by omega⟩
  have h12 := hadj ⟨1, by omega⟩
  have h23 := hadj ⟨2, by omega⟩
  have h30 := hadj ⟨3, by omega⟩
  have c0 : cycNext (by omega : 0 < 4) ⟨0, by omega⟩ = ⟨1, by omega⟩ := rfl
  have c1 : cycNext (by omega : 0 < 4) ⟨1, by omega⟩ = ⟨2, by omega⟩ := rfl
  have c2 : cycNext (by omega : 0 < 4) ⟨2, by omega⟩ = ⟨3, by omega⟩ := rfl
  have c3 : cycNext (by omega : 0 < 4) ⟨3, by omega⟩ = ⟨0, by omega⟩ := rfl
  rw [c0] at h01; rw [c1] at h12; rw [c2] at h23; rw [c3] at h30
  simp only [hexStepAdjBool, Bool.or_eq_true, Nat.beq_eq] at h01 h12 h23 h30
  have hne02 : (f ⟨0, by omega⟩).val ≠ (f ⟨2, by omega⟩).val :=
    fun h => absurd (hinj (Fin.ext h)) (by decide)
  have hne13 : (f ⟨1, by omega⟩).val ≠ (f ⟨3, by omega⟩).val :=
    fun h => absurd (hinj (Fin.ext h)) (by decide)
  have lt0 := (f ⟨0, by omega⟩).isLt
  have lt1 := (f ⟨1, by omega⟩).isLt
  have lt2 := (f ⟨2, by omega⟩).isLt
  have lt3 := (f ⟨3, by omega⟩).isLt
  omega

/-- Discrete cyclic entry/exit lemma: if `g : Fin k → ℕ` changes by at most $1$ per cyclic step and
is non-constant with maximum value `M`, there is both a step `s_in` stepping `M - 1 → M` and a step
`s_out` stepping `M → M - 1`. -/
theorem exists_step_into_and_out_of_max {k : ℕ} (hk : 1 ≤ k) (g : Fin k → ℕ)
    (hlip : ∀ s : Fin k,
      g (cycNext hk s) ≤ g s + 1 ∧ g s ≤ g (cycNext hk s) + 1)
    {s_lo s_hi : Fin k} (hlt : g s_lo < g s_hi)
    (hmax : ∀ s : Fin k, g s ≤ g s_hi) :
    (∃ s_in : Fin k, g s_in + 1 = g s_hi ∧ g (cycNext hk s_in) = g s_hi) ∧
    (∃ s_out : Fin k, g s_out = g s_hi ∧ g (cycNext hk s_out) + 1 = g s_hi) := by
  let M := g s_hi
  have hwalk_up : ∀ n : ℕ, ∀ u : Fin k, g u < M → g (cycShift hk u n) = M →
      ∃ s_in : Fin k, g s_in + 1 = M ∧ g (cycNext hk s_in) = M := by
    intro n
    induction n with
    | zero =>
      intro u hu h0
      rw [cycShift_zero] at h0
      omega
    | succ n ih =>
      intro u hu hn1
      by_cases hnext : g (cycNext hk u) = M
      · refine ⟨u, ?_, hnext⟩
        have hstep := (hlip u).1
        omega
      · have hnext_lt : g (cycNext hk u) < M := by
          have hm := hmax (cycNext hk u)
          omega
        have hshift : cycShift hk (cycNext hk u) n = cycShift hk u (n + 1) := by
          ext
          simp only [cycShift, cycNext]
          rw [Nat.add_mod ((u.val + 1) % k) n k, Nat.mod_mod, ← Nat.add_mod]
          congr 1; omega
        exact ih (cycNext hk u) hnext_lt (by rwa [hshift])
  have hwalk_down : ∀ n : ℕ, ∀ u : Fin k, g u = M → g (cycShift hk u n) < M →
      ∃ s_out : Fin k, g s_out = M ∧ g (cycNext hk s_out) + 1 = M := by
    intro n
    induction n with
    | zero =>
      intro u hu h0
      rw [cycShift_zero] at h0
      omega
    | succ n ih =>
      intro u hu hn1
      by_cases hnext : g (cycNext hk u) = M
      · have hshift : cycShift hk (cycNext hk u) n = cycShift hk u (n + 1) := by
          ext
          simp only [cycShift, cycNext]
          rw [Nat.add_mod ((u.val + 1) % k) n k, Nat.mod_mod, ← Nat.add_mod]
          congr 1; omega
        exact ih (cycNext hk u) hnext (by rwa [hshift])
      · refine ⟨u, hu, ?_⟩
        have hm := hmax (cycNext hk u)
        have hstep := (hlip u).2
        omega
  let d_up := (s_hi.val + k - s_lo.val) % k
  have hshift_up : cycShift hk s_lo d_up = s_hi := by
    ext
    simp only [cycShift, d_up]
    rw [Nat.add_mod s_lo.val _ k, Nat.mod_mod, ← Nat.add_mod]
    have h1 := s_lo.isLt
    have h2 := s_hi.isLt
    have heq : s_lo.val + (s_hi.val + k - s_lo.val) = s_hi.val + k := by omega
    rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt h2]
  let d_dn := (s_lo.val + k - s_hi.val) % k
  have hshift_dn : cycShift hk s_hi d_dn = s_lo := by
    ext
    simp only [cycShift, d_dn]
    rw [Nat.add_mod s_hi.val _ k, Nat.mod_mod, ← Nat.add_mod]
    have h1 := s_lo.isLt
    have h2 := s_hi.isLt
    have heq : s_hi.val + (s_lo.val + k - s_hi.val) = s_lo.val + k := by omega
    rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt h1]
  refine ⟨hwalk_up d_up s_lo hlt (by rw [hshift_up]),
    hwalk_down d_dn s_hi rfl (by rw [hshift_dn]; exact hlt)⟩

/-- Monotone potential on `HexDecGrid r \ {t ∈ {1, 4}}` proving every simple cycle must visit at
least one internal degree-$2$ hexagon vertex (`t = 1` or `t = 4`). -/
def hdOffset (t : Fin 6) : ℤ :=
  if t.val = 3 then -2
  else if t.val = 2 then -1
  else if t.val = 0 then 1
  else 0

def hdPot {r : ℕ} (u : HDVert r) : ℤ :=
  4 * ((u.1.val : ℤ) + (u.2.1.val : ℤ)) + hdOffset u.2.2

private theorem hdOffset_hex_down :
    ∀ ut wt : Fin 6,
      ut.val ≠ 1 → ut.val ≠ 4 → wt.val ≠ 1 → wt.val ≠ 4 →
      hexStepAdjBool ut wt = true →
      hdOffset wt ≤ hdOffset ut →
      (ut.val = 0 ∧ wt.val = 5) ∨ (ut.val = 2 ∧ wt.val = 3) := by
  decide

theorem hdPot_unique_down_neighbor {r : ℕ} {u w₁ w₂ : HDVert r}
    (hu : u.2.2.val ≠ 1 ∧ u.2.2.val ≠ 4)
    (hw₁ : w₁.2.2.val ≠ 1 ∧ w₁.2.2.val ≠ 4)
    (hw₂ : w₂.2.2.val ≠ 1 ∧ w₂.2.2.val ≠ 4)
    (hadj₁ : (HexDecGrid r).Adj u w₁)
    (hadj₂ : (HexDecGrid r).Adj u w₂)
    (hle₁ : hdPot w₁ ≤ hdPot u)
    (hle₂ : hdPot w₂ ≤ hdPot u) :
    w₁ = w₂ := by
  have hcoords : ∀ w : HDVert r, (w.2.2.val ≠ 1 ∧ w.2.2.val ≠ 4) →
      (HexDecGrid r).Adj u w → hdPot w ≤ hdPot u →
      (u.2.2.val = 0 ∧ w.1.val = u.1.val ∧ w.2.1.val = u.2.1.val ∧ w.2.2.val = 5) ∨
      (u.2.2.val = 5 ∧ w.1.val = u.1.val ∧ w.2.1.val + 1 = u.2.1.val ∧ w.2.2.val = 2) ∨
      (u.2.2.val = 2 ∧ w.1.val = u.1.val ∧ w.2.1.val = u.2.1.val ∧ w.2.2.val = 3) ∨
      (u.2.2.val = 3 ∧ w.1.val + 1 = u.1.val ∧ w.2.1.val = u.2.1.val ∧ w.2.2.val = 0) := by
    intro w hw hadj hle
    rw [hexDecGrid_adj_iff] at hadj
    rcases hadj with ⟨hi, hj, hhex⟩ | ⟨hi, hj, ha, hb⟩ | ⟨hi, hj, ha, hb⟩ |
      ⟨hi, hj, ha, hb⟩ | ⟨hi, hj, ha, hb⟩
    · have hbool : hexStepAdjBool u.2.2 w.2.2 = true := by
        simp [hexStepAdjBool, Bool.or_eq_true, Nat.beq_eq, hhex]
      have hoff : hdOffset w.2.2 ≤ hdOffset u.2.2 := by
        unfold hdPot at hle; rw [hi, hj] at hle; linarith
      rcases hdOffset_hex_down u.2.2 w.2.2 hu.1 hu.2 hw.1 hw.2 hbool hoff with
        ⟨hu0, hw5⟩ | ⟨hu2, hw3⟩
      · exact Or.inl ⟨hu0, congrArg Fin.val hi.symm, congrArg Fin.val hj.symm, hw5⟩
      · exact Or.inr (Or.inr (Or.inl ⟨hu2, congrArg Fin.val hi.symm, congrArg Fin.val hj.symm, hw3⟩))
    · exfalso
      unfold hdPot hdOffset at hle
      have hjv := congrArg Fin.val hj
      simp only [ha, hb, ↓reduceIte] at hle
      omega
    · exact Or.inr (Or.inr (Or.inr ⟨hb, hi, congrArg Fin.val hj, ha⟩))
    · exfalso
      unfold hdPot hdOffset at hle
      have hiv := congrArg Fin.val hi
      simp only [ha, hb, ↓reduceIte] at hle
      omega
    · exact Or.inr (Or.inl ⟨hb, congrArg Fin.val hi, hj, ha⟩)
  have hc1 := hcoords w₁ hw₁ hadj₁ hle₁
  have hc2 := hcoords w₂ hw₂ hadj₂ hle₂
  rcases hc1 with h1 | h1 | h1 | h1 <;> rcases hc2 with h2 | h2 | h2 | h2 <;>
    first | (exfalso; omega) |
      exact Prod.ext (Fin.ext (by omega)) (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)))

/-- Every simple cycle in `HexDecGrid r` visits at least one vertex with `t ∈ {1, 4}`. -/
theorem exists_deg2_hex_vert_on_cycle {r k : ℕ} (hk : 3 ≤ k) (c : Fin k → HDVert r)
    (hinj : Function.Injective c)
    (hadj : ∀ s : Fin k, (HexDecGrid r).Adj (c s) (c (cycNext (by omega : 0 < k) s))) :
    ∃ s : Fin k, (c s).2.2.val = 1 ∨ (c s).2.2.val = 4 := by
  by_contra hnone
  push Not at hnone
  obtain ⟨s_max, _, hmax⟩ := Finset.exists_max_image Finset.univ (fun s : Fin k => hdPot (c s))
    ⟨⟨0, by omega⟩, mem_univ _⟩
  let s_prev := cycPrev (by omega : 0 < k) s_max
  let s_next := cycNext (by omega : 0 < k) s_max
  have hadj_prev : (HexDecGrid r).Adj (c s_max) (c s_prev) := by
    have h := hadj s_prev
    rw [cycNext_cycPrev] at h
    exact h.symm
  have hadj_next : (HexDecGrid r).Adj (c s_max) (c s_next) := hadj s_max
  have heq := hdPot_unique_down_neighbor (hnone s_max) (hnone s_prev) (hnone s_next)
    hadj_prev hadj_next (hmax s_prev (mem_univ _)) (hmax s_next (mem_univ _))
  exact cycPrev_ne_cycNext_of_ge_three hk s_max (hinj heq)

/-- **Theorem 1.2 Cycle Dichotomy (`hexDecGrid_cycle_dichotomy`)**: Any simple cycle `c` of length
`k ≥ 3` in `HexDecGrid r` satisfies `Even k`, and either:
1. stays inside a single site `(i₀, j₀)` and has exact length `k = 6`, or
2. visits at least two distinct sites, traverses at least $4$ inter-site links ($\ge 2$ horizontal
   and $\ge 2$ vertical), and has length `10 ≤ k`. -/
theorem hexDecGrid_cycle_dichotomy {r k : ℕ} (hk : 3 ≤ k) (c : Fin k → HDVert r)
    (hinj : Function.Injective c)
    (hadj : ∀ s : Fin k, (HexDecGrid r).Adj (c s) (c (cycNext (by omega : 0 < k) s))) :
    Even k ∧
    ((∀ s : Fin k, (c s).1 = (c ⟨0, by omega⟩).1 ∧ (c s).2.1 = (c ⟨0, by omega⟩).2.1) ∧ k = 6 ∨
     (∃ s : Fin k, (c s).1 ≠ (c ⟨0, by omega⟩).1 ∨ (c s).2.1 ≠ (c ⟨0, by omega⟩).2.1) ∧
       4 ≤ (Finset.univ.filter fun s : Fin k =>
         (c s).1 ≠ (c (cycNext (by omega : 0 < k) s)).1 ∨
         (c s).2.1 ≠ (c (cycNext (by omega : 0 < k) s)).2.1).card ∧
       10 ≤ k) := by
  have heven : Even k := even_of_coloring_two_cycle (hexDecColoring r) ⟨hk, c, hinj, hadj⟩
  refine ⟨heven, ?_⟩
  by_cases hsame : ∀ s : Fin k,
      (c s).1 = (c ⟨0, by omega⟩).1 ∧ (c s).2.1 = (c ⟨0, by omega⟩).2.1
  · left
    refine ⟨hsame, ?_⟩
    let f : Fin k → Fin 6 := fun s => (c s).2.2
    have hfinj : Function.Injective f := by
      intro a b hab
      apply hinj
      exact Prod.ext ((hsame a).1.trans (hsame b).1.symm)
        (Prod.ext ((hsame a).2.trans (hsame b).2.symm) hab)
    have hkle6 : k ≤ 6 := by
      have := Fintype.card_le_of_injective f hfinj
      simpa using this
    rcases heven with ⟨m, hm⟩
    have hm_cases : k = 4 ∨ k = 6 := by omega
    rcases hm_cases with rfl | rfl
    · exfalso
      apply no_four_cycle_in_fin6
      refine ⟨f, hfinj, fun s => ?_⟩
      have hs := hadj s
      rw [hexDecGrid_adj_iff] at hs
      simp only [hexStepAdjBool, Bool.or_eq_true, Nat.beq_eq, f]
      rcases hs with ⟨_, _, hh⟩ | ⟨hi, _, _, _⟩ | ⟨hi, _, _, _⟩ | ⟨_, hj, _, _⟩ | ⟨_, hj, _, _⟩
      · exact hh
      · have h1 := congrArg Fin.val ((hsame s).1.trans (hsame (cycNext (by omega) s)).1.symm)
        omega
      · have h1 := congrArg Fin.val ((hsame s).1.trans (hsame (cycNext (by omega) s)).1.symm)
        omega
      · have h2 := congrArg Fin.val ((hsame s).2.trans (hsame (cycNext (by omega) s)).2.symm)
        omega
      · have h2 := congrArg Fin.val ((hsame s).2.trans (hsame (cycNext (by omega) s)).2.symm)
        omega
    · rfl
  · right
    push Not at hsame
    have hdiff : ∃ s : Fin k, (c s).1 ≠ (c ⟨0, by omega⟩).1 ∨ (c s).2.1 ≠ (c ⟨0, by omega⟩).2.1 := by
      obtain ⟨s, hs⟩ := hsame
      by_cases h1 : (c s).1 = (c ⟨0, by omega⟩).1
      · exact ⟨s, Or.inr (hs h1)⟩
      · exact ⟨s, Or.inl h1⟩
    have hlip_i : ∀ s : Fin k,
        (c (cycNext (by omega : 0 < k) s)).1.val ≤ (c s).1.val + 1 ∧
        (c s).1.val ≤ (c (cycNext (by omega : 0 < k) s)).1.val + 1 := by
      intro s
      have hs := (hexDecGrid_adj_iff r _ _).mp (hadj s)
      rcases hs with ⟨hi, _, _⟩ | ⟨hi, _, _, _⟩ | ⟨hi, _, _, _⟩ | ⟨hi, _, _, _⟩ | ⟨hi, _, _, _⟩
      · rw [hi]; omega
      · omega
      · omega
      · rw [hi]; omega
      · rw [hi]; omega
    have hlip_j : ∀ s : Fin k,
        (c (cycNext (by omega : 0 < k) s)).2.1.val ≤ (c s).2.1.val + 1 ∧
        (c s).2.1.val ≤ (c (cycNext (by omega : 0 < k) s)).2.1.val + 1 := by
      intro s
      have hs := (hexDecGrid_adj_iff r _ _).mp (hadj s)
      rcases hs with ⟨_, hj, _⟩ | ⟨_, hj, _, _⟩ | ⟨_, hj, _, _⟩ | ⟨_, hj, _, _⟩ | ⟨_, hj, _, _⟩
      · rw [hj]; omega
      · rw [hj]; omega
      · rw [hj]; omega
      · omega
      · omega
    -- Prove `i` is non-constant:
    have hi_nonconst : ∃ s : Fin k, (c s).1 ≠ (c ⟨0, by omega⟩).1 := by
      by_contra hi_all
      push Not at hi_all
      obtain ⟨s_j, hs_j⟩ := hdiff
      have hj_ne : (c s_j).2.1 ≠ (c ⟨0, by omega⟩).2.1 := by
        rcases hs_j with h1 | h2
        · exact absurd (hi_all s_j) h1
        · exact h2
      obtain ⟨s_jmax, _, hjmax⟩ := Finset.exists_max_image Finset.univ
        (fun s : Fin k => (c s).2.1.val) ⟨⟨0, by omega⟩, mem_univ _⟩
      obtain ⟨s_jmin, _, hjmin⟩ := Finset.exists_min_image Finset.univ
        (fun s : Fin k => (c s).2.1.val) ⟨⟨0, by omega⟩, mem_univ _⟩
      have hj_lt : (c s_jmin).2.1.val < (c s_jmax).2.1.val := by
        have h1 := hjmin s_j (mem_univ _)
        have h2 := hjmin ⟨0, by omega⟩ (mem_univ _)
        have h3 := hjmax s_j (mem_univ _)
        have h4 := hjmax ⟨0, by omega⟩ (mem_univ _)
        have hne_val : (c s_j).2.1.val ≠ (c ⟨0, by omega⟩).2.1.val :=
          fun h => hj_ne (Fin.ext h)
        omega
      obtain ⟨⟨s_in, hin1, hin2⟩, ⟨s_out, hout1, hout2⟩⟩ :=
        exists_step_into_and_out_of_max (by omega : 0 < k) (fun s => (c s).2.1.val)
          hlip_j hj_lt (fun s => hjmax s (mem_univ _))
      have hadj_in := (hexDecGrid_adj_iff r _ _).mp (hadj s_in)
      have hadj_out := (hexDecGrid_adj_iff r _ _).mp (hadj s_out)
      have h_in_eq : c (cycNext (by omega) s_in) =
          ((c ⟨0, by omega⟩).1, (c s_jmax).2.1, ⟨5, by omega⟩) ∧
          c s_in = ((c ⟨0, by omega⟩).1, (c (cycNext (by omega) s_out)).2.1, ⟨2, by omega⟩) := by
        rcases hadj_in with ⟨_, hj, _⟩ | ⟨_, hj, _, _⟩ | ⟨_, hj, _, _⟩ |
          ⟨_, _, h2, h5⟩ | ⟨_, hj, _, _⟩
        · exfalso; have := congrArg Fin.val hj; omega
        · exfalso; have := congrArg Fin.val hj; omega
        · exfalso; have := congrArg Fin.val hj; omega
        · refine ⟨Prod.ext (hi_all _) (Prod.ext (Fin.ext hin2) (Fin.ext h5)),
            Prod.ext (hi_all _) (Prod.ext (Fin.ext (Nat.add_right_cancel (hin1.trans hout2.symm)))
              (Fin.ext h2))⟩
        · exfalso; omega
      have h_out_eq : c s_out =
          ((c ⟨0, by omega⟩).1, (c s_jmax).2.1, ⟨5, by omega⟩) ∧
          c (cycNext (by omega) s_out) =
          ((c ⟨0, by omega⟩).1, (c (cycNext (by omega) s_out)).2.1, ⟨2, by omega⟩) := by
        rcases hadj_out with ⟨_, hj, _⟩ | ⟨_, hj, _, _⟩ | ⟨_, hj, _, _⟩ |
          ⟨_, hj, _, _⟩ | ⟨_, _, h2, h5⟩
        · exfalso; have := congrArg Fin.val hj; omega
        · exfalso; have := congrArg Fin.val hj; omega
        · exfalso; have := congrArg Fin.val hj; omega
        · exfalso; omega
        · refine ⟨Prod.ext (hi_all _) (Prod.ext (Fin.ext hout1) (Fin.ext h5)),
            Prod.ext (hi_all _) (Prod.ext rfl (Fin.ext h2))⟩
      have hs1 : cycNext (by omega) s_in = s_out := hinj (h_in_eq.1.trans h_out_eq.1.symm)
      have hs2 : cycNext (by omega) s_out = s_in := hinj (h_out_eq.2.trans h_in_eq.2.symm)
      rw [← hs1] at hs2
      exact cycNext_cycNext_ne_self_of_ge_three hk s_in hs2
    -- Symmetrically prove `j` is non-constant:
    have hj_nonconst : ∃ s : Fin k, (c s).2.1 ≠ (c ⟨0, by omega⟩).2.1 := by
      by_contra hj_all
      push Not at hj_all
      obtain ⟨s_i, hi_ne⟩ := hi_nonconst
      obtain ⟨s_imax, _, himax⟩ := Finset.exists_max_image Finset.univ
        (fun s : Fin k => (c s).1.val) ⟨⟨0, by omega⟩, mem_univ _⟩
      obtain ⟨s_imin, _, himin⟩ := Finset.exists_min_image Finset.univ
        (fun s : Fin k => (c s).1.val) ⟨⟨0, by omega⟩, mem_univ _⟩
      have hi_lt : (c s_imin).1.val < (c s_imax).1.val := by
        have h1 := himin s_i (mem_univ _)
        have h2 := himin ⟨0, by omega⟩ (mem_univ _)
        have h3 := himax s_i (mem_univ _)
        have h4 := himax ⟨0, by omega⟩ (mem_univ _)
        have hne_val : (c s_i).1.val ≠ (c ⟨0, by omega⟩).1.val :=
          fun h => hi_ne (Fin.ext h)
        omega
      obtain ⟨⟨s_in, hin1, hin2⟩, ⟨s_out, hout1, hout2⟩⟩ :=
        exists_step_into_and_out_of_max (by omega : 0 < k) (fun s => (c s).1.val)
          hlip_i hi_lt (fun s => himax s (mem_univ _))
      have hadj_in := (hexDecGrid_adj_iff r _ _).mp (hadj s_in)
      have hadj_out := (hexDecGrid_adj_iff r _ _).mp (hadj s_out)
      have h_in_eq : c (cycNext (by omega) s_in) =
          ((c s_imax).1, (c ⟨0, by omega⟩).2.1, ⟨3, by omega⟩) ∧
          c s_in = ((c (cycNext (by omega) s_out)).1, (c ⟨0, by omega⟩).2.1, ⟨0, by omega⟩) := by
        rcases hadj_in with ⟨hi, _, _⟩ | ⟨_, _, h0, h3⟩ | ⟨hi, _, _, _⟩ |
          ⟨hi, _, _, _⟩ | ⟨hi, _, _, _⟩
        · exfalso; have := congrArg Fin.val hi; omega
        · refine ⟨Prod.ext (Fin.ext hin2) (Prod.ext (hj_all _) (Fin.ext h3)),
            Prod.ext (Fin.ext (Nat.add_right_cancel (hin1.trans hout2.symm)))
              (Prod.ext (hj_all _) (Fin.ext h0))⟩
        · exfalso; omega
        · exfalso; have := congrArg Fin.val hi; omega
        · exfalso; have := congrArg Fin.val hi; omega
      have h_out_eq : c s_out =
          ((c s_imax).1, (c ⟨0, by omega⟩).2.1, ⟨3, by omega⟩) ∧
          c (cycNext (by omega) s_out) =
          ((c (cycNext (by omega) s_out)).1, (c ⟨0, by omega⟩).2.1, ⟨0, by omega⟩) := by
        rcases hadj_out with ⟨hi, _, _⟩ | ⟨hi, _, _, _⟩ | ⟨_, _, h0, h3⟩ |
          ⟨hi, _, _, _⟩ | ⟨hi, _, _, _⟩
        · exfalso; have := congrArg Fin.val hi; omega
        · exfalso; omega
        · refine ⟨Prod.ext (Fin.ext hout1) (Prod.ext (hj_all _) (Fin.ext h3)),
            Prod.ext rfl (Prod.ext (hj_all _) (Fin.ext h0))⟩
        · exfalso; have := congrArg Fin.val hi; omega
        · exfalso; have := congrArg Fin.val hi; omega
      have hs1 : cycNext (by omega) s_in = s_out := hinj (h_in_eq.1.trans h_out_eq.1.symm)
      have hs2 : cycNext (by omega) s_out = s_in := hinj (h_out_eq.2.trans h_in_eq.2.symm)
      rw [← hs1] at hs2
      exact cycNext_cycNext_ne_self_of_ge_three hk s_in hs2
    -- Extract 2 distinct horizontal link steps & 4 distinct `{0, 3}` vertices:
    obtain ⟨s_i, hi_ne⟩ := hi_nonconst
    obtain ⟨s_imax, _, himax⟩ := Finset.exists_max_image Finset.univ
      (fun s : Fin k => (c s).1.val) ⟨⟨0, by omega⟩, mem_univ _⟩
    obtain ⟨s_imin, _, himin⟩ := Finset.exists_min_image Finset.univ
      (fun s : Fin k => (c s).1.val) ⟨⟨0, by omega⟩, mem_univ _⟩
    have hi_lt : (c s_imin).1.val < (c s_imax).1.val := by
      have h1 := himin s_i (mem_univ _)
      have h2 := himin ⟨0, by omega⟩ (mem_univ _)
      have h3 := himax s_i (mem_univ _)
      have h4 := himax ⟨0, by omega⟩ (mem_univ _)
      have hne_val : (c s_i).1.val ≠ (c ⟨0, by omega⟩).1.val := fun h => hi_ne (Fin.ext h)
      omega
    obtain ⟨⟨sh1, hsh1_a, hsh1_b⟩, ⟨sh2, hsh2_a, hsh2_b⟩⟩ :=
      exists_step_into_and_out_of_max (by omega : 0 < k) (fun s => (c s).1.val)
        hlip_i hi_lt (fun s => himax s (mem_univ _))
    have h_sh1_props : (c sh1).2.2.val = 0 ∧ (c (cycNext (by omega) sh1)).2.2.val = 3 ∧
        (c sh1).2.1 = (c (cycNext (by omega) sh1)).2.1 := by
      rcases (hexDecGrid_adj_iff r _ _).mp (hadj sh1) with
        ⟨hi, _, _⟩ | ⟨_, hj, h0, h3⟩ | ⟨hi, _, _, _⟩ | ⟨hi, _, _, _⟩ | ⟨hi, _, _, _⟩
      · exfalso; have := congrArg Fin.val hi; omega
      · exact ⟨h0, h3, hj⟩
      · exfalso; omega
      · exfalso; have := congrArg Fin.val hi; omega
      · exfalso; have := congrArg Fin.val hi; omega
    have h_sh2_props : (c sh2).2.2.val = 3 ∧ (c (cycNext (by omega) sh2)).2.2.val = 0 ∧
        (c (cycNext (by omega) sh2)).2.1 = (c sh2).2.1 := by
      rcases (hexDecGrid_adj_iff r _ _).mp (hadj sh2) with
        ⟨hi, _, _⟩ | ⟨hi, _, _, _⟩ | ⟨_, hj, h0, h3⟩ | ⟨hi, _, _, _⟩ | ⟨hi, _, _, _⟩
      · exfalso; have := congrArg Fin.val hi; omega
      · exfalso; omega
      · exact ⟨h3, h0, hj⟩
      · exfalso; have := congrArg Fin.val hi; omega
      · exfalso; have := congrArg Fin.val hi; omega
    have h_sh1_ne_next2 : sh1 ≠ cycNext (by omega) sh2 := by
      intro heq
      have hceq : c sh1 = c (cycNext (by omega) sh2) := congrArg c heq
      have hj_eq : (c (cycNext (by omega) sh1)).2.1 = (c sh2).2.1 := by
        rw [← h_sh1_props.2.2, hceq, h_sh2_props.2.2]
      have hc2 : c (cycNext (by omega) sh1) = c sh2 :=
        Prod.ext (Fin.ext (hsh1_b.trans hsh2_a.symm))
          (Prod.ext hj_eq (Fin.ext (h_sh1_props.2.1.trans h_sh2_props.1.symm)))
      have hs2 : cycNext (by omega) sh1 = sh2 := hinj hc2
      rw [← hs2] at heq
      exact cycNext_cycNext_ne_self_of_ge_three hk sh1 heq.symm
    have h_next1_ne_sh2 : cycNext (by omega) sh1 ≠ sh2 := by
      intro heq
      have hceq : c (cycNext (by omega) sh1) = c sh2 := congrArg c heq
      have hj_eq : (c sh1).2.1 = (c (cycNext (by omega) sh2)).2.1 := by
        rw [h_sh1_props.2.2, hceq, ← h_sh2_props.2.2]
      have hc1 : c sh1 = c (cycNext (by omega) sh2) :=
        Prod.ext (Fin.ext (Nat.add_right_cancel (hsh1_a.trans hsh2_b.symm)))
          (Prod.ext hj_eq (Fin.ext (h_sh1_props.1.trans h_sh2_props.2.1.symm)))
      have hs1 : cycNext (by omega) sh2 = sh1 := hinj hc1.symm
      rw [← heq] at hs1
      exact cycNext_cycNext_ne_self_of_ge_three hk sh1 hs1
    -- Extract 2 distinct vertical link steps & 4 distinct `{2, 5}` vertices:
    obtain ⟨s_j, hj_ne⟩ := hj_nonconst
    obtain ⟨s_jmax, _, hjmax⟩ := Finset.exists_max_image Finset.univ
      (fun s : Fin k => (c s).2.1.val) ⟨⟨0, by omega⟩, mem_univ _⟩
    obtain ⟨s_jmin, _, hjmin⟩ := Finset.exists_min_image Finset.univ
      (fun s : Fin k => (c s).2.1.val) ⟨⟨0, by omega⟩, mem_univ _⟩
    have hj_lt : (c s_jmin).2.1.val < (c s_jmax).2.1.val := by
      have h1 := hjmin s_j (mem_univ _)
      have h2 := hjmin ⟨0, by omega⟩ (mem_univ _)
      have h3 := hjmax s_j (mem_univ _)
      have h4 := hjmax ⟨0, by omega⟩ (mem_univ _)
      have hne_val : (c s_j).2.1.val ≠ (c ⟨0, by omega⟩).2.1.val := fun h => hj_ne (Fin.ext h)
      omega
    obtain ⟨⟨sv1, hsv1_a, hsv1_b⟩, ⟨sv2, hsv2_a, hsv2_b⟩⟩ :=
      exists_step_into_and_out_of_max (by omega : 0 < k) (fun s => (c s).2.1.val)
        hlip_j hj_lt (fun s => hjmax s (mem_univ _))
    have h_sv1_props : (c sv1).2.2.val = 2 ∧ (c (cycNext (by omega) sv1)).2.2.val = 5 ∧
        (c sv1).1 = (c (cycNext (by omega) sv1)).1 := by
      rcases (hexDecGrid_adj_iff r _ _).mp (hadj sv1) with
        ⟨_, hj, _⟩ | ⟨_, hj, _, _⟩ | ⟨_, hj, _, _⟩ | ⟨hi, _, h2, h5⟩ | ⟨_, hj, _, _⟩
      · exfalso; have := congrArg Fin.val hj; omega
      · exfalso; have := congrArg Fin.val hj; omega
      · exfalso; have := congrArg Fin.val hj; omega
      · exact ⟨h2, h5, hi⟩
      · exfalso; omega
    have h_sv2_props : (c sv2).2.2.val = 5 ∧ (c (cycNext (by omega) sv2)).2.2.val = 2 ∧
        (c (cycNext (by omega) sv2)).1 = (c sv2).1 := by
      rcases (hexDecGrid_adj_iff r _ _).mp (hadj sv2) with
        ⟨_, hj, _⟩ | ⟨_, hj, _, _⟩ | ⟨_, hj, _, _⟩ | ⟨_, hj, _, _⟩ | ⟨hi, _, h2, h5⟩
      · exfalso; have := congrArg Fin.val hj; omega
      · exfalso; have := congrArg Fin.val hj; omega
      · exfalso; have := congrArg Fin.val hj; omega
      · exfalso; omega
      · exact ⟨h5, h2, hi⟩
    have h_sv1_ne_next2 : sv1 ≠ cycNext (by omega) sv2 := by
      intro heq
      have hceq : c sv1 = c (cycNext (by omega) sv2) := congrArg c heq
      have hi_eq : (c (cycNext (by omega) sv1)).1 = (c sv2).1 := by
        rw [← h_sv1_props.2.2, hceq, h_sv2_props.2.2]
      have hc2 : c (cycNext (by omega) sv1) = c sv2 :=
        Prod.ext hi_eq (Prod.ext (Fin.ext (hsv1_b.trans hsv2_a.symm))
          (Fin.ext (h_sv1_props.2.1.trans h_sv2_props.1.symm)))
      have hs2 : cycNext (by omega) sv1 = sv2 := hinj hc2
      rw [← hs2] at heq
      exact cycNext_cycNext_ne_self_of_ge_three hk sv1 heq.symm
    have h_next1_ne_sv2 : cycNext (by omega) sv1 ≠ sv2 := by
      intro heq
      have hceq : c (cycNext (by omega) sv1) = c sv2 := congrArg c heq
      have hi_eq : (c sv1).1 = (c (cycNext (by omega) sv2)).1 := by
        rw [h_sv1_props.2.2, hceq, ← h_sv2_props.2.2]
      have hc1 : c sv1 = c (cycNext (by omega) sv2) :=
        Prod.ext hi_eq (Prod.ext (Fin.ext (Nat.add_right_cancel (hsv1_a.trans hsv2_b.symm)))
          (Fin.ext (h_sv1_props.1.trans h_sv2_props.2.1.symm)))
      have hs1 : cycNext (by omega) sv2 = sv1 := hinj hc1.symm
      rw [← heq] at hs1
      exact cycNext_cycNext_ne_self_of_ge_three hk sv1 hs1
    -- Extract 1 internal hexagon vertex `s_mid` with `t ∈ {1, 4}`:
    obtain ⟨s_mid, hs_mid⟩ := exists_deg2_hex_vert_on_cycle hk c hinj hadj
    -- Count ≥ 4 inter-site links (`sh1, sh2, sv1, sv2`):
    have hlinks : 4 ≤ (Finset.univ.filter fun s : Fin k =>
        (c s).1 ≠ (c (cycNext (by omega : 0 < k) s)).1 ∨
        (c s).2.1 ≠ (c (cycNext (by omega : 0 < k) s)).2.1).card := by
      let L4 : List (Fin k) := [sh1, sh2, sv1, sv2]
      have hnodup4 : L4.Nodup := by
        rw [List.nodup_cons, List.nodup_cons, List.nodup_cons]
        refine ⟨?_, ?_, ?_, List.nodup_singleton _⟩
        · simp only [List.mem_cons, List.not_mem_nil, or_false]
          rintro (rfl | rfl | rfl) <;> omega
        · simp only [List.mem_cons, List.not_mem_nil, or_false]
          rintro (rfl | rfl) <;> omega
        · simp only [List.mem_singleton]
          rintro rfl; omega
      have hsub4 : L4.toFinset ⊆ Finset.univ.filter fun s : Fin k =>
          (c s).1 ≠ (c (cycNext (by omega : 0 < k) s)).1 ∨
          (c s).2.1 ≠ (c (cycNext (by omega : 0 < k) s)).2.1 := by
        intro s hs
        rw [List.mem_toFinset] at hs
        rw [mem_filter]
        refine ⟨mem_univ s, ?_⟩
        simp only [L4, List.mem_cons, List.not_mem_nil, or_false] at hs
        rcases hs with rfl | rfl | rfl | rfl
        · left; intro h; have := congrArg Fin.val h; omega
        · left; intro h; have := congrArg Fin.val h; omega
        · right; intro h; have := congrArg Fin.val h; omega
        · right; intro h; have := congrArg Fin.val h; omega
      have hcard4 : L4.toFinset.card = 4 := by
        rw [List.toFinset_card_of_nodup hnodup4]; rfl
      rw [← hcard4]
      exact Finset.card_le_card hsub4
    -- Count ≥ 9 distinct vertices in `Fin k`, forcing `10 ≤ k` by `Even k`:
    have hk9 : 9 ≤ k := by
      let V9 : List (Fin k) :=
        [sh1, cycNext (by omega) sh2, cycNext (by omega) sh1, sh2,
         sv1, cycNext (by omega) sv2, cycNext (by omega) sv1, sv2, s_mid]
      have hnodup9 : V9.Nodup := by
        have ht_mid : (c s_mid).2.2.val = 1 ∨ (c s_mid).2.2.val = 4 := hs_mid
        simp only [V9, List.nodup_cons, List.mem_cons, List.not_mem_nil, not_false_eq_true,
          or_false, not_or, List.nodup_nil, and_true]
        refine ⟨⟨h_sh1_ne_next2, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
                ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
                ⟨h_next1_ne_sh2, ?_, ?_, ?_, ?_, ?_⟩,
                ⟨?_, ?_, ?_, ?_, ?_⟩,
                ⟨h_sv1_ne_next2, ?_, ?_, ?_⟩,
                ⟨?_, ?_, ?_⟩,
                ⟨h_next1_ne_sv2, ?_⟩,
                ?_⟩
        all_goals
          intro heq
          have htv := congrArg (fun s => (c s).2.2.val) heq
          omega
      have hcard9 : V9.toFinset.card = 9 := by
        rw [List.toFinset_card_of_nodup hnodup9]; rfl
      have hle : V9.toFinset.card ≤ (Finset.univ : Finset (Fin k)).card :=
        Finset.card_le_card (Finset.subset_univ _)
      rw [hcard9, Finset.card_fin] at hle
      exact hle
    rcases heven with ⟨m, rfl⟩
    exact ⟨hdiff, hlinks, by omega⟩

/-- **Theorem 1.2 Corollaries**: `HexDecGrid r` contains no $C_3$, no $C_4$, and no $C_8$ (indeed,
every simple cycle of length $\le 9$ has length $6$). -/
theorem hexDecGrid_no_cycle_le_nine_ne_six {r k : ℕ} (hle : k ≤ 9) (hne6 : k ≠ 6) :
    ¬ HasSimpleCycle (HexDecGrid r) k := by
  rintro ⟨hk, c, hinj, hadj⟩
  obtain ⟨_, hcase⟩ := hexDecGrid_cycle_dichotomy hk c hinj hadj
  rcases hcase with ⟨_, rfl⟩ | ⟨_, _, hk10⟩
  · exact hne6 rfl
  · omega

theorem hexDecGrid_no_c3 (r : ℕ) : ¬ HasSimpleCycle (HexDecGrid r) 3 :=
  hexDecGrid_no_cycle_le_nine_ne_six (by omega) (by omega)

theorem hexDecGrid_no_c4 (r : ℕ) : ¬ HasSimpleCycle (HexDecGrid r) 4 :=
  hexDecGrid_no_cycle_le_nine_ne_six (by omega) (by omega)

theorem hexDecGrid_no_c8 (r : ℕ) : ¬ HasSimpleCycle (HexDecGrid r) 8 :=
  hexDecGrid_no_cycle_le_nine_ne_six (by omega) (by omega)

/-- Explicit site $6$-cycle `t ↦ (i, j, t)` in `HexDecGrid r`. -/
def hexDecSiteVert {r : ℕ} (i j : Fin r) (t : Fin 6) : HDVert r :=
  (i, j, t)

theorem hexDecGrid_hasSimpleCycle_six {r : ℕ} (hr : 1 ≤ r) :
    HasSimpleCycle (HexDecGrid r) 6 := by
  let i0 : Fin r := ⟨0, hr⟩
  refine ⟨by omega, hexDecSiteVert i0 i0, ?_, fun t => ?_⟩
  · intro a b hab
    exact congrArg (fun u : HDVert r => u.2.2) hab
  · rw [hexDecGrid_adj_iff]
    left
    exact ⟨rfl, rfl, Or.inl rfl⟩

/-- Site $6$-cycles at distinct grid sites `(i₁, j₁) ≠ (i₂, j₂)` are pairwise vertex-disjoint. -/
theorem hexDecSiteCycles_disjoint {r : ℕ} {p₁ p₂ : Fin r × Fin r} (hne : p₁ ≠ p₂) :
    Disjoint (Set.range (hexDecSiteVert p₁.1 p₁.2)) (Set.range (hexDecSiteVert p₂.1 p₂.2)) := by
  rw [Set.disjoint_left]
  rintro u ⟨t₁, rfl⟩ ⟨t₂, hu⟩
  apply hne
  have hi : p₁.1 = p₂.1 := congrArg (fun x : HDVert r => x.1) hu.symm
  have hj : p₁.2 = p₂.2 := congrArg (fun x : HDVert r => x.2.1) hu.symm
  exact Prod.ext hi hj

/-- Explicit internal plaquette $10$-cycle of `HexDecGrid r` for $r \ge 2$ (having $6$-edge run
pattern `(1, 2, 1, 2)`, $h_6 = 6$). -/
def hexDecPlaquette {r : ℕ} (hr : 2 ≤ r) (s : Fin 10) : HDVert r :=
  match s.val with
  | 0 => (⟨0, by omega⟩, ⟨0, by omega⟩, ⟨0, by omega⟩)
  | 1 => (⟨1, by omega⟩, ⟨0, by omega⟩, ⟨3, by omega⟩)
  | 2 => (⟨1, by omega⟩, ⟨0, by omega⟩, ⟨2, by omega⟩)
  | 3 => (⟨1, by omega⟩, ⟨1, by omega⟩, ⟨5, by omega⟩)
  | 4 => (⟨1, by omega⟩, ⟨1, by omega⟩, ⟨4, by omega⟩)
  | 5 => (⟨1, by omega⟩, ⟨1, by omega⟩, ⟨3, by omega⟩)
  | 6 => (⟨0, by omega⟩, ⟨1, by omega⟩, ⟨0, by omega⟩)
  | 7 => (⟨0, by omega⟩, ⟨1, by omega⟩, ⟨5, by omega⟩)
  | 8 => (⟨0, by omega⟩, ⟨0, by omega⟩, ⟨2, by omega⟩)
  | _ => (⟨0, by omega⟩, ⟨0, by omega⟩, ⟨1, by omega⟩)

theorem hexDecGrid_hasSimpleCycle_ten {r : ℕ} (hr : 2 ≤ r) :
    HasSimpleCycle (HexDecGrid r) 10 := by
  refine ⟨by omega, hexDecPlaquette hr, ?_, ?_⟩
  · intro a b hab
    fin_cases a <;> fin_cases b <;> try rfl
    all_goals
      exfalso
      simp only [hexDecPlaquette, Prod.mk.injEq, Fin.ext_iff] at hab
      omega
  · intro s
    fin_cases s <;>
    · rw [hexDecGrid_adj_iff]
      simp [hexDecPlaquette, cycNext, Fin.ext_iff]

/-- Explicit calibration of `HexDecGrid` at $r = 2$ ($n = 24, m = 28$) and $r = 3$ ($n = 54,
m = 66$). -/
theorem hexDecGrid_calibration_r2_r3 :
    Fintype.card (HDVert 2) = 24 ∧ (HexDecGrid 2).edgeFinset.card = 28 ∧
    Fintype.card (HDVert 3) = 54 ∧ (HexDecGrid 3).edgeFinset.card = 66 :=
  ⟨card_hdVert 2, card_edges_hexDecGrid (by omega : 1 ≤ 2),
   card_hdVert 3, card_edges_hexDecGrid (by omega : 1 ≤ 3)⟩

/-! ### Part 2: 1-Subdivided Square Grid Barrier $S_1(\boxplus_{r \times r})$ -/

/-- Vertex type of the 1-subdivided $r \times r$ square grid $S_1(\boxplus_{r \times r})$:
$r^2$ base grid vertices, $(r - 1) r$ horizontal subdivision vertices, and $r (r - 1)$ vertical
subdivision vertices. -/
abbrev SGVert (r : ℕ) :=
  (Fin r × Fin r) ⊕ (Fin (r - 1) × Fin r) ⊕ (Fin r × Fin (r - 1))

theorem card_sgVert {r : ℕ} (hr : 1 ≤ r) :
    Fintype.card (SGVert r) = 3 * r ^ 2 - 2 * r := by
  simp only [SGVert, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  have hle : 2 * r ≤ 3 * r ^ 2 := by nlinarith
  zify [hr, hle]
  ring

/-- Executable `Bool` adjacency of the 1-subdivided square grid $S_1(\boxplus_{r \times r})$. -/
def subdividedGridAdjBool (r : ℕ) (u v : SGVert r) : Bool :=
  match u, v with
  | Sum.inl b, Sum.inr (Sum.inl h) =>
    Nat.beq b.2.val h.2.val && (Nat.beq b.1.val h.1.val || Nat.beq b.1.val (h.1.val + 1))
  | Sum.inr (Sum.inl h), Sum.inl b =>
    Nat.beq b.2.val h.2.val && (Nat.beq b.1.val h.1.val || Nat.beq b.1.val (h.1.val + 1))
  | Sum.inl b, Sum.inr (Sum.inr w) =>
    Nat.beq b.1.val w.1.val && (Nat.beq b.2.val w.2.val || Nat.beq b.2.val (w.2.val + 1))
  | Sum.inr (Sum.inr w), Sum.inl b =>
    Nat.beq b.1.val w.1.val && (Nat.beq b.2.val w.2.val || Nat.beq b.2.val (w.2.val + 1))
  | _, _ => false

theorem subdividedGridAdjBool_symm (r : ℕ) (u v : SGVert r) :
    subdividedGridAdjBool r u v = subdividedGridAdjBool r v u := by
  rcases u with b1 | (h1 | w1) <;> rcases v with b2 | (h2 | w2) <;> rfl

theorem subdividedGridAdjBool_irrefl (r : ℕ) (u : SGVert r) :
    subdividedGridAdjBool r u u = false := by
  rcases u with b | (h | w) <;> rfl

/-- **1-Subdivided Square Grid $S_1(\boxplus_{r \times r})$** as a Mathlib `SimpleGraph`. -/
def SubdividedGrid (r : ℕ) : SimpleGraph (SGVert r) where
  Adj u v := subdividedGridAdjBool r u v = true
  symm := ⟨fun u v h => by rwa [subdividedGridAdjBool_symm] at h⟩
  loopless := ⟨fun u h => by rw [subdividedGridAdjBool_irrefl] at h; exact Bool.noConfusion h⟩

instance instDecidableRelSubdividedGrid (r : ℕ) : DecidableRel (SubdividedGrid r).Adj :=
  fun u v => inferInstanceAs (Decidable (subdividedGridAdjBool r u v = true))

private theorem subdividedGrid_adj_iff (r : ℕ) (u v : SGVert r) :
    (SubdividedGrid r).Adj u v ↔ subdividedGridAdjBool r u v = true := Iff.rfl

/-- Explicit `Fin 2`-coloring (`Base ↦ 0`, `Sub ↦ 1`) of `SubdividedGrid r`. -/
def sgColor (r : ℕ) : SGVert r → Fin 2
  | Sum.inl _ => 0
  | Sum.inr _ => 1

def subdividedGridColoring (r : ℕ) : (SubdividedGrid r).Coloring (Fin 2) :=
  SimpleGraph.Coloring.mk (sgColor r) (by
    rintro (b1 | (h1 | w1)) (b2 | (h2 | w2)) hadj <;>
      first | exact Bool.noConfusion hadj | simp [sgColor])

theorem subdividedGrid_isBipartite (r : ℕ) : (SubdividedGrid r).IsBipartite :=
  ⟨subdividedGridColoring r⟩

/-- Explicit edge bijection enumerating the $4 r (r - 1)$ edges of `SubdividedGrid r`. -/
def sgEdgeSet (r : ℕ) : Finset (Sym2 (SGVert r)) :=
  ((Finset.univ : Finset ((Fin (r - 1) × Fin r) × Bool)).image fun p =>
    let i : Fin r := if p.2 then ⟨p.1.1.val + 1, by omega⟩ else ⟨p.1.1.val, by omega⟩
    s(Sum.inl (i, p.1.2), Sum.inr (Sum.inl p.1))) ∪
  ((Finset.univ : Finset ((Fin r × Fin (r - 1)) × Bool)).image fun p =>
    let j : Fin r := if p.2 then ⟨p.1.2.val + 1, by omega⟩ else ⟨p.1.2.val, by omega⟩
    s(Sum.inl (p.1.1, j), Sum.inr (Sum.inr p.1)))

/-- **Exact Edge Count of `SubdividedGrid r`**: $|E(S_1(\boxplus_{r \times r}))| = 4 r (r - 1)$ and
$3 m + 4 r = 4 n$ ($r \ge 1$). -/
theorem card_edges_subdividedGrid {r : ℕ} (hr : 1 ≤ r) :
    (SubdividedGrid r).edgeFinset.card = 4 * r * (r - 1) ∧
    3 * (SubdividedGrid r).edgeFinset.card + 4 * r = 4 * Fintype.card (SGVert r) := by
  let eh : Finset (Sym2 (SGVert r)) :=
    (Finset.univ : Finset ((Fin (r - 1) × Fin r) × Bool)).image fun p =>
      s(Sum.inl (if p.2 then ⟨p.1.1.val + 1, by omega⟩ else ⟨p.1.1.val, by omega⟩, p.1.2),
        Sum.inr (Sum.inl p.1))
  let ev : Finset (Sym2 (SGVert r)) :=
    (Finset.univ : Finset ((Fin r × Fin (r - 1)) × Bool)).image fun p =>
      s(Sum.inl (p.1.1, if p.2 then ⟨p.1.2.val + 1, by omega⟩ else ⟨p.1.2.val, by omega⟩),
        Sum.inr (Sum.inr p.1))
  have heq : (SubdividedGrid r).edgeFinset = eh ∪ ev := by
    ext e
    induction e using Sym2.ind with
    | _ u v =>
      simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, subdividedGrid_adj_iff,
        eh, ev, mem_union, mem_image, mem_univ, true_and, Sym2.eq_iff]
      rcases u with b1 | (h1 | w1) <;> rcases v with b2 | (h2 | w2)
      · simp [subdividedGridAdjBool]
      · simp only [subdividedGridAdjBool, Bool.and_eq_true, Bool.or_eq_true, Nat.beq_eq]
        constructor
        · rintro ⟨hj, hi | hi⟩
          · left; refine ⟨(h2, false), Or.inl ⟨?_, rfl⟩⟩
            exact congrArg Sum.inl (Prod.ext (Fin.ext hi.symm) (Fin.ext hj.symm))
          · left; refine ⟨(h2, true), Or.inl ⟨?_, rfl⟩⟩
            exact congrArg Sum.inl (Prod.ext (Fin.ext hi.symm) (Fin.ext hj.symm))
        · rintro (⟨⟨p, bit⟩, ⟨h1, h2'⟩ | ⟨h1, _⟩⟩ | ⟨⟨p, bit⟩, ⟨_, h2'⟩ | ⟨h1, _⟩⟩)
          · injection h1 with hb; injection h2' with hs; injection hs with hp
            subst hp; subst hb
            cases bit <;> simp
          · nomatch h1
          · injection h2' with hs; nomatch hs
          · nomatch h1
      · simp only [subdividedGridAdjBool, Bool.and_eq_true, Bool.or_eq_true, Nat.beq_eq]
        constructor
        · rintro ⟨hi, hj | hj⟩
          · right; refine ⟨(w2, false), Or.inl ⟨?_, rfl⟩⟩
            exact congrArg Sum.inl (Prod.ext (Fin.ext hi.symm) (Fin.ext hj.symm))
          · right; refine ⟨(w2, true), Or.inl ⟨?_, rfl⟩⟩
            exact congrArg Sum.inl (Prod.ext (Fin.ext hi.symm) (Fin.ext hj.symm))
        · rintro (⟨⟨p, bit⟩, ⟨_, h2'⟩ | ⟨h1, _⟩⟩ | ⟨⟨p, bit⟩, ⟨h1, h2'⟩ | ⟨h1, _⟩⟩)
          · injection h2' with hs; nomatch hs
          · nomatch h1
          · injection h1 with hb; injection h2' with hs; injection hs with hp
            subst hp; subst hb
            cases bit <;> simp
          · nomatch h1
      · simp only [subdividedGridAdjBool, Bool.and_eq_true, Bool.or_eq_true, Nat.beq_eq]
        constructor
        · rintro ⟨hj, hi | hi⟩
          · left; refine ⟨(h1, false), Or.inr ⟨?_, rfl⟩⟩
            exact congrArg Sum.inl (Prod.ext (Fin.ext hi.symm) (Fin.ext hj.symm))
          · left; refine ⟨(h1, true), Or.inr ⟨?_, rfl⟩⟩
            exact congrArg Sum.inl (Prod.ext (Fin.ext hi.symm) (Fin.ext hj.symm))
        · rintro (⟨⟨p, bit⟩, ⟨h1', _⟩ | ⟨h1', h2'⟩⟩ | ⟨⟨p, bit⟩, ⟨h1', _⟩ | ⟨_, h2'⟩⟩)
          · nomatch h1'
          · injection h1' with hb; injection h2' with hs; injection hs with hp
            subst hp; subst hb
            cases bit <;> simp
          · nomatch h1'
          · injection h2' with hs; nomatch hs
      · simp [subdividedGridAdjBool]
      · simp [subdividedGridAdjBool]
      · simp only [subdividedGridAdjBool, Bool.and_eq_true, Bool.or_eq_true, Nat.beq_eq]
        constructor
        · rintro ⟨hi, hj | hj⟩
          · right; refine ⟨(w1, false), Or.inr ⟨?_, rfl⟩⟩
            exact congrArg Sum.inl (Prod.ext (Fin.ext hi.symm) (Fin.ext hj.symm))
          · right; refine ⟨(w1, true), Or.inr ⟨?_, rfl⟩⟩
            exact congrArg Sum.inl (Prod.ext (Fin.ext hi.symm) (Fin.ext hj.symm))
        · rintro (⟨⟨p, bit⟩, ⟨h1', _⟩ | ⟨_, h2'⟩⟩ | ⟨⟨p, bit⟩, ⟨h1', _⟩ | ⟨h1', h2'⟩⟩)
          · nomatch h1'
          · injection h2' with hs; nomatch hs
          · nomatch h1'
          · injection h1' with hb; injection h2' with hs; injection hs with hp
            subst hp; subst hb
            cases bit <;> simp
      · simp [subdividedGridAdjBool]
      · simp [subdividedGridAdjBool]
  have hdisj : Disjoint eh ev := by
    rw [Finset.disjoint_left]
    intro e he1 he2
    rw [mem_image] at he1 he2
    rcases he1 with ⟨p, _, rfl⟩
    rcases he2 with ⟨q, _, hq⟩
    rw [Sym2.eq_iff] at hq
    rcases hq with ⟨_, h2⟩ | ⟨h1, _⟩
    · injection h2 with hs; nomatch hs
    · nomatch h1
  have hcard_eh : eh.card = 2 * (r - 1) * r := by
    rw [Finset.card_image_of_injective]
    · simp [Finset.card_univ, Fintype.card_prod, Fintype.card_fin]; ring
    · rintro ⟨p1, b1⟩ ⟨p2, b2⟩ h
      rw [Sym2.eq_iff] at h
      rcases h with ⟨hb, hs⟩ | ⟨hbad, _⟩
      · injection hs with hs'; injection hs' with hp
        subst hp
        injection hb with hb'
        have hi := congrArg (fun x : Fin r × Fin r => x.1.val) hb'
        cases b1 <;> cases b2 <;> simp at hi <;> rfl
      · nomatch hbad
  have hcard_ev : ev.card = 2 * r * (r - 1) := by
    rw [Finset.card_image_of_injective]
    · simp [Finset.card_univ, Fintype.card_prod, Fintype.card_fin]; ring
    · rintro ⟨p1, b1⟩ ⟨p2, b2⟩ h
      rw [Sym2.eq_iff] at h
      rcases h with ⟨hb, hs⟩ | ⟨hbad, _⟩
      · injection hs with hs'; injection hs' with hp
        subst hp
        injection hb with hb'
        have hj := congrArg (fun x : Fin r × Fin r => x.2.val) hb'
        cases b1 <;> cases b2 <;> simp at hj <;> rfl
      · nomatch hbad
  have hm_eq : (SubdividedGrid r).edgeFinset.card = 4 * r * (r - 1) := by
    rw [heq, Finset.card_union_of_disjoint hdisj, hcard_eh, hcard_ev]
    ring
  refine ⟨hm_eq, ?_⟩
  rw [hm_eq, card_sgVert hr]
  have hle : 2 * r ≤ 3 * r ^ 2 := by nlinarith
  zify [hr, hle]
  ring

/-- Two distinct base vertices in `SubdividedGrid r` share at most one common subdivision neighbor
(no $4$-cycles). -/
theorem subdividedGrid_unique_common_sub {r : ℕ} {b₁ b₂ : Fin r × Fin r} {s₁ s₂ : SGVert r}
    (hb : b₁ ≠ b₂)
    (hadj1a : (SubdividedGrid r).Adj (Sum.inl b₁) s₁)
    (hadj1b : (SubdividedGrid r).Adj s₁ (Sum.inl b₂))
    (hadj2a : (SubdividedGrid r).Adj (Sum.inl b₁) s₂)
    (hadj2b : (SubdividedGrid r).Adj s₂ (Sum.inl b₂)) :
    s₁ = s₂ := by
  change subdividedGridAdjBool r _ _ = true at hadj1a hadj1b hadj2a hadj2b
  rcases s₁ with x | (h1 | w1)
  · exact Bool.noConfusion hadj1a
  · rcases s₂ with y | (h2 | w2)
    · exact Bool.noConfusion hadj2a
    · simp only [subdividedGridAdjBool, Bool.and_eq_true, Bool.or_eq_true, Nat.beq_eq]
        at hadj1a hadj1b hadj2a hadj2b
      have hj : h1.2 = h2.2 := Fin.ext (hadj1a.1.symm.trans hadj2a.1)
      have hb_i : b₁.1.val ≠ b₂.1.val := by
        intro hi
        exact hb (Prod.ext (Fin.ext hi) (Fin.ext (hadj1a.1.trans hadj1b.1.symm)))
      have hi : h1.1 = h2.1 := by
        apply Fin.ext
        rcases hadj1a.2 with h | h <;> rcases hadj1b.2 with h' | h' <;>
          rcases hadj2a.2 with g | g <;> rcases hadj2b.2 with g' | g' <;> omega
      exact congrArg (Sum.inr ∘ Sum.inl) (Prod.ext hi hj)
    · simp only [subdividedGridAdjBool, Bool.and_eq_true, Bool.or_eq_true, Nat.beq_eq]
        at hadj1a hadj1b hadj2a hadj2b
      exfalso
      exact hb (Prod.ext (Fin.ext (hadj2a.1.trans hadj2b.1.symm))
        (Fin.ext (hadj1a.1.trans hadj1b.1.symm)))
  · rcases s₂ with y | (h2 | w2)
    · exact Bool.noConfusion hadj2a
    · simp only [subdividedGridAdjBool, Bool.and_eq_true, Bool.or_eq_true, Nat.beq_eq]
        at hadj1a hadj1b hadj2a hadj2b
      exfalso
      exact hb (Prod.ext (Fin.ext (hadj1a.1.trans hadj1b.1.symm))
        (Fin.ext (hadj2a.1.trans hadj2b.1.symm)))
    · simp only [subdividedGridAdjBool, Bool.and_eq_true, Bool.or_eq_true, Nat.beq_eq]
        at hadj1a hadj1b hadj2a hadj2b
      have hi : w1.1 = w2.1 := Fin.ext (hadj1a.1.symm.trans hadj2a.1)
      have hb_j : b₁.2.val ≠ b₂.2.val := by
        intro hj
        exact hb (Prod.ext (Fin.ext (hadj1a.1.trans hadj1b.1.symm)) (Fin.ext hj))
      have hj : w1.2 = w2.2 := by
        apply Fin.ext
        rcases hadj1a.2 with h | h <;> rcases hadj1b.2 with h' | h' <;>
          rcases hadj2a.2 with g | g <;> rcases hadj2b.2 with g' | g' <;> omega
      exact congrArg (Sum.inr ∘ Sum.inr) (Prod.ext hi hj)

/-- **Girth $\ge 8$ of `SubdividedGrid r`**: every simple cycle in $S_1(\boxplus_{r \times r})$ has
length divisible by $4$ and strictly greater than $4$, hence $\ge 8$. -/
theorem subdividedGrid_girth_ge_eight {r k : ℕ}
    (hcyc : HasSimpleCycle (SubdividedGrid r) k) : 8 ≤ k := by
  have heven : Even k := even_of_coloring_two_cycle (subdividedGridColoring r) hcyc
  rcases hcyc with ⟨hk, c, hinj, hadj⟩
  -- Every 2-step between Base vertices flips `(i + j) % 2`:
  have two_step_flip : ∀ s : Fin k, ∀ b₁ b₂ : Fin r × Fin r,
      c s = Sum.inl b₁ →
      c (cycNext (by omega : 0 < k) (cycNext (by omega : 0 < k) s)) = Sum.inl b₂ →
      (b₁.1.val + b₁.2.val) % 2 ≠ (b₂.1.val + b₂.2.val) % 2 := by
    intro s b₁ b₂ hb1 hb2
    have hneq : b₁ ≠ b₂ := by
      intro heq
      subst heq
      have hce : c (cycNext (by omega) (cycNext (by omega) s)) = c s := hb2.trans hb1.symm
      exact cycNext_cycNext_ne_self_of_ge_three hk s (hinj hce)
    have ha1 := hadj s
    have ha2 := hadj (cycNext (by omega : 0 < k) s)
    rw [hb1] at ha1
    rw [hb2] at ha2
    change subdividedGridAdjBool r _ _ = true at ha1 ha2
    rcases hm : c (cycNext (by omega : 0 < k) s) with bmid | (hmid | wmid)
    · rw [hm] at ha1; exact Bool.noConfusion ha1
    · rw [hm] at ha1 ha2
      simp only [subdividedGridAdjBool, Bool.and_eq_true, Bool.or_eq_true, Nat.beq_eq] at ha1 ha2
      have hb_i : b₁.1.val ≠ b₂.1.val :=
        fun hi => hneq (Prod.ext (Fin.ext hi) (Fin.ext (ha1.1.trans ha2.1.symm)))
      rcases ha1.2 with g1 | g1 <;> rcases ha2.2 with g2 | g2 <;> omega
    · rw [hm] at ha1 ha2
      simp only [subdividedGridAdjBool, Bool.and_eq_true, Bool.or_eq_true, Nat.beq_eq] at ha1 ha2
      have hb_j : b₁.2.val ≠ b₂.2.val :=
        fun hj => hneq (Prod.ext (Fin.ext (ha1.1.trans ha2.1.symm)) (Fin.ext hj))
      rcases ha1.2 with g1 | g1 <;> rcases ha2.2 with g2 | g2 <;> omega
  -- Find a starting Base index `s0 : Fin k`:
  have hex_base : ∃ s0 : Fin k, ∃ b0 : Fin r × Fin r, c s0 = Sum.inl b0 := by
    rcases h0 : c ⟨0, by omega⟩ with b0 | sub0
    · exact ⟨⟨0, by omega⟩, b0, h0⟩
    · have ha0 := hadj ⟨0, by omega⟩
      rw [h0] at ha0
      rcases h1 : c (cycNext (by omega : 0 < k) ⟨0, by omega⟩) with b1 | (x | y)
      · exact ⟨cycNext (by omega) ⟨0, by omega⟩, b1, h1⟩
      · rw [h1] at ha0; rcases sub0 with _ | _ <;> exact Bool.noConfusion ha0
      · rw [h1] at ha0; rcases sub0 with _ | _ <;> exact Bool.noConfusion ha0
  obtain ⟨s0, b0, hs0⟩ := hex_base
  rcases heven with ⟨m, hm_eq⟩
  have hm_ge2 : 2 ≤ m := by omega
  -- By induction on `t`, `c (cycShift s0 (2*t))` is `Sum.inl bt` with `(b0.i+b0.j + t) % 2`:
  have h2step : ∀ t : ℕ, ∃ bt : Fin r × Fin r,
      c (cycShift (by omega : 0 < k) s0 (2 * t)) = Sum.inl bt ∧
      (bt.1.val + bt.2.val) % 2 = (b0.1.val + b0.2.val + t) % 2 := by
    intro t
    induction t with
    | zero =>
      refine ⟨b0, ?_, by simp⟩
      simpa [cycShift_zero] using hs0
    | succ t ih =>
      obtain ⟨bt, hbt, hpar⟩ := ih
      let st := cycShift (by omega : 0 < k) s0 (2 * t)
      have hat1 := hadj st
      rw [hbt] at hat1
      have hmid_sub : ∃ sub, c (cycNext (by omega : 0 < k) st) = Sum.inr sub := by
        rcases hm1 : c (cycNext (by omega : 0 < k) st) with b' | sub'
        · rw [hm1] at hat1; exact Bool.noConfusion hat1
        · exact ⟨sub', rfl⟩
      obtain ⟨sub, hsub⟩ := hmid_sub
      have hat2 := hadj (cycNext (by omega : 0 < k) st)
      rw [hsub] at hat2
      have hnext_base : ∃ bt1 : Fin r × Fin r,
          c (cycNext (by omega : 0 < k) (cycNext (by omega : 0 < k) st)) = Sum.inl bt1 := by
        rcases hm2 : c (cycNext (by omega : 0 < k) (cycNext (by omega : 0 < k) st)) with
          bt1 | (x | y)
        · exact ⟨bt1, rfl⟩
        · rw [hm2] at hat2; rcases sub with _ | _ <;> exact Bool.noConfusion hat2
        · rw [hm2] at hat2; rcases sub with _ | _ <;> exact Bool.noConfusion hat2
      obtain ⟨bt1, hbt1⟩ := hnext_base
      have hflip := two_step_flip st bt bt1 hbt hbt1
      have hshift_eq : cycShift (by omega : 0 < k) s0 (2 * (t + 1)) =
          cycNext (by omega : 0 < k) (cycNext (by omega : 0 < k) st) := by
        have hmul : 2 * (t + 1) = 2 * t + 1 + 1 := by omega
        rw [hmul, cycShift_succ, cycShift_succ]
      refine ⟨bt1, by rwa [hshift_eq], ?_⟩
      omega
  obtain ⟨bm, hbm, hparm⟩ := h2step m
  have hshift_m : cycShift (by omega : 0 < k) s0 (2 * m) = s0 := by
    ext
    simp only [cycShift]
    have h2m : 2 * m = k := by omega
    rw [h2m, Nat.add_mod_right, Nat.mod_eq_of_lt s0.isLt]
  rw [hshift_m, hs0] at hbm
  injection hbm with hbm_eq
  subst hbm_eq
  have hm_even : m % 2 = 0 := by omega
  -- Rule out `k = 4` (`m = 2`) via `subdividedGrid_unique_common_sub`:
  by_contra hlt8
  have hk4 : k = 4 := by omega
  subst hk4
  obtain ⟨b2, hb2, _⟩ := h2step 1
  let s1 := cycNext (by omega : 0 < 4) s0
  let s2 := cycShift (by omega : 0 < 4) s0 2
  let s3 := cycNext (by omega : 0 < 4) s2
  have hs2_eq : s2 = cycNext (by omega : 0 < 4) s1 := by
    change cycShift (by omega : 0 < 4) s0 (1 + 1) = _
    rw [cycShift_succ, cycShift_succ, cycShift_zero]
  have hs4_eq : cycNext (by omega : 0 < 4) s3 = s0 := by
    ext
    simp only [s3, s2, cycNext, cycShift]
    have hs0_lt := s0.isLt
    omega
  have hb0_ne_b2 : b0 ≠ b2 := by
    intro heq
    subst heq
    have hs2_ne : s2 ≠ s0 := by
      rw [hs2_eq]
      exact cycNext_cycNext_ne_self_of_ge_three (by omega : 3 ≤ 4) s0
    exact hs2_ne (hinj (hb2.trans hs0.symm))
  have hb2' : c s2 = Sum.inl b2 := hb2
  have ha0 : (SubdividedGrid r).Adj (Sum.inl b0) (c s1) := by rw [← hs0]; exact hadj s0
  have ha1 : (SubdividedGrid r).Adj (c s1) (Sum.inl b2) := by
    rw [← hb2', hs2_eq]; exact hadj s1
  have ha3 : (SubdividedGrid r).Adj (Sum.inl b0) (c s3) := by
    rw [← hs0, ← hs4_eq]; exact (hadj s3).symm
  have ha2 : (SubdividedGrid r).Adj (c s3) (Sum.inl b2) := by
    rw [← hb2']; exact (hadj s2).symm
  have hsub_eq := subdividedGrid_unique_common_sub hb0_ne_b2 ha0 ha1 ha3 ha2
  have hs1_ne_s3 : s1 ≠ s3 := by
    intro heq
    have hs0_lt := s0.isLt
    have hval := congrArg Fin.val heq
    simp only [s1, s3, s2, cycNext, cycShift] at hval
    omega
  exact hs1_ne_s3 (hinj hsub_eq)

/-- Explicit unit-plaquette $8$-cycle in `SubdividedGrid r` for $r \ge 2$, certifying exact girth $8$. -/
def subdividedGridOctagon {r : ℕ} (hr : 2 ≤ r) (s : Fin 8) : SGVert r :=
  match s.val with
  | 0 => Sum.inl (⟨0, by omega⟩, ⟨0, by omega⟩)
  | 1 => Sum.inr (Sum.inl (⟨0, by omega⟩, ⟨0, by omega⟩))
  | 2 => Sum.inl (⟨1, by omega⟩, ⟨0, by omega⟩)
  | 3 => Sum.inr (Sum.inr (⟨1, by omega⟩, ⟨0, by omega⟩))
  | 4 => Sum.inl (⟨1, by omega⟩, ⟨1, by omega⟩)
  | 5 => Sum.inr (Sum.inl (⟨0, by omega⟩, ⟨1, by omega⟩))
  | 6 => Sum.inl (⟨0, by omega⟩, ⟨1, by omega⟩)
  | _ => Sum.inr (Sum.inr (⟨0, by omega⟩, ⟨0, by omega⟩))

theorem subdividedGrid_hasSimpleCycle_eight {r : ℕ} (hr : 2 ≤ r) :
    HasSimpleCycle (SubdividedGrid r) 8 := by
  refine ⟨by omega, subdividedGridOctagon hr, ?_, ?_⟩
  · intro a b hab
    fin_cases a <;> fin_cases b <;> try rfl
    all_goals
      simp [subdividedGridOctagon, Fin.ext_iff] at hab
  · intro s
    fin_cases s <;>
    · change subdividedGridAdjBool r _ _ = true
      simp [subdividedGridOctagon, subdividedGridAdjBool, cycNext]

end ConwayThrackle
