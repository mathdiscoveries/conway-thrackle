/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ConwayThrackle.Interface
public import ConwayThrackle.HexDecBarrier
public import Mathlib.Analysis.SpecificLimits.Basic

import Mathlib.Tactic.Choose
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Zify

/-!
# The family `G₁₃(r)` (`thm_families` (ii))

This module formalizes part (ii) of Theorem `thm:families` of the paper for the family
`G₁₃(r)`.

**Encoding.** For `r ≥ 1` the graph `G₁₃(r)` has a hexagon `Q(i, j) = q₀ q₁ ⋯ q₅` on every site
`(i, j)` with `0 ≤ i, j < r`, and three kinds of linking paths: `q₀(i, j)` is joined to
`q₃(i + 1, j)` by a path of length `3`, `q₁(i, j)` to `q₄(i, j + 1)` by a path of length `2`, and
`q₂(i + 1, j)` to `q₅(i, j + 1)` by a path of length `2` (this is `build_g13` of the
certificate script). The vertex type `G13Vert r` has one constructor per kind of vertex:

* `hx i j t` is the hexagon vertex `q_t(i, j)`;
* `la i j e` (`i < r - 1`) are the two inner vertices of the path from `q₀(i, j)` to
  `q₃(i + 1, j)`: `la i j 0` is adjacent to `q₀(i, j)` and `la i j 1` to `q₃(i + 1, j)`;
* `lc i j` (`j < r - 1`) is the inner vertex of the path from `q₁(i, j)` to `q₄(i, j + 1)`;
* `ld i j` (`i, j < r - 1`) is the inner vertex of the path from `q₂(i + 1, j)` to
  `q₅(i, j + 1)`.

**Results for `r ≥ 2`.** `card_G13Vert` (`n = 10 r² - 5 r + 1`), `card_edges_G13`
(`m = 13 r² - 9 r + 2`), `isBipartite_G13`, `minDegreeTwo_G13`, `connected_G13`, and the limit `tendsto_G13`
(`m / n → 13 / 10`). Cycles: `G13_cycle_classify` (every cycle is a hexagon or has length at
least `10`, more when it runs along hexagon arcs of length `≥ 2`), `G13_cycle_length`,
`G13_no_c4`, `G13_no_c8`, `G13_six_cycle_hexagon`, `G13_ten_cycle_arc`. Bicyclic shapes:
`G13_theta_card` (`≥ 14` vertices), `G13_witness_card` (`≥ 13` vertices), `G13_theta248_free`.
Everything is collected in `paper_family_G13`. Planarity is not formalized in this module.

**Method.** Cycles are classified by counting along the cycle: vertex kinds, parities of the two
site indices (each changes an even number of times), and a potential argument (a cycle confined
to one row, column or anti-diagonal of linking paths would have to use the unique edge into its
top level twice).
-/

@[expose] public section

namespace ConwayThrackle

open Finset

/-! ### Vertices -/

theorem card_G13Vert_eq (r : ℕ) :
    Fintype.card (G13Vert r) =
      6 * r ^ 2 + 2 * ((r - 1) * r) + r * (r - 1) + (r - 1) * (r - 1) := by
  rw [Fintype.card_congr (G13Vert.equivSum r)]
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  ring

/-- `G₁₃(r)` has `n = 10 r² - 5 r + 1` vertices (`thm:families` (ii)). -/
theorem card_G13Vert {r : ℕ} (hr : 2 ≤ r) : Fintype.card (G13Vert r) = 10 * r ^ 2 - 5 * r + 1 := by
  rw [card_G13Vert_eq]
  have h1 : 1 ≤ r := by omega
  have hle : 5 * r ≤ 10 * r ^ 2 := by nlinarith
  zify [h1, hle]
  ring

/-! ### Adjacency -/

namespace G13Fam

variable {r : ℕ}

/-- The left site index `i` of a link index `i < r - 1`. -/
def fl (i : Fin (r - 1)) : Fin r := ⟨i.val, by have := i.isLt; omega⟩

/-- The right site index `i + 1` of a link index `i < r - 1`. -/
def fr (i : Fin (r - 1)) : Fin r := ⟨i.val + 1, by have := i.isLt; omega⟩

@[simp] theorem fl_val (i : Fin (r - 1)) : (fl i).val = i.val := rfl

@[simp] theorem fr_val (i : Fin (r - 1)) : (fr i).val = i.val + 1 := rfl

/-- The successor `t + 1 mod 6` on a hexagon. -/
def s6 (t : Fin 6) : Fin 6 := ⟨(t.val + 1) % 6, Nat.mod_lt _ (by norm_num)⟩

/-- The predecessor `t - 1 mod 6` on a hexagon. -/
def p6 (t : Fin 6) : Fin 6 := ⟨(t.val + 5) % 6, Nat.mod_lt _ (by norm_num)⟩

@[simp] theorem s6_val (t : Fin 6) : (s6 t).val = (t.val + 1) % 6 := rfl

@[simp] theorem p6_val (t : Fin 6) : (p6 t).val = (t.val + 5) % 6 := rfl

theorem G13_adj_iff {u v : G13Vert r} : (G13 r).Adj u v ↔ adjB r u v = true := Iff.rfl

section AdjLemmas

variable {i j i' j' : Fin r} {a b a' b' : Fin (r - 1)} {t t' : Fin 6} {e e' : Fin 2}

@[simp] theorem adj_hx_hx : (G13 r).Adj (.hx i j t) (.hx i' j' t') ↔
    i.val = i'.val ∧ j.val = j'.val ∧ ((t.val + 1) % 6 = t'.val ∨ (t'.val + 1) % 6 = t.val) := by
  rw [G13_adj_iff]; simp only [adjB, decide_eq_true_eq]

@[simp] theorem adj_hx_la : (G13 r).Adj (.hx i j t) (.la a' j' e') ↔ j.val = j'.val ∧
    ((e'.val = 0 ∧ t.val = 0 ∧ i.val = a'.val) ∨ (e'.val = 1 ∧ t.val = 3 ∧ i.val = a'.val + 1)) := by
  rw [G13_adj_iff]; simp only [adjB, decide_eq_true_eq]

@[simp] theorem adj_hx_lc : (G13 r).Adj (.hx i j t) (.lc i' b') ↔ i.val = i'.val ∧
    ((t.val = 1 ∧ j.val = b'.val) ∨ (t.val = 4 ∧ j.val = b'.val + 1)) := by
  rw [G13_adj_iff]; simp only [adjB, decide_eq_true_eq]

@[simp] theorem adj_hx_ld : (G13 r).Adj (.hx i j t) (.ld a' b') ↔
    (t.val = 2 ∧ i.val = a'.val + 1 ∧ j.val = b'.val) ∨
      (t.val = 5 ∧ i.val = a'.val ∧ j.val = b'.val + 1) := by
  rw [G13_adj_iff]; simp only [adjB, decide_eq_true_eq]

@[simp] theorem adj_la_hx : (G13 r).Adj (.la a j e) (.hx i' j' t') ↔ j'.val = j.val ∧
    ((e.val = 0 ∧ t'.val = 0 ∧ i'.val = a.val) ∨ (e.val = 1 ∧ t'.val = 3 ∧ i'.val = a.val + 1)) := by
  rw [G13_adj_iff]; simp only [adjB, decide_eq_true_eq]

@[simp] theorem adj_la_la : (G13 r).Adj (.la a j e) (.la a' j' e') ↔
    a.val = a'.val ∧ j.val = j'.val ∧ e.val ≠ e'.val := by
  rw [G13_adj_iff]; simp only [adjB, decide_eq_true_eq]

@[simp] theorem adj_lc_hx : (G13 r).Adj (.lc i b) (.hx i' j' t') ↔ i'.val = i.val ∧
    ((t'.val = 1 ∧ j'.val = b.val) ∨ (t'.val = 4 ∧ j'.val = b.val + 1)) := by
  rw [G13_adj_iff]; simp only [adjB, decide_eq_true_eq]

@[simp] theorem adj_ld_hx : (G13 r).Adj (.ld a b) (.hx i' j' t') ↔
    (t'.val = 2 ∧ i'.val = a.val + 1 ∧ j'.val = b.val) ∨
      (t'.val = 5 ∧ i'.val = a.val ∧ j'.val = b.val + 1) := by
  rw [G13_adj_iff]; simp only [adjB, decide_eq_true_eq]

@[simp] theorem not_adj_la_lc : ¬ (G13 r).Adj (.la a j e) (.lc i' b') := by
  rw [G13_adj_iff]; simp [adjB]

@[simp] theorem not_adj_la_ld : ¬ (G13 r).Adj (.la a j e) (.ld a' b') := by
  rw [G13_adj_iff]; simp [adjB]

@[simp] theorem not_adj_lc_la : ¬ (G13 r).Adj (.lc i b) (.la a' j' e') := by
  rw [G13_adj_iff]; simp [adjB]

@[simp] theorem not_adj_lc_lc : ¬ (G13 r).Adj (.lc i b) (.lc i' b') := by
  rw [G13_adj_iff]; simp [adjB]

@[simp] theorem not_adj_lc_ld : ¬ (G13 r).Adj (.lc i b) (.ld a' b') := by
  rw [G13_adj_iff]; simp [adjB]

@[simp] theorem not_adj_ld_la : ¬ (G13 r).Adj (.ld a b) (.la a' j' e') := by
  rw [G13_adj_iff]; simp [adjB]

@[simp] theorem not_adj_ld_lc : ¬ (G13 r).Adj (.ld a b) (.lc i' b') := by
  rw [G13_adj_iff]; simp [adjB]

@[simp] theorem not_adj_ld_ld : ¬ (G13 r).Adj (.ld a b) (.ld a' b') := by
  rw [G13_adj_iff]; simp [adjB]

end AdjLemmas

/-! ### Edges -/

/-- Index type of the edges of `G₁₃(r)`: hexagon edges `q_t q_{t+1}`, the three edges of each
path `q₀(i, j) ⋯ q₃(i + 1, j)`, the two edges of each path `q₁(i, j) ⋯ q₄(i, j + 1)`, and the two
edges of each path `q₂(i + 1, j) ⋯ q₅(i, j + 1)`. -/
abbrev EdgeIdx (r : ℕ) : Type :=
  (Fin r × Fin r × Fin 6) ⊕ (Fin (r - 1) × Fin r) ⊕ (Fin (r - 1) × Fin r) ⊕
    (Fin (r - 1) × Fin r) ⊕ (Fin r × Fin (r - 1)) ⊕ (Fin r × Fin (r - 1)) ⊕
    (Fin (r - 1) × Fin (r - 1)) ⊕ (Fin (r - 1) × Fin (r - 1))

/-- The edge with a given index. -/
def edgeOf (r : ℕ) : EdgeIdx r → Sym2 (G13Vert r)
  | Sum.inl (i, j, t) => s(.hx i j t, .hx i j (s6 t))
  | Sum.inr (Sum.inl (i, j)) => s(.hx (fl i) j 0, .la i j 0)
  | Sum.inr (Sum.inr (Sum.inl (i, j))) => s(.la i j 0, .la i j 1)
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl (i, j)))) => s(.la i j 1, .hx (fr i) j 3)
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (i, j))))) => s(.hx i (fl j) 1, .lc i j)
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (i, j)))))) => s(.lc i j, .hx i (fr j) 4)
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (i, j))))))) =>
      s(.hx (fr i) (fl j) 2, .ld i j)
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (i, j))))))) =>
      s(.ld i j, .hx (fl i) (fr j) 5)

theorem edgeOf_injective (r : ℕ) : Function.Injective (edgeOf r) := by
  rintro (⟨i, j, t⟩ | ⟨i, j⟩ | ⟨i, j⟩ | ⟨i, j⟩ | ⟨i, j⟩ | ⟨i, j⟩ | ⟨i, j⟩ | ⟨i, j⟩)
    (⟨i', j', t'⟩ | ⟨i', j'⟩ | ⟨i', j'⟩ | ⟨i', j'⟩ | ⟨i', j'⟩ | ⟨i', j'⟩ | ⟨i', j'⟩ | ⟨i', j'⟩) h <;>
    simp only [edgeOf, Sym2.eq_iff, G13Vert.hx.injEq, G13Vert.la.injEq, G13Vert.lc.injEq,
      G13Vert.ld.injEq, reduceCtorEq, Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq, Fin.ext_iff,
      s6_val, fl_val, fr_val, and_true, false_and, and_false, false_or,
      or_false] at h ⊢ <;> omega

theorem edgeOf_mem (x : EdgeIdx r) : edgeOf r x ∈ (G13 r).edgeSet := by
  rcases x with ⟨i, j, t⟩ | ⟨i, j⟩ | ⟨i, j⟩ | ⟨i, j⟩ | ⟨i, j⟩ | ⟨i, j⟩ | ⟨i, j⟩ | ⟨i, j⟩ <;>
    simp [edgeOf]

theorem exists_edgeOf_hx {i j : Fin r} {t : Fin 6} {v : G13Vert r}
    (h : (G13 r).Adj (.hx i j t) v) : ∃ x, edgeOf r x = s(.hx i j t, v) := by
  cases v with
  | hx i' j' t' =>
    rw [adj_hx_hx] at h
    rcases h with ⟨hi, hj, ht | ht⟩
    · exact ⟨Sum.inl (i, j, t), by simp [edgeOf, Fin.ext_iff]; omega⟩
    · exact ⟨Sum.inl (i, j, t'), by simp [edgeOf, Fin.ext_iff]; omega⟩
  | la i' j' e' =>
    rw [adj_hx_la] at h
    rcases h with ⟨hj, ⟨he, ht, hi⟩ | ⟨he, ht, hi⟩⟩
    · exact ⟨Sum.inr (Sum.inl (i', j')), by simp [edgeOf, Fin.ext_iff]; omega⟩
    · exact ⟨Sum.inr (Sum.inr (Sum.inr (Sum.inl (i', j')))),
        by simp [edgeOf, Fin.ext_iff]; omega⟩
  | lc i' j' =>
    rw [adj_hx_lc] at h
    rcases h with ⟨hi, ⟨ht, hj⟩ | ⟨ht, hj⟩⟩
    · exact ⟨Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (i', j'))))),
        by simp [edgeOf, Fin.ext_iff]; omega⟩
    · exact ⟨Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (i', j')))))),
        by simp [edgeOf, Fin.ext_iff]; omega⟩
  | ld i' j' =>
    rw [adj_hx_ld] at h
    rcases h with ⟨ht, hi, hj⟩ | ⟨ht, hi, hj⟩
    · exact ⟨Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (i', j'))))))),
        by simp [edgeOf, Fin.ext_iff]; omega⟩
    · exact ⟨Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (i', j'))))))),
        by simp [edgeOf, Fin.ext_iff]; omega⟩

theorem exists_edgeOf {u v : G13Vert r} (h : (G13 r).Adj u v) : ∃ x, edgeOf r x = s(u, v) := by
  cases u with
  | hx i j t => exact exists_edgeOf_hx h
  | la i j e =>
    cases v with
    | hx i' j' t' =>
      obtain ⟨x, hx⟩ := exists_edgeOf_hx h.symm
      exact ⟨x, hx.trans Sym2.eq_swap⟩
    | la i' j' e' =>
      rw [adj_la_la] at h
      exact ⟨Sum.inr (Sum.inr (Sum.inl (i, j))),
        by simp [edgeOf, Fin.ext_iff]; omega⟩
    | lc => simp at h
    | ld => simp at h
  | lc i j =>
    cases v with
    | hx i' j' t' =>
      obtain ⟨x, hx⟩ := exists_edgeOf_hx h.symm
      exact ⟨x, hx.trans Sym2.eq_swap⟩
    | la => simp at h
    | lc => simp at h
    | ld => simp at h
  | ld i j =>
    cases v with
    | hx i' j' t' =>
      obtain ⟨x, hx⟩ := exists_edgeOf_hx h.symm
      exact ⟨x, hx.trans Sym2.eq_swap⟩
    | la => simp at h
    | lc => simp at h
    | ld => simp at h

theorem edgeFinset_G13 (r : ℕ) : (G13 r).edgeFinset = (Finset.univ : Finset (EdgeIdx r)).image (edgeOf r) := by
  ext e
  induction e using Sym2.ind with
  | _ u v =>
    simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, Finset.mem_image,
      Finset.mem_univ, true_and]
    constructor
    · exact exists_edgeOf
    · rintro ⟨x, hx⟩
      have := edgeOf_mem x
      rw [hx, SimpleGraph.mem_edgeSet] at this
      exact this

theorem card_edges_G13_eq (r : ℕ) :
    (G13 r).edgeFinset.card =
      6 * r ^ 2 + 3 * ((r - 1) * r) + 2 * (r * (r - 1)) + 2 * ((r - 1) * (r - 1)) := by
  rw [edgeFinset_G13, Finset.card_image_of_injective _ (edgeOf_injective r), Finset.card_univ]
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  ring

end G13Fam

/-- `G₁₃(r)` has `m = 13 r² - 9 r + 2` edges (`thm:families` (ii)). -/
theorem card_edges_G13 {r : ℕ} (hr : 2 ≤ r) :
    (G13 r).edgeFinset.card = 13 * r ^ 2 - 9 * r + 2 := by
  rw [G13Fam.card_edges_G13_eq]
  have h1 : 1 ≤ r := by omega
  have hle : 9 * r ≤ 13 * r ^ 2 := by nlinarith
  zify [h1, hle]
  ring

/-- Calibration at `r = 2` and `r = 3` through the general counts. -/
theorem G13_calibration :
    Fintype.card (G13Vert 2) = 31 ∧ (G13 2).edgeFinset.card = 36 ∧
      Fintype.card (G13Vert 3) = 76 ∧ (G13 3).edgeFinset.card = 92 :=
  ⟨card_G13Vert (r := 2) le_rfl, card_edges_G13 (r := 2) le_rfl,
    card_G13Vert (r := 3) (by norm_num), card_edges_G13 (r := 3) (by norm_num)⟩

/-! ### Bipartite, minimum degree, connected -/

namespace G13Fam

variable {r : ℕ}

/-- A proper `2`-colouring: `q_t(i, j) ↦ t + j mod 2`. -/
def col : G13Vert r → Fin 2
  | .hx _ j t => ⟨(t.val + j.val) % 2, Nat.mod_lt _ (by norm_num)⟩
  | .la _ j e => ⟨(j.val + 1 + e.val) % 2, Nat.mod_lt _ (by norm_num)⟩
  | .lc _ j => ⟨j.val % 2, Nat.mod_lt _ (by norm_num)⟩
  | .ld _ j => ⟨(j.val + 1) % 2, Nat.mod_lt _ (by norm_num)⟩

theorem col_ne {u v : G13Vert r} (h : (G13 r).Adj u v) : col u ≠ col v := by
  cases u <;> cases v <;> simp at h <;> simp only [col, ne_eq, Fin.ext_iff] <;> omega

end G13Fam

/-- The proper `2`-colouring of `G₁₃(r)`. -/
def G13Coloring (r : ℕ) : (G13 r).Coloring (Fin 2) :=
  SimpleGraph.Coloring.mk G13Fam.col (fun h => G13Fam.col_ne h)

/-- `G₁₃(r)` is bipartite (`thm:families` (ii)). -/
theorem isBipartite_G13 (r : ℕ) : (G13 r).IsBipartite := ⟨G13Coloring r⟩

open G13Fam in
/-- Every vertex of `G₁₃(r)` has two distinct neighbours (`thm:families` (ii)). -/
theorem minDegreeTwo_G13 (r : ℕ) : MinDegreeTwo (G13 r) := by
  intro v
  cases v with
  | hx i j t =>
    exact ⟨.hx i j (s6 t), .hx i j (p6 t), by simp [Fin.ext_iff]; omega,
      by simp, by simp; omega⟩
  | la i j e =>
    by_cases he : e.val = 0
    · exact ⟨.hx (fl i) j 0, .la i j 1, by simp, by simp; omega, by simp; omega⟩
    · exact ⟨.la i j 0, .hx (fr i) j 3, by simp, by simp; omega, by simp; omega⟩
  | lc i j =>
    exact ⟨.hx i (fl j) 1, .hx i (fr j) 4, by simp [Fin.ext_iff], by simp, by simp⟩
  | ld i j =>
    exact ⟨.hx (fr i) (fl j) 2, .hx (fl i) (fr j) 5, by simp [Fin.ext_iff], by simp,
      by simp⟩

namespace G13Fam

variable {r : ℕ}

theorem reach_in_site (i j : Fin r) (t : Fin 6) :
    (G13 r).Reachable (.hx i j ⟨0, by norm_num⟩) (.hx i j t) := by
  suffices H : ∀ n (hn : n < 6), (G13 r).Reachable (.hx i j ⟨0, by norm_num⟩) (.hx i j ⟨n, hn⟩) from
    H t.val t.isLt
  intro n
  induction n with
  | zero => intro _; exact SimpleGraph.Reachable.refl _
  | succ n ih =>
    intro hn
    have hadj : (G13 r).Adj (.hx i j ⟨n, by omega⟩) (.hx i j ⟨n + 1, hn⟩) := by
      simp only [adj_hx_hx, true_and]; omega
    exact (ih (by omega)).trans hadj.reachable

theorem reach_site (i j : Fin r) (t t' : Fin 6) : (G13 r).Reachable (.hx i j t) (.hx i j t') :=
  (reach_in_site i j t).symm.trans (reach_in_site i j t')

theorem reach_up (a b : ℕ) (ha : a < r) (hb : b + 1 < r) :
    (G13 r).Reachable (.hx ⟨a, ha⟩ ⟨b, by omega⟩ 0) (.hx ⟨a, ha⟩ ⟨b + 1, hb⟩ 0) := by
  have hb' : b < r - 1 := by omega
  have h1 : (G13 r).Adj (.hx ⟨a, ha⟩ ⟨b, by omega⟩ 1) (.lc ⟨a, ha⟩ ⟨b, hb'⟩) := by
    simp
  have h2 : (G13 r).Adj (.lc ⟨a, ha⟩ ⟨b, hb'⟩) (.hx ⟨a, ha⟩ ⟨b + 1, hb⟩ 4) := by
    simp
  exact (reach_site _ _ 0 1).trans (h1.reachable.trans (h2.reachable.trans (reach_site _ _ 4 0)))

theorem reach_right (a b : ℕ) (ha : a + 1 < r) (hb : b < r) :
    (G13 r).Reachable (.hx ⟨a, by omega⟩ ⟨b, hb⟩ 0) (.hx ⟨a + 1, ha⟩ ⟨b, hb⟩ 0) := by
  have ha' : a < r - 1 := by omega
  have h1 : (G13 r).Adj (.hx ⟨a, by omega⟩ ⟨b, hb⟩ 0) (.la ⟨a, ha'⟩ ⟨b, hb⟩ 0) := by
    simp
  have h2 : (G13 r).Adj (.la ⟨a, ha'⟩ ⟨b, hb⟩ 0) (.la ⟨a, ha'⟩ ⟨b, hb⟩ 1) := by
    simp
  have h3 : (G13 r).Adj (.la ⟨a, ha'⟩ ⟨b, hb⟩ 1) (.hx ⟨a + 1, ha⟩ ⟨b, hb⟩ 3) := by
    simp
  exact h1.reachable.trans (h2.reachable.trans (h3.reachable.trans (reach_site _ _ 3 0)))

theorem reach_sites (hr : 1 ≤ r) :
    ∀ (a b : ℕ) (ha : a < r) (hb : b < r),
      (G13 r).Reachable (.hx ⟨0, by omega⟩ ⟨0, by omega⟩ 0) (.hx ⟨a, ha⟩ ⟨b, hb⟩ 0) := by
  intro a
  induction a with
  | zero =>
    intro b
    induction b with
    | zero => intro _ _; exact SimpleGraph.Reachable.refl _
    | succ b ih => intro ha hb; exact (ih ha (by omega)).trans (reach_up 0 b ha hb)
  | succ a ih =>
    intro b ha hb
    exact (ih b (by omega) hb).trans (reach_right a b ha hb)

end G13Fam

open G13Fam in
/-- `G₁₃(r)` is connected for `r ≥ 1` (`thm:families` (ii)). -/
theorem connected_G13 {r : ℕ} (hr : 1 ≤ r) : (G13 r).Connected := by
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  have hbase : ∀ (i j : Fin r) (t : Fin 6),
      (G13 r).Reachable (.hx ⟨0, by omega⟩ ⟨0, by omega⟩ 0) (.hx i j t) := fun i j t =>
    (reach_sites hr i.val j.val i.isLt j.isLt).trans (reach_site i j 0 t)
  refine ⟨.hx ⟨0, by omega⟩ ⟨0, by omega⟩ 0, fun w => ?_⟩
  cases w with
  | hx i j t => exact hbase i j t
  | la i j e =>
    by_cases he : e.val = 0
    · have h : (G13 r).Adj (.hx (fl i) j 0) (.la i j e) := by simp; omega
      exact (hbase _ _ _).trans h.reachable
    · have h : (G13 r).Adj (.hx (fr i) j 3) (.la i j e) := by simp; omega
      exact (hbase _ _ _).trans h.reachable
  | lc i j =>
    have h : (G13 r).Adj (.hx i (fl j) 1) (.lc i j) := by simp
    exact (hbase _ _ _).trans h.reachable
  | ld i j =>
    have h : (G13 r).Adj (.hx (fr i) (fl j) 2) (.ld i j) := by simp
    exact (hbase _ _ _).trans h.reachable

/-- The ratio bounds `13/10 - 1/(2r) ≤ m/n ≤ 13/10` for `r ≥ 1`, from the identity
`13/10 - m/n = (25 r - 7)/(10 n)`. -/
theorem G13_ratio_bounds {r : ℕ} (hr : 1 ≤ r) :
    (13 / 10 : ℝ) - (1 / 2 : ℝ) / (r : ℝ) ≤
        ((13 * r ^ 2 - 9 * r + 2 : ℕ) : ℝ) / ((10 * r ^ 2 - 5 * r + 1 : ℕ) : ℝ) ∧
      ((13 * r ^ 2 - 9 * r + 2 : ℕ) : ℝ) / ((10 * r ^ 2 - 5 * r + 1 : ℕ) : ℝ) ≤ 13 / 10 := by
  have h9 : 9 * r ≤ 13 * r ^ 2 := by nlinarith
  have h5 : 5 * r ≤ 10 * r ^ 2 := by nlinarith
  have hm : ((13 * r ^ 2 - 9 * r + 2 : ℕ) : ℝ) = 13 * (r : ℝ) ^ 2 - 9 * r + 2 := by
    have e : 13 * r ^ 2 - 9 * r + 2 + 9 * r = 13 * r ^ 2 + 2 := by omega
    have e' : ((13 * r ^ 2 - 9 * r + 2 : ℕ) : ℝ) + 9 * r = 13 * (r : ℝ) ^ 2 + 2 := by
      exact_mod_cast e
    linarith
  have hn : ((10 * r ^ 2 - 5 * r + 1 : ℕ) : ℝ) = 10 * (r : ℝ) ^ 2 - 5 * r + 1 := by
    have e : 10 * r ^ 2 - 5 * r + 1 + 5 * r = 10 * r ^ 2 + 1 := by omega
    have e' : ((10 * r ^ 2 - 5 * r + 1 : ℕ) : ℝ) + 5 * r = 10 * (r : ℝ) ^ 2 + 1 := by
      exact_mod_cast e
    linarith
  rw [hm, hn]
  have hx : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hr0 : (r : ℝ) ≠ 0 := (lt_of_lt_of_le one_pos hx).ne'
  have hnpos : (0 : ℝ) < 10 * (r : ℝ) ^ 2 - 5 * r + 1 := by nlinarith
  constructor
  · rw [le_div_iff₀ hnpos]
    have hq : (1 / 2 : ℝ) / r * r = 1 / 2 := div_mul_cancel₀ _ hr0
    have hq2 : (1 / 2 : ℝ) / r * (r : ℝ) ^ 2 = r / 2 := by
      rw [pow_two, ← mul_assoc, hq]; ring
    have hq0 : (0 : ℝ) ≤ (1 / 2 : ℝ) / r := by positivity
    nlinarith [hq, hq2, hq0, hx]
  · rw [div_le_iff₀ hnpos]
    nlinarith

/-- The edge density of `G₁₃(r)` tends to `13/10` (`thm:families` (ii)). -/
theorem tendsto_G13 :
    Filter.Tendsto
      (fun r : ℕ => ((13 * r ^ 2 - 9 * r + 2 : ℕ) : ℝ) / ((10 * r ^ 2 - 5 * r + 1 : ℕ) : ℝ))
      Filter.atTop (nhds (13 / 10)) := by
  have hlow : Filter.Tendsto (fun r : ℕ => (13 / 10 : ℝ) - (1 / 2 : ℝ) / (r : ℝ))
      Filter.atTop (nhds (13 / 10)) := by
    have h := (tendsto_const_nhds (x := (13 / 10 : ℝ))).sub
      (tendsto_const_div_atTop_nhds_zero_nat (1 / 2 : ℝ))
    rw [sub_zero] at h
    exact h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 1] with r hr
    exact (G13_ratio_bounds hr).1
  · filter_upwards [Filter.eventually_ge_atTop 1] with r hr
    exact (G13_ratio_bounds hr).2


/-! ### Cycles: generic tools on cyclic indices -/

namespace G13Fam

section CycleTools

variable {V : Type*} {G : SimpleGraph V} {k : ℕ}

theorem cycPos (C : GraphCycle G k) : 0 < k := by
  have := C.three_le
  omega

theorem cyc_adj_next (C : GraphCycle G k) (s : Fin k) :
    G.Adj (C.vert s) (C.vert (cycNext (cycPos C) s)) := C.adj s

theorem cyc_adj_prev (C : GraphCycle G k) (s : Fin k) :
    G.Adj (C.vert s) (C.vert (cycPrev (cycPos C) s)) := by
  have h := C.adj (cycPrev (cycPos C) s)
  rw [cycNext_cycPrev] at h
  exact h.symm

theorem cyc_prev_ne_next (C : GraphCycle G k) (s : Fin k) :
    cycPrev (cycPos C) s ≠ cycNext (cycPos C) s :=
  cycPrev_ne_cycNext_of_ge_three C.three_le s

theorem cycNext_bijective (hk : 0 < k) : Function.Bijective (cycNext hk) := by
  refine ⟨fun a b h => ?_, fun b => ⟨cycPrev hk b, cycNext_cycPrev hk b⟩⟩
  have := congrArg (cycPrev hk) h
  rwa [cycPrev_cycNext, cycPrev_cycNext] at this

theorem cycPrev_bijective (hk : 0 < k) : Function.Bijective (cycPrev hk) :=
  ⟨cycPrev_injective hk, fun b => ⟨cycNext hk b, cycPrev_cycNext hk b⟩⟩

/-- A function on `Fin k` that is invariant under the cyclic successor is constant. -/
theorem cyc_const {α : Type*} (hk : 0 < k) (f : Fin k → α)
    (h : ∀ s, f (cycNext hk s) = f s) : ∀ s, f s = f ⟨0, hk⟩ := by
  have H : ∀ n (hn : n < k), f ⟨n, hn⟩ = f ⟨0, hk⟩ := by
    intro n
    induction n with
    | zero => intro _; rfl
    | succ n ih =>
      intro hn
      have e : (⟨n + 1, hn⟩ : Fin k) = cycNext hk ⟨n, by omega⟩ := by
        ext
        show n + 1 = (n + 1) % k
        rw [Nat.mod_eq_of_lt hn]
      rw [e, h]
      exact ih (by omega)
  intro s
  exact H s.val s.isLt

/-- A `0/1` function changes value an even number of times around a cycle. -/
theorem even_cut (hk : 0 < k) (f : Fin k → ℕ) (hf : ∀ s, f s ≤ 1) :
    (∑ s, if f s = f (cycNext hk s) then 0 else 1) % 2 = 0 := by
  have h1 : ∑ s, ((if f s = f (cycNext hk s) then 0 else 1) +
      2 * (if f s = 1 ∧ f (cycNext hk s) = 1 then 1 else 0)) =
        ∑ s, (f s + f (cycNext hk s)) := by
    apply Finset.sum_congr rfl
    intro s _
    have h2 := hf s
    have h3 := hf (cycNext hk s)
    split_ifs <;> omega
  have h4 : ∑ s, f (cycNext hk s) = ∑ s, f s :=
    Fintype.sum_bijective (cycNext hk) (cycNext_bijective hk) (fun s => f (cycNext hk s)) f
      (fun _ => rfl)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, h4] at h1
  omega

/-- Counting edges against vertices around a cycle: if every marked edge has exactly one marked
end and every marked vertex lies on exactly one marked edge, the two counts agree. -/
theorem sum_step_eq_sum_pos (hk : 0 < k) (T X : Fin k → ℕ) (hT : ∀ s, T s ≤ 1)
    (hX : ∀ s, X s ≤ 1) (h1 : ∀ s, T s = 1 → X s + X (cycNext hk s) = 1)
    (h2 : ∀ s, X s = 1 → T (cycPrev hk s) + T s = 1) :
    ∑ s, T s = ∑ s, X s := by
  have e1 : ∑ s, T s = ∑ s, T s * X s + ∑ s, T s * X (cycNext hk s) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro s _
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (hT s) with h | h
    · rw [h]; simp
    · rw [h]; have := h1 s h; omega
  have e2 : ∑ s, T s * X (cycNext hk s) = ∑ s, T (cycPrev hk s) * X s :=
    Fintype.sum_bijective (cycNext hk) (cycNext_bijective hk) (fun s => T s * X (cycNext hk s))
      (fun s => T (cycPrev hk s) * X s) (fun s => by simp only [cycPrev_cycNext])
  have e3 : ∑ s, T s * X s + ∑ s, T (cycPrev hk s) * X s = ∑ s, X s := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro s _
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (hX s) with h | h
    · rw [h]; simp
    · rw [h]; have := h2 s h; omega
  omega

/-- A potential that changes by at most one along a cycle and whose top level is entered and left
through a single edge is constant (the cycle would have to traverse that edge twice). -/
theorem cyc_no_funnel (C : GraphCycle G k) (φ : V → ℕ)
    (hlip : ∀ s, φ (C.vert (cycNext (cycPos C) s)) ≤ φ (C.vert s) + 1 ∧
      φ (C.vert s) ≤ φ (C.vert (cycNext (cycPos C) s)) + 1)
    {s_lo s_hi : Fin k} (hlt : φ (C.vert s_lo) < φ (C.vert s_hi))
    (hmax : ∀ s, φ (C.vert s) ≤ φ (C.vert s_hi))
    (hfun : ∀ a b a' b' : Fin k, φ (C.vert a) = φ (C.vert s_hi) →
      φ (C.vert b) + 1 = φ (C.vert s_hi) → G.Adj (C.vert a) (C.vert b) →
      φ (C.vert a') = φ (C.vert s_hi) → φ (C.vert b') + 1 = φ (C.vert s_hi) →
      G.Adj (C.vert a') (C.vert b') → C.vert a = C.vert a' ∧ C.vert b = C.vert b') :
    False := by
  obtain ⟨⟨si, hsi1, hsi2⟩, ⟨so, hso1, hso2⟩⟩ :=
    exists_step_into_and_out_of_max (cycPos C) (fun s => φ (C.vert s)) hlip hlt hmax
  obtain ⟨e1, e2⟩ := hfun (cycNext (cycPos C) si) si so (cycNext (cycPos C) so) hsi2 hsi1
    (cyc_adj_next C si).symm hso1 hso2 (cyc_adj_next C so)
  have f1 := C.inj e1
  have f2 := C.inj e2
  apply cycNext_cycNext_ne_self_of_ge_three C.three_le si
  rw [f1]
  exact f2.symm

end CycleTools

/-! ### Cycles of `G₁₃(r)`: vertex coordinates and local facts -/

section VertexFacts

variable {r : ℕ}

/-- The kind of a vertex: `0` hexagon, `1` on a path of length `3`, `2` on a path
`q₁ ⋯ q₄`, `3` on a path `q₂ ⋯ q₅`. -/
def kind : G13Vert r → ℕ
  | .hx _ _ _ => 0
  | .la _ _ _ => 1
  | .lc _ _ => 2
  | .ld _ _ => 3

/-- The first index of a vertex. -/
def ic : G13Vert r → ℕ
  | .hx i _ _ => i.val
  | .la i _ _ => i.val
  | .lc i _ => i.val
  | .ld i _ => i.val

/-- The second index of a vertex. -/
def jc : G13Vert r → ℕ
  | .hx _ j _ => j.val
  | .la _ j _ => j.val
  | .lc _ j => j.val
  | .ld _ j => j.val

/-- The position `e` of a vertex on a path of length `3` (`0` for other vertices). -/
def ev : G13Vert r → ℕ
  | .hx _ _ _ => 0
  | .la _ _ e => e.val
  | .lc _ _ => 0
  | .ld _ _ => 0

/-- Indicator of the first inner vertex of a path of length `3`. -/
def aI : G13Vert r → ℕ
  | .hx _ _ _ => 0
  | .la _ _ e => 1 - e.val
  | .lc _ _ => 0
  | .ld _ _ => 0

/-- Indicator of the vertices at which the first index changes parity. -/
def bd : G13Vert r → ℕ
  | .hx _ _ _ => 0
  | .la _ _ e => e.val
  | .lc _ _ => 0
  | .ld _ _ => 1

/-- Horizontal position along a row (paths of length `3` and hexagons). -/
def pi3 : G13Vert r → ℕ
  | .hx i _ _ => 3 * i.val
  | .la i _ e => 3 * i.val + 1 + e.val
  | .lc i _ => 3 * i.val
  | .ld i _ => 3 * i.val

/-- Vertical position (hexagons, and inner vertices of paths of length `2`). -/
def pj : G13Vert r → ℕ
  | .hx _ j _ => 2 * j.val
  | .la _ j _ => 2 * j.val
  | .lc _ j => 2 * j.val + 1
  | .ld _ j => 2 * j.val + 1

/-- The anti-diagonal of a vertex. -/
def sc : G13Vert r → ℕ
  | .hx i j _ => i.val + j.val
  | .la i j _ => i.val + j.val
  | .lc i j => i.val + j.val
  | .ld i j => i.val + j.val + 1

theorem kind_le (v : G13Vert r) : kind v ≤ 3 := by
  cases v <;> simp [kind]

theorem kind_zero {v : G13Vert r} (h : kind v = 0) : ∃ i j t, v = .hx i j t := by
  cases v with
  | hx i j t => exact ⟨i, j, t, rfl⟩
  | la => simp [kind] at h
  | lc => simp [kind] at h
  | ld => simp [kind] at h

theorem aI_le (v : G13Vert r) : aI v ≤ 1 := by
  cases v <;> simp [aI]

theorem ev_le (v : G13Vert r) : ev v ≤ 1 := by
  cases v <;> simp [ev]
  omega

theorem bd_le (v : G13Vert r) : bd v ≤ 1 := by
  cases v <;> simp [bd]
  omega

theorem aI_kind (v : G13Vert r) : aI v = 0 ∨ kind v = 1 := by
  cases v <;> simp [aI, kind]

theorem ev_kind (v : G13Vert r) : ev v = 0 ∨ kind v = 1 := by
  cases v <;> simp [ev, kind]

theorem kind_one_split (v : G13Vert r) : (if kind v = 1 then 1 else 0) = aI v + ev v := by
  cases v <;> simp [kind, aI, ev]
  omega

theorem bd_split (v : G13Vert r) : bd v = ev v + (if kind v = 3 then 1 else 0) := by
  cases v <;> simp [kind, bd, ev]

/-- A hexagon vertex has at most one neighbour off the hexagons. -/
theorem hex_inner_unique {u v w : G13Vert r} (hu : kind u = 0) (hv : kind v ≠ 0)
    (hw : kind w ≠ 0) (h1 : (G13 r).Adj u v) (h2 : (G13 r).Adj u w) : v = w := by
  cases u <;> simp [kind] at hu
  cases v <;> simp [kind] at hv <;> cases w <;> simp [kind] at hw <;>
    simp at h1 h2 ⊢ <;> omega

/-- Both neighbours of an inner vertex of a path of length `2` are hexagon vertices. -/
theorem cd_nbr_hex {u v : G13Vert r} (hu : kind u = 2 ∨ kind u = 3) (h : (G13 r).Adj u v) :
    kind v = 0 := by
  cases u <;> simp [kind] at hu <;> cases v <;> simp [kind] at h ⊢

/-- An inner vertex of a path of length `3` has exactly one neighbour off the hexagons. -/
theorem la_inner_unique {u v w : G13Vert r} (hu : kind u = 1) (hv : kind v ≠ 0)
    (hw : kind w ≠ 0) (h1 : (G13 r).Adj u v) (h2 : (G13 r).Adj u w) : v = w := by
  cases u <;> simp [kind] at hu
  cases v <;> simp [kind] at hv <;> cases w <;> simp [kind] at hw <;>
    simp at h1 h2 ⊢
  omega

theorem jflip {u v : G13Vert r} (h : (G13 r).Adj u v) :
    jc u % 2 = jc v % 2 ∨ ((kind u = 2 ∨ kind u = 3) ∧ ¬(kind v = 2 ∨ kind v = 3)) ∨
      (¬(kind u = 2 ∨ kind u = 3) ∧ (kind v = 2 ∨ kind v = 3)) := by
  cases u <;> cases v <;> simp [jc, kind] at h ⊢ <;> omega

theorem cd_jflip_one {u v w : G13Vert r} (hu : kind u = 2 ∨ kind u = 3)
    (h1 : (G13 r).Adj u v) (h2 : (G13 r).Adj u w) :
    v = w ∨ (jc v % 2 = jc u % 2 ∧ jc u % 2 ≠ jc w % 2) ∨
      (jc v % 2 ≠ jc u % 2 ∧ jc u % 2 = jc w % 2) := by
  cases u <;> simp [kind] at hu <;> cases v <;> cases w <;>
    simp [jc] at h1 h2 ⊢ <;> omega

theorem iflip {u v : G13Vert r} (h : (G13 r).Adj u v) : ic u % 2 = ic v % 2 ∨ bd u + bd v = 1 := by
  cases u <;> cases v <;> simp [ic, bd] at h ⊢ <;> omega

theorem bd_iflip_one {u v w : G13Vert r} (hu : bd u = 1)
    (h1 : (G13 r).Adj u v) (h2 : (G13 r).Adj u w) :
    v = w ∨ (ic v % 2 = ic u % 2 ∧ ic u % 2 ≠ ic w % 2) ∨
      (ic v % 2 ≠ ic u % 2 ∧ ic u % 2 = ic w % 2) := by
  cases u <;> simp [bd] at hu <;> cases v <;> cases w <;>
    simp [ic] at h1 h2 ⊢ <;> omega

theorem lala {u v : G13Vert r} (h : (G13 r).Adj u v) :
    ¬(kind u = 1 ∧ kind v = 1) ∨ (aI u + aI v = 1 ∧ ev u + ev v = 1) := by
  cases u <;> cases v <;> simp [kind, aI, ev] at h ⊢
  omega

theorem la_la_one {u v w : G13Vert r} (hu : kind u = 1) (h1 : (G13 r).Adj u v)
    (h2 : (G13 r).Adj u w) :
    v = w ∨ (kind v = 1 ∧ kind w ≠ 1) ∨ (kind v ≠ 1 ∧ kind w = 1) := by
  cases u <;> simp [kind] at hu
  cases v <;> cases w <;> simp [kind] at h1 h2 ⊢ <;> omega

theorem hex_step {u v : G13Vert r} (h : (G13 r).Adj u v) (hu : kind u = 0) (hv : kind v = 0) :
    ic v = ic u ∧ jc v = jc u := by
  cases u <;> simp [kind] at hu
  cases v <;> simp [kind] at hv
  simp [ic, jc] at h ⊢
  omega

theorem s1_step {u v : G13Vert r} (h : (G13 r).Adj u v) (hu : kind u ≤ 1) (hv : kind v ≤ 1) :
    pi3 v ≤ pi3 u + 1 ∧ pi3 u ≤ pi3 v + 1 ∧ jc u = jc v := by
  cases u <;> simp [kind] at hu <;> cases v <;> simp [kind] at hv <;>
    simp [pi3, jc] at h ⊢ <;> omega

theorem s1_move {u v : G13Vert r} (h : (G13 r).Adj u v) (hu : kind u = 1) : pi3 u ≠ pi3 v := by
  cases u <;> simp [kind] at hu
  cases v <;> simp [pi3] at h ⊢ <;> omega

theorem s1_funnel {a b a' b' : G13Vert r} {L : ℕ} (ka : kind a ≤ 1) (kb : kind b ≤ 1)
    (ka' : kind a' ≤ 1) (kb' : kind b' ≤ 1) (hj : jc a = jc a') (e1 : pi3 a = L + 1)
    (e2 : pi3 b = L) (e3 : pi3 a' = L + 1) (e4 : pi3 b' = L) (h : (G13 r).Adj a b)
    (h' : (G13 r).Adj a' b') : a = a' ∧ b = b' := by
  cases a <;> simp [kind] at ka <;> cases b <;> simp [kind] at kb <;>
    cases a' <;> simp [kind] at ka' <;> cases b' <;> simp [kind] at kb' <;>
    simp [pi3, jc] at hj e1 e2 e3 e4 h h' ⊢ <;> omega

theorem s2_step {u v : G13Vert r} (h : (G13 r).Adj u v) (hu : kind u = 0 ∨ kind u = 2)
    (hv : kind v = 0 ∨ kind v = 2) : pj v ≤ pj u + 1 ∧ pj u ≤ pj v + 1 ∧ ic u = ic v := by
  cases u <;> simp [kind] at hu <;> cases v <;> simp [kind] at hv <;>
    simp [pj, ic] at h ⊢ <;> omega

theorem s2_move {u v : G13Vert r} (h : (G13 r).Adj u v) (hu : kind u = 2) : pj u ≠ pj v := by
  cases u <;> simp [kind] at hu
  cases v <;> simp [pj] at h ⊢
  omega

theorem s2_funnel {a b a' b' : G13Vert r} {L : ℕ} (ka : kind a = 0 ∨ kind a = 2)
    (kb : kind b = 0 ∨ kind b = 2) (ka' : kind a' = 0 ∨ kind a' = 2)
    (kb' : kind b' = 0 ∨ kind b' = 2) (hi : ic a = ic a') (e1 : pj a = L + 1)
    (e2 : pj b = L) (e3 : pj a' = L + 1) (e4 : pj b' = L) (h : (G13 r).Adj a b)
    (h' : (G13 r).Adj a' b') : a = a' ∧ b = b' := by
  cases a <;> simp [kind] at ka <;> cases b <;> simp [kind] at kb <;>
    cases a' <;> simp [kind] at ka' <;> cases b' <;> simp [kind] at kb' <;>
    simp [pj, ic] at hi e1 e2 e3 e4 h h' ⊢ <;> omega

theorem s3_step {u v : G13Vert r} (h : (G13 r).Adj u v) (hu : kind u = 0 ∨ kind u = 3)
    (hv : kind v = 0 ∨ kind v = 3) : pj v ≤ pj u + 1 ∧ pj u ≤ pj v + 1 ∧ sc u = sc v := by
  cases u <;> simp [kind] at hu <;> cases v <;> simp [kind] at hv <;>
    simp [pj, sc] at h ⊢ <;> omega

theorem s3_move {u v : G13Vert r} (h : (G13 r).Adj u v) (hu : kind u = 3) : pj u ≠ pj v := by
  cases u <;> simp [kind] at hu
  cases v <;> simp [pj] at h ⊢
  omega

theorem s3_funnel {a b a' b' : G13Vert r} {L : ℕ} (ka : kind a = 0 ∨ kind a = 3)
    (kb : kind b = 0 ∨ kind b = 3) (ka' : kind a' = 0 ∨ kind a' = 3)
    (kb' : kind b' = 0 ∨ kind b' = 3) (hs : sc a = sc a') (e1 : pj a = L + 1)
    (e2 : pj b = L) (e3 : pj a' = L + 1) (e4 : pj b' = L) (h : (G13 r).Adj a b)
    (h' : (G13 r).Adj a' b') : a = a' ∧ b = b' := by
  cases a <;> simp [kind] at ka <;> cases b <;> simp [kind] at kb <;>
    cases a' <;> simp [kind] at ka' <;> cases b' <;> simp [kind] at kb' <;>
    simp [pj, sc] at hs e1 e2 e3 e4 h h' ⊢ <;> omega

end VertexFacts

/-! ### Cycles of `G₁₃(r)`: counting -/

section Counting

variable {r k : ℕ}

/-- Number of positions of a cycle whose vertex has kind `x`. -/
def kcount (C : GraphCycle (G13 r) k) (x : ℕ) : ℕ :=
  ∑ s, if kind (C.vert s) = x then 1 else 0

/-- Number of hexagon vertices of a cycle both of whose cycle neighbours are hexagon vertices,
that is, the number of interior vertices of the arcs along which the cycle runs inside
hexagons. -/
def npCount (C : GraphCycle (G13 r) k) : ℕ :=
  ∑ s, if kind (C.vert (cycPrev (cycPos C) s)) = 0 ∧ kind (C.vert s) = 0 ∧
    kind (C.vert (cycNext (cycPos C) s)) = 0 then 1 else 0

/-- Steps of a cycle from a non-hexagon vertex onto a hexagon. -/
def inCount (C : GraphCycle (G13 r) k) : ℕ :=
  ∑ s, if kind (C.vert s) ≠ 0 ∧ kind (C.vert (cycNext (cycPos C) s)) = 0 then 1 else 0

/-- Steps of a cycle from a hexagon onto a non-hexagon vertex. -/
def outCount (C : GraphCycle (G13 r) k) : ℕ :=
  ∑ s, if kind (C.vert (cycPrev (cycPos C) s)) = 0 ∧ kind (C.vert s) ≠ 0 then 1 else 0

theorem kcount_total (C : GraphCycle (G13 r) k) :
    k = kcount C 0 + kcount C 1 + kcount C 2 + kcount C 3 := by
  have hpt : ∀ s : Fin k, (if kind (C.vert s) = 0 then 1 else 0) +
      (if kind (C.vert s) = 1 then 1 else 0) + (if kind (C.vert s) = 2 then 1 else 0) +
      (if kind (C.vert s) = 3 then 1 else 0) = 1 := by
    intro s
    have := kind_le (C.vert s)
    split_ifs <;> omega
  calc k = ∑ _s : Fin k, 1 := by simp
    _ = ∑ s : Fin k, ((if kind (C.vert s) = 0 then 1 else 0) +
        (if kind (C.vert s) = 1 then 1 else 0) + (if kind (C.vert s) = 2 then 1 else 0) +
        (if kind (C.vert s) = 3 then 1 else 0)) :=
          Finset.sum_congr rfl (fun s _ => (hpt s).symm)
    _ = kcount C 0 + kcount C 1 + kcount C 2 + kcount C 3 := by
        simp only [Finset.sum_add_distrib, kcount]

theorem no_two_inner (C : GraphCycle (G13 r) k) (s : Fin k) :
    ¬ (kind (C.vert (cycPrev (cycPos C) s)) ≠ 0 ∧ kind (C.vert s) = 0 ∧
      kind (C.vert (cycNext (cycPos C) s)) ≠ 0) := by
  rintro ⟨h1, h2, h3⟩
  exact cyc_prev_ne_next C s
    (C.inj (hex_inner_unique h2 h1 h3 (cyc_adj_prev C s) (cyc_adj_next C s)))

theorem la_side (C : GraphCycle (G13 r) k) (s : Fin k) :
    kind (C.vert s) ≠ 1 ∨ kind (C.vert (cycPrev (cycPos C) s)) = 0 ∨
      kind (C.vert (cycNext (cycPos C) s)) = 0 := by
  by_cases ha : kind (C.vert s) = 1
  · by_cases hb : kind (C.vert (cycPrev (cycPos C) s)) = 0
    · exact Or.inr (Or.inl hb)
    · by_cases hc : kind (C.vert (cycNext (cycPos C) s)) = 0
      · exact Or.inr (Or.inr hc)
      · exact absurd (C.inj (la_inner_unique ha hb hc (cyc_adj_prev C s) (cyc_adj_next C s)))
          (cyc_prev_ne_next C s)
  · exact Or.inl ha

theorem cd_side (C : GraphCycle (G13 r) k) (s : Fin k) :
    (kind (C.vert s) ≠ 2 ∧ kind (C.vert s) ≠ 3) ∨
      (kind (C.vert (cycPrev (cycPos C) s)) = 0 ∧ kind (C.vert (cycNext (cycPos C) s)) = 0) := by
  by_cases h : kind (C.vert s) = 2 ∨ kind (C.vert s) = 3
  · exact Or.inr ⟨cd_nbr_hex h (cyc_adj_prev C s), cd_nbr_hex h (cyc_adj_next C s)⟩
  · left; omega

theorem hexside_le (C : GraphCycle (G13 r) k) :
    inCount C + outCount C + npCount C ≤ kcount C 0 := by
  have e1 : inCount C = ∑ s, (if kind (C.vert (cycPrev (cycPos C) s)) ≠ 0 ∧
      kind (C.vert s) = 0 then 1 else 0) :=
    Fintype.sum_bijective (cycNext (cycPos C)) (cycNext_bijective (cycPos C))
      (fun s => if kind (C.vert s) ≠ 0 ∧ kind (C.vert (cycNext (cycPos C) s)) = 0 then 1 else 0)
      (fun s => if kind (C.vert (cycPrev (cycPos C) s)) ≠ 0 ∧ kind (C.vert s) = 0 then 1 else 0)
      (fun s => by simp only [cycPrev_cycNext])
  have e2 : outCount C = ∑ s, (if kind (C.vert s) = 0 ∧
      kind (C.vert (cycNext (cycPos C) s)) ≠ 0 then 1 else 0) :=
    Fintype.sum_bijective (cycPrev (cycPos C)) (cycPrev_bijective (cycPos C))
      (fun s => if kind (C.vert (cycPrev (cycPos C) s)) = 0 ∧ kind (C.vert s) ≠ 0 then 1 else 0)
      (fun s => if kind (C.vert s) = 0 ∧ kind (C.vert (cycNext (cycPos C) s)) ≠ 0 then 1 else 0)
      (fun s => by simp only [cycNext_cycPrev])
  rw [e1, e2]
  unfold npCount kcount
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro s _
  have hx := no_two_inner C s
  split_ifs <;> omega

theorem innerside_le (C : GraphCycle (G13 r) k) :
    kcount C 1 + 2 * kcount C 2 + 2 * kcount C 3 ≤ inCount C + outCount C := by
  have key : ∀ s, (if kind (C.vert s) = 1 then 1 else 0) +
      2 * (if kind (C.vert s) = 2 then 1 else 0) + 2 * (if kind (C.vert s) = 3 then 1 else 0) ≤
      (if kind (C.vert s) ≠ 0 ∧ kind (C.vert (cycNext (cycPos C) s)) = 0 then 1 else 0) +
      (if kind (C.vert (cycPrev (cycPos C) s)) = 0 ∧ kind (C.vert s) ≠ 0 then 1 else 0) := by
    intro s
    have h1 := la_side C s
    have h2 := cd_side C s
    split_ifs <;> omega
  have hsum := Finset.sum_le_sum (fun s (_ : s ∈ (Finset.univ : Finset (Fin k))) => key s)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  unfold kcount inCount outCount
  exact hsum

theorem kind_ne_of_kcount_zero (C : GraphCycle (G13 r) k) {x : ℕ} (h : kcount C x = 0)
    (s : Fin k) : kind (C.vert s) ≠ x := by
  intro hs
  unfold kcount at h
  have := (Finset.sum_eq_zero_iff.mp h) s (Finset.mem_univ s)
  rw [ite_eq_left hs] at this
  exact one_ne_zero this

theorem exists_of_kcount_ne_zero (C : GraphCycle (G13 r) k) {x : ℕ} (h : kcount C x ≠ 0) :
    ∃ s, kind (C.vert s) = x := by
  unfold kcount at h
  obtain ⟨s, -, hs⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  by_cases hk : kind (C.vert s) = x
  · exact ⟨s, hk⟩
  · rw [ite_eq_right hk] at hs; exact absurd rfl hs

/-- Steps along which the parity of the second index changes. -/
def jT (C : GraphCycle (G13 r) k) (s : Fin k) : ℕ :=
  if jc (C.vert s) % 2 = jc (C.vert (cycNext (cycPos C) s)) % 2 then 0 else 1

/-- Positions at inner vertices of paths of length `2`. -/
def cdX (C : GraphCycle (G13 r) k) (s : Fin k) : ℕ :=
  if kind (C.vert s) = 2 ∨ kind (C.vert s) = 3 then 1 else 0

/-- Steps along which the parity of the first index changes. -/
def iT (C : GraphCycle (G13 r) k) (s : Fin k) : ℕ :=
  if ic (C.vert s) % 2 = ic (C.vert (cycNext (cycPos C) s)) % 2 then 0 else 1

/-- Steps inside a path of length `3`. -/
def abT (C : GraphCycle (G13 r) k) (s : Fin k) : ℕ :=
  if kind (C.vert s) = 1 ∧ kind (C.vert (cycNext (cycPos C) s)) = 1 then 1 else 0

/-- Positions at first inner vertices of paths of length `3`. -/
def aX (C : GraphCycle (G13 r) k) (s : Fin k) : ℕ := aI (C.vert s)

/-- Positions at second inner vertices of paths of length `3`. -/
def eX (C : GraphCycle (G13 r) k) (s : Fin k) : ℕ := ev (C.vert s)

/-- Positions at vertices where the first index changes parity. -/
def bdX (C : GraphCycle (G13 r) k) (s : Fin k) : ℕ := bd (C.vert s)

/-- The number of inner vertices of paths of length `2` on a cycle is even. -/
theorem jcut (C : GraphCycle (G13 r) k) : (kcount C 2 + kcount C 3) % 2 = 0 := by
  have hE : (∑ s, jT C s) % 2 = 0 :=
    even_cut (cycPos C) (fun s => jc (C.vert s) % 2)
      (fun s => by show jc (C.vert s) % 2 ≤ 1; omega)
  have hS : ∑ s, jT C s = ∑ s, cdX C s := by
    apply sum_step_eq_sum_pos (cycPos C) (jT C) (cdX C)
    · intro s; unfold jT; split_ifs <;> omega
    · intro s; unfold cdX; split_ifs <;> omega
    · intro s hs
      have := jflip (cyc_adj_next C s)
      unfold jT at hs
      unfold cdX
      split_ifs at hs ⊢ <;> omega
    · intro s hs
      unfold cdX at hs
      unfold jT
      rw [cycNext_cycPrev]
      by_cases hcd : kind (C.vert s) = 2 ∨ kind (C.vert s) = 3
      · rcases cd_jflip_one hcd (cyc_adj_prev C s) (cyc_adj_next C s) with heq | hj
        · exact absurd (C.inj heq) (cyc_prev_ne_next C s)
        · split_ifs <;> omega
      · rw [ite_eq_right hcd] at hs; omega
  have hX : ∑ s, cdX C s = kcount C 2 + kcount C 3 := by
    unfold kcount
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro s _
    unfold cdX
    split_ifs <;> omega
  omega

/-- The parity count for the first index. -/
theorem icut (C : GraphCycle (G13 r) k) : (∑ s, eX C s + kcount C 3) % 2 = 0 := by
  have hE : (∑ s, iT C s) % 2 = 0 :=
    even_cut (cycPos C) (fun s => ic (C.vert s) % 2)
      (fun s => by show ic (C.vert s) % 2 ≤ 1; omega)
  have hS : ∑ s, iT C s = ∑ s, bdX C s := by
    apply sum_step_eq_sum_pos (cycPos C) (iT C) (bdX C)
    · intro s; unfold iT; split_ifs <;> omega
    · intro s; exact bd_le _
    · intro s hs
      have := iflip (cyc_adj_next C s)
      unfold iT at hs
      unfold bdX
      split_ifs at hs
      omega
    · intro s hs
      unfold bdX at hs
      unfold iT
      rw [cycNext_cycPrev]
      rcases bd_iflip_one hs (cyc_adj_prev C s) (cyc_adj_next C s) with heq | hj
      · exact absurd (C.inj heq) (cyc_prev_ne_next C s)
      · split_ifs <;> omega
  have hX : ∑ s, bdX C s = ∑ s, eX C s + kcount C 3 := by
    unfold kcount
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro s _
    exact bd_split _
  omega

/-- The two inner vertices of a path of length `3` occur in pairs on a cycle. -/
theorem ab_count (C : GraphCycle (G13 r) k) : ∑ s, aX C s = ∑ s, eX C s := by
  have hA : ∑ s, abT C s = ∑ s, aX C s := by
    apply sum_step_eq_sum_pos (cycPos C) (abT C) (aX C)
    · intro s; unfold abT; split_ifs <;> omega
    · intro s; exact aI_le _
    · intro s hs
      have := lala (cyc_adj_next C s)
      unfold abT at hs
      unfold aX
      split_ifs at hs
      omega
    · intro s hs
      unfold aX at hs
      unfold abT
      rw [cycNext_cycPrev]
      have hk1 : kind (C.vert s) = 1 := by
        rcases aI_kind (C.vert s) with h | h
        · omega
        · exact h
      rcases la_la_one hk1 (cyc_adj_prev C s) (cyc_adj_next C s) with heq | hj
      · exact absurd (C.inj heq) (cyc_prev_ne_next C s)
      · split_ifs <;> omega
  have hB : ∑ s, abT C s = ∑ s, eX C s := by
    apply sum_step_eq_sum_pos (cycPos C) (abT C) (eX C)
    · intro s; unfold abT; split_ifs <;> omega
    · intro s; exact ev_le _
    · intro s hs
      have := lala (cyc_adj_next C s)
      unfold abT at hs
      unfold eX
      split_ifs at hs
      omega
    · intro s hs
      unfold eX at hs
      unfold abT
      rw [cycNext_cycPrev]
      have hk1 : kind (C.vert s) = 1 := by
        rcases ev_kind (C.vert s) with h | h
        · omega
        · exact h
      rcases la_la_one hk1 (cyc_adj_prev C s) (cyc_adj_next C s) with heq | hj
      · exact absurd (C.inj heq) (cyc_prev_ne_next C s)
      · split_ifs <;> omega
  omega

theorem kcount_one (C : GraphCycle (G13 r) k) : kcount C 1 = ∑ s, aX C s + ∑ s, eX C s := by
  unfold kcount
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro s _
  exact kind_one_split _

/-- A cycle on which a potential `φ` is `1`-Lipschitz, a coordinate `κ` is preserved, and whose
top level is reached by a unique edge, cannot exist when `φ` is not constant. -/
theorem cycle_funnel_false (C : GraphCycle (G13 r) k) (P : G13Vert r → Prop)
    (φ κ : G13Vert r → ℕ) (hP : ∀ s, P (C.vert s))
    (hstep : ∀ u v, (G13 r).Adj u v → P u → P v → φ v ≤ φ u + 1 ∧ φ u ≤ φ v + 1 ∧ κ u = κ v)
    (hfun : ∀ a b a' b' L, P a → P b → P a' → P b' → κ a = κ a' → φ a = L + 1 → φ b = L →
      φ a' = L + 1 → φ b' = L → (G13 r).Adj a b → (G13 r).Adj a' b' → a = a' ∧ b = b')
    (s0 : Fin k) (hmove : φ (C.vert s0) ≠ φ (C.vert (cycNext (cycPos C) s0))) : False := by
  have hκ : ∀ s, κ (C.vert s) = κ (C.vert ⟨0, cycPos C⟩) :=
    cyc_const (cycPos C) (fun s => κ (C.vert s))
      (fun s => ((hstep _ _ (cyc_adj_next C s) (hP s) (hP _)).2.2).symm)
  obtain ⟨s_hi, -, hmax'⟩ := Finset.exists_max_image Finset.univ (fun s => φ (C.vert s))
    ⟨s0, Finset.mem_univ _⟩
  have hmax : ∀ s, φ (C.vert s) ≤ φ (C.vert s_hi) := fun s => hmax' s (Finset.mem_univ _)
  have m1 := hmax s0
  have m2 := hmax (cycNext (cycPos C) s0)
  have hlo : ∃ s_lo, φ (C.vert s_lo) < φ (C.vert s_hi) := by
    by_cases h : φ (C.vert s0) < φ (C.vert s_hi)
    · exact ⟨s0, h⟩
    · exact ⟨cycNext (cycPos C) s0, by omega⟩
  obtain ⟨s_lo, hlt⟩ := hlo
  refine cyc_no_funnel C φ (fun s => ⟨(hstep _ _ (cyc_adj_next C s) (hP s) (hP _)).1,
    (hstep _ _ (cyc_adj_next C s) (hP s) (hP _)).2.1⟩) hlt hmax ?_
  intro a b a' b' ha hb hab ha' hb' hab'
  exact hfun _ _ _ _ (φ (C.vert b)) (hP a) (hP b) (hP a') (hP b') ((hκ a).trans (hκ a').symm)
    (by omega) rfl (by omega) (by omega) hab hab'

theorem s1_case (C : GraphCycle (G13 r) k) (h1 : kcount C 1 ≠ 0) (h2 : kcount C 2 = 0)
    (h3 : kcount C 3 = 0) : False := by
  obtain ⟨s0, hs0⟩ := exists_of_kcount_ne_zero C h1
  have hP : ∀ s, kind (C.vert s) ≤ 1 := fun s => by
    have := kind_le (C.vert s)
    have := kind_ne_of_kcount_zero C h2 s
    have := kind_ne_of_kcount_zero C h3 s
    omega
  exact cycle_funnel_false C (fun v => kind v ≤ 1) pi3 jc hP
    (fun _ _ h hu hv => s1_step h hu hv)
    (fun _ _ _ _ _ ha hb ha' hb' hκ e1 e2 e3 e4 h h' =>
      s1_funnel ha hb ha' hb' hκ e1 e2 e3 e4 h h')
    s0 (s1_move (cyc_adj_next C s0) hs0)

theorem s2_case (C : GraphCycle (G13 r) k) (h1 : kcount C 1 = 0) (h2 : kcount C 2 ≠ 0)
    (h3 : kcount C 3 = 0) : False := by
  obtain ⟨s0, hs0⟩ := exists_of_kcount_ne_zero C h2
  have hP : ∀ s, kind (C.vert s) = 0 ∨ kind (C.vert s) = 2 := fun s => by
    have := kind_le (C.vert s)
    have := kind_ne_of_kcount_zero C h1 s
    have := kind_ne_of_kcount_zero C h3 s
    omega
  exact cycle_funnel_false C (fun v => kind v = 0 ∨ kind v = 2) pj ic hP
    (fun _ _ h hu hv => s2_step h hu hv)
    (fun _ _ _ _ _ ha hb ha' hb' hκ e1 e2 e3 e4 h h' =>
      s2_funnel ha hb ha' hb' hκ e1 e2 e3 e4 h h')
    s0 (s2_move (cyc_adj_next C s0) hs0)

theorem s3_case (C : GraphCycle (G13 r) k) (h1 : kcount C 1 = 0) (h2 : kcount C 2 = 0)
    (h3 : kcount C 3 ≠ 0) : False := by
  obtain ⟨s0, hs0⟩ := exists_of_kcount_ne_zero C h3
  have hP : ∀ s, kind (C.vert s) = 0 ∨ kind (C.vert s) = 3 := fun s => by
    have := kind_le (C.vert s)
    have := kind_ne_of_kcount_zero C h1 s
    have := kind_ne_of_kcount_zero C h2 s
    omega
  exact cycle_funnel_false C (fun v => kind v = 0 ∨ kind v = 3) pj sc hP
    (fun _ _ h hu hv => s3_step h hu hv)
    (fun _ _ _ _ _ ha hb ha' hb' hκ e1 e2 e3 e4 h h' =>
      s3_funnel ha hb ha' hb' hκ e1 e2 e3 e4 h h')
    s0 (s3_move (cyc_adj_next C s0) hs0)

/-- A cycle through hexagon vertices only is a hexagon. -/
theorem s0_case (C : GraphCycle (G13 r) k) (h0 : ∀ s, kind (C.vert s) = 0) :
    k = 6 ∧ ∃ i j, ∀ s, ∃ t, C.vert s = .hx i j t := by
  have hstep : ∀ s, ic (C.vert (cycNext (cycPos C) s)) = ic (C.vert s) ∧
      jc (C.vert (cycNext (cycPos C) s)) = jc (C.vert s) :=
    fun s => hex_step (cyc_adj_next C s) (h0 s) (h0 _)
  have hic := cyc_const (cycPos C) (fun s => ic (C.vert s)) (fun s => (hstep s).1)
  have hjc := cyc_const (cycPos C) (fun s => jc (C.vert s)) (fun s => (hstep s).2)
  obtain ⟨i0, j0, t0, he0⟩ := kind_zero (h0 ⟨0, cycPos C⟩)
  have hall : ∀ s, ∃ t, C.vert s = .hx i0 j0 t := by
    intro s
    obtain ⟨i, j, t, he⟩ := kind_zero (h0 s)
    refine ⟨t, ?_⟩
    have e1 : ic (C.vert s) = ic (C.vert ⟨0, cycPos C⟩) := hic s
    have e2 : jc (C.vert s) = jc (C.vert ⟨0, cycPos C⟩) := hjc s
    rw [he, he0] at e1 e2
    simp only [ic, jc] at e1 e2
    rw [he, Fin.ext e1, Fin.ext e2]
  refine ⟨?_, i0, j0, hall⟩
  choose tm htm using hall
  have hinj : Function.Injective tm := fun a b hab => C.inj (by rw [htm a, htm b, hab])
  have hle : k ≤ 6 := by simpa using Fintype.card_le_of_injective tm hinj
  have hev : k % 2 = 0 :=
    Nat.even_iff.mp (even_of_coloring_two_cycle (G13Coloring r) C.hasSimpleCycle)
  have h3 := C.three_le
  have hk46 : k = 4 ∨ k = 6 := by omega
  rcases hk46 with rfl | rfl
  · exfalso
    apply no_four_cycle_in_fin6
    refine ⟨tm, hinj, fun s => ?_⟩
    show hexStepAdjBool (tm s) (tm (cycNext (cycPos C) s)) = true
    have hs := cyc_adj_next C s
    rw [htm s, htm (cycNext (cycPos C) s)] at hs
    simp only [adj_hx_hx, true_and] at hs
    simp only [hexStepAdjBool, Bool.or_eq_true, Nat.beq_eq]
    omega
  · rfl

/-- Classification of the cycles of `G₁₃(r)`: every cycle has even length, and it is either a
hexagon or has length at least `10 + npCount C`. -/
theorem cycle_classify (C : GraphCycle (G13 r) k) :
    k % 2 = 0 ∧ ((k = 6 ∧ ∃ i j, ∀ s, ∃ t, C.vert s = .hx i j t) ∨ 10 + npCount C ≤ k) := by
  have heven : k % 2 = 0 :=
    Nat.even_iff.mp (even_of_coloring_two_cycle (G13Coloring r) C.hasSimpleCycle)
  refine ⟨heven, ?_⟩
  have hk0 := kcount_total C
  have hF1 := hexside_le C
  have hF2 := innerside_le C
  have hJ := jcut C
  have hI := icut C
  have hAB := ab_count C
  have hK1 := kcount_one C
  by_cases h1 : kcount C 1 = 0
  · by_cases h2 : kcount C 2 = 0
    · by_cases h3 : kcount C 3 = 0
      · left
        refine s0_case C (fun s => ?_)
        have := kind_le (C.vert s)
        have := kind_ne_of_kcount_zero C h1 s
        have := kind_ne_of_kcount_zero C h2 s
        have := kind_ne_of_kcount_zero C h3 s
        omega
      · exact (s3_case C h1 h2 h3).elim
    · by_cases h3 : kcount C 3 = 0
      · exact (s2_case C h1 h2 h3).elim
      · right; omega
  · by_cases h2 : kcount C 2 = 0
    · by_cases h3 : kcount C 3 = 0
      · exact (s1_case C h1 h2 h3).elim
      · right; omega
    · right; omega

theorem cyc_len (C : GraphCycle (G13 r) k) : k = 6 ∨ 10 ≤ k := by
  rcases (cycle_classify C).2 with ⟨h, _⟩ | h
  · exact Or.inl h
  · exact Or.inr (by omega)

theorem six_cycle_hex (C : GraphCycle (G13 r) 6) : ∃ i j, ∀ s, ∃ t, C.vert s = .hx i j t := by
  rcases (cycle_classify C).2 with ⟨_, h⟩ | h
  · exact h
  · exact absurd h (by omega)

/-- A hexagon `6`-cycle passes through all six vertices of its hexagon. -/
theorem hex_cover {C : GraphCycle (G13 r) 6} {i j : Fin r} (h : ∀ s, ∃ t, C.vert s = .hx i j t)
    (t0 : Fin 6) : ∃ s, C.vert s = .hx i j t0 := by
  choose tm htm using h
  have hinj : Function.Injective tm := fun a b hab => C.inj (by rw [htm a, htm b, hab])
  obtain ⟨s, hs⟩ := Finite.surjective_of_injective hinj t0
  exact ⟨s, by rw [htm s, hs]⟩

end Counting

end G13Fam

/-- **Cycle classification of `G₁₃(r)`** (`thm:families` (ii)): every cycle of `G₁₃(r)` has even
length and is either a hexagon `Q(i, j)` (length `6`, all vertices `q_t(i, j)`), or has length at
least `10 + npCount C`, where `npCount C` counts the vertices of the cycle inside a hexagon whose
two cycle neighbours are in a hexagon as well. -/
theorem G13_cycle_classify {r k : ℕ} (C : GraphCycle (G13 r) k) :
    Even k ∧ ((k = 6 ∧ ∃ i j, ∀ s, ∃ t, C.vert s = .hx i j t) ∨ 10 + G13Fam.npCount C ≤ k) :=
  ⟨Nat.even_iff.mpr (G13Fam.cycle_classify C).1, (G13Fam.cycle_classify C).2⟩

/-- Every cycle of `G₁₃(r)` has length `6` or at least `10` (`thm:families` (ii)). -/
theorem G13_cycle_length {r k : ℕ} (h : HasSimpleCycle (G13 r) k) : k = 6 ∨ 10 ≤ k := by
  obtain ⟨hk, c, hinj, hadj⟩ := h
  exact G13Fam.cyc_len ⟨hk, c, hinj, hadj⟩

/-- Every `6`-cycle of `G₁₃(r)` is a hexagon `Q(i, j)`. -/
theorem G13_six_cycle_hexagon {r : ℕ} (C : GraphCycle (G13 r) 6) :
    ∃ i j, ∀ s, ∃ t, C.vert s = .hx i j t :=
  G13Fam.six_cycle_hex C

/-- `G₁₃(r)` has no `4`-cycle (`thm:families` (ii)). -/
theorem G13_no_c4 {r : ℕ} : ¬ HasSimpleCycle (G13 r) 4 := fun h => by
  rcases G13_cycle_length h with h | h <;> omega

/-- `G₁₃(r)` has no `8`-cycle (`thm:families` (ii)). -/
theorem G13_no_c8 {r : ℕ} : ¬ HasSimpleCycle (G13 r) 8 := fun h => by
  rcases G13_cycle_length h with h | h <;> omega

theorem G13_cycleGraph4_free {r : ℕ} : (SimpleGraph.cycleGraph 4).Free (G13 r) := by
  intro h
  exact G13_no_c4 ((hasSimpleCycle_iff_isContained (G13 r) (k := 4) (by norm_num)).mpr h)

theorem G13_cycleGraph8_free {r : ℕ} : (SimpleGraph.cycleGraph 8).Free (G13 r) := by
  intro h
  exact G13_no_c8 ((hasSimpleCycle_iff_isContained (G13 r) (k := 8) (by norm_num)).mpr h)

/-- A `10`-cycle of `G₁₃(r)` passes through every hexagon it meets along an arc of length `1`:
every hexagon vertex of the cycle (`kind = 0`) has exactly one cycle neighbour that is a hexagon
vertex. -/
theorem G13_ten_cycle_arc {r : ℕ} (C : GraphCycle (G13 r) 10) (s : Fin 10)
    (hs : G13Fam.kind (C.vert s) = 0) :
    (G13Fam.kind (C.vert (cycPrev (G13Fam.cycPos C) s)) = 0 ∧
        G13Fam.kind (C.vert (cycNext (G13Fam.cycPos C) s)) ≠ 0) ∨
      (G13Fam.kind (C.vert (cycPrev (G13Fam.cycPos C) s)) ≠ 0 ∧
        G13Fam.kind (C.vert (cycNext (G13Fam.cycPos C) s)) = 0) := by
  have hnp : G13Fam.npCount C = 0 := by
    rcases (G13Fam.cycle_classify C).2 with ⟨h, _⟩ | h
    · omega
    · omega
  unfold G13Fam.npCount at hnp
  have h1 := (Finset.sum_eq_zero_iff.mp hnp) s (Finset.mem_univ _)
  have h2 := G13Fam.no_two_inner C s
  -- `split_ifs` closes the branch with `h1 : 1 = 0`; the other branch gives `hc`.
  split_ifs at h1 with hc
  by_cases hp : G13Fam.kind (C.vert (cycPrev (G13Fam.cycPos C) s)) = 0
  · exact Or.inl ⟨hp, fun hn => hc ⟨hp, hs, hn⟩⟩
  · exact Or.inr ⟨hp, Classical.byContradiction fun hn => h2 ⟨hp, hs, hn⟩⟩

/-! ### Thetas, figure-eights and dumbbells -/

namespace G13Fam

section PathTools

variable {V : Type*} {G : SimpleGraph V}

/-- The vertex of a path at a natural-number position (the last vertex beyond the end). -/
def pvert {l : ℕ} (P : GraphPath G l) (n : ℕ) : V :=
  if h : n ≤ l then P.vert ⟨n, by omega⟩ else P.vert (Fin.last l)

theorem pvert_of_le {l n : ℕ} (P : GraphPath G l) (h : n ≤ l) :
    pvert P n = P.vert ⟨n, by omega⟩ := by
  unfold pvert
  rw [dite_eq_left h]

theorem pvert_fin {l : ℕ} (P : GraphPath G l) (i : Fin (l + 1)) : pvert P i.val = P.vert i := by
  have h := pvert_of_le (n := i.val) P (by have := i.isLt; omega)
  exact h

theorem pvert_zero {l : ℕ} (P : GraphPath G l) : pvert P 0 = P.vert 0 := by
  have h := pvert_fin P 0
  simpa using h

theorem pvert_last {l : ℕ} (P : GraphPath G l) : pvert P l = P.vert (Fin.last l) :=
  pvert_fin P (Fin.last l)

theorem pvert_adj {l n : ℕ} (P : GraphPath G l) (h : n < l) :
    G.Adj (pvert P n) (pvert P (n + 1)) := by
  rw [pvert_of_le (n := n) P (by omega), pvert_of_le (n := n + 1) P (by omega)]
  exact P.adj ⟨n, h⟩

theorem pvert_inj {l n m : ℕ} (P : GraphPath G l) (hn : n ≤ l) (hm : m ≤ l)
    (h : pvert P n = pvert P m) : n = m := by
  rw [pvert_of_le (n := n) P hn, pvert_of_le (n := m) P hm] at h
  exact congrArg Fin.val (P.inj h)

/-- Two paths with the same ends that meet only at their ends. -/
def TwoP {x y : ℕ} (X : GraphPath G x) (Y : GraphPath G y) : Prop :=
  X.vert 0 = Y.vert 0 ∧ X.vert (Fin.last x) = Y.vert (Fin.last y) ∧
    ∀ i j, X.vert i = Y.vert j → (i = 0 ∧ j = 0) ∨ (i = Fin.last x ∧ j = Fin.last y)

theorem twoP_symm {x y : ℕ} {X : GraphPath G x} {Y : GraphPath G y} (h : TwoP X Y) :
    TwoP Y X := by
  obtain ⟨h0, h1, hd⟩ := h
  refine ⟨h0.symm, h1.symm, fun i j hij => ?_⟩
  rcases hd j i hij.symm with ⟨a, b⟩ | ⟨a, b⟩
  · exact Or.inl ⟨b, a⟩
  · exact Or.inr ⟨b, a⟩

theorem twoP_pv {x y : ℕ} {X : GraphPath G x} {Y : GraphPath G y} (h : TwoP X Y) {n m : ℕ}
    (hn : n ≤ x) (hm : m ≤ y) (he : pvert X n = pvert Y m) :
    (n = 0 ∧ m = 0) ∨ (n = x ∧ m = y) := by
  rw [pvert_of_le (n := n) X hn, pvert_of_le (n := m) Y hm] at he
  rcases h.2.2 _ _ he with ⟨a, b⟩ | ⟨a, b⟩
  · exact Or.inl ⟨by simpa using congrArg Fin.val a, by simpa using congrArg Fin.val b⟩
  · exact Or.inr ⟨by simpa using congrArg Fin.val a, by simpa using congrArg Fin.val b⟩

/-- The closed walk formed by two paths `X`, `Y` with the same ends: position `s ≤ x` is `X_s`,
position `s > x` is `Y_{x + y - s}`. -/
def pcv {x y : ℕ} (X : GraphPath G x) (Y : GraphPath G y) (s : ℕ) : V :=
  if s ≤ x then pvert X s else pvert Y (x + y - s)

theorem pcv_inj {x y : ℕ} {X : GraphPath G x} {Y : GraphPath G y} (hXY : TwoP X Y) {s t : ℕ}
    (hs : s < x + y) (ht : t < x + y) (h : pcv X Y s = pcv X Y t) : s = t := by
  unfold pcv at h
  by_cases h1 : s ≤ x
  · by_cases h2 : t ≤ x
    · rw [ite_eq_left h1, ite_eq_left h2] at h
      exact pvert_inj X h1 h2 h
    · rw [ite_eq_left h1, ite_eq_right h2] at h
      rcases twoP_pv hXY h1 (by omega : x + y - t ≤ y) h with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
  · by_cases h2 : t ≤ x
    · rw [ite_eq_right h1, ite_eq_left h2] at h
      rcases twoP_pv hXY h2 (by omega : x + y - s ≤ y) h.symm with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
    · rw [ite_eq_right h1, ite_eq_right h2] at h
      have := pvert_inj Y (by omega : x + y - s ≤ y) (by omega : x + y - t ≤ y) h
      omega

theorem pcv_adj {x y : ℕ} {X : GraphPath G x} {Y : GraphPath G y} (hXY : TwoP X Y)
    (hy : 1 ≤ y) {s : ℕ} (hs : s < x + y) :
    G.Adj (pcv X Y s) (pcv X Y ((s + 1) % (x + y))) := by
  have e0 : pvert X 0 = pvert Y 0 := by rw [pvert_zero, pvert_zero]; exact hXY.1
  have e1 : pvert X x = pvert Y y := by rw [pvert_last, pvert_last]; exact hXY.2.1
  unfold pcv
  by_cases hw : s + 1 < x + y
  · rw [Nat.mod_eq_of_lt hw]
    by_cases h1 : s < x
    · rw [ite_eq_left (by omega : s ≤ x), ite_eq_left (by omega : s + 1 ≤ x)]
      exact pvert_adj X h1
    · by_cases h2 : s = x
      · rw [ite_eq_left (by omega : s ≤ x), ite_eq_right (by omega : ¬ s + 1 ≤ x), h2, e1,
          show x + y - (x + 1) = y - 1 by omega]
        have h := pvert_adj Y (by omega : y - 1 < y)
        rw [show y - 1 + 1 = y by omega] at h
        exact h.symm
      · rw [ite_eq_right (by omega : ¬ s ≤ x), ite_eq_right (by omega : ¬ s + 1 ≤ x)]
        have h := pvert_adj Y (by omega : x + y - (s + 1) < y)
        rw [show x + y - (s + 1) + 1 = x + y - s by omega] at h
        exact h.symm
  · have hw' : s + 1 = x + y := by omega
    rw [hw', Nat.mod_self, ite_eq_left (Nat.zero_le x), e0]
    have h := pvert_adj Y (by omega : 0 < y)
    by_cases h1 : s ≤ x
    · rw [ite_eq_left h1, show s = x by omega, e1]
      rw [show 0 + 1 = y by omega] at h
      exact h.symm
    · rw [ite_eq_right h1, show x + y - s = 1 by omega]
      exact h.symm

/-- The cycle of length `x + y` formed by two paths with the same ends that meet only at their
ends. -/
def pathCyc {x y : ℕ} (X : GraphPath G x) (Y : GraphPath G y) (hXY : TwoP X Y) (hx : 1 ≤ x)
    (hy : 1 ≤ y) (h2 : 2 ≤ x ∨ 2 ≤ y) : GraphCycle G (x + y) where
  three_le := by omega
  vert s := pcv X Y s.val
  inj a b h := Fin.ext (pcv_inj hXY a.isLt b.isLt h)
  adj s := pcv_adj hXY hy s.isLt

theorem pathCyc_vert_le {x y : ℕ} (X : GraphPath G x) (Y : GraphPath G y) (hXY : TwoP X Y)
    (hx : 1 ≤ x) (hy : 1 ≤ y) (h2 : 2 ≤ x ∨ 2 ≤ y) (m : ℕ) (hm : m ≤ x) (hlt : m < x + y) :
    (pathCyc X Y hXY hx hy h2).vert ⟨m, hlt⟩ = pvert X m := by
  show pcv X Y m = pvert X m
  unfold pcv
  rw [ite_eq_left hm]

theorem pathCyc_mem_Y {x y : ℕ} (X : GraphPath G x) (Y : GraphPath G y) (hXY : TwoP X Y)
    (hx : 1 ≤ x) (hy : 1 ≤ y) (h2 : 2 ≤ x ∨ 2 ≤ y) (m : ℕ) (hm : m ≤ y) :
    ∃ s, pvert Y m = (pathCyc X Y hXY hx hy h2).vert s := by
  by_cases h0 : m = 0
  · refine ⟨⟨0, by omega⟩, ?_⟩
    rw [pathCyc_vert_le X Y hXY hx hy h2 0 (Nat.zero_le _) (by omega), h0, pvert_zero,
      pvert_zero]
    exact hXY.1.symm
  · refine ⟨⟨x + y - m, by omega⟩, ?_⟩
    show pvert Y m = pcv X Y (x + y - m)
    unfold pcv
    by_cases hc : x + y - m ≤ x
    · rw [ite_eq_left hc, show m = y by omega, show x + y - y = x by omega, pvert_last,
        pvert_last]
      exact hXY.2.1.symm
    · rw [ite_eq_right hc, show x + y - (x + y - m) = m by omega]

/-- An injective map into a finset gives a lower bound on its size. -/
theorem card_le_of_inj {α : Type*} [Fintype α] (g : α → V) (hg : Function.Injective g)
    (T : Finset V) (hT : ∀ a, g a ∈ T) : Fintype.card α ≤ T.card := by
  have h := Fintype.card_le_of_injective (fun a => (⟨g a, hT a⟩ : T))
    (fun a b hab => hg (congrArg Subtype.val hab))
  simpa using h

/-- The vertices of three paths, listing their two common ends once. -/
def tri {x y z : ℕ} (X : GraphPath G x) (Y : GraphPath G y) (Z : GraphPath G z) :
    Fin (x + 1) ⊕ Fin (y - 1) ⊕ Fin (z - 1) → V
  | .inl i => pvert X i.val
  | .inr (.inl j) => pvert Y (j.val + 1)
  | .inr (.inr q) => pvert Z (q.val + 1)

/-- Three paths with common ends, pairwise meeting only at their ends, have
`x + y + z - 1` vertices together. -/
theorem three_path_card {x y z : ℕ} (X : GraphPath G x) (Y : GraphPath G y)
    (Z : GraphPath G z) (hXY : TwoP X Y) (hXZ : TwoP X Z) (hYZ : TwoP Y Z) (hy : 1 ≤ y)
    (hz : 1 ≤ z) (T : Finset V) (hX : ∀ m, m ≤ x → pvert X m ∈ T)
    (hY : ∀ m, m ≤ y → pvert Y m ∈ T) (hZ : ∀ m, m ≤ z → pvert Z m ∈ T) :
    x + y + z - 1 ≤ T.card := by
  have hinj : Function.Injective (tri X Y Z) := by
    rintro (i | j | q) (i' | j' | q') h <;> simp only [tri] at h
    · exact congrArg Sum.inl (Fin.ext (pvert_inj X (by omega) (by omega) h))
    · rcases twoP_pv hXY (by omega) (by omega) h with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
    · rcases twoP_pv hXZ (by omega) (by omega) h with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
    · rcases twoP_pv hXY (by omega) (by omega) h.symm with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
    · have := pvert_inj Y (by omega) (by omega) h
      exact congrArg (fun w => Sum.inr (Sum.inl w)) (Fin.ext (by omega))
    · rcases twoP_pv hYZ (by omega) (by omega) h with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
    · rcases twoP_pv hXZ (by omega) (by omega) h.symm with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
    · rcases twoP_pv hYZ (by omega) (by omega) h.symm with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
    · have := pvert_inj Z (by omega) (by omega) h
      exact congrArg (fun w => Sum.inr (Sum.inr w)) (Fin.ext (by omega))
  have hmem : ∀ a, tri X Y Z a ∈ T := by
    rintro (i | j | q)
    · exact hX _ (by omega)
    · exact hY _ (by omega)
    · exact hZ _ (by omega)
  have h := card_le_of_inj (tri X Y Z) hinj T hmem
  simp only [Fintype.card_sum, Fintype.card_fin] at h
  omega

/-- The path traced by an injective vertex sequence of a graph `H` under a homomorphism
`H →g G` with injective underlying map. -/
def mapPath {W : Type*} {H : SimpleGraph W} {l : ℕ} (f : H →g G) (hf : Function.Injective f)
    (v : Fin (l + 1) → W) (hv : Function.Injective v)
    (ha : ∀ i : Fin l, H.Adj (v i.castSucc) (v i.succ)) : GraphPath G l :=
  ⟨fun i => f (v i), hf.comp hv, fun i => f.map_adj (ha i)⟩

end PathTools

section G13Shapes

variable {r : ℕ}

/-- The vertex set of the hexagon `Q(i, j)`. -/
def hexSet (i j : Fin r) : Finset (G13Vert r) :=
  Finset.univ.image (fun t : Fin 6 => G13Vert.hx i j t)

theorem hexSet_card (i j : Fin r) : (hexSet i j).card ≤ 6 := by
  unfold hexSet
  exact Finset.card_image_le.trans (by simp)

theorem mem_hexSet {i j : Fin r} {v : G13Vert r} (h : ∃ t, v = .hx i j t) : v ∈ hexSet i j := by
  obtain ⟨t, rfl⟩ := h
  exact Finset.mem_image_of_mem _ (Finset.mem_univ t)

theorem hex_kind {i j : Fin r} {v : G13Vert r} (h : ∃ t, v = .hx i j t) : kind v = 0 := by
  obtain ⟨t, rfl⟩ := h
  rfl

theorem npCount_pos {k : ℕ} (C : GraphCycle (G13 r) k) (s : Fin k)
    (h1 : kind (C.vert (cycPrev (cycPos C) s)) = 0) (h2 : kind (C.vert s) = 0)
    (h3 : kind (C.vert (cycNext (cycPos C) s)) = 0) : 1 ≤ npCount C := by
  by_contra hcon
  have h0 : npCount C = 0 := by omega
  unfold npCount at h0
  have := (Finset.sum_eq_zero_iff.mp h0) s (Finset.mem_univ _)
  rw [ite_eq_left ⟨h1, h2, h3⟩] at this
  exact one_ne_zero this

theorem cycPrev_one {n : ℕ} (hn : 0 < n) (h1 : 1 < n) : cycPrev hn ⟨1, h1⟩ = ⟨0, hn⟩ := by
  ext
  show (1 + n - 1) % n = 0
  rw [show 1 + n - 1 = n by omega, Nat.mod_self]

theorem cycNext_one {n : ℕ} (hn : 0 < n) (h1 : 1 < n) (h2 : 2 < n) :
    cycNext hn ⟨1, h1⟩ = ⟨2, h2⟩ := by
  ext
  show (1 + 1) % n = 2
  exact Nat.mod_eq_of_lt h2

/-- What the cycle classification says about the cycle formed by two paths `X`, `Y` with the same
ends meeting only at their ends: either it is a hexagon containing both paths, or it has length
at least `10`, and at least `12` when the first three vertices of `X` lie in hexagons. -/
theorem twoPath_summary {x y : ℕ} (X : GraphPath (G13 r) x) (Y : GraphPath (G13 r) y)
    (hXY : TwoP X Y) (hx : 1 ≤ x) (hy : 1 ≤ y) (h2 : 2 ≤ x ∨ 2 ≤ y) :
    (x + y = 6 ∧ ∃ i j : Fin r, (∀ m, m ≤ x → ∃ t, pvert X m = .hx i j t) ∧
      (∀ m, m ≤ y → ∃ t, pvert Y m = .hx i j t)) ∨
    (10 ≤ x + y ∧ (2 ≤ x → kind (pvert X 0) = 0 → kind (pvert X 1) = 0 →
      kind (pvert X 2) = 0 → 12 ≤ x + y)) := by
  obtain ⟨hev, hcl⟩ := cycle_classify (pathCyc X Y hXY hx hy h2)
  rcases hcl with ⟨h6, i, j, hall⟩ | hge
  · left
    refine ⟨h6, i, j, fun m hm => ?_, fun m hm => ?_⟩
    · obtain ⟨t, ht⟩ := hall ⟨m, by omega⟩
      exact ⟨t, (pathCyc_vert_le X Y hXY hx hy h2 m hm (by omega)).symm.trans ht⟩
    · obtain ⟨s, hs⟩ := pathCyc_mem_Y X Y hXY hx hy h2 m hm
      obtain ⟨t, ht⟩ := hall s
      exact ⟨t, hs.trans ht⟩
  · right
    refine ⟨by omega, fun hx2 k0 k1 k2 => ?_⟩
    have hp := npCount_pos (pathCyc X Y hXY hx hy h2) ⟨1, by omega⟩
      (by
        rw [cycPrev_one (n := x + y) (by omega) (by omega),
          pathCyc_vert_le X Y hXY hx hy h2 0 (Nat.zero_le _) (by omega)]
        exact k0)
      (by
        rw [pathCyc_vert_le X Y hXY hx hy h2 1 (by omega) (by omega)]
        exact k1)
      (by
        rw [cycNext_one (n := x + y) (by omega) (by omega) (by omega),
          pathCyc_vert_le X Y hXY hx hy h2 2 hx2 (by omega)]
        exact k2)
    omega

/-- If two of the three paths of a theta form a hexagon, the third has at least `9` edges. -/
theorem theta_hex {x y z : ℕ} (X : GraphPath (G13 r) x) (Y : GraphPath (G13 r) y)
    (Z : GraphPath (G13 r) z) (hXY : TwoP X Y) (hXZ : TwoP X Z) (hYZ : TwoP Y Z)
    (hx : 1 ≤ x) (hy : 1 ≤ y) (hz : 1 ≤ z) (h1 : 2 ≤ x ∨ 2 ≤ y) (h2 : 2 ≤ x ∨ 2 ≤ z)
    (h3 : 2 ≤ y ∨ 2 ≤ z) (h6 : x + y = 6) : 9 ≤ z := by
  rcases twoPath_summary X Y hXY hx hy h1 with ⟨-, i, j, hXh, hYh⟩ | ⟨h10, -⟩
  swap
  · omega
  have hcard : ∀ (i' j' : Fin r) (v : G13Vert r), (∃ t, v = .hx i j t) →
      (∃ t, v = .hx i' j' t) → (∀ m, m ≤ z → ∃ t, pvert Z m = .hx i' j' t) →
      x + y + z ≤ 7 := by
    intro i' j' v hv1 hv2 hZ'
    obtain ⟨t1, ht1⟩ := hv1
    obtain ⟨t2, ht2⟩ := hv2
    rw [ht1] at ht2
    obtain ⟨hi, hj, -⟩ := G13Vert.hx.inj ht2
    rw [← hi, ← hj] at hZ'
    have hc := three_path_card X Y Z hXY hXZ hYZ hy hz (hexSet i j)
      (fun m hm => mem_hexSet (hXh m hm)) (fun m hm => mem_hexSet (hYh m hm))
      (fun m hm => mem_hexSet (hZ' m hm))
    have h6' := hexSet_card i j
    omega
  have kX : ∀ m, m ≤ x → kind (pvert X m) = 0 := fun m hm => hex_kind (hXh m hm)
  have kY : ∀ m, m ≤ y → kind (pvert Y m) = 0 := fun m hm => hex_kind (hYh m hm)
  have hA : 10 ≤ x + z ∧ (2 ≤ x → 12 ≤ x + z) := by
    rcases twoPath_summary X Z hXZ hx hz h2 with ⟨hxz, i', j', hX', hZ'⟩ | ⟨h10, h12⟩
    · have := hcard i' j' (pvert X 0) (hXh 0 (Nat.zero_le _)) (hX' 0 (Nat.zero_le _)) hZ'
      omega
    · exact ⟨h10, fun hx2 => h12 hx2 (kX 0 (by omega)) (kX 1 (by omega)) (kX 2 hx2)⟩
  have hB : 10 ≤ y + z ∧ (2 ≤ y → 12 ≤ y + z) := by
    rcases twoPath_summary Y Z hYZ hy hz h3 with ⟨hyz, i', j', hY', hZ'⟩ | ⟨h10, h12⟩
    · have := hcard i' j' (pvert Y 0) (hYh 0 (Nat.zero_le _)) (hY' 0 (Nat.zero_le _)) hZ'
      omega
    · exact ⟨h10, fun hy2 => h12 hy2 (kY 0 (by omega)) (kY 1 (by omega)) (kY 2 hy2)⟩
  omega

/-- The three paths of a theta in `G₁₃(r)` have at least `15` edges together. -/
theorem theta_sum {a b c : ℕ} (P : GraphPath (G13 r) a) (Q : GraphPath (G13 r) b)
    (R : GraphPath (G13 r) c) (hPQ : TwoP P Q) (hPR : TwoP P R) (hQR : TwoP Q R)
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (h1 : 2 ≤ a ∨ 2 ≤ b) (h2 : 2 ≤ a ∨ 2 ≤ c)
    (h3 : 2 ≤ b ∨ 2 ≤ c) : 15 ≤ a + b + c := by
  have e1 : a + b = 6 ∨ 10 ≤ a + b := by
    rcases twoPath_summary P Q hPQ ha hb h1 with h | h
    · exact Or.inl h.1
    · exact Or.inr h.1
  have e2 : a + c = 6 ∨ 10 ≤ a + c := by
    rcases twoPath_summary P R hPR ha hc h2 with h | h
    · exact Or.inl h.1
    · exact Or.inr h.1
  have e3 : b + c = 6 ∨ 10 ≤ b + c := by
    rcases twoPath_summary Q R hQR hb hc h3 with h | h
    · exact Or.inl h.1
    · exact Or.inr h.1
  have t1 : a + b = 6 → 9 ≤ c := theta_hex P Q R hPQ hPR hQR ha hb hc h1 h2 h3
  have t2 : a + c = 6 → 9 ≤ b :=
    theta_hex P R Q hPR hPQ (twoP_symm hQR) ha hc hb h2 h1 h3.symm
  have t3 : b + c = 6 → 9 ≤ a :=
    theta_hex Q R P hQR (twoP_symm hPQ) (twoP_symm hPR) hb hc ha h3 h1.symm h2.symm
  omega

theorem theta_card {S : Finset (G13Vert r)} (h : HasThetaIn (G13 r) S) : 14 ≤ S.card := by
  obtain ⟨a, b, c, P, Q, R, ha, hb, hc, h1, h2, h3, e1, e2, e3, e4, dPQ, dPR, dQR, mP, mQ,
    mR⟩ := h
  have hPQ : TwoP P Q := ⟨e1, e3, dPQ⟩
  have hPR : TwoP P R := ⟨e2, e4, dPR⟩
  have hQR : TwoP Q R := ⟨e1.symm.trans e2, e3.symm.trans e4, dQR⟩
  have hsum := theta_sum P Q R hPQ hPR hQR ha hb hc h1 h2 h3
  have hcard := three_path_card P Q R hPQ hPR hQR hb hc S
    (fun m hm => by rw [pvert_of_le (n := m) P hm]; exact mP _)
    (fun m hm => by rw [pvert_of_le (n := m) Q hm]; exact mQ _)
    (fun m hm => by rw [pvert_of_le (n := m) R hm]; exact mR _)
  omega

theorem eight_card {S : Finset (G13Vert r)} (h : HasEightIn (G13 r) S) : 13 ≤ S.card := by
  obtain ⟨k1, k2, C1, C2, i0, j0, hcom, huniq, m1, m2⟩ := h
  have hA : (Finset.univ.image C1.vert).card = k1 := by
    rw [Finset.card_image_of_injective _ C1.inj]
    simp
  have hB : (Finset.univ.image C2.vert).card = k2 := by
    rw [Finset.card_image_of_injective _ C2.inj]
    simp
  have hI : (Finset.univ.image C1.vert ∩ Finset.univ.image C2.vert).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro u hu v hv
    rw [Finset.mem_inter, Finset.mem_image, Finset.mem_image] at hu hv
    obtain ⟨⟨a1, -, rfl⟩, ⟨b1, -, hb1⟩⟩ := hu
    obtain ⟨⟨a2, -, rfl⟩, ⟨b2, -, hb2⟩⟩ := hv
    rw [(huniq a1 b1 hb1.symm).1, (huniq a2 b2 hb2.symm).1]
  have hU := Finset.card_union_add_card_inter (Finset.univ.image C1.vert)
    (Finset.univ.image C2.vert)
  have hS : (Finset.univ.image C1.vert ∪ Finset.univ.image C2.vert).card ≤ S.card := by
    apply Finset.card_le_card
    intro v hv
    rw [Finset.mem_union, Finset.mem_image, Finset.mem_image] at hv
    rcases hv with ⟨a, -, rfl⟩ | ⟨b, -, rfl⟩
    · exact m1 a
    · exact m2 b
  have l1 := cyc_len C1
  have l2 := cyc_len C2
  by_cases h66 : k1 = 6 ∧ k2 = 6
  · exfalso
    obtain ⟨rfl, rfl⟩ := h66
    obtain ⟨i, j, hC1⟩ := six_cycle_hex C1
    obtain ⟨i', j', hC2⟩ := six_cycle_hex C2
    obtain ⟨t1, ht1⟩ := hC1 i0
    obtain ⟨t2, ht2⟩ := hC2 j0
    rw [hcom, ht2] at ht1
    obtain ⟨hi, hj, -⟩ := G13Vert.hx.inj ht1
    have hex1 : ∃ j1 : Fin 6, j1 ≠ j0 := by
      by_cases hz : j0 = 0
      · exact ⟨1, by rw [hz]; decide⟩
      · exact ⟨0, fun e => hz e.symm⟩
    obtain ⟨j1, hj1⟩ := hex1
    obtain ⟨t3, ht3⟩ := hC2 j1
    rw [hi, hj] at ht3
    obtain ⟨s, hs⟩ := hex_cover hC1 t3
    exact hj1 (huniq s j1 (hs.trans ht3.symm)).2
  · omega

theorem dumbbell_card {S : Finset (G13Vert r)} (h : HasDumbbellIn (G13 r) S) :
    13 ≤ S.card := by
  obtain ⟨k1, k2, l, C1, C2, P, hl, hdisj, h0, hlast, hin, m1, m2, mP⟩ := h
  have l1 := cyc_len C1
  have l2 := cyc_len C2
  by_cases h66 : k1 = 6 ∧ k2 = 6
  · obtain ⟨rfl, rfl⟩ := h66
    obtain ⟨i, j, hC1⟩ := six_cycle_hex C1
    obtain ⟨i', j', hC2⟩ := six_cycle_hex C2
    have hsite : ¬ (i.val = i'.val ∧ j.val = j'.val) := by
      rintro ⟨hi, hj⟩
      obtain ⟨s1, hs1⟩ := hex_cover hC1 0
      obtain ⟨s2, hs2⟩ := hex_cover hC2 0
      apply hdisj s1 s2
      rw [hs1, hs2, Fin.ext hi, Fin.ext hj]
    have hl2 : 2 ≤ l := by
      by_contra hcon
      have hl1 : l = 1 := by omega
      subst hl1
      obtain ⟨s1, hs1⟩ := h0
      obtain ⟨s2, hs2⟩ := hlast
      have hadj : (G13 r).Adj (P.vert 0) (P.vert (Fin.last 1)) := P.adj 0
      obtain ⟨t1, ht1⟩ := hC1 s1
      obtain ⟨t2, ht2⟩ := hC2 s2
      rw [← hs1, ← hs2, ht1, ht2] at hadj
      simp only [adj_hx_hx] at hadj
      exact hsite ⟨hadj.1, hadj.2.1⟩
    have hv := hin ⟨1, by omega⟩ (by show (0 : ℕ) < 1; omega) (by show 1 < l; omega)
    have hinj : Function.Injective
        (Sum.elim C1.vert (Sum.elim C2.vert (fun _ : Unit => P.vert ⟨1, by omega⟩))) := by
      rintro (a | b | ⟨⟩) (a' | b' | ⟨⟩) h <;> simp only [Sum.elim_inl, Sum.elim_inr] at h
      · exact congrArg Sum.inl (C1.inj h)
      · exact (hdisj a b' h).elim
      · exact (hv.1 ⟨a, h⟩).elim
      · exact (hdisj a' b h.symm).elim
      · exact congrArg (fun w => Sum.inr (Sum.inl w)) (C2.inj h)
      · exact (hv.2 ⟨b, h⟩).elim
      · exact (hv.1 ⟨a', h.symm⟩).elim
      · exact (hv.2 ⟨b', h.symm⟩).elim
      · rfl
    have hc := card_le_of_inj _ hinj S (by
      rintro (a | b | ⟨⟩)
      · exact m1 a
      · exact m2 b
      · exact mP _)
    simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_unit] at hc
    omega
  · have hinj : Function.Injective (Sum.elim C1.vert C2.vert) := by
      rintro (a | b) (a' | b') h <;> simp only [Sum.elim_inl, Sum.elim_inr] at h
      · exact congrArg Sum.inl (C1.inj h)
      · exact (hdisj a b' h).elim
      · exact (hdisj a' b h.symm).elim
      · exact congrArg Sum.inr (C2.inj h)
    have hc := card_le_of_inj _ hinj S (by
      rintro (a | b)
      · exact m1 a
      · exact m2 b)
    simp only [Fintype.card_sum, Fintype.card_fin] at hc
    omega

/-- The vertex sequence `0, 2, 1` of the first path of `θ(2,4,8)`. -/
def t248P : Fin 3 → Fin 13 := ![0, 2, 1]

/-- The vertex sequence `0, 3, 4, 5, 1` of the second path of `θ(2,4,8)`. -/
def t248Q : Fin 5 → Fin 13 := ![0, 3, 4, 5, 1]

/-- The vertex sequence `0, 6, …, 12, 1` of the third path of `θ(2,4,8)`. -/
def t248R : Fin 9 → Fin 13 := ![0, 6, 7, 8, 9, 10, 11, 12, 1]

theorem t248P_inj : Function.Injective t248P := by decide
theorem t248Q_inj : Function.Injective t248Q := by decide
theorem t248R_inj : Function.Injective t248R := by decide

theorem t248P_adj : ∀ i : Fin 2, theta248Graph.Adj (t248P i.castSucc) (t248P i.succ) := by
  decide
theorem t248Q_adj : ∀ i : Fin 4, theta248Graph.Adj (t248Q i.castSucc) (t248Q i.succ) := by
  decide
theorem t248R_adj : ∀ i : Fin 8, theta248Graph.Adj (t248R i.castSucc) (t248R i.succ) := by
  decide

theorem t248PQ : ∀ i j, t248P i = t248Q j →
    (i = 0 ∧ j = 0) ∨ (i = Fin.last 2 ∧ j = Fin.last 4) := by decide
theorem t248PR : ∀ i j, t248P i = t248R j →
    (i = 0 ∧ j = 0) ∨ (i = Fin.last 2 ∧ j = Fin.last 8) := by decide
theorem t248QR : ∀ i j, t248Q i = t248R j →
    (i = 0 ∧ j = 0) ∨ (i = Fin.last 4 ∧ j = Fin.last 8) := by decide

end G13Shapes

end G13Fam

/-- Every theta graph in `G₁₃(r)` has at least `14` vertices (`thm:families` (ii)): if two of its
paths form a hexagon the third has at least `9` edges, and otherwise every pair of paths forms a
cycle of length at least `10`. -/
theorem G13_theta_card {r : ℕ} {S : Finset (G13Vert r)} (h : HasThetaIn (G13 r) S) :
    14 ≤ S.card :=
  G13Fam.theta_card h

/-- Every theta graph, figure-eight and dumbbell in `G₁₃(r)` has at least `13` vertices
(`thm:families` (ii); combined with `lem:bicyclic` this gives the twelve-vertex property). -/
theorem G13_witness_card {r : ℕ} {S : Finset (G13Vert r)} (h : BicyclicWitness (G13 r) S) :
    13 ≤ S.card := by
  rcases h with h | h | h
  · have := G13_theta_card h
    omega
  · exact G13Fam.eight_card h
  · exact G13Fam.dumbbell_card h

/-- `G₁₃(r)` contains no copy of `θ(2,4,8)` (`thm:families` (ii)): a copy would be a theta on
`13` vertices. -/
theorem G13_theta248_free {r : ℕ} : theta248Graph.Free (G13 r) := by
  rintro ⟨f⟩
  have hth : HasThetaIn (G13 r) (Finset.univ.image f.toHom) := by
    refine ⟨2, 4, 8,
      G13Fam.mapPath f.toHom f.injective G13Fam.t248P G13Fam.t248P_inj G13Fam.t248P_adj,
      G13Fam.mapPath f.toHom f.injective G13Fam.t248Q G13Fam.t248Q_inj G13Fam.t248Q_adj,
      G13Fam.mapPath f.toHom f.injective G13Fam.t248R G13Fam.t248R_inj G13Fam.t248R_adj,
      by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact congrArg f.toHom (by decide : G13Fam.t248P 0 = G13Fam.t248Q 0)
    · exact congrArg f.toHom (by decide : G13Fam.t248P 0 = G13Fam.t248R 0)
    · exact congrArg f.toHom
        (by decide : G13Fam.t248P (Fin.last 2) = G13Fam.t248Q (Fin.last 4))
    · exact congrArg f.toHom
        (by decide : G13Fam.t248P (Fin.last 2) = G13Fam.t248R (Fin.last 8))
    · exact fun i j h => G13Fam.t248PQ i j
        (f.injective (a₁ := G13Fam.t248P i) (a₂ := G13Fam.t248Q j) h)
    · exact fun i j h => G13Fam.t248PR i j
        (f.injective (a₁ := G13Fam.t248P i) (a₂ := G13Fam.t248R j) h)
    · exact fun i j h => G13Fam.t248QR i j
        (f.injective (a₁ := G13Fam.t248Q i) (a₂ := G13Fam.t248R j) h)
    · exact fun i => Finset.mem_image_of_mem f.toHom (Finset.mem_univ (G13Fam.t248P i))
    · exact fun i => Finset.mem_image_of_mem f.toHom (Finset.mem_univ (G13Fam.t248Q i))
    · exact fun i => Finset.mem_image_of_mem f.toHom (Finset.mem_univ (G13Fam.t248R i))
  have h14 := G13_theta_card hth
  have h13 : (Finset.univ.image f.toHom).card ≤ 13 := Finset.card_image_le.trans (by simp)
  omega

/-- **`thm:families` (ii), as far as it is formalized here.** The paper states: "For every
`r ≥ 2` the graph `G13(r)` is a connected bipartite plane graph of minimum degree at least `2`
with `n = 10r² − 5r + 1` vertices and `m = 13r² − 9r + 2` edges. It contains no `4`-cycle, no
`8`-cycle and no `θ(2,4,8)`, and every connected subgraph of it on at most `12` vertices has at
most one cycle. [...] `m/n` tends to `13/10` for `G13(r)`."

Clauses covered: connected, bipartite, minimum degree at least `2`, the vertex count `n`, the
edge count `m`, no `4`-cycle and no `8`-cycle (as `cycleGraph`-freeness), no `θ(2,4,8)`, every
cycle has length `6` or at least `10`, every theta graph, figure-eight and dumbbell has at least
`13` vertices (the input that `lem:bicyclic` turns into the twelve-vertex property), and the
limit `m/n → 13/10`. Not covered here: planarity ("plane"), and the final step from
`G13_witness_card` to the twelve-vertex property, which is `lem:bicyclic`. -/
theorem paper_family_G13 {r : ℕ} (hr : 2 ≤ r) :
    (G13 r).Connected ∧ (G13 r).IsBipartite ∧ MinDegreeTwo (G13 r) ∧
    Fintype.card (G13Vert r) = 10 * r ^ 2 - 5 * r + 1 ∧
    (G13 r).edgeFinset.card = 13 * r ^ 2 - 9 * r + 2 ∧
    (SimpleGraph.cycleGraph 4).Free (G13 r) ∧ (SimpleGraph.cycleGraph 8).Free (G13 r) ∧
    theta248Graph.Free (G13 r) ∧
    (∀ k, HasSimpleCycle (G13 r) k → k = 6 ∨ 10 ≤ k) ∧
    (∀ S : Finset (G13Vert r), BicyclicWitness (G13 r) S → 13 ≤ S.card) ∧
    Filter.Tendsto
      (fun n : ℕ => ((13 * n ^ 2 - 9 * n + 2 : ℕ) : ℝ) / ((10 * n ^ 2 - 5 * n + 1 : ℕ) : ℝ))
      Filter.atTop (nhds (13 / 10)) :=
  ⟨connected_G13 (by omega), isBipartite_G13 r, minDegreeTwo_G13 r, card_G13Vert hr,
    card_edges_G13 hr, G13_cycleGraph4_free, G13_cycleGraph8_free, G13_theta248_free,
    fun _ h => G13_cycle_length h, fun _ h => G13_witness_card h, tendsto_G13⟩

end ConwayThrackle
