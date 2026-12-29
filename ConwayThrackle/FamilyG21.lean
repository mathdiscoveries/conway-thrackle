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
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The family `G₂₁(r)` and the brick wall `W_r` (`thm_families` (i), `lem_wall`)

This module formalizes part (i) of Theorem `thm:families` of the paper and Lemma `lem:wall`.

**Encoding.** A point of the brick wall `W_r` is a pair `(x, y)` of natural numbers with
`x ≤ 6r + 1`, `y ≤ 2r`, other than `(6r + 1, 0)` and `(0, 2r)` (`WallPt`). The wall is empty
at `r = 0`. For `r ≥ 1`, line `0` holds `0 ≤ x ≤ 6r`, line `2r` holds `1 ≤ x ≤ 6r + 1`, and every
line strictly between holds `0 ≤ x ≤ 6r + 1`. Two points are adjacent in `W_r` when they are horizontal neighbours
`(x, y)`, `(x + 1, y)`, or vertical neighbours `(x, y)`, `(x, y + 1)` with `x + y` even; these
are exactly the edges of the bricks of the paper (`(x - 1, y)`, `(x, y)`, `(x + 1, y)`,
`(x + 1, y + 1)`, `(x, y + 1)`, `(x - 1, y + 1)` for `0 ≤ y ≤ 2r - 1` and
`x = 2b + 1 + (y mod 2)`, `0 ≤ b ≤ 3r - 1`).

For a marking `bl : ℕ → ℕ → Bool` of white points, `blowWall r bl` replaces every marked point
`(x, y)` by a `6`-cycle `q_0 q_1 ⋯ q_5`, with `q_k` the vertex `(x, y, k)`, and attaches the
edges of `W_r` at `(x, y)` towards `(x + 1, y)`, `(x, y + 1)`, `(x - 1, y)` at `q_0`, `q_2`, `q_4`
(`port`). An unmarked point `(x, y)` is the single vertex `(x, y, 0)`. Then

* `brickWall r = blowWall r (fun _ _ => false)` is `W_r` itself (the vertex `(x, y, 0)` is the
  point `(x, y)`);
* `G21 r = blowWall r blown21` is `G₂₁(r)`, where `blown21 x y` says that `(x, y)` is white
  (`x + y` even) and `x + 3y ≢ 0 (mod 6)`.

**Results.**
* Sizes for `r ≥ 1` given by `card_G21Vert` (`n = 32 r² + 25 r`), `card_edges_G21`
  (`m = 42 r² + 28 r - 1`), and for `W_r` `card_brickWallVert` (`12 r² + 10 r`), `card_edges_brickWall` (`18 r² + 10 r - 1`).
* `isBipartite_G21`, `minDegreeTwo_G21`, `connected_G21`, and the limit `tendsto_G21`
  (`m / n → 21 / 16`).
* `G21Fam.brickWall_lem_wall` (Lemma `lem:wall`; `ClaimsGraphs.lean` derives the compared form
  `lem_wall` from it): every cycle of `W_r` has length `6` or at least `10`, and the vertex set of
  every `6`-cycle of `W_r` is a brick.
* `G21_cycle_ge_ten`, `G21_six_cycle_hexagon`, `G21_no_c4`, `G21_no_c8` and the `cycleGraph`
  forms `G21_cycleGraph4_free`, `G21_cycleGraph8_free`.
* `G21_witness_card`: every theta graph, figure-eight and dumbbell (`BicyclicWitness`) in
  `G₂₁(r)` has at least `13` vertices, the form of the twelve-vertex clause used by the proof
  (with Lemma `lem:bicyclic` it gives `TwelveVertexProperty`).
* `paper_family_G21` collects these. The clause "plane" of `thm:families` (i) is not
  formalized in this module.

The headline definitions and theorems live in `ConwayThrackle`; the helper definitions and
lemmas live in `ConwayThrackle.G21Fam`.
-/

@[expose] public section

namespace ConwayThrackle

open Finset

namespace G21Fam

/-! ### Points of the brick wall -/

/-- Every line of `W_r` is an interval. -/
theorem wallPt_between {r x x' z y : ℕ} (h : WallPt r x y) (h' : WallPt r x' y) (h1 : x ≤ z)
    (h2 : z ≤ x') : WallPt r z y := by
  unfold WallPt at *
  omega

/-! ### Blow-ups of the brick wall -/

theorem port_of_true {bl : ℕ → ℕ → Bool} {x y : ℕ} (d : ℕ) (h : bl x y = true) :
    port bl x y d = d := by
  simp [port, h]

theorem port_of_false {bl : ℕ → ℕ → Bool} {x y : ℕ} (d : ℕ) (h : bl x y = false) :
    port bl x y d = 0 := by
  simp [port, h]

theorem port_cases (bl : ℕ → ℕ → Bool) (x y d : ℕ) : port bl x y d = d ∨ port bl x y d = 0 := by
  unfold port
  split
  · left; rfl
  · right; rfl

theorem port_lt {bl : ℕ → ℕ → Bool} {x y d : ℕ} (hd : d < 6) : port bl x y d < 6 := by
  rcases port_cases bl x y d with h | h <;> omega

theorem port_valid (bl : ℕ → ℕ → Bool) (x y d : ℕ) : port bl x y d = 0 ∨ bl x y = true := by
  unfold port
  split
  · right; assumption
  · left; rfl

theorem port_even (bl : ℕ → ℕ → Bool) (x y d : ℕ) (hd : d % 2 = 0) : port bl x y d % 2 = 0 := by
  rcases port_cases bl x y d with h | h <;> omega

section Accessors

variable {r : ℕ} {bl : ℕ → ℕ → Bool}

theorem wallPt_v (v : BWVert r bl) : WallPt r (vx v) (vy v) := v.2.1

theorem vk_cases (v : BWVert r bl) : vk v = 0 ∨ bl (vx v) (vy v) = true := v.2.2

theorem vk_lt (v : BWVert r bl) : vk v < 6 := v.1.2.2.isLt

theorem bw_ext {u v : BWVert r bl} (hx : vx u = vx v) (hy : vy u = vy v) (hk : vk u = vk v) :
    u = v :=
  Subtype.ext (Prod.ext (Fin.ext hx) (Prod.ext (Fin.ext hy) (Fin.ext hk)))

/-- The vertex `(x, y, k)`. -/
def mkV (x y k : ℕ) (hw : WallPt r x y) (hk : k < 6) (hb : k = 0 ∨ bl x y = true) :
    BWVert r bl :=
  ⟨(⟨x, by unfold WallPt at hw; omega⟩, ⟨y, by unfold WallPt at hw; omega⟩, ⟨k, hk⟩), hw, hb⟩

@[simp] theorem vx_mkV {x y k : ℕ} {hw : WallPt r x y} {hk : k < 6} {hb : k = 0 ∨ bl x y = true} :
    vx (mkV x y k hw hk hb) = x := rfl

@[simp] theorem vy_mkV {x y k : ℕ} {hw : WallPt r x y} {hk : k < 6} {hb : k = 0 ∨ bl x y = true} :
    vy (mkV x y k hw hk hb) = y := rfl

@[simp] theorem vk_mkV {x y k : ℕ} {hw : WallPt r x y} {hk : k < 6} {hb : k = 0 ∨ bl x y = true} :
    vk (mkV x y k hw hk hb) = k := rfl

/-- The attachment vertex of the point `(x, y)` in the direction `d`. -/
def attV (x y d : ℕ) (hw : WallPt r x y) (hd : d < 6) : BWVert r bl :=
  mkV x y (port bl x y d) hw (port_lt hd) (port_valid bl x y d)

/-- The vertex `(x, y, 0)`. -/
def ptV (x y : ℕ) (hw : WallPt r x y) : BWVert r bl :=
  mkV x y 0 hw (by norm_num) (Or.inl rfl)

end Accessors

theorem blowWall_adj {r : ℕ} {bl : ℕ → ℕ → Bool} {u v : BWVert r bl} :
    (blowWall r bl).Adj u v ↔ BWAdj bl (vx u) (vy u) (vk u) (vx v) (vy v) (vk v) := Iff.rfl

theorem adj_mk {r : ℕ} {bl : ℕ → ℕ → Bool} {u v : BWVert r bl}
    (h : BWAdj bl (vx u) (vy u) (vk u) (vx v) (vy v) (vk v)) : (blowWall r bl).Adj u v := h

theorem blown21_iff {x y : ℕ} : blown21 x y = true ↔ (x + y) % 2 = 0 ∧ (x + 3 * y) % 6 ≠ 0 := by
  simp [blown21]

theorem blown21_white {x y : ℕ} (h : blown21 x y = true) : (x + y) % 2 = 0 :=
  (blown21_iff.mp h).1

/-! ### Counting vertices -/

/-- A subtype of a finite type whose complement consists of two distinct elements. -/
theorem card_subtype_add_two {α : Type*} [Fintype α] (P : α → Prop) [DecidablePred P]
    (a b : α) (hab : a ≠ b) (ha : ¬P a) (hb : ¬P b) (hP : ∀ x, ¬P x → x = a ∨ x = b) :
    Fintype.card {x // P x} + 2 = Fintype.card α := by
  have h1 : Fintype.card {x // ¬P x} = 2 := by
    have hbij : Function.Bijective
        (fun t : Bool => cond t (⟨a, ha⟩ : {x // ¬P x}) ⟨b, hb⟩) := by
      constructor
      · intro s t hst
        cases s <;> cases t
        all_goals first
          | rfl
          | exact absurd (congrArg Subtype.val hst) hab
          | exact absurd (congrArg Subtype.val hst).symm hab
      · rintro ⟨x, hx⟩
        rcases hP x hx with rfl | rfl
        · exact ⟨true, rfl⟩
        · exact ⟨false, rfl⟩
    rw [← Fintype.card_of_bijective hbij, Fintype.card_bool]
  have h2 := Fintype.card_subtype_compl P
  have h3 := Fintype.card_subtype_le P
  omega

/-- The points of `W_r`. -/
abbrev WallPts (r : ℕ) : Type :=
  {p : Fin (6 * r + 2) × Fin (2 * r + 1) // WallPt r p.1.val p.2.val}

/-- The points of `W_r` marked by `bl`. -/
abbrev MarkedPts (r : ℕ) (bl : ℕ → ℕ → Bool) : Type :=
  {p : Fin (6 * r + 2) × Fin (2 * r + 1) // WallPt r p.1.val p.2.val ∧ bl p.1.val p.2.val = true}

theorem card_WallPts (r : ℕ) : Fintype.card (WallPts r) = 12 * r ^ 2 + 10 * r := by
  have h : Fintype.card (WallPts r) + 2 = (6 * r + 2) * (2 * r + 1) := by
    have h0 := card_subtype_add_two (fun p : Fin (6 * r + 2) × Fin (2 * r + 1) =>
        WallPt r p.1.val p.2.val) (⟨6 * r + 1, by omega⟩, ⟨0, by omega⟩)
        (⟨0, by omega⟩, ⟨2 * r, by omega⟩)
        (by
          intro h
          have h' : 6 * r + 1 = 0 :=
            congrArg (fun p : Fin (6 * r + 2) × Fin (2 * r + 1) => p.1.val) h
          omega)
        (by (try dsimp only); unfold WallPt; omega) (by (try dsimp only); unfold WallPt; omega)
        (by
          rintro ⟨a, b⟩ hab
          have ha := a.isLt
          have hb := b.isLt
          have hab' : ¬WallPt r a.val b.val := hab
          unfold WallPt at hab'
          by_cases h1 : a.val = 6 * r + 1 ∧ b.val = 0
          · left
            exact Prod.ext (Fin.ext h1.1) (Fin.ext h1.2)
          · right
            have h2 : a.val = 0 ∧ b.val = 2 * r := by omega
            exact Prod.ext (Fin.ext h2.1) (Fin.ext h2.2))
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at h0
    exact h0
  have e : (6 * r + 2) * (2 * r + 1) = 12 * r ^ 2 + 10 * r + 2 := by ring
  omega

/-- Enumeration of the vertices of `blowWall r bl`: the vertex `(x, y, 0)` of every point, and
the vertices `(x, y, j + 1)`, `j < 5`, of every marked point. -/
def bwEnum (r : ℕ) (bl : ℕ → ℕ → Bool) : WallPts r ⊕ (MarkedPts r bl × Fin 5) → BWVert r bl
  | Sum.inl p => ⟨(p.1.1, p.1.2, ⟨0, by norm_num⟩), p.2, Or.inl rfl⟩
  | Sum.inr q => ⟨(q.1.1.1, q.1.1.2, ⟨q.2.val + 1, by have := q.2.isLt; omega⟩), q.1.2.1,
      Or.inr q.1.2.2⟩

theorem bwEnum_injective (r : ℕ) (bl : ℕ → ℕ → Bool) : Function.Injective (bwEnum r bl) := by
  rintro (p | ⟨b, j⟩) (q | ⟨b', j'⟩) h
  · have hx : p.1.1.val = q.1.1.val := congrArg vx h
    have hy : p.1.2.val = q.1.2.val := congrArg vy h
    exact congrArg Sum.inl (Subtype.ext (Prod.ext (Fin.ext hx) (Fin.ext hy)))
  · have hk : 0 = j'.val + 1 := congrArg vk h
    omega
  · have hk : j.val + 1 = 0 := congrArg vk h
    omega
  · have hx : b.1.1.val = b'.1.1.val := congrArg vx h
    have hy : b.1.2.val = b'.1.2.val := congrArg vy h
    have hk : j.val + 1 = j'.val + 1 := congrArg vk h
    have hb : b = b' := Subtype.ext (Prod.ext (Fin.ext hx) (Fin.ext hy))
    have hj : j = j' := Fin.ext (by omega)
    rw [hb, hj]

theorem bwEnum_surjective (r : ℕ) (bl : ℕ → ℕ → Bool) : Function.Surjective (bwEnum r bl) := by
  rintro ⟨⟨x, y, k⟩, hw, hb⟩
  by_cases h0 : k.val = 0
  · refine ⟨Sum.inl ⟨(x, y), hw⟩, ?_⟩
    apply Subtype.ext
    exact Prod.ext rfl (Prod.ext rfl (Fin.ext (show 0 = k.val from h0.symm)))
  · have hb' : bl x.val y.val = true := hb.resolve_left h0
    refine ⟨Sum.inr (⟨(x, y), hw, hb'⟩, ⟨k.val - 1, by have := k.isLt; omega⟩), ?_⟩
    apply Subtype.ext
    exact Prod.ext rfl (Prod.ext rfl (Fin.ext (show k.val - 1 + 1 = k.val by omega)))

/-- `|V(blowWall r bl)| = |V(W_r)| + 5 · (number of marked points)`. -/
theorem card_BWVert (r : ℕ) (bl : ℕ → ℕ → Bool) :
    Fintype.card (BWVert r bl) = Fintype.card (WallPts r) + 5 * Fintype.card (MarkedPts r bl) := by
  rw [← Fintype.card_of_bijective ⟨bwEnum_injective r bl, bwEnum_surjective r bl⟩,
    Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  ring

theorem blown_mem_even {r i m e : ℕ} (hi : i < r + 1) (hm : m < r) (he : e < 2) :
    WallPt r (6 * m + 2 + 2 * e) (2 * i) ∧ blown21 (6 * m + 2 + 2 * e) (2 * i) = true := by
  refine ⟨?_, blown21_iff.mpr ⟨?_, ?_⟩⟩
  · unfold WallPt
    omega
  · omega
  · omega

theorem blown_mem_odd {r i j : ℕ} (hi : i < r) (hj : j < 2 * r + 1) :
    WallPt r (3 * j + 1 + j % 2) (2 * i + 1) ∧
      blown21 (3 * j + 1 + j % 2) (2 * i + 1) = true := by
  refine ⟨?_, blown21_iff.mpr ⟨?_, ?_⟩⟩
  · unfold WallPt
    omega
  · omega
  · omega

/-- Enumeration of the points blown up in `G₂₁(r)`: on the line `2i` (`i ≤ r`) the points
`x = 6m + 2 + 2e` (`m < r`, `e < 2`), and on the line `2i + 1` (`i < r`) the points
`x = 3j + 1 + (j mod 2)` (`j ≤ 2r`). -/
def blownEnum (r : ℕ) :
    (Fin (r + 1) × Fin r × Fin 2) ⊕ (Fin r × Fin (2 * r + 1)) → MarkedPts r blown21
  | Sum.inl (i, m, e) =>
    ⟨(⟨6 * m.val + 2 + 2 * e.val, by have := m.isLt; have := e.isLt; omega⟩,
      ⟨2 * i.val, by have := i.isLt; omega⟩), blown_mem_even i.isLt m.isLt e.isLt⟩
  | Sum.inr (i, j) =>
    ⟨(⟨3 * j.val + 1 + j.val % 2, by have := j.isLt; omega⟩,
      ⟨2 * i.val + 1, by have := i.isLt; omega⟩), blown_mem_odd i.isLt j.isLt⟩

theorem blownEnum_injective (r : ℕ) : Function.Injective (blownEnum r) := by
  rintro (⟨i, m, e⟩ | ⟨i, j⟩) (⟨i', m', e'⟩ | ⟨i', j'⟩) h
  · have hx : 6 * m.val + 2 + 2 * e.val = 6 * m'.val + 2 + 2 * e'.val :=
      congrArg (fun p : MarkedPts r blown21 => p.1.1.val) h
    have hy : 2 * i.val = 2 * i'.val := congrArg (fun p : MarkedPts r blown21 => p.1.2.val) h
    have := e.isLt
    have := e'.isLt
    have hi : i = i' := Fin.ext (by omega)
    have hm : m = m' := Fin.ext (by omega)
    have he : e = e' := Fin.ext (by omega)
    rw [hi, hm, he]
  · have hy : 2 * i.val = 2 * i'.val + 1 := congrArg (fun p : MarkedPts r blown21 => p.1.2.val) h
    omega
  · have hy : 2 * i.val + 1 = 2 * i'.val := congrArg (fun p : MarkedPts r blown21 => p.1.2.val) h
    omega
  · have hx : 3 * j.val + 1 + j.val % 2 = 3 * j'.val + 1 + j'.val % 2 :=
      congrArg (fun p : MarkedPts r blown21 => p.1.1.val) h
    have hy : 2 * i.val + 1 = 2 * i'.val + 1 :=
      congrArg (fun p : MarkedPts r blown21 => p.1.2.val) h
    have hi : i = i' := Fin.ext (by omega)
    have hj : j = j' := Fin.ext (by omega)
    rw [hi, hj]

theorem blownEnum_surjective (r : ℕ) : Function.Surjective (blownEnum r) := by
  rintro ⟨⟨x, y⟩, hw, hb⟩
  have hw' : WallPt r x.val y.val := hw
  have hb' : blown21 x.val y.val = true := hb
  rw [blown21_iff] at hb'
  unfold WallPt at hw'
  have hx := x.isLt
  have hy := y.isLt
  by_cases hpar : y.val % 2 = 0
  · refine ⟨Sum.inl (⟨y.val / 2, by omega⟩, ⟨x.val / 6, by omega⟩, ⟨x.val % 6 / 2 - 1, by omega⟩),
      ?_⟩
    apply Subtype.ext
    exact Prod.ext (Fin.ext (show 6 * (x.val / 6) + 2 + 2 * (x.val % 6 / 2 - 1) = x.val by omega))
      (Fin.ext (show 2 * (y.val / 2) = y.val by omega))
  · have h6 : x.val % 6 = 1 ∨ x.val % 6 = 5 := by omega
    refine ⟨Sum.inr (⟨y.val / 2, by omega⟩, ⟨(x.val - 1) / 3, by omega⟩), ?_⟩
    apply Subtype.ext
    exact Prod.ext
      (Fin.ext (show 3 * ((x.val - 1) / 3) + 1 + (x.val - 1) / 3 % 2 = x.val by
        rcases h6 with h6 | h6 <;> omega))
      (Fin.ext (show 2 * (y.val / 2) + 1 = y.val by omega))

/-- `G₂₁(r)` blows up `4 r² + 3 r` points. -/
theorem card_marked21 (r : ℕ) : Fintype.card (MarkedPts r blown21) = 4 * r ^ 2 + 3 * r := by
  rw [← Fintype.card_of_bijective ⟨blownEnum_injective r, blownEnum_surjective r⟩]
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  ring

/-- The number of vertices of `G₂₁(r)` is `32 r² + 25 r` (for every `r`). -/
theorem _root_.ConwayThrackle.card_G21Vert_all (r : ℕ) :
    Fintype.card (G21Vert r) = 32 * r ^ 2 + 25 * r := by
  rw [card_BWVert, card_WallPts, card_marked21]
  ring

/-- **`thm_families` (i), size of `G₂₁(r)`**: `n = 32 r² + 25 r`. -/
theorem _root_.ConwayThrackle.card_G21Vert {r : ℕ} (_hr : 1 ≤ r) :
    Fintype.card (G21Vert r) = 32 * r ^ 2 + 25 * r :=
  card_G21Vert_all r

theorem card_marked_false (r : ℕ) : Fintype.card (MarkedPts r (fun _ _ => false)) = 0 :=
  Fintype.card_eq_zero_iff.mpr ⟨fun p => by simpa using p.2.2⟩

/-- `W_r` has `12 r² + 10 r` vertices. -/
theorem _root_.ConwayThrackle.card_brickWallVert (r : ℕ) :
    Fintype.card (BWVert r (fun _ _ => false)) = 12 * r ^ 2 + 10 * r := by
  rw [card_BWVert, card_WallPts, card_marked_false, mul_zero, add_zero]

/-! ### Counting edges -/

/-- Left ends `(x, y)` of the horizontal edges of `W_r`. -/
abbrev HorizIdx (r : ℕ) : Type :=
  {p : Fin (6 * r + 1) × Fin (2 * r + 1) //
    WallPt r p.1.val p.2.val ∧ WallPt r (p.1.val + 1) p.2.val}

theorem card_HorizIdx {r : ℕ} (hr : 1 ≤ r) :
    Fintype.card (HorizIdx r) + 2 = (6 * r + 1) * (2 * r + 1) := by
  have h0 := card_subtype_add_two (fun p : Fin (6 * r + 1) × Fin (2 * r + 1) =>
      WallPt r p.1.val p.2.val ∧ WallPt r (p.1.val + 1) p.2.val) (⟨0, by omega⟩, ⟨2 * r, by omega⟩)
      (⟨6 * r, by omega⟩, ⟨0, by omega⟩)
      (by
        intro h
        have h' : 0 = 6 * r :=
          congrArg (fun p : Fin (6 * r + 1) × Fin (2 * r + 1) => p.1.val) h
        omega)
      (by (try dsimp only); unfold WallPt; omega) (by (try dsimp only); unfold WallPt; omega)
      (by
        rintro ⟨a, b⟩ hab
        have ha := a.isLt
        have hb := b.isLt
        have hab' : ¬(WallPt r a.val b.val ∧ WallPt r (a.val + 1) b.val) := hab
        unfold WallPt at hab'
        by_cases h1 : a.val = 0 ∧ b.val = 2 * r
        · left
          exact Prod.ext (Fin.ext h1.1) (Fin.ext h1.2)
        · right
          have h2 : a.val = 6 * r ∧ b.val = 0 := by omega
          exact Prod.ext (Fin.ext h2.1) (Fin.ext h2.2))
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at h0
  exact h0

section EdgeFamilies

variable {r : ℕ} {bl : ℕ → ℕ → Bool}

/-- The hexagon edge `q_k q_{k+1}` of a marked point. -/
def hexE (z : MarkedPts r bl × Fin 6) : Sym2 (BWVert r bl) :=
  s(mkV z.1.1.1.val z.1.1.2.val z.2.val z.1.2.1 z.2.isLt (Or.inr z.1.2.2),
    mkV z.1.1.1.val z.1.1.2.val ((z.2.val + 1) % 6) z.1.2.1 (Nat.mod_lt _ (by norm_num))
      (Or.inr z.1.2.2))

/-- The horizontal edge of `W_r` with left end `(x, y)`. -/
def horE (p : HorizIdx r) : Sym2 (BWVert r bl) :=
  s(attV p.1.1.val p.1.2.val 0 p.2.1 (by norm_num), attV (p.1.1.val + 1) p.1.2.val 4 p.2.2
    (by norm_num))

theorem wallPt_vert_low (z : Fin (3 * r + 1) × Fin (2 * r)) :
    WallPt r (2 * z.1.val + z.2.val % 2) z.2.val := by
  have := z.1.isLt
  have := z.2.isLt
  unfold WallPt
  omega

theorem wallPt_vert_high (z : Fin (3 * r + 1) × Fin (2 * r)) :
    WallPt r (2 * z.1.val + z.2.val % 2) (z.2.val + 1) := by
  have := z.1.isLt
  have := z.2.isLt
  unfold WallPt
  omega

/-- The vertical edge of `W_r` from `(2j + (y mod 2), y)` to `(2j + (y mod 2), y + 1)`. -/
def verE (z : Fin (3 * r + 1) × Fin (2 * r)) : Sym2 (BWVert r bl) :=
  s(attV (2 * z.1.val + z.2.val % 2) z.2.val 2 (wallPt_vert_low z) (by norm_num),
    ptV (2 * z.1.val + z.2.val % 2) (z.2.val + 1) (wallPt_vert_high z))

theorem sym2_eq_of_eq {α : Type*} {a b c d : α} (h1 : a = c) (h2 : b = d) : s(a, b) = s(c, d) := by
  rw [h1, h2]

theorem hexE_mem (z : MarkedPts r bl × Fin 6) : hexE z ∈ (blowWall r bl).edgeSet :=
  (SimpleGraph.mem_edgeSet _).mpr (adj_mk (by
    unfold BWAdj
    exact Or.inl ⟨rfl, rfl, z.1.2.2, Or.inl rfl⟩))

theorem horE_mem (p : HorizIdx r) : horE (bl := bl) p ∈ (blowWall r bl).edgeSet :=
  (SimpleGraph.mem_edgeSet _).mpr (adj_mk (by
    unfold BWAdj
    exact Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩)))

theorem verE_mem (z : Fin (3 * r + 1) × Fin (2 * r)) : verE (bl := bl) z ∈ (blowWall r bl).edgeSet :=
  (SimpleGraph.mem_edgeSet _).mpr (adj_mk (by
    unfold BWAdj
    refine Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, ?_, rfl, rfl⟩)))
    show (2 * z.1.val + z.2.val % 2 + z.2.val) % 2 = 0
    omega))

theorem edgeFinset_blowWall :
    (blowWall r bl).edgeFinset =
      (univ.image (hexE (r := r) (bl := bl)) ∪ univ.image (horE (r := r) (bl := bl))) ∪
        univ.image (verE (r := r) (bl := bl)) := by
  ext e
  induction e using Sym2.ind with
  | _ u v =>
    simp only [SimpleGraph.mem_edgeFinset, mem_union, mem_image, mem_univ, true_and]
    constructor
    · intro h
      rw [SimpleGraph.mem_edgeSet, blowWall_adj] at h
      unfold BWAdj at h
      rcases h with ⟨hx, hy, hb, hk | hk⟩ | ⟨hx, hy, hku, hkv⟩ | ⟨hx, hy, hkv, hku⟩ |
        ⟨hx, hy, hp, hku, hkv⟩ | ⟨hx, hy, hp, hkv, hku⟩
      · left; left
        refine ⟨(⟨(u.1.1, u.1.2.1), wallPt_v u, hb⟩, u.1.2.2), ?_⟩
        exact sym2_eq_of_eq (bw_ext rfl rfl rfl) (bw_ext hx.symm hy.symm hk)
      · left; left
        have hb' : bl (vx v) (vy v) = true := by rw [hx, hy]; exact hb
        refine ⟨(⟨(v.1.1, v.1.2.1), wallPt_v v, hb'⟩, v.1.2.2), ?_⟩
        rw [Sym2.eq_swap]
        exact sym2_eq_of_eq (bw_ext rfl rfl rfl) (bw_ext hx hy hk)
      · left; right
        have hwv := wallPt_v v
        rw [hx, hy] at hwv
        have hlt : vx u < 6 * r + 1 := by unfold WallPt at hwv; omega
        refine ⟨⟨(⟨vx u, hlt⟩, u.1.2.1), wallPt_v u, hwv⟩, ?_⟩
        refine sym2_eq_of_eq (bw_ext rfl rfl hku.symm) (bw_ext hx.symm hy.symm ?_)
        show port bl (vx u + 1) (vy u) 4 = vk v
        rw [hkv, hx, hy]
      · left; right
        have hwu := wallPt_v u
        rw [hx, hy] at hwu
        have hlt : vx v < 6 * r + 1 := by unfold WallPt at hwu; omega
        refine ⟨⟨(⟨vx v, hlt⟩, v.1.2.1), wallPt_v v, hwu⟩, ?_⟩
        rw [Sym2.eq_swap]
        refine sym2_eq_of_eq (bw_ext rfl rfl hkv.symm) (bw_ext hx.symm hy.symm ?_)
        show port bl (vx v + 1) (vy v) 4 = vk u
        rw [hku, hx, hy]
      · right
        have hwv := wallPt_v v
        have hwu := wallPt_v u
        unfold WallPt at hwv hwu
        refine ⟨(⟨vx u / 2, by omega⟩, ⟨vy u, by omega⟩), ?_⟩
        have e : 2 * (vx u / 2) + vy u % 2 = vx u := by omega
        refine sym2_eq_of_eq (bw_ext ?_ rfl ?_) (bw_ext ?_ hy.symm hkv.symm)
        · show 2 * (vx u / 2) + vy u % 2 = vx u
          exact e
        · show port bl (2 * (vx u / 2) + vy u % 2) (vy u) 2 = vk u
          rw [e, hku]
        · show 2 * (vx u / 2) + vy u % 2 = vx v
          omega
      · right
        have hwv := wallPt_v v
        have hwu := wallPt_v u
        unfold WallPt at hwv hwu
        refine ⟨(⟨vx v / 2, by omega⟩, ⟨vy v, by omega⟩), ?_⟩
        have e : 2 * (vx v / 2) + vy v % 2 = vx v := by omega
        rw [Sym2.eq_swap]
        refine sym2_eq_of_eq (bw_ext ?_ rfl ?_) (bw_ext ?_ hy.symm hku.symm)
        · show 2 * (vx v / 2) + vy v % 2 = vx v
          exact e
        · show port bl (2 * (vx v / 2) + vy v % 2) (vy v) 2 = vk v
          rw [e, hkv]
        · show 2 * (vx v / 2) + vy v % 2 = vx u
          omega
    · rintro ((⟨z, hz⟩ | ⟨p, hp⟩) | ⟨z, hz⟩)
      · rw [← hz]; exact hexE_mem z
      · rw [← hp]; exact horE_mem p
      · rw [← hz]; exact verE_mem z

theorem hexE_injective : Function.Injective (hexE (r := r) (bl := bl)) := by
  rintro ⟨p, k⟩ ⟨p', k'⟩ h
  rcases Sym2.eq_iff.mp h with ⟨h1, -⟩ | ⟨h1, h2⟩
  · have ex : p.1.1.val = p'.1.1.val := congrArg vx h1
    have ey : p.1.2.val = p'.1.2.val := congrArg vy h1
    have ek : k.val = k'.val := congrArg vk h1
    have hp : p = p' := Subtype.ext (Prod.ext (Fin.ext ex) (Fin.ext ey))
    rw [hp, Fin.ext ek]
  · have e1 : k.val = (k'.val + 1) % 6 := congrArg vk h1
    have e2 : (k.val + 1) % 6 = k'.val := congrArg vk h2
    have := k.isLt
    have := k'.isLt
    omega

theorem horE_injective : Function.Injective (horE (r := r) (bl := bl)) := by
  rintro ⟨p, hp⟩ ⟨p', hp'⟩ h
  rcases Sym2.eq_iff.mp h with ⟨h1, -⟩ | ⟨h1, h2⟩
  · have ex : p.1.val = p'.1.val := congrArg vx h1
    have ey : p.2.val = p'.2.val := congrArg vy h1
    exact Subtype.ext (Prod.ext (Fin.ext ex) (Fin.ext ey))
  · have e1 : p.1.val = p'.1.val + 1 := congrArg vx h1
    have e2 : p.1.val + 1 = p'.1.val := congrArg vx h2
    omega

theorem verE_injective : Function.Injective (verE (r := r) (bl := bl)) := by
  rintro ⟨j, y⟩ ⟨j', y'⟩ h
  rcases Sym2.eq_iff.mp h with ⟨h1, -⟩ | ⟨h1, h2⟩
  · have ex : 2 * j.val + y.val % 2 = 2 * j'.val + y'.val % 2 := congrArg vx h1
    have ey : y.val = y'.val := congrArg vy h1
    have hj : j = j' := Fin.ext (by omega)
    rw [hj, Fin.ext ey]
  · have e1 : y.val = y'.val + 1 := congrArg vy h1
    have e2 : y.val + 1 = y'.val := congrArg vy h2
    omega

theorem disjoint_hex_hor :
    Disjoint (univ.image (hexE (r := r) (bl := bl))) (univ.image (horE (r := r) (bl := bl))) := by
  rw [Finset.disjoint_left]
  intro e he1 he2
  rw [mem_image] at he1 he2
  obtain ⟨z, -, rfl⟩ := he1
  obtain ⟨p, -, hp⟩ := he2
  rcases Sym2.eq_iff.mp hp with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have e1 : p.1.1.val = z.1.1.1.val := congrArg vx h1
    have e2 : p.1.1.val + 1 = z.1.1.1.val := congrArg vx h2
    omega
  · have e1 : p.1.1.val = z.1.1.1.val := congrArg vx h1
    have e2 : p.1.1.val + 1 = z.1.1.1.val := congrArg vx h2
    omega

theorem disjoint_hexhor_ver :
    Disjoint (univ.image (hexE (r := r) (bl := bl)) ∪ univ.image (horE (r := r) (bl := bl)))
      (univ.image (verE (r := r) (bl := bl))) := by
  rw [Finset.disjoint_left]
  intro e he1 he2
  rw [mem_image] at he2
  obtain ⟨z, -, hz⟩ := he2
  rw [mem_union, mem_image, mem_image] at he1
  rcases he1 with ⟨w, -, rfl⟩ | ⟨w, -, rfl⟩
  · rcases Sym2.eq_iff.mp hz with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have e1 : z.2.val = w.1.1.2.val := congrArg vy h1
      have e2 : z.2.val + 1 = w.1.1.2.val := congrArg vy h2
      omega
    · have e1 : z.2.val = w.1.1.2.val := congrArg vy h1
      have e2 : z.2.val + 1 = w.1.1.2.val := congrArg vy h2
      omega
  · rcases Sym2.eq_iff.mp hz with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have e1 : z.2.val = w.1.2.val := congrArg vy h1
      have e2 : z.2.val + 1 = w.1.2.val := congrArg vy h2
      omega
    · have e1 : z.2.val = w.1.2.val := congrArg vy h1
      have e2 : z.2.val + 1 = w.1.2.val := congrArg vy h2
      omega

/-- Edge count of a blow-up: six edges per marked point, plus the edges of `W_r`. -/
theorem card_edges_blowWall :
    (blowWall r bl).edgeFinset.card =
      6 * Fintype.card (MarkedPts r bl) + Fintype.card (HorizIdx r) + (3 * r + 1) * (2 * r) := by
  rw [edgeFinset_blowWall, card_union_of_disjoint disjoint_hexhor_ver,
    card_union_of_disjoint disjoint_hex_hor, card_image_of_injective _ hexE_injective,
    card_image_of_injective _ horE_injective, card_image_of_injective _ verE_injective,
    card_univ, card_univ, card_univ, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_fin, Fintype.card_fin]
  ring

end EdgeFamilies

/-- **`thm_families` (i), size of `G₂₁(r)`**: `m = 42 r² + 28 r - 1` for `r ≥ 1`. -/
theorem _root_.ConwayThrackle.card_edges_G21 {r : ℕ} (hr : 1 ≤ r) :
    (G21 r).edgeFinset.card = 42 * r ^ 2 + 28 * r - 1 := by
  have h := card_edges_blowWall (r := r) (bl := blown21)
  have hh := card_HorizIdx hr
  rw [card_marked21] at h
  have e1 : (6 * r + 1) * (2 * r + 1) = 12 * r ^ 2 + 8 * r + 1 := by ring
  have e2 : (3 * r + 1) * (2 * r) = 6 * r ^ 2 + 2 * r := by ring
  rw [h]
  omega

/-- `W_r` has `18 r² + 10 r - 1` edges for `r ≥ 1`. -/
theorem _root_.ConwayThrackle.card_edges_brickWall {r : ℕ} (hr : 1 ≤ r) :
    (brickWall r).edgeFinset.card = 18 * r ^ 2 + 10 * r - 1 := by
  have h := card_edges_blowWall (r := r) (bl := fun _ _ => false)
  have hh := card_HorizIdx hr
  rw [card_marked_false] at h
  have e1 : (6 * r + 1) * (2 * r + 1) = 12 * r ^ 2 + 8 * r + 1 := by ring
  have e2 : (3 * r + 1) * (2 * r) = 6 * r ^ 2 + 2 * r := by ring
  rw [h]
  omega

/-- Calibration at `r = 1, 2`: `(n, m) = (57, 69)` and `(178, 223)`. -/
theorem _root_.ConwayThrackle.G21_calibration :
    Fintype.card (G21Vert 1) = 57 ∧ (G21 1).edgeFinset.card = 69 ∧
    Fintype.card (G21Vert 2) = 178 ∧ (G21 2).edgeFinset.card = 223 :=
  ⟨card_G21Vert_all 1, card_edges_G21 (by norm_num), card_G21Vert_all 2,
    card_edges_G21 (by norm_num)⟩

/-! ### Bipartite, minimum degree two, connected -/

section Structure

variable {r : ℕ} {bl : ℕ → ℕ → Bool}

/-- The `2`-colouring `(x, y, k) ↦ x + y + k (mod 2)`: it extends the colouring of `W_r` by the
parity of `x + y`, and colours `q_0, q_2, q_4` white and `q_1, q_3, q_5` black. -/
def bwColor (v : BWVert r bl) : Fin 2 := ⟨(vx v + vy v + vk v) % 2, Nat.mod_lt _ (by norm_num)⟩

theorem bwColor_ne {u v : BWVert r bl} (h : (blowWall r bl).Adj u v) : bwColor u ≠ bwColor v := by
  intro hc
  have hc' : (vx u + vy u + vk u) % 2 = (vx v + vy v + vk v) % 2 := congrArg Fin.val hc
  rw [blowWall_adj] at h
  unfold BWAdj at h
  rcases h with ⟨h1, h2, -, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ |
    ⟨h1, h2, h3, h4, h5⟩ | ⟨h1, h2, h3, h4, h5⟩
  · omega
  · have := port_even bl (vx u) (vy u) 0 (by norm_num)
    have := port_even bl (vx v) (vy v) 4 (by norm_num)
    omega
  · have := port_even bl (vx v) (vy v) 0 (by norm_num)
    have := port_even bl (vx u) (vy u) 4 (by norm_num)
    omega
  · have := port_even bl (vx u) (vy u) 2 (by norm_num)
    omega
  · have := port_even bl (vx v) (vy v) 2 (by norm_num)
    omega

/-- The explicit proper `2`-colouring of `blowWall r bl`. -/
def bwColoring : (blowWall r bl).Coloring (Fin 2) :=
  SimpleGraph.Coloring.mk bwColor (fun h => bwColor_ne h)

theorem isBipartite_blowWall : (blowWall r bl).IsBipartite := ⟨bwColoring⟩

theorem adj_right {u : BWVert r bl} (hk : vk u = port bl (vx u) (vy u) 0)
    (hw : WallPt r (vx u + 1) (vy u)) :
    (blowWall r bl).Adj u (attV (vx u + 1) (vy u) 4 hw (by norm_num)) :=
  adj_mk (by
    unfold BWAdj
    exact Or.inr (Or.inl ⟨rfl, rfl, hk, rfl⟩))

theorem adj_left {u : BWVert r bl} (hk : vk u = port bl (vx u) (vy u) 4) (h1 : 1 ≤ vx u)
    (hw : WallPt r (vx u - 1) (vy u)) :
    (blowWall r bl).Adj u (attV (vx u - 1) (vy u) 0 hw (by norm_num)) :=
  adj_mk (by
    unfold BWAdj
    refine Or.inr (Or.inr (Or.inl ⟨?_, rfl, rfl, hk⟩))
    show vx u = vx u - 1 + 1
    omega)

theorem adj_up {u : BWVert r bl} (hk : vk u = port bl (vx u) (vy u) 2)
    (hp : (vx u + vy u) % 2 = 0) (hw : WallPt r (vx u) (vy u + 1)) :
    (blowWall r bl).Adj u (ptV (vx u) (vy u + 1) hw) :=
  adj_mk (by
    unfold BWAdj
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, hp, hk, rfl⟩))))

theorem adj_down {u : BWVert r bl} (hk : vk u = 0) (h1 : 1 ≤ vy u) (hp : (vx u + vy u) % 2 = 1)
    (hw : WallPt r (vx u) (vy u - 1)) :
    (blowWall r bl).Adj u (attV (vx u) (vy u - 1) 2 hw (by norm_num)) :=
  adj_mk (by
    unfold BWAdj
    refine Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, ?_, ?_, rfl, hk⟩)))
    · show vy u = vy u - 1 + 1
      omega
    · show (vx u + (vy u - 1)) % 2 = 0
      omega)

/-- Every vertex of `blowWall r bl` (`r ≥ 1`) has two distinct neighbours. -/
theorem minDegreeTwo_blowWall (hr : 1 ≤ r) : MinDegreeTwo (blowWall r bl) := by
  intro v
  have hw := wallPt_v v
  by_cases hb : bl (vx v) (vy v) = true
  · refine ⟨mkV (vx v) (vy v) ((vk v + 1) % 6) hw (Nat.mod_lt _ (by norm_num)) (Or.inr hb),
      mkV (vx v) (vy v) ((vk v + 5) % 6) hw (Nat.mod_lt _ (by norm_num)) (Or.inr hb), ?_, ?_, ?_⟩
    · intro h
      have : (vk v + 1) % 6 = (vk v + 5) % 6 := congrArg vk h
      omega
    · exact adj_mk (by
        unfold BWAdj
        exact Or.inl ⟨rfl, rfl, hb, Or.inl rfl⟩)
    · exact adj_mk (by
        unfold BWAdj
        refine Or.inl ⟨rfl, rfl, hb, Or.inr ?_⟩
        show ((vk v + 5) % 6 + 1) % 6 = vk v
        have := vk_lt v
        omega)
  · have hb' : bl (vx v) (vy v) = false := by simpa using hb
    have hk0 : vk v = 0 := (vk_cases v).resolve_right hb
    have hport : ∀ d, vk v = port bl (vx v) (vy v) d := fun d => by
      rw [port_of_false d hb', hk0]
    by_cases hL : 1 ≤ vx v ∧ WallPt r (vx v - 1) (vy v)
    · by_cases hR : WallPt r (vx v + 1) (vy v)
      · refine ⟨_, _, ?_, adj_left (hport 4) hL.1 hL.2, adj_right (hport 0) hR⟩
        intro h
        have : vx v - 1 = vx v + 1 := congrArg vx h
        omega
      · by_cases hp : (vx v + vy v) % 2 = 0
        · have hU : WallPt r (vx v) (vy v + 1) := by
            unfold WallPt at hw hR ⊢
            omega
          refine ⟨_, _, ?_, adj_left (hport 4) hL.1 hL.2, adj_up (hport 2) hp hU⟩
          intro h
          have : vy v = vy v + 1 := congrArg vy h
          omega
        · have hD : 1 ≤ vy v ∧ WallPt r (vx v) (vy v - 1) := by
            unfold WallPt at hw hR ⊢
            omega
          refine ⟨_, _, ?_, adj_left (hport 4) hL.1 hL.2, adj_down hk0 hD.1 (by omega) hD.2⟩
          intro h
          have : vy v = vy v - 1 := congrArg vy h
          omega
    · have hR : WallPt r (vx v + 1) (vy v) := by
        unfold WallPt at hw hL ⊢
        omega
      by_cases hp : (vx v + vy v) % 2 = 0
      · have hU : WallPt r (vx v) (vy v + 1) := by
          unfold WallPt at hw hL ⊢
          omega
        refine ⟨_, _, ?_, adj_right (hport 0) hR, adj_up (hport 2) hp hU⟩
        intro h
        have : vy v = vy v + 1 := congrArg vy h
        omega
      · have hD : 1 ≤ vy v ∧ WallPt r (vx v) (vy v - 1) := by
          unfold WallPt at hw hL ⊢
          omega
        refine ⟨_, _, ?_, adj_right (hport 0) hR, adj_down hk0 hD.1 (by omega) hD.2⟩
        intro h
        have : vy v = vy v - 1 := congrArg vy h
        omega

theorem reach_hex_aux (x y : ℕ) (hw : WallPt r x y) (hb : bl x y = true) :
    ∀ (k : ℕ) (hk : k < 6),
      (blowWall r bl).Reachable (ptV x y hw) (mkV x y k hw hk (Or.inr hb))
  | 0, _ => SimpleGraph.Reachable.refl _
  | k + 1, hk => (reach_hex_aux x y hw hb k (by omega)).trans
      (SimpleGraph.Adj.reachable (adj_mk (by
        unfold BWAdj
        exact Or.inl ⟨rfl, rfl, hb, Or.inl (Nat.mod_eq_of_lt hk)⟩)))

theorem reach_hex (v : BWVert r bl) :
    (blowWall r bl).Reachable (ptV (vx v) (vy v) (wallPt_v v)) v := by
  rcases vk_cases v with h0 | hb
  · have e : ptV (vx v) (vy v) (wallPt_v v) = v := bw_ext rfl rfl h0.symm
    rw [e]
  · have h := reach_hex_aux (vx v) (vy v) (wallPt_v v) hb (vk v) (vk_lt v)
    have e : mkV (vx v) (vy v) (vk v) (wallPt_v v) (vk_lt v) (Or.inr hb) = v := bw_ext rfl rfl rfl
    rwa [e] at h

theorem reach_right {x y : ℕ} (hw : WallPt r x y) (hw' : WallPt r (x + 1) y) :
    (blowWall r bl).Reachable (ptV x y hw) (ptV (x + 1) y hw') := by
  have h1 := reach_hex (attV (bl := bl) x y 0 hw (by norm_num))
  have h2 := (reach_hex (attV (bl := bl) (x + 1) y 4 hw' (by norm_num))).symm
  have h3 : (blowWall r bl).Adj (attV x y 0 hw (by norm_num)) (attV (x + 1) y 4 hw' (by norm_num)) :=
    adj_mk (by
      unfold BWAdj
      exact Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩))
  exact h1.trans (h3.reachable.trans h2)

theorem reach_up {x y : ℕ} (hw : WallPt r x y) (hw' : WallPt r x (y + 1)) (hp : (x + y) % 2 = 0) :
    (blowWall r bl).Reachable (ptV x y hw) (ptV x (y + 1) hw') := by
  have h1 := reach_hex (attV (bl := bl) x y 2 hw (by norm_num))
  have h3 : (blowWall r bl).Adj (attV x y 2 hw (by norm_num)) (ptV x (y + 1) hw') :=
    adj_mk (by
      unfold BWAdj
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, hp, rfl, rfl⟩))))
  exact h1.trans h3.reachable

theorem reach_line (y : ℕ) : ∀ (d x : ℕ) (hw : WallPt r x y) (hw' : WallPt r (x + d) y),
    (blowWall r bl).Reachable (ptV x y hw) (ptV (x + d) y hw')
  | 0, _, _, _ => SimpleGraph.Reachable.refl _
  | d + 1, x, hw, hw' =>
    have hm : WallPt r (x + d) y := wallPt_between hw hw' (by omega) (by omega)
    (reach_line y d x hw hm).trans (reach_right hm hw')

theorem reach_line' {x x' y : ℕ} (hw : WallPt r x y) (hw' : WallPt r x' y) :
    (blowWall r bl).Reachable (ptV x y hw) (ptV x' y hw') := by
  rcases le_total x x' with h | h
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    exact reach_line y d x hw hw'
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    exact (reach_line y d x' hw' hw).symm

/-- `blowWall r bl` is connected for `r ≥ 1`. -/
theorem connected_blowWall (hr : 1 ≤ r) : (blowWall r bl).Connected := by
  have h00 : WallPt r 0 0 := by
    unfold WallPt
    omega
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨ptV 0 0 h00, fun v => ?_⟩
  have hlines : ∀ y, y ≤ 2 * r → ∀ x (hw : WallPt r x y),
      (blowWall r bl).Reachable (ptV 0 0 h00) (ptV x y hw) := by
    intro y
    induction y with
    | zero =>
      intro _ x hw
      exact reach_line' h00 hw
    | succ y ih =>
      intro hy x hw
      have hc : WallPt r (y % 2) y := by
        unfold WallPt
        omega
      have hc' : WallPt r (y % 2) (y + 1) := by
        unfold WallPt
        omega
      exact ((ih (by omega) (y % 2) hc).trans (reach_up hc hc' (by omega))).trans
        (reach_line' hc' hw)
  have hvy : vy v ≤ 2 * r := by
    have := wallPt_v v
    unfold WallPt at this
    omega
  exact (hlines (vy v) hvy (vx v) (wallPt_v v)).trans (reach_hex v)

end Structure

/-- **`thm_families` (i)**: `G₂₁(r)` is bipartite. -/
theorem _root_.ConwayThrackle.isBipartite_G21 (r : ℕ) : (G21 r).IsBipartite :=
  isBipartite_blowWall

/-- **`thm_families` (i)**: `G₂₁(r)` has minimum degree at least `2`. (For `r = 0` the graph has
no vertex.) -/
theorem _root_.ConwayThrackle.minDegreeTwo_G21 (r : ℕ) : MinDegreeTwo (G21 r) := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · intro v
    exfalso
    have := wallPt_v v
    unfold WallPt at this
    omega
  · exact minDegreeTwo_blowWall hr

/-- **`thm_families` (i)**: `G₂₁(r)` is connected for `r ≥ 1`. -/
theorem _root_.ConwayThrackle.connected_G21 {r : ℕ} (hr : 1 ≤ r) : (G21 r).Connected :=
  connected_blowWall hr

/-- **`thm_families` (i), limit**: `m / n → 21 / 16` for `G₂₁(r)`, where
`21 / 16 - m / n = (77 r + 16) / (16 n)`. -/
theorem _root_.ConwayThrackle.tendsto_G21 :
    Filter.Tendsto
      (fun r : ℕ => ((42 * r ^ 2 + 28 * r - 1 : ℕ) : ℝ) / ((32 * r ^ 2 + 25 * r : ℕ) : ℝ))
      Filter.atTop (nhds (21 / 16)) := by
  have hlow : Filter.Tendsto (fun r : ℕ => (21 / 16 : ℝ) - (93 / 512) / (r : ℝ)) Filter.atTop
      (nhds (21 / 16)) := by
    have h := (tendsto_const_div_atTop_nhds_zero_nat (93 / 512 : ℝ)).const_sub (21 / 16 : ℝ)
    simpa using h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 1] with r hr
    have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
    have hle : 1 ≤ 42 * r ^ 2 + 28 * r := by omega
    have hm : ((42 * r ^ 2 + 28 * r - 1 : ℕ) : ℝ) = 42 * (r : ℝ) ^ 2 + 28 * r - 1 := by
      rw [Nat.cast_sub hle]
      push_cast
      try ring
    have hn : ((32 * r ^ 2 + 25 * r : ℕ) : ℝ) = 32 * (r : ℝ) ^ 2 + 25 * r := by
      push_cast
      try ring
    rw [hm, hn]
    have hpos : (0 : ℝ) < 32 * (r : ℝ) ^ 2 + 25 * r := by positivity
    rw [le_div_iff₀ hpos]
    have hrpos : (0 : ℝ) < r := by linarith
    have h93 : (93 / 512 : ℝ) / r * r = 93 / 512 := div_mul_cancel₀ _ (ne_of_gt hrpos)
    have e1 : (93 / 512 : ℝ) / r * (32 * (r : ℝ) ^ 2 + 25 * r) = 93 / 512 * (32 * r + 25) := by
      have : (32 * (r : ℝ) ^ 2 + 25 * r) = r * (32 * r + 25) := by ring
      rw [this, ← mul_assoc, h93]
    have key : ((21 / 16 : ℝ) - 93 / 512 / r) * (32 * (r : ℝ) ^ 2 + 25 * r) =
        21 / 16 * (32 * (r : ℝ) ^ 2 + 25 * r) - 93 / 512 * (32 * r + 25) := by
      rw [sub_mul, e1]
    rw [key]
    nlinarith
  · filter_upwards [Filter.eventually_ge_atTop 1] with r hr
    have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
    have hle : 1 ≤ 42 * r ^ 2 + 28 * r := by omega
    have hm : ((42 * r ^ 2 + 28 * r - 1 : ℕ) : ℝ) = 42 * (r : ℝ) ^ 2 + 28 * r - 1 := by
      rw [Nat.cast_sub hle]
      push_cast
      try ring
    have hn : ((32 * r ^ 2 + 25 * r : ℕ) : ℝ) = 32 * (r : ℝ) ^ 2 + 25 * r := by
      push_cast
      try ring
    rw [hm, hn]
    have hpos : (0 : ℝ) < 32 * (r : ℝ) ^ 2 + 25 * r := by positivity
    rw [div_le_iff₀ hpos]
    nlinarith


/-! ### Cycles of the blow-ups (`lem_wall` and the cycle clause of `thm_families` (i)) -/

/-- A threshold crossing along a closed walk: if `g` changes by at most `1` per cyclic step and
takes a value below `θ` and a value at least `θ`, then some step goes from `θ - 1` up to `θ` and
some step goes from `θ` down to `θ - 1`. -/
theorem exists_cross {k : ℕ} (hk0 : 0 < k) (g : Fin k → ℕ)
    (hlip : ∀ s, g (cycNext hk0 s) ≤ g s + 1 ∧ g s ≤ g (cycNext hk0 s) + 1) (θ : ℕ)
    {a b : Fin k} (ha : g a < θ) (hb : θ ≤ g b) :
    ∃ s t, g s + 1 = θ ∧ g (cycNext hk0 s) = θ ∧ g t = θ ∧ g (cycNext hk0 t) + 1 = θ := by
  have hshift : ∀ (u : Fin k) (n : ℕ),
      cycShift hk0 (cycNext hk0 u) n = cycShift hk0 u (n + 1) := by
    intro u n
    ext
    simp only [cycShift, cycNext]
    rw [Nat.add_mod ((u.val + 1) % k) n k, Nat.mod_mod, ← Nat.add_mod]
    congr 1
    omega
  have hreach : ∀ u v : Fin k, ∃ n, cycShift hk0 u n = v := by
    intro u v
    refine ⟨(v.val + k - u.val) % k, ?_⟩
    ext
    simp only [cycShift]
    rw [Nat.add_mod u.val _ k, Nat.mod_mod, ← Nat.add_mod]
    have h1 := u.isLt
    have h2 := v.isLt
    have heq : u.val + (v.val + k - u.val) = v.val + k := by omega
    rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt h2]
  have hup : ∀ (n : ℕ) (u : Fin k), g u < θ → θ ≤ g (cycShift hk0 u n) →
      ∃ s, g s + 1 = θ ∧ g (cycNext hk0 s) = θ := by
    intro n
    induction n with
    | zero =>
      intro u hu h0
      rw [cycShift_zero] at h0
      omega
    | succ n ih =>
      intro u hu hn
      by_cases hnext : θ ≤ g (cycNext hk0 u)
      · have := hlip u
        exact ⟨u, by omega, by omega⟩
      · exact ih (cycNext hk0 u) (by omega) (by rw [hshift]; exact hn)
  have hdown : ∀ (n : ℕ) (u : Fin k), θ ≤ g u → g (cycShift hk0 u n) < θ →
      ∃ t, g t = θ ∧ g (cycNext hk0 t) + 1 = θ := by
    intro n
    induction n with
    | zero =>
      intro u hu h0
      rw [cycShift_zero] at h0
      omega
    | succ n ih =>
      intro u hu hn
      by_cases hnext : g (cycNext hk0 u) < θ
      · have := hlip u
        exact ⟨u, by omega, by omega⟩
      · exact ih (cycNext hk0 u) (by omega) (by rw [hshift]; exact hn)
  obtain ⟨n1, hn1⟩ := hreach a b
  obtain ⟨n2, hn2⟩ := hreach b a
  obtain ⟨s, hs1, hs2⟩ := hup n1 a ha (by rw [hn1]; exact hb)
  obtain ⟨t, ht1, ht2⟩ := hdown n2 b hb (by rw [hn2]; exact ha)
  exact ⟨s, t, hs1, hs2, ht1, ht2⟩

/-- A function that changes by at most `1` per cyclic step changes value at least
`2 (g b - g a)` times. -/
theorem card_cross_ge {k : ℕ} (hk0 : 0 < k) (g : Fin k → ℕ)
    (hlip : ∀ s, g (cycNext hk0 s) ≤ g s + 1 ∧ g s ≤ g (cycNext hk0 s) + 1) (a b : Fin k) :
    2 * (g b - g a) ≤ (univ.filter (fun s => g (cycNext hk0 s) ≠ g s)).card := by
  have hX : ∀ i : Fin (g b - g a), ∃ p : Fin k × Fin k,
      g p.1 + 1 = g a + 1 + i.val ∧ g (cycNext hk0 p.1) = g a + 1 + i.val ∧
      g p.2 = g a + 1 + i.val ∧ g (cycNext hk0 p.2) + 1 = g a + 1 + i.val := by
    intro i
    have hi := i.isLt
    obtain ⟨s, t, h1, h2, h3, h4⟩ :=
      exists_cross hk0 g hlip (g a + 1 + i.val) (a := a) (b := b) (by omega) (by omega)
    exact ⟨(s, t), h1, h2, h3, h4⟩
  choose f hf using hX
  have hmaps : Set.MapsTo (fun z : Fin (g b - g a) × Bool => cond z.2 (f z.1).1 (f z.1).2)
      (univ : Finset (Fin (g b - g a) × Bool))
      (univ.filter (fun s => g (cycNext hk0 s) ≠ g s)) := by
    rintro ⟨i, _ | _⟩ -
    · have := hf i
      simp only [Bool.cond_false, Finset.mem_coe, mem_filter, mem_univ, true_and]
      omega
    · have := hf i
      simp only [Bool.cond_true, Finset.mem_coe, mem_filter, mem_univ, true_and]
      omega
  have hinj : Set.InjOn (fun z : Fin (g b - g a) × Bool => cond z.2 (f z.1).1 (f z.1).2)
      (univ : Finset (Fin (g b - g a) × Bool)) := by
    rintro ⟨i, _ | _⟩ - ⟨j, _ | _⟩ - h
    all_goals simp only [Bool.cond_true, Bool.cond_false] at h
    · have a1 := hf i
      have b1 := hf j
      rw [h] at a1
      have e : i = j := Fin.ext (by omega)
      rw [e]
    · exfalso
      have a1 := hf i
      have b1 := hf j
      rw [h] at a1
      omega
    · exfalso
      have a1 := hf i
      have b1 := hf j
      rw [h] at a1
      omega
    · have a1 := hf i
      have b1 := hf j
      rw [h] at a1
      have e : i = j := Fin.ext (by omega)
      rw [e]
  have hcard := Finset.card_le_card_of_injOn _ hmaps hinj
  rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool] at hcard
  omega

/-- A simple closed walk cannot run along an edge and then back along it. -/
theorem cyc_no_rev {V : Type*} {k : ℕ} (hk : 3 ≤ k) (hk0 : 0 < k) {c : Fin k → V}
    (hinj : Function.Injective c) {s t : Fin k} (h1 : c s = c (cycNext hk0 t))
    (h2 : c (cycNext hk0 s) = c t) : False := by
  have e1 : s = cycNext hk0 t := hinj h1
  have e2 : cycNext hk0 s = t := hinj h2
  apply cycNext_cycNext_ne_self_of_ge_three hk t
  subst e1
  exact e2

theorem cyc_prev_ne_next {V : Type*} {k : ℕ} (hk : 3 ≤ k) (hk0 : 0 < k) {c : Fin k → V}
    (hinj : Function.Injective c) (j : Fin k) : c (cycPrev hk0 j) ≠ c (cycNext hk0 j) :=
  fun h => cycPrev_ne_cycNext_of_ge_three hk j (hinj h)

section Cycles

variable {r : ℕ} {bl : ℕ → ℕ → Bool}

/-- The steps of `blowWall r bl` on points, when every marked point is white: inside the hexagon
of a (white) marked point, horizontal, or vertical with a white lower end. -/
theorem adj_cases (hbl : ∀ x y, bl x y = true → (x + y) % 2 = 0) {u v : BWVert r bl}
    (h : (blowWall r bl).Adj u v) :
    (vx v = vx u ∧ vy v = vy u ∧ (vx u + vy u) % 2 = 0) ∨
    (vy v = vy u ∧ vx v = vx u + 1) ∨ (vy v = vy u ∧ vx u = vx v + 1) ∨
    (vx v = vx u ∧ vy v = vy u + 1 ∧ (vx u + vy u) % 2 = 0) ∨
    (vx v = vx u ∧ vy u = vy v + 1 ∧ (vx v + vy v) % 2 = 0) := by
  rw [blowWall_adj] at h
  unfold BWAdj at h
  rcases h with ⟨h1, h2, h3, -⟩ | ⟨h1, h2, -, -⟩ | ⟨h1, h2, -, -⟩ | ⟨h1, h2, h3, -, -⟩ |
      ⟨h1, h2, h3, -, -⟩
  · exact Or.inl ⟨h1, h2, hbl _ _ h3⟩
  · exact Or.inr (Or.inl ⟨h2, h1⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨h2.symm, h1⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, h2, h3⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨h1.symm, h2, h3⟩)))

theorem lip_x (hbl : ∀ x y, bl x y = true → (x + y) % 2 = 0) {u v : BWVert r bl}
    (h : (blowWall r bl).Adj u v) : vx v ≤ vx u + 1 ∧ vx u ≤ vx v + 1 := by
  have := adj_cases hbl h
  omega

theorem lip_y (hbl : ∀ x y, bl x y = true → (x + y) % 2 = 0) {u v : BWVert r bl}
    (h : (blowWall r bl).Adj u v) : vy v ≤ vy u + 1 ∧ vy u ≤ vy v + 1 := by
  have := adj_cases hbl h
  omega

/-- Two edges of `blowWall r bl` between the same two distinct points are equal. -/
theorem edge_eq {u v u' v' : BWVert r bl} (h : (blowWall r bl).Adj u v)
    (h' : (blowWall r bl).Adj u' v') (hxu : vx u = vx u') (hyu : vy u = vy u')
    (hxv : vx v = vx v') (hyv : vy v = vy v') (hne : ¬(vx v = vx u ∧ vy v = vy u)) :
    u = u' ∧ v = v' := by
  rw [blowWall_adj] at h h'
  unfold BWAdj at h h'
  rcases h with ⟨h1, h2, -, -⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4, h5⟩ |
      ⟨h1, h2, h3, h4, h5⟩ <;>
    rcases h' with ⟨g1, g2, -, -⟩ | ⟨g1, g2, g3, g4⟩ | ⟨g1, g2, g3, g4⟩ |
      ⟨g1, g2, g3, g4, g5⟩ | ⟨g1, g2, g3, g4, g5⟩ <;>
    first
    | (exfalso; omega)
    | exact ⟨bw_ext hxu hyu (by
          first
          | omega
          | (rw [h3, g3, hxu, hyu]; done)
          | (rw [h4, g4, hxu, hyu]; done)),
        bw_ext hxv hyv (by
          first
          | omega
          | (rw [h4, g4, hxv, hyv]; done)
          | (rw [h3, g3, hxv, hyv]; done))⟩

/-- A neighbour of an inner hexagon vertex `q_1, q_3, q_5` lies on the same hexagon. -/
theorem odd_nbr {u v : BWVert r bl} (h : (blowWall r bl).Adj u v) (ho : vk u % 2 = 1) :
    vx v = vx u ∧ vy v = vy u := by
  rw [blowWall_adj] at h
  unfold BWAdj at h
  rcases h with ⟨h1, h2, -, -⟩ | ⟨-, -, h3, -⟩ | ⟨-, -, -, h4⟩ | ⟨-, -, -, h4, -⟩ |
      ⟨-, -, -, -, h5⟩
  · exact ⟨h1, h2⟩
  · have := port_cases bl (vx u) (vy u) 0
    omega
  · have := port_cases bl (vx u) (vy u) 4
    omega
  · have := port_cases bl (vx u) (vy u) 2
    omega
  · omega

/-- Two adjacent vertices on the same point are consecutive on its hexagon. -/
theorem same_pt_hex {u v : BWVert r bl} (h : (blowWall r bl).Adj u v) (hx : vx v = vx u)
    (hy : vy v = vy u) : (vk u + 1) % 6 = vk v ∨ (vk v + 1) % 6 = vk u := by
  rw [blowWall_adj] at h
  unfold BWAdj at h
  rcases h with ⟨-, -, -, h4⟩ | ⟨h1, -⟩ | ⟨h1, -⟩ | ⟨-, h2, -⟩ | ⟨-, h2, -⟩
  · exact h4
  all_goals omega

/-- The neighbour of a marked point outside its hexagon is attached at `q_0`, `q_2` or `q_4`
and lies to the right, above, or to the left. -/
theorem marked_ext (hbl : ∀ x y, bl x y = true → (x + y) % 2 = 0) {u v : BWVert r bl}
    (h : (blowWall r bl).Adj u v) (hb : bl (vx u) (vy u) = true)
    (hne : ¬(vx v = vx u ∧ vy v = vy u)) :
    (vk u = 0 ∧ vx v = vx u + 1 ∧ vy v = vy u) ∨ (vk u = 2 ∧ vx v = vx u ∧ vy v = vy u + 1) ∨
    (vk u = 4 ∧ vx u = vx v + 1 ∧ vy v = vy u) := by
  have hw := hbl _ _ hb
  rw [blowWall_adj] at h
  unfold BWAdj at h
  rcases h with ⟨h1, h2, -, -⟩ | ⟨h1, h2, h3, -⟩ | ⟨h1, h2, -, h4⟩ | ⟨h1, h2, -, h4, -⟩ |
      ⟨h1, h2, h3, -, -⟩
  · exact absurd ⟨h1, h2⟩ hne
  · rw [port_of_true 0 hb] at h3
    exact Or.inl ⟨h3, h1, h2⟩
  · rw [port_of_true 4 hb] at h4
    exact Or.inr (Or.inr ⟨h4, h1, h2.symm⟩)
  · rw [port_of_true 2 hb] at h4
    exact Or.inr (Or.inl ⟨h4, h1, h2⟩)
  · exfalso
    omega

theorem cross_x (hbl : ∀ x y, bl x y = true → (x + y) % 2 = 0) {k : ℕ} (hk0 : 0 < k)
    {c : Fin k → BWVert r bl} (hadj : ∀ s, (blowWall r bl).Adj (c s) (c (cycNext hk0 s)))
    (θ : ℕ) {a b : Fin k} (ha : vx (c a) < θ) (hb : θ ≤ vx (c b)) :
    ∃ s t, vx (c s) + 1 = θ ∧ vx (c (cycNext hk0 s)) = θ ∧ vx (c t) = θ ∧
      vx (c (cycNext hk0 t)) + 1 = θ :=
  exists_cross hk0 (fun s => vx (c s)) (fun s => lip_x hbl (hadj s)) θ ha hb

theorem cross_y (hbl : ∀ x y, bl x y = true → (x + y) % 2 = 0) {k : ℕ} (hk0 : 0 < k)
    {c : Fin k → BWVert r bl} (hadj : ∀ s, (blowWall r bl).Adj (c s) (c (cycNext hk0 s)))
    (θ : ℕ) {a b : Fin k} (ha : vy (c a) < θ) (hb : θ ≤ vy (c b)) :
    ∃ s t, vy (c s) + 1 = θ ∧ vy (c (cycNext hk0 s)) = θ ∧ vy (c t) = θ ∧
      vy (c (cycNext hk0 t)) + 1 = θ :=
  exists_cross hk0 (fun s => vy (c s)) (fun s => lip_y hbl (hadj s)) θ ha hb

/-- A cycle makes at least `2 (x-range) + 2 (y-range)` steps between points. -/
theorem steps_count (hbl : ∀ x y, bl x y = true → (x + y) % 2 = 0) {k : ℕ} (hk0 : 0 < k)
    {c : Fin k → BWVert r bl} (hadj : ∀ s, (blowWall r bl).Adj (c s) (c (cycNext hk0 s)))
    (a b a' b' : Fin k) :
    2 * (vx (c b) - vx (c a)) + 2 * (vy (c b') - vy (c a')) ≤ k := by
  have hX : 2 * (vx (c b) - vx (c a)) ≤
      (univ.filter (fun s => vx (c (cycNext hk0 s)) ≠ vx (c s))).card :=
    card_cross_ge hk0 (fun s => vx (c s)) (fun s => lip_x hbl (hadj s)) a b
  have hY : 2 * (vy (c b') - vy (c a')) ≤
      (univ.filter (fun s => vy (c (cycNext hk0 s)) ≠ vy (c s))).card :=
    card_cross_ge hk0 (fun s => vy (c s)) (fun s => lip_y hbl (hadj s)) a' b'
  have hdisj : Disjoint (univ.filter (fun s => vx (c (cycNext hk0 s)) ≠ vx (c s)))
      (univ.filter (fun s => vy (c (cycNext hk0 s)) ≠ vy (c s))) := by
    rw [Finset.disjoint_filter]
    intro s _ h1 h2
    have := adj_cases hbl (hadj s)
    omega
  have hU := Finset.card_union_of_disjoint hdisj
  have hle := Finset.card_le_univ (univ.filter (fun s => vx (c (cycNext hk0 s)) ≠ vx (c s)) ∪
    univ.filter (fun s => vy (c (cycNext hk0 s)) ≠ vy (c s)))
  rw [Fintype.card_fin] at hle
  omega

/-- A simple closed walk through a step between two distinct points does not come back along
the same pair of points. -/
theorem cyc_no_rev_pt {k : ℕ} (hk : 3 ≤ k) (hk0 : 0 < k) {c : Fin k → BWVert r bl}
    (hinj : Function.Injective c) (hadj : ∀ s, (blowWall r bl).Adj (c s) (c (cycNext hk0 s)))
    {s t : Fin k} (h1 : vx (c s) = vx (c (cycNext hk0 t)))
    (h2 : vy (c s) = vy (c (cycNext hk0 t))) (h3 : vx (c (cycNext hk0 s)) = vx (c t))
    (h4 : vy (c (cycNext hk0 s)) = vy (c t))
    (hne : ¬(vx (c (cycNext hk0 s)) = vx (c s) ∧ vy (c (cycNext hk0 s)) = vy (c s))) : False := by
  obtain ⟨e1, e2⟩ := edge_eq (hadj s) (hadj t).symm h1 h2 h3 h4 hne
  exact cyc_no_rev hk hk0 hinj e1 e2

/-- A simple cycle does not pass through a black corner of its bounding box (a black point
with minimal `y` and extremal `x`): such a point has only one neighbour in the box. -/
theorem cyc_black_corner (hbl : ∀ x y, bl x y = true → (x + y) % 2 = 0) {k : ℕ} (hk : 3 ≤ k)
    (hk0 : 0 < k) {c : Fin k → BWVert r bl} (hinj : Function.Injective c)
    (hadj : ∀ s, (blowWall r bl).Adj (c s) (c (cycNext hk0 s))) {j : Fin k}
    (hb : (vx (c j) + vy (c j)) % 2 = 1) (hy : ∀ s, vy (c j) ≤ vy (c s))
    (hx : (∀ s, vx (c s) ≤ vx (c j)) ∨ (∀ s, vx (c j) ≤ vx (c s))) : False := by
  have hp : (blowWall r bl).Adj (c j) (c (cycPrev hk0 j)) := by
    have h := hadj (cycPrev hk0 j)
    rw [cycNext_cycPrev] at h
    exact h.symm
  have hn := hadj j
  have cn := adj_cases hbl hn
  have cp := adj_cases hbl hp
  have yn := hy (cycNext hk0 j)
  have yp := hy (cycPrev hk0 j)
  apply cyc_prev_ne_next hk hk0 hinj j
  rcases hx with hx | hx
  · have xn := hx (cycNext hk0 j)
    have xp := hx (cycPrev hk0 j)
    exact (edge_eq hp hn rfl rfl (by omega) (by omega) (by omega)).2
  · have xn := hx (cycNext hk0 j)
    have xp := hx (cycPrev hk0 j)
    exact (edge_eq hp hn rfl rfl (by omega) (by omega) (by omega)).2

theorem pick_row {k : ℕ} {c : Fin k → BWVert r bl} {u w : Fin k} {x y j : ℕ} (hj : j ≤ 1)
    (hu : vx (c u) = x) (hw : vx (c w) = x) (hne : vy (c u) ≠ vy (c w))
    (hu' : y ≤ vy (c u) ∧ vy (c u) ≤ y + 1) (hw' : y ≤ vy (c w) ∧ vy (c w) ≤ y + 1) :
    ∃ s, vx (c s) = x ∧ vy (c s) = y + j := by
  by_cases h : vy (c u) = y + j
  · exact ⟨u, hu, h⟩
  · exact ⟨w, hw, by omega⟩

/-- A vertical step up starts at a white point. -/
theorem step_up (hbl : ∀ x y, bl x y = true → (x + y) % 2 = 0) {u v : BWVert r bl}
    (h : (blowWall r bl).Adj u v) (hy : vy v = vy u + 1) :
    vx v = vx u ∧ (vx u + vy u) % 2 = 0 := by
  have := adj_cases hbl h
  omega

/-- A vertical step down ends at a white point. -/
theorem step_down (hbl : ∀ x y, bl x y = true → (x + y) % 2 = 0) {u v : BWVert r bl}
    (h : (blowWall r bl).Adj u v) (hy : vy u = vy v + 1) :
    vx v = vx u ∧ (vx v + vy v) % 2 = 0 := by
  have := adj_cases hbl h
  omega

/-- A step that changes `x` keeps `y`. -/
theorem step_horiz (hbl : ∀ x y, bl x y = true → (x + y) % 2 = 0) {u v : BWVert r bl}
    (h : (blowWall r bl).Adj u v) (hx : vx v ≠ vx u) : vy v = vy u := by
  have := adj_cases hbl h
  omega

/-- A simple cycle whose points lie on one line has all its points in one column. -/
theorem cyc_one_line (hbl : ∀ x y, bl x y = true → (x + y) % 2 = 0) {k : ℕ} (hk : 3 ≤ k)
    (hk0 : 0 < k) {c : Fin k → BWVert r bl} (hinj : Function.Injective c)
    (hadj : ∀ s, (blowWall r bl).Adj (c s) (c (cycNext hk0 s))) {am aM : Fin k}
    (ham : ∀ s, vx (c am) ≤ vx (c s)) (_haM : ∀ s, vx (c s) ≤ vx (c aM)) (y : ℕ)
    (hy : ∀ s, vy (c s) = y) : vx (c aM) = vx (c am) := by
  by_contra hX0
  have h0 := ham aM
  obtain ⟨s, t, h1, h2, h3, h4⟩ := cross_x hbl hk0 hadj (vx (c aM)) (a := am) (b := aM)
    (by omega) le_rfl
  exact cyc_no_rev_pt hk hk0 hinj hadj (s := s) (t := t) (by omega)
    ((hy s).trans (hy _).symm) (by omega) ((hy _).trans (hy t).symm) (by omega)

/-- Between the lines `θ - 1` and `θ`, both met by a simple cycle, the cycle makes vertical
steps in two distinct columns `x`, both with `x + θ` odd. -/
theorem cyc_vert_pair (hbl : ∀ x y, bl x y = true → (x + y) % 2 = 0) {k : ℕ} (hk : 3 ≤ k)
    (hk0 : 0 < k) {c : Fin k → BWVert r bl} (hinj : Function.Injective c)
    (hadj : ∀ s, (blowWall r bl).Adj (c s) (c (cycNext hk0 s))) (θ : ℕ) {a b : Fin k}
    (ha : vy (c a) < θ) (hb : θ ≤ vy (c b)) :
    ∃ s t : Fin k, vx (c s) ≠ vx (c t) ∧ (vx (c s) + θ) % 2 = 1 ∧ (vx (c t) + θ) % 2 = 1 := by
  obtain ⟨s, t, hs, hs', ht, ht'⟩ := cross_y hbl hk0 hadj θ ha hb
  obtain ⟨es, ps⟩ := step_up hbl (hadj s) (by omega)
  obtain ⟨et, pt⟩ := step_down hbl (hadj t) (by omega)
  refine ⟨s, t, ?_, by omega, by omega⟩
  intro h
  exact cyc_no_rev_pt hk hk0 hinj hadj (s := s) (t := t) (by omega) (by omega) (by omega)
    (by omega) (by omega)

/-- Between the columns `θ - 1` and `θ`, both met by a simple cycle, each of the two columns
holds points of the cycle on two different lines. -/
theorem cyc_column_pair (hbl : ∀ x y, bl x y = true → (x + y) % 2 = 0) {k : ℕ} (hk : 3 ≤ k)
    (hk0 : 0 < k) {c : Fin k → BWVert r bl} (hinj : Function.Injective c)
    (hadj : ∀ s, (blowWall r bl).Adj (c s) (c (cycNext hk0 s))) (θ : ℕ) {a b : Fin k}
    (ha : vx (c a) < θ) (hb : θ ≤ vx (c b)) :
    ∃ u w u' w' : Fin k, vx (c u) + 1 = θ ∧ vx (c w) + 1 = θ ∧ vy (c u) ≠ vy (c w) ∧
      vx (c u') = θ ∧ vx (c w') = θ ∧ vy (c u') ≠ vy (c w') := by
  obtain ⟨p, q, hp1, hp2, hq1, hq2⟩ := cross_x hbl hk0 hadj θ ha hb
  have yp := step_horiz hbl (hadj p) (by omega)
  have yq := step_horiz hbl (hadj q) (by omega)
  have hpq : vy (c p) ≠ vy (c (cycNext hk0 q)) := by
    intro h
    exact cyc_no_rev_pt hk hk0 hinj hadj (s := p) (t := q) (by omega) h (by omega) (by omega)
      (by omega)
  exact ⟨p, cycNext hk0 q, cycNext hk0 p, q, hp1, hq2, hpq, hp2, hq1, by omega⟩

/-- A simple cycle on the two lines `y0`, `y0 + 1` that spans at least three columns has length
at least `10`, or its points are the six points of a brick. -/
theorem cyc_two_lines (hbl : ∀ x y, bl x y = true → (x + y) % 2 = 0) {k : ℕ} (hk : 3 ≤ k)
    (hk0 : 0 < k) {c : Fin k → BWVert r bl} (hinj : Function.Injective c)
    (hadj : ∀ s, (blowWall r bl).Adj (c s) (c (cycNext hk0 s))) {am aM : Fin k} (y0 : ℕ)
    (ham : ∀ s, vx (c am) ≤ vx (c s)) (haM : ∀ s, vx (c s) ≤ vx (c aM))
    (hY : ∀ s, y0 ≤ vy (c s) ∧ vy (c s) ≤ y0 + 1) (hX2 : vx (c am) + 2 ≤ vx (c aM))
    (hcnt : 2 * (vx (c aM) - vx (c am)) + 2 ≤ k) :
    10 ≤ k ∨ ∃ x0, (x0 + y0) % 2 = 0 ∧ (∀ s, x0 ≤ vx (c s) ∧ vx (c s) ≤ x0 + 2) ∧
      ∀ i j, i ≤ 2 → j ≤ 1 → ∃ s, vx (c s) = x0 + i ∧ vy (c s) = y0 + j := by
  obtain ⟨_, _, u2, w2, _, _, _, hu2, hw2, hne2⟩ :=
    cyc_column_pair hbl hk hk0 hinj hadj (vx (c aM)) (a := am) (b := aM) (by omega) le_rfl
  obtain ⟨u3, w3, u4, w4, hu3, hw3, hne3, hu4, hw4, hne4⟩ :=
    cyc_column_pair hbl hk hk0 hinj hadj (vx (c am) + 1) (a := am) (b := aM) (by omega)
      (by omega)
  have hR : (vx (c aM) + y0) % 2 = 0 := by
    by_contra hodd
    obtain ⟨j, hj1, hj2⟩ := pick_row (j := 0) (by norm_num) hu2 hw2 hne2 (hY u2) (hY w2)
    exact cyc_black_corner hbl hk hk0 hinj hadj (j := j) (by omega)
      (fun s => by have := hY s; omega) (Or.inl fun s => by have := haM s; omega)
  have hL : (vx (c am) + y0) % 2 = 0 := by
    by_contra hodd
    obtain ⟨j, hj1, hj2⟩ := pick_row (j := 0) (x := vx (c am)) (by norm_num) (by omega)
      (by omega) hne3 (hY u3) (hY w3)
    exact cyc_black_corner hbl hk hk0 hinj hadj (j := j) (by omega)
      (fun s => by have := hY s; omega) (Or.inr fun s => by have := ham s; omega)
  by_cases hX4 : vx (c am) + 4 ≤ vx (c aM)
  · left
    omega
  right
  have hX2' : vx (c aM) = vx (c am) + 2 := by omega
  refine ⟨vx (c am), hL, fun s => ⟨ham s, by have := haM s; omega⟩, ?_⟩
  intro i j hi hj
  interval_cases i
  · exact pick_row hj (u := u3) (w := w3) (by omega) (by omega) hne3 (hY u3) (hY w3)
  · exact pick_row hj (u := u4) (w := w4) (by omega) (by omega) hne4 (hY u4) (hY w4)
  · exact pick_row hj (u := u2) (w := w2) (by omega) (by omega) hne2 (hY u2) (hY w2)

/-- **Cycle classification for blow-ups of `W_r`.** If every marked point is white, the points of
a simple cycle of `blowWall r bl` are all equal, or the cycle has length at least `10`, or the
points of the cycle are exactly the six points `(x0 + i, y0 + j)` (`i ≤ 2`, `j ≤ 1`, `x0 + y0`
even) of a brick. -/
theorem cycle_cases (hbl : ∀ x y, bl x y = true → (x + y) % 2 = 0) {k : ℕ} (hk : 3 ≤ k)
    (hk0 : 0 < k) {c : Fin k → BWVert r bl} (hinj : Function.Injective c)
    (hadj : ∀ s, (blowWall r bl).Adj (c s) (c (cycNext hk0 s))) :
    (∃ x y, ∀ s, vx (c s) = x ∧ vy (c s) = y) ∨ 10 ≤ k ∨
    ∃ x0 y0, (x0 + y0) % 2 = 0 ∧
      (∀ s, x0 ≤ vx (c s) ∧ vx (c s) ≤ x0 + 2 ∧ y0 ≤ vy (c s) ∧ vy (c s) ≤ y0 + 1) ∧
      ∀ i j, i ≤ 2 → j ≤ 1 → ∃ s, vx (c s) = x0 + i ∧ vy (c s) = y0 + j := by
  have hne : (univ : Finset (Fin k)).Nonempty := ⟨⟨0, hk0⟩, mem_univ _⟩
  obtain ⟨aM, -, haM⟩ := Finset.exists_max_image univ (fun s => vx (c s)) hne
  obtain ⟨am, -, ham⟩ := Finset.exists_min_image univ (fun s => vx (c s)) hne
  obtain ⟨bM, -, hbM⟩ := Finset.exists_max_image univ (fun s => vy (c s)) hne
  obtain ⟨bm, -, hbm⟩ := Finset.exists_min_image univ (fun s => vy (c s)) hne
  have X1 : ∀ s, vx (c am) ≤ vx (c s) := fun s => ham s (mem_univ s)
  have X2 : ∀ s, vx (c s) ≤ vx (c aM) := fun s => haM s (mem_univ s)
  have Y1 : ∀ s, vy (c bm) ≤ vy (c s) := fun s => hbm s (mem_univ s)
  have Y2 : ∀ s, vy (c s) ≤ vy (c bM) := fun s => hbM s (mem_univ s)
  clear haM ham hbM hbm
  have hcnt := steps_count hbl hk0 hadj am aM bm bM
  by_cases hY0 : vy (c bM) = vy (c bm)
  · left
    have hy : ∀ s, vy (c s) = vy (c bm) := fun s => le_antisymm ((Y2 s).trans hY0.le) (Y1 s)
    have hx := cyc_one_line hbl hk hk0 hinj hadj X1 X2 (vy (c bm)) hy
    exact ⟨vx (c am), vy (c bm), fun s => ⟨le_antisymm ((X2 s).trans hx.le) (X1 s), hy s⟩⟩
  have hbM1 := Y1 bM
  obtain ⟨s1, t1, hst1, ps1, pt1⟩ := cyc_vert_pair hbl hk hk0 hinj hadj (vy (c bm) + 1)
    (a := bm) (b := bM) (by omega) (by omega)
  have xs1 := X1 s1
  have xs1' := X2 s1
  have xt1 := X1 t1
  have xt1' := X2 t1
  by_cases hY3 : vy (c bm) + 3 ≤ vy (c bM)
  · right
    left
    omega
  by_cases hY2 : vy (c bm) + 2 = vy (c bM)
  · right
    left
    obtain ⟨s2, t2, hst2, ps2, pt2⟩ := cyc_vert_pair hbl hk hk0 hinj hadj (vy (c bm) + 2)
      (a := bm) (b := bM) (by omega) (by omega)
    have xs2 := X1 s2
    have xs2' := X2 s2
    have xt2 := X1 t2
    have xt2' := X2 t2
    omega
  have hYone : vy (c bM) = vy (c bm) + 1 := by omega
  rcases cyc_two_lines hbl hk hk0 hinj hadj (vy (c bm)) X1 X2
      (fun s => ⟨Y1 s, by have := Y2 s; omega⟩) (by omega) (by omega) with
    h | ⟨x0, hp, hbox, hvis⟩
  · exact Or.inr (Or.inl h)
  · refine Or.inr (Or.inr ⟨x0, vy (c bm), hp, fun s => ?_, hvis⟩)
    have := hbox s
    have := Y1 s
    have := Y2 s
    omega

/-- On a marked (white) point visited by a simple cycle, the cycle runs through three
consecutive vertices of its hexagon. -/
theorem blown_visit (hbl : ∀ x y, bl x y = true → (x + y) % 2 = 0) {k : ℕ} (hk : 3 ≤ k)
    (hk0 : 0 < k) {c : Fin k → BWVert r bl} (hinj : Function.Injective c)
    (hadj : ∀ s, (blowWall r bl).Adj (c s) (c (cycNext hk0 s))) (j : Fin k)
    (hb : bl (vx (c j)) (vy (c j)) = true) :
    ∃ a : Fin k, vx (c a) = vx (c j) ∧ vy (c a) = vy (c j) ∧
      vx (c (cycNext hk0 a)) = vx (c j) ∧ vy (c (cycNext hk0 a)) = vy (c j) ∧
      vx (c (cycNext hk0 (cycNext hk0 a))) = vx (c j) ∧
      vy (c (cycNext hk0 (cycNext hk0 a))) = vy (c j) := by
  have hp : (blowWall r bl).Adj (c j) (c (cycPrev hk0 j)) := by
    have h := hadj (cycPrev hk0 j)
    rw [cycNext_cycPrev] at h
    exact h.symm
  have hn := hadj j
  by_cases ho : vk (c j) % 2 = 1
  · obtain ⟨e1, e2⟩ := odd_nbr hn ho
    obtain ⟨e3, e4⟩ := odd_nbr hp ho
    refine ⟨cycPrev hk0 j, e3, e4, ?_⟩
    rw [cycNext_cycPrev]
    exact ⟨rfl, rfl, e1, e2⟩
  have hne := cyc_prev_ne_next hk hk0 hinj j
  by_cases hin : vx (c (cycNext hk0 j)) = vx (c j) ∧ vy (c (cycNext hk0 j)) = vy (c j)
  · have hpar := same_pt_hex hn hin.1 hin.2
    have ho' : vk (c (cycNext hk0 j)) % 2 = 1 := by omega
    obtain ⟨e1, e2⟩ := odd_nbr (hadj (cycNext hk0 j)) ho'
    exact ⟨j, rfl, rfl, hin.1, hin.2, by omega, by omega⟩
  by_cases hin' : vx (c (cycPrev hk0 j)) = vx (c j) ∧ vy (c (cycPrev hk0 j)) = vy (c j)
  · have hpar := same_pt_hex hp hin'.1 hin'.2
    have ho' : vk (c (cycPrev hk0 j)) % 2 = 1 := by omega
    have hp2 : (blowWall r bl).Adj (c (cycPrev hk0 j)) (c (cycPrev hk0 (cycPrev hk0 j))) := by
      have h := hadj (cycPrev hk0 (cycPrev hk0 j))
      rw [cycNext_cycPrev] at h
      exact h.symm
    obtain ⟨e1, e2⟩ := odd_nbr hp2 ho'
    refine ⟨cycPrev hk0 (cycPrev hk0 j), by omega, by omega, ?_⟩
    rw [cycNext_cycPrev, cycNext_cycPrev]
    exact ⟨hin'.1, hin'.2, rfl, rfl⟩
  exfalso
  apply hne
  have m1 := marked_ext hbl hn hb hin
  have m2 := marked_ext hbl hp hb hin'
  exact (edge_eq hp hn rfl rfl (by omega) (by omega) hin').2

end Cycles

/-! ### The brick wall: Lemma `lem:wall` -/

theorem hbl_false : ∀ x y : ℕ, (fun _ _ => false : ℕ → ℕ → Bool) x y = true → (x + y) % 2 = 0 := by
  intro x y h
  simp at h

theorem bw0_eq {r : ℕ} {u v : BWVert r (fun _ _ => false)} (hx : vx u = vx v) (hy : vy u = vy v) :
    u = v := by
  have hu : vk u = 0 := (vk_cases u).resolve_right (by simp)
  have hv : vk v = 0 := (vk_cases v).resolve_right (by simp)
  exact bw_ext hx hy (by rw [hu, hv])

theorem brickWall_cycle_aux {r k : ℕ} (hk : 3 ≤ k) (hk0 : 0 < k)
    {c : Fin k → BWVert r (fun _ _ => false)} (hinj : Function.Injective c)
    (hadj : ∀ s, (brickWall r).Adj (c s) (c (cycNext hk0 s))) :
    10 ≤ k ∨ (k = 6 ∧ ∃ b y, b < 3 * r ∧ y < 2 * r ∧
      ∀ v, v ∈ Set.range c ↔ InBrick (2 * b + y % 2) y (vx v) (vy v)) := by
  rcases cycle_cases hbl_false hk hk0 hinj hadj with ⟨x, y, hxy⟩ | h10 |
      ⟨x0, y0, hp, hbox, hvis⟩
  · exfalso
    have e : c ⟨0, hk0⟩ = c ⟨1, by omega⟩ :=
      bw0_eq ((hxy _).1.trans (hxy _).1.symm) ((hxy _).2.trans (hxy _).2.symm)
    have h01 : (0 : ℕ) = 1 := congrArg Fin.val (hinj e)
    omega
  · exact Or.inl h10
  right
  obtain ⟨f, hf⟩ : ∃ f : Fin k → Fin 3 × Fin 2,
      ∀ s, (f s).1.val = vx (c s) - x0 ∧ (f s).2.val = vy (c s) - y0 :=
    ⟨fun s => (⟨vx (c s) - x0, by have := hbox s; omega⟩,
      ⟨vy (c s) - y0, by have := hbox s; omega⟩), fun s => ⟨rfl, rfl⟩⟩
  have hfinj : Function.Injective f := by
    intro s t h
    have h1 : (f s).1.val = (f t).1.val := congrArg (fun z : Fin 3 × Fin 2 => z.1.val) h
    have h2 : (f s).2.val = (f t).2.val := congrArg (fun z : Fin 3 × Fin 2 => z.2.val) h
    have := hf s
    have := hf t
    have := hbox s
    have := hbox t
    exact hinj (bw0_eq (by omega) (by omega))
  have hfsurj : Function.Surjective f := by
    intro z
    obtain ⟨s, hs1, hs2⟩ := hvis z.1.val z.2.val (by have := z.1.isLt; omega)
      (by have := z.2.isLt; omega)
    refine ⟨s, Prod.ext (Fin.ext ?_) (Fin.ext ?_)⟩
    · rw [(hf s).1]
      omega
    · rw [(hf s).2]
      omega
  have hk6 : k = 6 := by
    have := Fintype.card_of_bijective ⟨hfinj, hfsurj⟩
    simp only [Fintype.card_fin, Fintype.card_prod] at this
    omega
  obtain ⟨s20, h20x, h20y⟩ := hvis 2 0 (by norm_num) (by norm_num)
  obtain ⟨s01, h01x, h01y⟩ := hvis 0 1 (by norm_num) (by norm_num)
  have w20 := wallPt_v (c s20)
  have w01 := wallPt_v (c s01)
  unfold WallPt at w20 w01
  have e : 2 * (x0 / 2) + y0 % 2 = x0 := by omega
  refine ⟨hk6, x0 / 2, y0, by omega, by omega, fun v => ?_⟩
  rw [e]
  constructor
  · rintro ⟨s, rfl⟩
    exact hbox s
  · rintro ⟨h1, h2, h3, h4⟩
    obtain ⟨s, hs1, hs2⟩ := hvis (vx v - x0) (vy v - y0) (by omega) (by omega)
    exact ⟨s, bw0_eq (by omega) (by omega)⟩

/-- Every cycle of the brick wall `W_r` has length `6` or at least `10`. -/
theorem _root_.ConwayThrackle.brickWall_cycle {r k : ℕ} (h : HasSimpleCycle (brickWall r) k) : k = 6 ∨ 10 ≤ k := by
  obtain ⟨hk, c, hinj, hadj⟩ := h
  rcases brickWall_cycle_aux hk (by omega) hinj hadj with h | ⟨h, -⟩
  · exact Or.inr h
  · exact Or.inl h

/-- Every `6`-cycle of `W_r` has as vertex set a brick: the six points
`(x - 1, y), (x, y), (x + 1, y), (x + 1, y + 1), (x, y + 1), (x - 1, y + 1)` with
`x = 2b + 1 + (y mod 2)`, `b < 3r`, `y < 2r`. -/
theorem _root_.ConwayThrackle.brickWall_six_cycle {r : ℕ} {c : Fin 6 → BWVert r (fun _ _ => false)}
    (hinj : Function.Injective c)
    (hadj : ∀ s, (brickWall r).Adj (c s) (c (cycNext (by norm_num) s))) :
    ∃ b y, b < 3 * r ∧ y < 2 * r ∧
      ∀ v, v ∈ Set.range c ↔ InBrick (2 * b + y % 2) y (vx v) (vy v) := by
  rcases brickWall_cycle_aux (by norm_num) (by norm_num) hinj hadj with h | ⟨-, h⟩
  · omega
  · exact h

/-- **Lemma `lem:wall`** (compared form: `ConwayThrackle.lem_wall`): every cycle of the brick wall
`W_r` has length `6` or at least `10`, and the vertex set of every `6`-cycle of `W_r` is a brick
(`InBrick (2b + (y mod 2)) y`, with `b < 3r` and `y < 2r`; a cycle is given as an injective map
`Fin 6 → V` with cyclically consecutive vertices adjacent). -/
theorem brickWall_lem_wall (r : ℕ) :
    (∀ k, HasSimpleCycle (brickWall r) k → k = 6 ∨ 10 ≤ k) ∧
    ∀ c : Fin 6 → BWVert r (fun _ _ => false), Function.Injective c →
      (∀ s, (brickWall r).Adj (c s) (c (cycNext (by norm_num) s))) →
      ∃ b y, b < 3 * r ∧ y < 2 * r ∧
        ∀ v, v ∈ Set.range c ↔ InBrick (2 * b + y % 2) y (vx v) (vy v) :=
  ⟨fun _ h => brickWall_cycle h, fun _ hinj hadj => brickWall_six_cycle hinj hadj⟩

/-! ### Cycles of `G₂₁(r)` -/

theorem G21_hbl : ∀ x y, blown21 x y = true → (x + y) % 2 = 0 := fun _ _ h => blown21_white h

theorem fiber_ge_one {k : ℕ} (code : Fin k → ℕ) (s : Fin k) (b : ℕ) (h : code s = b) :
    1 ≤ (univ.filter (fun t => code t = b)).card := by
  have hs : s ∈ univ.filter (fun t => code t = b) := by simp [h]
  have := Finset.card_pos.mpr ⟨s, hs⟩
  omega

theorem fiber_ge_three {k : ℕ} (code : Fin k → ℕ) {a1 a2 a3 : Fin k} (b : ℕ) (h12 : a1 ≠ a2)
    (h13 : a1 ≠ a3) (h23 : a2 ≠ a3) (h1 : code a1 = b) (h2 : code a2 = b) (h3 : code a3 = b) :
    3 ≤ (univ.filter (fun t => code t = b)).card := by
  have hsub : ({a1, a2, a3} : Finset (Fin k)) ⊆ univ.filter (fun t => code t = b) := by
    intro t ht
    simp only [mem_insert, mem_singleton] at ht
    simp only [mem_filter, mem_univ, true_and]
    rcases ht with rfl | rfl | rfl <;> assumption
  have hc : ({a1, a2, a3} : Finset (Fin k)).card = 3 :=
    Finset.card_eq_three.mpr ⟨a1, a2, a3, h12, h13, h23, rfl⟩
  rw [← hc]
  exact Finset.card_le_card hsub

theorem G21_cycle_aux {r k : ℕ} (hk : 3 ≤ k) (hk0 : 0 < k) {c : Fin k → G21Vert r}
    (hinj : Function.Injective c) (hadj : ∀ s, (G21 r).Adj (c s) (c (cycNext hk0 s))) :
    10 ≤ k ∨ (k = 6 ∧ ∃ x y, blown21 x y = true ∧
      ∀ v, v ∈ Set.range c ↔ (vx v = x ∧ vy v = y)) := by
  rcases cycle_cases G21_hbl hk hk0 hinj hadj with ⟨x, y, hxy⟩ | h10 |
      ⟨x0, y0, hp, hbox, hvis⟩
  · -- all vertices on one point, which is blown up: the cycle is its hexagon
    right
    have hb : blown21 x y = true := by
      by_contra hb
      have h0 : ∀ s, vk (c s) = 0 := fun s =>
        (vk_cases (c s)).resolve_right (by rw [(hxy s).1, (hxy s).2]; exact hb)
      have e : c ⟨0, hk0⟩ = c ⟨1, by omega⟩ :=
        bw_ext ((hxy _).1.trans (hxy _).1.symm) ((hxy _).2.trans (hxy _).2.symm)
          ((h0 _).trans (h0 _).symm)
      have h01 : (0 : ℕ) = 1 := congrArg Fin.val (hinj e)
      omega
    have hginj : Function.Injective (fun s : Fin k => (⟨vk (c s), vk_lt _⟩ : Fin 6)) := by
      intro s t h
      have h1 : vk (c s) = vk (c t) := congrArg Fin.val h
      exact hinj (bw_ext ((hxy s).1.trans (hxy t).1.symm) ((hxy s).2.trans (hxy t).2.symm) h1)
    have hk6 : k ≤ 6 := by
      have := Fintype.card_le_of_injective _ hginj
      simpa using this
    have hev : Even k := even_of_coloring_two_cycle bwColoring ⟨hk, c, hinj, hadj⟩
    have hk46 : k = 4 ∨ k = 6 := by
      obtain ⟨m, hm⟩ := hev
      omega
    rcases hk46 with h4 | h6
    · exfalso
      subst h4
      apply no_four_cycle_in_fin6
      refine ⟨fun s => ⟨vk (c s), vk_lt _⟩, hginj, fun s => ?_⟩
      have h := same_pt_hex (hadj s) ((hxy _).1.trans (hxy _).1.symm)
        ((hxy _).2.trans (hxy _).2.symm)
      simp only [hexStepAdjBool, Bool.or_eq_true, Nat.beq_eq]
      exact h
    · refine ⟨h6, x, y, hb, fun v => ⟨?_, ?_⟩⟩
      · rintro ⟨s, rfl⟩
        exact hxy s
      · rintro ⟨h1, h2⟩
        have hbij := (Fintype.bijective_iff_injective_and_card _).mpr ⟨hginj, by simp [h6]⟩
        obtain ⟨s, hs⟩ := hbij.2 ⟨vk v, vk_lt v⟩
        exact ⟨s, bw_ext ((hxy s).1.trans h1.symm) ((hxy s).2.trans h2.symm)
          (congrArg Fin.val hs)⟩
  · exact Or.inl h10
  -- the points of a brick: two of its three white points are blown up
  left
  obtain ⟨code, hcode⟩ : ∃ code : Fin k → ℕ,
      ∀ t, code t = 3 * (vy (c t) - y0) + (vx (c t) - x0) := ⟨_, fun _ => rfl⟩
  obtain ⟨F, hF⟩ : ∃ F : ℕ → ℕ, ∀ b, F b = (univ.filter (fun t => code t = b)).card :=
    ⟨_, fun _ => rfl⟩
  have hsum := Finset.card_eq_sum_card_fiberwise (f := code) (s := univ) (t := range 6)
    (by
      intro t _
      simp only [Finset.mem_coe, Finset.mem_range]
      rw [hcode t]
      have := hbox t
      omega)
  rw [Finset.card_univ, Fintype.card_fin] at hsum
  have hsum' : k = ∑ b ∈ range 6, F b :=
    hsum.trans (Finset.sum_congr rfl (fun b _ => (hF b).symm))
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at hsum'
  have hF1 : ∀ i j, i ≤ 2 → j ≤ 1 → 1 ≤ F (3 * j + i) := by
    intro i j hi hj
    obtain ⟨s, hs1, hs2⟩ := hvis i j hi hj
    rw [hF]
    exact fiber_ge_one code s _ (by rw [hcode s]; omega)
  have hF3 : ∀ i j, i ≤ 2 → j ≤ 1 → blown21 (x0 + i) (y0 + j) = true → 3 ≤ F (3 * j + i) := by
    intro i j hi hj hb
    obtain ⟨s, hs1, hs2⟩ := hvis i j hi hj
    rw [← hs1, ← hs2] at hb
    obtain ⟨a, h1, h2, h3, h4, h5, h6⟩ := blown_visit G21_hbl hk hk0 hinj hadj s hb
    have hbs := hbox s
    rw [hF]
    exact fiber_ge_three code (a1 := a) (a2 := cycNext hk0 a)
      (a3 := cycNext hk0 (cycNext hk0 a)) _
      (cycNext_ne_self_of_ge_two (by omega) a).symm
      (cycNext_cycNext_ne_self_of_ge_three hk a).symm
      (cycNext_ne_self_of_ge_two (by omega) (cycNext hk0 a)).symm
      (by rw [hcode]; omega) (by rw [hcode]; omega) (by rw [hcode]; omega)
  have a0 : 1 ≤ F 0 := hF1 0 0 (by norm_num) (by norm_num)
  have a1 : 1 ≤ F 1 := hF1 1 0 (by norm_num) (by norm_num)
  have a2 : 1 ≤ F 2 := hF1 2 0 (by norm_num) (by norm_num)
  have a3 : 1 ≤ F 3 := hF1 0 1 (by norm_num) (by norm_num)
  have a4 : 1 ≤ F 4 := hF1 1 1 (by norm_num) (by norm_num)
  have a5 : 1 ≤ F 5 := hF1 2 1 (by norm_num) (by norm_num)
  have w0 : (x0 + 3 * y0) % 6 ≠ 0 → 3 ≤ F 0 := fun h =>
    hF3 0 0 (by norm_num) (by norm_num) (blown21_iff.mpr ⟨by omega, by omega⟩)
  have w2 : (x0 + 2 + 3 * y0) % 6 ≠ 0 → 3 ≤ F 2 := fun h =>
    hF3 2 0 (by norm_num) (by norm_num) (blown21_iff.mpr ⟨by omega, by omega⟩)
  have w4 : (x0 + 1 + 3 * (y0 + 1)) % 6 ≠ 0 → 3 ≤ F 4 := fun h =>
    hF3 1 1 (by norm_num) (by norm_num) (blown21_iff.mpr ⟨by omega, by omega⟩)
  omega

/-- **`thm_families` (i), cycles**: every cycle of `G₂₁(r)` has length `6` or at least `10`. -/
theorem _root_.ConwayThrackle.G21_cycle_ge_ten {r k : ℕ} (h : HasSimpleCycle (G21 r) k) : k = 6 ∨ 10 ≤ k := by
  obtain ⟨hk, c, hinj, hadj⟩ := h
  rcases G21_cycle_aux hk (by omega) hinj hadj with h | ⟨h, -⟩
  · exact Or.inr h
  · exact Or.inl h

/-- Every `6`-cycle of `G₂₁(r)` is the hexagon of a blown-up point: its vertex set is the set of
the six vertices `(x, y, k)` of that point. -/
theorem _root_.ConwayThrackle.G21_six_cycle_hexagon {r : ℕ} {c : Fin 6 → G21Vert r} (hinj : Function.Injective c)
    (hadj : ∀ s, (G21 r).Adj (c s) (c (cycNext (by norm_num) s))) :
    ∃ x y, blown21 x y = true ∧ ∀ v, v ∈ Set.range c ↔ (vx v = x ∧ vy v = y) := by
  rcases G21_cycle_aux (by norm_num) (by norm_num) hinj hadj with h | ⟨-, h⟩
  · omega
  · exact h

/-- **`thm_families` (i)**: `G₂₁(r)` contains no `4`-cycle. -/
theorem _root_.ConwayThrackle.G21_no_c4 (r : ℕ) : ¬ HasSimpleCycle (G21 r) 4 := fun h => by
  rcases G21_cycle_ge_ten h with h | h <;> omega

/-- **`thm_families` (i)**: `G₂₁(r)` contains no `8`-cycle. -/
theorem _root_.ConwayThrackle.G21_no_c8 (r : ℕ) : ¬ HasSimpleCycle (G21 r) 8 := fun h => by
  rcases G21_cycle_ge_ten h with h | h <;> omega

theorem _root_.ConwayThrackle.G21_cycleGraph4_free (r : ℕ) : (SimpleGraph.cycleGraph 4).Free (G21 r) := fun h =>
  G21_no_c4 r ((hasSimpleCycle_iff_isContained (G21 r) (by norm_num)).mpr h)

theorem _root_.ConwayThrackle.G21_cycleGraph8_free (r : ℕ) : (SimpleGraph.cycleGraph 8).Free (G21 r) := fun h =>
  G21_no_c8 r ((hasSimpleCycle_iff_isContained (G21 r) (by norm_num)).mpr h)

/-! ### The twelve-vertex clause: theta graphs, figure-eights and dumbbells -/

section PathTools

variable {V : Type*} {G : SimpleGraph V}

/-- Consecutive vertices of a path, by index. -/
theorem path_adj {l : ℕ} (P : GraphPath G l) (i j : ℕ) (hi : i < l + 1) (hj : j < l + 1)
    (h : j = i + 1) : G.Adj (P.vert ⟨i, hi⟩) (P.vert ⟨j, hj⟩) := by
  subst h
  have e1 : (⟨i, hi⟩ : Fin (l + 1)) = Fin.castSucc ⟨i, by omega⟩ := Fin.ext rfl
  have e2 : (⟨i + 1, hj⟩ : Fin (l + 1)) = Fin.succ ⟨i, by omega⟩ := Fin.ext rfl
  rw [e1, e2]
  exact P.adj _

/-- The index form of "the common vertices of two internally disjoint paths are their ends". -/
theorem idx_cases {n m i j : ℕ} {hi : i < n + 1} {hj : j < m + 1}
    (h : ((⟨i, hi⟩ : Fin (n + 1)) = 0 ∧ (⟨j, hj⟩ : Fin (m + 1)) = 0) ∨
      ((⟨i, hi⟩ : Fin (n + 1)) = Fin.last n ∧ (⟨j, hj⟩ : Fin (m + 1)) = Fin.last m)) :
    (i = 0 ∧ j = 0) ∨ (i = n ∧ j = m) := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨congrArg Fin.val h1, congrArg Fin.val h2⟩
  · exact Or.inr ⟨congrArg Fin.val h1, congrArg Fin.val h2⟩

/-- A theta graph with paths of lengths `a`, `b`, `c` has at least `a + b + c - 1` vertices. -/
theorem theta_count [DecidableEq V] {a b c : ℕ} (P : GraphPath G a) (Q : GraphPath G b)
    (R : GraphPath G c) (S : Finset V) (e0 : P.vert 0 = Q.vert 0)
    (el : P.vert (Fin.last a) = Q.vert (Fin.last b))
    (dPQ : ∀ i j, P.vert i = Q.vert j → (i = 0 ∧ j = 0) ∨ (i = Fin.last a ∧ j = Fin.last b))
    (dPR : ∀ i j, P.vert i = R.vert j → (i = 0 ∧ j = 0) ∨ (i = Fin.last a ∧ j = Fin.last c))
    (dQR : ∀ i j, Q.vert i = R.vert j → (i = 0 ∧ j = 0) ∨ (i = Fin.last b ∧ j = Fin.last c))
    (sP : ∀ i, P.vert i ∈ S) (sQ : ∀ i, Q.vert i ∈ S) (sR : ∀ i, R.vert i ∈ S) :
    a + b + c ≤ S.card + 1 := by
  have hA : (univ.image P.vert).card = a + 1 := by
    rw [card_image_of_injective _ P.inj, card_univ, Fintype.card_fin]
  have hB : (univ.image Q.vert).card = b + 1 := by
    rw [card_image_of_injective _ Q.inj, card_univ, Fintype.card_fin]
  have hC : (univ.image R.vert).card = c + 1 := by
    rw [card_image_of_injective _ R.inj, card_univ, Fintype.card_fin]
  have hAB : univ.image P.vert ∩ univ.image Q.vert ⊆ {P.vert 0, P.vert (Fin.last a)} := by
    intro v hv
    rw [mem_inter, mem_image, mem_image] at hv
    obtain ⟨⟨i, -, rfl⟩, ⟨j, -, hj⟩⟩ := hv
    rcases dPQ i j hj.symm with ⟨h1, -⟩ | ⟨h1, -⟩
    · rw [h1]
      exact mem_insert_self _ _
    · rw [h1]
      exact mem_insert_of_mem (mem_singleton_self _)
  have hABC : (univ.image P.vert ∪ univ.image Q.vert) ∩ univ.image R.vert ⊆
      {P.vert 0, P.vert (Fin.last a)} := by
    intro v hv
    rw [mem_inter, mem_union, mem_image, mem_image, mem_image] at hv
    obtain ⟨⟨i, -, rfl⟩ | ⟨i, -, rfl⟩, ⟨j, -, hj⟩⟩ := hv
    · rcases dPR i j hj.symm with ⟨h1, -⟩ | ⟨h1, -⟩
      · rw [h1]
        exact mem_insert_self _ _
      · rw [h1]
        exact mem_insert_of_mem (mem_singleton_self _)
    · rcases dQR i j hj.symm with ⟨h1, -⟩ | ⟨h1, -⟩
      · rw [h1, ← e0]
        exact mem_insert_self _ _
      · rw [h1, ← el]
        exact mem_insert_of_mem (mem_singleton_self _)
  have hsub : univ.image P.vert ∪ univ.image Q.vert ∪ univ.image R.vert ⊆ S := by
    intro v hv
    rw [mem_union, mem_union, mem_image, mem_image, mem_image] at hv
    rcases hv with (⟨i, -, rfl⟩ | ⟨i, -, rfl⟩) | ⟨i, -, rfl⟩
    · exact sP i
    · exact sQ i
    · exact sR i
  have c1 := card_union_add_card_inter (univ.image P.vert) (univ.image Q.vert)
  have c2 := card_union_add_card_inter (univ.image P.vert ∪ univ.image Q.vert) (univ.image R.vert)
  have c3 := card_le_card hAB
  have c4 := card_le_card hABC
  have c5 : ({P.vert 0, P.vert (Fin.last a)} : Finset V).card ≤ 2 := card_le_two
  have c6 := card_le_card hsub
  omega

/-- The closed walk along `P` from `P.vert 0` to `P.vert (Fin.last a)`, and back along `Q`. -/
def twoPathsCyc {a b : ℕ} (P : GraphPath G a) (Q : GraphPath G b) (t : Fin (a + b)) : V :=
  if h : t.val ≤ a then P.vert ⟨t.val, by omega⟩ else Q.vert ⟨a + b - t.val, by omega⟩

theorem twoPathsCyc_P {a b : ℕ} (P : GraphPath G a) (Q : GraphPath G b) (t : Fin (a + b))
    (i : ℕ) (hi : i < a + 1) (h : t.val = i) : twoPathsCyc P Q t = P.vert ⟨i, hi⟩ := by
  unfold twoPathsCyc
  split
  · exact congrArg P.vert (Fin.ext h)
  · rename_i hn
    exact absurd (show t.val ≤ a by omega) hn

theorem twoPathsCyc_Q {a b : ℕ} (P : GraphPath G a) (Q : GraphPath G b) (t : Fin (a + b))
    (j : ℕ) (hj : j < b + 1) (hjb : j < b) (h : t.val + j = a + b) :
    twoPathsCyc P Q t = Q.vert ⟨j, hj⟩ := by
  unfold twoPathsCyc
  split
  · rename_i hn
    exact absurd hn (show ¬t.val ≤ a by omega)
  · exact congrArg Q.vert (Fin.ext (show a + b - t.val = j by omega))

theorem twoPathsCyc_inj {a b : ℕ} (P : GraphPath G a) (Q : GraphPath G b)
    (disj : ∀ i j, P.vert i = Q.vert j → (i = 0 ∧ j = 0) ∨ (i = Fin.last a ∧ j = Fin.last b)) :
    Function.Injective (twoPathsCyc P Q) := by
  intro t t' h
  have ht1 := t.isLt
  have ht2 := t'.isLt
  apply Fin.ext
  by_cases hA : t.val ≤ a <;> by_cases hB : t'.val ≤ a
  · rw [twoPathsCyc_P P Q t t.val (by omega) rfl, twoPathsCyc_P P Q t' t'.val (by omega) rfl]
      at h
    have h' := congrArg Fin.val (P.inj h)
    exact h'
  · exfalso
    rw [twoPathsCyc_P P Q t t.val (by omega) rfl,
      twoPathsCyc_Q P Q t' (a + b - t'.val) (by omega) (by omega) (by omega)] at h
    rcases idx_cases (disj _ _ h) with ⟨-, h2⟩ | ⟨-, h2⟩ <;> omega
  · exfalso
    rw [twoPathsCyc_Q P Q t (a + b - t.val) (by omega) (by omega) (by omega),
      twoPathsCyc_P P Q t' t'.val (by omega) rfl] at h
    rcases idx_cases (disj _ _ h.symm) with ⟨-, h2⟩ | ⟨-, h2⟩ <;> omega
  · rw [twoPathsCyc_Q P Q t (a + b - t.val) (by omega) (by omega) (by omega),
      twoPathsCyc_Q P Q t' (a + b - t'.val) (by omega) (by omega) (by omega)] at h
    have h' := congrArg Fin.val (Q.inj h)
    have h'' : a + b - t.val = a + b - t'.val := h'
    omega

theorem twoPathsCyc_adj {a b : ℕ} (P : GraphPath G a) (Q : GraphPath G b) (hb : 1 ≤ b)
    (h0 : 0 < a + b) (e0 : P.vert 0 = Q.vert 0) (el : P.vert (Fin.last a) = Q.vert (Fin.last b))
    (t : Fin (a + b)) : G.Adj (twoPathsCyc P Q t) (twoPathsCyc P Q (cycNext h0 t)) := by
  have htl := t.isLt
  have hn : (cycNext h0 t).val = (t.val + 1) % (a + b) := rfl
  have eL : P.vert ⟨a, by omega⟩ = Q.vert ⟨b, by omega⟩ := el
  have e0' : P.vert ⟨0, by omega⟩ = Q.vert ⟨0, by omega⟩ := e0
  by_cases hlast : t.val + 1 < a + b
  · have hn' : (cycNext h0 t).val = t.val + 1 := by
      rw [hn]
      exact Nat.mod_eq_of_lt hlast
    by_cases h1 : t.val < a
    · rw [twoPathsCyc_P P Q t t.val (by omega) rfl,
        twoPathsCyc_P P Q (cycNext h0 t) (t.val + 1) (by omega) hn']
      exact path_adj P t.val (t.val + 1) (by omega) (by omega) rfl
    · by_cases h2 : t.val = a
      · rw [twoPathsCyc_P P Q t a (by omega) h2,
          twoPathsCyc_Q P Q (cycNext h0 t) (b - 1) (by omega) (by omega) (by omega), eL]
        exact (path_adj Q (b - 1) b (by omega) (by omega) (by omega)).symm
      · rw [twoPathsCyc_Q P Q t (a + b - t.val) (by omega) (by omega) (by omega),
          twoPathsCyc_Q P Q (cycNext h0 t) (a + b - t.val - 1) (by omega) (by omega) (by omega)]
        exact (path_adj Q (a + b - t.val - 1) (a + b - t.val) (by omega) (by omega)
          (by omega)).symm
  · have hn' : (cycNext h0 t).val = 0 := by
      have e : t.val + 1 = a + b := by omega
      rw [hn, e, Nat.mod_self]
    rw [twoPathsCyc_P P Q (cycNext h0 t) 0 (by omega) hn', e0']
    by_cases h1 : t.val ≤ a
    · rw [twoPathsCyc_P P Q t a (by omega) (by omega), eL]
      exact (path_adj Q 0 b (by omega) (by omega) (by omega)).symm
    · rw [twoPathsCyc_Q P Q t 1 (by omega) (by omega) (by omega)]
      exact (path_adj Q 0 1 (by omega) (by omega) rfl).symm

/-- The vertices of two cycles, as a finset, lie in `S`. -/
theorem cycles_sub [DecidableEq V] {k₁ k₂ : ℕ} (C₁ : GraphCycle G k₁) (C₂ : GraphCycle G k₂)
    (S : Finset V) (s1 : ∀ i, C₁.vert i ∈ S) (s2 : ∀ j, C₂.vert j ∈ S) :
    univ.image C₁.vert ∪ univ.image C₂.vert ⊆ S := by
  intro v hv
  rw [mem_union, mem_image, mem_image] at hv
  rcases hv with ⟨i, -, rfl⟩ | ⟨j, -, rfl⟩
  · exact s1 i
  · exact s2 j

/-- Two cycles with exactly one common vertex have `k₁ + k₂ - 1` vertices. -/
theorem eight_count [DecidableEq V] {k₁ k₂ : ℕ} (C₁ : GraphCycle G k₁) (C₂ : GraphCycle G k₂)
    (i₀ : Fin k₁) {j₀ : Fin k₂} (hu : ∀ i j, C₁.vert i = C₂.vert j → i = i₀ ∧ j = j₀)
    (S : Finset V) (s1 : ∀ i, C₁.vert i ∈ S) (s2 : ∀ j, C₂.vert j ∈ S) :
    k₁ + k₂ ≤ S.card + 1 := by
  have hA : (univ.image C₁.vert).card = k₁ := by
    rw [card_image_of_injective _ C₁.inj, card_univ, Fintype.card_fin]
  have hB : (univ.image C₂.vert).card = k₂ := by
    rw [card_image_of_injective _ C₂.inj, card_univ, Fintype.card_fin]
  have hI : univ.image C₁.vert ∩ univ.image C₂.vert ⊆ {C₁.vert i₀} := by
    intro v hv
    rw [mem_inter, mem_image, mem_image] at hv
    obtain ⟨⟨i, -, rfl⟩, ⟨j, -, hj⟩⟩ := hv
    rw [(hu i j hj.symm).1]
    exact mem_singleton_self _
  have c1 := card_union_add_card_inter (univ.image C₁.vert) (univ.image C₂.vert)
  have c2 := card_le_card hI
  have c3 := card_le_card (cycles_sub C₁ C₂ S s1 s2)
  rw [card_singleton] at c2
  omega

/-- Two vertex-disjoint cycles have `k₁ + k₂` vertices. -/
theorem disj_cycles_card [DecidableEq V] {k₁ k₂ : ℕ} (C₁ : GraphCycle G k₁)
    (C₂ : GraphCycle G k₂) (hdisj : ∀ i j, C₁.vert i ≠ C₂.vert j) :
    (univ.image C₁.vert ∪ univ.image C₂.vert).card = k₁ + k₂ := by
  have hd : Disjoint (univ.image C₁.vert) (univ.image C₂.vert) := by
    rw [Finset.disjoint_left]
    intro v h1 h2
    rw [mem_image] at h1 h2
    obtain ⟨i, -, rfl⟩ := h1
    obtain ⟨j, -, hj⟩ := h2
    exact hdisj i j hj.symm
  rw [card_union_of_disjoint hd, card_image_of_injective _ C₁.inj,
    card_image_of_injective _ C₂.inj, card_univ, card_univ, Fintype.card_fin, Fintype.card_fin]

end PathTools

section G21Witness

variable {r : ℕ}

/-- The colour `x + y + k (mod 2)` alternates along a path. -/
theorem path_par {bl : ℕ → ℕ → Bool} {l : ℕ} (P : GraphPath (blowWall r bl) l)
    (i : Fin (l + 1)) :
    (vx (P.vert i) + vy (P.vert i) + vk (P.vert i)) % 2 =
      (vx (P.vert 0) + vy (P.vert 0) + vk (P.vert 0) + i.val) % 2 := by
  induction i using Fin.induction with
  | zero => simp
  | succ i ih =>
    have h := bwColor_ne (P.adj i)
    have h' : (vx (P.vert i.castSucc) + vy (P.vert i.castSucc) + vk (P.vert i.castSucc)) % 2 ≠
        (vx (P.vert i.succ) + vy (P.vert i.succ) + vk (P.vert i.succ)) % 2 :=
      fun he => h (Fin.ext he)
    rw [Fin.val_castSucc] at ih
    rw [Fin.val_succ]
    omega

/-- The inner vertices `q_1, q_3, q_5` of a hexagon have only two neighbours, so a vertex with
three distinct neighbours has an even index. -/
theorem vk_even_of_three {bl : ℕ → ℕ → Bool} {u p q w : BWVert r bl}
    (hp : (blowWall r bl).Adj u p) (hq : (blowWall r bl).Adj u q) (hw : (blowWall r bl).Adj u w)
    (hpq : p ≠ q) (hpw : p ≠ w) (hqw : q ≠ w) : vk u % 2 = 0 := by
  by_contra ho
  have ho' : vk u % 2 = 1 := by omega
  obtain ⟨xp, yp⟩ := odd_nbr hp ho'
  obtain ⟨xq, yq⟩ := odd_nbr hq ho'
  obtain ⟨xw, yw⟩ := odd_nbr hw ho'
  have sp := same_pt_hex hp xp yp
  have sq := same_pt_hex hq xq yq
  have sw := same_pt_hex hw xw yw
  have kpq : vk p ≠ vk q := fun h => hpq (bw_ext (xp.trans xq.symm) (yp.trans yq.symm) h)
  have kpw : vk p ≠ vk w := fun h => hpw (bw_ext (xp.trans xw.symm) (yp.trans yw.symm) h)
  have kqw : vk q ≠ vk w := fun h => hqw (bw_ext (xq.trans xw.symm) (yq.trans yw.symm) h)
  have := vk_lt u
  have := vk_lt p
  have := vk_lt q
  have := vk_lt w
  omega

/-- The cycle formed by two internally disjoint paths of `G₂₁(r)` with common ends has length
at least `10`, or it is a hexagon and the two ends lie on the same point. -/
theorem theta_pair {a b : ℕ} (P : GraphPath (G21 r) a) (Q : GraphPath (G21 r) b) (hb : 1 ≤ b)
    (h3 : 3 ≤ a + b) (e0 : P.vert 0 = Q.vert 0) (el : P.vert (Fin.last a) = Q.vert (Fin.last b))
    (disj : ∀ i j, P.vert i = Q.vert j → (i = 0 ∧ j = 0) ∨ (i = Fin.last a ∧ j = Fin.last b)) :
    10 ≤ a + b ∨ (a + b = 6 ∧ vx (P.vert (Fin.last a)) = vx (P.vert 0) ∧
      vy (P.vert (Fin.last a)) = vy (P.vert 0)) := by
  have h0 : 0 < a + b := by omega
  rcases G21_cycle_aux h3 h0 (twoPathsCyc_inj P Q disj) (twoPathsCyc_adj P Q hb h0 e0 el) with
    h | ⟨h6, x, y, -, hxy⟩
  · exact Or.inl h
  · have m0 := (hxy (P.vert 0)).mp ⟨⟨0, h0⟩, twoPathsCyc_P P Q ⟨0, h0⟩ 0 (by omega) rfl⟩
    have ml := (hxy (P.vert (Fin.last a))).mp
      ⟨⟨a, by omega⟩, twoPathsCyc_P P Q ⟨a, by omega⟩ a (by omega) rfl⟩
    exact Or.inr ⟨h6, ml.1.trans m0.1.symm, ml.2.trans m0.2.symm⟩

/-- **Theta graphs**: every theta subgraph of `G₂₁(r)` has at least `13` vertices. -/
theorem G21_theta_card {S : Finset (G21Vert r)} (h : HasThetaIn (G21 r) S) : 13 ≤ S.card := by
  obtain ⟨a, b, c, P, Q, R, ha, hb, hc, hab, hac, hbc, e0q, e0r, elq, elr, dPQ, dPR, dQR, sP, sQ,
    sR⟩ := h
  have hcount := theta_count P Q R S e0q elq dPQ dPR dQR sP sQ sR
  have cPQ := theta_pair P Q hb (by omega) e0q elq dPQ
  have cPR := theta_pair P R hc (by omega) e0r elr dPR
  have cQR := theta_pair Q R hc (by omega) (e0q.symm.trans e0r) (elq.symm.trans elr) dQR
  rw [← e0q, ← elq] at cQR
  -- the two branch vertices have three distinct neighbours each
  have n0P : (G21 r).Adj (P.vert 0) (P.vert ⟨1, by omega⟩) :=
    path_adj P 0 1 (by omega) (by omega) rfl
  have n0Q : (G21 r).Adj (P.vert 0) (Q.vert ⟨1, by omega⟩) := by
    rw [e0q]
    exact path_adj Q 0 1 (by omega) (by omega) rfl
  have n0R : (G21 r).Adj (P.vert 0) (R.vert ⟨1, by omega⟩) := by
    rw [e0r]
    exact path_adj R 0 1 (by omega) (by omega) rfl
  have d0PQ : P.vert ⟨1, by omega⟩ ≠ Q.vert ⟨1, by omega⟩ := fun h => by
    rcases idx_cases (dPQ _ _ h) with ⟨h1, -⟩ | ⟨h1, h2⟩ <;> omega
  have d0PR : P.vert ⟨1, by omega⟩ ≠ R.vert ⟨1, by omega⟩ := fun h => by
    rcases idx_cases (dPR _ _ h) with ⟨h1, -⟩ | ⟨h1, h2⟩ <;> omega
  have d0QR : Q.vert ⟨1, by omega⟩ ≠ R.vert ⟨1, by omega⟩ := fun h => by
    rcases idx_cases (dQR _ _ h) with ⟨h1, -⟩ | ⟨h1, h2⟩ <;> omega
  have nlP : (G21 r).Adj (P.vert (Fin.last a)) (P.vert ⟨a - 1, by omega⟩) :=
    (path_adj P (a - 1) a (by omega) (by omega) (by omega)).symm
  have nlQ : (G21 r).Adj (P.vert (Fin.last a)) (Q.vert ⟨b - 1, by omega⟩) := by
    rw [elq]
    exact (path_adj Q (b - 1) b (by omega) (by omega) (by omega)).symm
  have nlR : (G21 r).Adj (P.vert (Fin.last a)) (R.vert ⟨c - 1, by omega⟩) := by
    rw [elr]
    exact (path_adj R (c - 1) c (by omega) (by omega) (by omega)).symm
  have dlPQ : P.vert ⟨a - 1, by omega⟩ ≠ Q.vert ⟨b - 1, by omega⟩ := fun h => by
    rcases idx_cases (dPQ _ _ h) with ⟨h1, h2⟩ | ⟨h1, -⟩ <;> omega
  have dlPR : P.vert ⟨a - 1, by omega⟩ ≠ R.vert ⟨c - 1, by omega⟩ := fun h => by
    rcases idx_cases (dPR _ _ h) with ⟨h1, h2⟩ | ⟨h1, -⟩ <;> omega
  have dlQR : Q.vert ⟨b - 1, by omega⟩ ≠ R.vert ⟨c - 1, by omega⟩ := fun h => by
    rcases idx_cases (dQR _ _ h) with ⟨h1, h2⟩ | ⟨h1, -⟩ <;> omega
  -- if a cycle of the theta graph is a hexagon, all three paths have even length
  have hev : vx (P.vert (Fin.last a)) = vx (P.vert 0) → vy (P.vert (Fin.last a)) = vy (P.vert 0) →
      a % 2 = 0 ∧ b % 2 = 0 ∧ c % 2 = 0 := by
    intro hx hy
    have k0 : vk (P.vert 0) % 2 = 0 := vk_even_of_three n0P n0Q n0R d0PQ d0PR d0QR
    have kl : vk (P.vert (Fin.last a)) % 2 = 0 := vk_even_of_three nlP nlQ nlR dlPQ dlPR dlQR
    have pP := path_par P (Fin.last a)
    have pQ := path_par Q (Fin.last b)
    have pR := path_par R (Fin.last c)
    rw [← e0q, ← elq] at pQ
    rw [← e0r, ← elr] at pR
    simp only [Fin.val_last] at pP pQ pR
    omega
  by_cases hs : vx (P.vert (Fin.last a)) = vx (P.vert 0) ∧ vy (P.vert (Fin.last a)) = vy (P.vert 0)
  · obtain ⟨ea, eb, ec⟩ := hev hs.1 hs.2
    have h1 : 10 ≤ a + b ∨ a + b = 6 := cPQ.imp_right (fun h => h.1)
    have h2 : 10 ≤ a + c ∨ a + c = 6 := cPR.imp_right (fun h => h.1)
    have h3 : 10 ≤ b + c ∨ b + c = 6 := cQR.imp_right (fun h => h.1)
    clear cPQ cPR cQR hev hab hac hbc
    omega
  · have h1 : 10 ≤ a + b := cPQ.resolve_right (fun h => hs ⟨h.2.1, h.2.2⟩)
    have h2 : 10 ≤ a + c := cPR.resolve_right (fun h => hs ⟨h.2.1, h.2.2⟩)
    have h3 : 10 ≤ b + c := cQR.resolve_right (fun h => hs ⟨h.2.1, h.2.2⟩)
    omega

/-- A cycle through a vertex of a hexagon of `G₂₁(r)` runs through three consecutive vertices of
that hexagon. -/
theorem hex_meet {k₁ k₂ : ℕ} (C₁ : GraphCycle (G21 r) k₁) (C₂ : GraphCycle (G21 r) k₂)
    (hk0 : 0 < k₂) {x y : ℕ} (hb : blown21 x y = true)
    (hxy : ∀ v, v ∈ Set.range C₁.vert ↔ (vx v = x ∧ vy v = y)) (j₀ : Fin k₂)
    (hj : C₂.vert j₀ ∈ Set.range C₁.vert) :
    ∃ a : Fin k₂, C₂.vert a ∈ Set.range C₁.vert ∧
      C₂.vert (cycNext hk0 a) ∈ Set.range C₁.vert ∧
      C₂.vert (cycNext hk0 (cycNext hk0 a)) ∈ Set.range C₁.vert := by
  obtain ⟨hx, hy⟩ := (hxy _).mp hj
  have hb' : blown21 (vx (C₂.vert j₀)) (vy (C₂.vert j₀)) = true := by
    rw [hx, hy]
    exact hb
  obtain ⟨a, h1, h2, h3, h4, h5, h6⟩ :=
    blown_visit G21_hbl C₂.three_le hk0 C₂.inj C₂.adj j₀ hb'
  exact ⟨a, (hxy _).mpr ⟨h1.trans hx, h2.trans hy⟩, (hxy _).mpr ⟨h3.trans hx, h4.trans hy⟩,
    (hxy _).mpr ⟨h5.trans hx, h6.trans hy⟩⟩

/-- **Figure-eights**: two cycles of `G₂₁(r)` with exactly one common vertex have at least `13`
vertices (neither is a hexagon, since a cycle meeting a hexagon shares three vertices with it). -/
theorem G21_eight_card {S : Finset (G21Vert r)} (h : HasEightIn (G21 r) S) : 13 ≤ S.card := by
  obtain ⟨k₁, k₂, C₁, C₂, i₀, j₀, e, hu, s1, s2⟩ := h
  have hcount := eight_count C₁ C₂ i₀ hu S s1 s2
  have hk1 := C₁.three_le
  have hk2 := C₂.three_le
  rcases G21_cycle_aux C₁.three_le (by omega) C₁.inj C₁.adj with h1 | ⟨-, x, y, hb, hxy⟩
  · rcases G21_cycle_aux C₂.three_le (by omega) C₂.inj C₂.adj with h2 | ⟨-, x', y', hb', hxy'⟩
    · omega
    · exfalso
      obtain ⟨a, m1, m2, -⟩ := hex_meet C₂ C₁ (by omega) hb' hxy' i₀ ⟨j₀, e.symm⟩
      obtain ⟨j1, hj1⟩ := m1
      obtain ⟨j2, hj2⟩ := m2
      have e1 := (hu _ _ hj1.symm).1
      have e2 := (hu _ _ hj2.symm).1
      exact cycNext_ne_self_of_ge_two (by omega) a (e2.trans e1.symm)
  · exfalso
    obtain ⟨a, m1, m2, -⟩ := hex_meet C₁ C₂ (by omega) hb hxy j₀ ⟨i₀, e⟩
    obtain ⟨i1, hi1⟩ := m1
    obtain ⟨i2, hi2⟩ := m2
    have e1 := (hu _ _ hi1).2
    have e2 := (hu _ _ hi2).2
    exact cycNext_ne_self_of_ge_two (by omega) a (e2.trans e1.symm)

/-- **Dumbbells**: two disjoint cycles of `G₂₁(r)` joined by a path have at least `13` vertices
(two hexagons sit at distinct white points, which are not adjacent, so the path has an inner
vertex). -/
theorem G21_dumbbell_card {S : Finset (G21Vert r)} (h : HasDumbbellIn (G21 r) S) :
    13 ≤ S.card := by
  obtain ⟨k₁, k₂, l, C₁, C₂, P, hl, hdisj, h0, hlast, hin, s1, s2, sP⟩ := h
  have hk1 := C₁.three_le
  have hk2 := C₂.three_le
  have hU := disj_cycles_card C₁ C₂ hdisj
  have hsub := cycles_sub C₁ C₂ S s1 s2
  have hc := card_le_card hsub
  have g1 := G21_cycle_ge_ten C₁.hasSimpleCycle
  have g2 := G21_cycle_ge_ten C₂.hasSimpleCycle
  by_cases h66 : k₁ = 6 ∧ k₂ = 6
  swap
  · omega
  rcases G21_cycle_aux C₁.three_le (by omega) C₁.inj C₁.adj with h1 | ⟨-, x₁, y₁, hb₁, hr₁⟩
  · omega
  rcases G21_cycle_aux C₂.three_le (by omega) C₂.inj C₂.adj with h2 | ⟨-, x₂, y₂, hb₂, hr₂⟩
  · omega
  have hw₁ := G21_hbl _ _ hb₁
  have hw₂ := G21_hbl _ _ hb₂
  have hne : ¬(x₁ = x₂ ∧ y₁ = y₂) := by
    rintro ⟨ex, ey⟩
    have m := (hr₂ (C₂.vert ⟨0, by omega⟩)).mp ⟨⟨0, by omega⟩, rfl⟩
    obtain ⟨i, hi⟩ := (hr₁ (C₂.vert ⟨0, by omega⟩)).mpr ⟨m.1.trans ex.symm, m.2.trans ey.symm⟩
    exact hdisj i _ hi
  have p0 := (hr₁ _).mp h0
  have pl := (hr₂ _).mp hlast
  have hl2 : 2 ≤ l := by
    by_contra hl1
    have hA : (G21 r).Adj (P.vert 0) (P.vert (Fin.last l)) :=
      path_adj P 0 l (by omega) (by omega) (by omega)
    have := adj_cases G21_hbl hA
    omega
  have hw : P.vert ⟨1, by omega⟩ ∉ univ.image C₁.vert ∪ univ.image C₂.vert := by
    intro hm
    obtain ⟨n1, n2⟩ := hin ⟨1, by omega⟩ (show (0 : ℕ) < 1 by omega) (show 1 < l by omega)
    rw [mem_union, mem_image, mem_image] at hm
    rcases hm with ⟨i, -, hi⟩ | ⟨j, -, hj⟩
    · exact n1 ⟨i, hi⟩
    · exact n2 ⟨j, hj⟩
  have hins : insert (P.vert ⟨1, by omega⟩) (univ.image C₁.vert ∪ univ.image C₂.vert) ⊆ S := by
    intro v hv
    rw [mem_insert] at hv
    rcases hv with rfl | hv
    · exact sP _
    · exact hsub hv
  have c1 := card_le_card hins
  rw [card_insert_of_notMem hw] at c1
  omega

end G21Witness

/-- **`thm_families` (i), twelve-vertex clause, in the form used by the paper's proof**: every
theta graph, every two cycles with one common vertex and every two disjoint cycles joined by a
path in `G₂₁(r)` (`BicyclicWitness`, the three shapes of Lemma `lem:bicyclic`) have at least `13`
vertices. Combined with Lemma `lem:bicyclic` this gives the clause "every connected subgraph on
at most `12` vertices has at most one cycle" (`TwelveVertexProperty`). -/
theorem _root_.ConwayThrackle.G21_witness_card {r : ℕ} {S : Finset (G21Vert r)}
    (h : BicyclicWitness (G21 r) S) : 13 ≤ S.card := by
  rcases h with h | h | h
  · exact G21_theta_card h
  · exact G21_eight_card h
  · exact G21_dumbbell_card h

/-- **Theorem `thm:families`, part (i), and the limit for `G₂₁(r)`.** The printed statement:
"For every `r ≥ 1` the graph `G₂₁(r)` is a connected bipartite plane graph of minimum degree at
least `2` with `n = 32r² + 25r` vertices and `m = 42r² + 28r - 1` edges. It contains no `4`-cycle
and no `8`-cycle, and every connected subgraph of it on at most `12` vertices has at most one
cycle." and "As `r → ∞`, `m/n` tends to `21/16` for `G₂₁(r)`".

Clauses covered: connected, bipartite, minimum degree at least `2`, `n`, `m`, no `4`-cycle and no
`8`-cycle (as `¬ HasSimpleCycle` and as `cycleGraph`-freeness), every cycle has length `6` or at
least `10`, and the twelve-vertex clause in the form `G21_witness_card` (every theta graph,
figure-eight and dumbbell has at least `13` vertices; the step to `TwelveVertexProperty` is
Lemma `lem:bicyclic`, formalized separately), and the limit `m/n → 21/16`. Not covered: the
clause "plane" (no embedding of `G₂₁(r)` is formalized here). -/
theorem _root_.ConwayThrackle.paper_family_G21 :
    (∀ r : ℕ, 1 ≤ r →
      (G21 r).Connected ∧ (G21 r).IsBipartite ∧ MinDegreeTwo (G21 r) ∧
      Fintype.card (G21Vert r) = 32 * r ^ 2 + 25 * r ∧
      (G21 r).edgeFinset.card = 42 * r ^ 2 + 28 * r - 1 ∧
      ¬ HasSimpleCycle (G21 r) 4 ∧ ¬ HasSimpleCycle (G21 r) 8 ∧
      (SimpleGraph.cycleGraph 4).Free (G21 r) ∧ (SimpleGraph.cycleGraph 8).Free (G21 r) ∧
      (∀ k, HasSimpleCycle (G21 r) k → k = 6 ∨ 10 ≤ k) ∧
      (∀ S : Finset (G21Vert r), BicyclicWitness (G21 r) S → 13 ≤ S.card)) ∧
    Filter.Tendsto
      (fun r : ℕ => ((42 * r ^ 2 + 28 * r - 1 : ℕ) : ℝ) / ((32 * r ^ 2 + 25 * r : ℕ) : ℝ))
      Filter.atTop (nhds (21 / 16)) :=
  ⟨fun r hr => ⟨connected_G21 hr, isBipartite_G21 r, minDegreeTwo_G21 r, card_G21Vert hr,
    card_edges_G21 hr, G21_no_c4 r, G21_no_c8 r, G21_cycleGraph4_free r,
    G21_cycleGraph8_free r, fun _ h => G21_cycle_ge_ten h, fun _ h => G21_witness_card h⟩,
    tendsto_G21⟩

end G21Fam

end ConwayThrackle
