/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Algebra.Module.Prod
public import Mathlib.Analysis.Convex.Segment
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Sym.Sym2
public import ConwayThrackle.FamilyG21
public import ConwayThrackle.FamilyG13

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Set
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto

/-!
# Crossing-free straight-line plane drawings for `G₂₁(r)` and `G₁₃(r)`

This module uses the definitions in `ConwayThrackle.Defs` of `IsPlaneDrawing` (a crossing-free
straight-line drawing of a simple graph in `ℝ × ℝ`) and `IsStraightLinePlanar` (existence of such
a drawing), and proves:

* `G21_isStraightLinePlanar`: for every `r : ℕ`, `G₂₁(r)` admits a crossing-free straight-line
  plane drawing in `ℝ × ℝ` (scaling the integer brick-wall coordinates by `10` and placing a
  strictly convex hexagon inside `[-2, 2] × [-2, 3]` at each blown-up white vertex).
* `G13_isStraightLinePlanar`: for every `r : ℕ`, `G₁₃(r)` admits a crossing-free straight-line
  plane drawing in `ℝ × ℝ` (placing a strictly convex hexagon inside `[-4, 4] × [-4, 4]` at each
  grid site `(20 i, 20 j)` and realizing all three link families along disjoint horizontal,
  vertical and anti-diagonal segments).
* `k4_isPlaneDrawing`, `k4_isStraightLinePlanar`, `not_k4_square_isPlaneDrawing`, and
  `not_k5_isStraightLinePlanar`: affirmative and negative witnesses for `Sanity.lean` (including
  an elementary barycentric proof that `K₅` admits no straight-line plane drawing).
-/

@[expose] public section

namespace ConwayThrackle

/-! ### Elementary geometry helpers on `ℝ × ℝ` -/

private theorem mem_segment_prod_iff {p q z : ℝ × ℝ} :
    z ∈ segment ℝ p q ↔
      ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧
        z.1 = (1 - t) * p.1 + t * q.1 ∧ z.2 = (1 - t) * p.2 + t * q.2 := by
  constructor
  · rintro ⟨a, b, ha, hb, hab, h⟩
    have ha_eq : a = 1 - b := by linarith
    refine ⟨b, hb, by linarith, ?_, ?_⟩
    · have h1 := congrArg Prod.fst h
      simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul] at h1
      rw [ha_eq] at h1
      exact h1.symm
    · have h2 := congrArg Prod.snd h
      simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul] at h2
      rw [ha_eq] at h2
      exact h2.symm
  · rintro ⟨t, ht0, ht1, h1, h2⟩
    refine ⟨1 - t, t, by linarith, ht0, by ring, ?_⟩
    apply Prod.ext
    · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]; exact h1.symm
    · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]; exact h2.symm

private theorem seg_lin_le {p q z : ℝ × ℝ} {a b c : ℝ}
    (hz : z ∈ segment ℝ p q) (hp : a * p.1 + b * p.2 ≤ c) (hq : a * q.1 + b * q.2 ≤ c) :
    a * z.1 + b * z.2 ≤ c := by
  rcases mem_segment_prod_iff.mp hz with ⟨t, ht0, ht1, h1, h2⟩
  have h1' : a * z.1 + b * z.2 = (1 - t) * (a * p.1 + b * p.2) + t * (a * q.1 + b * q.2) := by
    rw [h1, h2]; ring
  have hA : (1 - t) * (a * p.1 + b * p.2) ≤ (1 - t) * c :=
    mul_le_mul_of_nonneg_left hp (by linarith)
  have hB : t * (a * q.1 + b * q.2) ≤ t * c := mul_le_mul_of_nonneg_left hq ht0
  have hC : (1 - t) * c + t * c = c := by ring
  linarith

private theorem seg_lin_ge {p q z : ℝ × ℝ} {a b c : ℝ}
    (hz : z ∈ segment ℝ p q) (hp : c ≤ a * p.1 + b * p.2) (hq : c ≤ a * q.1 + b * q.2) :
    c ≤ a * z.1 + b * z.2 := by
  rcases mem_segment_prod_iff.mp hz with ⟨t, ht0, ht1, h1, h2⟩
  have h1' : a * z.1 + b * z.2 = (1 - t) * (a * p.1 + b * p.2) + t * (a * q.1 + b * q.2) := by
    rw [h1, h2]; ring
  have hA : (1 - t) * c ≤ (1 - t) * (a * p.1 + b * p.2) :=
    mul_le_mul_of_nonneg_left hp (by linarith)
  have hB : t * c ≤ t * (a * q.1 + b * q.2) := mul_le_mul_of_nonneg_left hq ht0
  have hC : (1 - t) * c + t * c = c := by ring
  linarith

private theorem seg_lin_eq {p q z : ℝ × ℝ} {a b c : ℝ}
    (hz : z ∈ segment ℝ p q) (hp : a * p.1 + b * p.2 = c) (hq : a * q.1 + b * q.2 = c) :
    a * z.1 + b * z.2 = c :=
  le_antisymm (seg_lin_le hz hp.le hq.le) (seg_lin_ge hz hp.ge hq.ge)

private theorem seg_lin_lt {p q z : ℝ × ℝ} {a b c : ℝ}
    (hz : z ∈ segment ℝ p q) (hp : a * p.1 + b * p.2 < c) (hq : a * q.1 + b * q.2 < c) :
    a * z.1 + b * z.2 < c := by
  rcases mem_segment_prod_iff.mp hz with ⟨t, ht0, ht1, h1, h2⟩
  have h1' : a * z.1 + b * z.2 = (1 - t) * (a * p.1 + b * p.2) + t * (a * q.1 + b * q.2) := by
    rw [h1, h2]; ring
  by_cases ht : t = 0
  · subst ht
    have h1'' : a * z.1 + b * z.2 = a * p.1 + b * p.2 := by
      rw [h1']; ring
    linarith
  · have htpos : 0 < t := lt_of_le_of_ne ht0 (Ne.symm ht)
    have hA : (1 - t) * (a * p.1 + b * p.2) ≤ (1 - t) * c :=
      mul_le_mul_of_nonneg_left hp.le (by linarith)
    have hB : t * (a * q.1 + b * q.2) < t * c := mul_lt_mul_of_pos_left hq htpos
    have hC : (1 - t) * c + t * c = c := by ring
    linarith

private theorem seg_eq_left_of_lin {p q z : ℝ × ℝ} {a b : ℝ}
    (hz : z ∈ segment ℝ p q) (hne : a * p.1 + b * p.2 ≠ a * q.1 + b * q.2)
    (heq : a * z.1 + b * z.2 = a * p.1 + b * p.2) : z = p := by
  rcases mem_segment_prod_iff.mp hz with ⟨t, ht0, ht1, h1, h2⟩
  have hlin : t * ((a * q.1 + b * q.2) - (a * p.1 + b * p.2)) = 0 := by
    have hcomb : a * z.1 + b * z.2 - (a * p.1 + b * p.2) =
        t * ((a * q.1 + b * q.2) - (a * p.1 + b * p.2)) := by
      rw [h1, h2]; ring
    linarith
  have hdiff : (a * q.1 + b * q.2) - (a * p.1 + b * p.2) ≠ 0 := sub_ne_zero.mpr hne.symm
  have ht : t = 0 := (mul_eq_zero.mp hlin).resolve_right hdiff
  subst ht
  simp only [sub_zero, one_mul, zero_mul, add_zero] at h1 h2
  exact Prod.ext h1 h2

private theorem seg_eq_right_of_lin {p q z : ℝ × ℝ} {a b : ℝ}
    (hz : z ∈ segment ℝ p q) (hne : a * p.1 + b * p.2 ≠ a * q.1 + b * q.2)
    (heq : a * z.1 + b * z.2 = a * q.1 + b * q.2) : z = q := by
  rw [segment_symm] at hz
  exact seg_eq_left_of_lin hz hne.symm heq

private theorem nat_eq_of_real_diff_lt_one {a b : ℕ}
    (h1 : (a : ℝ) < (b : ℝ) + 1) (h2 : (b : ℝ) < (a : ℝ) + 1) : a = b := by
  have hlt1 : a < b + 1 := by
    rw [← Nat.cast_lt (α := ℝ)]
    push_cast
    exact h1
  have hlt2 : b < a + 1 := by
    rw [← Nat.cast_lt (α := ℝ)]
    push_cast
    exact h2
  omega

private theorem nat_eq_or_succ_of_real_bounds {a b : ℕ}
    (h1 : (b : ℝ) < (a : ℝ) + 1) (h2 : (a : ℝ) < (b : ℝ) + 2) : a = b ∨ a = b + 1 := by
  have hlt1 : b < a + 1 := by
    rw [← Nat.cast_lt (α := ℝ)]
    push_cast
    exact h1
  have hlt2 : a < b + 2 := by
    rw [← Nat.cast_lt (α := ℝ)]
    push_cast
    exact h2
  omega

private theorem isPlaneDrawing_of_dir {V : Type*} {G : SimpleGraph V} {pos : V → ℝ × ℝ}
    (Dir : V → V → Prop)
    (hdir : ∀ u v, G.Adj u v → Dir u v ∨ Dir v u)
    (hinj : Function.Injective pos)
    (hvert : ∀ u v w, Dir u v → pos w ∈ segment ℝ (pos u) (pos v) → w = u ∨ w = v)
    (hseg : ∀ u₁ v₁ u₂ v₂, Dir u₁ v₁ → Dir u₂ v₂ → s(u₁, v₁) ≠ s(u₂, v₂) →
      ∀ p, p ∈ segment ℝ (pos u₁) (pos v₁) → p ∈ segment ℝ (pos u₂) (pos v₂) →
        ∃ w, (w = u₁ ∨ w = v₁) ∧ (w = u₂ ∨ w = v₂) ∧ p = pos w) :
    IsPlaneDrawing G pos := by
  refine ⟨hinj, ?_, ?_⟩
  · intro u v w huv hp
    rcases hdir u v huv with h | h
    · exact hvert u v w h hp
    · rw [segment_symm] at hp
      exact (hvert v u w h hp).symm
  · intro u₁ v₁ u₂ v₂ h₁ h₂ hne p hp₁ hp₂
    rcases hdir u₁ v₁ h₁ with h₁ | h₁ <;> rcases hdir u₂ v₂ h₂ with h₂ | h₂
    · exact hseg u₁ v₁ u₂ v₂ h₁ h₂ hne p hp₁ hp₂
    · rw [segment_symm] at hp₂
      have hne' : s(u₁, v₁) ≠ s(v₂, u₂) := by rwa [Sym2.eq_swap (a := v₂) (b := u₂)]
      rcases hseg u₁ v₁ v₂ u₂ h₁ h₂ hne' p hp₁ hp₂ with ⟨w, hw1, hw2, hp⟩
      exact ⟨w, hw1, hw2.symm, hp⟩
    · rw [segment_symm] at hp₁
      have hne' : s(v₁, u₁) ≠ s(u₂, v₂) := by rwa [Sym2.eq_swap (a := v₁) (b := u₁)]
      rcases hseg v₁ u₁ u₂ v₂ h₁ h₂ hne' p hp₁ hp₂ with ⟨w, hw1, hw2, hp⟩
      exact ⟨w, hw1.symm, hw2, hp⟩
    · rw [segment_symm] at hp₁ hp₂
      have hne' : s(v₁, u₁) ≠ s(v₂, u₂) := by
        rwa [Sym2.eq_swap (a := v₁) (b := u₁), Sym2.eq_swap (a := v₂) (b := u₂)]
      rcases hseg v₁ u₁ v₂ u₂ h₁ h₂ hne' p hp₁ hp₂ with ⟨w, hw1, hw2, hp⟩
      exact ⟨w, hw1.symm, hw2.symm, hp⟩

/-- Supporting-line criterion for a strictly convex `6`-gon `q : Fin 6 → ℝ × ℝ`: if every edge
`(q i, q (i + 1))` lies on a line `a_i x + b_i y = c_i` with all other four vertices strictly on
the `< c_i` side, then no non-incident vertex lies on an edge and any two distinct edges meet
only at a shared vertex. -/
private theorem convex_hex_vert_and_seg (q : Fin 6 → ℝ × ℝ)
    (hsupp : ∀ i : Fin 6, ∃ a b c : ℝ,
      a * (q i).1 + b * (q i).2 = c ∧
      a * (q ⟨(i.val + 1) % 6, Nat.mod_lt _ (by omega)⟩).1 +
        b * (q ⟨(i.val + 1) % 6, Nat.mod_lt _ (by omega)⟩).2 = c ∧
      ∀ j : Fin 6, j ≠ i → j ≠ ⟨(i.val + 1) % 6, Nat.mod_lt _ (by omega)⟩ →
        a * (q j).1 + b * (q j).2 < c) :
    (∀ i j : Fin 6,
      q j ∈ segment ℝ (q i) (q ⟨(i.val + 1) % 6, Nat.mod_lt _ (by omega)⟩) →
      j = i ∨ j = ⟨(i.val + 1) % 6, Nat.mod_lt _ (by omega)⟩) ∧
    (∀ i₁ i₂ : Fin 6, i₁ ≠ i₂ →
      ∀ p, p ∈ segment ℝ (q i₁) (q ⟨(i₁.val + 1) % 6, Nat.mod_lt _ (by omega)⟩) →
        p ∈ segment ℝ (q i₂) (q ⟨(i₂.val + 1) % 6, Nat.mod_lt _ (by omega)⟩) →
        ∃ k : Fin 6,
          (k = i₁ ∨ k = ⟨(i₁.val + 1) % 6, Nat.mod_lt _ (by omega)⟩) ∧
          (k = i₂ ∨ k = ⟨(i₂.val + 1) % 6, Nat.mod_lt _ (by omega)⟩) ∧
          p = q k) := by
  let nxt : Fin 6 → Fin 6 := fun i => ⟨(i.val + 1) % 6, Nat.mod_lt _ (by omega)⟩
  constructor
  · intro i j hj
    by_contra h
    push Not at h
    rcases hsupp i with ⟨a, b, c, h1, h2, hlt⟩
    have heq := seg_lin_eq hj h1 h2
    have hst := hlt j h.1 h.2
    linarith
  · intro i₁ i₂ hne p hp₁ hp₂
    rcases hsupp i₁ with ⟨a, b, c, h1, h2, hlt⟩
    have hp_eq : a * p.1 + b * p.2 = c := seg_lin_eq hp₁ h1 h2
    by_cases hA : i₂ = nxt i₁
    · have hne_n2 : nxt i₂ ≠ i₁ ∧ nxt i₂ ≠ nxt i₁ := by
        have hi1 := i₁.isLt
        have hi2 := i₂.isLt
        have hAval := congrArg Fin.val hA
        dsimp only [nxt] at hAval
        refine ⟨fun heq => ?_, fun heq => ?_⟩
        · have hval := congrArg Fin.val heq; dsimp only [nxt] at hval; omega
        · have hval := congrArg Fin.val heq; dsimp only [nxt] at hval; omega
      have hlt_n2 : a * (q (nxt i₂)).1 + b * (q (nxt i₂)).2 < c := hlt (nxt i₂) hne_n2.1 hne_n2.2
      dsimp only [nxt] at hlt_n2
      have h_i2 : a * (q i₂).1 + b * (q i₂).2 = c := by rw [hA]; exact h2
      have hp_q : p = q i₂ := seg_eq_left_of_lin (a := a) (b := b) hp₂ (by linarith) (by linarith)
      exact ⟨i₂, Or.inr hA, Or.inl rfl, hp_q⟩
    · by_cases hB : nxt i₂ = i₁
      · have hne_i2 : i₂ ≠ i₁ ∧ i₂ ≠ nxt i₁ := by
          have hi1 := i₁.isLt
          have hi2 := i₂.isLt
          refine ⟨hne.symm, ?_⟩
          intro heq
          have hval := congrArg Fin.val heq
          have hBval := congrArg Fin.val hB
          dsimp only [nxt] at hval hBval
          omega
        have hlt_i2 : a * (q i₂).1 + b * (q i₂).2 < c := hlt i₂ hne_i2.1 hne_i2.2
        have h_n2 : a * (q (nxt i₂)).1 + b * (q (nxt i₂)).2 = c := by rw [hB]; exact h1
        dsimp only [nxt] at h_n2
        have hp_q : p = q (nxt i₂) :=
          seg_eq_right_of_lin (a := a) (b := b) hp₂ (by linarith) (by linarith)
        exact ⟨i₁, Or.inl rfl, Or.inr hB.symm, by rwa [← hB]⟩
      · have hne_n2_n1 : nxt i₂ ≠ nxt i₁ := by
          have hi1 := i₁.isLt
          have hi2 := i₂.isLt
          intro heq
          apply hne
          apply Fin.ext
          have hval := congrArg Fin.val heq
          dsimp only [nxt] at hval
          omega
        have hlt_a := hlt i₂ hne.symm hA
        have hlt_b := hlt (nxt i₂) hB hne_n2_n1
        have hlt_p := seg_lin_lt hp₂ hlt_a hlt_b
        linarith

/-! ### Part 1: Crossing-free straight-line plane drawing of `G₂₁(r)` -/

namespace PlanarG21

open G21Fam

/-- Offsets of the strictly convex hexagon replacing a blown-up white vertex of `W_r`. -/
private def hex21Off (k : Fin 6) : ℝ × ℝ :=
  match k.val with
  | 0 => (2, 0)
  | 1 => (1, 2)
  | 2 => (0, 3)
  | 3 => (-1, 2)
  | 4 => (-2, 0)
  | _ => (0, -2)

private theorem hex21Off_support (i : Fin 6) : ∃ a b c : ℝ,
    a * (hex21Off i).1 + b * (hex21Off i).2 = c ∧
    a * (hex21Off ⟨(i.val + 1) % 6, Nat.mod_lt _ (by omega)⟩).1 +
      b * (hex21Off ⟨(i.val + 1) % 6, Nat.mod_lt _ (by omega)⟩).2 = c ∧
    ∀ j : Fin 6, j ≠ i → j ≠ ⟨(i.val + 1) % 6, Nat.mod_lt _ (by omega)⟩ →
      a * (hex21Off j).1 + b * (hex21Off j).2 < c := by
  fin_cases i
  · refine ⟨2, 1, 4, by simp [hex21Off] <;> norm_num, by simp [hex21Off] <;> norm_num, fun j h1 h2 => ?_⟩
    fin_cases j <;> first | contradiction | (simp [hex21Off] <;> norm_num)
  · refine ⟨1, 1, 3, by simp [hex21Off] <;> norm_num, by simp [hex21Off] <;> norm_num, fun j h1 h2 => ?_⟩
    fin_cases j <;> first | contradiction | (simp [hex21Off] <;> norm_num)
  · refine ⟨-1, 1, 3, by simp [hex21Off] <;> norm_num, by simp [hex21Off] <;> norm_num, fun j h1 h2 => ?_⟩
    fin_cases j <;> first | contradiction | (simp [hex21Off] <;> norm_num)
  · refine ⟨-2, 1, 4, by simp [hex21Off] <;> norm_num, by simp [hex21Off] <;> norm_num, fun j h1 h2 => ?_⟩
    fin_cases j <;> first | contradiction | (simp [hex21Off] <;> norm_num)
  · refine ⟨-1, -1, 2, by simp [hex21Off] <;> norm_num, by simp [hex21Off] <;> norm_num, fun j h1 h2 => ?_⟩
    fin_cases j <;> first | contradiction | (simp [hex21Off] <;> norm_num)
  · refine ⟨1, -1, 2, by simp [hex21Off] <;> norm_num, by simp [hex21Off] <;> norm_num, fun j h1 h2 => ?_⟩
    fin_cases j <;> first | contradiction | (simp [hex21Off] <;> norm_num)

private theorem hex21Off_inj : Function.Injective hex21Off := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp [hex21Off] at h <;> first | rfl | norm_num at h

private theorem hex21Off_bounds (k : Fin 6) :
    -2 ≤ (hex21Off k).1 ∧ (hex21Off k).1 ≤ 2 ∧
    -2 ≤ (hex21Off k).2 ∧ (hex21Off k).2 ≤ 3 := by
  fin_cases k <;> (simp [hex21Off] <;> norm_num)

private theorem hex21Off_fst_eq_two {k : Fin 6} (h : (hex21Off k).1 = 2) : k = 0 := by
  fin_cases k <;> simp [hex21Off] at h <;> first | rfl | norm_num at h

private theorem hex21Off_fst_eq_neg_two {k : Fin 6} (h : (hex21Off k).1 = -2) : k = 4 := by
  fin_cases k <;> simp [hex21Off] at h <;> first | rfl | norm_num at h

private theorem hex21Off_snd_eq_three {k : Fin 6} (h : (hex21Off k).2 = 3) : k = 2 := by
  fin_cases k <;> simp [hex21Off] at h <;> first | rfl | norm_num at h

private theorem hex21Off_fst_lt_two {k : Fin 6} (h : k ≠ 0) : (hex21Off k).1 < 2 := by
  fin_cases k <;> first | exact absurd rfl h | (simp [hex21Off] <;> norm_num)

private theorem hex21Off_neg_two_lt_fst {k : Fin 6} (h : k ≠ 4) : -2 < (hex21Off k).1 := by
  fin_cases k <;> first | exact absurd rfl h | (simp [hex21Off] <;> norm_num)

private theorem hex21Off_snd_lt_three {k : Fin 6} (h : k ≠ 2) : (hex21Off k).2 < 3 := by
  fin_cases k <;> first | exact absurd rfl h | (simp [hex21Off] <;> norm_num)

/-- Straight-line position of a vertex of `G₂₁(r)` in `ℝ × ℝ`. -/
private def pos21 {r : ℕ} (v : G21Vert r) : ℝ × ℝ :=
  if blown21 (vx v) (vy v) = true then
    (10 * (vx v : ℝ) + (hex21Off v.1.2.2).1, 10 * (vy v : ℝ) + (hex21Off v.1.2.2).2)
  else
    (10 * (vx v : ℝ), 10 * (vy v : ℝ))

private theorem pos21_of_true {r : ℕ} (v : G21Vert r) (hb : blown21 (vx v) (vy v) = true) :
    pos21 v = (10 * (vx v : ℝ) + (hex21Off v.1.2.2).1, 10 * (vy v : ℝ) + (hex21Off v.1.2.2).2) := by
  simp [pos21, hb]

private theorem pos21_of_false {r : ℕ} (v : G21Vert r) (hb : blown21 (vx v) (vy v) = false) :
    pos21 v = (10 * (vx v : ℝ), 10 * (vy v : ℝ)) := by
  simp [pos21, hb]

private theorem pos21_box {r : ℕ} (v : G21Vert r) :
    10 * (vx v : ℝ) - 2 ≤ (pos21 v).1 ∧ (pos21 v).1 ≤ 10 * (vx v : ℝ) + 2 ∧
    10 * (vy v : ℝ) - 2 ≤ (pos21 v).2 ∧ (pos21 v).2 ≤ 10 * (vy v : ℝ) + 3 := by
  unfold pos21
  split
  · have hb := hex21Off_bounds v.1.2.2
    refine ⟨by linarith, by linarith, by linarith, by linarith⟩
  · refine ⟨by linarith, by linarith, by linarith, by linarith⟩

private theorem pos21_inj {r : ℕ} : Function.Injective (pos21 (r := r)) := by
  intro u v h
  have hu := pos21_box u
  have hv := pos21_box v
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  have hx : vx u = vx v := nat_eq_of_real_diff_lt_one (by linarith) (by linarith)
  have hy : vy u = vy v := nat_eq_of_real_diff_lt_one (by linarith) (by linarith)
  cases hb : blown21 (vx u) (vy u)
  · have hk1 : vk u = 0 := (vk_cases u).resolve_right (by rw [hb]; decide)
    have hk2 : vk v = 0 := (vk_cases v).resolve_right (by rw [← hx, ← hy, hb]; decide)
    exact bw_ext hx hy (hk1.trans hk2.symm)
  · have hb' : blown21 (vx v) (vy v) = true := by rw [← hx, ← hy, hb]
    rw [pos21_of_true u hb, pos21_of_true v hb', hx, hy] at h
    have hfst : (hex21Off u.1.2.2).1 = (hex21Off v.1.2.2).1 := by
      have := congrArg Prod.fst h; dsimp only at this; linarith
    have hsnd : (hex21Off u.1.2.2).2 = (hex21Off v.1.2.2).2 := by
      have := congrArg Prod.snd h; dsimp only at this; linarith
    have hk : u.1.2.2 = v.1.2.2 := hex21Off_inj (Prod.ext hfst hsnd)
    exact bw_ext hx hy (congrArg Fin.val hk)

/-- The three canonical directed edge types of `G₂₁(r)`. -/
private inductive Dir21 {r : ℕ} (u v : G21Vert r) : Prop
  | hex :
      vx v = vx u → vy v = vy u → blown21 (vx u) (vy u) = true → (vk u + 1) % 6 = vk v →
      Dir21 u v
  | horiz :
      vx v = vx u + 1 → vy v = vy u →
      vk u = port blown21 (vx u) (vy u) 0 → vk v = port blown21 (vx v) (vy v) 4 →
      Dir21 u v
  | vert :
      vx v = vx u → vy v = vy u + 1 → (vx u + vy u) % 2 = 0 →
      vk u = port blown21 (vx u) (vy u) 2 → vk v = 0 →
      Dir21 u v

private theorem adj_to_dir21 {r : ℕ} {u v : G21Vert r} (h : (G21 r).Adj u v) :
    Dir21 u v ∨ Dir21 v u := by
  change BWAdj blown21 (vx u) (vy u) (vk u) (vx v) (vy v) (vk v) at h
  rcases h with ⟨hx, hy, hb, hk | hk⟩ | ⟨hx, hy, hku, hkv⟩ | ⟨hx, hy, hkv, hku⟩ |
      ⟨hx, hy, hev, hku, hkv⟩ | ⟨hx, hy, hev, hkv, hku⟩
  · exact Or.inl (Dir21.hex hx hy hb hk)
  · exact Or.inr (Dir21.hex hx.symm hy.symm (by rw [hx, hy, hb]) hk)
  · exact Or.inl (Dir21.horiz hx hy hku hkv)
  · exact Or.inr (Dir21.horiz hx hy hkv hku)
  · exact Or.inl (Dir21.vert hx hy hev hku hkv)
  · exact Or.inr (Dir21.vert hx hy hev hkv hku)

private theorem hex21_seg_bounds {r : ℕ} {u v : G21Vert r} {p : ℝ × ℝ}
    (hx : vx v = vx u) (hy : vy v = vy u)
    (hp : p ∈ segment ℝ (pos21 u) (pos21 v)) :
    10 * (vx u : ℝ) - 2 ≤ p.1 ∧ p.1 ≤ 10 * (vx u : ℝ) + 2 ∧
    10 * (vy u : ℝ) - 2 ≤ p.2 ∧ p.2 ≤ 10 * (vy u : ℝ) + 3 := by
  have hu := pos21_box u
  have hv := pos21_box v
  rw [hx, hy] at hv
  refine ⟨?_, ?_, ?_, ?_⟩
  · have := seg_lin_ge (a := 1) (b := 0) (c := 10 * (vx u : ℝ) - 2) hp
      (by linarith) (by linarith)
    linarith
  · have := seg_lin_le (a := 1) (b := 0) (c := 10 * (vx u : ℝ) + 2) hp
      (by linarith) (by linarith)
    linarith
  · have := seg_lin_ge (a := 0) (b := 1) (c := 10 * (vy u : ℝ) - 2) hp
      (by linarith) (by linarith)
    linarith
  · have := seg_lin_le (a := 0) (b := 1) (c := 10 * (vy u : ℝ) + 3) hp
      (by linarith) (by linarith)
    linarith

private theorem hex21_at_right {r : ℕ} {u v : G21Vert r} {p : ℝ × ℝ}
    (hx : vx v = vx u) (hy : vy v = vy u) (hb : blown21 (vx u) (vy u) = true)
    (hk : (vk u + 1) % 6 = vk v)
    (hp : p ∈ segment ℝ (pos21 u) (pos21 v)) (hpx : p.1 = 10 * (vx u : ℝ) + 2) :
    (vk u = 0 ∧ p = pos21 u) ∨ (vk v = 0 ∧ p = pos21 v) := by
  have hb' : blown21 (vx v) (vy v) = true := by rw [hx, hy, hb]
  have hu_pos := pos21_of_true u hb
  have hv_pos := pos21_of_true v hb'
  rw [hx, hy] at hv_pos
  have h0_val : (hex21Off 0).1 = 2 := by simp [hex21Off]
  by_cases hku : u.1.2.2 = 0
  · have hkv : v.1.2.2 ≠ 0 := by
      intro h0
      have h1 : vk u = 0 := congrArg Fin.val hku
      have h2 : vk v = 0 := congrArg Fin.val h0
      omega
    have hlt := hex21Off_fst_lt_two hkv
    have hp_eq : p = pos21 u := seg_eq_left_of_lin (a := 1) (b := 0) hp
      (by simp only [hu_pos, hv_pos, hku, h0_val]; linarith)
      (by simp only [hu_pos, hku, h0_val]; linarith)
    exact Or.inl ⟨congrArg Fin.val hku, hp_eq⟩
  · by_cases hkv : v.1.2.2 = 0
    · have hlt := hex21Off_fst_lt_two hku
      have hp_eq : p = pos21 v := seg_eq_right_of_lin (a := 1) (b := 0) hp
        (by simp only [hu_pos, hv_pos, hkv, h0_val]; linarith)
        (by simp only [hv_pos, hkv, h0_val]; linarith)
      exact Or.inr ⟨congrArg Fin.val hkv, hp_eq⟩
    · have hlt1 := hex21Off_fst_lt_two hku
      have hlt2 := hex21Off_fst_lt_two hkv
      have hltp := seg_lin_lt (a := 1) (b := 0) (c := 10 * (vx u : ℝ) + 2) hp
        (by simp [hu_pos]; linarith) (by simp [hv_pos]; linarith)
      linarith

private theorem hex21_at_left {r : ℕ} {u v : G21Vert r} {p : ℝ × ℝ}
    (hx : vx v = vx u) (hy : vy v = vy u) (hb : blown21 (vx u) (vy u) = true)
    (hk : (vk u + 1) % 6 = vk v)
    (hp : p ∈ segment ℝ (pos21 u) (pos21 v)) (hpx : p.1 = 10 * (vx u : ℝ) - 2) :
    (vk u = 4 ∧ p = pos21 u) ∨ (vk v = 4 ∧ p = pos21 v) := by
  have hb' : blown21 (vx v) (vy v) = true := by rw [hx, hy, hb]
  have hu_pos := pos21_of_true u hb
  have hv_pos := pos21_of_true v hb'
  rw [hx, hy] at hv_pos
  have h4_val : (hex21Off 4).1 = -2 := by simp [hex21Off]
  by_cases hku : u.1.2.2 = 4
  · have hkv : v.1.2.2 ≠ 4 := by
      intro h4
      have h1 : vk u = 4 := congrArg Fin.val hku
      have h2 : vk v = 4 := congrArg Fin.val h4
      omega
    have hlt := hex21Off_neg_two_lt_fst hkv
    have hp_eq : p = pos21 u := seg_eq_left_of_lin (a := 1) (b := 0) hp
      (by simp only [hu_pos, hv_pos, hku, h4_val]; linarith)
      (by simp only [hu_pos, hku, h4_val]; linarith)
    exact Or.inl ⟨congrArg Fin.val hku, hp_eq⟩
  · by_cases hkv : v.1.2.2 = 4
    · have hlt := hex21Off_neg_two_lt_fst hku
      have hp_eq : p = pos21 v := seg_eq_right_of_lin (a := 1) (b := 0) hp
        (by simp only [hu_pos, hv_pos, hkv, h4_val]; linarith)
        (by simp only [hv_pos, hkv, h4_val]; linarith)
      exact Or.inr ⟨congrArg Fin.val hkv, hp_eq⟩
    · have hlt1 := hex21Off_neg_two_lt_fst hku
      have hlt2 := hex21Off_neg_two_lt_fst hkv
      have hltp := seg_lin_lt (a := -1) (b := 0) (c := -(10 * (vx u : ℝ) - 2)) hp
        (by simp [hu_pos]; linarith) (by simp [hv_pos]; linarith)
      linarith

private theorem hex21_at_top {r : ℕ} {u v : G21Vert r} {p : ℝ × ℝ}
    (hx : vx v = vx u) (hy : vy v = vy u) (hb : blown21 (vx u) (vy u) = true)
    (hk : (vk u + 1) % 6 = vk v)
    (hp : p ∈ segment ℝ (pos21 u) (pos21 v)) (hpy : p.2 = 10 * (vy u : ℝ) + 3) :
    (vk u = 2 ∧ p = pos21 u) ∨ (vk v = 2 ∧ p = pos21 v) := by
  have hb' : blown21 (vx v) (vy v) = true := by rw [hx, hy, hb]
  have hu_pos := pos21_of_true u hb
  have hv_pos := pos21_of_true v hb'
  rw [hx, hy] at hv_pos
  have h2_val : (hex21Off 2).2 = 3 := by simp [hex21Off]
  by_cases hku : u.1.2.2 = 2
  · have hkv : v.1.2.2 ≠ 2 := by
      intro h2
      have h1 : vk u = 2 := congrArg Fin.val hku
      have h2' : vk v = 2 := congrArg Fin.val h2
      omega
    have hlt := hex21Off_snd_lt_three hkv
    have hp_eq : p = pos21 u := seg_eq_left_of_lin (a := 0) (b := 1) hp
      (by simp only [hu_pos, hv_pos, hku, h2_val]; linarith)
      (by simp only [hu_pos, hku, h2_val]; linarith)
    exact Or.inl ⟨congrArg Fin.val hku, hp_eq⟩
  · by_cases hkv : v.1.2.2 = 2
    · have hlt := hex21Off_snd_lt_three hku
      have hp_eq : p = pos21 v := seg_eq_right_of_lin (a := 0) (b := 1) hp
        (by simp only [hu_pos, hv_pos, hkv, h2_val]; linarith)
        (by simp only [hv_pos, hkv, h2_val]; linarith)
      exact Or.inr ⟨congrArg Fin.val hkv, hp_eq⟩
    · have hlt1 := hex21Off_snd_lt_three hku
      have hlt2 := hex21Off_snd_lt_three hkv
      have hltp := seg_lin_lt (a := 0) (b := 1) (c := 10 * (vy u : ℝ) + 3) hp
        (by simp [hu_pos]; linarith) (by simp [hv_pos]; linarith)
      linarith

private theorem horiz21_endpoints {r : ℕ} {u v : G21Vert r}
    (hx : vx v = vx u + 1) (hy : vy v = vy u)
    (hku : vk u = port blown21 (vx u) (vy u) 0)
    (hkv : vk v = port blown21 (vx v) (vy v) 4) :
    (pos21 u).2 = 10 * (vy u : ℝ) ∧
    (pos21 v).2 = 10 * (vy u : ℝ) ∧
    (pos21 u).1 = 10 * (vx u : ℝ) + (if blown21 (vx u) (vy u) = true then 2 else 0) ∧
    (pos21 v).1 = 10 * (vx u : ℝ) + 10 - (if blown21 (vx v) (vy v) = true then 2 else 0) := by
  have hu : (pos21 u).1 = 10 * (vx u : ℝ) + (if blown21 (vx u) (vy u) = true then 2 else 0) ∧
      (pos21 u).2 = 10 * (vy u : ℝ) := by
    cases hb : blown21 (vx u) (vy u)
    · rw [pos21_of_false u hb]; simp
    · rw [pos21_of_true u hb]
      have h0 : u.1.2.2 = 0 := Fin.ext (by change vk u = 0; rw [hku, port_of_true 0 hb])
      rw [h0]; simp [hex21Off]
  have hv : (pos21 v).1 = 10 * (vx u : ℝ) + 10 - (if blown21 (vx v) (vy v) = true then 2 else 0) ∧
      (pos21 v).2 = 10 * (vy u : ℝ) := by
    cases hb : blown21 (vx v) (vy v)
    · rw [pos21_of_false v hb, hx, hy]; push_cast; simp <;> ring
    · rw [pos21_of_true v hb]
      have h4 : v.1.2.2 = 4 := Fin.ext (by change vk v = 4; rw [hkv, port_of_true 4 hb])
      rw [h4, hx, hy]; push_cast; simp [hex21Off] <;> ring
  exact ⟨hu.2, hv.2, hu.1, hv.1⟩

private theorem vert21_endpoints {r : ℕ} {u v : G21Vert r}
    (hx : vx v = vx u) (hy : vy v = vy u + 1) (hev : (vx u + vy u) % 2 = 0)
    (hku : vk u = port blown21 (vx u) (vy u) 2) :
    (pos21 u).1 = 10 * (vx u : ℝ) ∧
    (pos21 v).1 = 10 * (vx u : ℝ) ∧
    (pos21 u).2 = 10 * (vy u : ℝ) + (if blown21 (vx u) (vy u) = true then 3 else 0) ∧
    (pos21 v).2 = 10 * (vy u : ℝ) + 10 := by
  have hbv : blown21 (vx v) (vy v) = false := by
    cases hb : blown21 (vx v) (vy v)
    · rfl
    · have := blown21_white hb
      omega
  have hu : (pos21 u).1 = 10 * (vx u : ℝ) ∧
      (pos21 u).2 = 10 * (vy u : ℝ) + (if blown21 (vx u) (vy u) = true then 3 else 0) := by
    cases hb : blown21 (vx u) (vy u)
    · rw [pos21_of_false u hb]; simp
    · rw [pos21_of_true u hb]
      have h2 : u.1.2.2 = 2 := Fin.ext (by change vk u = 2; rw [hku, port_of_true 2 hb])
      rw [h2]; simp [hex21Off]
  have hv : (pos21 v).1 = 10 * (vx u : ℝ) ∧ (pos21 v).2 = 10 * (vy u : ℝ) + 10 := by
    rw [pos21_of_false v hbv, hx, hy]; push_cast; constructor <;> ring
  exact ⟨hu.1, hv.1, hu.2, hv.2⟩

private theorem horiz21_seg_props {r : ℕ} {u v : G21Vert r} {p : ℝ × ℝ}
    (hx : vx v = vx u + 1) (hy : vy v = vy u)
    (hku : vk u = port blown21 (vx u) (vy u) 0)
    (hkv : vk v = port blown21 (vx v) (vy v) 4)
    (hp : p ∈ segment ℝ (pos21 u) (pos21 v)) :
    p.2 = 10 * (vy u : ℝ) ∧
    (pos21 u).1 ≤ p.1 ∧ p.1 ≤ (pos21 v).1 ∧
    (pos21 u).1 < (pos21 v).1 ∧
    10 * (vx u : ℝ) ≤ (pos21 u).1 ∧ (pos21 u).1 ≤ 10 * (vx u : ℝ) + 2 ∧
    10 * (vx u : ℝ) + 8 ≤ (pos21 v).1 ∧ (pos21 v).1 ≤ 10 * (vx u : ℝ) + 10 := by
  obtain ⟨huy, hvy, hux, hvx⟩ := horiz21_endpoints hx hy hku hkv
  have h1 : 10 * (vx u : ℝ) ≤ (pos21 u).1 ∧ (pos21 u).1 ≤ 10 * (vx u : ℝ) + 2 := by
    rw [hux]; split_ifs <;> constructor <;> linarith
  have h2 : 10 * (vx u : ℝ) + 8 ≤ (pos21 v).1 ∧ (pos21 v).1 ≤ 10 * (vx u : ℝ) + 10 := by
    rw [hvx]; split_ifs <;> constructor <;> linarith
  have hpy : p.2 = 10 * (vy u : ℝ) := by
    have := seg_lin_eq (a := 0) (b := 1) (c := 10 * (vy u : ℝ)) hp (by linarith) (by linarith)
    linarith
  have hlo : (pos21 u).1 ≤ p.1 := by
    have := seg_lin_ge (a := 1) (b := 0) (c := (pos21 u).1) hp (by linarith) (by linarith)
    linarith
  have hhi : p.1 ≤ (pos21 v).1 := by
    have := seg_lin_le (a := 1) (b := 0) (c := (pos21 v).1) hp (by linarith) (by linarith)
    linarith
  exact ⟨hpy, hlo, hhi, by linarith, h1.1, h1.2, h2.1, h2.2⟩

private theorem vert21_seg_props {r : ℕ} {u v : G21Vert r} {p : ℝ × ℝ}
    (hx : vx v = vx u) (hy : vy v = vy u + 1) (hev : (vx u + vy u) % 2 = 0)
    (hku : vk u = port blown21 (vx u) (vy u) 2)
    (hp : p ∈ segment ℝ (pos21 u) (pos21 v)) :
    p.1 = 10 * (vx u : ℝ) ∧
    (pos21 u).2 ≤ p.2 ∧ p.2 ≤ (pos21 v).2 ∧
    (pos21 u).2 < (pos21 v).2 ∧
    10 * (vy u : ℝ) ≤ (pos21 u).2 ∧ (pos21 u).2 ≤ 10 * (vy u : ℝ) + 3 ∧
    (pos21 v).2 = 10 * (vy u : ℝ) + 10 := by
  obtain ⟨hux, hvx, huy, hvy⟩ := vert21_endpoints hx hy hev hku
  have h1 : 10 * (vy u : ℝ) ≤ (pos21 u).2 ∧ (pos21 u).2 ≤ 10 * (vy u : ℝ) + 3 := by
    rw [huy]; split_ifs <;> constructor <;> linarith
  have hpx : p.1 = 10 * (vx u : ℝ) := by
    have := seg_lin_eq (a := 1) (b := 0) (c := 10 * (vx u : ℝ)) hp (by linarith) (by linarith)
    linarith
  have hlo : (pos21 u).2 ≤ p.2 := by
    have := seg_lin_ge (a := 0) (b := 1) (c := (pos21 u).2) hp (by linarith) (by linarith)
    linarith
  have hhi : p.2 ≤ (pos21 v).2 := by
    have := seg_lin_le (a := 0) (b := 1) (c := (pos21 v).2) hp (by linarith) (by linarith)
    linarith
  exact ⟨hpx, hlo, hhi, by linarith, h1.1, h1.2, hvy⟩

private theorem hex_vs_horiz {r : ℕ} {u₁ v₁ u₂ v₂ : G21Vert r} {p : ℝ × ℝ}
    (hx1 : vx v₁ = vx u₁) (hy1 : vy v₁ = vy u₁) (hb1 : blown21 (vx u₁) (vy u₁) = true)
    (hk1 : (vk u₁ + 1) % 6 = vk v₁)
    (hx2 : vx v₂ = vx u₂ + 1) (hy2 : vy v₂ = vy u₂)
    (hku2 : vk u₂ = port blown21 (vx u₂) (vy u₂) 0)
    (hkv2 : vk v₂ = port blown21 (vx v₂) (vy v₂) 4)
    (hp₁ : p ∈ segment ℝ (pos21 u₁) (pos21 v₁))
    (hp₂ : p ∈ segment ℝ (pos21 u₂) (pos21 v₂)) :
    ∃ w, (w = u₁ ∨ w = v₁) ∧ (w = u₂ ∨ w = v₂) ∧ p = pos21 w := by
  obtain ⟨hxlo, hxhi, hylo, hyhi⟩ := hex21_seg_bounds hx1 hy1 hp₁
  obtain ⟨hpy, hlo2, hhi2, hlt2, hul2, _, _, hvh2⟩ := horiz21_seg_props hx2 hy2 hku2 hkv2 hp₂
  obtain ⟨_, _, hux2, hvx2⟩ := horiz21_endpoints hx2 hy2 hku2 hkv2
  have hy : vy u₁ = vy u₂ := nat_eq_of_real_diff_lt_one (by linarith) (by linarith)
  have hx : vx u₁ = vx u₂ ∨ vx u₁ = vx u₂ + 1 :=
    nat_eq_or_succ_of_real_bounds (by linarith) (by linarith)
  rcases hx with hxeq | hxeq
  · have hb2 : blown21 (vx u₂) (vy u₂) = true := by rw [← hxeq, ← hy, hb1]
    have hux2' : (pos21 u₂).1 = 10 * (vx u₁ : ℝ) + 2 := by rw [hux2, hb2, hxeq]; simp
    have hpx : p.1 = 10 * (vx u₁ : ℝ) + 2 := by linarith
    have hp_u2 : p = pos21 u₂ :=
      seg_eq_left_of_lin (a := 1) (b := 0) hp₂ (by linarith) (by linarith)
    rcases hex21_at_right hx1 hy1 hb1 hk1 hp₁ hpx with ⟨_, hpu⟩ | ⟨_, hpv⟩
    · exact ⟨u₁, Or.inl rfl, Or.inl (pos21_inj (hpu.symm.trans hp_u2)), hpu⟩
    · exact ⟨v₁, Or.inr rfl, Or.inl (pos21_inj (hpv.symm.trans hp_u2)), hpv⟩
  · have hb2 : blown21 (vx v₂) (vy v₂) = true := by rw [hx2, hy2, ← hxeq, ← hy, hb1]
    have hvx2' : (pos21 v₂).1 = 10 * (vx u₁ : ℝ) - 2 := by
      rw [hvx2, hb2, hxeq]; push_cast; simp; ring
    have hpx : p.1 = 10 * (vx u₁ : ℝ) - 2 := by linarith
    have hp_v2 : p = pos21 v₂ :=
      seg_eq_right_of_lin (a := 1) (b := 0) hp₂ (by linarith) (by linarith)
    rcases hex21_at_left hx1 hy1 hb1 hk1 hp₁ hpx with ⟨_, hpu⟩ | ⟨_, hpv⟩
    · exact ⟨u₁, Or.inl rfl, Or.inr (pos21_inj (hpu.symm.trans hp_v2)), hpu⟩
    · exact ⟨v₁, Or.inr rfl, Or.inr (pos21_inj (hpv.symm.trans hp_v2)), hpv⟩

private theorem hex_vs_vert {r : ℕ} {u₁ v₁ u₂ v₂ : G21Vert r} {p : ℝ × ℝ}
    (hx1 : vx v₁ = vx u₁) (hy1 : vy v₁ = vy u₁) (hb1 : blown21 (vx u₁) (vy u₁) = true)
    (hk1 : (vk u₁ + 1) % 6 = vk v₁)
    (hx2 : vx v₂ = vx u₂) (hy2 : vy v₂ = vy u₂ + 1) (hev2 : (vx u₂ + vy u₂) % 2 = 0)
    (hku2 : vk u₂ = port blown21 (vx u₂) (vy u₂) 2)
    (hp₁ : p ∈ segment ℝ (pos21 u₁) (pos21 v₁))
    (hp₂ : p ∈ segment ℝ (pos21 u₂) (pos21 v₂)) :
    ∃ w, (w = u₁ ∨ w = v₁) ∧ (w = u₂ ∨ w = v₂) ∧ p = pos21 w := by
  obtain ⟨hxlo, hxhi, hylo, hyhi⟩ := hex21_seg_bounds hx1 hy1 hp₁
  obtain ⟨hpx, hlo2, hhi2, hlt2, hul2, _, hvy2⟩ := vert21_seg_props hx2 hy2 hev2 hku2 hp₂
  obtain ⟨_, _, huy2, _⟩ := vert21_endpoints hx2 hy2 hev2 hku2
  have hx : vx u₁ = vx u₂ := nat_eq_of_real_diff_lt_one (by linarith) (by linarith)
  have hy : vy u₁ = vy u₂ ∨ vy u₁ = vy u₂ + 1 :=
    nat_eq_or_succ_of_real_bounds (by linarith) (by linarith)
  rcases hy with hyeq | hyeq
  · have hb2 : blown21 (vx u₂) (vy u₂) = true := by rw [← hx, ← hyeq, hb1]
    have huy2' : (pos21 u₂).2 = 10 * (vy u₁ : ℝ) + 3 := by rw [huy2, hb2, hyeq]; simp
    have hpy : p.2 = 10 * (vy u₁ : ℝ) + 3 := by linarith
    have hp_u2 : p = pos21 u₂ :=
      seg_eq_left_of_lin (a := 0) (b := 1) hp₂ (by linarith) (by linarith)
    rcases hex21_at_top hx1 hy1 hb1 hk1 hp₁ hpy with ⟨_, hpu⟩ | ⟨_, hpv⟩
    · exact ⟨u₁, Or.inl rfl, Or.inl (pos21_inj (hpu.symm.trans hp_u2)), hpu⟩
    · exact ⟨v₁, Or.inr rfl, Or.inl (pos21_inj (hpv.symm.trans hp_u2)), hpv⟩
  · have hev1 := blown21_white hb1
    omega

private theorem horiz_vs_vert {r : ℕ} {u₁ v₁ u₂ v₂ : G21Vert r} {p : ℝ × ℝ}
    (hx1 : vx v₁ = vx u₁ + 1) (hy1 : vy v₁ = vy u₁)
    (hku1 : vk u₁ = port blown21 (vx u₁) (vy u₁) 0)
    (hkv1 : vk v₁ = port blown21 (vx v₁) (vy v₁) 4)
    (hx2 : vx v₂ = vx u₂) (hy2 : vy v₂ = vy u₂ + 1) (hev2 : (vx u₂ + vy u₂) % 2 = 0)
    (hku2 : vk u₂ = port blown21 (vx u₂) (vy u₂) 2)
    (hp₁ : p ∈ segment ℝ (pos21 u₁) (pos21 v₁))
    (hp₂ : p ∈ segment ℝ (pos21 u₂) (pos21 v₂)) :
    ∃ w, (w = u₁ ∨ w = v₁) ∧ (w = u₂ ∨ w = v₂) ∧ p = pos21 w := by
  obtain ⟨hpy, hlo1, hhi1, hlt1, hul1, _, _, hvh1⟩ := horiz21_seg_props hx1 hy1 hku1 hkv1 hp₁
  obtain ⟨hpx, hlo2, hhi2, hlt2, hul2, _, hvy2⟩ := vert21_seg_props hx2 hy2 hev2 hku2 hp₂
  obtain ⟨_, _, hux1, hvx1⟩ := horiz21_endpoints hx1 hy1 hku1 hkv1
  obtain ⟨_, _, huy2, _⟩ := vert21_endpoints hx2 hy2 hev2 hku2
  have hx : vx u₂ = vx u₁ ∨ vx u₂ = vx u₁ + 1 :=
    nat_eq_or_succ_of_real_bounds (by linarith) (by linarith)
  have hy : vy u₁ = vy u₂ ∨ vy u₁ = vy u₂ + 1 :=
    nat_eq_or_succ_of_real_bounds (by linarith) (by linarith)
  have h1 : p = pos21 u₁ ∨ p = pos21 v₁ := by
    rcases hx with hxeq | hxeq
    · have hbu : blown21 (vx u₁) (vy u₁) = false := by
        cases hb : blown21 (vx u₁) (vy u₁)
        · rfl
        · rw [hux1, hb] at hlo1; simp only [ite_true] at hlo1; rw [hxeq] at hpx; linarith
      have hux1' : (pos21 u₁).1 = 10 * (vx u₂ : ℝ) := by rw [hux1, hbu, hxeq]; simp
      exact Or.inl (seg_eq_left_of_lin (a := 1) (b := 0) hp₁ (by linarith) (by linarith))
    · have hbv : blown21 (vx v₁) (vy v₁) = false := by
        cases hb : blown21 (vx v₁) (vy v₁)
        · rfl
        · rw [hvx1, hb] at hhi1; simp only [ite_true] at hhi1; rw [hxeq] at hpx
          push_cast at hpx; linarith
      have hvx1' : (pos21 v₁).1 = 10 * (vx u₂ : ℝ) := by
        rw [hvx1, hbv, hxeq]; push_cast; simp; ring
      exact Or.inr (seg_eq_right_of_lin (a := 1) (b := 0) hp₁ (by linarith) (by linarith))
  have h2 : p = pos21 u₂ ∨ p = pos21 v₂ := by
    rcases hy with hyeq | hyeq
    · have hbu : blown21 (vx u₂) (vy u₂) = false := by
        cases hb : blown21 (vx u₂) (vy u₂)
        · rfl
        · rw [huy2, hb] at hlo2; simp only [ite_true] at hlo2; rw [hyeq] at hpy; linarith
      have huy2' : (pos21 u₂).2 = 10 * (vy u₁ : ℝ) := by rw [huy2, hbu, hyeq]; simp
      exact Or.inl (seg_eq_left_of_lin (a := 0) (b := 1) hp₂ (by linarith) (by linarith))
    · have hvy2' : (pos21 v₂).2 = 10 * (vy u₁ : ℝ) := by rw [hvy2, hyeq]; push_cast; ring
      exact Or.inr (seg_eq_right_of_lin (a := 0) (b := 1) hp₂ (by linarith) (by linarith))
  rcases h1 with hp1 | hp1 <;> rcases h2 with hp2 | hp2
  · exact ⟨u₁, Or.inl rfl, Or.inl (pos21_inj (hp1.symm.trans hp2)), hp1⟩
  · exact ⟨u₁, Or.inl rfl, Or.inr (pos21_inj (hp1.symm.trans hp2)), hp1⟩
  · exact ⟨v₁, Or.inr rfl, Or.inl (pos21_inj (hp1.symm.trans hp2)), hp1⟩
  · exact ⟨v₁, Or.inr rfl, Or.inr (pos21_inj (hp1.symm.trans hp2)), hp1⟩

private theorem g21_isPlaneDrawing (r : ℕ) : IsPlaneDrawing (G21 r) (pos21 (r := r)) := by
  refine isPlaneDrawing_of_dir Dir21 (fun _ _ h => adj_to_dir21 h) pos21_inj ?_ ?_
  · intro u v w hdir hp
    cases hdir with
    | hex hx hy hb hk =>
      have hw := pos21_box w
      obtain ⟨hxlo, hxhi, hylo, hyhi⟩ := hex21_seg_bounds hx hy hp
      have hwx : vx w = vx u := nat_eq_of_real_diff_lt_one (by linarith) (by linarith)
      have hwy : vy w = vy u := nat_eq_of_real_diff_lt_one (by linarith) (by linarith)
      have hbw : blown21 (vx w) (vy w) = true := by rw [hwx, hwy, hb]
      have hbv : blown21 (vx v) (vy v) = true := by rw [hx, hy, hb]
      have hv_k : v.1.2.2 = ⟨(u.1.2.2.val + 1) % 6, Nat.mod_lt _ (by omega)⟩ := Fin.ext hk.symm
      have hmem : hex21Off w.1.2.2 ∈
          segment ℝ (hex21Off u.1.2.2)
            (hex21Off ⟨(u.1.2.2.val + 1) % 6, Nat.mod_lt _ (by omega)⟩) := by
        rcases mem_segment_prod_iff.mp hp with ⟨t, ht0, ht1, h1, h2⟩
        simp only [pos21_of_true w hbw, pos21_of_true u hb, pos21_of_true v hbv,
          hwx, hwy, hx, hy, hv_k] at h1 h2
        refine mem_segment_prod_iff.mpr ⟨t, ht0, ht1, ?_, ?_⟩
        · have h1' : 10 * (vx u : ℝ) + (hex21Off w.1.2.2).1 =
              10 * (vx u : ℝ) + ((1 - t) * (hex21Off u.1.2.2).1 +
                t * (hex21Off ⟨(u.1.2.2.val + 1) % 6, Nat.mod_lt _ (by omega)⟩).1) := by
            rw [h1]; ring
          linarith
        · have h2' : 10 * (vy u : ℝ) + (hex21Off w.1.2.2).2 =
              10 * (vy u : ℝ) + ((1 - t) * (hex21Off u.1.2.2).2 +
                t * (hex21Off ⟨(u.1.2.2.val + 1) % 6, Nat.mod_lt _ (by omega)⟩).2) := by
            rw [h2]; ring
          linarith
      rcases (convex_hex_vert_and_seg hex21Off hex21Off_support).1 u.1.2.2 w.1.2.2 hmem with
          heq | heq
      · exact Or.inl (bw_ext hwx hwy (congrArg Fin.val heq))
      · exact Or.inr (bw_ext (hwx.trans hx.symm) (hwy.trans hy.symm)
          ((congrArg Fin.val heq).trans (congrArg Fin.val hv_k).symm))
    | horiz hx hy hku hkv =>
      have hw := pos21_box w
      obtain ⟨hpy, hlo, hhi, hlt, hul, _, _, hvh⟩ := horiz21_seg_props hx hy hku hkv hp
      obtain ⟨_, _, hux, hvx⟩ := horiz21_endpoints hx hy hku hkv
      have hwy : vy w = vy u := nat_eq_of_real_diff_lt_one (by linarith) (by linarith)
      have hwx : vx w = vx u ∨ vx w = vx u + 1 :=
        nat_eq_or_succ_of_real_bounds (by linarith) (by linarith)
      rcases hwx with hwx | hwx
      · cases hb : blown21 (vx u) (vy u)
        · have hbw : blown21 (vx w) (vy w) = false := by rw [hwx, hwy, hb]
          have hkw : vk w = 0 := (vk_cases w).resolve_right (by rw [hbw]; decide)
          have hku' : vk u = 0 := by rw [hku, port_of_false 0 hb]
          exact Or.inl (bw_ext hwx hwy (hkw.trans hku'.symm))
        · have hbw : blown21 (vx w) (vy w) = true := by rw [hwx, hwy, hb]
          have hux' : (pos21 u).1 = 10 * (vx u : ℝ) + 2 := by rw [hux, hb]; simp
          simp only [pos21_of_true w hbw, hwx, hwy] at hlo
          have hfst : (hex21Off w.1.2.2).1 = 2 := by
            have := (hex21Off_bounds w.1.2.2).2.1; linarith
          have hkw : vk w = 0 := congrArg Fin.val (hex21Off_fst_eq_two hfst)
          have hku' : vk u = 0 := by rw [hku, port_of_true 0 hb]
          exact Or.inl (bw_ext hwx hwy (hkw.trans hku'.symm))
      · cases hb : blown21 (vx v) (vy v)
        · have hbw : blown21 (vx w) (vy w) = false := by rw [hwx, hwy, ← hx, ← hy, hb]
          have hkw : vk w = 0 := (vk_cases w).resolve_right (by rw [hbw]; decide)
          have hkv' : vk v = 0 := by rw [hkv, port_of_false 4 hb]
          exact Or.inr (bw_ext (hwx.trans hx.symm) (hwy.trans hy.symm) (hkw.trans hkv'.symm))
        · have hbw : blown21 (vx w) (vy w) = true := by rw [hwx, hwy, ← hx, ← hy, hb]
          have hvx' : (pos21 v).1 = 10 * (vx u : ℝ) + 8 := by rw [hvx, hb]; simp; ring
          simp only [pos21_of_true w hbw, hwx, hwy] at hhi
          have hfst : (hex21Off w.1.2.2).1 = -2 := by
            have := (hex21Off_bounds w.1.2.2).1; push_cast at hhi; linarith
          have hkw : vk w = 4 := congrArg Fin.val (hex21Off_fst_eq_neg_two hfst)
          have hkv' : vk v = 4 := by rw [hkv, port_of_true 4 hb]
          exact Or.inr (bw_ext (hwx.trans hx.symm) (hwy.trans hy.symm) (hkw.trans hkv'.symm))
    | vert hx hy hev hku hkv =>
      have hw := pos21_box w
      obtain ⟨hpx, hlo, hhi, hlt, hul, _, hvy⟩ := vert21_seg_props hx hy hev hku hp
      obtain ⟨_, _, huy, _⟩ := vert21_endpoints hx hy hev hku
      have hwx : vx w = vx u := nat_eq_of_real_diff_lt_one (by linarith) (by linarith)
      have hwy : vy w = vy u ∨ vy w = vy u + 1 :=
        nat_eq_or_succ_of_real_bounds (by linarith) (by linarith)
      rcases hwy with hwy | hwy
      · cases hb : blown21 (vx u) (vy u)
        · have hbw : blown21 (vx w) (vy w) = false := by rw [hwx, hwy, hb]
          have hkw : vk w = 0 := (vk_cases w).resolve_right (by rw [hbw]; decide)
          have hku' : vk u = 0 := by rw [hku, port_of_false 2 hb]
          exact Or.inl (bw_ext hwx hwy (hkw.trans hku'.symm))
        · have hbw : blown21 (vx w) (vy w) = true := by rw [hwx, hwy, hb]
          have huy' : (pos21 u).2 = 10 * (vy u : ℝ) + 3 := by rw [huy, hb]; simp
          simp only [pos21_of_true w hbw, hwx, hwy] at hlo
          have hsnd : (hex21Off w.1.2.2).2 = 3 := by
            have := (hex21Off_bounds w.1.2.2).2.2.2; linarith
          have hkw : vk w = 2 := congrArg Fin.val (hex21Off_snd_eq_three hsnd)
          have hku' : vk u = 2 := by rw [hku, port_of_true 2 hb]
          exact Or.inl (bw_ext hwx hwy (hkw.trans hku'.symm))
      · have hbv : blown21 (vx w) (vy w) = false := by
          cases hb : blown21 (vx w) (vy w)
          · rfl
          · have := blown21_white hb; omega
        have hkw : vk w = 0 := (vk_cases w).resolve_right (by rw [hbv]; decide)
        exact Or.inr (bw_ext (hwx.trans hx.symm) (hwy.trans hy.symm) (hkw.trans hkv.symm))
  · intro u₁ v₁ u₂ v₂ hd₁ hd₂ hne p hp₁ hp₂
    cases hd₁ with
    | hex hx1 hy1 hb1 hk1 =>
      cases hd₂ with
      | hex hx2 hy2 hb2 hk2 =>
        obtain ⟨x1l, x1h, y1l, y1h⟩ := hex21_seg_bounds hx1 hy1 hp₁
        obtain ⟨x2l, x2h, y2l, y2h⟩ := hex21_seg_bounds hx2 hy2 hp₂
        have hx : vx u₁ = vx u₂ := nat_eq_of_real_diff_lt_one (by linarith) (by linarith)
        have hy : vy u₁ = vy u₂ := nat_eq_of_real_diff_lt_one (by linarith) (by linarith)
        have hne_i : u₁.1.2.2 ≠ u₂.1.2.2 := by
          intro hki
          apply hne
          have hu_eq : u₁ = u₂ := bw_ext hx hy (congrArg Fin.val hki)
          have hv_eq : v₁ = v₂ := bw_ext (by omega) (by omega) (by
            have hkv : vk u₁ = vk u₂ := congrArg Fin.val hki; omega)
          rw [hu_eq, hv_eq]
        have hbv1 : blown21 (vx v₁) (vy v₁) = true := by rw [hx1, hy1, hb1]
        have hbv2 : blown21 (vx v₂) (vy v₂) = true := by rw [hx2, hy2, hb2]
        have hvk1 : v₁.1.2.2 = ⟨(u₁.1.2.2.val + 1) % 6, Nat.mod_lt _ (by omega)⟩ := Fin.ext hk1.symm
        have hvk2 : v₂.1.2.2 = ⟨(u₂.1.2.2.val + 1) % 6, Nat.mod_lt _ (by omega)⟩ := Fin.ext hk2.symm
        let p0 : ℝ × ℝ := (p.1 - 10 * (vx u₁ : ℝ), p.2 - 10 * (vy u₁ : ℝ))
        have hp0₁ : p0 ∈ segment ℝ (hex21Off u₁.1.2.2)
            (hex21Off ⟨(u₁.1.2.2.val + 1) % 6, Nat.mod_lt _ (by omega)⟩) := by
          rcases mem_segment_prod_iff.mp hp₁ with ⟨t, ht0, ht1, h1, h2⟩
          simp only [pos21_of_true u₁ hb1, pos21_of_true v₁ hbv1, hx1, hy1, hvk1] at h1 h2
          exact mem_segment_prod_iff.mpr
            ⟨t, ht0, ht1, by dsimp only [p0]; rw [h1]; ring, by dsimp only [p0]; rw [h2]; ring⟩
        have hp0₂ : p0 ∈ segment ℝ (hex21Off u₂.1.2.2)
            (hex21Off ⟨(u₂.1.2.2.val + 1) % 6, Nat.mod_lt _ (by omega)⟩) := by
          rcases mem_segment_prod_iff.mp hp₂ with ⟨t, ht0, ht1, h1, h2⟩
          simp only [pos21_of_true u₂ hb2, pos21_of_true v₂ hbv2, hx2, hy2,
            ← hx, ← hy, hvk2] at h1 h2
          exact mem_segment_prod_iff.mpr
            ⟨t, ht0, ht1, by dsimp only [p0]; rw [h1]; ring, by dsimp only [p0]; rw [h2]; ring⟩
        rcases (convex_hex_vert_and_seg hex21Off hex21Off_support).2
            u₁.1.2.2 u₂.1.2.2 hne_i p0 hp0₁ hp0₂ with ⟨k, hk_1, hk_2, hp0_eq⟩
        have hp_of_k : ∀ w : G21Vert r, vx w = vx u₁ → vy w = vy u₁ → w.1.2.2 = k →
            p = pos21 w := by
          intro w hwx hwy hwk
          have hbw : blown21 (vx w) (vy w) = true := by rw [hwx, hwy, hb1]
          rw [pos21_of_true w hbw, hwx, hwy, hwk]
          have h1 := congrArg Prod.fst hp0_eq
          have h2 := congrArg Prod.snd hp0_eq
          dsimp only [p0] at h1 h2
          exact Prod.ext (by linarith) (by linarith)
        rcases hk_1 with hk_1 | hk_1 <;> rcases hk_2 with hk_2 | hk_2
        · refine ⟨u₁, Or.inl rfl, Or.inl (bw_ext hx hy (congrArg Fin.val (hk_1.symm.trans hk_2))),
            hp_of_k u₁ rfl rfl hk_1.symm⟩
        · refine ⟨u₁, Or.inl rfl,
            Or.inr (bw_ext (hx.trans hx2.symm) (hy.trans hy2.symm)
              (congrArg Fin.val (hk_1.symm.trans (hk_2.trans hvk2.symm)))),
            hp_of_k u₁ rfl rfl hk_1.symm⟩
        · refine ⟨v₁, Or.inr rfl,
            Or.inl (bw_ext (hx1.trans hx) (hy1.trans hy)
              (congrArg Fin.val (hvk1.trans (hk_1.symm.trans hk_2)))),
            hp_of_k v₁ hx1 hy1 (hvk1.trans hk_1.symm)⟩
        · refine ⟨v₁, Or.inr rfl,
            Or.inr (bw_ext (hx1.trans (hx.trans hx2.symm)) (hy1.trans (hy.trans hy2.symm))
              (congrArg Fin.val (hvk1.trans (hk_1.symm.trans (hk_2.trans hvk2.symm))))),
            hp_of_k v₁ hx1 hy1 (hvk1.trans hk_1.symm)⟩
      | horiz hx2 hy2 hku2 hkv2 =>
        exact hex_vs_horiz hx1 hy1 hb1 hk1 hx2 hy2 hku2 hkv2 hp₁ hp₂
      | vert hx2 hy2 hev2 hku2 _ =>
        exact hex_vs_vert hx1 hy1 hb1 hk1 hx2 hy2 hev2 hku2 hp₁ hp₂
    | horiz hx1 hy1 hku1 hkv1 =>
      cases hd₂ with
      | hex hx2 hy2 hb2 hk2 =>
        rcases hex_vs_horiz hx2 hy2 hb2 hk2 hx1 hy1 hku1 hkv1 hp₂ hp₁ with ⟨w, hw2, hw1, hp⟩
        exact ⟨w, hw1, hw2, hp⟩
      | horiz hx2 hy2 hku2 hkv2 =>
        obtain ⟨hpy1, hlo1, hhi1, hlt1, hul1, _, _, hvh1⟩ :=
          horiz21_seg_props hx1 hy1 hku1 hkv1 hp₁
        obtain ⟨hpy2, hlo2, hhi2, hlt2, hul2, _, _, hvh2⟩ :=
          horiz21_seg_props hx2 hy2 hku2 hkv2 hp₂
        obtain ⟨_, _, hux1, hvx1⟩ := horiz21_endpoints hx1 hy1 hku1 hkv1
        obtain ⟨_, _, hux2, hvx2⟩ := horiz21_endpoints hx2 hy2 hku2 hkv2
        have hy : vy u₁ = vy u₂ := nat_eq_of_real_diff_lt_one (by linarith) (by linarith)
        have hne_x : vx u₁ ≠ vx u₂ := by
          intro hxeq
          apply hne
          have hu_eq : u₁ = u₂ := bw_ext hxeq hy (by rw [hku1, hku2, hxeq, hy])
          have hv_eq : v₁ = v₂ := bw_ext (by omega) (by omega)
            (by rw [hkv1, hkv2, hx1, hx2, hy1, hy2, hxeq, hy])
          rw [hu_eq, hv_eq]
        rcases Nat.lt_or_gt_of_ne hne_x with hlt | hgt
        · have hstep : vx u₂ = vx u₁ + 1 := by
            have : vx u₂ < vx u₁ + 2 := by
              rw [← Nat.cast_lt (α := ℝ)]; push_cast; linarith
            omega
          have hbv1 : blown21 (vx v₁) (vy v₁) = false := by
            cases hb : blown21 (vx v₁) (vy v₁)
            · rfl
            · have hb2 : blown21 (vx u₂) (vy u₂) = true := by rw [hstep, ← hx1, ← hy, ← hy1, hb]
              rw [hvx1, hb] at hhi1; rw [hux2, hb2, hstep] at hlo2
              simp only [ite_true] at hhi1 hlo2; push_cast at hlo2; linarith
          have hb2 : blown21 (vx u₂) (vy u₂) = false := by rw [hstep, ← hx1, ← hy, ← hy1, hbv1]
          have hvx1' : (pos21 v₁).1 = 10 * (vx u₁ : ℝ) + 10 := by rw [hvx1, hbv1]; simp
          have hux2' : (pos21 u₂).1 = 10 * (vx u₁ : ℝ) + 10 := by
            rw [hux2, hb2, hstep]; push_cast; simp <;> ring
          have hp_v1 : p = pos21 v₁ :=
            seg_eq_right_of_lin (a := 1) (b := 0) hp₁ (by linarith) (by linarith)
          have hp_u2 : p = pos21 u₂ :=
            seg_eq_left_of_lin (a := 1) (b := 0) hp₂ (by linarith) (by linarith)
          exact ⟨v₁, Or.inr rfl, Or.inl (pos21_inj (hp_v1.symm.trans hp_u2)), hp_v1⟩
        · have hstep : vx u₁ = vx u₂ + 1 := by
            have : vx u₁ < vx u₂ + 2 := by
              rw [← Nat.cast_lt (α := ℝ)]; push_cast; linarith
            omega
          have hbv2 : blown21 (vx v₂) (vy v₂) = false := by
            cases hb : blown21 (vx v₂) (vy v₂)
            · rfl
            · have hb1 : blown21 (vx u₁) (vy u₁) = true := by rw [hstep, ← hx2, hy, ← hy2, hb]
              rw [hvx2, hb] at hhi2; rw [hux1, hb1, hstep] at hlo1
              simp only [ite_true] at hhi2 hlo1; push_cast at hlo1; linarith
          have hb1 : blown21 (vx u₁) (vy u₁) = false := by rw [hstep, ← hx2, hy, ← hy2, hbv2]
          have hvx2' : (pos21 v₂).1 = 10 * (vx u₂ : ℝ) + 10 := by rw [hvx2, hbv2]; simp
          have hux1' : (pos21 u₁).1 = 10 * (vx u₂ : ℝ) + 10 := by
            rw [hux1, hb1, hstep]; push_cast; simp <;> ring
          have hp_u1 : p = pos21 u₁ :=
            seg_eq_left_of_lin (a := 1) (b := 0) hp₁ (by linarith) (by linarith)
          have hp_v2 : p = pos21 v₂ :=
            seg_eq_right_of_lin (a := 1) (b := 0) hp₂ (by linarith) (by linarith)
          exact ⟨u₁, Or.inl rfl, Or.inr (pos21_inj (hp_u1.symm.trans hp_v2)), hp_u1⟩
      | vert hx2 hy2 hev2 hku2 _ =>
        exact horiz_vs_vert hx1 hy1 hku1 hkv1 hx2 hy2 hev2 hku2 hp₁ hp₂
    | vert hx1 hy1 hev1 hku1 hkv1 =>
      cases hd₂ with
      | hex hx2 hy2 hb2 hk2 =>
        rcases hex_vs_vert hx2 hy2 hb2 hk2 hx1 hy1 hev1 hku1 hp₂ hp₁ with ⟨w, hw2, hw1, hp⟩
        exact ⟨w, hw1, hw2, hp⟩
      | horiz hx2 hy2 hku2 hkv2 =>
        rcases horiz_vs_vert hx2 hy2 hku2 hkv2 hx1 hy1 hev1 hku1 hp₂ hp₁ with ⟨w, hw2, hw1, hp⟩
        exact ⟨w, hw1, hw2, hp⟩
      | vert hx2 hy2 hev2 hku2 hkv2 =>
        obtain ⟨hpx1, hlo1, hhi1, _, hul1, _, hvy1⟩ :=
          vert21_seg_props hx1 hy1 hev1 hku1 hp₁
        obtain ⟨hpx2, hlo2, hhi2, _, hul2, _, hvy2⟩ :=
          vert21_seg_props hx2 hy2 hev2 hku2 hp₂
        have hx : vx u₁ = vx u₂ := nat_eq_of_real_diff_lt_one (by linarith) (by linarith)
        have hne_y : vy u₁ ≠ vy u₂ := by
          intro hyeq
          apply hne
          have hu_eq : u₁ = u₂ := bw_ext hx hyeq (by rw [hku1, hku2, hx, hyeq])
          have hv_eq : v₁ = v₂ := bw_ext (by omega) (by omega) (hkv1.trans hkv2.symm)
          rw [hu_eq, hv_eq]
        have h1 : vy u₁ < vy u₂ + 2 := by
          rw [← Nat.cast_lt (α := ℝ)]; push_cast; linarith
        have h2 : vy u₂ < vy u₁ + 2 := by
          rw [← Nat.cast_lt (α := ℝ)]; push_cast; linarith
        omega

end PlanarG21

/-- **Theorem `thm:families` (i), planarity clause.** For every `r : ℕ`, the graph `G₂₁(r)` admits
a crossing-free straight-line plane drawing in `ℝ × ℝ`. -/
theorem G21_isStraightLinePlanar (r : ℕ) : IsStraightLinePlanar (G21 r) :=
  ⟨PlanarG21.pos21, PlanarG21.g21_isPlaneDrawing r⟩

/-! ### Part 2: Crossing-free straight-line plane drawing of `G₁₃(r)` -/

namespace PlanarG13

open G13Fam

/-- Offsets of the strictly convex hexagon placed at each site `(20 i, 20 j)` of `G₁₃(r)`. -/
private def hex13Off (k : Fin 6) : ℝ × ℝ :=
  match k.val with
  | 0 => (4, 0)
  | 1 => (0, 4)
  | 2 => (-3, 3)
  | 3 => (-4, 0)
  | 4 => (0, -4)
  | _ => (3, -3)

private theorem hex13Off_support (i : Fin 6) : ∃ a b c : ℝ,
    a * (hex13Off i).1 + b * (hex13Off i).2 = c ∧
    a * (hex13Off ⟨(i.val + 1) % 6, Nat.mod_lt _ (by omega)⟩).1 +
      b * (hex13Off ⟨(i.val + 1) % 6, Nat.mod_lt _ (by omega)⟩).2 = c ∧
    ∀ j : Fin 6, j ≠ i → j ≠ ⟨(i.val + 1) % 6, Nat.mod_lt _ (by omega)⟩ →
      a * (hex13Off j).1 + b * (hex13Off j).2 < c := by
  fin_cases i
  · refine ⟨1, 1, 4, by simp [hex13Off] <;> norm_num, by simp [hex13Off] <;> norm_num, fun j h1 h2 => ?_⟩
    fin_cases j <;> first | contradiction | (simp [hex13Off] <;> norm_num)
  · refine ⟨-1, 3, 12, by simp [hex13Off] <;> norm_num, by simp [hex13Off] <;> norm_num, fun j h1 h2 => ?_⟩
    fin_cases j <;> first | contradiction | (simp [hex13Off] <;> norm_num)
  · refine ⟨-3, 1, 12, by simp [hex13Off] <;> norm_num, by simp [hex13Off] <;> norm_num, fun j h1 h2 => ?_⟩
    fin_cases j <;> first | contradiction | (simp [hex13Off] <;> norm_num)
  · refine ⟨-1, -1, 4, by simp [hex13Off] <;> norm_num, by simp [hex13Off] <;> norm_num, fun j h1 h2 => ?_⟩
    fin_cases j <;> first | contradiction | (simp [hex13Off] <;> norm_num)
  · refine ⟨1, -3, 12, by simp [hex13Off] <;> norm_num, by simp [hex13Off] <;> norm_num, fun j h1 h2 => ?_⟩
    fin_cases j <;> first | contradiction | (simp [hex13Off] <;> norm_num)
  · refine ⟨3, -1, 12, by simp [hex13Off] <;> norm_num, by simp [hex13Off] <;> norm_num, fun j h1 h2 => ?_⟩
    fin_cases j <;> first | contradiction | (simp [hex13Off] <;> norm_num)

private theorem hex13Off_inj : Function.Injective hex13Off := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp [hex13Off] at h <;> first | rfl | norm_num at h

private theorem hex13Off_bounds (t : Fin 6) :
    -4 ≤ (hex13Off t).1 ∧ (hex13Off t).1 ≤ 4 ∧
    -4 ≤ (hex13Off t).2 ∧ (hex13Off t).2 ≤ 4 ∧
    -4 ≤ (hex13Off t).1 + (hex13Off t).2 ∧ (hex13Off t).1 + (hex13Off t).2 ≤ 4 ∧
    -6 ≤ (hex13Off t).2 - (hex13Off t).1 ∧ (hex13Off t).2 - (hex13Off t).1 ≤ 6 := by
  fin_cases t <;> (simp [hex13Off] <;> norm_num)

private theorem hex13Off_x_lt_4 {t : Fin 6} (h : t ≠ 0) : (hex13Off t).1 < 4 := by
  fin_cases t <;> first | exact absurd rfl h | (simp [hex13Off] <;> norm_num)

private theorem hex13Off_neg4_lt_x {t : Fin 6} (h : t ≠ 3) : -4 < (hex13Off t).1 := by
  fin_cases t <;> first | exact absurd rfl h | (simp [hex13Off] <;> norm_num)

private theorem hex13Off_y_lt_4 {t : Fin 6} (h : t ≠ 1) : (hex13Off t).2 < 4 := by
  fin_cases t <;> first | exact absurd rfl h | (simp [hex13Off] <;> norm_num)

private theorem hex13Off_neg4_lt_y {t : Fin 6} (h : t ≠ 4) : -4 < (hex13Off t).2 := by
  fin_cases t <;> first | exact absurd rfl h | (simp [hex13Off] <;> norm_num)

private theorem hex13Off_yx_lt_6 {t : Fin 6} (h : t ≠ 2) : (hex13Off t).2 - (hex13Off t).1 < 6 := by
  fin_cases t <;> first | exact absurd rfl h | (simp [hex13Off] <;> norm_num)

private theorem hex13Off_neg6_lt_yx {t : Fin 6} (h : t ≠ 5) :
    -6 < (hex13Off t).2 - (hex13Off t).1 := by
  fin_cases t <;> first | exact absurd rfl h | (simp [hex13Off] <;> norm_num)

/-- Straight-line position of a vertex of `G₁₃(r)` in `ℝ × ℝ`. -/
private def pos13 {r : ℕ} : G13Vert r → ℝ × ℝ
  | .hx i j t => (20 * (i.val : ℝ) + (hex13Off t).1, 20 * (j.val : ℝ) + (hex13Off t).2)
  | .la i j e => (20 * (i.val : ℝ) + (if e.val = 0 then 8 else 12), 20 * (j.val : ℝ))
  | .lc i j => (20 * (i.val : ℝ), 20 * (j.val : ℝ) + 10)
  | .ld i j => (20 * (i.val : ℝ) + 10, 20 * (j.val : ℝ) + 10)

private theorem no_mult20_in_3_17 (a b : ℕ) (x : ℝ)
    (h1 : 20 * (a : ℝ) + 3 ≤ x) (h2 : x ≤ 20 * (a : ℝ) + 17) (h3 : x = 20 * (b : ℝ)) : False := by
  have hlt1 : a < b := by rw [← Nat.cast_lt (α := ℝ)]; linarith
  have hlt2 : b < a + 1 := by rw [← Nat.cast_lt (α := ℝ)]; push_cast; linarith
  omega

private theorem pos13_inj {r : ℕ} : Function.Injective (pos13 (r := r)) := by
  intro u v h
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  cases u with
  | hx i j t =>
    have hb := hex13Off_bounds t
    cases v with
    | hx i' j' t' =>
      have hb' := hex13Off_bounds t'
      simp only [pos13] at h1 h2
      have hi : i.val = i'.val := nat_eq_of_real_diff_lt_one (by linarith) (by linarith)
      have hj : j.val = j'.val := nat_eq_of_real_diff_lt_one (by linarith) (by linarith)
      have ht : t = t' := hex13Off_inj
        (Prod.ext (by rw [hi] at h1; linarith) (by rw [hj] at h2; linarith))
      rw [Fin.ext hi, Fin.ext hj, ht]
    | la a' j' e' =>
      simp only [pos13] at h1 h2
      have hbd : 20 * (a'.val : ℝ) + 8 ≤ 20 * (i.val : ℝ) + 4 ∧
          20 * (i.val : ℝ) - 4 ≤ 20 * (a'.val : ℝ) + 12 := by
        split_ifs at h1 <;> constructor <;> linarith
      have hlt1 : a'.val < i.val := by rw [← Nat.cast_lt (α := ℝ)]; linarith
      have hlt2 : i.val < a'.val + 1 := by rw [← Nat.cast_lt (α := ℝ)]; push_cast; linarith
      omega
    | lc i' b' =>
      simp only [pos13] at h1 h2
      have hlt1 : b'.val < j.val := by rw [← Nat.cast_lt (α := ℝ)]; linarith
      have hlt2 : j.val < b'.val + 1 := by rw [← Nat.cast_lt (α := ℝ)]; push_cast; linarith
      omega
    | ld a' b' =>
      simp only [pos13] at h1 h2
      have hlt1 : a'.val < i.val := by rw [← Nat.cast_lt (α := ℝ)]; linarith
      have hlt2 : i.val < a'.val + 1 := by rw [← Nat.cast_lt (α := ℝ)]; push_cast; linarith
      omega
  | la a j e =>
    cases v with
    | hx i' j' t' =>
      have hb' := hex13Off_bounds t'
      simp only [pos13] at h1 h2
      have hbd : 20 * (a.val : ℝ) + 8 ≤ 20 * (i'.val : ℝ) + 4 ∧
          20 * (i'.val : ℝ) - 4 ≤ 20 * (a.val : ℝ) + 12 := by
        split_ifs at h1 <;> constructor <;> linarith
      have hlt1 : a.val < i'.val := by rw [← Nat.cast_lt (α := ℝ)]; linarith
      have hlt2 : i'.val < a.val + 1 := by rw [← Nat.cast_lt (α := ℝ)]; push_cast; linarith
      omega
    | la a' j' e' =>
      simp only [pos13] at h1 h2
      have hj : j.val = j'.val := nat_eq_of_real_diff_lt_one (by linarith) (by linarith)
      have ha : a.val = a'.val := by
        have hbd : 20 * (a.val : ℝ) < 20 * (a'.val : ℝ) + 20 ∧
            20 * (a'.val : ℝ) < 20 * (a.val : ℝ) + 20 := by
          split_ifs at h1 <;> constructor <;> linarith
        exact nat_eq_of_real_diff_lt_one (by linarith) (by linarith)
      have he : e.val = e'.val := by
        rw [ha] at h1
        have he1 := e.isLt; have he2 := e'.isLt
        split_ifs at h1 <;> first | omega | linarith
      rw [Fin.ext ha, Fin.ext hj, Fin.ext he]
    | lc i' b' =>
      simp only [pos13] at h1 h2
      exact False.elim (no_mult20_in_3_17 b'.val j.val (20 * (j.val : ℝ))
        (by linarith) (by linarith) rfl)
    | ld a' b' =>
      simp only [pos13] at h1 h2
      exact False.elim (no_mult20_in_3_17 b'.val j.val (20 * (j.val : ℝ))
        (by linarith) (by linarith) rfl)
  | lc i b =>
    cases v with
    | hx i' j' t' =>
      have hb' := hex13Off_bounds t'
      simp only [pos13] at h1 h2
      have hlt1 : b.val < j'.val := by rw [← Nat.cast_lt (α := ℝ)]; linarith
      have hlt2 : j'.val < b.val + 1 := by rw [← Nat.cast_lt (α := ℝ)]; push_cast; linarith
      omega
    | la a' j' e' =>
      simp only [pos13] at h1 h2
      exact False.elim (no_mult20_in_3_17 b.val j'.val (20 * (j'.val : ℝ))
        (by linarith) (by linarith) rfl)
    | lc i' b' =>
      simp only [pos13] at h1 h2
      have hi : i.val = i'.val := nat_eq_of_real_diff_lt_one (by linarith) (by linarith)
      have hb : b.val = b'.val := nat_eq_of_real_diff_lt_one (by linarith) (by linarith)
      rw [Fin.ext hi, Fin.ext hb]
    | ld a' b' =>
      simp only [pos13] at h1 h2
      exact False.elim (no_mult20_in_3_17 a'.val i.val (20 * (i.val : ℝ))
        (by linarith) (by linarith) rfl)
  | ld a b =>
    cases v with
    | hx i' j' t' =>
      have hb' := hex13Off_bounds t'
      simp only [pos13] at h1 h2
      have hlt1 : a.val < i'.val := by rw [← Nat.cast_lt (α := ℝ)]; linarith
      have hlt2 : i'.val < a.val + 1 := by rw [← Nat.cast_lt (α := ℝ)]; push_cast; linarith
      omega
    | la a' j' e' =>
      simp only [pos13] at h1 h2
      exact False.elim (no_mult20_in_3_17 b.val j'.val (20 * (j'.val : ℝ))
        (by linarith) (by linarith) rfl)
    | lc i' b' =>
      simp only [pos13] at h1 h2
      exact False.elim (no_mult20_in_3_17 a.val i'.val (20 * (i'.val : ℝ))
        (by linarith) (by linarith) rfl)
    | ld a' b' =>
      simp only [pos13] at h1 h2
      have ha : a.val = a'.val := nat_eq_of_real_diff_lt_one (by linarith) (by linarith)
      have hb : b.val = b'.val := nat_eq_of_real_diff_lt_one (by linarith) (by linarith)
      rw [Fin.ext ha, Fin.ext hb]

/-- Canonical directed edges of `G₁₃(r)`, grouped into hexagons and the three link families. -/
private inductive Dir13 {r : ℕ} : G13Vert r → G13Vert r → Prop
  | hex (i j : Fin r) (t : Fin 6) :
      Dir13 (.hx i j t) (.hx i j ⟨(t.val + 1) % 6, Nat.mod_lt _ (by omega)⟩)
  | la0 (a : Fin (r - 1)) (j : Fin r) :
      Dir13 (.hx (fl a) j 0) (.la a j 0)
  | laM (a : Fin (r - 1)) (j : Fin r) :
      Dir13 (.la a j 0) (.la a j 1)
  | la1 (a : Fin (r - 1)) (j : Fin r) :
      Dir13 (.la a j 1) (.hx (fr a) j 3)
  | lc0 (i : Fin r) (b : Fin (r - 1)) :
      Dir13 (.hx i (fl b) 1) (.lc i b)
  | lc1 (i : Fin r) (b : Fin (r - 1)) :
      Dir13 (.lc i b) (.hx i (fr b) 4)
  | ld0 (a b : Fin (r - 1)) :
      Dir13 (.hx (fr a) (fl b) 2) (.ld a b)
  | ld1 (a b : Fin (r - 1)) :
      Dir13 (.ld a b) (.hx (fl a) (fr b) 5)

private theorem adj_to_dir13 {r : ℕ} {u v : G13Vert r} (h : (G13 r).Adj u v) :
    Dir13 u v ∨ Dir13 v u := by
  cases u with
  | hx i j t =>
    cases v with
    | hx i' j' t' =>
      rw [adj_hx_hx] at h
      rcases h with ⟨hi, hj, ht | ht⟩
      · have hi' : i' = i := Fin.ext hi.symm
        have hj' : j' = j := Fin.ext hj.symm
        have ht' : t' = ⟨(t.val + 1) % 6, Nat.mod_lt _ (by decide)⟩ := Fin.ext ht.symm
        subst hi'; subst hj'; subst ht'
        exact Or.inl (Dir13.hex _ _ _)
      · have hi' : i = i' := Fin.ext hi
        have hj' : j = j' := Fin.ext hj
        have ht' : t = ⟨(t'.val + 1) % 6, Nat.mod_lt _ (by decide)⟩ := Fin.ext ht.symm
        subst hi'; subst hj'; subst ht'
        exact Or.inr (Dir13.hex _ _ _)
    | la a' j' e' =>
      rw [adj_hx_la] at h
      rcases h with ⟨hj, ⟨he, ht, hi⟩ | ⟨he, ht, hi⟩⟩
      · have hj' : j = j' := Fin.ext hj
        have he' : e' = 0 := Fin.ext he
        have ht' : t = 0 := Fin.ext ht
        have hi' : i = fl a' := Fin.ext hi
        subst hj'; subst he'; subst ht'; subst hi'
        exact Or.inl (Dir13.la0 _ _)
      · have hj' : j = j' := Fin.ext hj
        have he' : e' = 1 := Fin.ext he
        have ht' : t = 3 := Fin.ext ht
        have hi' : i = fr a' := Fin.ext hi
        subst hj'; subst he'; subst ht'; subst hi'
        exact Or.inr (Dir13.la1 _ _)
    | lc i' b' =>
      rw [adj_hx_lc] at h
      rcases h with ⟨hi, ⟨ht, hj⟩ | ⟨ht, hj⟩⟩
      · have hi' : i = i' := Fin.ext hi
        have ht' : t = 1 := Fin.ext ht
        have hj' : j = fl b' := Fin.ext hj
        subst hi'; subst ht'; subst hj'
        exact Or.inl (Dir13.lc0 _ _)
      · have hi' : i = i' := Fin.ext hi
        have ht' : t = 4 := Fin.ext ht
        have hj' : j = fr b' := Fin.ext hj
        subst hi'; subst ht'; subst hj'
        exact Or.inr (Dir13.lc1 _ _)
    | ld a' b' =>
      rw [adj_hx_ld] at h
      rcases h with ⟨ht, hi, hj⟩ | ⟨ht, hi, hj⟩
      · have ht' : t = 2 := Fin.ext ht
        have hi' : i = fr a' := Fin.ext hi
        have hj' : j = fl b' := Fin.ext hj
        subst ht'; subst hi'; subst hj'
        exact Or.inl (Dir13.ld0 _ _)
      · have ht' : t = 5 := Fin.ext ht
        have hi' : i = fl a' := Fin.ext hi
        have hj' : j = fr b' := Fin.ext hj
        subst ht'; subst hi'; subst hj'
        exact Or.inr (Dir13.ld1 _ _)
  | la a j e =>
    cases v with
    | hx i' j' t' =>
      rw [adj_la_hx] at h
      rcases h with ⟨hj, ⟨he, ht, hi⟩ | ⟨he, ht, hi⟩⟩
      · have hj' : j' = j := Fin.ext hj
        have he' : e = 0 := Fin.ext he
        have ht' : t' = 0 := Fin.ext ht
        have hi' : i' = fl a := Fin.ext hi
        subst hj'; subst he'; subst ht'; subst hi'
        exact Or.inr (Dir13.la0 _ _)
      · have hj' : j' = j := Fin.ext hj
        have he' : e = 1 := Fin.ext he
        have ht' : t' = 3 := Fin.ext ht
        have hi' : i' = fr a := Fin.ext hi
        subst hj'; subst he'; subst ht'; subst hi'
        exact Or.inl (Dir13.la1 _ _)
    | la a' j' e' =>
      rw [adj_la_la] at h
      rcases h with ⟨ha, hj, hne⟩
      have ha' : a' = a := Fin.ext ha.symm
      have hj' : j' = j := Fin.ext hj.symm
      subst ha'; subst hj'
      fin_cases e <;> fin_cases e'
      · exact absurd rfl hne
      · exact Or.inl (Dir13.laM _ _)
      · exact Or.inr (Dir13.laM _ _)
      · exact absurd rfl hne
    | lc _ _ => exact absurd h not_adj_la_lc
    | ld _ _ => exact absurd h not_adj_la_ld
  | lc i b =>
    cases v with
    | hx i' j' t' =>
      rw [adj_lc_hx] at h
      rcases h with ⟨hi, ⟨ht, hj⟩ | ⟨ht, hj⟩⟩
      · have hi' : i' = i := Fin.ext hi
        have ht' : t' = 1 := Fin.ext ht
        have hj' : j' = fl b := Fin.ext hj
        subst hi'; subst ht'; subst hj'
        exact Or.inr (Dir13.lc0 _ _)
      · have hi' : i' = i := Fin.ext hi
        have ht' : t' = 4 := Fin.ext ht
        have hj' : j' = fr b := Fin.ext hj
        subst hi'; subst ht'; subst hj'
        exact Or.inl (Dir13.lc1 _ _)
    | la _ _ _ => exact absurd h not_adj_lc_la
    | lc _ _ => exact absurd h not_adj_lc_lc
    | ld _ _ => exact absurd h not_adj_lc_ld
  | ld a b =>
    cases v with
    | hx i' j' t' =>
      rw [adj_ld_hx] at h
      rcases h with ⟨ht, hi, hj⟩ | ⟨ht, hi, hj⟩
      · have ht' : t' = 2 := Fin.ext ht
        have hi' : i' = fr a := Fin.ext hi
        have hj' : j' = fl b := Fin.ext hj
        subst ht'; subst hi'; subst hj'
        exact Or.inr (Dir13.ld0 _ _)
      · have ht' : t' = 5 := Fin.ext ht
        have hi' : i' = fl a := Fin.ext hi
        have hj' : j' = fr b := Fin.ext hj
        subst ht'; subst hi'; subst hj'
        exact Or.inl (Dir13.ld1 _ _)
    | la _ _ _ => exact absurd h not_adj_ld_la
    | lc _ _ => exact absurd h not_adj_ld_lc
    | ld _ _ => exact absurd h not_adj_ld_ld

/-- Coarse geometric family of a directed edge of `G₁₃(r)`, recording exact discrete sub-interval
endpoints so same-link segment pairs reduce immediately to interval arithmetic. -/
private inductive Fam13 {r : ℕ} (u v : G13Vert r) : Prop
  | hex (i j : Fin r) (t : Fin 6) :
      u = .hx i j t → v = .hx i j ⟨(t.val + 1) % 6, Nat.mod_lt _ (by omega)⟩ → Fam13 u v
  | linkA (a : Fin (r - 1)) (j : Fin r) (lo hi : ℝ) :
      ((lo = 4 ∧ hi = 8) ∨ (lo = 8 ∧ hi = 12) ∨ (lo = 12 ∧ hi = 16)) →
      pos13 u = (20 * (a.val : ℝ) + lo, 20 * (j.val : ℝ)) →
      pos13 v = (20 * (a.val : ℝ) + hi, 20 * (j.val : ℝ)) →
      Fam13 u v
  | linkC (i : Fin r) (b : Fin (r - 1)) (lo hi : ℝ) :
      ((lo = 4 ∧ hi = 10) ∨ (lo = 10 ∧ hi = 16)) →
      pos13 u = (20 * (i.val : ℝ), 20 * (b.val : ℝ) + lo) →
      pos13 v = (20 * (i.val : ℝ), 20 * (b.val : ℝ) + hi) →
      Fam13 u v
  | linkD (a b : Fin (r - 1)) (lo hi : ℝ) :
      ((lo = 10 ∧ hi = 17) ∨ (lo = 3 ∧ hi = 10)) →
      pos13 u = (20 * (a.val : ℝ) + hi, 20 * (b.val : ℝ) + (20 - hi)) →
      pos13 v = (20 * (a.val : ℝ) + lo, 20 * (b.val : ℝ) + (20 - lo)) →
      Fam13 u v

private theorem dir13_to_fam {r : ℕ} {u v : G13Vert r} (h : Dir13 u v) : Fam13 u v := by
  cases h with
  | hex i j t => exact Fam13.hex i j t rfl rfl
  | la0 a j =>
    refine Fam13.linkA a j 4 8 (Or.inl ⟨rfl, rfl⟩) ?_ ?_
    · simp [pos13, hex13Off, fl_val]
    · simp [pos13]
  | laM a j =>
    refine Fam13.linkA a j 8 12 (Or.inr (Or.inl ⟨rfl, rfl⟩)) ?_ ?_
    · simp [pos13]
    · simp [pos13]
  | la1 a j =>
    refine Fam13.linkA a j 12 16 (Or.inr (Or.inr ⟨rfl, rfl⟩)) ?_ ?_
    · simp [pos13]
    · apply Prod.ext <;> simp [pos13, hex13Off, fr_val] <;> ring
  | lc0 i b =>
    refine Fam13.linkC i b 4 10 (Or.inl ⟨rfl, rfl⟩) ?_ ?_
    · simp [pos13, hex13Off, fl_val]
    · simp [pos13]
  | lc1 i b =>
    refine Fam13.linkC i b 10 16 (Or.inr ⟨rfl, rfl⟩) ?_ ?_
    · simp [pos13]
    · apply Prod.ext <;> simp [pos13, hex13Off, fr_val] <;> ring
  | ld0 a b =>
    refine Fam13.linkD a b 10 17 (Or.inl ⟨rfl, rfl⟩) ?_ ?_
    · apply Prod.ext <;> simp [pos13, hex13Off, fr_val, fl_val] <;> ring
    · apply Prod.ext <;> simp [pos13] <;> norm_num
  | ld1 a b =>
    refine Fam13.linkD a b 3 10 (Or.inr ⟨rfl, rfl⟩) ?_ ?_
    · apply Prod.ext <;> simp [pos13] <;> norm_num
    · apply Prod.ext <;> simp [pos13, hex13Off, fl_val, fr_val] <;> ring

private theorem hex13_seg_bounds {r : ℕ} {i j : Fin r} {t : Fin 6} {p : ℝ × ℝ}
    (hp : p ∈ segment ℝ (pos13 (G13Vert.hx i j t))
      (pos13 (G13Vert.hx i j ⟨(t.val + 1) % 6, Nat.mod_lt _ (by omega)⟩))) :
    20 * (i.val : ℝ) - 4 ≤ p.1 ∧ p.1 ≤ 20 * (i.val : ℝ) + 4 ∧
    20 * (j.val : ℝ) - 4 ≤ p.2 ∧ p.2 ≤ 20 * (j.val : ℝ) + 4 ∧
    20 * (i.val : ℝ) + 20 * (j.val : ℝ) - 4 ≤ p.1 + p.2 ∧
    p.1 + p.2 ≤ 20 * (i.val : ℝ) + 20 * (j.val : ℝ) + 4 ∧
    20 * (j.val : ℝ) - 20 * (i.val : ℝ) - 6 ≤ p.2 - p.1 ∧
    p.2 - p.1 ≤ 20 * (j.val : ℝ) - 20 * (i.val : ℝ) + 6 := by
  have hb1 := hex13Off_bounds t
  have hb2 := hex13Off_bounds ⟨(t.val + 1) % 6, Nat.mod_lt _ (by omega)⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have := seg_lin_ge (a := 1) (b := 0) (c := 20 * (i.val : ℝ) - 4) hp
      (by simp only [pos13]; linarith) (by simp only [pos13]; linarith)
    linarith
  · have := seg_lin_le (a := 1) (b := 0) (c := 20 * (i.val : ℝ) + 4) hp
      (by simp only [pos13]; linarith) (by simp only [pos13]; linarith)
    linarith
  · have := seg_lin_ge (a := 0) (b := 1) (c := 20 * (j.val : ℝ) - 4) hp
      (by simp only [pos13]; linarith) (by simp only [pos13]; linarith)
    linarith
  · have := seg_lin_le (a := 0) (b := 1) (c := 20 * (j.val : ℝ) + 4) hp
      (by simp only [pos13]; linarith) (by simp only [pos13]; linarith)
    linarith
  · have := seg_lin_ge (a := 1) (b := 1) (c := 20 * (i.val : ℝ) + 20 * (j.val : ℝ) - 4) hp
      (by simp only [pos13]; linarith) (by simp only [pos13]; linarith)
    linarith
  · have := seg_lin_le (a := 1) (b := 1) (c := 20 * (i.val : ℝ) + 20 * (j.val : ℝ) + 4) hp
      (by simp only [pos13]; linarith) (by simp only [pos13]; linarith)
    linarith
  · have := seg_lin_ge (a := -1) (b := 1) (c := 20 * (j.val : ℝ) - 20 * (i.val : ℝ) - 6) hp
      (by simp only [pos13]; linarith) (by simp only [pos13]; linarith)
    linarith
  · have := seg_lin_le (a := -1) (b := 1) (c := 20 * (j.val : ℝ) - 20 * (i.val : ℝ) + 6) hp
      (by simp only [pos13]; linarith) (by simp only [pos13]; linarith)
    linarith

private theorem hex13_at_extreme {r : ℕ} {i j : Fin r} {t : Fin 6} {p : ℝ × ℝ}
    (hp : p ∈ segment ℝ (pos13 (G13Vert.hx i j t))
      (pos13 (G13Vert.hx i j ⟨(t.val + 1) % 6, Nat.mod_lt _ (by omega)⟩)))
    (a b c : ℝ) (k0 : Fin 6)
    (heq0 : a * (hex13Off k0).1 + b * (hex13Off k0).2 = c)
    (hlt : ∀ k : Fin 6, k ≠ k0 → a * (hex13Off k).1 + b * (hex13Off k).2 < c)
    (hp_eq : a * p.1 + b * p.2 = a * (20 * (i.val : ℝ)) + b * (20 * (j.val : ℝ)) + c) :
    (t = k0 ∧ p = pos13 (G13Vert.hx i j t)) ∨
    (⟨(t.val + 1) % 6, Nat.mod_lt _ (by omega)⟩ = k0 ∧
      p = pos13 (G13Vert.hx i j ⟨(t.val + 1) % 6, Nat.mod_lt _ (by omega)⟩)) := by
  let t' : Fin 6 := ⟨(t.val + 1) % 6, Nat.mod_lt _ (by omega)⟩
  have htne : t ≠ t' := by
    have htlt := t.isLt
    intro h; have := congrArg Fin.val h; dsimp only [t'] at this; omega
  have hlin : ∀ k : Fin 6,
      a * (pos13 (G13Vert.hx i j k)).1 + b * (pos13 (G13Vert.hx i j k)).2 =
        a * (20 * (i.val : ℝ)) + b * (20 * (j.val : ℝ)) +
          (a * (hex13Off k).1 + b * (hex13Off k).2) := by
    intro k; simp only [pos13]; ring
  by_cases h1 : t = k0
  · have h2 : t' ≠ k0 := fun h => htne (h1.trans h.symm)
    have hlt2 := hlt t' h2
    have hpt : p = pos13 (G13Vert.hx i j t) := seg_eq_left_of_lin (a := a) (b := b) hp
      (by rw [hlin t, hlin t', h1]; linarith)
      (by rw [hlin t, h1]; linarith)
    exact Or.inl ⟨h1, hpt⟩
  · by_cases h2 : t' = k0
    · have hlt1 := hlt t h1
      have hpt : p = pos13 (G13Vert.hx i j t') := seg_eq_right_of_lin (a := a) (b := b) hp
        (by rw [hlin t, hlin t', h2]; linarith)
        (by rw [hlin t', h2]; linarith)
      exact Or.inr ⟨h2, hpt⟩
    · have hlt1 := hlt t h1
      have hlt2 := hlt t' h2
      have hltp := seg_lin_lt (a := a) (b := b)
        (c := a * (20 * (i.val : ℝ)) + b * (20 * (j.val : ℝ)) + c) hp
        (by rw [hlin t]; linarith) (by rw [hlin t']; linarith)
      linarith

private theorem linkA_seg_props {r : ℕ} {u v : G13Vert r} {a : Fin (r - 1)} {j : Fin r}
    {lo hi : ℝ} {p : ℝ × ℝ}
    (hlt : lo < hi)
    (hu : pos13 u = (20 * (a.val : ℝ) + lo, 20 * (j.val : ℝ)))
    (hv : pos13 v = (20 * (a.val : ℝ) + hi, 20 * (j.val : ℝ)))
    (hp : p ∈ segment ℝ (pos13 u) (pos13 v)) :
    p.2 = 20 * (j.val : ℝ) ∧
    20 * (a.val : ℝ) + lo ≤ p.1 ∧ p.1 ≤ 20 * (a.val : ℝ) + hi := by
  refine ⟨?_, ?_, ?_⟩
  · have := seg_lin_eq (a := 0) (b := 1) (c := 20 * (j.val : ℝ)) hp
      (by simp [hu]) (by simp [hv])
    linarith
  · have := seg_lin_ge (a := 1) (b := 0) (c := 20 * (a.val : ℝ) + lo) hp
      (by simp [hu]) (by simp [hv]; linarith)
    linarith
  · have := seg_lin_le (a := 1) (b := 0) (c := 20 * (a.val : ℝ) + hi) hp
      (by simp [hu]; linarith) (by simp [hv])
    linarith

private theorem linkC_seg_props {r : ℕ} {u v : G13Vert r} {i : Fin r} {b : Fin (r - 1)}
    {lo hi : ℝ} {p : ℝ × ℝ}
    (hlt : lo < hi)
    (hu : pos13 u = (20 * (i.val : ℝ), 20 * (b.val : ℝ) + lo))
    (hv : pos13 v = (20 * (i.val : ℝ), 20 * (b.val : ℝ) + hi))
    (hp : p ∈ segment ℝ (pos13 u) (pos13 v)) :
    p.1 = 20 * (i.val : ℝ) ∧
    20 * (b.val : ℝ) + lo ≤ p.2 ∧ p.2 ≤ 20 * (b.val : ℝ) + hi := by
  refine ⟨?_, ?_, ?_⟩
  · have := seg_lin_eq (a := 1) (b := 0) (c := 20 * (i.val : ℝ)) hp
      (by simp [hu]) (by simp [hv])
    linarith
  · have := seg_lin_ge (a := 0) (b := 1) (c := 20 * (b.val : ℝ) + lo) hp
      (by simp [hu]) (by simp [hv]; linarith)
    linarith
  · have := seg_lin_le (a := 0) (b := 1) (c := 20 * (b.val : ℝ) + hi) hp
      (by simp [hu]; linarith) (by simp [hv])
    linarith

private theorem linkD_seg_props {r : ℕ} {u v : G13Vert r} {a b : Fin (r - 1)}
    {lo hi : ℝ} {p : ℝ × ℝ}
    (hlt : lo < hi)
    (hu : pos13 u = (20 * (a.val : ℝ) + hi, 20 * (b.val : ℝ) + (20 - hi)))
    (hv : pos13 v = (20 * (a.val : ℝ) + lo, 20 * (b.val : ℝ) + (20 - lo)))
    (hp : p ∈ segment ℝ (pos13 u) (pos13 v)) :
    p.1 + p.2 = 20 * (a.val : ℝ) + 20 * (b.val : ℝ) + 20 ∧
    20 * (a.val : ℝ) + lo ≤ p.1 ∧ p.1 ≤ 20 * (a.val : ℝ) + hi ∧
    20 * (b.val : ℝ) + (20 - hi) ≤ p.2 ∧ p.2 ≤ 20 * (b.val : ℝ) + (20 - lo) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have := seg_lin_eq (a := 1) (b := 1) (c := 20 * (a.val : ℝ) + 20 * (b.val : ℝ) + 20) hp
      (by simp [hu]; linarith) (by simp [hv]; linarith)
    linarith
  · have := seg_lin_ge (a := 1) (b := 0) (c := 20 * (a.val : ℝ) + lo) hp
      (by simp [hu]; linarith) (by simp [hv])
    linarith
  · have := seg_lin_le (a := 1) (b := 0) (c := 20 * (a.val : ℝ) + hi) hp
      (by simp [hu]) (by simp [hv]; linarith)
    linarith
  · have := seg_lin_ge (a := 0) (b := 1) (c := 20 * (b.val : ℝ) + (20 - hi)) hp
      (by simp [hu]) (by simp [hv]; linarith)
    linarith
  · have := seg_lin_le (a := 0) (b := 1) (c := 20 * (b.val : ℝ) + (20 - lo)) hp
      (by simp [hu]; linarith) (by simp [hv])
    linarith

private theorem hex_vs_linkA {r : ℕ} {i j : Fin r} {t : Fin 6} {u₂ v₂ : G13Vert r}
    {a : Fin (r - 1)} {j₂ : Fin r} {lo hi : ℝ} {p : ℝ × ℝ}
    (hlo4 : 4 ≤ lo) (hlt : lo < hi) (hhi16 : hi ≤ 16)
    (hu₂ : pos13 u₂ = (20 * (a.val : ℝ) + lo, 20 * (j₂.val : ℝ)))
    (hv₂ : pos13 v₂ = (20 * (a.val : ℝ) + hi, 20 * (j₂.val : ℝ)))
    (hp₁ : p ∈ segment ℝ (pos13 (G13Vert.hx i j t))
      (pos13 (G13Vert.hx i j ⟨(t.val + 1) % 6, Nat.mod_lt _ (by omega)⟩)))
    (hp₂ : p ∈ segment ℝ (pos13 u₂) (pos13 v₂)) :
    ∃ w, (w = G13Vert.hx i j t ∨
        w = G13Vert.hx i j ⟨(t.val + 1) % 6, Nat.mod_lt _ (by omega)⟩) ∧
      (w = u₂ ∨ w = v₂) ∧ p = pos13 w := by
  obtain ⟨hxlo, hxhi, hylo, hyhi, _, _, _, _⟩ := hex13_seg_bounds hp₁
  obtain ⟨hpy, hlo2, hhi2⟩ := linkA_seg_props hlt hu₂ hv₂ hp₂
  have hj : j.val = j₂.val := nat_eq_of_real_diff_lt_one (by linarith) (by linarith)
  have hi_eq : i.val = a.val ∨ i.val = a.val + 1 :=
    nat_eq_or_succ_of_real_bounds (by linarith) (by linarith)
  rcases hi_eq with hia | hia
  · have hpx : p.1 = 20 * (i.val : ℝ) + 4 := by rw [hia] at hxhi ⊢; linarith
    have hp_u2 : p = pos13 u₂ :=
      seg_eq_left_of_lin (a := 1) (b := 0) hp₂ (by simp [hu₂, hv₂]; linarith)
        (by simp [hu₂]; rw [hia] at hpx; linarith)
    rcases hex13_at_extreme hp₁ 1 0 4 0 (by simp [hex13Off] <;> norm_num)
        (fun k hk => by have := hex13Off_x_lt_4 hk; linarith) (by linarith) with
        ⟨_, hpu⟩ | ⟨_, hpv⟩
    · exact ⟨_, Or.inl rfl, Or.inl (pos13_inj (hpu.symm.trans hp_u2)), hpu⟩
    · exact ⟨_, Or.inr rfl, Or.inl (pos13_inj (hpv.symm.trans hp_u2)), hpv⟩
  · have hpx : p.1 = 20 * (i.val : ℝ) - 4 := by rw [hia] at hxlo ⊢; push_cast at hxlo ⊢; linarith
    have hp_v2 : p = pos13 v₂ :=
      seg_eq_right_of_lin (a := 1) (b := 0) hp₂ (by simp [hu₂, hv₂]; linarith)
        (by simp [hv₂]; rw [hia] at hpx; push_cast at hpx; linarith)
    rcases hex13_at_extreme hp₁ (-1) 0 4 3 (by simp [hex13Off] <;> norm_num)
        (fun k hk => by have := hex13Off_neg4_lt_x hk; linarith) (by linarith) with
        ⟨_, hpu⟩ | ⟨_, hpv⟩
    · exact ⟨_, Or.inl rfl, Or.inr (pos13_inj (hpu.symm.trans hp_v2)), hpu⟩
    · exact ⟨_, Or.inr rfl, Or.inr (pos13_inj (hpv.symm.trans hp_v2)), hpv⟩

private theorem hex_vs_linkC {r : ℕ} {i j : Fin r} {t : Fin 6} {u₂ v₂ : G13Vert r}
    {i₂ : Fin r} {b : Fin (r - 1)} {lo hi : ℝ} {p : ℝ × ℝ}
    (hlo4 : 4 ≤ lo) (hlt : lo < hi) (hhi16 : hi ≤ 16)
    (hu₂ : pos13 u₂ = (20 * (i₂.val : ℝ), 20 * (b.val : ℝ) + lo))
    (hv₂ : pos13 v₂ = (20 * (i₂.val : ℝ), 20 * (b.val : ℝ) + hi))
    (hp₁ : p ∈ segment ℝ (pos13 (G13Vert.hx i j t))
      (pos13 (G13Vert.hx i j ⟨(t.val + 1) % 6, Nat.mod_lt _ (by omega)⟩)))
    (hp₂ : p ∈ segment ℝ (pos13 u₂) (pos13 v₂)) :
    ∃ w, (w = G13Vert.hx i j t ∨
        w = G13Vert.hx i j ⟨(t.val + 1) % 6, Nat.mod_lt _ (by omega)⟩) ∧
      (w = u₂ ∨ w = v₂) ∧ p = pos13 w := by
  obtain ⟨hxlo, hxhi, hylo, hyhi, _, _, _, _⟩ := hex13_seg_bounds hp₁
  obtain ⟨hpx, hlo2, hhi2⟩ := linkC_seg_props hlt hu₂ hv₂ hp₂
  have hi_eq : i.val = i₂.val := nat_eq_of_real_diff_lt_one (by linarith) (by linarith)
  have hj_eq : j.val = b.val ∨ j.val = b.val + 1 :=
    nat_eq_or_succ_of_real_bounds (by linarith) (by linarith)
  rcases hj_eq with hjb | hjb
  · have hpy : p.2 = 20 * (j.val : ℝ) + 4 := by rw [hjb] at hyhi ⊢; linarith
    have hp_u2 : p = pos13 u₂ :=
      seg_eq_left_of_lin (a := 0) (b := 1) hp₂ (by simp [hu₂, hv₂]; linarith)
        (by simp [hu₂]; rw [hjb] at hpy; linarith)
    rcases hex13_at_extreme hp₁ 0 1 4 1 (by simp [hex13Off] <;> norm_num)
        (fun k hk => by have := hex13Off_y_lt_4 hk; linarith) (by linarith) with
        ⟨_, hpu⟩ | ⟨_, hpv⟩
    · exact ⟨_, Or.inl rfl, Or.inl (pos13_inj (hpu.symm.trans hp_u2)), hpu⟩
    · exact ⟨_, Or.inr rfl, Or.inl (pos13_inj (hpv.symm.trans hp_u2)), hpv⟩
  · have hpy : p.2 = 20 * (j.val : ℝ) - 4 := by rw [hjb] at hylo ⊢; push_cast at hylo ⊢; linarith
    have hp_v2 : p = pos13 v₂ :=
      seg_eq_right_of_lin (a := 0) (b := 1) hp₂ (by simp [hu₂, hv₂]; linarith)
        (by simp [hv₂]; rw [hjb] at hpy; push_cast at hpy; linarith)
    rcases hex13_at_extreme hp₁ 0 (-1) 4 4 (by simp [hex13Off] <;> norm_num)
        (fun k hk => by have := hex13Off_neg4_lt_y hk; linarith) (by linarith) with
        ⟨_, hpu⟩ | ⟨_, hpv⟩
    · exact ⟨_, Or.inl rfl, Or.inr (pos13_inj (hpu.symm.trans hp_v2)), hpu⟩
    · exact ⟨_, Or.inr rfl, Or.inr (pos13_inj (hpv.symm.trans hp_v2)), hpv⟩

private theorem hex_vs_linkD {r : ℕ} {i j : Fin r} {t : Fin 6} {u₂ v₂ : G13Vert r}
    {a b : Fin (r - 1)} {lo hi : ℝ} {p : ℝ × ℝ}
    (hlo3 : 3 ≤ lo) (hlt : lo < hi) (hhi17 : hi ≤ 17)
    (hu₂ : pos13 u₂ = (20 * (a.val : ℝ) + hi, 20 * (b.val : ℝ) + (20 - hi)))
    (hv₂ : pos13 v₂ = (20 * (a.val : ℝ) + lo, 20 * (b.val : ℝ) + (20 - lo)))
    (hp₁ : p ∈ segment ℝ (pos13 (G13Vert.hx i j t))
      (pos13 (G13Vert.hx i j ⟨(t.val + 1) % 6, Nat.mod_lt _ (by omega)⟩)))
    (hp₂ : p ∈ segment ℝ (pos13 u₂) (pos13 v₂)) :
    ∃ w, (w = G13Vert.hx i j t ∨
        w = G13Vert.hx i j ⟨(t.val + 1) % 6, Nat.mod_lt _ (by omega)⟩) ∧
      (w = u₂ ∨ w = v₂) ∧ p = pos13 w := by
  obtain ⟨hxlo, hxhi, hylo, hyhi, hslo, hshi, hdlo, hdhi⟩ := hex13_seg_bounds hp₁
  obtain ⟨hsum, hxlo2, hxhi2, hylo2, hyhi2⟩ := linkD_seg_props hlt hu₂ hv₂ hp₂
  have hsum_nat : i.val + j.val = a.val + b.val + 1 := by
    refine nat_eq_of_real_diff_lt_one ?_ ?_ <;> push_cast <;> linarith
  have hi_eq : i.val = a.val ∨ i.val = a.val + 1 :=
    nat_eq_or_succ_of_real_bounds (by linarith) (by linarith)
  rcases hi_eq with hia | hia
  · have hjb : j.val = b.val + 1 := by omega
    have hdiff : p.2 - p.1 = 20 * (j.val : ℝ) - 20 * (i.val : ℝ) - 6 := by
      rw [hia, hjb] at hdlo ⊢; push_cast at hdlo ⊢; linarith
    have hp_v2 : p = pos13 v₂ :=
      seg_eq_right_of_lin (a := -1) (b := 1) hp₂ (by simp [hu₂, hv₂]; linarith)
        (by simp [hv₂]; rw [hia, hjb] at hdiff; push_cast at hdiff; linarith)
    rcases hex13_at_extreme hp₁ 1 (-1) 6 5 (by simp [hex13Off] <;> norm_num)
        (fun k hk => by have := hex13Off_neg6_lt_yx hk; linarith) (by linarith) with
        ⟨_, hpu⟩ | ⟨_, hpv⟩
    · exact ⟨_, Or.inl rfl, Or.inr (pos13_inj (hpu.symm.trans hp_v2)), hpu⟩
    · exact ⟨_, Or.inr rfl, Or.inr (pos13_inj (hpv.symm.trans hp_v2)), hpv⟩
  · have hjb : j.val = b.val := by omega
    have hdiff : p.2 - p.1 = 20 * (j.val : ℝ) - 20 * (i.val : ℝ) + 6 := by
      rw [hia, hjb] at hdhi ⊢; push_cast at hdhi ⊢; linarith
    have hp_u2 : p = pos13 u₂ :=
      seg_eq_left_of_lin (a := -1) (b := 1) hp₂ (by simp [hu₂, hv₂]; linarith)
        (by simp [hu₂]; rw [hia, hjb] at hdiff; push_cast at hdiff; linarith)
    rcases hex13_at_extreme hp₁ (-1) 1 6 2 (by simp [hex13Off] <;> norm_num)
        (fun k hk => by have := hex13Off_yx_lt_6 hk; linarith) (by linarith) with
        ⟨_, hpu⟩ | ⟨_, hpv⟩
    · exact ⟨_, Or.inl rfl, Or.inl (pos13_inj (hpu.symm.trans hp_u2)), hpu⟩
    · exact ⟨_, Or.inr rfl, Or.inl (pos13_inj (hpv.symm.trans hp_u2)), hpv⟩

private theorem fam13_disjoint_check {r : ℕ} {u₁ v₁ u₂ v₂ : G13Vert r} {p : ℝ × ℝ}
    (hd₁ : Dir13 u₁ v₁) (hd₂ : Dir13 u₂ v₂) (hne : s(u₁, v₁) ≠ s(u₂, v₂))
    (hp₁ : p ∈ segment ℝ (pos13 u₁) (pos13 v₁))
    (hp₂ : p ∈ segment ℝ (pos13 u₂) (pos13 v₂)) :
    ∃ w, (w = u₁ ∨ w = v₁) ∧ (w = u₂ ∨ w = v₂) ∧ p = pos13 w := by
  have hf₁ := dir13_to_fam hd₁
  have hf₂ := dir13_to_fam hd₂
  cases hf₁ with
  | hex i₁ j₁ t₁ hu₁ hv₁ =>
    subst hu₁; subst hv₁
    cases hf₂ with
    | hex i₂ j₂ t₂ hu₂ hv₂ =>
      subst hu₂; subst hv₂
      obtain ⟨x1l, x1h, y1l, y1h, _, _, _, _⟩ := hex13_seg_bounds hp₁
      obtain ⟨x2l, x2h, y2l, y2h, _, _, _, _⟩ := hex13_seg_bounds hp₂
      have hi : i₁ = i₂ := Fin.ext (nat_eq_of_real_diff_lt_one (by linarith) (by linarith))
      have hj : j₁ = j₂ := Fin.ext (nat_eq_of_real_diff_lt_one (by linarith) (by linarith))
      subst i₂; subst j₂
      have hne_t : t₁ ≠ t₂ := fun h => hne (by subst h; rfl)
      let p0 : ℝ × ℝ := (p.1 - 20 * (i₁.val : ℝ), p.2 - 20 * (j₁.val : ℝ))
      have hp0₁ : p0 ∈ segment ℝ (hex13Off t₁)
          (hex13Off ⟨(t₁.val + 1) % 6, Nat.mod_lt _ (by omega)⟩) := by
        rcases mem_segment_prod_iff.mp hp₁ with ⟨s, hs0, hs1, h1, h2⟩
        simp only [pos13] at h1 h2
        exact mem_segment_prod_iff.mpr
          ⟨s, hs0, hs1, by dsimp only [p0]; rw [h1]; ring, by dsimp only [p0]; rw [h2]; ring⟩
      have hp0₂ : p0 ∈ segment ℝ (hex13Off t₂)
          (hex13Off ⟨(t₂.val + 1) % 6, Nat.mod_lt _ (by omega)⟩) := by
        rcases mem_segment_prod_iff.mp hp₂ with ⟨s, hs0, hs1, h1, h2⟩
        simp only [pos13] at h1 h2
        exact mem_segment_prod_iff.mpr
          ⟨s, hs0, hs1, by dsimp only [p0]; rw [h1]; ring, by dsimp only [p0]; rw [h2]; ring⟩
      rcases (convex_hex_vert_and_seg hex13Off hex13Off_support).2 t₁ t₂ hne_t p0 hp0₁ hp0₂ with
        ⟨k, hk₁, hk₂, hp0_eq⟩
      have hp_k : p = pos13 (G13Vert.hx i₁ j₁ k) := by
        have h1 := congrArg Prod.fst hp0_eq
        have h2 := congrArg Prod.snd hp0_eq
        dsimp only [p0] at h1 h2
        simp only [pos13]
        exact Prod.ext (by linarith) (by linarith)
      refine ⟨G13Vert.hx i₁ j₁ k, ?_, ?_, hp_k⟩
      · rcases hk₁ with rfl | rfl <;> [exact Or.inl rfl; exact Or.inr rfl]
      · rcases hk₂ with rfl | rfl <;> [exact Or.inl rfl; exact Or.inr rfl]
    | linkA a₂ j₂ lo₂ hi₂ hk₂ hu₂ hv₂ =>
      have hbd : 4 ≤ lo₂ ∧ lo₂ < hi₂ ∧ hi₂ ≤ 16 := by
        rcases hk₂ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> norm_num
      exact hex_vs_linkA hbd.1 hbd.2.1 hbd.2.2 hu₂ hv₂ hp₁ hp₂
    | linkC i₂ b₂ lo₂ hi₂ hk₂ hu₂ hv₂ =>
      have hbd : 4 ≤ lo₂ ∧ lo₂ < hi₂ ∧ hi₂ ≤ 16 := by
        rcases hk₂ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> norm_num
      exact hex_vs_linkC hbd.1 hbd.2.1 hbd.2.2 hu₂ hv₂ hp₁ hp₂
    | linkD a₂ b₂ lo₂ hi₂ hk₂ hu₂ hv₂ =>
      have hbd : 3 ≤ lo₂ ∧ lo₂ < hi₂ ∧ hi₂ ≤ 17 := by
        rcases hk₂ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> norm_num
      exact hex_vs_linkD hbd.1 hbd.2.1 hbd.2.2 hu₂ hv₂ hp₁ hp₂
  | linkA a₁ j₁ lo₁ hi₁ hk₁ hu₁ hv₁ =>
    have hbd₁ : 4 ≤ lo₁ ∧ lo₁ < hi₁ ∧ hi₁ ≤ 16 := by
      rcases hk₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> norm_num
    obtain ⟨hpy1, hxlo1, hxhi1⟩ := linkA_seg_props hbd₁.2.1 hu₁ hv₁ hp₁
    cases hf₂ with
    | hex i₂ j₂ t₂ hu₂ hv₂ =>
      subst hu₂; subst hv₂
      rcases hex_vs_linkA hbd₁.1 hbd₁.2.1 hbd₁.2.2 hu₁ hv₁ hp₂ hp₁ with ⟨w, hw2, hw1, hp⟩
      exact ⟨w, hw1, hw2, hp⟩
    | linkA a₂ j₂ lo₂ hi₂ hk₂ hu₂ hv₂ =>
      have hbd₂ : 4 ≤ lo₂ ∧ lo₂ < hi₂ ∧ hi₂ ≤ 16 := by
        rcases hk₂ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> norm_num
      obtain ⟨hpy2, hxlo2, hxhi2⟩ := linkA_seg_props hbd₂.2.1 hu₂ hv₂ hp₂
      have hj : j₁ = j₂ := Fin.ext (nat_eq_of_real_diff_lt_one (by linarith) (by linarith))
      have ha : a₁ = a₂ := Fin.ext (nat_eq_of_real_diff_lt_one (by linarith) (by linarith))
      subst hj; subst ha
      rcases hk₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases hk₂ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact False.elim (hne (by rw [pos13_inj (hu₁.trans hu₂.symm), pos13_inj (hv₁.trans hv₂.symm)]))
      · have hp1 := seg_eq_right_of_lin (a := 1) (b := 0) hp₁ (by simp [hu₁, hv₁] <;> norm_num) (by simp [hv₁]; linarith)
        have hp2 := seg_eq_left_of_lin (a := 1) (b := 0) hp₂ (by simp [hu₂, hv₂] <;> norm_num) (by simp [hu₂]; linarith)
        exact ⟨v₁, Or.inr rfl, Or.inl (pos13_inj (hp1.symm.trans hp2)), hp1⟩
      · linarith
      · have hp1 := seg_eq_left_of_lin (a := 1) (b := 0) hp₁ (by simp [hu₁, hv₁] <;> norm_num) (by simp [hu₁]; linarith)
        have hp2 := seg_eq_right_of_lin (a := 1) (b := 0) hp₂ (by simp [hu₂, hv₂] <;> norm_num) (by simp [hv₂]; linarith)
        exact ⟨u₁, Or.inl rfl, Or.inr (pos13_inj (hp1.symm.trans hp2)), hp1⟩
      · exact False.elim (hne (by rw [pos13_inj (hu₁.trans hu₂.symm), pos13_inj (hv₁.trans hv₂.symm)]))
      · have hp1 := seg_eq_right_of_lin (a := 1) (b := 0) hp₁ (by simp [hu₁, hv₁] <;> norm_num) (by simp [hv₁]; linarith)
        have hp2 := seg_eq_left_of_lin (a := 1) (b := 0) hp₂ (by simp [hu₂, hv₂] <;> norm_num) (by simp [hu₂]; linarith)
        exact ⟨v₁, Or.inr rfl, Or.inl (pos13_inj (hp1.symm.trans hp2)), hp1⟩
      · linarith
      · have hp1 := seg_eq_left_of_lin (a := 1) (b := 0) hp₁ (by simp [hu₁, hv₁] <;> norm_num) (by simp [hu₁]; linarith)
        have hp2 := seg_eq_right_of_lin (a := 1) (b := 0) hp₂ (by simp [hu₂, hv₂] <;> norm_num) (by simp [hv₂]; linarith)
        exact ⟨u₁, Or.inl rfl, Or.inr (pos13_inj (hp1.symm.trans hp2)), hp1⟩
      · exact False.elim (hne (by rw [pos13_inj (hu₁.trans hu₂.symm), pos13_inj (hv₁.trans hv₂.symm)]))
    | linkC i₂ b₂ lo₂ hi₂ hk₂ hu₂ hv₂ =>
      have hbd₂ : 4 ≤ lo₂ ∧ lo₂ < hi₂ ∧ hi₂ ≤ 16 := by
        rcases hk₂ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> norm_num
      obtain ⟨hpx2, _, _⟩ := linkC_seg_props hbd₂.2.1 hu₂ hv₂ hp₂
      exact False.elim (no_mult20_in_3_17 a₁.val i₂.val p.1 (by linarith) (by linarith) hpx2)
    | linkD a₂ b₂ lo₂ hi₂ hk₂ hu₂ hv₂ =>
      have hbd₂ : 3 ≤ lo₂ ∧ lo₂ < hi₂ ∧ hi₂ ≤ 17 := by
        rcases hk₂ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> norm_num
      obtain ⟨_, _, _, hylo2, hyhi2⟩ := linkD_seg_props hbd₂.2.1 hu₂ hv₂ hp₂
      exact False.elim (no_mult20_in_3_17 b₂.val j₁.val p.2 (by linarith) (by linarith) hpy1)
  | linkC i₁ b₁ lo₁ hi₁ hk₁ hu₁ hv₁ =>
    have hbd₁ : 4 ≤ lo₁ ∧ lo₁ < hi₁ ∧ hi₁ ≤ 16 := by
      rcases hk₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> norm_num
    obtain ⟨hpx1, hylo1, hyhi1⟩ := linkC_seg_props hbd₁.2.1 hu₁ hv₁ hp₁
    cases hf₂ with
    | hex i₂ j₂ t₂ hu₂ hv₂ =>
      subst hu₂; subst hv₂
      rcases hex_vs_linkC hbd₁.1 hbd₁.2.1 hbd₁.2.2 hu₁ hv₁ hp₂ hp₁ with ⟨w, hw2, hw1, hp⟩
      exact ⟨w, hw1, hw2, hp⟩
    | linkA a₂ j₂ lo₂ hi₂ hk₂ hu₂ hv₂ =>
      have hbd₂ : 4 ≤ lo₂ ∧ lo₂ < hi₂ ∧ hi₂ ≤ 16 := by
        rcases hk₂ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> norm_num
      obtain ⟨_, hxlo2, hxhi2⟩ := linkA_seg_props hbd₂.2.1 hu₂ hv₂ hp₂
      exact False.elim (no_mult20_in_3_17 a₂.val i₁.val p.1 (by linarith) (by linarith) hpx1)
    | linkC i₂ b₂ lo₂ hi₂ hk₂ hu₂ hv₂ =>
      have hbd₂ : 4 ≤ lo₂ ∧ lo₂ < hi₂ ∧ hi₂ ≤ 16 := by
        rcases hk₂ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> norm_num
      obtain ⟨hpx2, hylo2, hyhi2⟩ := linkC_seg_props hbd₂.2.1 hu₂ hv₂ hp₂
      have hi : i₁ = i₂ := Fin.ext (nat_eq_of_real_diff_lt_one (by linarith) (by linarith))
      have hb : b₁ = b₂ := Fin.ext (nat_eq_of_real_diff_lt_one (by linarith) (by linarith))
      subst hi; subst hb
      rcases hk₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hk₂ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact False.elim (hne (by rw [pos13_inj (hu₁.trans hu₂.symm), pos13_inj (hv₁.trans hv₂.symm)]))
      · have hp1 := seg_eq_right_of_lin (a := 0) (b := 1) hp₁ (by simp [hu₁, hv₁] <;> norm_num) (by simp [hv₁]; linarith)
        have hp2 := seg_eq_left_of_lin (a := 0) (b := 1) hp₂ (by simp [hu₂, hv₂] <;> norm_num) (by simp [hu₂]; linarith)
        exact ⟨v₁, Or.inr rfl, Or.inl (pos13_inj (hp1.symm.trans hp2)), hp1⟩
      · have hp1 := seg_eq_left_of_lin (a := 0) (b := 1) hp₁ (by simp [hu₁, hv₁] <;> norm_num) (by simp [hu₁]; linarith)
        have hp2 := seg_eq_right_of_lin (a := 0) (b := 1) hp₂ (by simp [hu₂, hv₂] <;> norm_num) (by simp [hv₂]; linarith)
        exact ⟨u₁, Or.inl rfl, Or.inr (pos13_inj (hp1.symm.trans hp2)), hp1⟩
      · exact False.elim (hne (by rw [pos13_inj (hu₁.trans hu₂.symm), pos13_inj (hv₁.trans hv₂.symm)]))
    | linkD a₂ b₂ lo₂ hi₂ hk₂ hu₂ hv₂ =>
      have hbd₂ : 3 ≤ lo₂ ∧ lo₂ < hi₂ ∧ hi₂ ≤ 17 := by
        rcases hk₂ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> norm_num
      obtain ⟨_, hxlo2, hxhi2, _, _⟩ := linkD_seg_props hbd₂.2.1 hu₂ hv₂ hp₂
      exact False.elim (no_mult20_in_3_17 a₂.val i₁.val p.1 (by linarith) (by linarith) hpx1)
  | linkD a₁ b₁ lo₁ hi₁ hk₁ hu₁ hv₁ =>
    have hbd₁ : 3 ≤ lo₁ ∧ lo₁ < hi₁ ∧ hi₁ ≤ 17 := by
      rcases hk₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> norm_num
    obtain ⟨hsum1, hxlo1, hxhi1, hylo1, hyhi1⟩ := linkD_seg_props hbd₁.2.1 hu₁ hv₁ hp₁
    cases hf₂ with
    | hex i₂ j₂ t₂ hu₂ hv₂ =>
      subst hu₂; subst hv₂
      rcases hex_vs_linkD hbd₁.1 hbd₁.2.1 hbd₁.2.2 hu₁ hv₁ hp₂ hp₁ with ⟨w, hw2, hw1, hp⟩
      exact ⟨w, hw1, hw2, hp⟩
    | linkA a₂ j₂ lo₂ hi₂ hk₂ hu₂ hv₂ =>
      have hbd₂ : 4 ≤ lo₂ ∧ lo₂ < hi₂ ∧ hi₂ ≤ 16 := by
        rcases hk₂ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> norm_num
      obtain ⟨hpy2, _, _⟩ := linkA_seg_props hbd₂.2.1 hu₂ hv₂ hp₂
      exact False.elim (no_mult20_in_3_17 b₁.val j₂.val p.2 (by linarith) (by linarith) hpy2)
    | linkC i₂ b₂ lo₂ hi₂ hk₂ hu₂ hv₂ =>
      have hbd₂ : 4 ≤ lo₂ ∧ lo₂ < hi₂ ∧ hi₂ ≤ 16 := by
        rcases hk₂ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> norm_num
      obtain ⟨hpx2, _, _⟩ := linkC_seg_props hbd₂.2.1 hu₂ hv₂ hp₂
      exact False.elim (no_mult20_in_3_17 a₁.val i₂.val p.1 (by linarith) (by linarith) hpx2)
    | linkD a₂ b₂ lo₂ hi₂ hk₂ hu₂ hv₂ =>
      have hbd₂ : 3 ≤ lo₂ ∧ lo₂ < hi₂ ∧ hi₂ ≤ 17 := by
        rcases hk₂ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> norm_num
      obtain ⟨hsum2, hxlo2, hxhi2, hylo2, hyhi2⟩ := linkD_seg_props hbd₂.2.1 hu₂ hv₂ hp₂
      have ha : a₁ = a₂ := Fin.ext (nat_eq_of_real_diff_lt_one (by linarith) (by linarith))
      have hb : b₁ = b₂ := Fin.ext (nat_eq_of_real_diff_lt_one (by linarith) (by linarith))
      subst ha; subst hb
      rcases hk₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hk₂ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact False.elim (hne (by rw [pos13_inj (hu₁.trans hu₂.symm), pos13_inj (hv₁.trans hv₂.symm)]))
      · have hp1 := seg_eq_right_of_lin (a := 1) (b := 0) hp₁ (by simp [hu₁, hv₁] <;> norm_num) (by simp [hv₁]; linarith)
        have hp2 := seg_eq_left_of_lin (a := 1) (b := 0) hp₂ (by simp [hu₂, hv₂] <;> norm_num) (by simp [hu₂]; linarith)
        exact ⟨v₁, Or.inr rfl, Or.inl (pos13_inj (hp1.symm.trans hp2)), hp1⟩
      · have hp1 := seg_eq_left_of_lin (a := 1) (b := 0) hp₁ (by simp [hu₁, hv₁] <;> norm_num) (by simp [hu₁]; linarith)
        have hp2 := seg_eq_right_of_lin (a := 1) (b := 0) hp₂ (by simp [hu₂, hv₂] <;> norm_num) (by simp [hv₂]; linarith)
        exact ⟨u₁, Or.inl rfl, Or.inr (pos13_inj (hp1.symm.trans hp2)), hp1⟩
      · exact False.elim (hne (by rw [pos13_inj (hu₁.trans hu₂.symm), pos13_inj (hv₁.trans hv₂.symm)]))

private theorem g13_vert_on_edge {r : ℕ} {u v w : G13Vert r} (hd : Dir13 u v)
    (hp : pos13 w ∈ segment ℝ (pos13 u) (pos13 v)) : w = u ∨ w = v := by
  have hf := dir13_to_fam hd
  cases hf with
  | hex i j t hu hv =>
    subst hu; subst hv
    obtain ⟨hxlo, hxhi, hylo, hyhi, _, _, _, _⟩ := hex13_seg_bounds hp
    cases w with
    | hx iw jw tw =>
      have hbw := hex13Off_bounds tw
      simp only [pos13] at hxlo hxhi hylo hyhi
      have hi : iw = i := Fin.ext (nat_eq_of_real_diff_lt_one (by linarith) (by linarith))
      have hj : jw = j := Fin.ext (nat_eq_of_real_diff_lt_one (by linarith) (by linarith))
      subst iw; subst jw
      have hmem : hex13Off tw ∈
          segment ℝ (hex13Off t) (hex13Off ⟨(t.val + 1) % 6, Nat.mod_lt _ (by omega)⟩) := by
        rcases mem_segment_prod_iff.mp hp with ⟨s, hs0, hs1, h1, h2⟩
        simp only [pos13] at h1 h2
        refine mem_segment_prod_iff.mpr ⟨s, hs0, hs1, ?_, ?_⟩
        · have h1' : 20 * (i.val : ℝ) + (hex13Off tw).1 =
              20 * (i.val : ℝ) + ((1 - s) * (hex13Off t).1 +
                s * (hex13Off ⟨(t.val + 1) % 6, Nat.mod_lt _ (by omega)⟩).1) := by
            rw [h1]; ring
          linarith
        · have h2' : 20 * (j.val : ℝ) + (hex13Off tw).2 =
              20 * (j.val : ℝ) + ((1 - s) * (hex13Off t).2 +
                s * (hex13Off ⟨(t.val + 1) % 6, Nat.mod_lt _ (by omega)⟩).2) := by
            rw [h2]; ring
          linarith
      rcases (convex_hex_vert_and_seg hex13Off hex13Off_support).1 t tw hmem with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
    | la aw jw ew =>
      simp only [pos13] at hxlo hxhi
      have hbd : 20 * (aw.val : ℝ) + 8 ≤ 20 * (i.val : ℝ) + 4 ∧
          20 * (i.val : ℝ) - 4 ≤ 20 * (aw.val : ℝ) + 12 := by
        split_ifs at hxlo hxhi <;> constructor <;> linarith
      have hlt1 : aw.val < i.val := by rw [← Nat.cast_lt (α := ℝ)]; linarith
      have hlt2 : i.val < aw.val + 1 := by rw [← Nat.cast_lt (α := ℝ)]; push_cast; linarith
      omega
    | lc iw bw =>
      simp only [pos13] at hylo hyhi
      have hlt1 : bw.val < j.val := by rw [← Nat.cast_lt (α := ℝ)]; linarith
      have hlt2 : j.val < bw.val + 1 := by rw [← Nat.cast_lt (α := ℝ)]; push_cast; linarith
      omega
    | ld aw bw =>
      simp only [pos13] at hxlo hxhi
      have hlt1 : aw.val < i.val := by rw [← Nat.cast_lt (α := ℝ)]; linarith
      have hlt2 : i.val < aw.val + 1 := by rw [← Nat.cast_lt (α := ℝ)]; push_cast; linarith
      omega
  | linkA a j lo hi hk hu hv =>
    have hbd : 4 ≤ lo ∧ lo < hi ∧ hi ≤ 16 := by
      rcases hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> norm_num
    obtain ⟨hpy, hxlo, hxhi⟩ := linkA_seg_props hbd.2.1 hu hv hp
    cases w with
    | hx iw jw tw =>
      have hbw := hex13Off_bounds tw
      simp only [pos13] at hpy hxlo hxhi
      have hj : jw.val = j.val := nat_eq_of_real_diff_lt_one (by linarith) (by linarith)
      have hi_eq : iw.val = a.val ∨ iw.val = a.val + 1 :=
        nat_eq_or_succ_of_real_bounds (by linarith) (by linarith)
      rcases hi_eq with hia | hia
      · have hp_u : pos13 (G13Vert.hx iw jw tw) = pos13 u :=
          seg_eq_left_of_lin (a := 1) (b := 0) hp (by simp [hu, hv]; linarith)
            (by rw [hu]; simp only [pos13]; rw [hia] at hxlo ⊢; linarith)
        exact Or.inl (pos13_inj hp_u)
      · have hp_v : pos13 (G13Vert.hx iw jw tw) = pos13 v :=
          seg_eq_right_of_lin (a := 1) (b := 0) hp (by simp [hu, hv]; linarith)
            (by rw [hv]; simp only [pos13]; rw [hia] at hxhi ⊢; push_cast at hxhi ⊢; linarith)
        exact Or.inr (pos13_inj hp_v)
    | la aw jw ew =>
      simp only [pos13] at hpy hxlo hxhi
      have hj : jw = j := Fin.ext (nat_eq_of_real_diff_lt_one (by linarith) (by linarith))
      have ha : aw = a := Fin.ext (nat_eq_of_real_diff_lt_one
        (by split_ifs at hxlo hxhi <;> linarith) (by split_ifs at hxlo hxhi <;> linarith))
      subst hj; subst ha
      fin_cases ew <;> rcases hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inr (pos13_inj (by rw [hv]; simp [pos13]))
      · exact Or.inl (pos13_inj (by rw [hu]; simp [pos13]))
      · simp at hxlo <;> linarith
      · simp at hxhi <;> linarith
      · exact Or.inr (pos13_inj (by rw [hv]; simp [pos13]))
      · exact Or.inl (pos13_inj (by rw [hu]; simp [pos13]))
    | lc iw bw =>
      simp only [pos13] at hpy
      exact False.elim (no_mult20_in_3_17 bw.val j.val (20 * (j.val : ℝ))
        (by linarith) (by linarith) rfl)
    | ld aw bw =>
      simp only [pos13] at hpy
      exact False.elim (no_mult20_in_3_17 bw.val j.val (20 * (j.val : ℝ))
        (by linarith) (by linarith) rfl)
  | linkC i b lo hi hk hu hv =>
    have hbd : 4 ≤ lo ∧ lo < hi ∧ hi ≤ 16 := by
      rcases hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> norm_num
    obtain ⟨hpx, hylo, hyhi⟩ := linkC_seg_props hbd.2.1 hu hv hp
    cases w with
    | hx iw jw tw =>
      have hbw := hex13Off_bounds tw
      simp only [pos13] at hpx hylo hyhi
      have hi : iw.val = i.val := nat_eq_of_real_diff_lt_one (by linarith) (by linarith)
      have hj_eq : jw.val = b.val ∨ jw.val = b.val + 1 :=
        nat_eq_or_succ_of_real_bounds (by linarith) (by linarith)
      rcases hj_eq with hjb | hjb
      · have hp_u : pos13 (G13Vert.hx iw jw tw) = pos13 u :=
          seg_eq_left_of_lin (a := 0) (b := 1) hp (by simp [hu, hv]; linarith)
            (by rw [hu]; simp only [pos13]; rw [hjb] at hylo ⊢; linarith)
        exact Or.inl (pos13_inj hp_u)
      · have hp_v : pos13 (G13Vert.hx iw jw tw) = pos13 v :=
          seg_eq_right_of_lin (a := 0) (b := 1) hp (by simp [hu, hv]; linarith)
            (by rw [hv]; simp only [pos13]; rw [hjb] at hyhi ⊢; push_cast at hyhi ⊢; linarith)
        exact Or.inr (pos13_inj hp_v)
    | la aw jw ew =>
      simp only [pos13] at hpx
      have hbd2 : 20 * (aw.val : ℝ) + 3 ≤ 20 * (i.val : ℝ) ∧
          20 * (i.val : ℝ) ≤ 20 * (aw.val : ℝ) + 17 := by
        split_ifs at hpx <;> constructor <;> linarith
      exact False.elim (no_mult20_in_3_17 aw.val i.val (20 * (i.val : ℝ)) hbd2.1 hbd2.2 rfl)
    | lc iw bw =>
      simp only [pos13] at hpx hylo hyhi
      have hi : iw = i := Fin.ext (nat_eq_of_real_diff_lt_one (by linarith) (by linarith))
      have hb : bw = b := Fin.ext (nat_eq_of_real_diff_lt_one (by linarith) (by linarith))
      subst hi; subst hb
      rcases hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inr (pos13_inj (by rw [hv]; simp [pos13]))
      · exact Or.inl (pos13_inj (by rw [hu]; simp [pos13]))
    | ld aw bw =>
      simp only [pos13] at hpx
      exact False.elim (no_mult20_in_3_17 aw.val i.val (20 * (i.val : ℝ))
        (by linarith) (by linarith) rfl)
  | linkD a b lo hi hk hu hv =>
    have hbd : 3 ≤ lo ∧ lo < hi ∧ hi ≤ 17 := by
      rcases hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> norm_num
    obtain ⟨hsum, hxlo, hxhi, hylo, hyhi⟩ := linkD_seg_props hbd.2.1 hu hv hp
    cases w with
    | hx iw jw tw =>
      have hbw := hex13Off_bounds tw
      simp only [pos13] at hsum hxlo hxhi hylo hyhi
      have hsum_nat : iw.val + jw.val = a.val + b.val + 1 := by
        refine nat_eq_of_real_diff_lt_one ?_ ?_ <;> push_cast <;> linarith
      have hi_eq : iw.val = a.val ∨ iw.val = a.val + 1 :=
        nat_eq_or_succ_of_real_bounds (by linarith) (by linarith)
      rcases hi_eq with hia | hia
      · have hjb : jw.val = b.val + 1 := by omega
        have hp_v : pos13 (G13Vert.hx iw jw tw) = pos13 v :=
          seg_eq_right_of_lin (a := -1) (b := 1) hp (by simp [hu, hv]; linarith)
            (by
              rw [hv]; simp only [pos13]
              rw [hia] at hsum hxlo ⊢; rw [hjb] at hsum ⊢
              push_cast at hsum ⊢; linarith)
        exact Or.inr (pos13_inj hp_v)
      · have hjb : jw.val = b.val := by omega
        have hp_u : pos13 (G13Vert.hx iw jw tw) = pos13 u :=
          seg_eq_left_of_lin (a := -1) (b := 1) hp (by simp [hu, hv]; linarith)
            (by
              rw [hu]; simp only [pos13]
              rw [hia] at hsum hxhi ⊢; rw [hjb] at hsum ⊢
              push_cast at hsum hxhi ⊢; linarith)
        exact Or.inl (pos13_inj hp_u)
    | la aw jw ew =>
      simp only [pos13] at hylo hyhi
      exact False.elim (no_mult20_in_3_17 b.val jw.val (20 * (jw.val : ℝ))
        (by linarith) (by linarith) rfl)
    | lc iw bw =>
      simp only [pos13] at hxlo hxhi
      exact False.elim (no_mult20_in_3_17 a.val iw.val (20 * (iw.val : ℝ))
        (by linarith) (by linarith) rfl)
    | ld aw bw =>
      simp only [pos13] at hxlo hxhi hylo hyhi
      have ha : aw = a := Fin.ext (nat_eq_of_real_diff_lt_one (by linarith) (by linarith))
      have hb : bw = b := Fin.ext (nat_eq_of_real_diff_lt_one (by linarith) (by linarith))
      subst ha; subst hb
      rcases hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inr (pos13_inj (by rw [hv]; apply Prod.ext <;> simp [pos13] <;> norm_num))
      · exact Or.inl (pos13_inj (by rw [hu]; apply Prod.ext <;> simp [pos13] <;> norm_num))

private theorem g13_isPlaneDrawing (r : ℕ) : IsPlaneDrawing (G13 r) (pos13 (r := r)) :=
  isPlaneDrawing_of_dir Dir13 (fun _ _ h => adj_to_dir13 h) pos13_inj
    (fun _ _ _ hd hp => g13_vert_on_edge hd hp)
    (fun _ _ _ _ hd₁ hd₂ hne _ hp₁ hp₂ => fam13_disjoint_check hd₁ hd₂ hne hp₁ hp₂)

end PlanarG13

/-- **Theorem `thm:families` (ii), planarity clause.** For every `r : ℕ`, the graph `G₁₃(r)` admits
a crossing-free straight-line plane drawing in `ℝ × ℝ`. -/
theorem G13_isStraightLinePlanar (r : ℕ) : IsStraightLinePlanar (G13 r) :=
  ⟨PlanarG13.pos13, PlanarG13.g13_isPlaneDrawing r⟩

/-! ### Sanity witnesses: `K₄` is planar, square `K₄` crosses, and `K₅` is non-planar -/

/-- A crossing-free straight-line plane drawing of `K₄` with vertex `3` inside triangle `0-1-2`. -/
def k4PlanarPos (i : Fin 4) : ℝ × ℝ :=
  match i.val with
  | 0 => (0, 0)
  | 1 => (4, 0)
  | 2 => (0, 4)
  | _ => (1, 1)

/-- A non-plane drawing of `K₄` on the unit square whose diagonals `0-2` and `1-3` cross. -/
def k4SquarePos (i : Fin 4) : ℝ × ℝ :=
  match i.val with
  | 0 => (0, 0)
  | 1 => (1, 0)
  | 2 => (1, 1)
  | _ => (0, 1)

/-- Affirmative witness: `k4PlanarPos` is a crossing-free straight-line plane drawing of `K₄`. -/
theorem k4_isPlaneDrawing : IsPlaneDrawing (⊤ : SimpleGraph (Fin 4)) k4PlanarPos := by
  refine isPlaneDrawing_of_dir (fun u v : Fin 4 => u.val < v.val)
    (fun u v huv => by
      rw [SimpleGraph.top_adj] at huv
      exact Nat.lt_or_gt_of_ne (fun h => huv (Fin.ext h)))
    (fun i j h => by
      fin_cases i <;> fin_cases j <;> simp [k4PlanarPos] at h <;> rfl)
    (fun u v w huv hp => by
      rcases mem_segment_prod_iff.mp hp with ⟨t, ht0, ht1, h1, h2⟩
      fin_cases u <;> fin_cases v <;> fin_cases w <;>
        simp [k4PlanarPos] at huv h1 h2 ⊢ <;>
        first | exact Or.inl rfl | linarith)
    (fun u₁ v₁ u₂ v₂ h₁ h₂ hne p hp₁ hp₂ => by
      rcases mem_segment_prod_iff.mp hp₁ with ⟨t₁, ht10, ht11, h1x, h1y⟩
      rcases mem_segment_prod_iff.mp hp₂ with ⟨t₂, ht20, ht21, h2x, h2y⟩
      fin_cases u₁ <;> fin_cases v₁ <;> fin_cases u₂ <;> fin_cases v₂ <;>
        simp [k4PlanarPos] at h₁ h₂ h1x h1y h2x h2y <;>
        first
        | omega
        | exact absurd rfl hne
        | linarith
        | (refine ⟨0, ?_, ?_, Prod.ext (by simp [k4PlanarPos]; linarith)
              (by simp [k4PlanarPos]; linarith)⟩ <;> exact Or.inl rfl)
        | (refine ⟨1, ?_, ?_, Prod.ext (by simp [k4PlanarPos]; linarith)
              (by simp [k4PlanarPos]; linarith)⟩ <;> first | exact Or.inl rfl | exact Or.inr rfl)
        | (refine ⟨2, ?_, ?_, Prod.ext (by simp [k4PlanarPos]; linarith)
              (by simp [k4PlanarPos]; linarith)⟩ <;> first | exact Or.inl rfl | exact Or.inr rfl)
        | (refine ⟨3, ?_, ?_, Prod.ext (by simp [k4PlanarPos]; linarith)
              (by simp [k4PlanarPos]; linarith)⟩ <;> exact Or.inr rfl))

/-- Affirmative witness: `K₄` is straight-line planar. -/
theorem k4_isStraightLinePlanar : IsStraightLinePlanar (⊤ : SimpleGraph (Fin 4)) :=
  ⟨k4PlanarPos, k4_isPlaneDrawing⟩

/-- Negative witness: the unit-square drawing of `K₄` is not a plane drawing (diagonals cross at
`(1/2, 1/2)`). -/
theorem not_k4_square_isPlaneDrawing :
    ¬ IsPlaneDrawing (⊤ : SimpleGraph (Fin 4)) k4SquarePos := by
  intro ⟨_, _, hseg⟩
  have h1 : (⊤ : SimpleGraph (Fin 4)).Adj 0 2 := (SimpleGraph.top_adj _ _).mpr (by decide)
  have h2 : (⊤ : SimpleGraph (Fin 4)).Adj 1 3 := (SimpleGraph.top_adj _ _).mpr (by decide)
  have hne : s((0 : Fin 4), 2) ≠ s(1, 3) := by rw [ne_eq, Sym2.eq_iff]; decide
  have hp1 : ((1 / 2 : ℝ), (1 / 2 : ℝ)) ∈ segment ℝ (k4SquarePos 0) (k4SquarePos 2) :=
    mem_segment_prod_iff.mpr ⟨1 / 2, by norm_num, by norm_num,
      by simp [k4SquarePos], by simp [k4SquarePos]⟩
  have hp2 : ((1 / 2 : ℝ), (1 / 2 : ℝ)) ∈ segment ℝ (k4SquarePos 1) (k4SquarePos 3) :=
    mem_segment_prod_iff.mpr ⟨1 / 2, by norm_num, by norm_num,
      by simp [k4SquarePos]; norm_num, by simp [k4SquarePos]⟩
  rcases hseg 0 2 1 3 h1 h2 hne _ hp1 hp2 with ⟨w, hw1, hw2, -⟩
  fin_cases w <;> simp at hw1 hw2

namespace K5NonPlanar

private def orient (a b c : ℝ × ℝ) : ℝ :=
  (b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1)

private theorem orient_sum (a b c d : ℝ × ℝ) :
    orient b c d + orient c a d + orient a b d = orient a b c := by
  unfold orient; ring

private theorem orient_bary_fst (a b c d : ℝ × ℝ) :
    orient b c d * a.1 + orient c a d * b.1 + orient a b d * c.1 = orient a b c * d.1 := by
  unfold orient; ring

private theorem orient_bary_snd (a b c d : ℝ × ℝ) :
    orient b c d * a.2 + orient c a d * b.2 + orient a b d * c.2 = orient a b c * d.2 := by
  unfold orient; ring

private theorem orient_affine_comb (a b c d p q : ℝ × ℝ) :
    orient a b c * orient p q d =
      orient b c d * orient p q a + orient c a d * orient p q b + orient a b d * orient p q c := by
  unfold orient; ring

private theorem seg_of_pos_combo {a b c d : ℝ × ℝ} {u v w z : ℝ}
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w) (hz : 0 ≤ z) (hpos : 0 < u + v)
    (hsum : u + v = w + z)
    (hx : u * a.1 + v * b.1 = w * c.1 + z * d.1)
    (hy : u * a.2 + v * b.2 = w * c.2 + z * d.2) :
    ∃ p : ℝ × ℝ, p ∈ segment ℝ a b ∧ p ∈ segment ℝ c d := by
  have hS : u + v ≠ 0 := ne_of_gt hpos
  let p : ℝ × ℝ := ((u * a.1 + v * b.1) / (u + v), (u * a.2 + v * b.2) / (u + v))
  refine ⟨p, mem_segment_prod_iff.mpr ⟨v / (u + v), div_nonneg hv hpos.le,
      (div_le_one hpos).mpr (by linarith), ?_, ?_⟩,
    mem_segment_prod_iff.mpr ⟨z / (u + v), div_nonneg hz hpos.le,
      (div_le_one hpos).mpr (by linarith), ?_, ?_⟩⟩
  · dsimp only [p]
    apply mul_right_cancel₀ hS
    rw [div_mul_cancel₀ _ hS]
    have h1 : ((1 - v / (u + v)) * a.1 + v / (u + v) * b.1) * (u + v) =
        (u + v) * a.1 + (v / (u + v) * (u + v)) * (b.1 - a.1) := by ring
    rw [h1, div_mul_cancel₀ _ hS]; ring
  · dsimp only [p]
    apply mul_right_cancel₀ hS
    rw [div_mul_cancel₀ _ hS]
    have h2 : ((1 - v / (u + v)) * a.2 + v / (u + v) * b.2) * (u + v) =
        (u + v) * a.2 + (v / (u + v) * (u + v)) * (b.2 - a.2) := by ring
    rw [h2, div_mul_cancel₀ _ hS]; ring
  · dsimp only [p]
    rw [hx]
    apply mul_right_cancel₀ hS
    rw [div_mul_cancel₀ _ hS]
    have h1 : ((1 - z / (u + v)) * c.1 + z / (u + v) * d.1) * (u + v) =
        (u + v) * c.1 + (z / (u + v) * (u + v)) * (d.1 - c.1) := by ring
    rw [h1, div_mul_cancel₀ _ hS, hsum]; ring
  · dsimp only [p]
    rw [hy]
    apply mul_right_cancel₀ hS
    rw [div_mul_cancel₀ _ hS]
    have h2 : ((1 - z / (u + v)) * c.2 + z / (u + v) * d.2) * (u + v) =
        (u + v) * c.2 + (z / (u + v) * (u + v)) * (d.2 - c.2) := by ring
    rw [h2, div_mul_cancel₀ _ hS, hsum]; ring

private theorem ratio_trans {a b c d e f : ℝ} (hb : 0 < b) (hd : 0 < d) (hf : 0 < f)
    (h1 : a * d ≤ b * c) (h2 : c * f ≤ d * e) : a * f ≤ b * e := by
  have hm1 : d * (a * f) ≤ b * (c * f) := by
    calc d * (a * f) = (a * d) * f := by ring
      _ ≤ (b * c) * f := mul_le_mul_of_nonneg_right h1 hf.le
      _ = b * (c * f) := by ring
  have hm2 : b * (c * f) ≤ d * (b * e) := by
    calc b * (c * f) ≤ b * (d * e) := mul_le_mul_of_nonneg_left h2 hb.le
      _ = d * (b * e) := by ring
  exact le_of_mul_le_mul_left (hm1.trans hm2) hd

private theorem k5_no_collinear {pos : Fin 5 → ℝ × ℝ}
    (hdraw : IsPlaneDrawing (⊤ : SimpleGraph (Fin 5)) pos)
    {i j k : Fin 5} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    orient (pos i) (pos j) (pos k) ≠ 0 := by
  intro hor
  rcases hdraw with ⟨hinj, hvert, _⟩
  have hpne : pos i ≠ pos j := fun h => hij (hinj h)
  have hcoord : (pos j).1 - (pos i).1 ≠ 0 ∨ (pos j).2 - (pos i).2 ≠ 0 := by
    by_contra h; push Not at h
    exact hpne (Prod.ext (by linarith) (by linarith))
  have hex : ∃ t : ℝ,
      (pos k).1 = (1 - t) * (pos i).1 + t * (pos j).1 ∧
      (pos k).2 = (1 - t) * (pos i).2 + t * (pos j).2 := by
    rcases hcoord with hx | hy
    · refine ⟨((pos k).1 - (pos i).1) / ((pos j).1 - (pos i).1), ?_, ?_⟩
      · apply mul_right_cancel₀ hx
        have h1 : ((1 - ((pos k).1 - (pos i).1) / ((pos j).1 - (pos i).1)) * (pos i).1 +
            ((pos k).1 - (pos i).1) / ((pos j).1 - (pos i).1) * (pos j).1) *
            ((pos j).1 - (pos i).1) =
            ((pos j).1 - (pos i).1) * (pos i).1 +
            (((pos k).1 - (pos i).1) / ((pos j).1 - (pos i).1) * ((pos j).1 - (pos i).1)) *
              ((pos j).1 - (pos i).1) := by ring
        rw [h1, div_mul_cancel₀ _ hx]; ring
      · apply mul_right_cancel₀ hx
        have h2 : ((1 - ((pos k).1 - (pos i).1) / ((pos j).1 - (pos i).1)) * (pos i).2 +
            ((pos k).1 - (pos i).1) / ((pos j).1 - (pos i).1) * (pos j).2) *
            ((pos j).1 - (pos i).1) =
            ((pos j).1 - (pos i).1) * (pos i).2 +
            (((pos k).1 - (pos i).1) / ((pos j).1 - (pos i).1) * ((pos j).1 - (pos i).1)) *
              ((pos j).2 - (pos i).2) := by ring
        rw [h2, div_mul_cancel₀ _ hx]
        have hdiff : (pos k).2 * ((pos j).1 - (pos i).1) -
            (((pos j).1 - (pos i).1) * (pos i).2 +
              ((pos k).1 - (pos i).1) * ((pos j).2 - (pos i).2)) =
            orient (pos i) (pos j) (pos k) := by unfold orient; ring
        linarith
    · refine ⟨((pos k).2 - (pos i).2) / ((pos j).2 - (pos i).2), ?_, ?_⟩
      · apply mul_right_cancel₀ hy
        have h1 : ((1 - ((pos k).2 - (pos i).2) / ((pos j).2 - (pos i).2)) * (pos i).1 +
            ((pos k).2 - (pos i).2) / ((pos j).2 - (pos i).2) * (pos j).1) *
            ((pos j).2 - (pos i).2) =
            ((pos j).2 - (pos i).2) * (pos i).1 +
            (((pos k).2 - (pos i).2) / ((pos j).2 - (pos i).2) * ((pos j).2 - (pos i).2)) *
              ((pos j).1 - (pos i).1) := by ring
        rw [h1, div_mul_cancel₀ _ hy]
        have hdiff : (pos k).1 * ((pos j).2 - (pos i).2) -
            (((pos j).2 - (pos i).2) * (pos i).1 +
              ((pos k).2 - (pos i).2) * ((pos j).1 - (pos i).1)) =
            -orient (pos i) (pos j) (pos k) := by unfold orient; ring
        linarith
      · apply mul_right_cancel₀ hy
        have h2 : ((1 - ((pos k).2 - (pos i).2) / ((pos j).2 - (pos i).2)) * (pos i).2 +
            ((pos k).2 - (pos i).2) / ((pos j).2 - (pos i).2) * (pos j).2) *
            ((pos j).2 - (pos i).2) =
            ((pos j).2 - (pos i).2) * (pos i).2 +
            (((pos k).2 - (pos i).2) / ((pos j).2 - (pos i).2) * ((pos j).2 - (pos i).2)) *
              ((pos j).2 - (pos i).2) := by ring
        rw [h2, div_mul_cancel₀ _ hy]; ring
  rcases hex with ⟨t, hx, hy⟩
  by_cases ht0 : 0 ≤ t
  · by_cases ht1 : t ≤ 1
    · have hk := hvert i j k ((SimpleGraph.top_adj _ _).mpr hij)
        (mem_segment_prod_iff.mpr ⟨t, ht0, ht1, hx, hy⟩)
      rcases hk with rfl | rfl <;> contradiction
    · have htpos : 0 < t := by linarith
      have htne : t ≠ 0 := ne_of_gt htpos
      have hj := hvert i k j ((SimpleGraph.top_adj _ _).mpr hik)
        (mem_segment_prod_iff.mpr ⟨1 / t, div_nonneg (by norm_num) htpos.le,
          (div_le_one htpos).mpr (by linarith),
          by
            rw [hx]; apply mul_right_cancel₀ htne
            have h1 : ((1 - 1 / t) * (pos i).1 +
                1 / t * ((1 - t) * (pos i).1 + t * (pos j).1)) * t =
                t * (pos i).1 + (1 / t * t) *
                  (((1 - t) * (pos i).1 + t * (pos j).1) - (pos i).1) := by ring
            rw [h1, div_mul_cancel₀ _ htne]; ring,
          by
            rw [hy]; apply mul_right_cancel₀ htne
            have h2 : ((1 - 1 / t) * (pos i).2 +
                1 / t * ((1 - t) * (pos i).2 + t * (pos j).2)) * t =
                t * (pos i).2 + (1 / t * t) *
                  (((1 - t) * (pos i).2 + t * (pos j).2) - (pos i).2) := by ring
            rw [h2, div_mul_cancel₀ _ htne]; ring⟩)
      rcases hj with rfl | rfl <;> contradiction
  · have h1mt : 0 < 1 - t := by linarith
    have h1mtne : 1 - t ≠ 0 := ne_of_gt h1mt
    have hi := hvert k j i ((SimpleGraph.top_adj _ _).mpr hjk.symm)
      (mem_segment_prod_iff.mpr ⟨(-t) / (1 - t),
        div_nonneg (by linarith) h1mt.le, (div_le_one h1mt).mpr (by linarith),
        by
          rw [hx]; apply mul_right_cancel₀ h1mtne
          have h1 : ((1 - (-t) / (1 - t)) * ((1 - t) * (pos i).1 + t * (pos j).1) +
              (-t) / (1 - t) * (pos j).1) * (1 - t) =
              (1 - t) * ((1 - t) * (pos i).1 + t * (pos j).1) +
              ((-t) / (1 - t) * (1 - t)) *
                ((pos j).1 - ((1 - t) * (pos i).1 + t * (pos j).1)) := by ring
          rw [h1, div_mul_cancel₀ _ h1mtne]; ring,
        by
          rw [hy]; apply mul_right_cancel₀ h1mtne
          have h2 : ((1 - (-t) / (1 - t)) * ((1 - t) * (pos i).2 + t * (pos j).2) +
              (-t) / (1 - t) * (pos j).2) * (1 - t) =
              (1 - t) * ((1 - t) * (pos i).2 + t * (pos j).2) +
              ((-t) / (1 - t) * (1 - t)) *
                ((pos j).2 - ((1 - t) * (pos i).2 + t * (pos j).2)) := by ring
          rw [h2, div_mul_cancel₀ _ h1mtne]; ring⟩)
    rcases hi with rfl | rfl <;> contradiction

private theorem k5_no_cross_quad {pos : Fin 5 → ℝ × ℝ}
    (hdraw : IsPlaneDrawing (⊤ : SimpleGraph (Fin 5)) pos)
    {i j k l : Fin 5}
    (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l)
    (hδ : 0 < orient (pos i) (pos j) (pos k))
    (hα : 0 < orient (pos j) (pos k) (pos l))
    (hβ : 0 < orient (pos k) (pos i) (pos l))
    (hγ : orient (pos i) (pos j) (pos l) < 0) : False := by
  have hsum := orient_sum (pos i) (pos j) (pos k) (pos l)
  have hbx := orient_bary_fst (pos i) (pos j) (pos k) (pos l)
  have hby := orient_bary_snd (pos i) (pos j) (pos k) (pos l)
  obtain ⟨p, hp1, hp2⟩ := seg_of_pos_combo
    (a := pos i) (b := pos j) (c := pos l) (d := pos k)
    (z := -orient (pos i) (pos j) (pos l))
    hα.le hβ.le hδ.le (by linarith) (by linarith) (by linarith)
    (by rw [neg_mul]; linarith) (by rw [neg_mul]; linarith)
  have hne : s(i, j) ≠ s(l, k) := by
    intro h; rw [Sym2.eq_iff] at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> contradiction
  rcases hdraw.2.2 i j l k ((SimpleGraph.top_adj _ _).mpr hij)
      ((SimpleGraph.top_adj _ _).mpr hkl.symm)
      hne p hp1 hp2 with ⟨w, hw1, hw2, -⟩
  rcases hw1 with rfl | rfl <;> rcases hw2 with rfl | rfl <;> contradiction

private theorem k5_no_two_inside {pos : Fin 5 → ℝ × ℝ}
    (hdraw : IsPlaneDrawing (⊤ : SimpleGraph (Fin 5)) pos)
    {a b c d e : Fin 5}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hae : a ≠ e)
    (hbc : b ≠ c) (hbd : b ≠ d) (hbe : b ≠ e)
    (hcd : c ≠ d) (hce : c ≠ e) (hde : d ≠ e)
    (hδ : 0 < orient (pos a) (pos b) (pos c))
    (hα : 0 < orient (pos b) (pos c) (pos d))
    (hβ : 0 < orient (pos c) (pos a) (pos d))
    (hγ : 0 < orient (pos a) (pos b) (pos d))
    (hx : 0 < orient (pos b) (pos c) (pos e))
    (hy : 0 < orient (pos c) (pos a) (pos e))
    (hz : 0 < orient (pos a) (pos b) (pos e))
    (hxy : orient (pos b) (pos c) (pos e) * orient (pos c) (pos a) (pos d) ≤
      orient (pos b) (pos c) (pos d) * orient (pos c) (pos a) (pos e))
    (hxz : orient (pos b) (pos c) (pos e) * orient (pos a) (pos b) (pos d) ≤
      orient (pos b) (pos c) (pos d) * orient (pos a) (pos b) (pos e)) : False := by
  set δ := orient (pos a) (pos b) (pos c)
  set α := orient (pos b) (pos c) (pos d)
  set β := orient (pos c) (pos a) (pos d)
  set γ := orient (pos a) (pos b) (pos d)
  set x := orient (pos b) (pos c) (pos e)
  set y := orient (pos c) (pos a) (pos e)
  set z := orient (pos a) (pos b) (pos e)
  have hsd : α + β + γ = δ := orient_sum (pos a) (pos b) (pos c) (pos d)
  have hse : x + y + z = δ := orient_sum (pos a) (pos b) (pos c) (pos e)
  have hdx : α * (pos a).1 + β * (pos b).1 + γ * (pos c).1 = δ * (pos d).1 :=
    orient_bary_fst (pos a) (pos b) (pos c) (pos d)
  have hdy : α * (pos a).2 + β * (pos b).2 + γ * (pos c).2 = δ * (pos d).2 :=
    orient_bary_snd (pos a) (pos b) (pos c) (pos d)
  have hex : x * (pos a).1 + y * (pos b).1 + z * (pos c).1 = δ * (pos e).1 :=
    orient_bary_fst (pos a) (pos b) (pos c) (pos e)
  have hey : x * (pos a).2 + y * (pos b).2 + z * (pos c).2 = δ * (pos e).2 :=
    orient_bary_snd (pos a) (pos b) (pos c) (pos e)
  have hEc1 : δ * γ * (pos e).1 + (z * α - γ * x) * (pos a).1 =
      δ * z * (pos d).1 + (γ * y - z * β) * (pos b).1 := by
    have hcomb : δ * γ * (pos e).1 + (z * α - γ * x) * (pos a).1 -
        (δ * z * (pos d).1 + (γ * y - z * β) * (pos b).1) =
        γ * (δ * (pos e).1 - (x * (pos a).1 + y * (pos b).1 + z * (pos c).1)) +
        z * ((α * (pos a).1 + β * (pos b).1 + γ * (pos c).1) - δ * (pos d).1) := by ring
    rw [hex, hdx] at hcomb
    simp only [sub_self, mul_zero, add_zero] at hcomb
    linarith
  have hEc2 : δ * γ * (pos e).2 + (z * α - γ * x) * (pos a).2 =
      δ * z * (pos d).2 + (γ * y - z * β) * (pos b).2 := by
    have hcomb : δ * γ * (pos e).2 + (z * α - γ * x) * (pos a).2 -
        (δ * z * (pos d).2 + (γ * y - z * β) * (pos b).2) =
        γ * (δ * (pos e).2 - (x * (pos a).2 + y * (pos b).2 + z * (pos c).2)) +
        z * ((α * (pos a).2 + β * (pos b).2 + γ * (pos c).2) - δ * (pos d).2) := by ring
    rw [hey, hdy] at hcomb
    simp only [sub_self, mul_zero, add_zero] at hcomb
    linarith
  have hEcS : δ * γ + (z * α - γ * x) = δ * z + (γ * y - z * β) := by
    have h : (δ * γ + (z * α - γ * x)) - (δ * z + (γ * y - z * β)) =
        γ * (δ - (x + y + z)) + z * ((α + β + γ) - δ) := by ring
    rw [hsd, hse] at h
    simp only [sub_self, mul_zero, add_zero] at h
    linarith
  have hEb1 : δ * β * (pos e).1 + (y * α - β * x) * (pos a).1 =
      δ * y * (pos d).1 + (β * z - y * γ) * (pos c).1 := by
    have hcomb : δ * β * (pos e).1 + (y * α - β * x) * (pos a).1 -
        (δ * y * (pos d).1 + (β * z - y * γ) * (pos c).1) =
        β * (δ * (pos e).1 - (x * (pos a).1 + y * (pos b).1 + z * (pos c).1)) +
        y * ((α * (pos a).1 + β * (pos b).1 + γ * (pos c).1) - δ * (pos d).1) := by ring
    rw [hex, hdx] at hcomb
    simp only [sub_self, mul_zero, add_zero] at hcomb
    linarith
  have hEb2 : δ * β * (pos e).2 + (y * α - β * x) * (pos a).2 =
      δ * y * (pos d).2 + (β * z - y * γ) * (pos c).2 := by
    have hcomb : δ * β * (pos e).2 + (y * α - β * x) * (pos a).2 -
        (δ * y * (pos d).2 + (β * z - y * γ) * (pos c).2) =
        β * (δ * (pos e).2 - (x * (pos a).2 + y * (pos b).2 + z * (pos c).2)) +
        y * ((α * (pos a).2 + β * (pos b).2 + γ * (pos c).2) - δ * (pos d).2) := by ring
    rw [hey, hdy] at hcomb
    simp only [sub_self, mul_zero, add_zero] at hcomb
    linarith
  have hEbS : δ * β + (y * α - β * x) = δ * y + (β * z - y * γ) := by
    have h : (δ * β + (y * α - β * x)) - (δ * y + (β * z - y * γ)) =
        β * (δ - (x + y + z)) + y * ((α + β + γ) - δ) := by ring
    rw [hsd, hse] at h
    simp only [sub_self, mul_zero, add_zero] at h
    linarith
  have hxz' : 0 ≤ z * α - γ * x := by
    have h1 : z * α = α * z := mul_comm z α
    have h2 : γ * x = x * γ := mul_comm γ x
    linarith
  have hxy' : 0 ≤ y * α - β * x := by
    have h1 : y * α = α * y := mul_comm y α
    have h2 : β * x = x * β := mul_comm β x
    linarith
  by_cases h1 : 0 ≤ γ * y - z * β
  · obtain ⟨p, hp1, hp2⟩ := seg_of_pos_combo
      (a := pos e) (b := pos a) (c := pos d) (d := pos b)
      (mul_nonneg hδ.le hγ.le) hxz' (mul_nonneg hδ.le hz.le) h1
      (by have : 0 < δ * γ := mul_pos hδ hγ; linarith) hEcS hEc1 hEc2
    have hne : s(e, a) ≠ s(d, b) := by
      intro h; rw [Sym2.eq_iff] at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> contradiction
    rcases hdraw.2.2 e a d b ((SimpleGraph.top_adj _ _).mpr hae.symm)
        ((SimpleGraph.top_adj _ _).mpr hbd.symm) hne p hp1 hp2 with ⟨w, hw1, hw2, -⟩
    rcases hw1 with rfl | rfl <;> rcases hw2 with rfl | rfl <;> contradiction
  · have h2 : 0 ≤ β * z - y * γ := by
      have ha1 : β * z = z * β := mul_comm β z
      have ha2 : y * γ = γ * y := mul_comm y γ
      linarith
    obtain ⟨p, hp1, hp2⟩ := seg_of_pos_combo
      (a := pos e) (b := pos a) (c := pos d) (d := pos c)
      (mul_nonneg hδ.le hβ.le) hxy' (mul_nonneg hδ.le hy.le) h2
      (by have : 0 < δ * β := mul_pos hδ hβ; linarith) hEbS hEb1 hEb2
    have hne : s(e, a) ≠ s(d, c) := by
      intro h; rw [Sym2.eq_iff] at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> contradiction
    rcases hdraw.2.2 e a d c ((SimpleGraph.top_adj _ _).mpr hae.symm)
        ((SimpleGraph.top_adj _ _).mpr hcd.symm) hne p hp1 hp2 with ⟨w, hw1, hw2, -⟩
    rcases hw1 with rfl | rfl <;> rcases hw2 with rfl | rfl <;> contradiction

private theorem k5_no_two_inside_any {pos : Fin 5 → ℝ × ℝ}
    (hdraw : IsPlaneDrawing (⊤ : SimpleGraph (Fin 5)) pos)
    {a b c d e : Fin 5}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hae : a ≠ e)
    (hbc : b ≠ c) (hbd : b ≠ d) (hbe : b ≠ e)
    (hcd : c ≠ d) (hce : c ≠ e) (hde : d ≠ e)
    (hδ : 0 < orient (pos a) (pos b) (pos c))
    (hα : 0 < orient (pos b) (pos c) (pos d))
    (hβ : 0 < orient (pos c) (pos a) (pos d))
    (hγ : 0 < orient (pos a) (pos b) (pos d))
    (hx : 0 < orient (pos b) (pos c) (pos e))
    (hy : 0 < orient (pos c) (pos a) (pos e))
    (hz : 0 < orient (pos a) (pos b) (pos e)) : False := by
  have hδ_cab : orient (pos c) (pos a) (pos b) = orient (pos a) (pos b) (pos c) := by
    unfold orient; ring
  have hδ_bca : orient (pos b) (pos c) (pos a) = orient (pos a) (pos b) (pos c) := by
    unfold orient; ring
  by_cases h1 : orient (pos b) (pos c) (pos e) * orient (pos c) (pos a) (pos d) ≤
      orient (pos b) (pos c) (pos d) * orient (pos c) (pos a) (pos e)
  · by_cases h2 : orient (pos b) (pos c) (pos e) * orient (pos a) (pos b) (pos d) ≤
        orient (pos b) (pos c) (pos d) * orient (pos a) (pos b) (pos e)
    · exact k5_no_two_inside hdraw hab hac had hae hbc hbd hbe hcd hce hde
        hδ hα hβ hγ hx hy hz h1 h2
    · have hza : orient (pos a) (pos b) (pos e) * orient (pos b) (pos c) (pos d) ≤
          orient (pos a) (pos b) (pos d) * orient (pos b) (pos c) (pos e) := by
        push Not at h2
        rw [mul_comm (orient (pos a) (pos b) (pos e)), mul_comm (orient (pos a) (pos b) (pos d))]
        exact h2.le
      have hzb : orient (pos a) (pos b) (pos e) * orient (pos c) (pos a) (pos d) ≤
          orient (pos a) (pos b) (pos d) * orient (pos c) (pos a) (pos e) :=
        ratio_trans hγ hα hβ hza h1
      exact k5_no_two_inside hdraw hac.symm hbc.symm hcd hce hab had hae hbd hbe hde
        (by rw [hδ_cab]; exact hδ) hγ hα hβ hz hx hy hza hzb
  · have hyx : orient (pos c) (pos a) (pos e) * orient (pos b) (pos c) (pos d) ≤
        orient (pos c) (pos a) (pos d) * orient (pos b) (pos c) (pos e) := by
      push Not at h1
      rw [mul_comm (orient (pos c) (pos a) (pos e)), mul_comm (orient (pos c) (pos a) (pos d))]
      exact h1.le
    by_cases h3 : orient (pos c) (pos a) (pos e) * orient (pos a) (pos b) (pos d) ≤
        orient (pos c) (pos a) (pos d) * orient (pos a) (pos b) (pos e)
    · exact k5_no_two_inside hdraw hbc hab.symm hbd hbe hac.symm hcd hce had hae hde
        (by rw [hδ_bca]; exact hδ) hβ hγ hα hy hz hx h3 hyx
    · have hzb : orient (pos a) (pos b) (pos e) * orient (pos c) (pos a) (pos d) ≤
          orient (pos a) (pos b) (pos d) * orient (pos c) (pos a) (pos e) := by
        push Not at h3
        rw [mul_comm (orient (pos a) (pos b) (pos e)), mul_comm (orient (pos a) (pos b) (pos d))]
        exact h3.le
      have hza : orient (pos a) (pos b) (pos e) * orient (pos b) (pos c) (pos d) ≤
          orient (pos a) (pos b) (pos d) * orient (pos b) (pos c) (pos e) :=
        ratio_trans hγ hβ hα hzb hyx
      exact k5_no_two_inside hdraw hac.symm hbc.symm hcd hce hab had hae hbd hbe hde
        (by rw [hδ_cab]; exact hδ) hγ hα hβ hz hx hy hza hzb

private theorem k5_inside_of_four {pos : Fin 5 → ℝ × ℝ}
    (hdraw : IsPlaneDrawing (⊤ : SimpleGraph (Fin 5)) pos)
    {i j k l : Fin 5}
    (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l)
    (hδ : 0 < orient (pos i) (pos j) (pos k)) :
    ∃ a b c d : Fin 5,
      a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      ({a, b, c, d} : Finset (Fin 5)) = {i, j, k, l} ∧
      0 < orient (pos a) (pos b) (pos c) ∧
      0 < orient (pos b) (pos c) (pos d) ∧
      0 < orient (pos c) (pos a) (pos d) ∧
      0 < orient (pos a) (pos b) (pos d) := by
  have hα0 := k5_no_collinear hdraw hjk hjl hkl
  have hβ0 := k5_no_collinear hdraw hik.symm hkl hil
  have hγ0 := k5_no_collinear hdraw hij hil hjl
  have hsum := orient_sum (pos i) (pos j) (pos k) (pos l)
  rcases lt_or_gt_of_ne hα0 with hαn | hαp <;>
  rcases lt_or_gt_of_ne hβ0 with hβn | hβp <;>
  rcases lt_or_gt_of_ne hγ0 with hγn | hγp
  · linarith
  · refine ⟨i, j, l, k, hij, hil, hik, hjl, hjk, hkl.symm, ?_, hγp, ?_, ?_, hδ⟩
    · ext x; simp; tauto
    · have : orient (pos j) (pos l) (pos k) = -orient (pos j) (pos k) (pos l) := by
        unfold orient; ring
      linarith
    · have : orient (pos l) (pos i) (pos k) = -orient (pos k) (pos i) (pos l) := by
        unfold orient; ring
      linarith
  · refine ⟨k, i, l, j, hik.symm, hkl, hjk.symm, hil, hij, hjl.symm, ?_, hβp, ?_, ?_, ?_⟩
    · ext x; simp; tauto
    · have : orient (pos i) (pos l) (pos j) = -orient (pos i) (pos j) (pos l) := by
        unfold orient; ring
      linarith
    · have : orient (pos l) (pos k) (pos j) = -orient (pos j) (pos k) (pos l) := by
        unfold orient; ring
      linarith
    · have : orient (pos k) (pos i) (pos j) = orient (pos i) (pos j) (pos k) := by
        unfold orient; ring
      linarith
  · exact False.elim (k5_no_cross_quad hdraw hjk hij.symm hjl hik.symm hkl hil
      (by have : orient (pos j) (pos k) (pos i) = orient (pos i) (pos j) (pos k) := by
            unfold orient; ring
          linarith) hβp hγp hαn)
  · refine ⟨j, k, l, i, hjk, hjl, hij.symm, hkl, hik.symm, hil.symm, ?_, hαp, ?_, ?_, ?_⟩
    · ext x; simp; tauto
    · have : orient (pos k) (pos l) (pos i) = -orient (pos k) (pos i) (pos l) := by
        unfold orient; ring
      linarith
    · have : orient (pos l) (pos j) (pos i) = -orient (pos i) (pos j) (pos l) := by
        unfold orient; ring
      linarith
    · have : orient (pos j) (pos k) (pos i) = orient (pos i) (pos j) (pos k) := by
        unfold orient; ring
      linarith
  · exact False.elim (k5_no_cross_quad hdraw hik.symm hjk.symm hkl hij hil hjl
      (by have : orient (pos k) (pos i) (pos j) = orient (pos i) (pos j) (pos k) := by
            unfold orient; ring
          linarith) hγp hαp hβn)
  · exact False.elim (k5_no_cross_quad hdraw hij hik hil hjk hjl hkl hδ hαp hβp hγn)
  · exact ⟨i, j, k, l, hij, hik, hil, hjk, hjl, hkl, rfl, hδ, hαp, hβp, hγp⟩

private theorem k5_absurd {pos : Fin 5 → ℝ × ℝ}
    (hdraw : IsPlaneDrawing (⊤ : SimpleGraph (Fin 5)) pos) : False := by
  have h012 : orient (pos 0) (pos 1) (pos 2) ≠ 0 :=
    k5_no_collinear hdraw (by decide) (by decide) (by decide)
  obtain ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, hset, hδ, hα, hβ, hγ⟩ :
      ∃ a b c d : Fin 5,
        a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
        ({a, b, c, d} : Finset (Fin 5)) = {0, 1, 2, 3} ∧
        0 < orient (pos a) (pos b) (pos c) ∧
        0 < orient (pos b) (pos c) (pos d) ∧
        0 < orient (pos c) (pos a) (pos d) ∧
        0 < orient (pos a) (pos b) (pos d) := by
    rcases lt_or_gt_of_ne h012 with hlt | hgt
    · have hgt' : 0 < orient (pos 1) (pos 0) (pos 2) := by
        have : orient (pos 1) (pos 0) (pos 2) = -orient (pos 0) (pos 1) (pos 2) := by
          unfold orient; ring
        linarith
      rcases k5_inside_of_four hdraw (i := 1) (j := 0) (k := 2) (l := 3)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hgt' with
        ⟨a, b, c, d, h1, h2, h3, h4, h5, h6, hs, h7, h8, h9, h10⟩
      refine ⟨a, b, c, d, h1, h2, h3, h4, h5, h6, ?_, h7, h8, h9, h10⟩
      rw [hs]; ext x; fin_cases x <;> simp
    · exact k5_inside_of_four hdraw (i := 0) (j := 1) (k := 2) (l := 3)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hgt
  have h4not : (4 : Fin 5) ∉ ({a, b, c, d} : Finset (Fin 5)) := by rw [hset]; simp
  have hae : a ≠ 4 := fun h => h4not (by simp [h])
  have hbe : b ≠ 4 := fun h => h4not (by simp [h])
  have hce : c ≠ 4 := fun h => h4not (by simp [h])
  have hde : d ≠ 4 := fun h => h4not (by simp [h])
  have hx0 := k5_no_collinear hdraw hbc hbe hce
  have hy0 := k5_no_collinear hdraw hac.symm hce hae
  have hz0 := k5_no_collinear hdraw hab hae hbe
  have hsum := orient_sum (pos a) (pos b) (pos c) (pos 4)
  have hshift : ∀ (u v w : Fin 5),
      u ≠ v → u ≠ w → u ≠ d → u ≠ 4 → v ≠ w → v ≠ d → v ≠ 4 → w ≠ d → w ≠ 4 →
      0 < orient (pos u) (pos v) (pos w) →
      0 < orient (pos v) (pos w) (pos d) →
      0 < orient (pos w) (pos u) (pos d) →
      0 < orient (pos u) (pos v) (pos d) →
      0 < orient (pos v) (pos w) (pos 4) →
      orient (pos w) (pos u) (pos 4) < 0 →
      orient (pos u) (pos v) (pos 4) < 0 → False := by
    intro u v w huv huw hud hu4 hvw hvd hv4 hwd hw4 hd0 hdu hdv hdw heu hev hew
    have hvw4 : 0 < orient (pos v) (pos w) (pos 4) := heu
    have hw4u : 0 < orient (pos w) (pos 4) (pos u) := by
      have : orient (pos w) (pos 4) (pos u) = -orient (pos w) (pos u) (pos 4) := by
        unfold orient; ring
      linarith
    have h4vu : 0 < orient (pos 4) (pos v) (pos u) := by
      have : orient (pos 4) (pos v) (pos u) = -orient (pos u) (pos v) (pos 4) := by
        unfold orient; ring
      linarith
    have hvwu : 0 < orient (pos v) (pos w) (pos u) := by
      have : orient (pos v) (pos w) (pos u) = orient (pos u) (pos v) (pos w) := by
        unfold orient; ring
      linarith
    have hvw4_d1 : 0 < orient (pos w) (pos 4) (pos d) := by
      have hlin := orient_affine_comb (pos u) (pos v) (pos w) (pos d) (pos w) (pos 4)
      have hww : orient (pos w) (pos 4) (pos w) = 0 := by unfold orient; ring
      have hw4v : orient (pos w) (pos 4) (pos v) = orient (pos v) (pos w) (pos 4) := by
        unfold orient; ring
      have hp1 : 0 < orient (pos v) (pos w) (pos d) * orient (pos w) (pos 4) (pos u) :=
        mul_pos hdu hw4u
      have hp2 : 0 < orient (pos w) (pos u) (pos d) * orient (pos v) (pos w) (pos 4) :=
        mul_pos hdv hvw4
      have hprod : 0 < orient (pos u) (pos v) (pos w) * orient (pos w) (pos 4) (pos d) := by
        simp only [hlin, hww, hw4v, mul_zero, add_zero]; linarith
      exact pos_of_mul_pos_right hprod hd0.le
    have hvw4_d2 : 0 < orient (pos 4) (pos v) (pos d) := by
      have hlin := orient_affine_comb (pos u) (pos v) (pos w) (pos d) (pos 4) (pos v)
      have hvv : orient (pos 4) (pos v) (pos v) = 0 := by unfold orient; ring
      have h4vw : orient (pos 4) (pos v) (pos w) = orient (pos v) (pos w) (pos 4) := by
        unfold orient; ring
      have hp1 : 0 < orient (pos v) (pos w) (pos d) * orient (pos 4) (pos v) (pos u) :=
        mul_pos hdu h4vu
      have hp2 : 0 < orient (pos u) (pos v) (pos d) * orient (pos v) (pos w) (pos 4) :=
        mul_pos hdw hvw4
      have hprod : 0 < orient (pos u) (pos v) (pos w) * orient (pos 4) (pos v) (pos d) := by
        simp only [hlin, hvv, h4vw, mul_zero, add_zero]; linarith
      exact pos_of_mul_pos_right hprod hd0.le
    exact k5_no_two_inside_any hdraw hvw hv4 hvd huv.symm hw4 hwd huw.symm hde.symm hu4.symm hud.symm
      hvw4 hvw4_d1 hvw4_d2 hdu hw4u h4vu hvwu
  rcases lt_or_gt_of_ne hx0 with hxn | hxp <;>
  rcases lt_or_gt_of_ne hy0 with hyn | hyp <;>
  rcases lt_or_gt_of_ne hz0 with hzn | hzp
  · linarith
  · exact hshift c a b hac.symm hbc.symm hcd hce hab had hae hbd hbe
      (by have : orient (pos c) (pos a) (pos b) = orient (pos a) (pos b) (pos c) := by
            unfold orient; ring
          linarith) hγ hα hβ hzp hxn hyn
  · exact hshift b c a hbc hab.symm hbd hbe hac.symm hcd hce had hae
      (by have : orient (pos b) (pos c) (pos a) = orient (pos a) (pos b) (pos c) := by
            unfold orient; ring
          linarith) hβ hγ hα hyp hzn hxn
  · exact k5_no_cross_quad hdraw hbc hab.symm hbe hac.symm hce hae
      (by have : orient (pos b) (pos c) (pos a) = orient (pos a) (pos b) (pos c) := by
            unfold orient; ring
          linarith) hyp hzp hxn
  · exact hshift a b c hab hac had hae hbc hbd hbe hcd hce hδ hα hβ hγ hxp hyn hzn
  · exact k5_no_cross_quad hdraw hac.symm hbc.symm hce hab hae hbe
      (by have : orient (pos c) (pos a) (pos b) = orient (pos a) (pos b) (pos c) := by
            unfold orient; ring
          linarith) hzp hxp hyn
  · exact k5_no_cross_quad hdraw hab hac hae hbc hbe hce hδ hxp hyp hzn
  · exact k5_no_two_inside_any hdraw hab hac had hae hbc hbd hbe hcd hce hde
      hδ hα hβ hγ hxp hyp hzp

end K5NonPlanar

/-- Negative witness: the complete graph `K₅` admits no crossing-free straight-line plane drawing
in `ℝ × ℝ`. -/
theorem not_k5_isStraightLinePlanar : ¬ IsStraightLinePlanar (⊤ : SimpleGraph (Fin 5)) :=
  fun ⟨_, hdraw⟩ => K5NonPlanar.k5_absurd hdraw

end ConwayThrackle
