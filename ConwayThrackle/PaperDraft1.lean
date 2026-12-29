/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ConwayThrackle.Basic
public import ConwayThrackle.DischargingLadder
public import ConwayThrackle.HexDecBarrier
public import ConwayThrackle.BicyclicAndF2

import Mathlib.Tactic.Conv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Statements behind the governed Draft 1 paper (`ConwayThrackle.PaperDraft1`)

This file is additive: it changes no declaration of the four library modules that it
imports (`Basic`, `DischargingLadder`, `HexDecBarrier` and `BicyclicAndF2`). It proves the
face-charge lemma of the paper `papers/conway-thrackle/draft1` for three pairs of constants
(`21/16`, `13/10`, `9/7`), the cyclic-word load bounds used for the constant `13/10`, and gathers
the statements of the library that the paper cites, each in the form printed as one numbered
statement.

The topological input (that a thrackleable graph has a plane or projective parity embedding,
that short faces are cycles, and that every connected subgraph on at most twelve vertices has at
most one cycle) is not formalized here; the paper supplies it in writing and records it as such.
-/

@[expose] public section

namespace ConwayThrackle

open Finset Matrix

/-- The final charge starts from `P * d(f)`, with a debit of `T * E.sixEdges f` on each
large face and a credit of `6 * T` on each hexagon. Any surplus is discarded. -/
def loadedCharge (E : LoadedEmbedding) (P T : ℕ) (f : E.Face) : ℤ :=
  if E.faceDeg f = 6 then (6 * P + 6 * T : ℤ)
  else (P * E.faceDeg f : ℤ) - T * (E.sixEdges f : ℤ)

/-- The total final charge is at most `2 * P * m`. -/
theorem loadedCharge_sum_le (E : LoadedEmbedding) (P T : ℕ) :
    ∑ f : E.Face, loadedCharge E P T f ≤ 2 * P * (E.m : ℤ) := by
  have hpart : ∀ f : E.Face, E.faceDeg f = 6 ∨ 10 ≤ E.faceDeg f := by
    intro f
    have h6 := E.face_ge_six f
    have h8 := E.no_octagons f
    rcases E.face_even f with ⟨k, hk⟩
    omega
  have hdisj : Disjoint (Finset.univ.filter fun f : E.Face => E.faceDeg f = 6)
      (Finset.univ.filter fun f : E.Face => 10 ≤ E.faceDeg f) := by
    rw [Finset.disjoint_filter]
    intro f _ h1 h2; omega
  have hunion : (Finset.univ.filter fun f : E.Face => E.faceDeg f = 6) ∪
      (Finset.univ.filter fun f : E.Face => 10 ≤ E.faceDeg f) = Finset.univ := by
    ext f
    simp only [mem_union, mem_filter, mem_univ, true_and]
    exact ⟨fun _ => trivial, fun _ => hpart f⟩
  have h1 : ∑ f : E.Face, loadedCharge E P T f =
      ∑ f with E.faceDeg f = 6, loadedCharge E P T f +
      ∑ f with 10 ≤ E.faceDeg f, loadedCharge E P T f := by
    conv_lhs => rw [← hunion, Finset.sum_union hdisj]
  have h2 : ∑ f : E.Face, (E.faceDeg f : ℤ) =
      ∑ f with E.faceDeg f = 6, (E.faceDeg f : ℤ) +
      ∑ f with 10 ≤ E.faceDeg f, (E.faceDeg f : ℤ) := by
    conv_lhs => rw [← hunion, Finset.sum_union hdisj]
  have h6_deg : ∑ f with E.faceDeg f = 6, (E.faceDeg f : ℤ) =
      ∑ f with E.faceDeg f = 6, (6 : ℤ) := by
    refine Finset.sum_congr rfl fun f hf => ?_
    rw [mem_filter] at hf; simp [hf.2]
  have h6_c : ∑ f with E.faceDeg f = 6, loadedCharge E P T f =
      ((P : ℤ) + T) * ∑ f with E.faceDeg f = 6, (6 : ℤ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun f hf => ?_
    rw [mem_filter] at hf
    simp only [loadedCharge, hf.2, ↓reduceIte]
    ring
  have h10_c : ∑ f with 10 ≤ E.faceDeg f, loadedCharge E P T f =
      (P : ℤ) * (∑ f with 10 ≤ E.faceDeg f, (E.faceDeg f : ℤ)) -
      (T : ℤ) * (∑ f with 10 ≤ E.faceDeg f, (E.sixEdges f : ℤ)) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun f hf => ?_
    rw [mem_filter] at hf
    have hne : E.faceDeg f ≠ 6 := by omega
    simp [loadedCharge, hne]
  have hsix_z : ∑ f with E.faceDeg f = 6, (6 : ℤ) ≤
      ∑ f with 10 ≤ E.faceDeg f, (E.sixEdges f : ℤ) := by
    exact_mod_cast E.six_balance
  have hhand_z : ∑ f : E.Face, (E.faceDeg f : ℤ) = 2 * (E.m : ℤ) := by
    exact_mod_cast E.handshaking
  have hT : (0 : ℤ) ≤ T := by positivity
  rw [h1, h6_c, h10_c]
  have hsplit : (P : ℤ) * (2 * (E.m : ℤ)) =
      (P : ℤ) * (∑ f with E.faceDeg f = 6, (6 : ℤ)) +
      (P : ℤ) * (∑ f with 10 ≤ E.faceDeg f, (E.faceDeg f : ℤ)) := by
    rw [← hhand_z, h2, h6_deg, mul_add]
  nlinarith [mul_le_mul_of_nonneg_left hsix_z hT]

/-- **Face-charge lemma (general form).** If `Q ≤ 6 P + 6 T` and every face of degree at least
`10` satisfies `Q + T h(f) ≤ P d(f)`, then `(Q - 2 P) m ≤ Q (n - χ)` (in `ℤ`). -/
theorem paper_loaded_bound (E : LoadedEmbedding) (P T Q : ℕ)
    (hhex : Q ≤ 6 * P + 6 * T)
    (hface : ∀ f, 10 ≤ E.faceDeg f → Q + T * E.sixEdges f ≤ P * E.faceDeg f) :
    ((Q : ℤ) - 2 * P) * E.m ≤ Q * ((E.n : ℤ) - E.chi) := by
  have hlow : ∀ f : E.Face, (Q : ℤ) ≤ loadedCharge E P T f := by
    intro f
    unfold loadedCharge
    by_cases h6 : E.faceDeg f = 6
    · simp only [h6, ↓reduceIte]; exact_mod_cast hhex
    · simp only [h6, ↓reduceIte]
      have hge := E.face_ge_six f
      have h8 := E.no_octagons f
      rcases E.face_even f with ⟨k, hk⟩
      have h10 : 10 ≤ E.faceDeg f := by omega
      have := hface f h10
      have hz : (Q : ℤ) + T * (E.sixEdges f : ℤ) ≤ P * (E.faceDeg f : ℤ) := by exact_mod_cast this
      linarith
  have hsum : (Q : ℤ) * Fintype.card E.Face ≤ ∑ f : E.Face, loadedCharge E P T f := by
    rw [← Finset.card_univ, mul_comm, ← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum fun f _ => hlow f
  have hup := loadedCharge_sum_le E P T
  have heuler : (E.n : ℤ) + Fintype.card E.Face = E.m + E.chi := by exact_mod_cast E.euler
  nlinarith

/-- **Lemma (constant `21/16`).** No octagonal face, at most four six-edges on a decagonal
face, and at most `d - 4` six-edges on a face of degree `d ≥ 12` give `16 m ≤ 21 (n - χ)`. -/
theorem paper_charge_21_16 (E : LoadedEmbedding)
    (h10 : ∀ f, E.faceDeg f = 10 → E.sixEdges f ≤ 4)
    (h12 : ∀ f, 12 ≤ E.faceDeg f → E.sixEdges f ≤ E.faceDeg f - 4) :
    16 * (E.m : ℤ) ≤ 21 * ((E.n : ℤ) - E.chi) := by
  have hb := paper_loaded_bound E 5 2 42 (by norm_num) (by
    intro f hf
    rcases Nat.lt_or_ge (E.faceDeg f) 12 with hlt | hge
    · have hd : E.faceDeg f = 10 := by
        rcases E.face_even f with ⟨k, hk⟩
        omega
      have := h10 f hd
      omega
    · have := h12 f hge
      omega)
  push_cast at hb
  linarith

/-- **Lemma (constant `13/10`).** No octagonal face, at most three six-edges on a decagonal
face, at most six on a dodecagonal face, and at most `d - 4` on a face of degree `d ≥ 14` give
`10 m ≤ 13 (n - χ)`. -/
theorem paper_charge_13_10 (E : LoadedEmbedding)
    (h10 : ∀ f, E.faceDeg f = 10 → E.sixEdges f ≤ 3)
    (h12 : ∀ f, E.faceDeg f = 12 → E.sixEdges f ≤ 6)
    (h14 : ∀ f, 14 ≤ E.faceDeg f → E.sixEdges f ≤ E.faceDeg f - 4) :
    10 * (E.m : ℤ) ≤ 13 * ((E.n : ℤ) - E.chi) := by
  have hb := paper_loaded_bound E 9 4 78 (by norm_num) (by
    intro f hf
    rcases E.face_even f with ⟨k, hk⟩
    rcases Nat.lt_or_ge (E.faceDeg f) 14 with hlt | hge
    · rcases Nat.lt_or_ge (E.faceDeg f) 12 with hlt' | hge'
      · have hd : E.faceDeg f = 10 := by omega
        have := h10 f hd
        omega
      · have hd : E.faceDeg f = 12 := by omega
        have := h12 f hd
        omega
    · have := h14 f hge
      omega)
  push_cast at hb
  linarith

/-- **Lemma (constant `9/7`).** No octagonal face, at most two six-edges on a decagonal face,
at most six on a dodecagonal face, and at most `d - 6` on a face of degree `d ≥ 14` give
`7 m ≤ 9 (n - χ)`. -/
theorem paper_charge_9_7 (E : LoadedEmbedding)
    (h10 : ∀ f, E.faceDeg f = 10 → E.sixEdges f ≤ 2)
    (h12 : ∀ f, E.faceDeg f = 12 → E.sixEdges f ≤ 6)
    (h14 : ∀ f, 14 ≤ E.faceDeg f → E.sixEdges f ≤ E.faceDeg f - 6) :
    7 * (E.m : ℤ) ≤ 9 * ((E.n : ℤ) - E.chi) := by
  have hb := paper_loaded_bound E 2 1 18 (by norm_num) (by
    intro f hf
    rcases E.face_even f with ⟨k, hk⟩
    rcases Nat.lt_or_ge (E.faceDeg f) 14 with hlt | hge
    · rcases Nat.lt_or_ge (E.faceDeg f) 12 with hlt' | hge'
      · have hd : E.faceDeg f = 10 := by omega
        have := h10 f hd
        omega
      · have hd : E.faceDeg f = 12 := by omega
        have := h12 f hd
        omega
    · have := h14 f hge
      omega)
  push_cast at hb
  linarith

/-- **Lemma (face charge), as printed.** The three conclusions of the face-charge lemma. -/
theorem paper_face_charge (E : LoadedEmbedding) :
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
  ⟨paper_charge_21_16 E, paper_charge_13_10 E, paper_charge_9_7 E⟩

/-- **Lemma (cyclic words), gaps of length at least two.** On a cyclic binary word of length
`10` with no isolated `false` between two `true`s and no three consecutive `true`s, at most four
letters are `true`; on a word of length `d ≥ 10` with no isolated `false` and no seven
consecutive `true`s, at most `d - 4`; on a word of length `10` with no two consecutive `true`s,
at most three; on a word of length `12` with no four consecutive `true`s, at most six. -/
theorem paper_word_loads :
    (∀ isSix : Fin 10 → Bool, NoUnitGap (by omega : 0 < 10) isSix →
      MaxRunLe (by omega : 0 < 10) 2 isSix → sixLoad isSix ≤ 4) ∧
    (∀ (d : ℕ) (hd : 10 ≤ d) (isSix : Fin d → Bool), NoUnitGap (by omega : 0 < d) isSix →
      MaxRunLe (by omega : 0 < d) 6 isSix → sixLoad isSix ≤ d - 4) ∧
    (∀ isSix : Fin 10 → Bool, NoUnitGap (by omega : 0 < 10) isSix →
      MaxRunLe (by omega : 0 < 10) 1 isSix → sixLoad isSix ≤ 3) ∧
    (∀ isSix : Fin 12 → Bool, NoUnitGap (by omega : 0 < 12) isSix →
      MaxRunLe (by omega : 0 < 12) 3 isSix → sixLoad isSix ≤ 6) := by
  refine ⟨fun _ hg hr => decagon_load_le_four hg hr,
    fun d hd _ hg hr => face_load_le_sub_four hd hg hr, ?_, ?_⟩
  · intro isSix hg hr
    have h1 := two_mul_runStarts_le_nonSix (by omega : 0 < 10) hg
    have h2 := sixLoad_le_mul_runStarts (by omega : 0 < 10) hr
    omega
  · intro isSix hg hr
    have h1 := two_mul_runStarts_le_nonSix (by omega : 0 < 12) hg
    have h2 := sixLoad_le_mul_runStarts (by omega : 0 < 12) hr
    omega

/-- **Proposition (the matrix identity), as printed.** For every finite simple graph, the
stacked matrix `B` over `ZMod 2` satisfies `Bᵀ B = J - I + D`, and hence
`rank (J - I + D) ≤ rank B`. -/
theorem paper_f2_identity {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    (scoppettoB G)ᵀ * scoppettoB G = scoppettoJ G - 1 + scoppettoD G ∧
    (scoppettoJ G - 1 + scoppettoD G).rank ≤ (scoppettoB G).rank :=
  ⟨scoppetto_B_transpose_mul_B G, scoppetto_rank_le G⟩

/-- A face-data witness for `LoadedEmbedding`: the cycle `C_5` in the projective plane, with one
face of degree `10` and no six-edges. -/
def loadedWitnessRP2 : LoadedEmbedding where
  toCellularEmbedding := cellularC5RP2
  no_octagons := fun _ h => by simp [cellularC5RP2] at h
  sixEdges := fun _ => 0
  six_balance := by decide

theorem sanity_loadedWitness_faces : Fintype.card loadedWitnessRP2.Face = 1 := by
  decide

end ConwayThrackle
