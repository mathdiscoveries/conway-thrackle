/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ConwayThrackle.Interface

import Mathlib.Tactic.IntervalCases

/-!
# Word loads with gaps at least three (Lemma `lem:loads3` of the Draft 1 paper)

A cyclic binary word `w : Fin d → Bool` has *gaps at least 3* when it has gaps at least `2`
(`NoUnitGap`) and no gap of length exactly `2` (`NoDoubleGap`). The proof counts the run starts
as in the Lean proof of `lem:loads`: each start of a maximal run of ones is preceded by three
zeros that belong to no other run start, so `3 t ≤ d - h`, while runs at most `R` give `h ≤ R t`.

The module also restates the load bounds of `lem:loads` and `lem:loads3` for a word whose length
is only known to equal `10` or `12` (as for the facial word of a face of degree `10` or `12`).
-/

@[expose] public section

namespace ConwayThrackle

open Finset

/-- Under gaps at least three, each run start `i` is preceded by the three zeros
`i - 1`, `i - 2`, `i - 3`, and these are distinct for distinct run starts. -/
theorem three_mul_runStarts_le_nonSix {d : ℕ} (hd : 0 < d) {isSix : Fin d → Bool}
    (hgap : NoUnitGap hd isSix) (hgap2 : NoDoubleGap hd isSix) :
    3 * (runStarts hd isSix).card ≤ d - sixLoad isSix := by
  let nonSix : Finset (Fin d) := Finset.univ.filter fun i : Fin d => isSix i = false
  have hpart : sixLoad isSix + nonSix.card = d := by
    let yesSix : Finset (Fin d) := Finset.univ.filter fun i : Fin d => isSix i = true
    have hdisj : Disjoint yesSix nonSix := by
      rw [Finset.disjoint_filter]
      intro i _ h1 h2; rw [h1] at h2; exact Bool.noConfusion h2
    have hunion : yesSix ∪ nonSix = Finset.univ := by
      ext i
      simp only [yesSix, nonSix, mem_union, mem_filter, mem_univ, true_and]
      cases isSix i <;> simp
    have hc := congrArg Finset.card hunion
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_fin] at hc
    exact hc
  -- the three zeros before a run start
  have hzero : ∀ i ∈ runStarts hd isSix, ∀ k : ℕ, k < 3 →
      isSix ((cycPrev hd)^[k + 1] i) = false := by
    intro i hi k hk
    have hi' := (mem_filter.mp hi).2
    have h1 : isSix (cycPrev hd i) = false := hi'.1
    have h2 : isSix (cycPrev hd (cycPrev hd i)) = false := by
      by_contra htrue
      simp only [Bool.not_eq_false] at htrue
      refine hgap (cycPrev hd i) ⟨htrue, h1, ?_⟩
      rw [cycNext_cycPrev]
      exact hi'.2
    have h3 : isSix (cycPrev hd (cycPrev hd (cycPrev hd i))) = false := by
      by_contra htrue
      simp only [Bool.not_eq_false] at htrue
      refine hgap2 (cycPrev hd (cycPrev hd i)) ⟨htrue, h2, ?_, ?_⟩
      · rw [cycNext_cycPrev]; exact h1
      · rw [cycNext_cycPrev, cycNext_cycPrev]; exact hi'.2
    interval_cases k
    · simpa using h1
    · simpa using h2
    · simpa using h3
  let φ : Fin d × Fin 3 → Fin d := fun p => (cycPrev hd)^[p.2.val + 1] p.1
  have hmaps : ∀ p ∈ runStarts hd isSix ×ˢ (Finset.univ : Finset (Fin 3)), φ p ∈ nonSix := by
    rintro ⟨i, k⟩ hp
    rw [mem_product] at hp
    rw [mem_filter]
    exact ⟨mem_univ _, hzero i hp.1 k.val k.isLt⟩
  have hiter : ∀ n : ℕ, Function.Injective (cycPrev hd)^[n] :=
    fun n => (cycPrev_injective hd).iterate n
  have hinj : Set.InjOn φ ↑(runStarts hd isSix ×ˢ (Finset.univ : Finset (Fin 3))) := by
    rintro ⟨i₁, k₁⟩ hp₁ ⟨i₂, k₂⟩ hp₂ heq
    rw [mem_coe, mem_product] at hp₁ hp₂
    simp only [φ] at heq
    -- reduce to the case `k₁ ≤ k₂` by symmetry
    have key : ∀ (a b : Fin d) (ka kb : Fin 3), a ∈ runStarts hd isSix →
        b ∈ runStarts hd isSix → ka.val ≤ kb.val →
        (cycPrev hd)^[ka.val + 1] a = (cycPrev hd)^[kb.val + 1] b → a = b ∧ ka = kb := by
      intro a b ka kb ha hb hle hab
      have hb' : (cycPrev hd)^[kb.val + 1] b =
          (cycPrev hd)^[ka.val + 1] ((cycPrev hd)^[kb.val - ka.val] b) := by
        rw [← Function.iterate_add_apply]
        congr 1
        omega
      rw [hb'] at hab
      have hab' := hiter (ka.val + 1) hab
      by_cases hk : ka.val = kb.val
      · rw [hk, Nat.sub_self, Function.iterate_zero_apply] at hab'
        exact ⟨hab', Fin.ext hk⟩
      · exfalso
        have hpos : 0 < kb.val - ka.val := by omega
        have hlt : kb.val - ka.val - 1 < 3 := by omega
        have hz := hzero b hb (kb.val - ka.val - 1) hlt
        have heq2 : kb.val - ka.val - 1 + 1 = kb.val - ka.val := by omega
        rw [heq2, ← hab'] at hz
        have ha' := (mem_filter.mp ha).2.2
        rw [ha'] at hz
        exact Bool.noConfusion hz
    rcases le_total k₁.val k₂.val with hle | hle
    · obtain ⟨h1, h2⟩ := key i₁ i₂ k₁ k₂ hp₁.1 hp₂.1 hle heq
      rw [h1, h2]
    · obtain ⟨h1, h2⟩ := key i₂ i₁ k₂ k₁ hp₂.1 hp₁.1 hle heq.symm
      rw [h1, h2]
  have hcard := Finset.card_le_card_of_injOn φ hmaps hinj
  rw [Finset.card_product, Finset.card_univ, Fintype.card_fin, mul_comm] at hcard
  omega

/-! ### Load bounds for words of a length known to be `10`, `12`, or at least `14` -/

/-- `lem:loads`(i) for a word of length `d = 10`. -/
theorem load_le_four_of_eq_ten {d : ℕ} (hd : 0 < d) (h10 : d = 10) {isSix : Fin d → Bool}
    (hgap : NoUnitGap hd isSix) (hrun : MaxRunLe hd 2 isSix) : sixLoad isSix ≤ 4 := by
  have h1 := two_mul_runStarts_le_nonSix hd hgap
  have h2 := sixLoad_le_mul_runStarts hd hrun
  omega

/-- `lem:loads`(iii) for a word of length `d = 10`. -/
theorem load_le_three_of_eq_ten {d : ℕ} (hd : 0 < d) (h10 : d = 10) {isSix : Fin d → Bool}
    (hgap : NoUnitGap hd isSix) (hrun : MaxRunLe hd 1 isSix) : sixLoad isSix ≤ 3 := by
  have h1 := two_mul_runStarts_le_nonSix hd hgap
  have h2 := sixLoad_le_mul_runStarts hd hrun
  omega

/-- `lem:loads`(iv) for a word of length `d = 12`. -/
theorem load_le_six_of_eq_twelve {d : ℕ} (hd : 0 < d) (h12 : d = 12) {isSix : Fin d → Bool}
    (hgap : NoUnitGap hd isSix) (hrun : MaxRunLe hd 3 isSix) : sixLoad isSix ≤ 6 := by
  have h1 := two_mul_runStarts_le_nonSix hd hgap
  have h2 := sixLoad_le_mul_runStarts hd hrun
  omega

/-- `lem:loads`(ii) for a word of length `d ≥ 10`, with an arbitrary positivity proof. -/
theorem load_le_sub_four {d : ℕ} (hd : 0 < d) (h10 : 10 ≤ d) {isSix : Fin d → Bool}
    (hgap : NoUnitGap hd isSix) (hrun : MaxRunLe hd 6 isSix) : sixLoad isSix ≤ d - 4 :=
  face_load_le_sub_four h10 hgap hrun

/-- `lem:loads3`, first case, for a word of length `d = 10`. -/
theorem load3_le_two_of_eq_ten {d : ℕ} (hd : 0 < d) (h10 : d = 10) {isSix : Fin d → Bool}
    (hgap : NoUnitGap hd isSix) (hgap2 : NoDoubleGap hd isSix) (hrun : MaxRunLe hd 1 isSix) :
    sixLoad isSix ≤ 2 := by
  have h1 := three_mul_runStarts_le_nonSix hd hgap hgap2
  have h2 := sixLoad_le_mul_runStarts hd hrun
  omega

/-- `lem:loads3`, second case, for a word of length `d = 12`. -/
theorem load3_le_six_of_eq_twelve {d : ℕ} (hd : 0 < d) (h12 : d = 12) {isSix : Fin d → Bool}
    (hgap : NoUnitGap hd isSix) (hgap2 : NoDoubleGap hd isSix) (hrun : MaxRunLe hd 3 isSix) :
    sixLoad isSix ≤ 6 := by
  have h1 := three_mul_runStarts_le_nonSix hd hgap hgap2
  have h2 := sixLoad_le_mul_runStarts hd hrun
  omega

/-- `lem:loads3`, third case, for a word of length `d ≥ 14`. -/
theorem load3_le_sub_six {d : ℕ} (hd : 0 < d) (h14 : 14 ≤ d) {isSix : Fin d → Bool}
    (hgap : NoUnitGap hd isSix) (hgap2 : NoDoubleGap hd isSix) (hrun : MaxRunLe hd 6 isSix) :
    sixLoad isSix ≤ d - 6 := by
  have h1 := three_mul_runStarts_le_nonSix hd hgap hgap2
  have h2 := sixLoad_le_mul_runStarts hd hrun
  by_cases hb : (runStarts hd isSix).card ≤ 1
  · omega
  · omega

/-- **Lemma `lem:loads3` (loads with gaps at least 3), as printed.** Let `w` be a cyclic binary
word of length `d` with gaps at least `3` (no isolated `false` between two `true`s and no two
consecutive `false`s between two `true`s) and `h` ones. If `d = 10` and the runs are at most
`1`, then `h ≤ 2`; if `d = 12` and the runs are at most `3`, then `h ≤ 6`; if `d ≥ 14` and the
runs are at most `6`, then `h ≤ d - 6`. -/
theorem paper_word_loads3 :
    (∀ isSix : Fin 10 → Bool, NoUnitGap (by omega : 0 < 10) isSix →
      NoDoubleGap (by omega : 0 < 10) isSix →
      MaxRunLe (by omega : 0 < 10) 1 isSix → sixLoad isSix ≤ 2) ∧
    (∀ isSix : Fin 12 → Bool, NoUnitGap (by omega : 0 < 12) isSix →
      NoDoubleGap (by omega : 0 < 12) isSix →
      MaxRunLe (by omega : 0 < 12) 3 isSix → sixLoad isSix ≤ 6) ∧
    (∀ (d : ℕ) (hd : 14 ≤ d) (isSix : Fin d → Bool), NoUnitGap (by omega : 0 < d) isSix →
      NoDoubleGap (by omega : 0 < d) isSix →
      MaxRunLe (by omega : 0 < d) 6 isSix → sixLoad isSix ≤ d - 6) :=
  ⟨fun _ hg hg2 hr => load3_le_two_of_eq_ten _ rfl hg hg2 hr,
    fun _ hg hg2 hr => load3_le_six_of_eq_twelve _ rfl hg hg2 hr,
    fun _ hd _ hg hg2 hr => load3_le_sub_six _ hd hg hg2 hr⟩

/-- Sharpness of the first case: `1000010000` has gaps at least `3`, runs at most `1` and two
ones. -/
def decagonGap3Word : Fin 10 → Bool :=
  fun i => decide (i.val % 5 = 0)

theorem decagonGap3Word_sharp :
    NoUnitGap (by omega : 0 < 10) decagonGap3Word ∧
      NoDoubleGap (by omega : 0 < 10) decagonGap3Word ∧
      MaxRunLe (by omega : 0 < 10) 1 decagonGap3Word ∧ sixLoad decagonGap3Word = 2 := by
  unfold NoUnitGap NoDoubleGap MaxRunLe
  decide

end ConwayThrackle
