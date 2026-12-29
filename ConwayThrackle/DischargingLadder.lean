/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ConwayThrackle.Basic

import Mathlib.Tactic.Conv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SimpRw

/-!
# Primal-Dual Discharging Ladder, Numerical Face-Load Bounds ($\frac{102}{73}$ & $\frac{21}{16}$), and Cyclic-Walk Load Lemmas

Formalizes the LP ladder, numerical face-load discharging inequalities, one-edge-deletion arithmetic
steps, and cyclic-walk load lemmas for exploratory Theorems 1.1 and 1.3 (outside the 14-theorem
`comparator.json` selection):

1. **All 8 Exact Rational Primal-Dual Regimes ($R_0 \dots R_6$)** with certified zero duality gap
   in `ℚ`:
   - `regimeR0` ($\frac{3}{2}$, Cairns–Nikolayevsky 2000),
   - `regimeR1` ($\frac{7}{5}$, Goddyn–Xu 2017),
   - `regimeR2a` ($\frac{165}{118}$, Fulek–Pach 1-edge LP),
   - `regimeR2b` (**$\frac{102}{73}$**, exact 2-edge LP on Fulek–Pach 2019 Prop. 1 & 2),
   - `regimeR3` ($\frac{39}{28}$, Xu 2021),
   - `regimeR4` ($\frac{18}{13}$, Tóth / Scoppetto Oct 2026),
   - `regimeR5Oct` & `regimeR5HexDec` ($\frac{4}{3}$, Simon / Tomar Oct–Nov 2026, certifying both
     pure-octagon and hex-dec primal extreme points),
   - `regimeR6` (**$\frac{21}{16}$**, $C_8$-free LP),
   plus the strict monotone chain `lp_ladder_strict_chain`.
2. **Theorem 1.1 (`fulek_pach_102_73_bound`, `fulek_pach_planar_102_73_bound`,
   `fulek_pach_general_102_73`)**:
   - For `FulekPachEmbedding` with `1 ≤ E.n`, `fulek_pach_102_73_bound` proves $73 m \le 102 (n - 1)$.
     With `E.chi = 2` and `2 ≤ E.n`, `fulek_pach_planar_102_73_bound` proves $73 m \le 102 (n - 2)$.
     Both use numerical `CellularEmbedding` face-degree data equipped with face-load/rescue counts
     (`sixEdges`, `rescueIn`, `rescueOut`) satisfying the explicit balance and capacity hypotheses.
   - `fulek_pach_exceptional_cases` and `fulek_pach_block_component_induction` verify arithmetic
     for $(6,6)$, $(12,14)$, and block/component sums, and `fulek_pach_general_102_73` is the
     arithmetic one-edge-deletion step deriving $73 m \le 102 n - 29$ from explicit premises
     `4 ≤ n`, `m ≤ m' + 1`, and `73 * m' ≤ 102 * (n - 1)` (supplying `m'` from a triangle-free
     thrackle reduction is outside this file; unrestricted triangle-free graphs such as $K_{4,4}$
     violate $73 m \le 102 (n - 1)$).
3. **Theorem 1.3 (`inter_run_gap_ge_two`, `decagon_load_le_four`, `face_load_le_sub_four`,
   `c8_free_21_16_bound`, `c8_free_general_21_16`, `depth2_octagon_curve`)**:
   - `inter_run_gap_ge_two` proves on Mathlib `SimpleGraph V` that under `¬HasChordedHexagon G`,
     `¬HasDB66Plus1 G`, and the explicit premise that the two $6$-cycles `Q₁, Q₂` are equal or
     vertex-disjoint (`Q₁ = Q₂ ∨ Disjoint (Set.range Q₁.v) (Set.range Q₂.v)`), no non-cycle edge
     joins `Q₁` to `Q₂`, forcing `2 ≤ gapLen` from `1 ≤ gapLen` and the unit-gap implication.
   - `decagon_load_le_four` and `face_load_le_sub_four` prove on cyclic binary walks of length $d$
     that `NoUnitGap` and `MaxRunLe 2` on $d = 10$ force $h_6(F_{10}) \le 4$, and `NoUnitGap` and
     `MaxRunLe 6` on any $d \ge 10$ force $h_6(F_d) \le d - 4$.
   - For `C8FreeEmbedding` with `1 ≤ E.n`, `c8_free_21_16_bound` proves $16 m \le 21 (n - 1)$.
     With `E.chi = 2` and `2 ≤ E.n`, `c8_free_planar_21_16_bound` proves $16 m \le 21 (n - 2)$.
     Both use numerical `CellularEmbedding` face-degree data with `no_octagons` and explicit
     `sixEdges` load bounds `six_balance`, `decagon_load`, `large_face_load`.
     `c8_free_general_21_16` is the arithmetic one-edge-deletion step deriving $16 m \le 21 n - 5$
     from explicit premises `4 ≤ n`, `m ≤ m' + 1`, and `16 * m' ≤ 21 * (n - 1)` (unrestricted
     triangle-free $C_8$-free graphs such as $K_{3,5}$ violate $16 m \le 21 n - 5$), and
     `depth2_octagon_curve` proves $(182 - 16 k_8) m \le (240 - 21 k_8) (n - 1)$ assuming
     `1 ≤ E.n` for a numerical `Depth2Embedding k8` ($0 \le k_8 \le 7$).
-/

@[expose] public section

namespace ConwayThrackle

open Finset

/-! ### Part 1: Exact Rational Primal-Dual LP Ladder ($R_0 \dots R_6$) -/

/-- Euler conversion mapping average face length $\overline{d} > 2$ to slope
$c(\overline{d}) = \frac{\overline{d}}{\overline{d} - 2}$. -/
def cFromDbar (dBar : ℚ) : ℚ :=
  dBar / (dBar - 2)

/-- Certificate of zero duality gap for a depth-1 primal-dual discharging LP over face types
`(d, h)` with transfer weight `alpha` across $6$-edges. -/
structure Depth1LPCert where
  alpha : ℚ
  dBarOpt : ℚ
  cOpt : ℚ
  indepSix : Bool
  admissible : ℕ → ℕ → Prop
  p6 : ℚ
  d1 : ℕ
  h1 : ℕ
  p1 : ℚ
  alpha_nonneg : 0 ≤ alpha
  dBar_gt_two : 2 < dBarOpt
  cOpt_eq : cFromDbar dBarOpt = cOpt
  indep_or_zero : indepSix = true ∨ alpha = 0
  dual_six : dBarOpt ≤ 6 + 6 * alpha
  dual_large : ∀ d h : ℕ, 8 ≤ d → Even d → admissible d h → dBarOpt ≤ (d : ℚ) - (h : ℚ) * alpha
  primal_nonneg : 0 ≤ p6 ∧ 0 ≤ p1
  primal_sum_one : p6 + p1 = 1
  primal_adm : 0 < p1 → 8 ≤ d1 ∧ Even d1 ∧ admissible d1 h1
  primal_balance : indepSix = true → 6 * p6 = (h1 : ℚ) * p1
  primal_obj_eq : 6 * p6 + (d1 : ℚ) * p1 = dBarOpt

/-- General LP weak/strong duality for any `Depth1LPCert`: every feasible face-type distribution
has expected face size $\ge \overline{d}_\star$, matching the certified primal optimum with zero
duality gap. -/
theorem Depth1LPCert.weak_duality (C : Depth1LPCert) {ι : Type*} [Fintype ι]
    (d h : ι → ℕ) (p : ι → ℚ)
    (hp_nonneg : ∀ i, 0 ≤ p i)
    (hp_sum : ∑ i, p i = 1)
    (hface : ∀ i, (d i = 6 ∧ h i = 0) ∨ (8 ≤ d i ∧ Even (d i) ∧ C.admissible (d i) (h i)))
    (hbal : C.indepSix = true →
      ∑ i with d i = 6, 6 * p i ≤ ∑ i with 8 ≤ d i, (h i : ℚ) * p i) :
    C.dBarOpt ≤ ∑ i, (d i : ℚ) * p i := by
  classical
  let netCharge : ι → ℚ := fun i =>
    if d i = 6 then (6 : ℚ) + 6 * C.alpha else (d i : ℚ) - (h i : ℚ) * C.alpha
  have hpt : ∀ i, C.dBarOpt ≤ netCharge i := by
    intro i
    rcases hface i with ⟨hd6, _⟩ | ⟨hd8, hev, hadm⟩
    · simp [netCharge, hd6, C.dual_six]
    · have hne : d i ≠ 6 := by omega
      simp [netCharge, hne]
      exact C.dual_large (d i) (h i) hd8 hev hadm
  have hlower : C.dBarOpt ≤ ∑ i, netCharge i * p i := by
    calc C.dBarOpt = C.dBarOpt * ∑ i, p i := by rw [hp_sum, mul_one]
      _ = ∑ i, C.dBarOpt * p i := Finset.mul_sum _ _ _
      _ ≤ ∑ i, netCharge i * p i :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hpt i) (hp_nonneg i)
  have hupper : ∑ i, netCharge i * p i ≤ ∑ i, (d i : ℚ) * p i := by
    rcases C.indep_or_zero with hind | ha0
    · have hb := hbal hind
      have hpart : ∀ i : ι, d i = 6 ∨ 8 ≤ d i := by
        intro i
        rcases hface i with ⟨hd6, _⟩ | ⟨hd8, _, _⟩
        · exact Or.inl hd6
        · exact Or.inr hd8
      have hdisj : Disjoint (Finset.univ.filter fun i => d i = 6)
          (Finset.univ.filter fun i => 8 ≤ d i) := by
        rw [Finset.disjoint_filter]
        intro i _ h1 h2; omega
      have hunion : (Finset.univ.filter fun i => d i = 6) ∪
          (Finset.univ.filter fun i => 8 ≤ d i) = Finset.univ := by
        ext i
        simp only [mem_union, mem_filter, mem_univ, true_and]
        exact ⟨fun _ => trivial, fun _ => hpart i⟩
      have hsplit : ∑ i, (netCharge i - (d i : ℚ)) * p i =
          C.alpha * (∑ i with d i = 6, 6 * p i - ∑ i with 8 ≤ d i, (h i : ℚ) * p i) := by
        rw [sub_eq_add_neg, mul_add, mul_neg, Finset.mul_sum, Finset.mul_sum,
          ← Finset.sum_neg_distrib]
        conv_lhs => rw [← hunion, Finset.sum_union hdisj]
        congr 1
        · refine Finset.sum_congr rfl fun i hi => ?_
          rw [mem_filter] at hi
          simp [netCharge, hi.2]; ring
        · refine Finset.sum_congr rfl fun i hi => ?_
          rw [mem_filter] at hi
          have hne : d i ≠ 6 := by omega
          simp [netCharge, hne]; ring
      have hdiff_le : ∑ i, (netCharge i - (d i : ℚ)) * p i ≤ 0 := by
        rw [hsplit]
        exact mul_nonpos_of_nonneg_of_nonpos C.alpha_nonneg (sub_nonpos.mpr hb)
      have hsum_sub : ∑ i, netCharge i * p i - ∑ i, (d i : ℚ) * p i =
          ∑ i, (netCharge i - (d i : ℚ)) * p i := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => by ring
      linarith
    · have heq : ∀ i, netCharge i = (d i : ℚ) := by
        intro i
        rcases hface i with ⟨hd6, _⟩ | ⟨hd8, _, _⟩
        · simp [netCharge, hd6, ha0]
        · have hne : d i ≠ 6 := by omega
          simp [netCharge, hne, ha0]
      simp_rw [heq]
      exact le_rfl
  exact le_trans hlower hupper

/-- Regime $R_0$ (Cairns–Nikolayevsky 2000): $d \ge 6$ even, $\alpha = 0, \overline{d}_\star = 6,
c_\star = \frac{3}{2}$. -/
def regimeR0 : Depth1LPCert where
  alpha := 0
  dBarOpt := 6
  cOpt := 3 / 2
  indepSix := false
  admissible := fun d h => h ≤ d
  p6 := 1
  d1 := 8
  h1 := 0
  p1 := 0
  alpha_nonneg := by norm_num
  dBar_gt_two := by norm_num
  cOpt_eq := by norm_num [cFromDbar]
  indep_or_zero := Or.inr rfl
  dual_six := by norm_num
  dual_large := fun d _ hd _ _ => by
    have hdq : (8 : ℚ) ≤ (d : ℚ) := by exact_mod_cast hd
    linarith
  primal_nonneg := by norm_num
  primal_sum_one := by norm_num
  primal_adm := fun hp => by norm_num at hp
  primal_balance := fun h => Bool.noConfusion h
  primal_obj_eq := by norm_num

/-- Regime $R_1$ (Goddyn–Xu 2017): $e_{6,6} = 0, h_6(F_8) \le 6$, $\alpha = \frac{1}{6},
\overline{d}_\star = 7, c_\star = \frac{7}{5}$. -/
def regimeR1 : Depth1LPCert where
  alpha := 1 / 6
  dBarOpt := 7
  cOpt := 7 / 5
  indepSix := true
  admissible := fun d h => h ≤ d ∧ (d = 8 → h ≤ 6)
  p6 := 1 / 2
  d1 := 8
  h1 := 6
  p1 := 1 / 2
  alpha_nonneg := by norm_num
  dBar_gt_two := by norm_num
  cOpt_eq := by norm_num [cFromDbar]
  indep_or_zero := Or.inl rfl
  dual_six := by norm_num
  dual_large := fun d h hd hev ⟨hhd, h8⟩ => by
    by_cases eq8 : d = 8
    · subst eq8
      have hh6 : (h : ℚ) ≤ 6 := by exact_mod_cast h8 rfl
      linarith
    · rcases hev with ⟨k, rfl⟩
      have hd10 : 10 ≤ k + k := by omega
      have hdq : (10 : ℚ) ≤ ((k + k : ℕ) : ℚ) := by exact_mod_cast hd10
      have hhq : (h : ℚ) ≤ ((k + k : ℕ) : ℚ) := by exact_mod_cast hhd
      linarith
  primal_nonneg := by norm_num
  primal_sum_one := by norm_num
  primal_adm := fun _ => ⟨by omega, ⟨4, rfl⟩, by omega, fun _ => le_rfl⟩
  primal_balance := fun _ => by norm_num
  primal_obj_eq := by norm_num

/-- Certificate of zero duality gap for Fulek–Pach depth-2 rescue regimes ($R_{2\text{a}},
R_{2\text{b}}$) with transfer $\alpha$ across $6$-edges and rescue $\beta$ into $(8,6)$-faces. -/
structure FPLPCert where
  kRescue : ℕ
  alpha : ℚ
  beta : ℚ
  dBarOpt : ℚ
  cOpt : ℚ
  p6 : ℚ
  p86 : ℚ
  p85 : ℚ
  alpha_gt_beta : 0 ≤ beta ∧ beta ≤ alpha
  dBar_gt_two : 2 < dBarOpt
  cOpt_eq : cFromDbar dBarOpt = cOpt
  dual_six : 6 + 6 * alpha = dBarOpt
  dual_oct6 : 8 - 6 * alpha + (kRescue : ℚ) * beta = dBarOpt
  dual_oct_le5 : ∀ h : ℕ, h ≤ 5 → dBarOpt ≤ 8 - (h : ℚ) * alpha - (8 - (h : ℚ)) * beta
  dual_ge10 : ∀ d a b : ℕ, 10 ≤ d → a + b ≤ d →
    dBarOpt ≤ (d : ℚ) - (a : ℚ) * alpha - (b : ℚ) * beta
  primal_nonneg : 0 ≤ p6 ∧ 0 ≤ p86 ∧ 0 ≤ p85
  primal_sum_one : p6 + p86 + p85 = 1
  primal_six_bal : 6 * p6 = 6 * p86 + 5 * p85
  primal_rescue_bal : (kRescue : ℚ) * p86 = 3 * p85
  primal_obj_eq : 6 * p6 + 8 * (p86 + p85) = dBarOpt

/-- Regime $R_{2\text{a}}$ (Fulek–Pach 1-edge rescue LP): $(\alpha, \beta) = (\frac{8}{47},
\frac{2}{47}), \overline{d}_\star = \frac{330}{47}, c_\star = \frac{165}{118}$. -/
def regimeR2a : FPLPCert where
  kRescue := 1
  alpha := 8 / 47
  beta := 2 / 47
  dBarOpt := 330 / 47
  cOpt := 165 / 118
  p6 := 23 / 47
  p86 := 18 / 47
  p85 := 6 / 47
  alpha_gt_beta := by norm_num
  dBar_gt_two := by norm_num
  cOpt_eq := by norm_num [cFromDbar]
  dual_six := by norm_num
  dual_oct6 := by norm_num
  dual_oct_le5 := fun h hh => by
    have hq : (h : ℚ) ≤ 5 := by exact_mod_cast hh
    linarith
  dual_ge10 := fun d a b hd hab => by
    have hdq : (10 : ℚ) ≤ (d : ℚ) := by exact_mod_cast hd
    have habq : (a : ℚ) + (b : ℚ) ≤ (d : ℚ) := by exact_mod_cast hab
    have hbq : (0 : ℚ) ≤ (b : ℚ) := Nat.cast_nonneg b
    linarith
  primal_nonneg := by norm_num
  primal_sum_one := by norm_num
  primal_six_bal := by norm_num
  primal_rescue_bal := by norm_num
  primal_obj_eq := by norm_num

/-- Regime $R_{2\text{b}}$ (**Fulek–Pach Prop. 2 exact 2-edge LP**): $(\alpha, \beta) =
(\frac{5}{29}, \frac{1}{29}), \overline{d}_\star = \frac{204}{29}, c_\star = \frac{102}{73}$. -/
def regimeR2b : FPLPCert where
  kRescue := 2
  alpha := 5 / 29
  beta := 1 / 29
  dBarOpt := 204 / 29
  cOpt := 102 / 73
  p6 := 14 / 29
  p86 := 9 / 29
  p85 := 6 / 29
  alpha_gt_beta := by norm_num
  dBar_gt_two := by norm_num
  cOpt_eq := by norm_num [cFromDbar]
  dual_six := by norm_num
  dual_oct6 := by norm_num
  dual_oct_le5 := fun h hh => by
    have hq : (h : ℚ) ≤ 5 := by exact_mod_cast hh
    linarith
  dual_ge10 := fun d a b hd hab => by
    have hdq : (10 : ℚ) ≤ (d : ℚ) := by exact_mod_cast hd
    have habq : (a : ℚ) + (b : ℚ) ≤ (d : ℚ) := by exact_mod_cast hab
    have hbq : (0 : ℚ) ≤ (b : ℚ) := Nat.cast_nonneg b
    linarith
  primal_nonneg := by norm_num
  primal_sum_one := by norm_num
  primal_six_bal := by norm_num
  primal_rescue_bal := by norm_num
  primal_obj_eq := by norm_num

/-- Regime $R_3$ (Xu 2021): $e_{6,6} = 0, h_6(F_8) \le 5$, $\alpha = \frac{2}{11},
\overline{d}_\star = \frac{78}{11}, c_\star = \frac{39}{28}$. -/
def regimeR3 : Depth1LPCert where
  alpha := 2 / 11
  dBarOpt := 78 / 11
  cOpt := 39 / 28
  indepSix := true
  admissible := fun d h => h ≤ d ∧ (d = 8 → h ≤ 5)
  p6 := 5 / 11
  d1 := 8
  h1 := 5
  p1 := 6 / 11
  alpha_nonneg := by norm_num
  dBar_gt_two := by norm_num
  cOpt_eq := by norm_num [cFromDbar]
  indep_or_zero := Or.inl rfl
  dual_six := by norm_num
  dual_large := fun d h _ hev ⟨hhd, h8⟩ => by
    by_cases eq8 : d = 8
    · subst eq8
      have hh5 : (h : ℚ) ≤ 5 := by exact_mod_cast h8 rfl
      linarith
    · rcases hev with ⟨k, rfl⟩
      have hd10 : 10 ≤ k + k := by omega
      have hdq : (10 : ℚ) ≤ ((k + k : ℕ) : ℚ) := by exact_mod_cast hd10
      have hhq : (h : ℚ) ≤ ((k + k : ℕ) : ℚ) := by exact_mod_cast hhd
      linarith
  primal_nonneg := by norm_num
  primal_sum_one := by norm_num
  primal_adm := fun _ => ⟨by omega, ⟨4, rfl⟩, by omega, fun _ => le_rfl⟩
  primal_balance := fun _ => by norm_num
  primal_obj_eq := by norm_num

/-- Regime $R_4$ (Tóth / Scoppetto Oct 2026): $e_{6,6} = 0, h_6(F_8) \le 4$,
$\alpha = \frac{1}{5}, \overline{d}_\star = \frac{36}{5}, c_\star = \frac{18}{13}$. -/
def regimeR4 : Depth1LPCert where
  alpha := 1 / 5
  dBarOpt := 36 / 5
  cOpt := 18 / 13
  indepSix := true
  admissible := fun d h => h ≤ d ∧ (d = 8 → h ≤ 4)
  p6 := 2 / 5
  d1 := 8
  h1 := 4
  p1 := 3 / 5
  alpha_nonneg := by norm_num
  dBar_gt_two := by norm_num
  cOpt_eq := by norm_num [cFromDbar]
  indep_or_zero := Or.inl rfl
  dual_six := by norm_num
  dual_large := fun d h _ hev ⟨hhd, h8⟩ => by
    by_cases eq8 : d = 8
    · subst eq8
      have hh4 : (h : ℚ) ≤ 4 := by exact_mod_cast h8 rfl
      linarith
    · rcases hev with ⟨k, rfl⟩
      have hd10 : 10 ≤ k + k := by omega
      have hdq : (10 : ℚ) ≤ ((k + k : ℕ) : ℚ) := by exact_mod_cast hd10
      have hhq : (h : ℚ) ≤ ((k + k : ℕ) : ℚ) := by exact_mod_cast hhd
      linarith
  primal_nonneg := by norm_num
  primal_sum_one := by norm_num
  primal_adm := fun _ => ⟨by omega, ⟨4, rfl⟩, by omega, fun _ => le_rfl⟩
  primal_balance := fun _ => by norm_num
  primal_obj_eq := by norm_num

/-- Regime $R_{5\text{a}}$ (Simon / Tomar Oct–Nov 2026, pure-octagon primal witness):
$h_6(F_8) = 0, h_6(F_{10}) \le 6$, $\alpha = \frac{1}{3}, \overline{d}_\star = 8,
c_\star = \frac{4}{3}$ with $p_{8,0} = 1$. -/
def regimeR5Oct : Depth1LPCert where
  alpha := 1 / 3
  dBarOpt := 8
  cOpt := 4 / 3
  indepSix := true
  admissible := fun d h => h ≤ d ∧ (d = 8 → h = 0) ∧ (d = 10 → h ≤ 6)
  p6 := 0
  d1 := 8
  h1 := 0
  p1 := 1
  alpha_nonneg := by norm_num
  dBar_gt_two := by norm_num
  cOpt_eq := by norm_num [cFromDbar]
  indep_or_zero := Or.inl rfl
  dual_six := by norm_num
  dual_large := fun d h _ hev ⟨hhd, h8, h10⟩ => by
    by_cases eq8 : d = 8
    · subst eq8
      rw [h8 rfl]; norm_num
    · by_cases eq10 : d = 10
      · subst eq10
        have hh6 : (h : ℚ) ≤ 6 := by exact_mod_cast h10 rfl
        linarith
      · rcases hev with ⟨k, rfl⟩
        have hd12 : 12 ≤ k + k := by omega
        have hdq : (12 : ℚ) ≤ ((k + k : ℕ) : ℚ) := by exact_mod_cast hd12
        have hhq : (h : ℚ) ≤ ((k + k : ℕ) : ℚ) := by exact_mod_cast hhd
        linarith
  primal_nonneg := by norm_num
  primal_sum_one := by norm_num
  primal_adm := fun _ => ⟨by omega, ⟨4, rfl⟩, by omega, fun _ => rfl, fun h => by omega⟩
  primal_balance := fun _ => by norm_num
  primal_obj_eq := by norm_num

/-- Regime $R_{5\text{b}}$ (Simon / Tomar Oct–Nov 2026, hex-dec primal witness):
$h_6(F_8) = 0, h_6(F_{10}) \le 6$, $\alpha = \frac{1}{3}, \overline{d}_\star = 8,
c_\star = \frac{4}{3}$ with $(p_6, p_{10,6}) = (\frac{1}{2}, \frac{1}{2})$. -/
def regimeR5HexDec : Depth1LPCert where
  alpha := 1 / 3
  dBarOpt := 8
  cOpt := 4 / 3
  indepSix := true
  admissible := fun d h => h ≤ d ∧ (d = 8 → h = 0) ∧ (d = 10 → h ≤ 6)
  p6 := 1 / 2
  d1 := 10
  h1 := 6
  p1 := 1 / 2
  alpha_nonneg := by norm_num
  dBar_gt_two := by norm_num
  cOpt_eq := by norm_num [cFromDbar]
  indep_or_zero := Or.inl rfl
  dual_six := by norm_num
  dual_large := regimeR5Oct.dual_large
  primal_nonneg := by norm_num
  primal_sum_one := by norm_num
  primal_adm := fun _ => ⟨by omega, ⟨5, rfl⟩, by omega, fun h => by omega, fun _ => le_rfl⟩
  primal_balance := fun _ => by norm_num
  primal_obj_eq := by norm_num

/-- Regime $R_6$ (**$C_8$-free LP**): $p_8 = 0, h_6(F_{10}) \le 4, h_6(F_d) \le d - 4$,
$\alpha = \frac{2}{5}, \overline{d}_\star = \frac{42}{5}, c_\star = \frac{21}{16}$. -/
def regimeR6 : Depth1LPCert where
  alpha := 2 / 5
  dBarOpt := 42 / 5
  cOpt := 21 / 16
  indepSix := true
  admissible := fun d h => d ≠ 8 ∧ (d = 10 → h ≤ 4) ∧ (12 ≤ d → h ≤ d - 4)
  p6 := 2 / 5
  d1 := 10
  h1 := 4
  p1 := 3 / 5
  alpha_nonneg := by norm_num
  dBar_gt_two := by norm_num
  cOpt_eq := by norm_num [cFromDbar]
  indep_or_zero := Or.inl rfl
  dual_six := by norm_num
  dual_large := fun d h hd hev ⟨hne8, h10, hge12⟩ => by
    by_cases eq10 : d = 10
    · subst eq10
      have hh4 : (h : ℚ) ≤ 4 := by exact_mod_cast h10 rfl
      linarith
    · rcases hev with ⟨k, rfl⟩
      have hd12 : 12 ≤ k + k := by omega
      have hhk : h ≤ k + k - 4 := hge12 hd12
      have hdq : (12 : ℚ) ≤ ((k + k : ℕ) : ℚ) := by exact_mod_cast hd12
      have hhq : (h : ℚ) ≤ ((k + k : ℕ) : ℚ) - 4 := by
        have hsub : ((k + k - 4 : ℕ) : ℚ) = ((k + k : ℕ) : ℚ) - 4 := by
          rw [Nat.cast_sub (by omega)]; norm_num
        rw [← hsub]
        exact_mod_cast hhk
      linarith
  primal_nonneg := by norm_num
  primal_sum_one := by norm_num
  primal_adm := fun _ => ⟨by omega, ⟨5, rfl⟩, by omega, fun _ => le_rfl, fun h => by omega⟩
  primal_balance := fun _ => by norm_num
  primal_obj_eq := by norm_num

/-- Strict monotone improvement across the entire 8-regime LP ladder (and Fulek–Pach's published
$\frac{337}{241}$). -/
theorem lp_ladder_strict_chain :
    regimeR6.cOpt < regimeR5Oct.cOpt ∧
    regimeR5Oct.cOpt < regimeR4.cOpt ∧
    regimeR4.cOpt < regimeR3.cOpt ∧
    regimeR3.cOpt < regimeR2b.cOpt ∧
    regimeR2b.cOpt < regimeR2a.cOpt ∧
    regimeR2a.cOpt < (337 : ℚ) / 241 ∧
    (337 : ℚ) / 241 < regimeR1.cOpt ∧
    regimeR1.cOpt < regimeR0.cOpt := by
  simp only [regimeR6, regimeR5Oct, regimeR4, regimeR3, regimeR2b, regimeR2a, regimeR1, regimeR0]
  norm_num

/-! ### Part 2: Theorem 1.1 — Combinatorial Discharging Bound $73 m \le 102 (n - 1)$ -/

/-- Numerical face-degree/face-load relaxation extending `CellularEmbedding` with scalar counts
`sixEdges`, `rescueIn`, `rescueOut` modeling the balance and capacity inequalities extracted from
Fulek & Pach (2019, `arXiv:1708.08037`, Propositions 1 & 2):
- `six_face_clean` and `six_balance` ($\sum_{d=6} 6 \le \sum_{d \ge 8} \mathrm{sixEdges}$),
- `oct_load_le_six` ($h_6(F) \le 6$ for $d(F) = 8$),
- `oct_six_rescue` ($\mathrm{rescueIn}(F) \ge 2$ and $\mathrm{rescueOut}(F) = 0$ for $(8, 6)$-faces),
- `non_oct_six_cap` and `rescue_balance`.
Extracting such numerical data from a topological thrackle drawing is outside this file. -/
structure FulekPachEmbedding extends CellularEmbedding where
  sixEdges : Face → ℕ
  rescueIn : Face → ℕ
  rescueOut : Face → ℕ
  six_face_clean : ∀ f, faceDeg f = 6 → sixEdges f = 0 ∧ rescueIn f = 0 ∧ rescueOut f = 0
  six_balance :
    ∑ f with faceDeg f = 6, 6 ≤ ∑ f with 8 ≤ faceDeg f, sixEdges f
  oct_load_le_six : ∀ f, faceDeg f = 8 → sixEdges f ≤ 6
  oct_six_rescue : ∀ f, faceDeg f = 8 → sixEdges f = 6 → 2 ≤ rescueIn f ∧ rescueOut f = 0
  non_oct_six_cap : ∀ f, 8 ≤ faceDeg f → ¬(faceDeg f = 8 ∧ sixEdges f = 6) →
    rescueIn f = 0 ∧ sixEdges f + rescueOut f ≤ faceDeg f
  rescue_balance : ∑ f, rescueIn f ≤ ∑ f, rescueOut f

/-- Integer-scaled final charge (`29 * d(F)` initial, `5` per $6$-edge, `1` per rescue edge) for
Theorem 1.1. -/
def fpFinalCharge (E : FulekPachEmbedding) (f : E.Face) : ℤ :=
  if E.faceDeg f = 6 then 204
  else (29 * E.faceDeg f : ℤ) - 5 * (E.sixEdges f : ℤ) + (E.rescueIn f : ℤ) - (E.rescueOut f : ℤ)

theorem fpFinalCharge_ge_204 (E : FulekPachEmbedding) (f : E.Face) :
    (204 : ℤ) ≤ fpFinalCharge E f := by
  unfold fpFinalCharge
  by_cases hd6 : E.faceDeg f = 6
  · simp [hd6]
  · simp only [hd6, ↓reduceIte]
    have hge6 := E.face_ge_six f
    have hev := E.face_even f
    have hd8 : 8 ≤ E.faceDeg f := by
      rcases hev with ⟨k, hk⟩; omega
    by_cases hoct6 : E.faceDeg f = 8 ∧ E.sixEdges f = 6
    · obtain ⟨hd, hs⟩ := hoct6
      obtain ⟨hr_in, hr_out⟩ := E.oct_six_rescue f hd hs
      rw [hd, hs, hr_out]
      omega
    · obtain ⟨hr_in, hcap⟩ := E.non_oct_six_cap f hd8 hoct6
      rw [hr_in]
      by_cases hd_eq8 : E.faceDeg f = 8
      · have hs6 := E.oct_load_le_six f hd_eq8
        have hs5 : E.sixEdges f ≤ 5 := by omega
        omega
      · have hd10 : 10 ≤ E.faceDeg f := by
          rcases hev with ⟨k, hk⟩; omega
        omega

theorem fulek_pach_scaled_charge_bound (E : FulekPachEmbedding) :
    204 * Fintype.card E.Face ≤ 58 * E.m := by
  have hlower : (204 * Fintype.card E.Face : ℤ) ≤ ∑ f : E.Face, fpFinalCharge E f := by
    rw [← Finset.card_univ, mul_comm (204 : ℤ), ← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum fun f _ => fpFinalCharge_ge_204 E f
  have hpart : ∀ f : E.Face, E.faceDeg f = 6 ∨ 8 ≤ E.faceDeg f := by
    intro f
    have h6 := E.face_ge_six f
    rcases E.face_even f with ⟨k, hk⟩
    omega
  have hdisj : Disjoint (Finset.univ.filter fun f : E.Face => E.faceDeg f = 6)
      (Finset.univ.filter fun f : E.Face => 8 ≤ E.faceDeg f) := by
    rw [Finset.disjoint_filter]
    intro f _ h1 h2; omega
  have hunion : (Finset.univ.filter fun f : E.Face => E.faceDeg f = 6) ∪
      (Finset.univ.filter fun f : E.Face => 8 ≤ E.faceDeg f) = Finset.univ := by
    ext f
    simp only [mem_union, mem_filter, mem_univ, true_and]
    exact ⟨fun _ => trivial, fun _ => hpart f⟩
  have hsum_eq : ∑ f : E.Face, fpFinalCharge E f =
      (29 : ℤ) * (∑ f : E.Face, (E.faceDeg f : ℤ)) +
      (5 : ℤ) * ((∑ f with E.faceDeg f = 6, (6 : ℤ)) -
        ∑ f with 8 ≤ E.faceDeg f, (E.sixEdges f : ℤ)) +
      ((∑ f : E.Face, (E.rescueIn f : ℤ)) - ∑ f : E.Face, (E.rescueOut f : ℤ)) := by
    have h1 : ∑ f : E.Face, fpFinalCharge E f =
        ∑ f with E.faceDeg f = 6, fpFinalCharge E f +
        ∑ f with 8 ≤ E.faceDeg f, fpFinalCharge E f := by
      conv_lhs => rw [← hunion, Finset.sum_union hdisj]
    have h2 : ∑ f : E.Face, (E.faceDeg f : ℤ) =
        ∑ f with E.faceDeg f = 6, (E.faceDeg f : ℤ) +
        ∑ f with 8 ≤ E.faceDeg f, (E.faceDeg f : ℤ) := by
      conv_lhs => rw [← hunion, Finset.sum_union hdisj]
    have h3 : ∑ f : E.Face, (E.rescueIn f : ℤ) =
        ∑ f with E.faceDeg f = 6, (E.rescueIn f : ℤ) +
        ∑ f with 8 ≤ E.faceDeg f, (E.rescueIn f : ℤ) := by
      conv_lhs => rw [← hunion, Finset.sum_union hdisj]
    have h4 : ∑ f : E.Face, (E.rescueOut f : ℤ) =
        ∑ f with E.faceDeg f = 6, (E.rescueOut f : ℤ) +
        ∑ f with 8 ≤ E.faceDeg f, (E.rescueOut f : ℤ) := by
      conv_lhs => rw [← hunion, Finset.sum_union hdisj]
    have h6_deg : ∑ f with E.faceDeg f = 6, (E.faceDeg f : ℤ) =
        ∑ f with E.faceDeg f = 6, (6 : ℤ) := by
      refine Finset.sum_congr rfl fun f hf => ?_
      rw [mem_filter] at hf; simp [hf.2]
    have h6_in : ∑ f with E.faceDeg f = 6, (E.rescueIn f : ℤ) = 0 := by
      refine Finset.sum_eq_zero fun f hf => ?_
      rw [mem_filter] at hf
      simp [(E.six_face_clean f hf.2).2.1]
    have h6_out : ∑ f with E.faceDeg f = 6, (E.rescueOut f : ℤ) = 0 := by
      refine Finset.sum_eq_zero fun f hf => ?_
      rw [mem_filter] at hf
      simp [(E.six_face_clean f hf.2).2.2]
    have h6_fp : ∑ f with E.faceDeg f = 6, fpFinalCharge E f =
        ∑ f with E.faceDeg f = 6, (204 : ℤ) := by
      refine Finset.sum_congr rfl fun f hf => ?_
      rw [mem_filter] at hf; simp [fpFinalCharge, hf.2]
    have h8_fp : ∑ f with 8 ≤ E.faceDeg f, fpFinalCharge E f =
        (29 : ℤ) * (∑ f with 8 ≤ E.faceDeg f, (E.faceDeg f : ℤ)) -
        (5 : ℤ) * (∑ f with 8 ≤ E.faceDeg f, (E.sixEdges f : ℤ)) +
        (∑ f with 8 ≤ E.faceDeg f, (E.rescueIn f : ℤ)) -
        (∑ f with 8 ≤ E.faceDeg f, (E.rescueOut f : ℤ)) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
        ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun f hf => ?_
      rw [mem_filter] at hf
      have hne : E.faceDeg f ≠ 6 := by omega
      simp [fpFinalCharge, hne]
    have h204 : ∑ f with E.faceDeg f = 6, (204 : ℤ) =
        (34 : ℤ) * ∑ f with E.faceDeg f = 6, (6 : ℤ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun _ _ => by norm_num
    rw [h1, h6_fp, h8_fp, h2, h6_deg, h3, h6_in, h4, h6_out, h204]
    ring
  have hsix_z : ∑ f with E.faceDeg f = 6, (6 : ℤ) ≤
      ∑ f with 8 ≤ E.faceDeg f, (E.sixEdges f : ℤ) := by
    exact_mod_cast E.six_balance
  have hres_z : ∑ f : E.Face, (E.rescueIn f : ℤ) ≤ ∑ f : E.Face, (E.rescueOut f : ℤ) := by
    exact_mod_cast E.rescue_balance
  have hhand_z : ∑ f : E.Face, (E.faceDeg f : ℤ) = 2 * (E.m : ℤ) := by
    exact_mod_cast E.handshaking
  have hupper : ∑ f : E.Face, fpFinalCharge E f ≤ 58 * (E.m : ℤ) := by
    rw [hsum_eq, hhand_z]
    linarith
  exact_mod_cast le_trans hlower hupper

/-- **Theorem 1.1 (`fulek_pach_102_73_bound`)**: For any numerical face-load relaxation
`E : FulekPachEmbedding` with `1 ≤ E.n`, proves $73 m \le 102 (n - 1)$ directly from the
`FulekPachEmbedding` axioms (`six_balance`, `oct_load_le_six`, `oct_six_rescue`,
`non_oct_six_cap`, `rescue_balance`, and Euler's identity). -/
theorem fulek_pach_102_73_bound (E : FulekPachEmbedding) (hn : 1 ≤ E.n) :
    73 * E.m ≤ 102 * (E.n - 1) := by
  have hcharge := fulek_pach_scaled_charge_bound E
  have hraw := E.toCellularEmbedding.edge_bound_of_scaled_charge
    (P := 29) (Q := 204) hn (by omega) hcharge
  omega

/-- Spherical ($\chi = 2$) Theorem 1.1 corollary: $73 m \le 102 (n - 2)$. -/
theorem fulek_pach_planar_102_73_bound (E : FulekPachEmbedding)
    (hchi : E.chi = 2) (hn : 2 ≤ E.n) :
    73 * E.m ≤ 102 * (E.n - 2) := by
  have hcharge := fulek_pach_scaled_charge_bound E
  have hraw := E.toCellularEmbedding.planar_edge_bound_of_scaled_charge
    (P := 29) (Q := 204) hchi hn (by omega) hcharge
  omega

/-- Exceptional base cases ($C_6$ with $n = m = 6$, and Fulek–Pach Proposition 2's unique
double-$(8,6)$ graph with $n = 12, m = 14$) both strictly satisfy $73 m \le 102 (n - 1)$. -/
theorem fulek_pach_exceptional_cases :
    73 * 6 ≤ 102 * (6 - 1) ∧ 73 * 14 ≤ 102 * (12 - 1) := by
  omega

/-- Cut-vertex ($1$-sum) and disconnected component additivity for $73 m \le 102 (n - 1)$. -/
theorem fulek_pach_block_component_induction {n₁ m₁ n₂ m₂ : ℕ}
    (hn₁ : 1 ≤ n₁) (hn₂ : 1 ≤ n₂)
    (hb₁ : 73 * m₁ ≤ 102 * (n₁ - 1)) (hb₂ : 73 * m₂ ≤ 102 * (n₂ - 1)) :
    73 * (m₁ + m₂) ≤ 102 * (n₁ + n₂ - 1 - 1) ∧
    73 * (m₁ + m₂) ≤ 102 * (n₁ + n₂ - 1) := by
  omega

/-- **Theorem 1.1 One-Edge-Deletion Arithmetic Step (`fulek_pach_general_102_73`)**: Given explicit
premises `hn : 4 ≤ n`, `hdel : m ≤ m' + 1`, and the assumed edge-deleted bound
`htf : 73 * m' ≤ 102 * (n - 1)`, proves $73 m \le 102 n - 29$ and in `ℚ`,
$m \le \frac{102 n - 29}{73} < \frac{102}{73} n$. Establishing `htf` for an edge-deleted thrackle
is outside this lemma (unrestricted triangle-free graphs such as $K_{4,4}$ violate `htf`). -/
theorem fulek_pach_general_102_73 {n m m' : ℕ}
    (hn : 4 ≤ n) (hdel : m ≤ m' + 1) (htf : 73 * m' ≤ 102 * (n - 1)) :
    73 * m ≤ 102 * n - 29 ∧
    (m : ℚ) ≤ (102 * (n : ℚ) - 29) / 73 ∧
    (102 * (n : ℚ) - 29) / 73 < (102 / 73) * (n : ℚ) := by
  have hnat : 73 * m ≤ 102 * n - 29 := by omega
  refine ⟨hnat, ?_, by linarith⟩
  rw [le_div_iff₀ (by norm_num : (0 : ℚ) < 73)]
  have hcast : (73 : ℚ) * (m : ℚ) ≤ ((102 * n - 29 : ℕ) : ℚ) := by exact_mod_cast hnat
  have hsub : ((102 * n - 29 : ℕ) : ℚ) = 102 * (n : ℚ) - 29 := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  linarith

/-- Hypothesis-satisfiability witness for `FulekPachEmbedding` (numerical `cellularC5RP2` data:
single $10$-face). -/
def fulekPachWitnessRP2 : FulekPachEmbedding where
  toCellularEmbedding := cellularC5RP2
  sixEdges := fun _ => 0
  rescueIn := fun _ => 0
  rescueOut := fun _ => 0
  six_face_clean := fun _ h => by simp [cellularC5RP2] at h
  six_balance := by decide
  oct_load_le_six := fun _ h => by simp [cellularC5RP2] at h
  oct_six_rescue := fun _ h _ => by simp [cellularC5RP2] at h
  non_oct_six_cap := fun _ _ _ => ⟨rfl, by simp [cellularC5RP2]⟩
  rescue_balance := by decide

/-! ### Part 3: Theorem 1.3(1) — Inter-Run Gap $\ge 2$ & Cyclic Facial Walk Load Bounds -/

section HexRunCombinatorics

variable {V : Type*} (G : SimpleGraph V)

/-- An embedded simple $6$-cycle in `G : SimpleGraph V`. -/
structure HexCycle where
  v : Fin 6 ↪ V
  adj_step : ∀ i : Fin 6, G.Adj (v i) (v ⟨(i.val + 1) % 6, Nat.mod_lt _ (by omega)⟩)

/-- Edge set of a `HexCycle`. -/
def HexCycle.edgeSet (Q : HexCycle G) : Set (Sym2 V) :=
  {e | ∃ i : Fin 6, e = s(Q.v i, Q.v ⟨(i.val + 1) % 6, Nat.mod_lt _ (by omega)⟩)}

/-- `G` contains a $6$-cycle with a chord ($n = 6, m = 7$). -/
def HasChordedHexagon : Prop :=
  ∃ (Q : HexCycle G) (i j : Fin 6),
    G.Adj (Q.v i) (Q.v j) ∧ (i.val + 1) % 6 ≠ j.val ∧ (j.val + 1) % 6 ≠ i.val

/-- `G` contains the proper dumbbell $\mathrm{DB}(6, 6, +1)$ ($n = 12, m = 13$): two vertex-disjoint
$6$-cycles joined by an edge. -/
def HasDB66Plus1 : Prop :=
  ∃ (Q₁ Q₂ : HexCycle G) (i j : Fin 6),
    Disjoint (Set.range Q₁.v) (Set.range Q₂.v) ∧ G.Adj (Q₁.v i) (Q₂.v j)

/-- **Theorem 1.3(1a) (`inter_run_gap_ge_two`)**: In any simple graph `G` containing neither a
chorded $6$-cycle nor $\mathrm{DB}(6,6,+1)$, if two $6$-cycles `Q₁, Q₂` are either equal or
vertex-disjoint, no non-cycle edge `s(u, w) ∉ Q₁.edgeSet ∪ Q₂.edgeSet` can join `Q₁` directly to
`Q₂`; hence any positive-length non-$6$-edge gap walk between $6$-runs has length $\ge 2$. -/
theorem inter_run_gap_ge_two
    (hchord : ¬ HasChordedHexagon G) (hdb : ¬ HasDB66Plus1 G)
    {Q₁ Q₂ : HexCycle G}
    (hdisj : Q₁ = Q₂ ∨ Disjoint (Set.range Q₁.v) (Set.range Q₂.v))
    {i j : Fin 6} {gapLen : ℕ}
    (hpos : 1 ≤ gapLen)
    (hunit_imp : gapLen = 1 →
      G.Adj (Q₁.v i) (Q₂.v j) ∧ s(Q₁.v i, Q₂.v j) ∉ Q₁.edgeSet ∪ Q₂.edgeSet) :
    2 ≤ gapLen := by
  by_contra hlt
  have hg1 : gapLen = 1 := by omega
  obtain ⟨hadj, hnot_edge⟩ := hunit_imp hg1
  rcases hdisj with rfl | hvd
  · apply hchord
    refine ⟨Q₁, i, j, hadj, ?_, ?_⟩
    · intro hij
      apply hnot_edge
      left
      refine ⟨i, ?_⟩
      have hj_eq : j = ⟨(i.val + 1) % 6, Nat.mod_lt _ (by omega)⟩ := Fin.ext hij.symm
      rw [hj_eq]
    · intro hji
      apply hnot_edge
      left
      refine ⟨j, ?_⟩
      have hi_eq : i = ⟨(j.val + 1) % 6, Nat.mod_lt _ (by omega)⟩ := Fin.ext hji.symm
      rw [hi_eq, Sym2.eq_swap]
  · exact hdb ⟨Q₁, Q₂, i, j, hvd, hadj⟩

end HexRunCombinatorics

theorem cycNext_cycPrev {d : ℕ} (hd : 0 < d) (i : Fin d) :
    cycNext hd (cycPrev hd i) = i := by
  ext
  simp only [cycNext, cycPrev]
  have hi : i.val < d := i.isLt
  by_cases h0 : i.val = 0
  · have hlt0 : d - 1 < d := by omega
    have heq : (0 + d - 1) % d + 1 = d := by
      rw [Nat.zero_add, Nat.mod_eq_of_lt hlt0]
      omega
    rw [h0, heq, Nat.mod_self]
  · have hlt : i.val - 1 < d := by omega
    have heq : i.val + d - 1 = (i.val - 1) + d := by omega
    rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt hlt]
    have h1 : i.val - 1 + 1 = i.val := by omega
    rw [h1, Nat.mod_eq_of_lt hi]

theorem cycPrev_cycNext {d : ℕ} (hd : 0 < d) (i : Fin d) :
    cycPrev hd (cycNext hd i) = i := by
  ext
  simp only [cycPrev, cycNext]
  have hi : i.val < d := i.isLt
  by_cases hlast : i.val + 1 = d
  · have hmod : (i.val + 1) % d = 0 := by rw [hlast, Nat.mod_self]
    rw [hmod, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
    omega
  · have hlt : i.val + 1 < d := by omega
    rw [Nat.mod_eq_of_lt hlt]
    have heq : i.val + 1 + d - 1 = i.val + d := by omega
    rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt hi]

theorem cycPrev_injective {d : ℕ} (hd : 0 < d) : Function.Injective (cycPrev hd) := by
  intro a b hab
  have := congrArg (cycNext hd) hab
  rwa [cycNext_cycPrev, cycNext_cycPrev] at this

theorem cycShift_zero {d : ℕ} (hd : 0 < d) (i : Fin d) :
    cycShift hd i 0 = i := by
  ext
  simp [cycShift, Nat.mod_eq_of_lt i.isLt]

theorem cycShift_succ {d : ℕ} (hd : 0 < d) (i : Fin d) (k : ℕ) :
    cycShift hd i (k + 1) = cycNext hd (cycShift hd i k) := by
  ext
  simp only [cycShift, cycNext]
  rw [Nat.add_mod ((i.val + k) % d) 1 d, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]

theorem cycShift_iterate_prev {d : ℕ} (hd : 0 < d) (k : Fin d) :
    ∀ m s : ℕ, s ≤ m → cycShift hd ((cycPrev hd)^[m] k) s = (cycPrev hd)^[m - s] k
  | m, 0, _ => by simp [cycShift_zero]
  | m + 1, s + 1, hs => by
    have h1 : (cycPrev hd)^[m + 1] k = (cycPrev hd)^[m] (cycPrev hd k) := rfl
    rw [cycShift_succ, h1, cycShift_iterate_prev hd (cycPrev hd k) m s (by omega)]
    have hsub : m + 1 - (s + 1) = m - s := by omega
    rw [← Function.iterate_succ_apply (cycPrev hd) (m - s) k,
      Function.iterate_succ_apply' (cycPrev hd) (m - s) k, cycNext_cycPrev, hsub]

/-- Starting indices of maximal `true`-runs (`false → true` transitions). -/
def runStarts {d : ℕ} (hd : 0 < d) (isSix : Fin d → Bool) : Finset (Fin d) :=
  Finset.univ.filter fun i : Fin d => isSix (cycPrev hd i) = false ∧ isSix i = true

/-- Run-gap injection: under `NoUnitGap`, each `i ∈ runStarts` is preceded by two distinct `false`
positions `cycPrev i` and `cycPrev (cycPrev i)` that are pairwise disjoint across `runStarts`,
proving `2 * |runStarts| ≤ d - sixLoad`. -/
theorem two_mul_runStarts_le_nonSix {d : ℕ} (hd : 0 < d) {isSix : Fin d → Bool}
    (hgap : NoUnitGap hd isSix) :
    2 * (runStarts hd isSix).card ≤ d - sixLoad isSix := by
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
  let φ : Fin d × Bool → Fin d := fun p =>
    if p.2 then cycPrev hd p.1 else cycPrev hd (cycPrev hd p.1)
  have hmaps : ∀ p ∈ runStarts hd isSix ×ˢ (Finset.univ : Finset Bool), φ p ∈ nonSix := by
    rintro ⟨i, b⟩ hp
    rw [mem_product] at hp
    have hi := (mem_filter.mp hp.1).2
    rw [mem_filter]
    refine ⟨mem_univ _, ?_⟩
    cases b
    · simp only [φ, Bool.false_eq_true, ↓reduceIte]
      by_contra htrue
      simp only [Bool.not_eq_false] at htrue
      refine hgap (cycPrev hd i) ⟨htrue, hi.1, ?_⟩
      rw [cycNext_cycPrev]
      exact hi.2
    · simp [φ, hi.1]
  have hinj : Set.InjOn φ ↑(runStarts hd isSix ×ˢ (Finset.univ : Finset Bool)) := by
    rintro ⟨i₁, b₁⟩ hp₁ ⟨i₂, b₂⟩ hp₂ heq
    rw [mem_coe, mem_product] at hp₁ hp₂
    have hi₁ := (mem_filter.mp hp₁.1).2
    have hi₂ := (mem_filter.mp hp₂.1).2
    cases b₁ <;> cases b₂
    · simp only [φ, Bool.false_eq_true, ↓reduceIte] at heq
      exact Prod.ext (cycPrev_injective hd (cycPrev_injective hd heq)) rfl
    · simp only [φ, Bool.false_eq_true, ↓reduceIte] at heq
      have hprev := cycPrev_injective hd heq
      have : isSix (cycPrev hd i₁) = isSix i₂ := congrArg isSix hprev
      rw [hi₁.1, hi₂.2] at this
      exact Bool.noConfusion this
    · simp only [φ, Bool.false_eq_true, ↓reduceIte] at heq
      have hprev := cycPrev_injective hd heq
      have : isSix i₁ = isSix (cycPrev hd i₂) := congrArg isSix hprev
      rw [hi₁.2, hi₂.1] at this
      exact Bool.noConfusion this
    · simp only [φ, ↓reduceIte] at heq
      exact Prod.ext (cycPrev_injective hd heq) rfl
  have hcard := Finset.card_le_card_of_injOn φ hmaps hinj
  rw [Finset.card_product, Finset.card_univ, Fintype.card_bool, mul_comm] at hcard
  omega

theorem exists_runStart_shift {d : ℕ} (hd : 0 < d) (isSix : Fin d → Bool) :
    ∀ (fuel : ℕ) (k : Fin d), isSix k = true →
      (∃ m ≤ fuel, isSix ((cycPrev hd)^[m + 1] k) = false) →
      ∃ i ∈ runStarts hd isSix, ∃ t < fuel + 1, cycShift hd i t = k
  | 0, k, hk, ⟨m, hm0, hfalse⟩ => by
    have hm : m = 0 := by omega
    subst hm
    refine ⟨k, ?_, 0, by omega, cycShift_zero hd k⟩
    rw [runStarts, mem_filter]
    exact ⟨mem_univ k, hfalse, hk⟩
  | fuel + 1, k, hk, ⟨m, hm, hfalse⟩ => by
    by_cases hprev : isSix (cycPrev hd k) = false
    · refine ⟨k, ?_, 0, by omega, cycShift_zero hd k⟩
      rw [runStarts, mem_filter]
      exact ⟨mem_univ k, hprev, hk⟩
    · simp only [Bool.not_eq_false] at hprev
      have hm_pos : 0 < m := by
        by_contra h0
        have hm0 : m = 0 := by omega
        subst hm0
        simp [hprev] at hfalse
      have hex' : ∃ m' ≤ fuel, isSix ((cycPrev hd)^[m' + 1] (cycPrev hd k)) = false := by
        refine ⟨m - 1, by omega, ?_⟩
        have heq : m - 1 + 1 = m := by omega
        rw [heq, ← Function.iterate_succ_apply (cycPrev hd) m k]
        exact hfalse
      obtain ⟨i, hi, t', ht', hshift⟩ := exists_runStart_shift hd isSix fuel (cycPrev hd k) hprev hex'
      refine ⟨i, hi, t' + 1, by omega, ?_⟩
      rw [cycShift_succ, hshift, cycNext_cycPrev]

/-- Run-length cover bound: under `MaxRunLe R`, every `true` position lies within `< R` forward
steps of some `i ∈ runStarts`, proving `sixLoad ≤ R * |runStarts|`. -/
theorem sixLoad_le_mul_runStarts {d : ℕ} (hd : 0 < d) {R : ℕ} {isSix : Fin d → Bool}
    (hrun : MaxRunLe hd R isSix) :
    sixLoad isSix ≤ R * (runStarts hd isSix).card := by
  rcases Nat.eq_zero_or_pos R with rfl | hR
  · simp only [zero_mul, nonpos_iff_eq_zero, sixLoad, Finset.card_eq_zero, filter_eq_empty_iff,
      mem_univ, forall_true_left]
    intro k
    obtain ⟨t, ht⟩ := hrun k
    have ht0 : t.val = 0 := by omega
    rw [ht0, cycShift_zero] at ht
    simp [ht]
  · let cover := (runStarts hd isSix ×ˢ (Finset.univ : Finset (Fin R))).image
      fun p : Fin d × Fin R => cycShift hd p.1 p.2.val
    have hsub : (Finset.univ.filter fun k : Fin d => isSix k = true) ⊆ cover := by
      intro k hk
      rw [mem_filter] at hk
      obtain ⟨t, ht⟩ := hrun ((cycPrev hd)^[R] k)
      rw [cycShift_iterate_prev hd k R t.val (by omega)] at ht
      have hneR : t.val ≠ R := by
        intro heq
        rw [heq, Nat.sub_self] at ht
        simp [hk.2] at ht
      have hex : ∃ m ≤ R - 1, isSix ((cycPrev hd)^[m + 1] k) = false := by
        refine ⟨R - 1 - t.val, by omega, ?_⟩
        have heq : R - 1 - t.val + 1 = R - t.val := by omega
        rwa [heq]
      obtain ⟨i, hi, s, hs, hshift⟩ := exists_runStart_shift hd isSix (R - 1) k hk.2 hex
      have hsR : s < R := by omega
      rw [mem_image]
      exact ⟨(i, ⟨s, hsR⟩), mem_product.mpr ⟨hi, mem_univ _⟩, hshift⟩
    calc sixLoad isSix ≤ cover.card := Finset.card_le_card hsub
      _ ≤ (runStarts hd isSix ×ˢ (Finset.univ : Finset (Fin R))).card := Finset.card_image_le
      _ = R * (runStarts hd isSix).card := by
        rw [Finset.card_product, Finset.card_fin, mul_comm]

/-- **Theorem 1.3(1b) (`decagon_load_le_four`)**: On any $10$-face cyclic walk satisfying
`NoUnitGap` and `MaxRunLe 2`, at most $4$ boundary incidences are $6$-edges ($h_6(F_{10}) \le 4$). -/
theorem decagon_load_le_four {isSix : Fin 10 → Bool}
    (hgap : NoUnitGap (by omega : 0 < 10) isSix)
    (hrun : MaxRunLe (by omega : 0 < 10) 2 isSix) :
    sixLoad isSix ≤ 4 := by
  have h1 := two_mul_runStarts_le_nonSix (by omega : 0 < 10) hgap
  have h2 := sixLoad_le_mul_runStarts (by omega : 0 < 10) hrun
  omega

/-- **Theorem 1.3(1c) (`face_load_le_sub_four`)**: On any cyclic walk of length $d \ge 10$ (in
particular every even $d \ge 12$) satisfying `NoUnitGap` and `MaxRunLe 6`, at most $d - 4$ boundary
incidences are $6$-edges ($h_6(F_d) \le d - 4$). -/
theorem face_load_le_sub_four {d : ℕ} (hd : 10 ≤ d) {isSix : Fin d → Bool}
    (hgap : NoUnitGap (by omega : 0 < d) isSix)
    (hrun : MaxRunLe (by omega : 0 < d) 6 isSix) :
    sixLoad isSix ≤ d - 4 := by
  have h1 := two_mul_runStarts_le_nonSix (by omega : 0 < d) hgap
  have h2 := sixLoad_le_mul_runStarts (by omega : 0 < d) hrun
  by_cases hb : (runStarts (by omega : 0 < d) isSix).card ≤ 1
  · omega
  · omega

/-- Sharpness witness for $d = 10$: pattern `[1,1,0,0,0,1,1,0,0,0]` satisfies `NoUnitGap` and
`MaxRunLe 2` and achieves `sixLoad = 4`. -/
def decagonTightWalk : Fin 10 → Bool :=
  fun i => decide (i.val ∈ ([0, 1, 5, 6] : List ℕ))

theorem decagonTightWalk_sharp :
    sixLoad decagonTightWalk = 4 ∧
    (∀ k : Fin 10,
      ¬(decagonTightWalk (cycPrev (by omega) k) = true ∧
        decagonTightWalk k = false ∧
        decagonTightWalk (cycNext (by omega) k) = true)) ∧
    (∀ i : Fin 10, ∃ t : Fin 3, decagonTightWalk (cycShift (by omega) i t.val) = false) := by
  decide

/-! ### Part 4: Theorem 1.3(2) & (3) — $C_8$-Free $\frac{21}{16}(n - 1)$ & Depth-2 Curve -/

/-- Numerical face-degree/face-load relaxation extending `CellularEmbedding` with `no_octagons`
and explicit scalar `sixEdges` load bounds (`six_on_six`, `six_balance`, `decagon_load`:
$h_6(F_{10}) \le 4$, and `large_face_load`: $h_6(F_d) \le d - 4$ for $d \ge 12$). Extracting such
data from a $C_8$-free thrackle drawing is outside this file. -/
structure C8FreeEmbedding extends CellularEmbedding where
  no_octagons : ∀ f, faceDeg f ≠ 8
  sixEdges : Face → ℕ
  six_on_six : ∀ f, faceDeg f = 6 → sixEdges f = 0
  six_balance :
    ∑ f with faceDeg f = 6, 6 ≤ ∑ f with 10 ≤ faceDeg f, sixEdges f
  decagon_load : ∀ f, faceDeg f = 10 → sixEdges f ≤ 4
  large_face_load : ∀ f, 12 ≤ faceDeg f → sixEdges f ≤ faceDeg f - 4

/-- Integer-scaled final charge (`5 * d(F)` initial, `2` per $6$-edge) for Theorem 1.3(2). -/
def c8FreeFinalCharge (E : C8FreeEmbedding) (f : E.Face) : ℤ :=
  if E.faceDeg f = 6 then 42
  else (5 * E.faceDeg f : ℤ) - 2 * (E.sixEdges f : ℤ)

theorem c8FreeFinalCharge_ge_42 (E : C8FreeEmbedding) (f : E.Face) :
    (42 : ℤ) ≤ c8FreeFinalCharge E f := by
  unfold c8FreeFinalCharge
  by_cases hd6 : E.faceDeg f = 6
  · simp [hd6]
  · simp only [hd6, ↓reduceIte]
    have hge6 := E.face_ge_six f
    have hne8 := E.no_octagons f
    rcases E.face_even f with ⟨k, hk⟩
    by_cases hd10 : E.faceDeg f = 10
    · have hh4 := E.decagon_load f hd10
      omega
    · have hd12 : 12 ≤ E.faceDeg f := by omega
      have hhd := E.large_face_load f hd12
      omega

theorem c8_free_scaled_charge_bound (E : C8FreeEmbedding) :
    42 * Fintype.card E.Face ≤ 10 * E.m := by
  have hlower : (42 * Fintype.card E.Face : ℤ) ≤ ∑ f : E.Face, c8FreeFinalCharge E f := by
    rw [← Finset.card_univ, mul_comm (42 : ℤ), ← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum fun f _ => c8FreeFinalCharge_ge_42 E f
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
  have hsum_eq : ∑ f : E.Face, c8FreeFinalCharge E f =
      (5 : ℤ) * (∑ f : E.Face, (E.faceDeg f : ℤ)) +
      (2 : ℤ) * ((∑ f with E.faceDeg f = 6, (6 : ℤ)) -
        ∑ f with 10 ≤ E.faceDeg f, (E.sixEdges f : ℤ)) := by
    have h1 : ∑ f : E.Face, c8FreeFinalCharge E f =
        ∑ f with E.faceDeg f = 6, c8FreeFinalCharge E f +
        ∑ f with 10 ≤ E.faceDeg f, c8FreeFinalCharge E f := by
      conv_lhs => rw [← hunion, Finset.sum_union hdisj]
    have h2 : ∑ f : E.Face, (E.faceDeg f : ℤ) =
        ∑ f with E.faceDeg f = 6, (E.faceDeg f : ℤ) +
        ∑ f with 10 ≤ E.faceDeg f, (E.faceDeg f : ℤ) := by
      conv_lhs => rw [← hunion, Finset.sum_union hdisj]
    have h6_deg : ∑ f with E.faceDeg f = 6, (E.faceDeg f : ℤ) =
        ∑ f with E.faceDeg f = 6, (6 : ℤ) := by
      refine Finset.sum_congr rfl fun f hf => ?_
      rw [mem_filter] at hf; simp [hf.2]
    have h6_c : ∑ f with E.faceDeg f = 6, c8FreeFinalCharge E f =
        (7 : ℤ) * ∑ f with E.faceDeg f = 6, (6 : ℤ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun f hf => ?_
      rw [mem_filter] at hf; simp [c8FreeFinalCharge, hf.2]
    have h10_c : ∑ f with 10 ≤ E.faceDeg f, c8FreeFinalCharge E f =
        (5 : ℤ) * (∑ f with 10 ≤ E.faceDeg f, (E.faceDeg f : ℤ)) -
        (2 : ℤ) * (∑ f with 10 ≤ E.faceDeg f, (E.sixEdges f : ℤ)) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun f hf => ?_
      rw [mem_filter] at hf
      have hne : E.faceDeg f ≠ 6 := by omega
      simp [c8FreeFinalCharge, hne]
    rw [h1, h6_c, h10_c, h2, h6_deg]
    ring
  have hsix_z : ∑ f with E.faceDeg f = 6, (6 : ℤ) ≤
      ∑ f with 10 ≤ E.faceDeg f, (E.sixEdges f : ℤ) := by
    exact_mod_cast E.six_balance
  have hhand_z : ∑ f : E.Face, (E.faceDeg f : ℤ) = 2 * (E.m : ℤ) := by
    exact_mod_cast E.handshaking
  have hupper : ∑ f : E.Face, c8FreeFinalCharge E f ≤ 10 * (E.m : ℤ) := by
    rw [hsum_eq, hhand_z]
    linarith
  exact_mod_cast le_trans hlower hupper

/-- **Theorem 1.3(2a) (`c8_free_21_16_bound`)**: For any numerical face-load relaxation
`E : C8FreeEmbedding` with `1 ≤ E.n`, proves $16 m \le 21 (n - 1)$ directly from the
`C8FreeEmbedding` face-load and Euler axioms. -/
theorem c8_free_21_16_bound (E : C8FreeEmbedding) (hn : 1 ≤ E.n) :
    16 * E.m ≤ 21 * (E.n - 1) := by
  have hcharge := c8_free_scaled_charge_bound E
  have hraw := E.toCellularEmbedding.edge_bound_of_scaled_charge
    (P := 5) (Q := 42) hn (by omega) hcharge
  omega

/-- Spherical ($\chi = 2$) $C_8$-free bound: $16 m \le 21 (n - 2)$. -/
theorem c8_free_planar_21_16_bound (E : C8FreeEmbedding)
    (hchi : E.chi = 2) (hn : 2 ≤ E.n) :
    16 * E.m ≤ 21 * (E.n - 2) := by
  have hcharge := c8_free_scaled_charge_bound E
  have hraw := E.toCellularEmbedding.planar_edge_bound_of_scaled_charge
    (P := 5) (Q := 42) hchi hn (by omega) hcharge
  omega

/-- **Theorem 1.3(2b) One-Edge-Deletion Arithmetic Step (`c8_free_general_21_16`)**: Given explicit
premises `hn : 4 ≤ n`, `hdel : m ≤ m' + 1`, and the assumed edge-deleted bound
`htf : 16 * m' ≤ 21 * (n - 1)`, proves $16 m \le 21 n - 5$ and in `ℚ`,
$m \le \frac{21 n - 5}{16} < \frac{21}{16} n$. Establishing `htf` for an edge-deleted $C_8$-free
thrackle is outside this lemma (unrestricted triangle-free $C_8$-free graphs such as $K_{3,5}$
violate `16 * m ≤ 21 * n - 5`). -/
theorem c8_free_general_21_16 {n m m' : ℕ}
    (hn : 4 ≤ n) (hdel : m ≤ m' + 1) (htf : 16 * m' ≤ 21 * (n - 1)) :
    16 * m ≤ 21 * n - 5 ∧
    (m : ℚ) ≤ (21 * (n : ℚ) - 5) / 16 ∧
    (21 * (n : ℚ) - 5) / 16 < (21 / 16) * (n : ℚ) := by
  have hnat : 16 * m ≤ 21 * n - 5 := by omega
  refine ⟨hnat, ?_, by linarith⟩
  rw [le_div_iff₀ (by norm_num : (0 : ℚ) < 16)]
  have hcast : (16 : ℚ) * (m : ℚ) ≤ ((21 * n - 5 : ℕ) : ℚ) := by exact_mod_cast hnat
  have hsub : ((21 * n - 5 : ℕ) : ℚ) = 21 * (n : ℚ) - 5 := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  linarith

/-- Disconnected multi-$C_3$ component inequality: for $j \ge 2$ components, even if every
component had the $C_3$ excess $+6$ over $21 (n_i - 1)$, $6 j \le 21 (j - 1)$ absorbs all component
excesses so $16 m \le 21 (n - 1)$ still holds globally. -/
theorem multi_c3_component_slack {j n m : ℕ} (hj : 2 ≤ j) (hn : j ≤ n)
    (hsum : 16 * m ≤ 21 * (n - j) + 6 * j) :
    6 * j ≤ 21 * (j - 1) ∧ 16 * m ≤ 21 * (n - 1) := by
  omega

/-- Hypothesis-satisfiability witness for `C8FreeEmbedding` (numerical `cellularC5RP2` data:
single $10$-face with $h_6 = 0 \le 4$). -/
def c8FreeWitnessRP2 : C8FreeEmbedding where
  toCellularEmbedding := cellularC5RP2
  no_octagons := fun _ h => by simp [cellularC5RP2] at h
  sixEdges := fun _ => 0
  six_on_six := fun _ h => by simp [cellularC5RP2] at h
  six_balance := by decide
  decagon_load := fun _ _ => by omega
  large_face_load := fun _ h => by simp [cellularC5RP2] at h

/-- Numerical face-degree/face-load relaxation extending `CellularEmbedding` with scalar counts
`sixEdges`, `octIn`, `octOut` and $k_8 \in \{0, \dots, 7\}$ encoding $8$-face load $h_6 = 0$ and
at least $8 - k_8$ boundary transfer units into each $8$-face from $10^+$-faces. -/
structure Depth2Embedding (k8 : ℕ) extends CellularEmbedding where
  k8_le_seven : k8 ≤ 7
  sixEdges : Face → ℕ
  octIn : Face → ℕ
  octOut : Face → ℕ
  six_balance :
    ∑ f with faceDeg f = 6, 6 ≤ ∑ f with 10 ≤ faceDeg f, sixEdges f
  oct_load : ∀ f, faceDeg f = 8 → sixEdges f = 0 ∧ 8 - k8 ≤ octIn f
  dec_load : ∀ f, faceDeg f = 10 → sixEdges f ≤ 4 ∧ sixEdges f + octOut f ≤ 10
  large_load : ∀ f, 12 ≤ faceDeg f →
    sixEdges f ≤ faceDeg f - 4 ∧ sixEdges f + octOut f ≤ faceDeg f
  oct_balance :
    ∑ f with faceDeg f = 8, octIn f ≤ ∑ f with 10 ≤ faceDeg f, octOut f

/-- Exact $12$-gon slack identity for the depth-2 curve (`32 - 2 * k8`, strictly positive for all
$0 \le k_8 \le 7$). -/
theorem depth2_dodecagon_exact_slack {k8 : ℕ} (hk8 : k8 ≤ 7) :
    12 * (58 - 5 * (k8 : ℤ)) - 8 * (22 - 2 * (k8 : ℤ)) - 4 * 2 =
      (480 - 42 * (k8 : ℤ)) + (32 - 2 * (k8 : ℤ)) ∧
    0 < (32 - 2 * (k8 : ℤ)) := by
  constructor
  · ring
  · omega

/-- Integer-scaled final charge (`(58 - 5*k8)*d(F)` initial, `22 - 2*k8` per $6$-edge, `2` per
$(10^+, 8)$-edge) for Theorem 1.3(3). -/
def depth2FinalCharge {k8 : ℕ} (E : Depth2Embedding k8) (f : E.Face) : ℤ :=
  let wInit : ℤ := 58 - 5 * (k8 : ℤ)
  let wAlpha : ℤ := 22 - 2 * (k8 : ℤ)
  if E.faceDeg f = 6 then 480 - 42 * (k8 : ℤ)
  else if E.faceDeg f = 8 then 8 * wInit + 2 * (E.octIn f : ℤ)
  else (E.faceDeg f : ℤ) * wInit - wAlpha * (E.sixEdges f : ℤ) - 2 * (E.octOut f : ℤ)

theorem depth2FinalCharge_ge_target {k8 : ℕ} (E : Depth2Embedding k8) (f : E.Face) :
    480 - 42 * (k8 : ℤ) ≤ depth2FinalCharge E f := by
  have hk8 := E.k8_le_seven
  unfold depth2FinalCharge
  dsimp only
  by_cases hd6 : E.faceDeg f = 6
  · simp [hd6]
  · simp only [hd6, ↓reduceIte]
    by_cases hd8 : E.faceDeg f = 8
    · simp only [hd8, ↓reduceIte]
      have hoct := (E.oct_load f hd8).2
      omega
    · simp only [hd8, ↓reduceIte]
      have hge6 := E.face_ge_six f
      rcases E.face_even f with ⟨k, hk⟩
      by_cases hd10 : E.faceDeg f = 10
      · obtain ⟨ha, hab⟩ := E.dec_load f hd10
        have ha_z : (E.sixEdges f : ℤ) ≤ 4 := by exact_mod_cast ha
        have hab_z : (E.sixEdges f : ℤ) + (E.octOut f : ℤ) ≤ 10 := by exact_mod_cast hab
        have hk8_z : (k8 : ℤ) ≤ 7 := by exact_mod_cast hk8
        have hid : ((10 : ℕ) : ℤ) * (58 - 5 * (k8 : ℤ)) -
            (22 - 2 * (k8 : ℤ)) * (E.sixEdges f : ℤ) - 2 * (E.octOut f : ℤ) =
            580 - 50 * (k8 : ℤ) - (20 - 2 * (k8 : ℤ)) * (E.sixEdges f : ℤ) -
            2 * ((E.sixEdges f : ℤ) + (E.octOut f : ℤ)) := by push_cast; ring
        have hmul : (20 - 2 * (k8 : ℤ)) * (E.sixEdges f : ℤ) ≤ 80 - 8 * (k8 : ℤ) := by
          calc (20 - 2 * (k8 : ℤ)) * (E.sixEdges f : ℤ)
              ≤ (20 - 2 * (k8 : ℤ)) * 4 := mul_le_mul_of_nonneg_left ha_z (by omega)
            _ = 80 - 8 * (k8 : ℤ) := by ring
        rw [hd10, hid]
        linarith
      · have hd12 : 12 ≤ E.faceDeg f := by omega
        obtain ⟨ha, hab⟩ := E.large_load f hd12
        have ha0 : (0 : ℤ) ≤ (E.sixEdges f : ℤ) := Nat.cast_nonneg _
        have hb0 : (0 : ℤ) ≤ (E.octOut f : ℤ) := Nat.cast_nonneg _
        have hd_z : (12 : ℤ) ≤ (E.faceDeg f : ℤ) := by exact_mod_cast hd12
        have ha_z : (E.sixEdges f : ℤ) ≤ (E.faceDeg f : ℤ) - 4 := by
          have hsub : ((E.faceDeg f - 4 : ℕ) : ℤ) = (E.faceDeg f : ℤ) - 4 := by
            rw [Nat.cast_sub (by omega)]; norm_num
          rw [← hsub]; exact_mod_cast ha
        have hab_z : (E.sixEdges f : ℤ) + (E.octOut f : ℤ) ≤ (E.faceDeg f : ℤ) := by
          exact_mod_cast hab
        have hk8_z : (k8 : ℤ) ≤ 7 := by exact_mod_cast hk8
        nlinarith

/-- **Theorem 1.3(3) (`depth2_octagon_curve`)**: For every $0 \le k_8 \le 7$ and every numerical
face-load relaxation `E : Depth2Embedding k8` with `1 ≤ E.n`, proves
$(182 - 16 k_8) m \le (240 - 21 k_8) (n - 1)$. -/
theorem depth2_octagon_curve {k8 : ℕ} (E : Depth2Embedding k8) (hn : 1 ≤ E.n) :
    (182 - 16 * k8) * E.m ≤ (240 - 21 * k8) * (E.n - 1) := by
  have hk8 := E.k8_le_seven
  have hlower : (((480 - 42 * k8 : ℕ) : ℤ) * (Fintype.card E.Face : ℤ)) ≤
      ∑ f : E.Face, depth2FinalCharge E f := by
    have hsub : ((480 - 42 * k8 : ℕ) : ℤ) = 480 - 42 * (k8 : ℤ) := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    rw [hsub, ← Finset.card_univ, mul_comm _ (Finset.univ.card : ℤ),
      ← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum fun f _ => depth2FinalCharge_ge_target E f
  let s6 := Finset.univ.filter fun f : E.Face => E.faceDeg f = 6
  let s8 := Finset.univ.filter fun f : E.Face => E.faceDeg f = 8
  let s10 := Finset.univ.filter fun f : E.Face => 10 ≤ E.faceDeg f
  have hpart : ∀ f : E.Face, E.faceDeg f = 6 ∨ E.faceDeg f = 8 ∨ 10 ≤ E.faceDeg f := by
    intro f
    have h6 := E.face_ge_six f
    rcases E.face_even f with ⟨k, hk⟩
    omega
  have hd68 : Disjoint s6 s8 := by
    rw [Finset.disjoint_filter]; intro f _ h1 h2; omega
  have hd68_10 : Disjoint (s6 ∪ s8) s10 := by
    rw [Finset.disjoint_left]
    intro f hf1 hf2
    rw [mem_union, mem_filter, mem_filter] at hf1
    rw [mem_filter] at hf2
    rcases hf1 with ⟨_, h1⟩ | ⟨_, h2⟩ <;> omega
  have hunion : (s6 ∪ s8) ∪ s10 = Finset.univ := by
    ext f
    simp only [s6, s8, s10, mem_union, mem_filter, mem_univ, true_and]
    refine ⟨fun _ => trivial, fun _ => ?_⟩
    rcases hpart f with h | h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
    · exact Or.inr h
  have hsum_eq : ∑ f : E.Face, depth2FinalCharge E f =
      (58 - 5 * (k8 : ℤ)) * (∑ f : E.Face, (E.faceDeg f : ℤ)) +
      (22 - 2 * (k8 : ℤ)) * ((∑ f ∈ s6, (6 : ℤ)) - ∑ f ∈ s10, (E.sixEdges f : ℤ)) +
      (2 : ℤ) * ((∑ f ∈ s8, (E.octIn f : ℤ)) - ∑ f ∈ s10, (E.octOut f : ℤ)) := by
    have hsplit1 : ∑ f : E.Face, depth2FinalCharge E f =
        ∑ f ∈ s6, depth2FinalCharge E f + ∑ f ∈ s8, depth2FinalCharge E f +
        ∑ f ∈ s10, depth2FinalCharge E f := by
      conv_lhs => rw [← hunion, Finset.sum_union hd68_10, Finset.sum_union hd68]
    have hsplit2 : ∑ f : E.Face, (E.faceDeg f : ℤ) =
        ∑ f ∈ s6, (E.faceDeg f : ℤ) + ∑ f ∈ s8, (E.faceDeg f : ℤ) +
        ∑ f ∈ s10, (E.faceDeg f : ℤ) := by
      conv_lhs => rw [← hunion, Finset.sum_union hd68_10, Finset.sum_union hd68]
    have hs6_deg : ∑ f ∈ s6, (E.faceDeg f : ℤ) = ∑ f ∈ s6, (6 : ℤ) := by
      refine Finset.sum_congr rfl fun f hf => by
        have h := (mem_filter.mp hf).2; simp [h]
    have hs6_c : ∑ f ∈ s6, depth2FinalCharge E f =
        (80 - 7 * (k8 : ℤ)) * ∑ f ∈ s6, (6 : ℤ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun f hf => by
        have h := (mem_filter.mp hf).2
        simp [depth2FinalCharge, h]; ring
    have hs8_c : ∑ f ∈ s8, depth2FinalCharge E f =
        (58 - 5 * (k8 : ℤ)) * (∑ f ∈ s8, (E.faceDeg f : ℤ)) +
        (2 : ℤ) * (∑ f ∈ s8, (E.octIn f : ℤ)) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun f hf => by
        have h := (mem_filter.mp hf).2
        simp [depth2FinalCharge, h]; ring
    have hs10_c : ∑ f ∈ s10, depth2FinalCharge E f =
        (58 - 5 * (k8 : ℤ)) * (∑ f ∈ s10, (E.faceDeg f : ℤ)) -
        (22 - 2 * (k8 : ℤ)) * (∑ f ∈ s10, (E.sixEdges f : ℤ)) -
        (2 : ℤ) * (∑ f ∈ s10, (E.octOut f : ℤ)) := by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun f hf => by
        have h := (mem_filter.mp hf).2
        have hne6 : E.faceDeg f ≠ 6 := by omega
        have hne8 : E.faceDeg f ≠ 8 := by omega
        simp [depth2FinalCharge, hne6, hne8]; ring
    rw [hsplit1, hs6_c, hs8_c, hs10_c, hsplit2, hs6_deg]
    ring
  have hsix_z : ∑ f ∈ s6, (6 : ℤ) ≤ ∑ f ∈ s10, (E.sixEdges f : ℤ) := by
    exact_mod_cast E.six_balance
  have hoct_z : ∑ f ∈ s8, (E.octIn f : ℤ) ≤ ∑ f ∈ s10, (E.octOut f : ℤ) := by
    exact_mod_cast E.oct_balance
  have hhand_z : ∑ f : E.Face, (E.faceDeg f : ℤ) = 2 * (E.m : ℤ) := by
    exact_mod_cast E.handshaking
  have hwa_pos : (0 : ℤ) ≤ 22 - 2 * (k8 : ℤ) := by omega
  have hupper : ∑ f : E.Face, depth2FinalCharge E f ≤
      (2 * (58 - 5 * (k8 : ℤ))) * (E.m : ℤ) := by
    rw [hsum_eq, hhand_z]
    nlinarith
  have hcomb_z : ((480 - 42 * k8 : ℕ) * Fintype.card E.Face : ℤ) ≤
      (2 * (58 - 5 * k8) * E.m : ℕ) := by
    have hrhs : ((2 * (58 - 5 * k8) * E.m : ℕ) : ℤ) =
        (2 * (58 - 5 * (k8 : ℤ))) * (E.m : ℤ) := by
      push_cast; rw [Nat.cast_sub (by omega)]; push_cast; ring
    rw [hrhs]
    exact le_trans hlower hupper
  have hcharge_nat : (480 - 42 * k8) * Fintype.card E.Face ≤ 2 * (58 - 5 * k8) * E.m := by
    exact_mod_cast hcomb_z
  have hraw := E.toCellularEmbedding.edge_bound_of_scaled_charge
    (P := 58 - 5 * k8) (Q := 480 - 42 * k8) hn (by omega) hcharge_nat
  have hdiv : 2 * ((182 - 16 * k8) * E.m) ≤ 2 * ((240 - 21 * k8) * (E.n - 1)) := by
    have hlhs : 480 - 42 * k8 - 2 * (58 - 5 * k8) = 2 * (182 - 16 * k8) := by omega
    have hrhs : 480 - 42 * k8 = 2 * (240 - 21 * k8) := by omega
    rw [hlhs, hrhs] at hraw
    linarith
  omega

/-- Strict sub-$\frac{4}{3}$ inequality and exact primal-dual zero duality gap for the depth-2
curve across all $0 \le k_8 \le 7$. -/
theorem depth2_strict_sub_four_thirds_and_primal {k8 : ℕ} (hk8 : k8 ≤ 7) :
    3 * (240 - 21 * k8) < 4 * (182 - 16 * k8) ∧
    ((240 - 21 * (k8 : ℚ)) / (182 - 16 * (k8 : ℚ))) < 4 / 3 ∧
    let denom : ℚ := 58 - 5 * (k8 : ℚ)
    let p6 : ℚ := (16 - 2 * (k8 : ℚ)) / denom
    let p8 : ℚ := 18 / denom
    let p10 : ℚ := (24 - 3 * (k8 : ℚ)) / denom
    p6 + p8 + p10 = 1 ∧
    6 * p6 = 4 * p10 ∧
    (8 - (k8 : ℚ)) * p8 = 6 * p10 ∧
    6 * p6 + 8 * p8 + 10 * p10 = (480 - 42 * (k8 : ℚ)) / denom := by
  have hk8_q : (k8 : ℚ) ≤ 7 := by exact_mod_cast hk8
  have hden : (0 : ℚ) < 58 - 5 * (k8 : ℚ) := by linarith
  have hden2 : (0 : ℚ) < 182 - 16 * (k8 : ℚ) := by linarith
  have hne : (58 - 5 * (k8 : ℚ)) ≠ 0 := ne_of_gt hden
  refine ⟨by omega, ?_, ?_, ?_, ?_, ?_⟩
  · rw [div_lt_iff₀ hden2]
    linarith
  · rw [← add_div, ← add_div, show (16 - 2 * (k8 : ℚ)) + 18 + (24 - 3 * (k8 : ℚ)) =
      58 - 5 * (k8 : ℚ) by ring, div_self hne]
  · ring
  · ring
  · ring

end ConwayThrackle
