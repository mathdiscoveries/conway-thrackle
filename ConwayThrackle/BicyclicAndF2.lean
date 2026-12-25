/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ConwayThrackle.Basic
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Diagonal
public import Mathlib.LinearAlgebra.Matrix.Rank

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SimpRw
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto

/-!
# Theorem 3.2 (Universal $\mathbb{F}_2$ Factorization for Scoppetto §7.1), Bicyclic Parity/Face-Data/Census Helpers, Doubling Parameter Identities, & Quasi-Thrackle DCEL Witnesses

Formalizes exploratory Theorems 2.1, 3.1, 3.2, and 3.3 (outside the 14-theorem `comparator.json`
selection, except that `prop_f2` in `Claims.lean` re-exports Theorem 3.2):

1. **Theorem 3.2 (`scoppetto_B_transpose_mul_B`, `scoppetto_rank_le`, `scoppetto_rank_le_min`)**:
   For **every** finite Mathlib simple graph `G : SimpleGraph V` (`[Fintype V] [DecidableEq V]
   [DecidableRel G.Adj]`), constructs the stacked incidence matrix $B = \binom{B_v}{B_c}$ over
   `ZMod 2` indexed by `V ⊕ DisjointEdgePairSubtype G` and `G.edgeSet`, and proves unconditionally
   that
   $$B^T B = J_m - I_m + D_G \quad \text{in } \mathtt{Matrix\ G.edgeSet\ G.edgeSet\ (ZMod\ 2)},$$
   hence `(J_m - I_m + D_G).rank ≤ B.rank ≤ min m (n + X(G))` for **all** finite simple graphs
   (instantiated explicitly on $C_4$, $K_4$, $K_5$, and $K_{3,3}$), extending Scoppetto's $C_4$
   example (`arXiv:2610.17508`, §7.1, Oct 2026) and answering in the negative the §7.1 question
   of whether this specific rank inequality bounds edge density $m$.
2. **Theorem 2.1 (`odd_mul_odd_mod_two`, `odd_odd_dumbbell_crossing_obstruction`,
   `c3_disjoint_c3_obstructed`, `bicyclic_complementary_cellular_realization`,
   `bicyclic_census_n5_to_10`)**:
   - Proves the arithmetic mod-2 odd crossing-sum identity (`a % 2 = 1 → b % 2 = 1 →
     (a * b) % 2 = 1`, and for any odd-valued function `cr : Ca → Cb → ℕ` on odd finite types
     `Ca, Cb`, `(∑ e, ∑ f, cr e f) % 2 = 1`); the topological parity theorem that disjoint closed
     curves in $\mathbb{R}^2$ cross evenly is external mathematical context, not proved in Lean.
   - Constructs numerical `CellularEmbedding` scalar face-degree data (not topological surface
     embeddings or generalized-thrackle drawings) for every valid $C_4$-free `BicyclicParam`
     with `isOddOddProperDumbbell = false`, and counts the `38` entries in the parameter list
     `enumerateBicyclicCandidates 10` (`28` with `!isOddOddProperDumbbell` and `10` with
     `isOddOddProperDumbbell`); identifying the `28` complementary tuples as generalized thrackles
     and constructing their drawings are outside Lean.
3. **Theorem 3.1 (`conway_doubling_deficit_invariance`, `conwayDoubleWedge_odd_odd`,
   `conwayDoubleWedge_odd_even`, `conwayDoubleTheta_laws`)**:
   Proves arithmetic count and parity identities on `BicyclicParam` tuples — preserving
   $M - N = m - n$ under $(n, m) \mapsto (n + k, m + k)$ and verifying vertex/edge count and
   cycle-length parity formulas for supplied input/output parameter tuples (the graph-level
   Conway odd-cycle doubling construction and output graph isomorphisms are outside Lean).
4. **Theorem 3.3 (`quasi_thrackle_excess_ge_two`, `bowtie_quasi_thrackle_delta_two`,
   `theta333_quasi_thrackle_delta_two`)**:
   Proves $\Delta X \ge 2$ for any odd-valued crossing function on a finite set `S` with at least
   one entry $\ne 1$, and checks the combinatorial `checkSphericalDCEL` / `ValidSphericalDCEL`
   invariants on concrete $1$-triple-crossing ($\Delta X = +2$) data for Bowtie $K_1 + 2K_2$
   ($V^\times = 12, E^\times = 20, F^\times = 10$) and bipartite $\theta_{3,3,3}$
   ($V^\times = 34, E^\times = 61, F^\times = 29$) (as documented in `Basic.lean`,
   `checkSphericalDCEL` does not check single-orbit vertex rotation at original vertices `< n`;
   that condition holds for both witnesses by separate inspection outside `checkSphericalDCEL`).
-/

@[expose] public section

namespace ConwayThrackle

open Finset Matrix

/-! ### Part 1: Theorem 3.2 — Universal $\mathbb{F}_2$ Factorization $B^T B = J_m - I_m + D_G$ -/

section ScoppettoUniversalF2

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

theorem card_disjointEdgePairSubtype :
    Fintype.card (DisjointEdgePairSubtype G) = thrackleCrossings G :=
  Fintype.card_coe (disjointEdgePairs G)

theorem edgeDegSum_mk {u v : V} (hadj : G.Adj u v) :
    edgeDegSum G ⟨s(u, v), hadj⟩ = G.degree u + G.degree v := by
  have huv : u ≠ v := G.ne_of_adj hadj
  unfold edgeDegSum
  have htf : (s(u, v) : Sym2 V).toFinset = {u, v} := by
    ext w
    simp [Sym2.mem_toFinset]
  rw [htf, Finset.sum_pair huv]

theorem sum_ite_one_zero_zmod2 {α : Type*} [Fintype α] (p : α → Prop) [DecidablePred p] :
    (∑ x : α, if p x then (1 : ZMod 2) else 0) = ((Finset.univ.filter p).card : ZMod 2) := by
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_one]

/-- Exact bijection counting how many unordered disjoint edge pairs of `G` contain `s(u, v)`. -/
theorem card_disjointEdgePairs_containing {u v : V} (hadj : G.Adj u v) :
    ((disjointEdgePairs G).filter fun P => s(u, v) ∈ P).card =
      (disjointEdgesOf G s(u, v)).card := by
  have he_mem : s(u, v) ∈ G.edgeFinset := SimpleGraph.mem_edgeFinset.mpr hadj
  have himg : ((disjointEdgePairs G).filter fun P => s(u, v) ∈ P) =
      (disjointEdgesOf G s(u, v)).image fun g => ({s(u, v), g} : Finset (Sym2 V)) := by
    ext P
    simp only [mem_filter, mem_image, disjointEdgesOf]
    constructor
    · rintro ⟨hP, heP⟩
      have hcard : P.card = 2 := by
        rw [mem_disjointEdgePairs_iff, edgePairs, mem_powersetCard] at hP
        exact hP.1.2
      have hsub : P ⊆ G.edgeFinset := by
        rw [mem_disjointEdgePairs_iff, edgePairs, mem_powersetCard] at hP
        exact hP.1.1
      obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hcard
      simp only [mem_insert, mem_singleton] at heP
      rcases heP with rfl | rfl
      · have hb_mem : b ∈ G.edgeFinset := hsub (by simp)
        have hdisj := (pair_mem_disjointEdgePairs_iff G he_mem hb_mem).mp hP
        exact ⟨b, ⟨hb_mem, hdisj.2⟩, rfl⟩
      · rw [Finset.pair_comm] at hP ⊢
        have ha_mem : a ∈ G.edgeFinset := hsub (by simp)
        have hdisj := (pair_mem_disjointEdgePairs_iff G he_mem ha_mem).mp hP
        exact ⟨a, ⟨ha_mem, hdisj.2⟩, rfl⟩
    · rintro ⟨g, ⟨hg_mem, hdisj⟩, rfl⟩
      have hne : s(u, v) ≠ g := by
        intro heq
        subst heq
        exact hdisj u ⟨by simp, by simp⟩
      exact ⟨(pair_mem_disjointEdgePairs_iff G he_mem hg_mem).mpr ⟨hne, hdisj⟩, by simp⟩
  rw [himg, Finset.card_image_of_injOn]
  intro g₁ hg₁ g₂ _ heq
  dsimp only at heq
  rw [mem_coe, disjointEdgesOf, mem_filter] at hg₁
  have hne₁ : g₁ ≠ s(u, v) := by
    intro h; subst h; exact hg₁.2 u ⟨by simp, by simp⟩
  have hmem : g₁ ∈ ({s(u, v), g₂} : Finset (Sym2 V)) := by
    rw [← heq]; simp
  simp only [mem_insert, mem_singleton] at hmem
  rcases hmem with rfl | rfl
  · exact absurd rfl hne₁
  · rfl

/-- **Theorem 3.2 (`scoppetto_B_transpose_mul_B`)**: For **every** finite Mathlib `SimpleGraph V`,
Scoppetto's stacked incidence matrix $B = \binom{B_v}{B_c}$ over `ZMod 2` satisfies
$B^T B = J_m - I_m + D_G$ identically. -/
theorem scoppetto_B_transpose_mul_B :
    (scoppettoB G)ᵀ * scoppettoB G = scoppettoJ G - 1 + scoppettoD G := by
  ext e f
  simp only [Matrix.mul_apply, Matrix.transpose_apply, scoppettoB,
    Matrix.of_apply, Fintype.sum_sum_type]
  have hprod_v : ∀ v : V, scoppettoBv G v e * scoppettoBv G v f =
      if v ∈ (e : Sym2 V) ∧ v ∈ (f : Sym2 V) then (1 : ZMod 2) else 0 := by
    intro v
    simp only [scoppettoBv, Matrix.of_apply]
    split_ifs <;> tauto
  have hprod_c : ∀ P : DisjointEdgePairSubtype G, scoppettoBc G P e * scoppettoBc G P f =
      if (e : Sym2 V) ∈ P.1 ∧ (f : Sym2 V) ∈ P.1 then (1 : ZMod 2) else 0 := by
    intro P
    simp only [scoppettoBc, Matrix.of_apply]
    split_ifs <;> tauto
  simp_rw [hprod_v, hprod_c, sum_ite_one_zero_zmod2]
  have hcoe_filter : (Finset.univ.filter fun P : DisjointEdgePairSubtype G =>
      (e : Sym2 V) ∈ P.1 ∧ (f : Sym2 V) ∈ P.1).card =
      ((disjointEdgePairs G).filter fun P => (e : Sym2 V) ∈ P ∧ (f : Sym2 V) ∈ P).card := by
    apply Finset.card_bij (fun (P : DisjointEdgePairSubtype G) _ => P.1)
    · intro P hP
      rw [mem_filter] at hP ⊢
      exact ⟨P.2, hP.2⟩
    · intro P₁ _ P₂ _ h; exact Subtype.ext h
    · intro P hP
      rw [mem_filter] at hP
      exact ⟨⟨P, hP.1⟩, mem_filter.mpr ⟨mem_univ _, hP.2⟩, rfl⟩
  rw [hcoe_filter]
  by_cases hef : e = f
  · subst hef
    rcases e with ⟨e_val, he_set⟩
    induction e_val using Sym2.ind with
    | _ u v =>
      have hadj : G.Adj u v := he_set
      have huv : u ≠ v := G.ne_of_adj hadj
      have hv_eq : (Finset.univ.filter fun w : V => w ∈ s(u, v) ∧ w ∈ s(u, v)) = {u, v} := by
        ext w; simp [Sym2.mem_iff]
      have hc_eq : ((disjointEdgePairs G).filter fun P => s(u, v) ∈ P ∧ s(u, v) ∈ P) =
          (disjointEdgePairs G).filter fun P => s(u, v) ∈ P := by
        ext P; simp
      rw [hv_eq, Finset.card_pair huv, hc_eq, card_disjointEdgePairs_containing G hadj]
      have h2_zero : ((2 : ℕ) : ZMod 2) = 0 := by decide
      rw [h2_zero, zero_add]
      have hdeg_add := congrArg (Nat.cast (R := ZMod 2)) (card_disjointEdgesOf_add_degrees G hadj)
      push_cast at hdeg_add
      simp only [Matrix.add_apply, Matrix.sub_apply, scoppettoJ, Matrix.of_apply,
        Matrix.one_apply_eq, sub_self, zero_add, scoppettoD, Matrix.diagonal_apply_eq,
        edgeDegSum_mk G hadj, Nat.cast_add]
      linear_combination hdeg_add
  · have hval_ne : (e : Sym2 V) ≠ (f : Sym2 V) := fun h => hef (Subtype.ext h)
    have he_fin : (e : Sym2 V) ∈ G.edgeFinset := SimpleGraph.mem_edgeFinset.mpr e.2
    have hf_fin : (f : Sym2 V) ∈ G.edgeFinset := SimpleGraph.mem_edgeFinset.mpr f.2
    simp only [Matrix.add_apply, Matrix.sub_apply, scoppettoJ, Matrix.of_apply,
      Matrix.one_apply_ne hef, sub_zero, scoppettoD, Matrix.diagonal_apply_ne _ hef, add_zero]
    by_cases hshare : ∃ w : V, w ∈ (e : Sym2 V) ∧ w ∈ (f : Sym2 V)
    · obtain ⟨w, hw⟩ := hshare
      have hv_sing : (Finset.univ.filter fun x : V => x ∈ (e : Sym2 V) ∧ x ∈ (f : Sym2 V)) =
          {w} := by
        ext x
        simp only [mem_filter, mem_univ, true_and, mem_singleton]
        constructor
        · intro hx
          by_contra hxw
          have he1 := sym2_eq_of_mem_of_ne hxw hx.1 hw.1
          have hf1 := sym2_eq_of_mem_of_ne hxw hx.2 hw.2
          exact hval_ne (he1.trans hf1.symm)
        · rintro rfl; exact hw
      have hc_emp : ((disjointEdgePairs G).filter fun P =>
          (e : Sym2 V) ∈ P ∧ (f : Sym2 V) ∈ P) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro P hP
        rw [mem_filter] at hP
        have hP_card : P.card = 2 := by
          rw [mem_disjointEdgePairs_iff, edgePairs, mem_powersetCard] at hP
          exact hP.1.1.2
        have hpair_sub : ({(e : Sym2 V), (f : Sym2 V)} : Finset (Sym2 V)) ⊆ P := by
          intro g hg
          simp only [mem_insert, mem_singleton] at hg
          rcases hg with rfl | rfl
          · exact hP.2.1
          · exact hP.2.2
        have hP_eq : ({(e : Sym2 V), (f : Sym2 V)} : Finset (Sym2 V)) = P :=
          Finset.eq_of_subset_of_card_le hpair_sub (by rw [hP_card, Finset.card_pair hval_ne])
        rw [← hP_eq, pair_mem_disjointEdgePairs_iff G he_fin hf_fin] at hP
        exact hP.1.2 w hw
      rw [hv_sing, Finset.card_singleton, hc_emp, Finset.card_empty]
      simp
    · push Not at hshare
      have hv_emp : (Finset.univ.filter fun x : V => x ∈ (e : Sym2 V) ∧ x ∈ (f : Sym2 V)) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro x hx
        rw [mem_filter] at hx
        exact hshare x hx.2.1 hx.2.2
      have hc_sing : ((disjointEdgePairs G).filter fun P =>
          (e : Sym2 V) ∈ P ∧ (f : Sym2 V) ∈ P) = {({(e : Sym2 V), (f : Sym2 V)} : Finset (Sym2 V))} := by
        ext P
        simp only [mem_filter, mem_singleton]
        constructor
        · rintro ⟨hP, heP, hfP⟩
          have hP_card : P.card = 2 := by
            rw [mem_disjointEdgePairs_iff, edgePairs, mem_powersetCard] at hP
            exact hP.1.2
          have hsub : ({(e : Sym2 V), (f : Sym2 V)} : Finset (Sym2 V)) ⊆ P := by
            intro g hg
            simp only [mem_insert, mem_singleton] at hg
            rcases hg with rfl | rfl <;> assumption
          exact (Finset.eq_of_subset_of_card_le hsub
            (by rw [hP_card, Finset.card_pair hval_ne])).symm
        · rintro rfl
          refine ⟨(pair_mem_disjointEdgePairs_iff G he_fin hf_fin).mpr
            ⟨hval_ne, fun w ⟨h1, h2⟩ => hshare w h1 h2⟩, by simp, by simp⟩
      rw [hv_emp, Finset.card_empty, hc_sing, Finset.card_singleton]
      simp

/-- **Theorem 3.2 Rank Corollary (`scoppetto_rank_le`)**: For **every** finite Mathlib
`SimpleGraph V`, $\operatorname{rank}_{\mathbb{F}_2}(J_m - I_m + D_G) \le
\operatorname{rank}_{\mathbb{F}_2}(B)$, answering in the negative the question in Scoppetto
(`arXiv:2610.17508`, §7.1) of whether this specific $\mathbb{F}_2$ rank inequality bounds
edge density $m$ (extending Scoppetto's $C_4$ example to every finite simple graph; this
addresses the identity $B^T B = J_m - I_m + D_G$ and its rank inequality, not every
possible rank constraint on geometric realizability). -/
theorem scoppetto_rank_le :
    (scoppettoJ G - 1 + scoppettoD G).rank ≤ (scoppettoB G).rank := by
  rw [← scoppetto_B_transpose_mul_B G]
  exact Matrix.rank_mul_le_right (scoppettoB G)ᵀ (scoppettoB G)

/-- Dimension-bounded rank corollary: $\operatorname{rank}_{\mathbb{F}_2}(J_m - I_m + D_G) \le
\min(m,\, n + X(G))$ for every finite simple graph `G`. -/
theorem scoppetto_rank_le_min :
    (scoppettoJ G - 1 + scoppettoD G).rank ≤
      min G.edgeFinset.card (Fintype.card V + thrackleCrossings G) := by
  refine le_trans (scoppetto_rank_le G) (le_min ?_ ?_)
  · refine le_trans (Matrix.rank_le_card_width (scoppettoB G)) ?_
    rw [SimpleGraph.edgeFinset, Set.toFinset_card]
  · refine le_trans (Matrix.rank_le_card_height (scoppettoB G)) ?_
    rw [Fintype.card_sum, card_disjointEdgePairSubtype]

end ScoppettoUniversalF2

/-! ### Concrete Instantiations of Theorem 3.2 on $C_4$, $K_4$, $K_5$, and $K_{3,3}$ -/

/-- Edge list and `SimpleGraph (Fin 4)` for the non-thrackleable $4$-cycle $C_4$. -/
def c4Edges : List (ℕ × ℕ) := [(0, 1), (1, 2), (2, 3), (3, 0)]
abbrev c4Graph : SimpleGraph (Fin 4) := graphOfEdgeList 4 c4Edges

/-- Complete graphs $K_4$, $K_5$ and complete bipartite graph $K_{3,3}$ as decidable Mathlib
`SimpleGraph`s. -/
abbrev k4Graph : SimpleGraph (Fin 4) := ⊤
abbrev k5Graph : SimpleGraph (Fin 5) := ⊤
def k33Edges : List (ℕ × ℕ) :=
  [(0, 3), (0, 4), (0, 5), (1, 3), (1, 4), (1, 5), (2, 3), (2, 4), (2, 5)]
abbrev k33Graph : SimpleGraph (Fin 6) := graphOfEdgeList 6 k33Edges

theorem scoppetto_nonvacuity_c4_k4_k5_k33 :
    (c4Graph.edgeFinset.card = 4 ∧ thrackleCrossings c4Graph = 2 ∧
      (scoppettoJ c4Graph - 1 + scoppettoD c4Graph).rank ≤ (scoppettoB c4Graph).rank) ∧
    (k4Graph.edgeFinset.card = 6 ∧ thrackleCrossings k4Graph = 3 ∧
      (scoppettoJ k4Graph - 1 + scoppettoD k4Graph).rank ≤ (scoppettoB k4Graph).rank) ∧
    (k5Graph.edgeFinset.card = 10 ∧ thrackleCrossings k5Graph = 15 ∧
      (scoppettoJ k5Graph - 1 + scoppettoD k5Graph).rank ≤ (scoppettoB k5Graph).rank) ∧
    (k33Graph.edgeFinset.card = 9 ∧ thrackleCrossings k33Graph = 18 ∧
      (scoppettoJ k33Graph - 1 + scoppettoD k33Graph).rank ≤ (scoppettoB k33Graph).rank) := by
  refine ⟨⟨by decide, by decide, scoppetto_rank_le c4Graph⟩,
          ⟨by decide, by decide, scoppetto_rank_le k4Graph⟩,
          ⟨by decide, by decide, scoppetto_rank_le k5Graph⟩,
          ⟨by decide, by decide, scoppetto_rank_le k33Graph⟩⟩

/-! ### Part 2: Theorem 2.1 — Odd Crossing-Sum Identity, Bicyclic Scalar Face-Degree Data, & Parameter-List Census -/

/-- Product of two odd naturals is odd (`(a * b) % 2 = 1`). -/
theorem odd_mul_odd_mod_two {a b : ℕ} (ha : a % 2 = 1) (hb : b % 2 = 1) :
    (a * b) % 2 = 1 := by
  rw [Nat.mul_mod, ha, hb]

/-- **Theorem 2.1 Odd Crossing-Sum Identity (`odd_odd_dumbbell_crossing_obstruction`)**: Let `Ca`
and `Cb` be finite index types of odd cardinality (`|Ca| % 2 = 1`, `|Cb| % 2 = 1`). For any
odd-valued function `cr : Ca → Cb → ℕ` (`cr e f % 2 = 1`), the double sum
`(∑ e : Ca, ∑ f : Cb, cr e f) % 2 = 1` is odd. (The topological theorem that two disjoint closed
curves in $\mathbb{R}^2$ cross an even number of times is external mathematical context and is not
formalized in Lean.) -/
theorem odd_odd_dumbbell_crossing_obstruction {Ca Cb : Type*} [Fintype Ca] [Fintype Cb]
    (ha : Fintype.card Ca % 2 = 1) (hb : Fintype.card Cb % 2 = 1)
    (cr : Ca → Cb → ℕ) (hodd : ∀ e f, cr e f % 2 = 1) :
    (∑ e : Ca, ∑ f : Cb, cr e f) % 2 = 1 := by
  have hcast : (((∑ e : Ca, ∑ f : Cb, cr e f : ℕ) : ZMod 2)) = 1 := by
    push_cast
    have h1 : ∀ e : Ca, ∀ f : Cb, (cr e f : ZMod 2) = 1 := by
      intro e f
      have hmod := hodd e f
      have hdiv : cr e f = 2 * (cr e f / 2) + 1 := by omega
      rw [hdiv]
      push_cast
      have h2 : (2 : ZMod 2) = 0 := by decide
      rw [h2, zero_mul, zero_add]
    simp_rw [h1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    have ha_z : (Fintype.card Ca : ZMod 2) = 1 := by
      have : Fintype.card Ca = 2 * (Fintype.card Ca / 2) + 1 := by omega
      rw [this]; push_cast
      have h2 : (2 : ZMod 2) = 0 := by decide
      rw [h2, zero_mul, zero_add]
    have hb_z : (Fintype.card Cb : ZMod 2) = 1 := by
      have : Fintype.card Cb = 2 * (Fintype.card Cb / 2) + 1 := by omega
      rw [this]; push_cast
      have h2 : (2 : ZMod 2) = 0 := by decide
      rw [h2, zero_mul, zero_add]
    rw [ha_z, hb_z, mul_one]
  by_contra h0
  have hmod0 : (∑ e : Ca, ∑ f : Cb, cr e f) % 2 = 0 := by omega
  have hdiv : ∑ e : Ca, ∑ f : Cb, cr e f = 2 * ((∑ e : Ca, ∑ f : Cb, cr e f) / 2) := by omega
  rw [hdiv] at hcast
  push_cast at hcast
  have h2 : (2 : ZMod 2) = 0 := by decide
  rw [h2, zero_mul] at hcast
  exact zero_ne_one hcast

/-- Specializes `odd_odd_dumbbell_crossing_obstruction` to `Fin 3 → Fin 3 → ℕ` (the arithmetic
odd-sum half of the $C_3 \sqcup C_3$ parity obstruction; the topological even-intersection step
is outside Lean), contrasting with the combinatorial DCEL witness `c3_disjoint_c6_is_thrackle` on
$C_3 \sqcup C_6$. -/
theorem c3_disjoint_c3_obstructed (cr : Fin 3 → Fin 3 → ℕ) (hodd : ∀ e f, cr e f % 2 = 1) :
    (∑ e : Fin 3, ∑ f : Fin 3, cr e f) % 2 = 1 :=
  odd_odd_dumbbell_crossing_obstruction (by decide) (by decide) cr hodd

/-- Parameterization of connected simple bicyclic graphs ($m = n + 1, \delta \ge 2$). -/
inductive BicyclicParam where
  | theta (a b c : ℕ)
  | wedge (a b : ℕ)
  | dumbbell (a b ell : ℕ)
  deriving DecidableEq, Repr

/-- Vertex count $n$ of a bicyclic graph parameter. -/
def BicyclicParam.numVerts : BicyclicParam → ℕ
  | .theta a b c => a + b + c - 1
  | .wedge a b => a + b - 1
  | .dumbbell a b ell => a + b + ell - 1

/-- Edge count $m = n + 1$ of a bicyclic graph parameter. -/
def BicyclicParam.numEdges : BicyclicParam → ℕ
  | .theta a b c => a + b + c
  | .wedge a b => a + b
  | .dumbbell a b ell => a + b + ell

/-- Simplicity and $C_4$-freeness validity conditions on `BicyclicParam`. -/
def BicyclicParam.ValidC4Free : BicyclicParam → Prop
  | .theta a b c =>
    1 ≤ a ∧ a ≤ b ∧ b ≤ c ∧ 3 ≤ a + b ∧ a + b ≠ 4 ∧ a + c ≠ 4 ∧ b + c ≠ 4
  | .wedge a b =>
    3 ≤ a ∧ a ≤ b ∧ a ≠ 4 ∧ b ≠ 4
  | .dumbbell a b ell =>
    1 ≤ ell ∧ 3 ≤ a ∧ a ≤ b ∧ a ≠ 4 ∧ b ≠ 4

/-- Exact obstruction predicate of Theorem 2.1: proper dumbbell $\mathrm{DB}(a, b, \ell)$ with
$\ell \ge 1$ and $a, b$ both odd. -/
def BicyclicParam.isOddOddProperDumbbell : BicyclicParam → Bool
  | .dumbbell a b ell => Nat.ble 1 ell && Nat.beq (a % 2) 1 && Nat.beq (b % 2) 1
  | _ => false

/-- **Theorem 2.1 Scalar Face-Degree Realization (`bicyclic_complementary_cellular_realization`)**:
Every valid $C_4$-free `BicyclicParam` NOT of the form `dumbbell a b ell` ($\ell \ge 1, a, b$ odd)
admits numerical scalar face-degree data `E : CellularEmbedding` ($\chi \in \{1, 2\}$,
$n + |F| = m + \chi$, $\sum d(F) = 2 m$, all face degrees even and $\ge 6$). Note that
`CellularEmbedding` records scalar face-degree counts only and does not construct a topological
surface embedding or generalized-thrackle drawing in Lean. -/
theorem bicyclic_complementary_cellular_realization (B : BicyclicParam)
    (hval : B.ValidC4Free) (hnot : B.isOddOddProperDumbbell = false) :
    ∃ E : CellularEmbedding, E.n = B.numVerts ∧ E.m = B.numEdges := by
  rcases B with ⟨a, b, c⟩ | ⟨a, b⟩ | ⟨a, b, ell⟩
  · -- Case 1: Theta graph `θ_{a, b, c}`
    rcases hval with ⟨ha1, hab, hbc, hab3, hab4, hac4, hbc4⟩
    by_cases hpar : a % 2 = b % 2 ∧ b % 2 = c % 2
    · -- Bipartite theta on S^2 (`chi = 2`, 3 even faces `a+b, a+c, b+c ≥ 6`)
      let fd : Fin 3 → ℕ
        | ⟨0, _⟩ => a + b
        | ⟨1, _⟩ => a + c
        | ⟨2, _⟩ => b + c
      refine ⟨{
        n := a + b + c - 1
        m := a + b + c
        chi := 2
        Face := Fin 3
        instFintypeFace := inferInstance
        instDecidableEqFace := inferInstance
        faceDeg := fd
        chi_valid := Or.inr rfl
        euler := by simp; omega
        handshaking := by simp [Fin.sum_univ_three, fd]; omega
        face_even := fun f => Nat.even_iff.mpr (by fin_cases f <;> (dsimp only [fd]; omega))
        face_ge_six := fun f => by
          fin_cases f <;> (dsimp [fd]; omega)
      }, rfl, rfl⟩
    · -- Non-bipartite theta on RP^2 (`chi = 1`, 2 even faces): two of `{a, b, c}` share parity
      by_cases hab_p : a % 2 = b % 2
      · let fd : Fin 2 → ℕ | ⟨0, _⟩ => a + b | ⟨1, _⟩ => a + b + 2 * c
        refine ⟨{
          n := a + b + c - 1, m := a + b + c, chi := 1, Face := Fin 2,
          instFintypeFace := inferInstance, instDecidableEqFace := inferInstance,
          faceDeg := fd, chi_valid := Or.inl rfl,
          euler := by simp; omega,
          handshaking := by simp [Fin.sum_univ_two, fd]; omega,
          face_even := fun f => Nat.even_iff.mpr (by fin_cases f <;> (dsimp only [fd]; omega)),
          face_ge_six := fun f => by fin_cases f <;> (dsimp [fd]; omega)
        }, rfl, rfl⟩
      · by_cases hac_p : a % 2 = c % 2
        · let fd : Fin 2 → ℕ | ⟨0, _⟩ => a + c | ⟨1, _⟩ => a + c + 2 * b
          refine ⟨{
            n := a + b + c - 1, m := a + b + c, chi := 1, Face := Fin 2,
            instFintypeFace := inferInstance, instDecidableEqFace := inferInstance,
            faceDeg := fd, chi_valid := Or.inl rfl,
            euler := by simp; omega,
            handshaking := by simp [Fin.sum_univ_two, fd]; omega,
            face_even := fun f => Nat.even_iff.mpr (by fin_cases f <;> (dsimp only [fd]; omega)),
            face_ge_six := fun f => by fin_cases f <;> (dsimp [fd]; omega)
          }, rfl, rfl⟩
        · have hbc_p : b % 2 = c % 2 := by omega
          let fd : Fin 2 → ℕ | ⟨0, _⟩ => b + c | ⟨1, _⟩ => b + c + 2 * a
          refine ⟨{
            n := a + b + c - 1, m := a + b + c, chi := 1, Face := Fin 2,
            instFintypeFace := inferInstance, instDecidableEqFace := inferInstance,
            faceDeg := fd, chi_valid := Or.inl rfl,
            euler := by simp; omega,
            handshaking := by simp [Fin.sum_univ_two, fd]; omega,
            face_even := fun f => Nat.even_iff.mpr (by fin_cases f <;> (dsimp only [fd]; omega)),
            face_ge_six := fun f => by fin_cases f <;> (dsimp [fd]; omega)
          }, rfl, rfl⟩
  · -- Case 2: Cycle wedge `C_a · C_b`
    rcases hval with ⟨ha3, hab, ha4, hb4⟩
    by_cases hev : a % 2 = 0 ∧ b % 2 = 0
    · -- Even-even wedge on S^2 (`chi = 2`, faces `a, b, a+b ≥ 6`)
      let fd : Fin 3 → ℕ | ⟨0, _⟩ => a | ⟨1, _⟩ => b | ⟨2, _⟩ => a + b
      refine ⟨{
        n := a + b - 1, m := a + b, chi := 2, Face := Fin 3,
        instFintypeFace := inferInstance, instDecidableEqFace := inferInstance,
        faceDeg := fd, chi_valid := Or.inr rfl,
        euler := by simp; omega,
        handshaking := by simp [Fin.sum_univ_three, fd]; omega,
        face_even := fun f => Nat.even_iff.mpr (by fin_cases f <;> (dsimp only [fd]; omega)),
        face_ge_six := fun f => by fin_cases f <;> (dsimp [fd]; omega)
      }, rfl, rfl⟩
    · by_cases hboth_odd : a % 2 = 1 ∧ b % 2 = 1
      · -- Odd-odd wedge on RP^2 (`chi = 1`, two faces of even size `a + b ≥ 6`)
        let fd : Fin 2 → ℕ | ⟨0, _⟩ => a + b | ⟨1, _⟩ => a + b
        refine ⟨{
          n := a + b - 1, m := a + b, chi := 1, Face := Fin 2,
          instFintypeFace := inferInstance, instDecidableEqFace := inferInstance,
          faceDeg := fd, chi_valid := Or.inl rfl,
          euler := by simp; omega,
          handshaking := by simp [Fin.sum_univ_two, fd]; omega,
          face_even := fun f => Nat.even_iff.mpr (by fin_cases f <;> (dsimp only [fd]; omega)),
          face_ge_six := fun f => by fin_cases f <;> (dsimp [fd]; omega)
        }, rfl, rfl⟩
      · -- Mixed odd-even wedge on RP^2 (`chi = 1`, faces `even_cyc` and `even_cyc + 2*odd_cyc`)
        by_cases ha_ev : a % 2 = 0
        · have hb_odd : b % 2 = 1 := by omega
          let fd : Fin 2 → ℕ | ⟨0, _⟩ => a | ⟨1, _⟩ => a + 2 * b
          refine ⟨{
            n := a + b - 1, m := a + b, chi := 1, Face := Fin 2,
            instFintypeFace := inferInstance, instDecidableEqFace := inferInstance,
            faceDeg := fd, chi_valid := Or.inl rfl,
            euler := by simp; omega,
            handshaking := by simp [Fin.sum_univ_two, fd]; omega,
            face_even := fun f => Nat.even_iff.mpr (by fin_cases f <;> (dsimp only [fd]; omega)),
            face_ge_six := fun f => by fin_cases f <;> (dsimp [fd]; omega)
          }, rfl, rfl⟩
        · have hb_ev : b % 2 = 0 := by omega
          let fd : Fin 2 → ℕ | ⟨0, _⟩ => b | ⟨1, _⟩ => b + 2 * a
          refine ⟨{
            n := a + b - 1, m := a + b, chi := 1, Face := Fin 2,
            instFintypeFace := inferInstance, instDecidableEqFace := inferInstance,
            faceDeg := fd, chi_valid := Or.inl rfl,
            euler := by simp; omega,
            handshaking := by simp [Fin.sum_univ_two, fd]; omega,
            face_even := fun f => Nat.even_iff.mpr (by fin_cases f <;> (dsimp only [fd]; omega)),
            face_ge_six := fun f => by fin_cases f <;> (dsimp [fd]; omega)
          }, rfl, rfl⟩
  · -- Case 3: Proper dumbbell `DB(a, b, ell)` (`ell ≥ 1`, NOT both `a, b` odd)
    rcases hval with ⟨hell, ha3, hab, ha4, hb4⟩
    by_cases hev : a % 2 = 0 ∧ b % 2 = 0
    · -- Even-even dumbbell on S^2 (`chi = 2`, faces `a, b, a + b + 2*ell ≥ 6`)
      let fd : Fin 3 → ℕ | ⟨0, _⟩ => a | ⟨1, _⟩ => b | ⟨2, _⟩ => a + b + 2 * ell
      refine ⟨{
        n := a + b + ell - 1, m := a + b + ell, chi := 2, Face := Fin 3,
        instFintypeFace := inferInstance, instDecidableEqFace := inferInstance,
        faceDeg := fd, chi_valid := Or.inr rfl,
        euler := by simp; omega,
        handshaking := by simp [Fin.sum_univ_three, fd]; omega,
        face_even := fun f => Nat.even_iff.mpr (by fin_cases f <;> (dsimp only [fd]; omega)),
        face_ge_six := fun f => by fin_cases f <;> (dsimp [fd]; omega)
      }, rfl, rfl⟩
    · -- Odd-even dumbbell on RP^2 (`chi = 1`)
      by_cases ha_ev : a % 2 = 0
      · let fd : Fin 2 → ℕ | ⟨0, _⟩ => a | ⟨1, _⟩ => a + 2 * b + 2 * ell
        refine ⟨{
          n := a + b + ell - 1, m := a + b + ell, chi := 1, Face := Fin 2,
          instFintypeFace := inferInstance, instDecidableEqFace := inferInstance,
          faceDeg := fd, chi_valid := Or.inl rfl,
          euler := by simp; omega,
          handshaking := by simp [Fin.sum_univ_two, fd]; omega,
          face_even := fun f => Nat.even_iff.mpr (by fin_cases f <;> (dsimp only [fd]; omega)),
          face_ge_six := fun f => by fin_cases f <;> (dsimp [fd]; omega)
        }, rfl, rfl⟩
      · have hb_ev : b % 2 = 0 := by
          by_contra hb_ne
          have ha_odd : a % 2 = 1 := by omega
          have hb_odd : b % 2 = 1 := by omega
          have htrue : (BicyclicParam.dumbbell a b ell).isOddOddProperDumbbell = true := by
            simp [BicyclicParam.isOddOddProperDumbbell, Nat.ble_eq, hell, ha_odd, hb_odd]
          rw [htrue] at hnot
          exact Bool.noConfusion hnot
        let fd : Fin 2 → ℕ | ⟨0, _⟩ => b | ⟨1, _⟩ => b + 2 * a + 2 * ell
        refine ⟨{
          n := a + b + ell - 1, m := a + b + ell, chi := 1, Face := Fin 2,
          instFintypeFace := inferInstance, instDecidableEqFace := inferInstance,
          faceDeg := fd, chi_valid := Or.inl rfl,
          euler := by simp; omega,
          handshaking := by simp [Fin.sum_univ_two, fd]; omega,
          face_even := fun f => Nat.even_iff.mpr (by fin_cases f <;> (dsimp only [fd]; omega)),
          face_ge_six := fun f => by fin_cases f <;> (dsimp [fd]; omega)
        }, rfl, rfl⟩

/-- Enumerates all canonical $C_4$-free connected simple bicyclic parameters across $5 \le n \le
\text{maxN}$. -/
def enumerateBicyclicCandidates (maxN : ℕ) : List BicyclicParam :=
  ((List.range (maxN + 1)).drop 5).flatMap fun nCur =>
    let thetas := ((List.range (nCur + 1)).drop 1).flatMap fun a =>
      ((List.range (nCur + 1)).drop a).filterMap fun b =>
        let c := nCur + 1 - a - b
        if Nat.ble b c && Nat.ble 3 (a + b) &&
           (!Nat.beq (a + b) 4) && (!Nat.beq (a + c) 4) && (!Nat.beq (b + c) 4) then
          some (.theta a b c)
        else none
    let wedges := ((List.range (nCur + 1)).drop 3).filterMap fun a =>
      let b := nCur + 1 - a
      if Nat.ble a b && (!Nat.beq a 4) && (!Nat.beq b 4) then
        some (.wedge a b)
      else none
    let dumbbells := ((List.range nCur).drop 1).flatMap fun ell =>
      ((List.range (nCur + 1)).drop 3).filterMap fun a =>
        let b := nCur + 1 - ell - a
        if Nat.ble a b && (!Nat.beq a 4) && (!Nat.beq b 4) then
          some (.dumbbell a b ell)
        else none
    thetas ++ wedges ++ dumbbells

/-- Exact parameter-list count over `enumerateBicyclicCandidates 10` (`38` total entries = `28`
satisfying `!isOddOddProperDumbbell` + `10` satisfying `isOddOddProperDumbbell`). Identifying the
`28` complementary entries as generalized thrackles or constructing drawings for them is outside
Lean. -/
theorem bicyclic_census_n5_to_10 :
    (enumerateBicyclicCandidates 10).length = 38 ∧
    ((enumerateBicyclicCandidates 10).countP fun B => !B.isOddOddProperDumbbell) = 28 ∧
    ((enumerateBicyclicCandidates 10).countP fun B => B.isOddOddProperDumbbell) = 10 := by
  decide

/-! ### Part 3: Theorem 3.1 — Arithmetic & Parameter Identities for Conway Odd-Cycle Doubling -/

/-- **Theorem 3.1 Deficit Parameter Identity (`conway_doubling_deficit_invariance`)**: Arithmetic
identity verifying that shifting $(n, m) \mapsto (N, M) = (n + k, m + k)$ preserves
$M - N = m - n$ (and preserves $M = N + 1$ when $m = n + 1$). -/
theorem conway_doubling_deficit_invariance (n m k : ℕ) :
    let N := n + k
    let M := m + k
    (M : ℤ) - (N : ℤ) = (m : ℤ) - (n : ℤ) ∧
    (m = n + 1 → M = N + 1) := by
  refine ⟨by push_cast; ring, fun h => by omega⟩

/-- **Theorem 3.1(1a) Parameter Identity (`conwayDoubleWedge_odd_odd`)**: Count and cycle-length
parity identities comparing `BicyclicParam.wedge a b` (odd $a, b$) against the supplied output
parameter `BicyclicParam.theta a a b` ($N = n + a, M = m + a$, with $2a$ and $a + b$ even;
numerically checked on `(3,3) ↦ (3,3,3)`). The graph-level odd-cycle doubling operation and graph
isomorphism $D_{C_a}(C_a \cdot C_b) \cong \theta_{a,a,b}$ are outside Lean. -/
theorem conwayDoubleWedge_odd_odd {a b : ℕ} (ha : Odd a) (hb : Odd b) (ha1 : 1 ≤ a) :
    let G := BicyclicParam.wedge a b
    let H := BicyclicParam.theta a a b
    H.numVerts = G.numVerts + a ∧
    H.numEdges = G.numEdges + a ∧
    Even (a + a) ∧ Even (a + b) ∧
    (BicyclicParam.theta 3 3 3).numVerts = (BicyclicParam.wedge 3 3).numVerts + 3 := by
  rcases ha with ⟨ka, rfl⟩
  rcases hb with ⟨kb, rfl⟩
  refine ⟨?_, ?_, ⟨2 * ka + 1, by omega⟩, ⟨ka + kb + 1, by omega⟩, rfl⟩ <;>
    simp [BicyclicParam.numVerts, BicyclicParam.numEdges] <;> omega

/-- **Theorem 3.1(1b) Parameter Identity (`conwayDoubleWedge_odd_even`)**: Count and cycle-length
parity identities comparing `BicyclicParam.wedge a b` (odd $a$, even $b$) against the supplied
output parameter `BicyclicParam.wedge (2 * a) b` ($N = n + a, M = m + a$, with $2a$ and $b$ even).
The graph-level doubling operation and output graph isomorphism are outside Lean. -/
theorem conwayDoubleWedge_odd_even {a b : ℕ} (_ha : Odd a) (hb : Even b) (ha1 : 1 ≤ a) :
    let G := BicyclicParam.wedge a b
    let H := BicyclicParam.wedge (2 * a) b
    H.numVerts = G.numVerts + a ∧
    H.numEdges = G.numEdges + a ∧
    Even (2 * a) ∧ Even b := by
  refine ⟨?_, ?_, ⟨a, by omega⟩, hb⟩ <;>
    simp [BicyclicParam.numVerts, BicyclicParam.numEdges] <;> omega

/-- **Theorem 3.1(2) Parameter Identity (`conwayDoubleTheta_laws`)**: Count and cycle-length parity
identities comparing `BicyclicParam.theta x y z` (odd $x$, even $y$, $k = x + y$) against the
supplied output parameters `BicyclicParam.theta y z (2 * x + y)` (when $z$ is even) and
`BicyclicParam.theta x z (x + 2 * y)` (when $z$ is odd), checking $N = n + k$, $M = m + k$, even
cycle-length sums, and the calibration `(2,3,3) ↦ (3,3,7)`. The graph-level doubling operation and
output graph isomorphisms are outside Lean. -/
theorem conwayDoubleTheta_laws {x y z : ℕ} (hx : Odd x) (hy : Even y) (hz1 : 1 ≤ z) :
    let G := BicyclicParam.theta x y z
    let k := x + y
    (Even z →
      let H := BicyclicParam.theta y z (2 * x + y)
      H.numVerts = G.numVerts + k ∧ H.numEdges = G.numEdges + k ∧
      Even (y + z) ∧ Even (y + (2 * x + y)) ∧ Even (z + (2 * x + y))) ∧
    (Odd z →
      let H := BicyclicParam.theta x z (x + 2 * y)
      H.numVerts = G.numVerts + k ∧ H.numEdges = G.numEdges + k ∧
      Even (x + z) ∧ Even (x + (x + 2 * y)) ∧ Even (z + (x + 2 * y))) ∧
    (BicyclicParam.theta 3 3 7).numVerts = (BicyclicParam.theta 2 3 3).numVerts + 5 := by
  rcases hx with ⟨kx, rfl⟩
  rcases hy with ⟨ky, rfl⟩
  refine ⟨fun hze => ?_, fun hzo => ?_, rfl⟩
  · rcases hze with ⟨kz, rfl⟩
    refine ⟨?_, ?_, ⟨ky + kz, by omega⟩, ⟨2 * ky + 2 * kx + 1, by omega⟩,
      ⟨kz + 2 * kx + ky + 1, by omega⟩⟩ <;>
      simp [BicyclicParam.numVerts, BicyclicParam.numEdges] <;> omega
  · rcases hzo with ⟨kz, rfl⟩
    refine ⟨?_, ?_, ⟨kx + kz + 1, by omega⟩, ⟨2 * kx + 2 * ky + 1, by omega⟩,
      ⟨kz + kx + 2 * ky + 1, by omega⟩⟩ <;>
      simp [BicyclicParam.numVerts, BicyclicParam.numEdges] <;> omega

/-! ### Part 4: Theorem 3.3 — Minimal $\Delta X = +2$ Spherical Quasi-Thrackle DCEL Witnesses -/

/-- On any quasi-thrackle drawing whose non-adjacent edge pairs `S` each cross an odd number of
times (`cr p % 2 = 1`), if at least one pair `p₀ ∈ S` has `cr p₀ ≠ 1`, then `cr p₀ ≥ 3` and total
crossings satisfy `S.card + 2 ≤ ∑ p ∈ S, cr p` ($\Delta X \ge +2$). -/
theorem quasi_thrackle_excess_ge_two {α : Type*} [DecidableEq α] (S : Finset α) (cr : α → ℕ)
    (hodd : ∀ p ∈ S, cr p % 2 = 1)
    {p₀ : α} (hp₀ : p₀ ∈ S) (hne1 : cr p₀ ≠ 1) :
    S.card + 2 ≤ ∑ p ∈ S, cr p := by
  have hge1 : ∀ p ∈ S, 1 ≤ cr p := fun p hp => by have := hodd p hp; omega
  have hge3 : 3 ≤ cr p₀ := by have := hodd p₀ hp₀; omega
  have hsplit : ∑ p ∈ S, cr p = cr p₀ + ∑ p ∈ S.erase p₀, cr p :=
    (Finset.add_sum_erase S cr hp₀).symm
  have herase : (S.erase p₀).card ≤ ∑ p ∈ S.erase p₀, cr p := by
    rw [Finset.card_eq_sum_ones]
    exact Finset.sum_le_sum fun p hp => hge1 p (Finset.mem_of_mem_erase hp)
  have hcard : (S.erase p₀).card + 1 = S.card := Finset.card_erase_add_one hp₀
  omega

/-- Edge list and Mathlib `SimpleGraph (Fin 5)` for Bowtie $K_1 + 2K_2 = C_3 \cdot C_3$. -/
def bowtieEdges : List (ℕ × ℕ) :=
  [(0, 1), (1, 2), (2, 0), (0, 3), (0, 4), (3, 4)]

abbrev bowtieGraph : SimpleGraph (Fin 5) := graphOfEdgeList 5 bowtieEdges

theorem card_edges_bowtieGraph : bowtieGraph.edgeFinset.card = 6 := by decide
theorem crossings_bowtieGraph : thrackleCrossings bowtieGraph = 5 := by decide

/-- Combinatorial $1$-triple-crossing ($\Delta X = +2$) DCEL data for Bowtie
$K_1 + 2K_2$ ($n = 5, m = 6, X = 5, X_Q = 7, V^\times = 12, E^\times = 20, F^\times = 10$);
checked in Lean by `checkSphericalDCEL` (single-orbit vertex rotation at original vertices `< 5`
verified separately outside `checkSphericalDCEL`). -/
def bowtieQuasiDCEL : PlanarizedDCEL where
  origOfSeg := [0, 1, 2, 1, 3, 3, 1, 4, 4, 1, 5, 2, 5, 1, 5, 0, 5, 1, 5, 5]
  dartOrigin := [
    10, 1, 5, 7, 8, 0, 11, 1, 0, 5, 5, 3, 6, 9, 0, 6, 6, 4, 7, 2,
    3, 7, 8, 2, 7, 8, 9, 5, 8, 9, 10, 0, 9, 10, 11, 6, 10, 11, 11, 4
  ]
  nxt := [
    7, 33, 21, 9, 14, 25, 1, 37, 27, 5, 20, 2, 29, 16, 12, 31, 39, 35, 23, 24,
    18, 11, 19, 28, 22, 3, 10, 32, 26, 4, 8, 36, 30, 13, 15, 38, 34, 0, 17, 6
  ]

theorem check_bowtieQuasiDCEL :
    checkSphericalDCEL 5 bowtieEdges bowtieQuasiDCEL false 12 20 10 1 = true := by decide

/-- **Theorem 3.3(1) (`bowtie_quasi_thrackle_delta_two`)**: Combinatorial `ValidSphericalDCEL`
record for $K_1 + 2K_2$ with $1$ triple-crossing pair ($\Delta X = 7 - 5 = +2$), covering the
invariants checked by `checkSphericalDCEL` (single-orbit vertex rotation at original vertices
`< 5` is checked separately outside `checkSphericalDCEL`). -/
theorem bowtie_quasi_thrackle_delta_two :
    ValidSphericalDCEL 5 bowtieEdges bowtieQuasiDCEL false 12 20 10 1 :=
  validSphericalDCEL_of_check check_bowtieQuasiDCEL

/-- Edge list and Mathlib `SimpleGraph (Fin 8)` for bipartite $\theta_{3,3,3} = \mathrm{DB}(6,6,-3)$. -/
def theta333Edges : List (ℕ × ℕ) :=
  [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 0), (0, 6), (6, 7), (7, 3)]

abbrev theta333Graph : SimpleGraph (Fin 8) := graphOfEdgeList 8 theta333Edges

theorem card_edges_theta333Graph : theta333Graph.edgeFinset.card = 9 := by decide
theorem crossings_theta333Graph : thrackleCrossings theta333Graph = 24 := by decide

/-- Combinatorial $1$-triple-crossing ($\Delta X = +2$) DCEL data for
bipartite $\theta_{3,3,3}$ ($n = 8, m = 9, X = 24, X_Q = 26, V^\times = 34, E^\times = 61,
F^\times = 29$); checked in Lean by `checkSphericalDCEL` (single-orbit vertex rotation at original
vertices `< 8` verified separately outside `checkSphericalDCEL`). -/
def theta333QuasiDCEL : PlanarizedDCEL where
  origOfSeg := [
    0, 1, 0, 2, 2, 0, 3, 1, 3, 3, 1, 4, 2, 4, 1, 4, 0, 4, 1, 4, 4,
    1, 5, 3, 5, 2, 5, 5, 2, 6, 3, 6, 1, 6, 4, 6, 6, 1, 7, 2, 7, 4,
    7, 3, 7, 0, 7, 5, 7, 7, 5, 8, 0, 8, 6, 8, 1, 8, 4, 8, 8
  ]
  dartOrigin := [
    8, 9, 10, 11, 8, 0, 12, 8, 18, 19, 14, 1, 20, 17, 15, 1, 26, 10, 10, 4, 11, 2, 4, 11,
    24, 2, 11, 25, 23, 10, 12, 33, 30, 27, 22, 14, 16, 21, 14, 15, 15, 5, 16, 15, 5, 16,
    17, 9, 29, 28, 18, 8, 17, 18, 18, 0, 19, 3, 0, 19, 20, 3, 19, 20, 21, 13, 20, 21, 22,
    13, 21, 22, 31, 6, 23, 32, 6, 23, 24, 12, 23, 24, 25, 12, 24, 25, 26, 9, 25, 26, 27, 9,
    26, 27, 28, 17, 27, 28, 28, 7, 29, 16, 7, 29, 30, 14, 29, 30, 31, 22, 30, 31, 32, 13,
    31, 32, 33, 13, 32, 33, 33, 3
  ]
  nxt := [
    47, 7, 23, 17, 58, 51, 4, 83, 59, 53, 15, 35, 95, 63, 11, 39, 29, 89, 22, 2, 25, 26,
    20, 19, 21, 81, 85, 3, 18, 77, 119, 6, 93, 107, 105, 71, 67, 45, 43, 10, 44, 14, 40,
    101, 42, 41, 91, 52, 97, 103, 0, 54, 50, 13, 5, 8, 121, 62, 56, 55, 57, 66, 60, 9, 117,
    70, 64, 12, 65, 109, 68, 37, 76, 111, 115, 80, 74, 73, 30, 84, 78, 28, 79, 88, 82, 24,
    1, 92, 86, 27, 87, 96, 90, 16, 46, 98, 94, 33, 102, 49, 36, 106, 100, 99, 38, 110, 104,
    48, 34, 114, 108, 32, 69, 118, 112, 72, 113, 120, 116, 75, 61, 31
  ]

set_option maxRecDepth 20000 in
theorem check_theta333QuasiDCEL :
    checkSphericalDCEL 8 theta333Edges theta333QuasiDCEL false 34 61 29 1 = true := by decide

/-- **Theorem 3.3(2) (`theta333_quasi_thrackle_delta_two`)**: Combinatorial `ValidSphericalDCEL`
record for bipartite $\theta_{3,3,3}$ with $1$ triple-crossing pair ($\Delta X = 26 - 24 = +2$),
covering the invariants checked by `checkSphericalDCEL` (single-orbit vertex rotation at original
vertices `< 8` is checked separately outside `checkSphericalDCEL`). -/
theorem theta333_quasi_thrackle_delta_two :
    ValidSphericalDCEL 8 theta333Edges theta333QuasiDCEL false 34 61 29 1 :=
  validSphericalDCEL_of_check check_theta333QuasiDCEL

end ConwayThrackle
