/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ConwayThrackle.BicyclicAndF2
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.Lift
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs

/-!
# Proposition `prop:rank`: the exact ranks of `J - I + D` and of Scoppetto's matrix `B`

This module proves Proposition `prop:rank` of the Draft 1 paper for every finite simple graph
`G` with `m ≥ 1` edges, over `ZMod 2`:

* `rank_JID`: with `p` the number of edges `uv` with `d(u) + d(v) ≡ m (mod 2)`
  (`sameParityCount`), `rank (J - I + D) = m - p + 1` if `p ≥ 1`, and if `p = 0` it is
  `m - 1` for odd `m` and `m` for even `m`;
* `rank_B_eq`: with `disjointEdgeGraph G` the graph `\overline L(G)` on the edges of `G`
  (two edges adjacent when vertex-disjoint) and `componentIncidence G` the matrix whose
  columns are the vectors `B_v χ_i` of its components,
  `rank B = m - c + rank [B_v χ_1 ⋯ B_v χ_c]`;
* `rank_B_of_connected`: if `\overline L(G)` is connected, `rank B = m` when `G` has a vertex
  of odd degree and `rank B = m - 1` otherwise.

`paper_rank` collects the three statements. The matrices `scoppettoJ`, `scoppettoD`,
`scoppettoBv`, `scoppettoBc` and `scoppettoB` are those of `ConwayThrackle.BicyclicAndF2`.
-/

@[expose] public section

namespace ConwayThrackle

open Finset Matrix Module

/-! ### Two facts from linear algebra -/

/-- Two linear maps out of one finite-dimensional space with the same kernel have ranges of the
same dimension (rank-nullity, twice). -/
theorem finrank_range_eq_of_ker_eq {K U W₁ W₂ : Type*} [Field K] [AddCommGroup U]
    [Module K U] [FiniteDimensional K U] [AddCommGroup W₁] [Module K W₁] [AddCommGroup W₂]
    [Module K W₂] (f : U →ₗ[K] W₁) (g : U →ₗ[K] W₂)
    (h : LinearMap.ker f = LinearMap.ker g) :
    finrank K (LinearMap.range f) = finrank K (LinearMap.range g) := by
  have h1 := LinearMap.finrank_range_add_finrank_ker f
  have h2 := LinearMap.finrank_range_add_finrank_ker g
  rw [h] at h1
  omega

theorem zmod2_eq_of_add_eq_zero : ∀ a b : ZMod 2, a + b = 0 → a = b := by decide

theorem zmod2_add_self : ∀ a : ZMod 2, a + a = 0 := by decide

/-- The linear map `x ↦ (∑ i, x i, x|_{p})` used to describe the kernel of `J - I + D`
when `p ≥ 1`. -/
def sumRestrictMap {ι : Type*} [Fintype ι] (p : ι → Prop) :
    (ι → ZMod 2) →ₗ[ZMod 2] ZMod 2 × ({i // p i} → ZMod 2) where
  toFun x := (∑ i, x i, fun q => x q.1)
  map_add' x y := by
    ext <;> simp [Finset.sum_add_distrib]
  map_smul' c x := by
    ext <;> simp [Finset.mul_sum]

@[simp]
theorem sumRestrictMap_apply {ι : Type*} [Fintype ι] (p : ι → Prop) (x : ι → ZMod 2) :
    sumRestrictMap p x = (∑ i, x i, fun q => x q.1) :=
  rfl

/-- The linear map `x ↦ (x i - x i₀)_{i ≠ i₀}`, whose kernel is the constant vectors. -/
def diffMap {ι : Type*} (i0 : ι) : (ι → ZMod 2) →ₗ[ZMod 2] ({i // ¬ i = i0} → ZMod 2) where
  toFun x q := x q.1 - x i0
  map_add' x y := funext fun q => by simp only [Pi.add_apply]; ring
  map_smul' c x := funext fun q => by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

@[simp]
theorem diffMap_apply {ι : Type*} (i0 : ι) (x : ι → ZMod 2) (q : {i // ¬ i = i0}) :
    diffMap i0 x q = x q.1 - x i0 :=
  rfl

section RankExact

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-! ### The rank of `J - I + D` -/

/-- An edge `uv` has *the parity of `m`* when `d(u) + d(v) ≡ m (mod 2)`. -/
abbrev SameParity (e : G.edgeSet) : Prop :=
  edgeDegSum G e % 2 = G.edgeFinset.card % 2

/-- The diagonal entry `D_ee = m + 1 - (d(u) + d(v))` of `scoppettoD G`. -/
def scoppettoDiagEntry (e : G.edgeSet) : ZMod 2 :=
  (G.edgeFinset.card : ZMod 2) + 1 - (edgeDegSum G e : ZMod 2)

theorem scoppettoD_eq_diagonal : scoppettoD G = diagonal (scoppettoDiagEntry G) :=
  rfl

theorem scoppettoDiagEntry_eq_one_iff (e : G.edgeSet) :
    scoppettoDiagEntry G e = 1 ↔ SameParity G e := by
  have key : ∀ x y : ZMod 2, x + 1 - y = 1 ↔ y = x := by decide
  rw [scoppettoDiagEntry, key, ZMod.natCast_eq_natCast_iff']

theorem scoppettoDiagEntry_eq_zero_iff (e : G.edgeSet) :
    scoppettoDiagEntry G e = 0 ↔ ¬ SameParity G e := by
  have key : ∀ x y : ZMod 2, x + 1 - y = 0 ↔ ¬ y = x := by decide
  rw [scoppettoDiagEntry, key, ZMod.natCast_eq_natCast_iff']

/-- Row `e` of `J - I + D` applied to `x`: `∑_f x_f - x_e + D_ee x_e`. -/
theorem jid_mulVec_apply (x : G.edgeSet → ZMod 2) (e : G.edgeSet) :
    ((scoppettoJ G - 1 + scoppettoD G) *ᵥ x) e =
      (∑ f, x f) - x e + scoppettoDiagEntry G e * x e := by
  have hJ : (scoppettoJ G *ᵥ x) e = ∑ f, x f := by
    simp [Matrix.mulVec, dotProduct, scoppettoJ]
  rw [Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec, scoppettoD_eq_diagonal]
  simp only [Pi.add_apply, Pi.sub_apply, Matrix.mulVec_diagonal, hJ]

theorem mem_ker_jid_iff (x : G.edgeSet → ZMod 2) :
    x ∈ LinearMap.ker (scoppettoJ G - 1 + scoppettoD G).mulVecLin ↔
      ∀ e, (∑ f, x f) - x e + scoppettoDiagEntry G e * x e = 0 := by
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, funext_iff]
  simp only [jid_mulVec_apply, Pi.zero_apply]

theorem not_sameParity_of_count_eq_zero (hp : sameParityCount G = 0) (e : G.edgeSet) :
    ¬ SameParity G e :=
  Finset.filter_eq_empty_iff.mp (Finset.card_eq_zero.mp hp) (Finset.mem_univ e)

/-- The case `p ≥ 1` of `rank_JID`. -/
theorem rank_JID_of_pos (hp : 1 ≤ sameParityCount G) :
    (scoppettoJ G - 1 + scoppettoD G).rank = G.edgeFinset.card - sameParityCount G + 1 := by
  obtain ⟨e0, he0⟩ : ∃ e0, SameParity G e0 := by
    obtain ⟨e0, he0⟩ := Finset.card_pos.mp hp
    exact ⟨e0, (Finset.mem_filter.mp he0).2⟩
  have ha0 : scoppettoDiagEntry G e0 = 1 := (scoppettoDiagEntry_eq_one_iff G e0).mpr he0
  have hker : LinearMap.ker (scoppettoJ G - 1 + scoppettoD G).mulVecLin =
      LinearMap.ker (sumRestrictMap fun e : G.edgeSet => ¬ SameParity G e) := by
    ext x
    rw [mem_ker_jid_iff, LinearMap.mem_ker, sumRestrictMap_apply, Prod.ext_iff, funext_iff]
    simp only [Prod.fst_zero, Prod.snd_zero, Pi.zero_apply]
    constructor
    · intro h
      have hs : ∑ f, x f = 0 := by
        have := h e0
        rwa [ha0, one_mul, sub_add_cancel] at this
      refine ⟨hs, fun q => ?_⟩
      have := h q.1
      rwa [(scoppettoDiagEntry_eq_zero_iff G q.1).mpr q.2, zero_mul, add_zero, hs, zero_sub,
        neg_eq_zero] at this
    · rintro ⟨hs, hq⟩ e
      by_cases he : SameParity G e
      · rw [(scoppettoDiagEntry_eq_one_iff G e).mpr he, one_mul, sub_add_cancel, hs]
      · rw [(scoppettoDiagEntry_eq_zero_iff G e).mpr he, (hq ⟨e, he⟩ : x e = 0), hs]
        simp
  have hsurj : Function.Surjective (sumRestrictMap fun e : G.edgeSet => ¬ SameParity G e) := by
    rintro ⟨s, y⟩
    let x' : G.edgeSet → ZMod 2 := fun e => if h : SameParity G e then 0 else y ⟨e, h⟩
    refine ⟨fun e => x' e + if e = e0 then s - ∑ f, x' f else 0, ?_⟩
    rw [sumRestrictMap_apply]
    refine Prod.ext ?_ (funext fun q => ?_)
    · simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      ring
    · have hq : q.1 ≠ e0 := fun h => q.2 (h ▸ he0)
      simp [x', hq, q.2]
  have hcardQ : Fintype.card {e : G.edgeSet // ¬ SameParity G e} =
      G.edgeFinset.card - sameParityCount G := by
    have h1 : Fintype.card {e : G.edgeSet // ¬ SameParity G e} =
        Fintype.card G.edgeSet - Fintype.card {e : G.edgeSet // SameParity G e} :=
      Fintype.card_subtype_compl _
    have h2 : Fintype.card {e : G.edgeSet // SameParity G e} = sameParityCount G := by
      rw [Fintype.card_subtype]; rfl
    have h3 : Fintype.card G.edgeSet = G.edgeFinset.card := by
      exact (SimpleGraph.edgeFinset_card (G := G)).symm
    omega
  unfold Matrix.rank
  rw [finrank_range_eq_of_ker_eq _ _ hker, LinearMap.range_eq_top.mpr hsurj, finrank_top,
    Module.finrank_prod, Module.finrank_self, Module.finrank_fintype_fun_eq_card, hcardQ]
  omega

/-- The case `p = 0`, `m` odd, of `rank_JID`. -/
theorem rank_JID_of_zero_odd (hm : 1 ≤ G.edgeFinset.card) (hp : sameParityCount G = 0)
    (hodd : G.edgeFinset.card % 2 = 1) :
    (scoppettoJ G - 1 + scoppettoD G).rank = G.edgeFinset.card - 1 := by
  have ha : ∀ e, scoppettoDiagEntry G e = 0 := fun e =>
    (scoppettoDiagEntry_eq_zero_iff G e).mpr (not_sameParity_of_count_eq_zero G hp e)
  have hcardE : Fintype.card G.edgeSet = G.edgeFinset.card :=
    (SimpleGraph.edgeFinset_card (G := G)).symm
  obtain ⟨e0⟩ : Nonempty G.edgeSet := Fintype.card_pos_iff.mp (by omega)
  have hm2 : (G.edgeFinset.card : ZMod 2) = 1 :=
    ZMod.natCast_eq_one_iff_odd.mpr (Nat.odd_iff.mpr hodd)
  have hker : LinearMap.ker (scoppettoJ G - 1 + scoppettoD G).mulVecLin =
      LinearMap.ker (diffMap e0) := by
    ext x
    rw [mem_ker_jid_iff, LinearMap.mem_ker, funext_iff]
    simp only [ha, zero_mul, add_zero, sub_eq_zero, diffMap_apply, Pi.zero_apply]
    constructor
    · intro h q
      exact (h q.1).symm.trans (h e0)
    · intro h e
      have hconst : ∀ f, x f = x e0 := fun f => by
        by_cases hf : f = e0
        · rw [hf]
        · exact h ⟨f, hf⟩
      have hs : ∑ f, x f = ∑ _f : G.edgeSet, x e0 :=
        Finset.sum_congr rfl (fun f _ => hconst f)
      rw [hs, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcardE, hm2, one_mul, hconst e]
  have hsurj : Function.Surjective (diffMap e0) := by
    intro y
    refine ⟨fun e => if h : e = e0 then 0 else y ⟨e, h⟩, funext fun q => ?_⟩
    simp [q.2]
  have hcard : Fintype.card {e : G.edgeSet // ¬ e = e0} = G.edgeFinset.card - 1 := by
    simp only [Fintype.card_subtype_compl, Fintype.card_subtype_eq, hcardE]
  unfold Matrix.rank
  rw [finrank_range_eq_of_ker_eq _ _ hker, LinearMap.range_eq_top.mpr hsurj, finrank_top,
    Module.finrank_fintype_fun_eq_card, hcard]

/-- The case `p = 0`, `m` even, of `rank_JID`: the matrix is invertible. -/
theorem rank_JID_of_zero_even (hp : sameParityCount G = 0)
    (heven : G.edgeFinset.card % 2 = 0) :
    (scoppettoJ G - 1 + scoppettoD G).rank = G.edgeFinset.card := by
  have ha : ∀ e, scoppettoDiagEntry G e = 0 := fun e =>
    (scoppettoDiagEntry_eq_zero_iff G e).mpr (not_sameParity_of_count_eq_zero G hp e)
  have hcardE : Fintype.card G.edgeSet = G.edgeFinset.card :=
    (SimpleGraph.edgeFinset_card (G := G)).symm
  have hm2 : (G.edgeFinset.card : ZMod 2) = 0 :=
    ZMod.natCast_eq_zero_iff_even.mpr (Nat.even_iff.mpr heven)
  have hinj : Function.Injective (scoppettoJ G - 1 + scoppettoD G).mulVecLin := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro x hx
    rw [mem_ker_jid_iff] at hx
    simp only [ha, zero_mul, add_zero, sub_eq_zero] at hx
    have hs : ∑ f, x f = 0 := by
      have h' : ∑ f, x f = ∑ _f : G.edgeSet, ∑ g, x g :=
        Finset.sum_congr rfl (fun f _ => (hx f).symm)
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcardE, hm2, zero_mul] at h'
      exact h'
    funext e
    exact (hx e).symm.trans hs
  unfold Matrix.rank
  rw [LinearMap.finrank_range_of_inj hinj, Module.finrank_fintype_fun_eq_card, hcardE]

/-- **Proposition `prop:rank`, first part (`rank_JID`).** For a finite simple graph with
`m ≥ 1` edges and `p = sameParityCount G`, the rank of `J - I + D` over `ZMod 2` is `m - p + 1`
if `p ≥ 1`, and if `p = 0` it is `m - 1` for odd `m` and `m` for even `m`. -/
theorem rank_JID (hm : 1 ≤ G.edgeFinset.card) :
    (scoppettoJ G - 1 + scoppettoD G).rank =
      if 1 ≤ sameParityCount G then G.edgeFinset.card - sameParityCount G + 1
      else if G.edgeFinset.card % 2 = 1 then G.edgeFinset.card - 1 else G.edgeFinset.card := by
  split_ifs with hp hodd
  · exact rank_JID_of_pos G hp
  · exact rank_JID_of_zero_odd G hm (by omega) hodd
  · exact rank_JID_of_zero_even G (by omega) (by omega)

/-! ### The rank of `B` -/

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem disjointEdgeGraph_adj {e f : G.edgeSet} :
    (disjointEdgeGraph G).Adj e f ↔ e ≠ f ∧ ∀ v : V, ¬ (v ∈ (e : Sym2 V) ∧ v ∈ (f : Sym2 V)) :=
  Iff.rfl

/-- The map `c ↦ ∑_i c_i χ_i`, sending a function on components to the vector of `ZMod 2^E`
that is constant on each component. -/
def componentIndicatorMap :
    ((disjointEdgeGraph G).ConnectedComponent → ZMod 2) →ₗ[ZMod 2] (G.edgeSet → ZMod 2) :=
  LinearMap.funLeft (ZMod 2) (ZMod 2) (disjointEdgeGraph G).connectedComponentMk

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem connectedComponentMk_disjointEdgeGraph_surjective :
    Function.Surjective (disjointEdgeGraph G).connectedComponentMk := by
  intro K
  obtain ⟨e, rfl⟩ := Quot.exists_rep K
  exact ⟨e, rfl⟩

theorem componentIndicatorMap_injective : Function.Injective (componentIndicatorMap G) :=
  LinearMap.funLeft_injective_of_surjective _ _ _
    (connectedComponentMk_disjointEdgeGraph_surjective G)

theorem card_components_le :
    Fintype.card (disjointEdgeGraph G).ConnectedComponent ≤ G.edgeFinset.card := by
  rw [SimpleGraph.edgeFinset_card]
  exact Fintype.card_le_of_surjective _ (connectedComponentMk_disjointEdgeGraph_surjective G)

/-- `[B_v χ_1 ⋯ B_v χ_c] c = B_v (∑_i c_i χ_i)`. -/
theorem componentIncidence_mulVec (c : (disjointEdgeGraph G).ConnectedComponent → ZMod 2) :
    componentIncidence G *ᵥ c = scoppettoBv G *ᵥ componentIndicatorMap G c := by
  funext v
  simp only [Matrix.mulVec, dotProduct, componentIncidence, Matrix.of_apply, Finset.sum_filter,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Finset.sum_eq_single ((disjointEdgeGraph G).connectedComponentMk e)]
  · have hmem : e ∈ ((disjointEdgeGraph G).connectedComponentMk e).supp :=
      (SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mpr rfl
    simp only [hmem, ↓reduceIte]
    rfl
  · intro K _ hK
    have hmem : e ∉ K.supp :=
      fun h => hK ((SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mp h).symm
    simp only [hmem, ↓reduceIte, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ _) h

theorem scoppettoBc_mulVec_pair (x : G.edgeSet → ZMod 2) (P : DisjointEdgePairSubtype G)
    {e f : G.edgeSet} (hne : e ≠ f) (hP : P.1 = {(e : Sym2 V), (f : Sym2 V)}) :
    (scoppettoBc G *ᵥ x) P = x e + x f := by
  simp only [Matrix.mulVec, dotProduct, scoppettoBc, Matrix.of_apply, ite_mul, one_mul,
    zero_mul]
  rw [← Finset.sum_filter]
  have hfilt : (Finset.univ.filter fun g : G.edgeSet => (g : Sym2 V) ∈ P.1) = {e, f} := by
    ext g
    simp [hP, Subtype.ext_iff]
  rw [hfilt, Finset.sum_pair hne]

/-- `B_c x = 0` exactly when `x_e = x_f` for every vertex-disjoint pair of edges. -/
theorem scoppettoBc_mulVec_eq_zero_iff (x : G.edgeSet → ZMod 2) :
    scoppettoBc G *ᵥ x = 0 ↔ ∀ e f, (disjointEdgeGraph G).Adj e f → x e = x f := by
  constructor
  · intro h e f hadj
    have he : (e : Sym2 V) ∈ G.edgeFinset := SimpleGraph.mem_edgeFinset.mpr e.2
    have hf : (f : Sym2 V) ∈ G.edgeFinset := SimpleGraph.mem_edgeFinset.mpr f.2
    have hval : (e : Sym2 V) ≠ f := fun h' => hadj.1 (Subtype.ext h')
    have hmem := (pair_mem_disjointEdgePairs_iff G he hf).mpr ⟨hval, hadj.2⟩
    have hrow := congrFun h ⟨_, hmem⟩
    rw [scoppettoBc_mulVec_pair G x ⟨_, hmem⟩ hadj.1 rfl] at hrow
    exact zmod2_eq_of_add_eq_zero _ _ hrow
  · intro h
    funext P
    obtain ⟨Q, hQ⟩ := P
    have hQ' := hQ
    rw [mem_disjointEdgePairs_iff, edgePairs, Finset.mem_powersetCard] at hQ'
    obtain ⟨⟨hsub, hcard⟩, _⟩ := hQ'
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hcard
    have ha : a ∈ G.edgeFinset := hsub (by simp)
    have hb : b ∈ G.edgeFinset := hsub (by simp)
    have hdisj := (pair_mem_disjointEdgePairs_iff G ha hb).mp hQ
    have hne : (⟨a, SimpleGraph.mem_edgeFinset.mp ha⟩ : G.edgeSet) ≠
        ⟨b, SimpleGraph.mem_edgeFinset.mp hb⟩ := fun h' => hab (congrArg Subtype.val h')
    rw [scoppettoBc_mulVec_pair G x ⟨{a, b}, hQ⟩ hne rfl, h _ _ ⟨hne, hdisj.2⟩]
    exact zmod2_add_self _

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem eq_of_disjointEdgeGraph_walk (x : G.edgeSet → ZMod 2)
    (h : ∀ e f, (disjointEdgeGraph G).Adj e f → x e = x f) {e f : G.edgeSet}
    (p : (disjointEdgeGraph G).Walk e f) : x e = x f := by
  induction p with
  | nil => rfl
  | cons hadj _ ih => exact (h _ _ hadj).trans ih

/-- `ker B_c` is the space of vectors constant on the components of `\overline L(G)`. -/
theorem scoppettoBc_mulVec_eq_zero_iff_exists (x : G.edgeSet → ZMod 2) :
    scoppettoBc G *ᵥ x = 0 ↔ ∃ c, componentIndicatorMap G c = x := by
  rw [scoppettoBc_mulVec_eq_zero_iff]
  constructor
  · intro h
    refine ⟨SimpleGraph.ConnectedComponent.lift x
      (fun _ _ p _ => eq_of_disjointEdgeGraph_walk G x h p), ?_⟩
    funext e
    rfl
  · rintro ⟨c, rfl⟩ e f hadj
    simp only [componentIndicatorMap, LinearMap.funLeft_apply]
    rw [SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj hadj]

theorem scoppettoB_mulVec_inl (x : G.edgeSet → ZMod 2) (v : V) :
    (scoppettoB G *ᵥ x) (Sum.inl v) = (scoppettoBv G *ᵥ x) v :=
  rfl

theorem scoppettoB_mulVec_inr (x : G.edgeSet → ZMod 2) (P : DisjointEdgePairSubtype G) :
    (scoppettoB G *ᵥ x) (Sum.inr P) = (scoppettoBc G *ᵥ x) P :=
  rfl

/-- `ker B = {∑_i c_i χ_i : ∑_i c_i B_v χ_i = 0}`. -/
theorem ker_scoppettoB :
    LinearMap.ker (scoppettoB G).mulVecLin =
      LinearMap.range ((componentIndicatorMap G).comp
        (LinearMap.ker (componentIncidence G).mulVecLin).subtype) := by
  ext x
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, LinearMap.mem_range]
  constructor
  · intro h
    have hv : scoppettoBv G *ᵥ x = 0 := funext fun v =>
      (scoppettoB_mulVec_inl G x v).symm.trans (congrFun h (Sum.inl v))
    have hc : scoppettoBc G *ᵥ x = 0 := funext fun P =>
      (scoppettoB_mulVec_inr G x P).symm.trans (congrFun h (Sum.inr P))
    obtain ⟨c, rfl⟩ := (scoppettoBc_mulVec_eq_zero_iff_exists G x).mp hc
    refine ⟨⟨c, ?_⟩, rfl⟩
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, componentIncidence_mulVec, hv]
  · rintro ⟨⟨c, hc⟩, rfl⟩
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hc
    have hv : scoppettoBv G *ᵥ componentIndicatorMap G c = 0 := by
      rw [← componentIncidence_mulVec, hc]
    have hcc : scoppettoBc G *ᵥ componentIndicatorMap G c = 0 :=
      (scoppettoBc_mulVec_eq_zero_iff_exists G _).mpr ⟨c, rfl⟩
    funext r
    cases r with
    | inl v => exact congrFun hv v
    | inr P => exact congrFun hcc P

/-- **Proposition `prop:rank`, second part, additive form.**
`rank B + c = m + rank [B_v χ_1 ⋯ B_v χ_c]`, where `c` is the number of components of
`\overline L(G)`. -/
theorem rank_B_add_card_components :
    (scoppettoB G).rank + Fintype.card (disjointEdgeGraph G).ConnectedComponent =
      G.edgeFinset.card + (componentIncidence G).rank := by
  have h1 := LinearMap.finrank_range_add_finrank_ker (scoppettoB G).mulVecLin
  have h2 := LinearMap.finrank_range_add_finrank_ker (componentIncidence G).mulVecLin
  have hinj : Function.Injective ((componentIndicatorMap G).comp
      (LinearMap.ker (componentIncidence G).mulVecLin).subtype) :=
    (componentIndicatorMap_injective G).comp (Submodule.injective_subtype _)
  rw [ker_scoppettoB, LinearMap.finrank_range_of_inj hinj] at h1
  rw [Module.finrank_fintype_fun_eq_card] at h1 h2
  unfold Matrix.rank
  rw [SimpleGraph.edgeFinset_card]
  omega

/-- **Proposition `prop:rank`, second part (printed form).**
`rank B = m - c + rank [B_v χ_1 ⋯ B_v χ_c]`; the subtraction does not truncate, as
`c ≤ m` (`card_components_le`). -/
theorem rank_B_eq :
    (scoppettoB G).rank = G.edgeFinset.card -
      Fintype.card (disjointEdgeGraph G).ConnectedComponent + (componentIncidence G).rank := by
  have h := rank_B_add_card_components G
  have hle := card_components_le G
  omega

/-- `∑_e (B_v)_{v e} = d(v)` in `ZMod 2`. -/
theorem sum_scoppettoBv (v : V) : ∑ e : G.edgeSet, scoppettoBv G v e = (G.degree v : ZMod 2) := by
  simp only [scoppettoBv, Matrix.of_apply]
  rw [sum_ite_one_zero_zmod2, ← SimpleGraph.card_incidenceFinset_eq_degree,
    SimpleGraph.incidenceFinset_eq_filter]
  congr 1
  apply Finset.card_bij (fun (e : G.edgeSet) _ => (e : Sym2 V))
  · intro e he
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
    exact Finset.mem_filter.mpr ⟨SimpleGraph.mem_edgeFinset.mpr e.2, he⟩
  · intro a _ b _ h
    exact Subtype.ext h
  · intro e he
    rw [Finset.mem_filter] at he
    exact ⟨⟨e, SimpleGraph.mem_edgeFinset.mp he.1⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, he.2⟩, rfl⟩

theorem componentIncidence_mulVec_one (v : V) :
    (componentIncidence G *ᵥ fun _ => 1) v = (G.degree v : ZMod 2) := by
  rw [componentIncidence_mulVec]
  simp only [Matrix.mulVec, dotProduct, componentIndicatorMap, LinearMap.funLeft_apply, mul_one]
  exact sum_scoppettoBv G v

theorem componentIncidence_apply_of_subsingleton
    [Subsingleton (disjointEdgeGraph G).ConnectedComponent] (v : V)
    (K : (disjointEdgeGraph G).ConnectedComponent) :
    componentIncidence G v K = (G.degree v : ZMod 2) := by
  rw [← sum_scoppettoBv]
  simp only [componentIncidence, Matrix.of_apply]
  rw [Finset.filter_true_of_mem (fun e _ =>
    (SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mpr (Subsingleton.elim _ _))]

theorem card_components_of_connected (hc : (disjointEdgeGraph G).Connected) :
    Fintype.card (disjointEdgeGraph G).ConnectedComponent = 1 := by
  have := hc.preconnected.subsingleton_connectedComponent
  obtain ⟨e⟩ := hc.nonempty
  exact le_antisymm (Fintype.card_le_one_iff_subsingleton.mpr inferInstance)
    (Fintype.card_pos_iff.mpr ⟨(disjointEdgeGraph G).connectedComponentMk e⟩)

/-- If `\overline L(G)` is connected, the single column `B_v 1` is the vector of degrees mod 2,
so its rank is `1` exactly when some degree is odd. -/
theorem rank_componentIncidence_of_connected (hc : (disjointEdgeGraph G).Connected) :
    (componentIncidence G).rank = if ∃ v, Odd (G.degree v) then 1 else 0 := by
  have := hc.preconnected.subsingleton_connectedComponent
  have hcard := card_components_of_connected G hc
  split_ifs with hodd
  · obtain ⟨v, hv⟩ := hodd
    apply le_antisymm
    · exact (Matrix.rank_le_card_width _).trans hcard.le
    · unfold Matrix.rank
      apply Nat.one_le_iff_ne_zero.mpr
      intro h0
      rw [Submodule.finrank_eq_zero] at h0
      have hmem : (componentIncidence G *ᵥ fun _ => 1) ∈
          LinearMap.range (componentIncidence G).mulVecLin :=
        LinearMap.mem_range.mpr ⟨fun _ => 1, rfl⟩
      rw [h0, Submodule.mem_bot] at hmem
      have hv0 := congrFun hmem v
      rw [componentIncidence_mulVec_one] at hv0
      exact ZMod.natCast_ne_zero_iff_odd.mpr hv hv0
  · simp only [not_exists] at hodd
    have hzero : componentIncidence G = 0 := by
      ext v K
      rw [componentIncidence_apply_of_subsingleton, Matrix.zero_apply]
      exact ZMod.natCast_eq_zero_iff_even.mpr (Nat.not_odd_iff_even.mp (hodd v))
    rw [hzero, Matrix.rank_zero]

/-- **Proposition `prop:rank`, last sentence.** If `\overline L(G)` is connected, then
`rank B = m` when `G` has a vertex of odd degree and `rank B = m - 1` otherwise. -/
theorem rank_B_of_connected (hc : (disjointEdgeGraph G).Connected) :
    (scoppettoB G).rank =
      if ∃ v, Odd (G.degree v) then G.edgeFinset.card else G.edgeFinset.card - 1 := by
  have h := rank_B_eq G
  have hle := card_components_le G
  have hcard := card_components_of_connected G hc
  rw [rank_componentIncidence_of_connected G hc, hcard] at h
  rw [hcard] at hle
  split_ifs at h ⊢ <;> omega

/-- **Proposition `prop:rank` (Draft 1, "The two ranks").** "Let `G` be a finite simple graph
with `m ≥ 1` edges, and let `p` be the number of edges `uv` with `d(u)+d(v) ≡ m (mod 2)`. Then
`rank(J-I+D) = m-p+1` if `p ≥ 1`, and if `p = 0` it equals `m-1` for odd `m` and `m` for even
`m`. Let `\overline L(G)` be the graph on `E` in which two edges are adjacent when they are
vertex-disjoint, with components `K_1, …, K_c`, and let `χ_i ∈ F^E` be the indicator vector of
`K_i`. Then `rank B = m-c+rank[B_v χ_1 ⋯ B_v χ_c]`. In particular, if `\overline L(G)` is
connected, then `rank B = m` when `G` has a vertex of odd degree, and `rank B = m-1` otherwise."
Ranks are over `ZMod 2`; `m = G.edgeFinset.card`, `p = sameParityCount G`,
`c = Fintype.card (disjointEdgeGraph G).ConnectedComponent`, and the matrix
`[B_v χ_1 ⋯ B_v χ_c]` is `componentIncidence G`. -/
theorem paper_rank (hm : 1 ≤ G.edgeFinset.card) :
    ((scoppettoJ G - 1 + scoppettoD G).rank =
      if 1 ≤ sameParityCount G then G.edgeFinset.card - sameParityCount G + 1
      else if G.edgeFinset.card % 2 = 1 then G.edgeFinset.card - 1 else G.edgeFinset.card) ∧
    ((scoppettoB G).rank = G.edgeFinset.card -
      Fintype.card (disjointEdgeGraph G).ConnectedComponent + (componentIncidence G).rank) ∧
    ((disjointEdgeGraph G).Connected →
      (scoppettoB G).rank =
        if ∃ v, Odd (G.degree v) then G.edgeFinset.card else G.edgeFinset.card - 1) :=
  ⟨rank_JID G hm, rank_B_eq G, rank_B_of_connected G⟩

end RankExact

/-! ### Non-vacuity checks on `C_4`, `K_5` and `K_{3,3}` -/

theorem sameParityCount_c4 : sameParityCount c4Graph = 4 := by decide

theorem sameParityCount_k5 : sameParityCount k5Graph = 10 := by decide

theorem sameParityCount_k33 : sameParityCount k33Graph = 0 := by decide

/-- The values `rank (J - I + D) = 1, 1, 8` on `C_4`, `K_5`, `K_{3,3}` stated in the paper after
Proposition `prop:rank`, obtained from `rank_JID`. -/
theorem rank_JID_examples :
    (scoppettoJ c4Graph - 1 + scoppettoD c4Graph).rank = 1 ∧
    (scoppettoJ k5Graph - 1 + scoppettoD k5Graph).rank = 1 ∧
    (scoppettoJ k33Graph - 1 + scoppettoD k33Graph).rank = 8 := by
  have hc4 : c4Graph.edgeFinset.card = 4 := by decide
  have hk5 : k5Graph.edgeFinset.card = 10 := by decide
  have hk33 : k33Graph.edgeFinset.card = 9 := by decide
  refine ⟨?_, ?_, ?_⟩
  · rw [rank_JID c4Graph (by omega), sameParityCount_c4, hc4]
    rfl
  · rw [rank_JID k5Graph (by omega), sameParityCount_k5, hk5]
    rfl
  · rw [rank_JID k33Graph (by omega), sameParityCount_k33, hk33]
    rfl

end ConwayThrackle
