/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ConwayThrackle.Defs
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Rat.Defs
public import Mathlib.Data.Rat.Lemmas
public import Mathlib.Data.Sym.Sym2

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Tauto
import Mathlib.Tactic.Zify

/-!
# Mathlib `SimpleGraph` Crossings, Numerical Face-Degree Systems, and Combinatorial DCEL Witnesses

Foundational definitions, algebraic crossing identities, numerical cellular face-degree systems, and
combinatorial planarized DCEL witnesses for `ConwayThrackle` (Conway's 1969
Thrackle Conjecture):

- **Non-adjacent edge pairs on Mathlib `SimpleGraph V`**: uses `edgePairs G`,
  `vertexEdgePairs G v`, `adjacentEdgePairs G` and `disjointEdgePairs G` from `Defs.lean` and defines
  `thrackleCrossings G` ($X(G)$), proving unconditionally for every finite simple graph `G` that
  $X(G) + \sum_{v \in V} \binom{d(v)}{2} = \binom{m}{2}$ in `ℕ` and
  $X(G) = \binom{m}{2} - \sum_{v \in V} \binom{d(v)}{2}$ in both `ℕ` and `ℤ`, together with the
  per-edge disjoint-edge formula $m + 1 - d(u) - d(v)$.
- **Numerical face-degree systems (`CellularEmbedding`)**: formalizes scalar face-degree relaxations
  satisfying $\chi \in \{1, 2\}$, Euler's formula $n + f = m + \chi$, handshaking
  $\sum_F d(F) = 2m$, and even face lengths $d(F) \ge 6$ (recording counts rather than a topological
  surface embedding), proving, for `Q > 2 * P`, `Q * f ≤ 2 * P * m` and `n ≥ 1`
  (`n ≥ 2` for the sphere version), the scaled-charge discharging theorem
  `(Q - 2 * P) * m ≤ Q * (n - 1)` (and `(Q - 2 * P) * m ≤ Q * (n - 2)` when $\chi = 2$), the
  rational average-degree conversion, Cairns–Nikolayevsky's baseline $2m \le 3(n - 1)$, and
  concrete numerical witnesses `cellularC6` ($\chi = 2$) and `cellularC5RP2` ($\chi = 1$).
- **Combinatorial planarized DCEL checks (`PlanarizedDCEL`, `checkSphericalDCEL`)**: checks array
  sizes, surjectivity and dart-origin consistency of `nxt`, non-loop segments, planarized
  connectedness $c^\times = 1$, facial cycle count $F^\times$, Euler's identity
  $V^\times + F^\times = E^\times + 2$, end-to-end straight-across simple edge chains, 4-valent
  alternating crossing rotations at crossing vertices $\ge n$, zero adjacent crossings, and exact
  pairwise crossing multiplicities on concrete data for $C_3$, $C_5$, $C_6$, and
  $C_3 \sqcup C_6$ ($n = m = 9, X = 27, V^\times = 36, E^\times = 63, F^\times = 29$). Note that
  the general `checkSphericalDCEL` predicate does **not** enforce a single cyclic rotation orbit
  `d ↦ nxt[twinDart d]` at original vertices `< n` (so by itself it can accept multi-orbit vertex
  rotations that do not represent a surface embedding; single-orbit rotation at all original
  vertices for the six shipped witnesses in `Basic.lean` and `BicyclicAndF2.lean` is checked
  separately outside `checkSphericalDCEL`, and no continuous drawing is constructed in Lean).
-/

@[expose] public section

namespace ConwayThrackle

open Finset

section SimpleGraphCrossings

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

omit [Fintype V] [DecidableEq V] in
/-- Two distinct vertices inside an unordered pair `e : Sym2 V` uniquely determine `e = s(u, v)`. -/
theorem sym2_eq_of_mem_of_ne {u v : V} {e : Sym2 V}
    (huv : u ≠ v) (hu : u ∈ e) (hv : v ∈ e) : e = s(u, v) := by
  induction e using Sym2.ind with
  | _ a b =>
    simp only [Sym2.mem_iff, Sym2.eq_iff] at hu hv ⊢
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
    · exact absurd rfl huv
    · left; exact ⟨rfl, rfl⟩
    · right; exact ⟨rfl, rfl⟩
    · exact absurd rfl huv

omit [DecidableEq V] in
theorem card_edgePairs : (edgePairs G).card = G.edgeFinset.card.choose 2 :=
  Finset.card_powersetCard 2 G.edgeFinset

omit [DecidableEq V] in
theorem card_vertexEdgePairs (v : V) :
    (vertexEdgePairs G v).card = (G.degree v).choose 2 := by
  rw [vertexEdgePairs, Finset.card_powersetCard, SimpleGraph.card_incidenceFinset_eq_degree]

omit [DecidableEq V] in
theorem vertexEdgePairs_subset_edgePairs (v : V) :
    vertexEdgePairs G v ⊆ edgePairs G := by
  intro P hP
  rw [vertexEdgePairs, mem_powersetCard] at hP
  rw [edgePairs, mem_powersetCard]
  refine ⟨?_, hP.2⟩
  intro e he
  have hinc := hP.1 he
  rw [SimpleGraph.mem_incidenceFinset] at hinc
  exact SimpleGraph.mem_edgeFinset.mpr hinc.1

/-- Distinct vertices `u ≠ v` cannot both be common endpoints of the same two distinct edges of a
simple graph `G`. -/
theorem disjoint_vertexEdgePairs {u v : V} (huv : u ≠ v) :
    Disjoint (vertexEdgePairs G u) (vertexEdgePairs G v) := by
  rw [Finset.disjoint_left]
  intro P hPu hPv
  rw [vertexEdgePairs, mem_powersetCard] at hPu hPv
  obtain ⟨e, f, hef, rfl⟩ := Finset.card_eq_two.mp hPu.2
  have heu : u ∈ e := ((G.mem_incidenceFinset).mp (hPu.1 (mem_insert_self e {f}))).2
  have hfu : u ∈ f := ((G.mem_incidenceFinset).mp
    (hPu.1 (mem_insert_of_mem (mem_singleton_self f)))).2
  have hev : v ∈ e := ((G.mem_incidenceFinset).mp (hPv.1 (mem_insert_self e {f}))).2
  have hfv : v ∈ f := ((G.mem_incidenceFinset).mp
    (hPv.1 (mem_insert_of_mem (mem_singleton_self f)))).2
  have he_eq := sym2_eq_of_mem_of_ne huv heu hev
  have hf_eq := sym2_eq_of_mem_of_ne huv hfu hfv
  exact hef (he_eq.trans hf_eq.symm)

theorem adjacentEdgePairs_subset_edgePairs :
    adjacentEdgePairs G ⊆ edgePairs G := by
  intro P hP
  rw [adjacentEdgePairs, mem_biUnion] at hP
  rcases hP with ⟨v, _, hv⟩
  exact vertexEdgePairs_subset_edgePairs G v hv

theorem mem_adjacentEdgePairs_iff {P : Finset (Sym2 V)} :
    P ∈ adjacentEdgePairs G ↔ P ∈ edgePairs G ∧ ∃ v : V, ∀ e ∈ P, v ∈ e := by
  rw [adjacentEdgePairs, mem_biUnion]
  constructor
  · rintro ⟨v, _, hv⟩
    refine ⟨vertexEdgePairs_subset_edgePairs G v hv, v, ?_⟩
    rw [vertexEdgePairs, mem_powersetCard] at hv
    intro e he
    exact ((G.mem_incidenceFinset).mp (hv.1 he)).2
  · rintro ⟨hP, v, hv⟩
    refine ⟨v, mem_univ v, ?_⟩
    rw [edgePairs, mem_powersetCard] at hP
    rw [vertexEdgePairs, mem_powersetCard]
    refine ⟨?_, hP.2⟩
    intro e he
    rw [SimpleGraph.mem_incidenceFinset]
    exact ⟨SimpleGraph.mem_edgeFinset.mp (hP.1 he), hv e he⟩

theorem card_adjacentEdgePairs :
    (adjacentEdgePairs G).card = ∑ v : V, (G.degree v).choose 2 := by
  rw [adjacentEdgePairs, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun v _ => card_vertexEdgePairs G v
  · intro u _ v _ huv
    exact disjoint_vertexEdgePairs G huv

theorem mem_disjointEdgePairs_iff {P : Finset (Sym2 V)} :
    P ∈ disjointEdgePairs G ↔ P ∈ edgePairs G ∧ ∀ v : V, ¬ ∀ e ∈ P, v ∈ e := by
  rw [disjointEdgePairs, mem_sdiff, mem_adjacentEdgePairs_iff]
  tauto

theorem pair_mem_disjointEdgePairs_iff {e f : Sym2 V}
    (he : e ∈ G.edgeFinset) (hf : f ∈ G.edgeFinset) :
    ({e, f} : Finset (Sym2 V)) ∈ disjointEdgePairs G ↔
      e ≠ f ∧ ∀ v : V, ¬ (v ∈ e ∧ v ∈ f) := by
  rw [mem_disjointEdgePairs_iff, edgePairs, mem_powersetCard]
  constructor
  · rintro ⟨⟨_, hcard⟩, hdisj⟩
    have hef : e ≠ f := by
      intro h
      subst h
      simp at hcard
    refine ⟨hef, fun v ⟨hve, hvf⟩ => hdisj v ?_⟩
    intro g hg
    simp only [mem_insert, mem_singleton] at hg
    rcases hg with rfl | rfl <;> assumption
  · rintro ⟨hef, hdisj⟩
    refine ⟨⟨?_, Finset.card_pair hef⟩, fun v hall => hdisj v ⟨hall e (by simp), hall f (by simp)⟩⟩
    intro g hg
    simp only [mem_insert, mem_singleton] at hg
    rcases hg with rfl | rfl <;> assumption

/-- Target interior crossing count $X(G)$ of a thrackle drawing of `G`, equal to the number of
unordered pairs of vertex-disjoint edges of `G`. -/
def thrackleCrossings : ℕ :=
  (disjointEdgePairs G).card

theorem thrackleCrossings_add_sum_choose_two :
    thrackleCrossings G + ∑ v : V, (G.degree v).choose 2 = G.edgeFinset.card.choose 2 := by
  rw [thrackleCrossings, disjointEdgePairs, ← card_adjacentEdgePairs G, ← card_edgePairs G]
  exact Finset.card_sdiff_add_card_eq_card (adjacentEdgePairs_subset_edgePairs G)

theorem sum_choose_two_le_choose_two_edges :
    ∑ v : V, (G.degree v).choose 2 ≤ G.edgeFinset.card.choose 2 := by
  rw [← thrackleCrossings_add_sum_choose_two G]
  exact Nat.le_add_left _ _

theorem thrackleCrossings_eq :
    thrackleCrossings G = G.edgeFinset.card.choose 2 - ∑ v : V, (G.degree v).choose 2 := by
  have h := thrackleCrossings_add_sum_choose_two G
  omega

theorem thrackleCrossings_zint :
    (thrackleCrossings G : ℤ) =
      (G.edgeFinset.card.choose 2 : ℤ) - ∑ v : V, ((G.degree v).choose 2 : ℤ) := by
  have h := congrArg (Nat.cast (R := ℤ)) (thrackleCrossings_add_sum_choose_two G)
  push_cast at h
  linarith

/-- Edges of `G` that are vertex-disjoint from a given edge `e`. -/
def disjointEdgesOf (e : Sym2 V) : Finset (Sym2 V) :=
  G.edgeFinset.filter fun f => ∀ w : V, ¬ (w ∈ e ∧ w ∈ f)

theorem incidenceFinset_inter_eq_singleton {u v : V} (hadj : G.Adj u v) :
    G.incidenceFinset u ∩ G.incidenceFinset v = {s(u, v)} := by
  have huv : u ≠ v := G.ne_of_adj hadj
  ext e
  simp only [mem_inter, SimpleGraph.mem_incidenceFinset, mem_singleton]
  constructor
  · rintro ⟨⟨_, hu⟩, ⟨_, hv⟩⟩
    exact sym2_eq_of_mem_of_ne huv hu hv
  · rintro rfl
    refine ⟨⟨hadj, ?_⟩, ⟨hadj, ?_⟩⟩ <;> simp

theorem card_incidenceFinset_union {u v : V} (hadj : G.Adj u v) :
    (G.incidenceFinset u ∪ G.incidenceFinset v).card + 1 = G.degree u + G.degree v := by
  have h := Finset.card_union_add_card_inter (G.incidenceFinset u) (G.incidenceFinset v)
  rw [incidenceFinset_inter_eq_singleton G hadj, Finset.card_singleton,
    SimpleGraph.card_incidenceFinset_eq_degree, SimpleGraph.card_incidenceFinset_eq_degree] at h
  exact h

theorem degree_add_degree_le_edges_succ {u v : V} (hadj : G.Adj u v) :
    G.degree u + G.degree v ≤ G.edgeFinset.card + 1 := by
  rw [← card_incidenceFinset_union G hadj]
  have hsub : G.incidenceFinset u ∪ G.incidenceFinset v ⊆ G.edgeFinset := by
    intro e he
    rw [mem_union, SimpleGraph.mem_incidenceFinset, SimpleGraph.mem_incidenceFinset] at he
    rcases he with ⟨he', _⟩ | ⟨he', _⟩ <;> exact SimpleGraph.mem_edgeFinset.mpr he'
  exact Nat.add_le_add_right (Finset.card_le_card hsub) 1

theorem disjointEdgesOf_eq_sdiff_union {u v : V} (hadj : G.Adj u v) :
    disjointEdgesOf G s(u, v) = G.edgeFinset \ (G.incidenceFinset u ∪ G.incidenceFinset v) := by
  ext f
  simp only [disjointEdgesOf, mem_filter, mem_sdiff, mem_union, SimpleGraph.mem_incidenceFinset,
    Sym2.mem_iff]
  constructor
  · rintro ⟨hf, hdisj⟩
    refine ⟨hf, ?_⟩
    rintro (⟨_, hfu⟩ | ⟨_, hfv⟩)
    · exact hdisj u ⟨Or.inl rfl, hfu⟩
    · exact hdisj v ⟨Or.inr rfl, hfv⟩
  · rintro ⟨hf, hnot⟩
    have hf_set : f ∈ G.edgeSet := SimpleGraph.mem_edgeFinset.mp hf
    refine ⟨hf, fun w ⟨hw1, hw2⟩ => ?_⟩
    rcases hw1 with rfl | rfl
    · exact hnot (Or.inl ⟨hf_set, hw2⟩)
    · exact hnot (Or.inr ⟨hf_set, hw2⟩)

theorem card_disjointEdgesOf_add_degrees {u v : V} (hadj : G.Adj u v) :
    (disjointEdgesOf G s(u, v)).card + G.degree u + G.degree v = G.edgeFinset.card + 1 := by
  have hsub : G.incidenceFinset u ∪ G.incidenceFinset v ⊆ G.edgeFinset := by
    intro e he
    rw [mem_union, SimpleGraph.mem_incidenceFinset, SimpleGraph.mem_incidenceFinset] at he
    rcases he with ⟨he', _⟩ | ⟨he', _⟩ <;> exact SimpleGraph.mem_edgeFinset.mpr he'
  have hsdiff := Finset.card_sdiff_add_card_eq_card hsub
  rw [← disjointEdgesOf_eq_sdiff_union G hadj] at hsdiff
  have hunion := card_incidenceFinset_union G hadj
  omega

theorem card_disjointEdgesOf {u v : V} (hadj : G.Adj u v) :
    (disjointEdgesOf G s(u, v)).card = G.edgeFinset.card + 1 - (G.degree u + G.degree v) := by
  have h := card_disjointEdgesOf_add_degrees G hadj
  omega

end SimpleGraphCrossings

/-! ### Cellular Parity / Planar Embeddings & Master Discharging Inequality -/

attribute [instance] CellularEmbedding.instFintypeFace CellularEmbedding.instDecidableEqFace

namespace CellularEmbedding

theorem chi_pos (E : CellularEmbedding) : 1 ≤ E.chi := by
  rcases E.chi_valid with h | h <;> omega

theorem chi_le_two (E : CellularEmbedding) : E.chi ≤ 2 := by
  rcases E.chi_valid with h | h <;> omega

/-- Master integer-scaled Euler discharging bound: if scaled total charge $2 P m$ is at least
$Q \cdot |F|$ with $Q > 2 P$, then $(Q - 2 P) m \le Q (n - 1)$. -/
theorem edge_bound_of_scaled_charge (E : CellularEmbedding) {P Q : ℕ}
    (hn : 1 ≤ E.n) (hPQ : 2 * P < Q)
    (hcharge : Q * Fintype.card E.Face ≤ 2 * P * E.m) :
    (Q - 2 * P) * E.m ≤ Q * (E.n - 1) := by
  have hchi := E.chi_pos
  have heuler := E.euler
  have hmul : Q * E.m + Q ≤ Q * E.n + Q * Fintype.card E.Face := by
    have h1 : E.m + 1 ≤ E.n + Fintype.card E.Face := by omega
    have h2 := Nat.mul_le_mul_left Q h1
    linarith
  have hcomb : Q * E.m + Q ≤ Q * E.n + 2 * P * E.m := le_trans hmul (Nat.add_le_add_left hcharge _)
  zify [hn, le_of_lt hPQ] at hcomb ⊢
  linarith

/-- Sharper spherical ($\chi = 2$) Euler discharging bound: $(Q - 2 P) m \le Q (n - 2)$. -/
theorem planar_edge_bound_of_scaled_charge (E : CellularEmbedding) {P Q : ℕ}
    (hchi : E.chi = 2) (hn : 2 ≤ E.n) (hPQ : 2 * P < Q)
    (hcharge : Q * Fintype.card E.Face ≤ 2 * P * E.m) :
    (Q - 2 * P) * E.m ≤ Q * (E.n - 2) := by
  have heuler := E.euler
  have h1 : E.m + 2 = E.n + Fintype.card E.Face := by omega
  have h2 := congrArg (Q * ·) h1
  have hmul : Q * E.m + 2 * Q ≤ Q * E.n + Q * Fintype.card E.Face := by linarith
  have hcomb : Q * E.m + 2 * Q ≤ Q * E.n + 2 * P * E.m :=
    le_trans hmul (Nat.add_le_add_left hcharge _)
  zify [hn, le_of_lt hPQ] at hcomb ⊢
  linarith

/-- Rational average-face-degree Euler bound: if $d_\star \cdot |F| \le 2 m$ in `ℚ` with
$d_\star > 2$, then $m \le \frac{d_\star}{d_\star - 2} (n - 1)$. -/
theorem edge_bound_rat (E : CellularEmbedding) {dBar : ℚ}
    (hd : 2 < dBar)
    (havg : dBar * (Fintype.card E.Face : ℚ) ≤ 2 * (E.m : ℚ)) :
    (E.m : ℚ) ≤ (dBar / (dBar - 2)) * ((E.n : ℚ) - 1) := by
  have hchi : (1 : ℚ) ≤ (E.chi : ℚ) := by exact_mod_cast E.chi_pos
  have heuler : (E.n : ℚ) + (Fintype.card E.Face : ℚ) = (E.m : ℚ) + (E.chi : ℚ) := by
    exact_mod_cast E.euler
  have hpos : 0 < dBar - 2 := by linarith
  have hpos_d : 0 < dBar := by linarith
  have hf : (E.m : ℚ) + 1 - (E.n : ℚ) ≤ (Fintype.card E.Face : ℚ) := by linarith
  have hmul : dBar * ((E.m : ℚ) + 1 - (E.n : ℚ)) ≤ 2 * (E.m : ℚ) :=
    le_trans (mul_le_mul_of_nonneg_left hf (le_of_lt hpos_d)) havg
  have hlin : (dBar - 2) * (E.m : ℚ) ≤ dBar * ((E.n : ℚ) - 1) := by linarith
  rw [div_mul_eq_mul_div, le_div_iff₀ hpos]
  linarith

/-- Cairns–Nikolayevsky (2000) baseline bound $2 m \le 3 (n - 1)$ derived directly from
$d(F) \ge 6$. -/
theorem cairns_nikolayevsky_bound (E : CellularEmbedding) (hn : 1 ≤ E.n) :
    2 * E.m ≤ 3 * (E.n - 1) := by
  have hsum : 6 * Fintype.card E.Face ≤ 2 * E.m := by
    rw [mul_comm 6 (Fintype.card E.Face), ← E.handshaking, ← Finset.card_univ, ← smul_eq_mul,
      ← Finset.sum_const]
    exact Finset.sum_le_sum fun f _ => E.face_ge_six f
  have hraw := E.edge_bound_of_scaled_charge (P := 1) (Q := 6) hn (by omega) hsum
  omega

end CellularEmbedding

/-- Non-vacuity witness: spherical cellular embedding of $C_6$ ($n = 6, m = 6, \chi = 2, f = 2$,
both faces of degree $6$). -/
def cellularC6 : CellularEmbedding where
  n := 6
  m := 6
  chi := 2
  Face := Fin 2
  instFintypeFace := inferInstance
  instDecidableEqFace := inferInstance
  faceDeg := fun _ => 6
  chi_valid := Or.inr rfl
  euler := by decide
  handshaking := by decide
  face_even := fun _ => ⟨3, rfl⟩
  face_ge_six := fun _ => le_rfl

/-- Non-vacuity witness: projective-plane cellular parity embedding of $C_5$ ($n = 5, m = 5,
\chi = 1, f = 1$, single face of degree $10$). -/
def cellularC5RP2 : CellularEmbedding where
  n := 5
  m := 5
  chi := 1
  Face := Fin 1
  instFintypeFace := inferInstance
  instDecidableEqFace := inferInstance
  faceDeg := fun _ => 10
  chi_valid := Or.inl rfl
  euler := by decide
  handshaking := by decide
  face_even := fun _ => ⟨5, rfl⟩
  face_ge_six := fun _ => by omega

/-! ### Edge-List `SimpleGraph (Fin n)` Constructor & Planarized Spherical DCEL Verifier -/

/-- Executable `Bool` adjacency check for an undirected edge list on `Fin n`. -/
def edgeListAdjBool (n : ℕ) (edges : List (ℕ × ℕ)) (u v : Fin n) : Bool :=
  (!Nat.beq u.val v.val) && edges.any fun p =>
    (Nat.beq p.1 u.val && Nat.beq p.2 v.val) || (Nat.beq p.1 v.val && Nat.beq p.2 u.val)

theorem nat_beq_comm (a b : ℕ) : Nat.beq a b = Nat.beq b a := by
  by_cases h : a = b
  · subst h; rfl
  · have h1 : Nat.beq a b = false := Bool.eq_false_iff.mpr fun g => h (Nat.beq_eq.mp g)
    have h2 : Nat.beq b a = false := Bool.eq_false_iff.mpr fun g => h (Nat.beq_eq.mp g).symm
    rw [h1, h2]

theorem edgeListAdjBool_symm (n : ℕ) (edges : List (ℕ × ℕ)) (u v : Fin n) :
    edgeListAdjBool n edges u v = edgeListAdjBool n edges v u := by
  unfold edgeListAdjBool
  rw [nat_beq_comm u.val v.val]
  congr 2
  funext p
  cases b1 : (Nat.beq p.1 u.val && Nat.beq p.2 v.val) <;>
    cases b2 : (Nat.beq p.1 v.val && Nat.beq p.2 u.val) <;> rfl

theorem edgeListAdjBool_irrefl (n : ℕ) (edges : List (ℕ × ℕ)) (u : Fin n) :
    edgeListAdjBool n edges u u = false := by
  unfold edgeListAdjBool
  simp [Nat.beq_refl]

/-- Mathlib `SimpleGraph (Fin n)` constructed from an explicit undirected edge list. -/
def graphOfEdgeList (n : ℕ) (edges : List (ℕ × ℕ)) : SimpleGraph (Fin n) where
  Adj u v := edgeListAdjBool n edges u v = true
  symm := ⟨fun u v h => by rwa [edgeListAdjBool_symm] at h⟩
  loopless := ⟨fun u h => by rw [edgeListAdjBool_irrefl] at h; exact Bool.noConfusion h⟩

instance instDecidableRelGraphOfEdgeList (n : ℕ) (edges : List (ℕ × ℕ)) :
    DecidableRel (graphOfEdgeList n edges).Adj :=
  fun u v => inferInstanceAs (Decidable (edgeListAdjBool n edges u v = true))

/-- Primitive C++ kernel twin half-edge involution (`2*s ↔ 2*s+1`). -/
def twinDart (d : ℕ) : ℕ :=
  (d / 2) * 2 + (1 - d % 2)

/-- Primitive C++ kernel segment index (`d / 2`). -/
def halfDart (d : ℕ) : ℕ :=
  d / 2

/-- Primitive C++ kernel oddness test (`d % 2 == 1`). -/
def isOddNat (d : ℕ) : Bool :=
  Nat.beq (d % 2) 1

/-- Primitive C++ kernel `<` test (`a < b`). -/
def natLtBool (a b : ℕ) : Bool :=
  Nat.ble (a + 1) b

/-- Direct structural `List ℕ` lookup avoiding `GetElem?` proof obligations inside `decide`. -/
def natListGet : List ℕ → ℕ → ℕ
  | [], _ => 0
  | x :: _, 0 => x
  | _ :: xs, k + 1 => natListGet xs k

/-- Direct structural `List (ℕ × ℕ)` lookup avoiding `GetElem?` inside `decide`. -/
def pairListGet : List (ℕ × ℕ) → ℕ → ℕ × ℕ
  | [], _ => (0, 0)
  | x :: _, 0 => x
  | _ :: xs, k + 1 => pairListGet xs k

/-- Primitive C++ kernel membership test in `List ℕ` avoiding `Nat.decEq`. -/
def natMemList (x : ℕ) : List ℕ → Bool
  | [] => false
  | y :: ys => if Nat.beq x y then true else natMemList x ys

/-- Combinatorial planarized DCEL array data:
- `origOfSeg[s]` gives the index of the original graph edge containing segment `s`,
- `dartOrigin[2*s]` and `dartOrigin[2*s+1]` are the endpoints of segment `s` (`twinDart d`),
- `nxt[d]` is the next half-edge along the oriented facial cycle after `d`
  (with `dartOrigin[nxt[d]] = dartOrigin[twinDart d]`).
This structure holds raw index arrays only; topological surface-embedding validity additionally
requires single-orbit vertex rotations at original vertices `< n`, which `checkSphericalDCEL`
does not enforce. -/
structure PlanarizedDCEL where
  origOfSeg : List ℕ
  dartOrigin : List ℕ
  nxt : List ℕ
  deriving DecidableEq, Repr

/-- Tests whether dart `d` is the unique minimum dart index along its `nxt`-cycle. -/
def isCycleMin (nxt : List ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | fuel + 1, d, cur =>
    let nxtCur := natListGet nxt cur
    if Nat.beq nxtCur d then true
    else if natLtBool nxtCur d then false
    else isCycleMin nxt fuel d nxtCur

/-- Counts facial boundary cycles of `nxt` on `0 .. numDarts - 1`. -/
def countFaceOrbits (nxt : List ℕ) (numDarts : ℕ) : ℕ :=
  (List.range numDarts).countP fun d => isCycleMin nxt numDarts d d

/-- Direct structural `List Bool` lookup. -/
def boolListGet : List Bool → ℕ → Bool
  | [], _ => false
  | b :: _, 0 => b
  | _ :: bs, k + 1 => boolListGet bs k

/-- Direct structural `List Bool` point update to `true`. -/
def boolListSetTrue : List Bool → ℕ → List Bool
  | [], _ => []
  | _ :: bs, 0 => true :: bs
  | b :: bs, k + 1 => b :: boolListSetTrue bs k

/-- One breadth-first `List Bool` expansion pass across segment endpoint pairs (zero `WellFounded.fix`). -/
def expandVisPairs : List ℕ → List Bool → List Bool
  | a :: b :: rest, vis =>
    let va := boolListGet vis a
    let vb := boolListGet vis b
    let vis1 := if va && !vb then boolListSetTrue vis b else vis
    let vis2 := if vb && !va then boolListSetTrue vis1 a else vis1
    expandVisPairs rest vis2
  | _, vis => vis

/-- Strictly checks if every entry of a `List Bool` is `true`. -/
def allBoolTrue : List Bool → Bool
  | [] => true
  | false :: _ => false
  | true :: bs => allBoolTrue bs

/-- Iterates `expandVisPairs` up to `r` rounds, stopping early as soon as all `vX` vertices are
visited. -/
def reachVisLoop : ℕ → List ℕ → List Bool → Bool
  | 0, _, vis => allBoolTrue vis
  | r + 1, dartOrigin, vis =>
    if allBoolTrue vis then true
    else reachVisLoop r dartOrigin (expandVisPairs dartOrigin vis)

/-- Checks planarized connectedness `c^× = 1` over `0 .. vX - 1` from vertex `0`. -/
def segConnectedFromZero (vX : ℕ) (dartOrigin : List ℕ) : Bool :=
  match vX with
  | 0 => false
  | k + 1 => reachVisLoop (k + 1) dartOrigin (true :: List.replicate k false)

/-- Walks straight across 4-valent crossings (`d ↦ nxt[twinDart nxt[d]]`) from `ui` to `vi`,
recording distinct crossing vertices `≥ n` and distinct segment indices labeled `edgeIdx`. -/
def walkEdgeChain (n : ℕ) (origOfSeg dartOrigin nxt : List ℕ) (edgeIdx vi : ℕ) :
    ℕ → ℕ → List ℕ → List ℕ → Option ℕ
  | 0, _, _, _ => none
  | fuel + 1, d, visSegs, visX =>
    let head := natListGet dartOrigin (twinDart d)
    if Nat.beq head vi then some visSegs.length
    else if natLtBool head n || natMemList head visX then none
    else
      let dOut := natListGet nxt (twinDart (natListGet nxt d))
      let segOut := halfDart dOut
      if !Nat.beq (natListGet dartOrigin dOut) head then none
      else if !Nat.beq (natListGet origOfSeg segOut) edgeIdx then none
      else if natMemList segOut visSegs then none
      else walkEdgeChain n origOfSeg dartOrigin nxt edgeIdx vi fuel dOut
        (segOut :: visSegs) (head :: visX)

/-- Verifies that original edge `edgeIdx = (ui, vi)` forms a single simple chain of segments from
`ui` to `vi` covering 100% of segments labeled `edgeIdx` (forbidding detached loops). -/
def checkEdgeChain (n eX : ℕ) (origOfSeg dartOrigin nxt : List ℕ)
    (edgeIdx ui vi : ℕ) : Bool :=
  natLtBool ui n && natLtBool vi n && (!Nat.beq ui vi) &&
  let starts := (List.range (2 * eX)).filter fun d =>
    Nat.beq (natListGet origOfSeg (halfDart d)) edgeIdx && Nat.beq (natListGet dartOrigin d) ui
  match starts with
  | [d0] =>
    let totalLabeled := origOfSeg.countP (fun x => Nat.beq x edgeIdx)
    match walkEdgeChain n origOfSeg dartOrigin nxt edgeIdx vi (eX + 1) d0 [halfDart d0] [] with
    | some len => Nat.beq len totalLabeled
    | none => false
  | _ => false

/-- Extracts the unordered crossing edge-pair `(min a b, max a b)` if crossing vertex `xv ≥ n`
is strictly 4-valent with single alternating rotation `[a, b, a, b]` (`a ≠ b`). -/
def checkCrossingVertex (eX : ℕ) (origOfSeg dartOrigin nxt : List ℕ) (xv : ℕ) :
    Option (ℕ × ℕ) :=
  let inDarts := (List.range (2 * eX)).filter fun d =>
    Nat.beq (natListGet dartOrigin (twinDart d)) xv
  match inDarts with
  | [d0, _, _, _] =>
    let o0 := natListGet nxt d0
    let d1 := twinDart o0
    let o1 := natListGet nxt d1
    let d2 := twinDart o1
    let o2 := natListGet nxt d2
    let d3 := twinDart o2
    let o3 := natListGet nxt d3
    let d4 := twinDart o3
    let c0 := natListGet origOfSeg (halfDart o0)
    let c1 := natListGet origOfSeg (halfDart o1)
    let c2 := natListGet origOfSeg (halfDart o2)
    let c3 := natListGet origOfSeg (halfDart o3)
    if Nat.beq d4 d0 && (!Nat.beq d1 d0) && (!Nat.beq d2 d0) && (!Nat.beq d3 d0) &&
       Nat.beq c0 c2 && Nat.beq c1 c3 && (!Nat.beq c0 c1) then
      some (if natLtBool c0 c1 then (c0, c1) else (c1, c0))
    else none
  | _ => none

/-- Collects crossing pairs across all crossing vertices `n ≤ xv < vX` via structural recursion. -/
def collectCrossingPairsAux (n eX : ℕ) (origOfSeg dartOrigin nxt : List ℕ) :
    ℕ → Option (List (ℕ × ℕ))
  | 0 => some []
  | k + 1 =>
    match checkCrossingVertex eX origOfSeg dartOrigin nxt (n + k),
          collectCrossingPairsAux n eX origOfSeg dartOrigin nxt k with
    | some p, some ps => some (p :: ps)
    | _, _ => none

/-- Tests whether two undirected edges `(u1, v1)` and `(u2, v2)` share an endpoint. -/
def edgesShareEndpointBool (e1 e2 : ℕ × ℕ) : Bool :=
  Nat.beq e1.1 e2.1 || Nat.beq e1.1 e2.2 || Nat.beq e1.2 e2.1 || Nat.beq e1.2 e2.2

/-- Counts occurrences of `(i, j)` in a list of pairs using primitive `Nat.beq`. -/
def countPairOcc (i j : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | p :: ps =>
    if Nat.beq p.1 i && Nat.beq p.2 j then countPairOcc i j ps + 1
    else countPairOcc i j ps

/-- Counts unordered edge pairs `(i < j)` with crossing multiplicity `3`. -/
def countTriplePairs (m : ℕ) (pairs : List (ℕ × ℕ)) : ℕ :=
  ((List.range m).map fun i =>
    (List.range m).countP fun j =>
      natLtBool i j && Nat.beq (countPairOcc i j pairs) 3).sum

/-- Checks that adjacent segment endpoints in `dartOrigin` are distinct (`2*s` vs `2*s+1`). -/
def noLoopSegments : List ℕ → Bool
  | a :: b :: rest => (!Nat.beq a b) && noLoopSegments rest
  | [] => true
  | [_] => false

/-- Pure-kernel `Bool` checker for the combinatorial DCEL invariants tested here: array lengths,
`nxt` surjectivity and dart-origin consistency, non-loop segments, planarized connectedness
(`c^× = 1`), face-orbit count `fX`, spherical Euler identity $V^\times + F^\times = E^\times + 2$,
straight-across simple edge chains, 4-valent alternating crossing rotations at vertices `≥ n`,
pairwise crossing multiplicities (`thrackleOnly = true` requires `1` for disjoint pairs, `false`
requires odd), and `expTriples` triple-crossing pairs. Scope limit: `checkSphericalDCEL` does
**not** check that the vertex rotation `d ↦ nxt[twinDart d]` has a single orbit at each original
vertex `< n`, so by itself it does not rule out multi-orbit vertex rotations that fail to define
a surface embedding. -/
def checkSphericalDCEL (n : ℕ) (edges : List (ℕ × ℕ)) (W : PlanarizedDCEL)
    (thrackleOnly : Bool) (vX eX fX expTriples : ℕ) : Bool :=
  let m := edges.length
  let numDarts := 2 * eX
  Nat.ble n vX &&
  Nat.beq W.origOfSeg.length eX &&
  Nat.beq W.dartOrigin.length numDarts &&
  Nat.beq W.nxt.length numDarts &&
  (W.nxt.all fun d => natLtBool d numDarts) &&
  ((List.range numDarts).all fun d => natMemList d W.nxt) &&
  (W.origOfSeg.all fun i => natLtBool i m) &&
  (W.dartOrigin.all fun v => natLtBool v vX) &&
  ((List.range vX).all fun v => natMemList v W.dartOrigin) &&
  noLoopSegments W.dartOrigin &&
  ((List.range numDarts).all fun d =>
    Nat.beq (natListGet W.dartOrigin (natListGet W.nxt d))
      (natListGet W.dartOrigin (twinDart d))) &&
  segConnectedFromZero vX W.dartOrigin &&
  Nat.beq (countFaceOrbits W.nxt numDarts) fX &&
  Nat.beq (vX + fX) (eX + 2) &&
  ((List.range m).all fun i =>
    let ei := pairListGet edges i
    checkEdgeChain n eX W.origOfSeg W.dartOrigin W.nxt i ei.1 ei.2) &&
  match collectCrossingPairsAux n eX W.origOfSeg W.dartOrigin W.nxt (vX - n) with
  | none => false
  | some pairs =>
    let pairCheck := (List.range m).all fun i =>
      (List.range m).all fun j =>
        if natLtBool i j then
          let ei := pairListGet edges i
          let ej := pairListGet edges j
          let cr := countPairOcc i j pairs
          if edgesShareEndpointBool ei ej then Nat.beq cr 0
          else if thrackleOnly then Nat.beq cr 1
          else isOddNat cr
        else true
    pairCheck && Nat.beq (countTriplePairs m pairs) expTriples

theorem natMemList_eq_true_iff {x : ℕ} {l : List ℕ} :
    natMemList x l = true ↔ x ∈ l := by
  induction l with
  | nil => simp [natMemList]
  | cons y ys ih =>
    simp only [natMemList, List.mem_cons]
    by_cases hxy : x = y
    · subst hxy; simp [Nat.beq_refl]
    · have hbeq : Nat.beq x y = false :=
        Bool.eq_false_iff.mpr fun h => hxy (Nat.beq_eq.mp h)
      simp [hbeq, hxy, ih]

/-- Propositional record packaging the combinatorial invariants verified by `checkSphericalDCEL`
(array lengths, `nxt` surjectivity, Euler count $V^\times + F^\times = E^\times + 2$, face-orbit
count, planarized connectedness, edge chains, and `checkSphericalDCEL = true`). Scope limit:
this predicate does not assert single-orbit vertex rotation at original vertices `< n` or
construct a topological surface drawing. -/
structure ValidSphericalDCEL (n : ℕ) (edges : List (ℕ × ℕ)) (W : PlanarizedDCEL)
    (thrackleOnly : Bool) (vX eX fX expTriples : ℕ) : Prop where
  verts_ge_orig : n ≤ vX
  seg_len : W.origOfSeg.length = eX
  dart_len : W.dartOrigin.length = 2 * eX
  nxt_len : W.nxt.length = 2 * eX
  nxt_surj : ∀ d < 2 * eX, d ∈ W.nxt
  euler_sphere : vX + fX = eX + 2
  face_orbits_eq : countFaceOrbits W.nxt (2 * eX) = fX
  connected_planarized : segConnectedFromZero vX W.dartOrigin = true
  chains_valid : ∀ i < edges.length,
    checkEdgeChain n eX W.origOfSeg W.dartOrigin W.nxt i
      (pairListGet edges i).1 (pairListGet edges i).2 = true
  full_check : checkSphericalDCEL n edges W thrackleOnly vX eX fX expTriples = true

/-- Bridge from executable `checkSphericalDCEL` to the `ValidSphericalDCEL` record of those same
checked combinatorial invariants (without adding the unchecked single-orbit rotation condition at
original vertices `< n`). -/
theorem validSphericalDCEL_of_check {n : ℕ} {edges : List (ℕ × ℕ)} {W : PlanarizedDCEL}
    {thrackleOnly : Bool} {vX eX fX expTriples : ℕ}
    (h : checkSphericalDCEL n edges W thrackleOnly vX eX fX expTriples = true) :
    ValidSphericalDCEL n edges W thrackleOnly vX eX fX expTriples := by
  have h0 := h
  unfold checkSphericalDCEL at h
  simp only [Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq, List.all_eq_true, List.mem_range] at h
  rcases h with
    ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, _⟩, h6⟩, _⟩, _⟩, _⟩, _⟩, _⟩, h12⟩, h13⟩, h14⟩, h15⟩, _⟩
  exact
    { verts_ge_orig := h1
      seg_len := h2
      dart_len := h3
      nxt_len := h4
      nxt_surj := fun d hd => natMemList_eq_true_iff.mp (h6 d hd)
      euler_sphere := h14
      face_orbits_eq := h13
      connected_planarized := h12
      chains_valid := h15
      full_check := h0 }

/-! ### Concrete Combinatorial DCEL Witnesses: $C_3$, $C_5$, $C_6$, and $C_3 \sqcup C_6$ -/

/-- Edge list of $C_3$ on `Fin 3`. -/
def c3Edges : List (ℕ × ℕ) := [(0, 1), (1, 2), (2, 0)]

/-- Mathlib `SimpleGraph (Fin 3)` for $C_3$. -/
abbrev c3Graph : SimpleGraph (Fin 3) := graphOfEdgeList 3 c3Edges

theorem card_edges_c3Graph : c3Graph.edgeFinset.card = 3 := by decide
theorem crossings_c3Graph : thrackleCrossings c3Graph = 0 := by decide

/-- Combinatorial DCEL witness for $C_3$ ($V^\times = 3, E^\times = 3, F^\times = 2$); checked in
Lean by `checkSphericalDCEL` (single-orbit vertex rotation at original vertices `< 3` verified
separately outside `checkSphericalDCEL`). -/
def c3DCEL : PlanarizedDCEL where
  origOfSeg := [0, 1, 2]
  dartOrigin := [0, 1, 1, 2, 2, 0]
  nxt := [2, 5, 4, 1, 0, 3]

theorem check_c3DCEL : checkSphericalDCEL 3 c3Edges c3DCEL true 3 3 2 0 = true := by decide

theorem c3_is_thrackle : ValidSphericalDCEL 3 c3Edges c3DCEL true 3 3 2 0 :=
  validSphericalDCEL_of_check check_c3DCEL

/-- Edge list of $C_5$ on `Fin 5`. -/
def c5Edges : List (ℕ × ℕ) := [(0, 1), (1, 2), (2, 3), (3, 4), (4, 0)]

/-- Mathlib `SimpleGraph (Fin 5)` for $C_5$. -/
abbrev c5Graph : SimpleGraph (Fin 5) := graphOfEdgeList 5 c5Edges

theorem card_edges_c5Graph : c5Graph.edgeFinset.card = 5 := by decide
theorem crossings_c5Graph : thrackleCrossings c5Graph = 5 := by decide

/-- Combinatorial pentagram DCEL witness for $C_5$
($X = 5, V^\times = 10, E^\times = 15, F^\times = 7$); checked in Lean by `checkSphericalDCEL`
(single-orbit vertex rotation at original vertices `< 5` verified separately outside
`checkSphericalDCEL`). -/
def c5DCEL : PlanarizedDCEL where
  origOfSeg := [0, 1, 0, 2, 2, 0, 3, 1, 3, 3, 1, 4, 2, 4, 4]
  dartOrigin := [
    5, 6, 7, 8, 5, 0, 9, 5, 5, 3, 6, 1, 3, 6, 7, 1,
    6, 7, 7, 4, 8, 2, 4, 8, 9, 2, 8, 9, 9, 0
  ]
  nxt := [
    13, 7, 23, 17, 29, 8, 4, 27, 12, 0, 15, 16, 10, 9, 11,
    18, 14, 1, 22, 2, 25, 26, 20, 19, 21, 28, 24, 3, 5, 6
  ]

theorem check_c5DCEL : checkSphericalDCEL 5 c5Edges c5DCEL true 10 15 7 0 = true := by decide

theorem c5_is_thrackle : ValidSphericalDCEL 5 c5Edges c5DCEL true 10 15 7 0 :=
  validSphericalDCEL_of_check check_c5DCEL

/-- Edge list of $C_6$ on `Fin 6`. -/
def c6Edges : List (ℕ × ℕ) := [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 0)]

/-- Mathlib `SimpleGraph (Fin 6)` for Conway's thrackleable $6$-cycle $C_6$. -/
abbrev c6Graph : SimpleGraph (Fin 6) := graphOfEdgeList 6 c6Edges

theorem card_edges_c6Graph : c6Graph.edgeFinset.card = 6 := by decide
theorem crossings_c6Graph : thrackleCrossings c6Graph = 9 := by decide

/-- Combinatorial DCEL witness for $C_6$
($X = 9, V^\times = 15, E^\times = 24, F^\times = 11$); checked in Lean by `checkSphericalDCEL`
(single-orbit vertex rotation at original vertices `< 6` verified separately outside
`checkSphericalDCEL`). -/
def c6DCEL : PlanarizedDCEL where
  origOfSeg := [
    0, 1, 0, 2, 2, 1, 3, 0, 3, 3, 2, 4,
    0, 4, 1, 4, 4, 1, 5, 3, 5, 2, 5, 5
  ]
  dartOrigin := [
    8, 1, 1, 7, 10, 0, 2, 6, 14, 3, 12, 11, 3, 13, 8, 6,
    7, 8, 8, 4, 9, 6, 4, 9, 10, 6, 9, 10, 11, 2, 10, 11,
    11, 5, 12, 7, 5, 12, 13, 7, 12, 13, 14, 9, 13, 14, 14, 0
  ]
  nxt := [
    2, 17, 39, 1, 47, 27, 25, 29, 12, 45, 31, 37, 41, 9, 7, 18,
    14, 3, 22, 0, 15, 26, 20, 19, 21, 30, 24, 43, 6, 32, 28, 4,
    36, 11, 16, 40, 34, 33, 35, 44, 38, 10, 23, 46, 42, 13, 5, 8
  ]

theorem check_c6DCEL : checkSphericalDCEL 6 c6Edges c6DCEL true 15 24 11 0 = true := by decide

theorem c6_is_thrackle : ValidSphericalDCEL 6 c6Edges c6DCEL true 15 24 11 0 :=
  validSphericalDCEL_of_check check_c6DCEL

/-- Edge list of the disconnected cycle union $C_3 \sqcup C_6$ on `Fin 9`. -/
def c3c6Edges : List (ℕ × ℕ) :=
  [(0, 1), (1, 2), (2, 0), (3, 4), (4, 5), (5, 6), (6, 7), (7, 8), (8, 3)]

/-- Mathlib `SimpleGraph (Fin 9)` for $C_3 \sqcup C_6$. -/
abbrev c3DisjointC6Graph : SimpleGraph (Fin 9) := graphOfEdgeList 9 c3c6Edges

theorem card_edges_c3DisjointC6 : c3DisjointC6Graph.edgeFinset.card = 9 := by decide
theorem crossings_c3DisjointC6 : thrackleCrossings c3DisjointC6Graph = 27 := by decide

/-- Combinatorial DCEL witness for disconnected $C_3 \sqcup C_6$
($n = 9, m = 9, X = 27, V^\times = 36, E^\times = 63, F^\times = 29, c^\times = 1$); checked in
Lean by `checkSphericalDCEL` (single-orbit vertex rotation at original vertices `< 9` verified
separately outside `checkSphericalDCEL`). -/
def c3c6DCEL : PlanarizedDCEL where
  origOfSeg := [
    0, 1, 2, 0, 3, 2, 3, 1, 3, 3, 1, 4, 2, 4, 0, 4, 4, 0, 5, 2, 5,
    1, 5, 3, 5, 5, 1, 6, 2, 6, 0, 6, 3, 6, 4, 6, 6, 4, 7, 0, 7, 2,
    7, 1, 7, 5, 7, 3, 7, 7, 1, 8, 2, 8, 0, 8, 5, 8, 4, 8, 6, 8, 8
  ]
  dartOrigin := [
    14, 15, 12, 17, 16, 13, 9, 1, 3, 22, 10, 2, 9, 10, 11, 2, 10, 11,
    18, 4, 27, 19, 4, 12, 26, 20, 12, 13, 25, 21, 13, 14, 24, 23, 32, 9,
    5, 33, 31, 10, 15, 16, 30, 11, 16, 17, 29, 11, 17, 18, 28, 6, 19, 1,
    6, 19, 20, 0, 19, 20, 21, 0, 20, 21, 22, 9, 21, 22, 34, 5, 22, 35,
    23, 7, 24, 14, 7, 24, 25, 14, 24, 25, 26, 13, 25, 26, 27, 12, 26, 27,
    28, 18, 27, 28, 29, 18, 28, 29, 29, 8, 30, 17, 8, 30, 31, 16, 30, 31,
    32, 15, 31, 32, 33, 15, 32, 33, 34, 23, 33, 34, 35, 23, 34, 35, 35, 3
  ]
  nxt := [
    113, 31, 45, 23, 27, 41, 53, 12, 67, 125, 15, 16, 10, 35, 11, 47, 14, 39,
    22, 49, 55, 89, 87, 19, 59, 85, 83, 2, 63, 81, 79, 5, 121, 77, 65, 111,
    115, 69, 13, 107, 105, 1, 17, 103, 101, 4, 43, 97, 95, 3, 54, 93, 7, 58,
    52, 51, 61, 62, 56, 21, 57, 66, 60, 25, 6, 70, 64, 29, 36, 119, 123, 9,
    76, 33, 0, 80, 74, 73, 75, 84, 78, 32, 30, 88, 82, 28, 26, 92, 86, 24,
    18, 96, 90, 20, 91, 98, 94, 50, 102, 46, 48, 106, 100, 99, 44, 110, 104, 42,
    40, 114, 108, 38, 109, 118, 112, 34, 72, 122, 116, 37, 117, 124, 120, 68, 8, 71
  ]

set_option maxRecDepth 20000 in
theorem check_c3c6DCEL :
    checkSphericalDCEL 9 c3c6Edges c3c6DCEL true 36 63 29 0 = true := by decide

theorem c3_disjoint_c6_is_thrackle :
    ValidSphericalDCEL 9 c3c6Edges c3c6DCEL true 36 63 29 0 :=
  validSphericalDCEL_of_check check_c3c6DCEL

end ConwayThrackle
