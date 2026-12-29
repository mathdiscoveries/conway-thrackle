/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ConwayThrackle.Interface
public import ConwayThrackle.Loads3
public import ConwayThrackle.PaperDraft1

import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Set

/-!
# Facial words (Lemma `lem:words`) and the core bounds (Proposition `prop:core`)

This module works in the facial-walk model `CellularFaceWalks` of `ConwayThrackle.Defs`,
under the cited assertions of Lemma S (`SimonLemmaS`) and the twelve-vertex property
(`TwelveVertexProperty`). It proves:

* the last assertion of Lemma S, which is the paper's own (no edge has the same hexagonal face
  on both sides, `SimonLemmaS.across_ne_self_of_hex`), the handshake identity
  (`CellularFaceWalks.handshake`), the absence of octagonal faces when `G` has no `8`-cycle
  (`deg_ne_eight_of_c8free`) and the six-edge balance `6 f₆ = ∑_{d(F) ≥ 10} h(F)`
  (`six_balance_eq`);
* Lemma `lem:words` (`paper_words`): runs and gaps of the facial word of a face of degree at
  least `10`;
* the embedding-level part of Proposition `prop:core` (`core_bounds`): the bounds
  `16 m ≤ 21 (n - χ)`, `10 m ≤ 13 (n - χ)` and `7 m ≤ 9 (n - χ)`.

Every use of the twelve-vertex property exhibits a set `S` of at most `12` vertices and more
than `|S|` edges of `G` with both ends in `S`. The graphs `θ(2,4,8)` and `DB(6,6,2)` are found
as `SimpleGraph.Copy`s.
-/

@[expose] public section

namespace ConwayThrackle

open Finset
open scoped SimpleGraph

/-! ### Cyclic shifts -/

theorem cycShift_congr {d : ℕ} (hd : 0 < d) (a : Fin d) {n m : ℕ} (h : n = m) :
    cycShift hd a n = cycShift hd a m := by
  rw [h]

theorem cycShift_mod {d : ℕ} (hd : 0 < d) (a : Fin d) (n : ℕ) :
    cycShift hd a (n % d) = cycShift hd a n := by
  ext
  simp only [cycShift]
  rw [Nat.add_mod_mod]

theorem cycShift_add_self {d : ℕ} (hd : 0 < d) (a : Fin d) (n : ℕ) :
    cycShift hd a (n + d) = cycShift hd a n := by
  ext
  simp only [cycShift]
  rw [← Nat.add_assoc, Nat.add_mod_right]

theorem cycShift_inj {d : ℕ} (hd : 0 < d) (a : Fin d) {n m : ℕ} (hn : n < d) (hm : m < d)
    (h : cycShift hd a n = cycShift hd a m) : n = m := by
  have h1 : (a.val + n) % d = (a.val + m) % d := congrArg Fin.val h
  have h2 : n % d = m % d := Nat.ModEq.add_left_cancel' a.val h1
  rwa [Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt hm] at h2

theorem cycShift_surj {d : ℕ} (hd : 0 < d) (a b : Fin d) : ∃ n < d, cycShift hd a n = b := by
  have ha := a.isLt
  have hb := b.isLt
  refine ⟨(b.val + d - a.val) % d, Nat.mod_lt _ hd, ?_⟩
  ext
  simp only [cycShift]
  rw [Nat.add_mod_mod, show a.val + (b.val + d - a.val) = b.val + d by omega, Nat.add_mod_right,
    Nat.mod_eq_of_lt hb]

theorem cycShift_prev_succ {d : ℕ} (hd : 0 < d) (a : Fin d) (n : ℕ) :
    cycShift hd (cycPrev hd a) (n + 1) = cycShift hd a n := by
  induction n with
  | zero =>
    rw [cycShift_succ hd (cycPrev hd a) 0, cycShift_zero hd (cycPrev hd a), cycShift_zero hd a,
      cycNext_cycPrev]
  | succ n ih =>
    rw [cycShift_succ hd (cycPrev hd a) (n + 1), ih, cycShift_succ hd a n]

/-- A property of `Fin d` that passes from an index to its cyclic predecessor and holds at one
index holds at every index. -/
theorem cyc_forall_of_prev {d : ℕ} (hd : 0 < d) (P : Fin d → Prop)
    (hstep : ∀ j, P j → P (cycPrev hd j)) (j₀ : Fin d) (h0 : P j₀) (t : Fin d) : P t := by
  by_contra ht
  have key : ∀ n : ℕ, ¬ P (cycShift hd t n) := by
    intro n
    induction n with
    | zero => rwa [cycShift_zero]
    | succ n ih =>
      rw [cycShift_succ]
      intro hP
      have h1 := hstep _ hP
      rw [cycPrev_cycNext] at h1
      exact ih h1
  obtain ⟨n, -, hn⟩ := cycShift_surj hd t j₀
  exact key n (by rw [hn]; exact h0)

/-! ### Closed walks without repeated vertices -/

section Walks

variable {V : Type*}

/-- The `q` edges `c (i - 1) c i` of an injective closed walk of length `q ≥ 3` are distinct. -/
theorem cyc_edge_injective {q : ℕ} (hd : 0 < q) (hq : 3 ≤ q) {c : Fin q → V}
    (hc : Function.Injective c) :
    Function.Injective fun j => s(c (cycPrev hd j), c j) := by
  intro i j hij
  rcases Sym2.eq_iff.1 hij with ⟨-, h⟩ | ⟨h1, h2⟩
  · exact hc h
  · exfalso
    have e1 := hc h1
    have e2 := hc h2
    have h3 : cycPrev hd (cycPrev hd i) = i := by rw [e1]; exact e2.symm
    have h4 := congrArg (fun x => cycNext hd (cycNext hd x)) h3
    simp only [cycNext_cycPrev] at h4
    exact cycNext_cycNext_ne_self_of_ge_three hq i h4.symm

/-- **Two closed walks.** Let `a` and `b` be closed walks of lengths `p` and `q`, `b` without
repeated vertices, with a common vertex and an edge of `b` that is not an edge of `a`. Then
fewer edges than vertices are common to both: send a common edge to its forward end along `b`;
a common vertex at which a maximal common stretch of `b` starts is missed. -/
theorem card_inter_edges_lt [DecidableEq V] {p q : ℕ} (hp : 0 < p) (hq : 0 < q) (a : Fin p → V)
    (b : Fin q → V) (hb : Function.Injective b)
    (hcommon : ∃ j, b j ∈ univ.image a)
    (hnew : ∃ j, s(b (cycPrev hq j), b j) ∉ univ.image fun i => s(a (cycPrev hp i), a i)) :
    ((univ.image fun i => s(a (cycPrev hp i), a i)) ∩
        (univ.image fun j => s(b (cycPrev hq j), b j))).card <
      ((univ.image a) ∩ (univ.image b)).card := by
  set Ea := univ.image fun i => s(a (cycPrev hp i), a i) with hEa
  set eb : Fin q → Sym2 V := fun j => s(b (cycPrev hq j), b j) with heb
  let J := univ.filter fun j => eb j ∈ Ea
  have h1 : Ea ∩ univ.image eb ⊆ J.image eb := by
    intro e he
    rw [mem_inter] at he
    obtain ⟨j, -, rfl⟩ := mem_image.1 he.2
    exact mem_image_of_mem _ (mem_filter.2 ⟨mem_univ _, he.1⟩)
  have hendA : ∀ j, eb j ∈ Ea → b (cycPrev hq j) ∈ univ.image a ∧ b j ∈ univ.image a := by
    intro j hj
    obtain ⟨i, -, hi⟩ := mem_image.1 hj
    rcases Sym2.eq_iff.1 hi with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · exact ⟨mem_image.2 ⟨_, mem_univ _, e1⟩, mem_image.2 ⟨_, mem_univ _, e2⟩⟩
    · exact ⟨mem_image.2 ⟨_, mem_univ _, e2⟩, mem_image.2 ⟨_, mem_univ _, e1⟩⟩
  have hstar : ∃ j, b j ∈ univ.image a ∧ eb j ∉ Ea := by
    by_contra hcon
    push Not at hcon
    obtain ⟨j₁, hj₁⟩ := hcommon
    have hall := cyc_forall_of_prev hq (fun j => b j ∈ univ.image a)
      (fun j hj => (hendA j (hcon j hj)).1) j₁ hj₁
    obtain ⟨j₀, hj₀⟩ := hnew
    exact hj₀ (hcon j₀ (hall j₀))
  obtain ⟨jstar, hjv, hje⟩ := hstar
  have hsub : J.image b ⊆ univ.image a ∩ univ.image b := by
    intro x hx
    obtain ⟨j, hj, rfl⟩ := mem_image.1 hx
    exact mem_inter.2 ⟨(hendA j (mem_filter.1 hj).2).2, mem_image_of_mem _ (mem_univ _)⟩
  have h2 : J.image b ⊂ univ.image a ∩ univ.image b := by
    rw [ssubset_iff_of_subset hsub]
    refine ⟨b jstar, mem_inter.2 ⟨hjv, mem_image_of_mem _ (mem_univ _)⟩, ?_⟩
    intro hmem
    obtain ⟨j, hj, hjb⟩ := mem_image.1 hmem
    rw [hb hjb] at hj
    exact hje (mem_filter.1 hj).2
  calc (Ea ∩ univ.image eb).card ≤ (J.image eb).card := card_le_card h1
    _ ≤ J.card := card_image_le
    _ = (J.image b).card := (card_image_of_injective _ hb).symm
    _ < _ := card_lt_card h2

end Walks

/-! ### Copies of `θ(2,4,8)` and `DB(6,6,2)` -/

section Copies

variable {V : Type*} {G : SimpleGraph V}

/-- An injective map `Fin N → V` that sends every listed edge to an edge of `G` is a copy of
the graph of the edge list. -/
theorem copy_of_edgeList {N : ℕ} (edges : List (ℕ × ℕ)) (F : Fin N → V)
    (hinj : Function.Injective F)
    (hadj : ∀ n m (hn : n < N) (hm : m < N), (n, m) ∈ edges → G.Adj (F ⟨n, hn⟩) (F ⟨m, hm⟩)) :
    graphOfEdgeList N edges ⊑ G := by
  refine ⟨⟨⟨F, fun {a b} hab => ?_⟩, hinj⟩⟩
  change edgeListAdjBool N edges a b = true at hab
  unfold edgeListAdjBool at hab
  rw [Bool.and_eq_true] at hab
  obtain ⟨-, hab⟩ := hab
  rw [List.any_eq_true] at hab
  obtain ⟨p, hp, hpq⟩ := hab
  simp only [Bool.or_eq_true, Bool.and_eq_true, Nat.beq_eq] at hpq
  rcases hpq with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have hp' : (a.val, b.val) ∈ edges := by rw [← h1, ← h2]; exact hp
    exact hadj a.val b.val a.isLt b.isLt hp'
  · have hp' : (b.val, a.val) ∈ edges := by rw [← h1, ← h2]; exact hp
    exact (hadj b.val a.val b.isLt a.isLt hp').symm

/-- Labels of the hexagon vertices in the copy of `θ(2,4,8)` built below: the vertices `0`,
`1`, `2`, `3`, `4`, `5` of `θ(2,4,8)` go to `c 0`, `c 2`, `c 1`, `c 5`, `c 4`, `c 3`. -/
def thetaHexIndex : Fin 13 → Fin 6 := ![0, 2, 1, 5, 4, 3, 0, 0, 0, 0, 0, 0, 0]

theorem thetaHexIndex_inj :
    ∀ a b : Fin 13, a.val < 6 → b.val < 6 → thetaHexIndex a = thetaHexIndex b → a = b := by
  decide

/-- A hexagon `c` and a path `q` of length `8` from `c 0` to `c 2` whose inner vertices are
distinct and avoid the hexagon form a `θ(2,4,8)`: the paths `c 0, c 1, c 2`,
`c 0, c 5, c 4, c 3, c 2` and `q`. -/
theorem theta_of_hex_path {c : Fin 6 → V} {q : ℕ → V} (hc : Function.Injective c)
    (hcadj : ∀ t, G.Adj (c t) (c (t + 1))) (hq0 : q 0 = c 0) (hq8 : q 8 = c 2)
    (hqadj : ∀ n < 8, G.Adj (q n) (q (n + 1)))
    (hqinj : ∀ n m, 0 < n → n < 8 → 0 < m → m < 8 → q n = q m → n = m)
    (hqc : ∀ n t, 0 < n → n < 8 → q n ≠ c t) : theta248Graph ⊑ G := by
  let F : Fin 13 → V := fun a => if a.val < 6 then c (thetaHexIndex a) else q (a.val - 5)
  have F1 : ∀ a : Fin 13, a.val < 6 → F a = c (thetaHexIndex a) := fun a ha => by
    simp [F, ha]
  have F2 : ∀ a : Fin 13, ¬ a.val < 6 → F a = q (a.val - 5) := fun a ha => by
    simp [F, ha]
  refine copy_of_edgeList theta248Edges F ?_ ?_
  · intro a b hab
    have ha13 := a.isLt
    have hb13 := b.isLt
    by_cases ha : a.val < 6 <;> by_cases hb : b.val < 6
    · rw [F1 a ha, F1 b hb] at hab
      exact thetaHexIndex_inj a b ha hb (hc hab)
    · rw [F1 a ha, F2 b hb] at hab
      exact absurd hab.symm (hqc _ _ (by omega) (by omega))
    · rw [F2 a ha, F1 b hb] at hab
      exact absurd hab (hqc _ _ (by omega) (by omega))
    · rw [F2 a ha, F2 b hb] at hab
      have := hqinj _ _ (by omega) (by omega) (by omega) (by omega) hab
      exact Fin.ext (by omega)
  · intro n m hn hm hnm
    simp only [theta248Edges, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hnm
    rcases hnm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · show G.Adj (c 0) (c 1); exact hcadj 0
    · show G.Adj (c 1) (c 2); exact hcadj 1
    · show G.Adj (c 0) (c 5); exact (hcadj 5).symm
    · show G.Adj (c 5) (c 4); exact (hcadj 4).symm
    · show G.Adj (c 4) (c 3); exact (hcadj 3).symm
    · show G.Adj (c 3) (c 2); exact (hcadj 2).symm
    · show G.Adj (c 0) (q 1); rw [← hq0]; exact hqadj 0 (by norm_num)
    · show G.Adj (q 1) (q 2); exact hqadj 1 (by norm_num)
    · show G.Adj (q 2) (q 3); exact hqadj 2 (by norm_num)
    · show G.Adj (q 3) (q 4); exact hqadj 3 (by norm_num)
    · show G.Adj (q 4) (q 5); exact hqadj 4 (by norm_num)
    · show G.Adj (q 5) (q 6); exact hqadj 5 (by norm_num)
    · show G.Adj (q 6) (q 7); exact hqadj 6 (by norm_num)
    · show G.Adj (q 7) (c 2); rw [← hq8]; exact hqadj 7 (by norm_num)

/-- Two vertex-disjoint hexagons `c`, `c'` and a vertex `y` off both, adjacent to `c 0` and
`c' 0`, form a `DB(6,6,2)`. -/
theorem db662_of_hexes {c c' : Fin 6 → V} {y : V} (hc : Function.Injective c)
    (hc' : Function.Injective c') (hcadj : ∀ t, G.Adj (c t) (c (t + 1)))
    (hcadj' : ∀ t, G.Adj (c' t) (c' (t + 1))) (hcc : ∀ s t, c s ≠ c' t)
    (hyc : ∀ t, y ≠ c t) (hyc' : ∀ t, y ≠ c' t) (h0 : G.Adj (c 0) y) (h1 : G.Adj y (c' 0)) :
    db662Graph ⊑ G := by
  let F : Fin 13 → V := fun a =>
    if h : a.val < 6 then c ⟨a.val, h⟩ else if h' : a.val < 12 then c' ⟨a.val - 6, by omega⟩
    else y
  have F1 : ∀ a : Fin 13, (ha : a.val < 6) → F a = c ⟨a.val, ha⟩ := fun a ha => by
    simp [F, ha]
  have F2 : ∀ a : Fin 13, (ha : ¬ a.val < 6) → (ha' : a.val < 12) →
      F a = c' ⟨a.val - 6, by omega⟩ := fun a ha ha' => by
    simp [F, ha, ha']
  have F3 : ∀ a : Fin 13, ¬ a.val < 6 → ¬ a.val < 12 → F a = y := fun a ha ha' => by
    simp [F, ha, ha']
  refine copy_of_edgeList db662Edges F ?_ ?_
  · intro a b hab
    have ha13 := a.isLt
    have hb13 := b.isLt
    by_cases ha : a.val < 6
    · by_cases hb : b.val < 6
      · rw [F1 a ha, F1 b hb] at hab
        exact Fin.ext (Fin.mk.inj_iff.1 (hc hab))
      · by_cases hb' : b.val < 12
        · rw [F1 a ha, F2 b hb hb'] at hab
          exact absurd hab (hcc _ _)
        · rw [F1 a ha, F3 b hb hb'] at hab
          exact absurd hab.symm (hyc _)
    · by_cases ha' : a.val < 12
      · by_cases hb : b.val < 6
        · rw [F2 a ha ha', F1 b hb] at hab
          exact absurd hab.symm (hcc _ _)
        · by_cases hb' : b.val < 12
          · rw [F2 a ha ha', F2 b hb hb'] at hab
            have := Fin.mk.inj_iff.1 (hc' hab)
            exact Fin.ext (by omega)
          · rw [F2 a ha ha', F3 b hb hb'] at hab
            exact absurd hab.symm (hyc' _)
      · by_cases hb : b.val < 6
        · rw [F3 a ha ha', F1 b hb] at hab
          exact absurd hab (hyc _)
        · by_cases hb' : b.val < 12
          · rw [F3 a ha ha', F2 b hb hb'] at hab
            exact absurd hab (hyc' _)
          · exact Fin.ext (by omega)
  · intro n m hn hm hnm
    simp only [db662Edges, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hnm
    rcases hnm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · show G.Adj (c 0) (c 1); exact hcadj 0
    · show G.Adj (c 1) (c 2); exact hcadj 1
    · show G.Adj (c 2) (c 3); exact hcadj 2
    · show G.Adj (c 3) (c 4); exact hcadj 3
    · show G.Adj (c 4) (c 5); exact hcadj 4
    · show G.Adj (c 5) (c 0); exact hcadj 5
    · show G.Adj (c' 0) (c' 1); exact hcadj' 0
    · show G.Adj (c' 1) (c' 2); exact hcadj' 1
    · show G.Adj (c' 2) (c' 3); exact hcadj' 2
    · show G.Adj (c' 3) (c' 4); exact hcadj' 3
    · show G.Adj (c' 4) (c' 5); exact hcadj' 4
    · show G.Adj (c' 5) (c' 0); exact hcadj' 5
    · show G.Adj (c 0) y; exact h0
    · show G.Adj y (c' 0); exact h1

end Copies

/-! ### Boundary vertices and edges of a face -/

namespace CellularFaceWalks

variable {V : Type*} {G : SimpleGraph V} (E : CellularFaceWalks G)

/-- The vertices on the boundary walk of the face `g`. -/
def vset [DecidableEq V] (g : E.Face) : Finset V := univ.image (E.walk g)

/-- The edges traversed by the boundary walk of the face `g`. -/
def eset [DecidableEq V] (g : E.Face) : Finset (Sym2 V) :=
  univ.image fun j => E.sideEdge ⟨g, j⟩

theorem mem_vset [DecidableEq V] {g : E.Face} {x : V} : x ∈ E.vset g ↔ ∃ j, E.walk g j = x := by
  simp [vset]

theorem mem_eset [DecidableEq V] {g : E.Face} {e : Sym2 V} :
    e ∈ E.eset g ↔ ∃ j, E.sideEdge ⟨g, j⟩ = e := by
  simp [eset]

theorem walk_mem_vset [DecidableEq V] (g : E.Face) (j : Fin (E.deg g)) :
    E.walk g j ∈ E.vset g :=
  mem_image_of_mem _ (mem_univ _)

theorem sideEdge_mem_eset [DecidableEq V] (g : E.Face) (j : Fin (E.deg g)) :
    E.sideEdge ⟨g, j⟩ ∈ E.eset g :=
  mem_image_of_mem _ (mem_univ _)

theorem walk_mem_sideEdge (g : E.Face) (j : Fin (E.deg g)) : E.walk g j ∈ E.sideEdge ⟨g, j⟩ :=
  Sym2.mem_mk_right _ _

theorem walk_prev_mem_sideEdge (g : E.Face) (j : Fin (E.deg g)) :
    E.walk g (cycPrev (E.deg_pos g) j) ∈ E.sideEdge ⟨g, j⟩ :=
  Sym2.mem_mk_left _ _

theorem mem_vset_of_mem_eset [DecidableEq V] {g : E.Face} {e : Sym2 V} {x : V}
    (he : e ∈ E.eset g) (hx : x ∈ e) : x ∈ E.vset g := by
  obtain ⟨j, rfl⟩ := E.mem_eset.1 he
  have hx' : x ∈ s(E.walk g (cycPrev (E.deg_pos g) j), E.walk g j) := hx
  rcases Sym2.mem_iff.1 hx' with rfl | rfl
  · exact E.walk_mem_vset g _
  · exact E.walk_mem_vset g _

theorem adj_walk_prev (g : E.Face) (j : Fin (E.deg g)) :
    G.Adj (E.walk g (cycPrev (E.deg_pos g) j)) (E.walk g j) :=
  E.sideEdge_mem ⟨g, j⟩

theorem adj_walk_next (g : E.Face) (j : Fin (E.deg g)) :
    G.Adj (E.walk g j) (E.walk g (cycNext (E.deg_pos g) j)) := by
  have h := E.adj_walk_prev g (cycNext (E.deg_pos g) j)
  rwa [cycPrev_cycNext] at h

theorem card_vset [DecidableEq V] {g : E.Face} (hinj : Function.Injective (E.walk g)) :
    (E.vset g).card = E.deg g := by
  rw [vset, card_image_of_injective _ hinj, card_univ, Fintype.card_fin]

theorem card_eset [DecidableEq V] {g : E.Face} (hinj : Function.Injective (E.walk g))
    (h3 : 3 ≤ E.deg g) : (E.eset g).card = E.deg g := by
  have h : Function.Injective fun j : Fin (E.deg g) => E.sideEdge ⟨g, j⟩ :=
    cyc_edge_injective (E.deg_pos g) h3 hinj
  rw [eset, card_image_of_injective _ h, card_univ, Fintype.card_fin]

theorem opp_injective : Function.Injective E.opp := fun p q h => by
  rw [← E.opp_opp p, h, E.opp_opp]

theorem across_opp (p : E.Pos) : E.across (E.opp p) = p.1 := by
  show (E.opp (E.opp p)).1 = p.1
  rw [E.opp_opp]

theorem word_eq_true {f : E.Face} {i : Fin (E.deg f)} :
    E.word f i = true ↔ E.deg (E.across ⟨f, i⟩) = 6 := by
  simp [FaceSystem.word]

/-- The edge at a position is an edge of the face across it. -/
theorem sideEdge_mem_eset_across [DecidableEq V] (p : E.Pos) :
    E.sideEdge p ∈ E.eset (E.across p) := by
  rw [mem_eset]
  refine ⟨(E.opp p).2, ?_⟩
  exact E.sideEdge_opp p

/-- If the edge at the position `p` is an edge of a face `g` other than the face of `p`, then
`g` is the face across `p`. -/
theorem across_eq_of_sideEdge_mem_eset [DecidableEq V] {p : E.Pos} {g : E.Face}
    (hg : g ≠ p.1) (h : E.sideEdge p ∈ E.eset g) : E.across p = g := by
  obtain ⟨j, hj⟩ := E.mem_eset.1 h
  rcases E.two_sides p ⟨g, j⟩ hj.symm with h1 | h1
  · exact absurd (congrArg Sigma.fst h1) hg
  · exact (congrArg Sigma.fst h1).symm

/-- A position of a face of degree at least `10` that is not a six-edge carries no edge of a
hexagonal face. -/
theorem sideEdge_not_mem_eset [DecidableEq V] {f : E.Face} (hf : 10 ≤ E.deg f) {H : E.Face}
    (h6 : E.deg H = 6) {k : Fin (E.deg f)} (hk : E.word f k = false) :
    E.sideEdge ⟨f, k⟩ ∉ E.eset H := by
  intro hmem
  have hne : H ≠ f := by
    intro h
    rw [h] at h6
    omega
  have hacr := E.across_eq_of_sideEdge_mem_eset hne hmem
  have hw : E.word f k = true := by
    rw [word_eq_true]
    rw [hacr]
    exact h6
  rw [hw] at hk
  cases hk

/-- The boundary walk of a face whose walk has no repeated vertex is a simple cycle of `G`. -/
theorem hasSimpleCycle_face {g : E.Face} (hinj : Function.Injective (E.walk g))
    (h3 : 3 ≤ E.deg g) : HasSimpleCycle G (E.deg g) :=
  ⟨h3, E.walk g, hinj, fun s => E.adj_walk_next g s⟩

/-- **Handshake.** The face degrees add up to twice the number of edges: the positions map
two-to-one onto the edges of `G`. -/
theorem handshake [Finite V] : ∑ f, E.deg f = 2 * Nat.card G.edgeSet := by
  classical
  let T : Finset (Sym2 V) := univ.image E.sideEdge
  have hset : G.edgeSet = (T : Set (Sym2 V)) := by
    ext e
    simp only [T, coe_image, coe_univ, Set.image_univ, Set.mem_range]
    constructor
    · exact E.covers e
    · rintro ⟨p, rfl⟩
      exact E.sideEdge_mem p
  have hcard : Nat.card G.edgeSet = T.card := by
    rw [hset, Nat.card_coe_set_eq, Set.ncard_coe_finset]
  have hpos : Fintype.card E.Pos = ∑ f, E.deg f := by
    simp [FaceSystem.Pos, Fintype.card_sigma]
  have hfib : ∀ e ∈ T, (univ.filter fun p : E.Pos => E.sideEdge p = e).card = 2 := by
    intro e he
    obtain ⟨p, -, rfl⟩ := mem_image.1 he
    have hfil : (univ.filter fun q : E.Pos => E.sideEdge q = E.sideEdge p) = {p, E.opp p} := by
      ext q
      simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
      constructor
      · intro hq
        exact E.two_sides p q hq.symm
      · rintro (rfl | rfl)
        · rfl
        · exact E.sideEdge_opp p
    rw [hfil, card_pair_eq_two_iff]
    exact (E.opp_ne p).symm
  have hsum := card_eq_sum_card_fiberwise (f := E.sideEdge) (s := univ) (t := T)
    (fun p _ => mem_image_of_mem _ (mem_univ p))
  rw [sum_congr rfl hfib, sum_const, smul_eq_mul, card_univ] at hsum
  rw [← hpos, hsum, hcard]
  ring

end CellularFaceWalks

open CellularFaceWalks

/-! ### Hexagonal faces -/

/-- `c` lists the boundary of the face `H` cyclically: `c` is injective, consecutive entries
are adjacent, every entry lies on `H`, and every edge of `H` joins two consecutive entries. -/
structure HexRep {V : Type*} {G : SimpleGraph V} [DecidableEq V] (E : CellularFaceWalks G)
    (H : E.Face) (c : Fin 6 → V) : Prop where
  inj : Function.Injective c
  adj : ∀ t, G.Adj (c t) (c (t + 1))
  mem : ∀ t, c t ∈ E.vset H
  edges : ∀ e ∈ E.eset H, ∃ t, e = s(c t, c (t + 1))

namespace HexRep

variable {V : Type*} {G : SimpleGraph V} [DecidableEq V] {E : CellularFaceWalks G} {H : E.Face}
  {c : Fin 6 → V}

/-- Reading a hexagon backwards. -/
theorem reflect (h : HexRep E H c) : HexRep E H (fun t => c (-t)) := by
  have n1 : ∀ a b : Fin 6, -a = -b → a = b := by decide
  have n2 : ∀ t : Fin 6, -(t + 1) + 1 = -t := by decide
  have n3 : ∀ t : Fin 6, -(-(t + 1)) = t + 1 := by decide
  have n4 : ∀ t : Fin 6, -(-(t + 1) + 1) = t := by decide
  refine ⟨fun a b hab => n1 a b (h.inj hab), fun t => ?_, fun t => h.mem (-t),
    fun e he => ?_⟩
  · have hadj := h.adj (-(t + 1))
    rw [n2] at hadj
    exact hadj.symm
  · obtain ⟨t, rfl⟩ := h.edges e he
    refine ⟨-(t + 1), ?_⟩
    show s(c t, c (t + 1)) = s(c (-(-(t + 1))), c (-(-(t + 1) + 1)))
    rw [n3, n4, Sym2.eq_swap]

/-- **Path following.** A walk `u 0, …, u k` (`k ≤ 5`) starting at `c 0`, all of whose edges are
edges of `H`, and which never returns to the vertex two steps back, runs once along the
hexagon in one direction. -/
theorem follow (h : HexRep E H c) {u : ℕ → V} {k : ℕ} (hk1 : 1 ≤ k) (hk5 : k ≤ 5)
    (hu0 : c 0 = u 0) (hedge : ∀ n < k, s(u n, u (n + 1)) ∈ E.eset H)
    (hback : ∀ n, n + 2 ≤ k → u n ≠ u (n + 2)) :
    ∃ c', HexRep E H c' ∧ ∀ t : Fin 6, t.val ≤ k → c' t = u t.val := by
  have hm1 : ∀ t : Fin 6, t + 1 = 0 → t = -1 := by decide
  obtain ⟨c', hc', h0, h1⟩ : ∃ c', HexRep E H c' ∧ c' 0 = u 0 ∧ c' 1 = u 1 := by
    obtain ⟨t, ht⟩ := h.edges _ (hedge 0 (by omega))
    rcases Sym2.eq_iff.1 ht with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · have ht0 : t = 0 := h.inj (ha.symm.trans hu0.symm)
      subst ht0
      exact ⟨c, h, hu0, hb.symm⟩
    · have ht' : t = -1 := hm1 t (h.inj (ha.symm.trans hu0.symm))
      subst ht'
      refine ⟨fun s => c (-s), h.reflect, ?_, ?_⟩
      · show c (-0) = u 0
        exact hu0
      · show c (-1) = u 1
        exact hb.symm
  have hsucc : ∀ t : Fin 6, (t + 1).val = (t.val + 1) % 6 := fun t => Fin.val_add t 1
  have key : ∀ n : ℕ, (hn : n + 1 ≤ k) →
      c' ⟨n, by omega⟩ = u n ∧ c' ⟨n + 1, by omega⟩ = u (n + 1) := by
    intro n
    induction n with
    | zero =>
      intro _
      exact ⟨h0, h1⟩
    | succ n ih =>
      intro hn
      obtain ⟨ih0, ih1⟩ := ih (by omega)
      refine ⟨ih1, ?_⟩
      obtain ⟨t, ht⟩ := hc'.edges _ (hedge (n + 1) (by omega))
      rcases Sym2.eq_iff.1 ht with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · have htn : t = ⟨n + 1, by omega⟩ := hc'.inj (ha.symm.trans ih1.symm)
        have htn' : t + 1 = ⟨n + 1 + 1, by omega⟩ := by
          apply Fin.ext
          rw [hsucc, htn]
          show (n + 1 + 1) % 6 = n + 1 + 1
          omega
        rw [htn'] at hb
        exact hb.symm
      · have htn : t + 1 = ⟨n + 1, by omega⟩ := hc'.inj (ha.symm.trans ih1.symm)
        have hv : (t.val + 1) % 6 = n + 1 := by
          have hv' := congrArg Fin.val htn
          rw [hsucc] at hv'
          exact hv'
        have htn' : t = ⟨n, by omega⟩ := by
          apply Fin.ext
          have := t.isLt
          show t.val = n
          omega
        rw [htn', ih0] at hb
        exact absurd hb.symm (hback n (by omega))
  refine ⟨c', hc', fun t ht => ?_⟩
  rcases Nat.eq_zero_or_pos t.val with h0' | hpos
  · have ht0 : t = 0 := Fin.ext h0'
    subst ht0
    exact h0
  · obtain ⟨m, hm⟩ : ∃ m, t.val = m + 1 := ⟨t.val - 1, by omega⟩
    have hkey := (key m (by omega)).2
    have ht' : (⟨m + 1, by omega⟩ : Fin 6) = t := Fin.ext hm.symm
    rw [ht'] at hkey
    rw [hm]
    exact hkey

end HexRep

namespace SimonLemmaS

variable {V : Type*} {G : SimpleGraph V} {E : CellularFaceWalks G}

/-- Two hexagonal faces with a common boundary vertex are equal. -/
theorem eq_of_hex_common [DecidableEq V] (hS : SimonLemmaS E) {H H' : E.Face}
    (h6 : E.deg H = 6) (h6' : E.deg H' = 6) {x : V} (hx : x ∈ E.vset H) (hx' : x ∈ E.vset H') :
    H = H' := by
  by_contra hne
  obtain ⟨i, rfl⟩ := E.mem_vset.1 hx
  obtain ⟨j, hj⟩ := E.mem_vset.1 hx'
  exact hS.hex_disjoint H H' h6 h6' hne i j hj.symm

/-- **Lemma S, last assertion** (the paper's own). No edge has the same hexagonal face on both
sides: such an edge would be traversed twice by the simple `6`-cycle bounding the face. -/
theorem across_ne_self_of_hex (hS : SimonLemmaS E) (p : E.Pos) (h6 : E.deg p.1 = 6) :
    E.across p ≠ p.1 := by
  obtain ⟨f, i⟩ := p
  have h6' : E.deg f = 6 := h6
  intro hacr
  have hinj := hS.short_simple f (by omega)
  have hne := E.opp_ne ⟨f, i⟩
  have hse := E.sideEdge_opp ⟨f, i⟩
  have hacr' : (E.opp ⟨f, i⟩).1 = f := hacr
  generalize E.opp ⟨f, i⟩ = q at hne hse hacr'
  obtain ⟨g, j⟩ := q
  have hgf : g = f := hacr'
  subst hgf
  have hji : j ≠ i := fun h => hne (by rw [h])
  exact hji (cyc_edge_injective (E.deg_pos g) (by omega) hinj hse)

/-- Across an edge of a hexagonal face lies a face of degree at least `10` when there are no
octagonal faces. -/
theorem deg_across_hex_ge_ten (hS : SimonLemmaS E) (hno8 : ∀ f, E.deg f ≠ 8) (p : E.Pos)
    (h6 : E.deg p.1 = 6) : 10 ≤ E.deg (E.across p) := by
  classical
  have hne := hS.across_ne_self_of_hex p h6
  have hge := hS.deg_ge_six (E.across p)
  have h8 := hno8 (E.across p)
  have h6' : E.deg (E.across p) ≠ 6 := by
    intro h6'
    apply hne
    have hx : E.walk p.1 p.2 ∈ E.vset (E.across p) :=
      E.mem_vset_of_mem_eset (E.sideEdge_mem_eset_across p) (E.walk_mem_sideEdge p.1 p.2)
    exact (hS.eq_of_hex_common h6 h6' (E.walk_mem_vset p.1 p.2) hx).symm
  obtain ⟨k, hk⟩ := hS.deg_even (E.across p)
  omega

/-- A hexagonal face has a cyclic listing starting at any of its boundary positions. -/
theorem exists_hexRep [DecidableEq V] (hS : SimonLemmaS E) {H : E.Face} (h6 : E.deg H = 6)
    (j₀ : Fin (E.deg H)) : ∃ c, HexRep E H c ∧ c 0 = E.walk H j₀ := by
  have hd := E.deg_pos H
  have hinj := hS.short_simple H (by omega)
  have hstep : ∀ t : Fin 6,
      E.walk H (cycShift hd j₀ (t + 1).val) = E.walk H (cycNext hd (cycShift hd j₀ t.val)) := by
    intro t
    rw [← cycShift_succ, ← cycShift_mod hd j₀ (t.val + 1)]
    have hv : (t + 1).val = (t.val + 1) % E.deg H := by
      rw [h6]
      exact Fin.val_add t 1
    rw [hv]
  refine ⟨fun t => E.walk H (cycShift hd j₀ t.val), ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · intro a b hab
    have ha := a.isLt
    have hb := b.isLt
    exact Fin.ext (cycShift_inj hd j₀ (by omega) (by omega) (hinj hab))
  · intro t
    show G.Adj (E.walk H (cycShift hd j₀ t.val)) (E.walk H (cycShift hd j₀ (t + 1).val))
    rw [hstep]
    exact E.adj_walk_next H _
  · intro t
    exact E.walk_mem_vset H _
  · intro e he
    obtain ⟨j, rfl⟩ := E.mem_eset.1 he
    obtain ⟨n, hn, hnj⟩ := cycShift_surj hd j₀ (cycPrev hd j)
    refine ⟨⟨n, by omega⟩, ?_⟩
    show s(E.walk H (cycPrev hd j), E.walk H j) = s(E.walk H (cycShift hd j₀ n),
      E.walk H (cycShift hd j₀ ((⟨n, by omega⟩ : Fin 6) + 1).val))
    rw [hstep ⟨n, by omega⟩]
    show s(E.walk H (cycPrev hd j), E.walk H j) = s(E.walk H (cycShift hd j₀ n),
      E.walk H (cycNext hd (cycShift hd j₀ n)))
    rw [hnj, cycNext_cycPrev]
  · show E.walk H (cycShift hd j₀ 0) = E.walk H j₀
    rw [cycShift_zero]

/-- Two hexagonal faces (equal or not) have as many boundary edges as boundary vertices, and at
most `12` boundary vertices. -/
theorem hexPair_cards [DecidableEq V] (hS : SimonLemmaS E) {H H' : E.Face} (h6 : E.deg H = 6)
    (h6' : E.deg H' = 6) :
    (E.eset H ∪ E.eset H').card = (E.vset H ∪ E.vset H').card ∧
      (E.vset H ∪ E.vset H').card ≤ 12 := by
  have hi := hS.short_simple H (by omega)
  have hi' := hS.short_simple H' (by omega)
  have cv := E.card_vset hi
  have cv' := E.card_vset hi'
  have ce := E.card_eset hi (by omega)
  have ce' := E.card_eset hi' (by omega)
  by_cases hHH : H = H'
  · subst hHH
    simp only [union_self]
    omega
  · have dv : Disjoint (E.vset H) (E.vset H') := by
      rw [disjoint_left]
      intro x hx hx'
      exact hHH (hS.eq_of_hex_common h6 h6' hx hx')
    have de : Disjoint (E.eset H) (E.eset H') := by
      rw [disjoint_left]
      intro e he he'
      obtain ⟨j, rfl⟩ := E.mem_eset.1 he
      exact hHH (hS.eq_of_hex_common h6 h6' (E.walk_mem_vset H j)
        (E.mem_vset_of_mem_eset he' (E.walk_mem_sideEdge H j)))
    rw [card_union_of_disjoint dv, card_union_of_disjoint de]
    omega

/-- An edge of `G` that is not an edge of the hexagonal faces `H`, `H'` cannot join two of
their boundary vertices: a `6`-cycle with a chord, or two disjoint `6`-cycles with an edge
between them, would contradict the twelve-vertex property. -/
theorem no_extra_edge [DecidableEq V] (hS : SimonLemmaS E) (h12 : TwelveVertexProperty G)
    {H H' : E.Face} (h6 : E.deg H = 6) (h6' : E.deg H' = 6) {e : Sym2 V}
    (he : e ∈ G.edgeSet) (hnot : e ∉ E.eset H ∪ E.eset H')
    (hends : ∀ v ∈ e, v ∈ E.vset H ∪ E.vset H') : False := by
  obtain ⟨hcard, hle⟩ := hS.hexPair_cards h6 h6'
  have hA := h12 (E.vset H ∪ E.vset H') (insert e (E.eset H ∪ E.eset H')) hle ?_ ?_
  · rw [card_insert_of_notMem hnot] at hA
    omega
  · intro x hx
    rcases mem_insert.1 hx with rfl | hx
    · exact he
    · rcases mem_union.1 hx with hx | hx
      · obtain ⟨j, rfl⟩ := E.mem_eset.1 hx
        exact E.sideEdge_mem _
      · obtain ⟨j, rfl⟩ := E.mem_eset.1 hx
        exact E.sideEdge_mem _
  · intro x hx v hv
    rcases mem_insert.1 hx with rfl | hx
    · exact hends v hv
    · rcases mem_union.1 hx with hx | hx
      · exact mem_union_left _ (E.mem_vset_of_mem_eset hx hv)
      · exact mem_union_right _ (E.mem_vset_of_mem_eset hx hv)

/-- A hexagonal face `H` and a face `f` of degree `10` or `12` with a common boundary vertex
have fewer common edges than common vertices, and their union has more edges than vertices. -/
theorem hex_face_counting [DecidableEq V] (hS : SimonLemmaS E) {H f : E.Face}
    (h6 : E.deg H = 6) (hf10 : 10 ≤ E.deg f) (hf12 : E.deg f ≤ 12)
    (hcommon : ∃ x, x ∈ E.vset H ∧ x ∈ E.vset f) :
    (E.eset H ∩ E.eset f).card < (E.vset H ∩ E.vset f).card ∧
      (E.vset H ∪ E.vset f).card < (E.eset H ∪ E.eset f).card := by
  have hH := hS.short_simple H (by omega)
  have hfi := hS.short_simple f hf12
  have cvH := E.card_vset hH
  have cvf := E.card_vset hfi
  have ceH := E.card_eset hH (by omega)
  have cef := E.card_eset hfi (by omega)
  have key : (E.eset H ∩ E.eset f).card < (E.vset H ∩ E.vset f).card := by
    refine card_inter_edges_lt (E.deg_pos H) (E.deg_pos f) (E.walk H) (E.walk f) hfi ?_ ?_
    · obtain ⟨x, hxH, hxf⟩ := hcommon
      obtain ⟨j, rfl⟩ := E.mem_vset.1 hxf
      exact ⟨j, hxH⟩
    · have hnew : ¬ E.eset f ⊆ E.eset H := fun hsub => by
        have := card_le_card hsub
        omega
      rw [not_subset] at hnew
      obtain ⟨e, hef, heH⟩ := hnew
      obtain ⟨j, rfl⟩ := E.mem_eset.1 hef
      exact ⟨j, heH⟩
  refine ⟨key, ?_⟩
  have u1 := card_union_add_card_inter (E.vset H) (E.vset f)
  have u2 := card_union_add_card_inter (E.eset H) (E.eset f)
  omega

/-- A hexagonal face and a face of degree `10` or `12` sharing at least `deg f - 6` boundary
vertices contradict the twelve-vertex property. -/
theorem twelve_contra [DecidableEq V] (hS : SimonLemmaS E) (h12 : TwelveVertexProperty G)
    {H f : E.Face} (h6 : E.deg H = 6) (hf10 : 10 ≤ E.deg f) (hf12 : E.deg f ≤ 12)
    (hcommon : ∃ x, x ∈ E.vset H ∧ x ∈ E.vset f)
    (hbig : E.deg f + 6 ≤ 12 + (E.vset H ∩ E.vset f).card) : False := by
  have hH := hS.short_simple H (by omega)
  have hfi := hS.short_simple f hf12
  obtain ⟨-, hlt⟩ := hS.hex_face_counting h6 hf10 hf12 hcommon
  have u1 := card_union_add_card_inter (E.vset H) (E.vset f)
  rw [E.card_vset hH, E.card_vset hfi] at u1
  have hA := h12 (E.vset H ∪ E.vset f) (E.eset H ∪ E.eset f) (by omega) ?_ ?_
  · omega
  · intro e he
    rcases mem_union.1 he with he | he
    · obtain ⟨j, rfl⟩ := E.mem_eset.1 he
      exact E.sideEdge_mem _
    · obtain ⟨j, rfl⟩ := E.mem_eset.1 he
      exact E.sideEdge_mem _
  · intro e he v hv
    rcases mem_union.1 he with he | he
    · exact mem_union_left _ (E.mem_vset_of_mem_eset he hv)
    · exact mem_union_right _ (E.mem_vset_of_mem_eset he hv)

/-! ### Lemma `lem:words` -/

/-- `lem:words`(i), consecutive six-edges: two consecutive six-edges have the same hexagonal
face across them (both hexagons contain the vertex `v_i`). -/
theorem across_eq_of_six_six (hS : SimonLemmaS E) {f : E.Face} (i : Fin (E.deg f))
    (h1 : E.word f i = true) (h2 : E.word f (cycNext (E.deg_pos f) i) = true) :
    E.across ⟨f, i⟩ = E.across ⟨f, cycNext (E.deg_pos f) i⟩ := by
  classical
  rw [word_eq_true] at h1 h2
  refine hS.eq_of_hex_common h1 h2 (x := E.walk f i) ?_ ?_
  · exact E.mem_vset_of_mem_eset (E.sideEdge_mem_eset_across ⟨f, i⟩) (E.walk_mem_sideEdge f i)
  · have hmem := E.walk_prev_mem_sideEdge f (cycNext (E.deg_pos f) i)
    rw [cycPrev_cycNext] at hmem
    exact E.mem_vset_of_mem_eset (E.sideEdge_mem_eset_across _) hmem

/-- A run of six-edges lies across one hexagonal face. -/
theorem across_run (hS : SimonLemmaS E) {f : E.Face} (i : Fin (E.deg f)) (n : ℕ)
    (hrun : ∀ t < n, E.word f (cycShift (E.deg_pos f) i t) = true) :
    ∀ t < n, E.across ⟨f, cycShift (E.deg_pos f) i t⟩ = E.across ⟨f, i⟩ := by
  intro t
  induction t with
  | zero =>
    intro _
    rw [cycShift_zero]
  | succ t ih =>
    intro ht
    rw [← ih (by omega), cycShift_succ]
    have h2 := hrun (t + 1) ht
    rw [cycShift_succ] at h2
    exact (hS.across_eq_of_six_six _ (hrun t (by omega)) h2).symm

/-- `lem:words`(i), runs: runs at most `6`. Seven consecutive six-edges would be seven
distinct positions whose opposite positions all lie on one hexagonal face, which has only six
positions. -/
theorem maxRun_six (hS : SimonLemmaS E) {f : E.Face} (hf : 10 ≤ E.deg f) :
    MaxRunLe (E.deg_pos f) 6 (E.word f) := by
  classical
  unfold MaxRunLe
  intro i
  by_contra hcon
  push Not at hcon
  have hrun : ∀ t < 7, E.word f (cycShift (E.deg_pos f) i t) = true := fun t ht => by
    simpa using hcon ⟨t, ht⟩
  have hacr := hS.across_run i 7 hrun
  have h6 : E.deg (E.across ⟨f, i⟩) = 6 := by
    have := hrun 0 (by norm_num)
    rwa [cycShift_zero, word_eq_true] at this
  generalize E.across ⟨f, i⟩ = H at hacr h6
  let φ : Fin 7 → E.Pos := fun t => E.opp ⟨f, cycShift (E.deg_pos f) i t.val⟩
  have hφ : Function.Injective φ := by
    intro a b hab
    have hab' : E.opp ⟨f, cycShift (E.deg_pos f) i a.val⟩ =
        E.opp ⟨f, cycShift (E.deg_pos f) i b.val⟩ := hab
    have h2 := sigma_mk_injective (E.opp_injective hab')
    have ha := a.isLt
    have hb := b.isLt
    exact Fin.ext (cycShift_inj _ i (by omega) (by omega) h2)
  have hsub : univ.image φ ⊆
      ({H} : Finset E.Face).sigma fun g => (univ : Finset (Fin (E.deg g))) := by
    intro p hp
    obtain ⟨t, -, rfl⟩ := mem_image.1 hp
    rw [mem_sigma, mem_singleton]
    exact ⟨hacr t.val t.isLt, mem_univ _⟩
  have hc := card_le_card hsub
  rw [card_image_of_injective _ hφ, card_sigma, sum_singleton] at hc
  simp only [card_univ, Fintype.card_fin] at hc
  omega

/-- `lem:words`(ii): gaps at least `2`. -/
theorem noUnitGap (hS : SimonLemmaS E) (h12 : TwelveVertexProperty G) {f : E.Face}
    (hf : 10 ≤ E.deg f) : NoUnitGap (E.deg_pos f) (E.word f) := by
  classical
  unfold NoUnitGap
  rintro k ⟨h1, h2, h3⟩
  have hH := E.word_eq_true.1 h1
  have hH' := E.word_eq_true.1 h3
  refine hS.no_extra_edge h12 hH hH' (E.sideEdge_mem ⟨f, k⟩) ?_ ?_
  · rw [mem_union, not_or]
    exact ⟨E.sideEdge_not_mem_eset hf hH h2, E.sideEdge_not_mem_eset hf hH' h2⟩
  · intro v hv
    have hv' : v ∈ s(E.walk f (cycPrev (E.deg_pos f) k), E.walk f k) := hv
    rcases Sym2.mem_iff.1 hv' with rfl | rfl
    · exact mem_union_left _ (E.mem_vset_of_mem_eset (E.sideEdge_mem_eset_across _)
        (E.walk_mem_sideEdge f _))
    · have hmem := E.walk_prev_mem_sideEdge f (cycNext (E.deg_pos f) k)
      rw [cycPrev_cycNext] at hmem
      exact mem_union_right _ (E.mem_vset_of_mem_eset (E.sideEdge_mem_eset_across _) hmem)

/-- `lem:words`(iii): a decagonal face has runs at most `2`. Three consecutive six-edges are
three common edges of the decagon and a hexagon, so they have at least four common vertices
and their union lies on at most `12` vertices with more edges than vertices. -/
theorem maxRun_two_of_ten (hS : SimonLemmaS E) (h12 : TwelveVertexProperty G) {f : E.Face}
    (h10 : E.deg f = 10) : MaxRunLe (E.deg_pos f) 2 (E.word f) := by
  classical
  unfold MaxRunLe
  intro i
  by_contra hcon
  push Not at hcon
  have hrun : ∀ t < 3, E.word f (cycShift (E.deg_pos f) i t) = true := fun t ht => by
    simpa using hcon ⟨t, ht⟩
  have hacr := hS.across_run i 3 hrun
  have h6 : E.deg (E.across ⟨f, i⟩) = 6 := by
    have := hrun 0 (by norm_num)
    rwa [cycShift_zero, word_eq_true] at this
  have hcommon : ∃ x, x ∈ E.vset (E.across ⟨f, i⟩) ∧ x ∈ E.vset f :=
    ⟨E.walk f i, E.mem_vset_of_mem_eset (E.sideEdge_mem_eset_across ⟨f, i⟩)
      (E.walk_mem_sideEdge f i), E.walk_mem_vset f i⟩
  generalize E.across ⟨f, i⟩ = H at hacr h6 hcommon
  have hfi := hS.short_simple f (by omega)
  have hshared : ∀ t < 3, E.sideEdge ⟨f, cycShift (E.deg_pos f) i t⟩ ∈ E.eset H ∩ E.eset f := by
    intro t ht
    refine mem_inter.2 ⟨?_, E.sideEdge_mem_eset f _⟩
    rw [← hacr t ht]
    exact E.sideEdge_mem_eset_across _
  have hcard3 : 3 ≤ (E.eset H ∩ E.eset f).card := by
    have hsub : (range 3).image (fun t => E.sideEdge ⟨f, cycShift (E.deg_pos f) i t⟩) ⊆
        E.eset H ∩ E.eset f := by
      intro e he
      obtain ⟨t, ht, rfl⟩ := mem_image.1 he
      exact hshared t (mem_range.1 ht)
    have hinj : Set.InjOn (fun t => E.sideEdge ⟨f, cycShift (E.deg_pos f) i t⟩)
        (range 3 : Finset ℕ) := by
      intro a ha b hb hab
      have hab' : E.sideEdge ⟨f, cycShift (E.deg_pos f) i a⟩ =
          E.sideEdge ⟨f, cycShift (E.deg_pos f) i b⟩ := hab
      have h2 := cyc_edge_injective (E.deg_pos f) (by omega) hfi hab'
      simp only [coe_range, Set.mem_Iio] at ha hb
      exact cycShift_inj (E.deg_pos f) i (by omega) (by omega) h2
    have := card_le_card hsub
    rwa [card_image_of_injOn hinj, card_range] at this
  obtain ⟨hlt, -⟩ := hS.hex_face_counting h6 (by omega) (by omega) hcommon
  exact hS.twelve_contra h12 h6 (by omega) (by omega) hcommon (by omega)

/-- `lem:words`(iv), the geometric step: `k` consecutive six-edges (`k = 2` on a decagon,
`k = 4` on a dodecagon) give a `θ(2,4,8)`. The shared path `P` runs along the hexagon; if the
hexagon met the face boundary outside `P` the twelve-vertex property would fail, and otherwise
the hexagon and the rest of the face boundary form the theta graph. -/
theorem theta_of_run (hS : SimonLemmaS E) (h12 : TwelveVertexProperty G) {f : E.Face} {k : ℕ}
    (hk : k = 2 ∨ k = 4) (hdk : E.deg f = k + 8) (i : Fin (E.deg f))
    (hrun : ∀ t < k, E.word f (cycShift (E.deg_pos f) i t) = true) : theta248Graph ⊑ G := by
  classical
  have hd := E.deg_pos f
  have hfi : Function.Injective (E.walk f) := hS.short_simple f (by omega)
  have hacr := hS.across_run i k hrun
  have h6 : E.deg (E.across ⟨f, i⟩) = 6 := by
    have := hrun 0 (by omega)
    rwa [cycShift_zero, word_eq_true] at this
  generalize E.across ⟨f, i⟩ = H at hacr h6
  obtain ⟨a, ha⟩ : ∃ a, a = cycPrev hd i := ⟨_, rfl⟩
  let u : ℕ → V := fun n => E.walk f (cycShift hd a n)
  have hu_inj : ∀ n m, n < E.deg f → m < E.deg f → u n = u m → n = m :=
    fun n m hn hm h => cycShift_inj hd a hn hm (hfi h)
  have hu_adj : ∀ n, G.Adj (u n) (u (n + 1)) := by
    intro n
    show G.Adj (E.walk f (cycShift hd a n)) (E.walk f (cycShift hd a (n + 1)))
    rw [cycShift_succ]
    exact E.adj_walk_next f _
  have hu_per : u (E.deg f) = u 0 := by
    show E.walk f (cycShift hd a (E.deg f)) = E.walk f (cycShift hd a 0)
    rw [← cycShift_add_self hd a 0, zero_add]
  have hu_edge : ∀ t < k, s(u t, u (t + 1)) ∈ E.eset H := by
    intro t ht
    have hmem := E.sideEdge_mem_eset_across ⟨f, cycShift hd i t⟩
    rw [hacr t ht] at hmem
    have e1 : cycShift hd a (t + 1) = cycShift hd i t := by
      rw [ha]
      exact cycShift_prev_succ hd i t
    have e2 : cycPrev hd (cycShift hd i t) = cycShift hd a t := by
      rw [← e1, cycShift_succ, cycPrev_cycNext]
    have e : E.sideEdge ⟨f, cycShift hd i t⟩ = s(u t, u (t + 1)) := by
      show s(E.walk f (cycPrev hd (cycShift hd i t)), E.walk f (cycShift hd i t)) =
        s(E.walk f (cycShift hd a t), E.walk f (cycShift hd a (t + 1)))
      rw [e2, e1]
    rwa [e] at hmem
  have hu0H : u 0 ∈ E.vset H :=
    E.mem_vset_of_mem_eset (hu_edge 0 (by omega)) (Sym2.mem_mk_left _ _)
  obtain ⟨j₀, hj₀⟩ := E.mem_vset.1 hu0H
  obtain ⟨c, hc, hc0⟩ := hS.exists_hexRep h6 j₀
  obtain ⟨c', hc', hcu⟩ := hc.follow (u := u) (k := k) (by omega) (by omega)
    (by rw [hc0, hj₀]) hu_edge
    (fun n hn h => absurd (hu_inj _ _ (by omega) (by omega) h) (by omega))
  -- the hexagon meets the face boundary only along `u 0, …, u k`
  have hoff : ∀ m, k < m → m < E.deg f → u m ∉ E.vset H := by
    intro m hm1 hm2 hmH
    refine hS.twelve_contra h12 h6 (by omega) (by omega) ⟨u 0, hu0H, E.walk_mem_vset f _⟩ ?_
    have hsub : (insert m (range (k + 1))).image u ⊆ E.vset H ∩ E.vset f := by
      intro x hx
      obtain ⟨n, hn, rfl⟩ := mem_image.1 hx
      refine mem_inter.2 ⟨?_, E.walk_mem_vset f _⟩
      rcases mem_insert.1 hn with rfl | hn
      · exact hmH
      · have hn' := mem_range.1 hn
        have hmem := hc'.mem ⟨n, by omega⟩
        rw [hcu ⟨n, by omega⟩ (by show n ≤ k; omega)] at hmem
        exact hmem
    have hinj : Set.InjOn u (insert m (range (k + 1)) : Finset ℕ) := by
      intro n hn n' hn' h
      simp only [coe_insert, coe_range, Set.mem_insert_iff, Set.mem_Iio] at hn hn'
      exact hu_inj n n' (by omega) (by omega) h
    have hle := card_le_card hsub
    rw [card_image_of_injOn hinj, card_insert_of_notMem (by simp only [mem_range]; omega),
      card_range] at hle
    omega
  -- the hexagon in the direction in which `c'' 0 = u 0` and `c'' 2 = u k`
  obtain ⟨c'', hc'', hc''0, hc''2⟩ : ∃ c'', HexRep E H c'' ∧ c'' 0 = u 0 ∧ c'' 2 = u k := by
    rcases hk with rfl | rfl
    · exact ⟨c', hc', hcu 0 (by decide), hcu 2 (by decide)⟩
    · refine ⟨fun t => c' (-t), hc'.reflect, ?_, ?_⟩
      · show c' (-0) = u 0
        rw [neg_zero]
        exact hcu 0 (by decide)
      · show c' (-2) = u 4
        have e : (-2 : Fin 6) = 4 := by decide
        rw [e]
        exact hcu 4 (by decide)
  have hq0 : u (E.deg f - 0) = c'' 0 := by
    rw [Nat.sub_zero, hc''0, hu_per]
  have hq8 : u (E.deg f - 8) = c'' 2 := by
    rw [hc''2, show E.deg f - 8 = k by omega]
  refine theta_of_hex_path hc''.inj hc''.adj (q := fun n => u (E.deg f - n)) hq0 hq8 ?_ ?_ ?_
  · intro n hn
    have hadj := hu_adj (E.deg f - (n + 1))
    rw [show E.deg f - (n + 1) + 1 = E.deg f - n by omega] at hadj
    exact hadj.symm
  · intro n m hn0 hn8 hm0 hm8 h
    have := hu_inj _ _ (by omega) (by omega) h
    omega
  · intro n t hn0 hn8 h
    have h' : u (E.deg f - n) = c'' t := h
    exact hoff (E.deg f - n) (by omega) (by omega) (by rw [h']; exact hc''.mem t)

/-- `lem:words`(v), the geometric step: a gap of length exactly `2` between six-edges with
hexagonal faces `H`, `H'` across them gives a `DB(6,6,2)` (the other cases contradict the
twelve-vertex property). Here `x y z` is the boundary path `v_{i-1} v_i v_{i+1}`. -/
theorem dbl_gap_core [DecidableEq V] (hS : SimonLemmaS E) (h12 : TwelveVertexProperty G)
    {H H' : E.Face} (h6 : E.deg H = 6) (h6' : E.deg H' = 6) {x y z : V}
    (hx : x ∈ E.vset H) (hz : z ∈ E.vset H') (hxy : G.Adj x y) (hyz : G.Adj y z) (hxz : x ≠ z)
    (h1 : s(x, y) ∉ E.eset H ∪ E.eset H') (h2 : s(y, z) ∉ E.eset H ∪ E.eset H') :
    db662Graph ⊑ G := by
  by_cases hy : y ∈ E.vset H ∪ E.vset H'
  · exfalso
    refine hS.no_extra_edge h12 h6 h6' hxy h1 ?_
    intro v hv
    rcases Sym2.mem_iff.1 hv with rfl | rfl
    · exact mem_union_left _ hx
    · exact hy
  · by_cases hHH : H = H'
    · exfalso
      subst hHH
      simp only [union_self] at h1 h2 hy
      have hi := hS.short_simple H (by omega)
      have cv := E.card_vset hi
      have ce := E.card_eset hi (by omega)
      have hne : s(x, y) ≠ s(y, z) := by
        intro h
        rcases Sym2.eq_iff.1 h with ⟨h3, -⟩ | ⟨h3, -⟩
        · exact G.ne_of_adj hxy h3
        · exact hxz h3
      have hA := h12 (insert y (E.vset H)) (insert s(x, y) (insert s(y, z) (E.eset H)))
        (by rw [card_insert_of_notMem hy]; omega) ?_ ?_
      · rw [card_insert_of_notMem hy, card_insert_of_notMem, card_insert_of_notMem h2] at hA
        · omega
        · rw [mem_insert, not_or]
          exact ⟨hne, h1⟩
      · intro e he
        rcases mem_insert.1 he with rfl | he
        · exact hxy
        rcases mem_insert.1 he with rfl | he
        · exact hyz
        obtain ⟨j, rfl⟩ := E.mem_eset.1 he
        exact E.sideEdge_mem _
      · intro e he v hv
        rcases mem_insert.1 he with rfl | he
        · rcases Sym2.mem_iff.1 hv with rfl | rfl
          · exact mem_insert_of_mem hx
          · exact mem_insert_self _ _
        rcases mem_insert.1 he with rfl | he
        · rcases Sym2.mem_iff.1 hv with rfl | rfl
          · exact mem_insert_self _ _
          · exact mem_insert_of_mem hz
        exact mem_insert_of_mem (E.mem_vset_of_mem_eset he hv)
    · obtain ⟨j₀, hj₀⟩ := E.mem_vset.1 hx
      obtain ⟨j₀', hj₀'⟩ := E.mem_vset.1 hz
      obtain ⟨c, hc, hc0⟩ := hS.exists_hexRep h6 j₀
      obtain ⟨c', hc', hc0'⟩ := hS.exists_hexRep h6' j₀'
      rw [hj₀] at hc0
      rw [hj₀'] at hc0'
      refine db662_of_hexes hc.inj hc'.inj hc.adj hc'.adj ?_ ?_ ?_ (by rw [hc0]; exact hxy)
        (by rw [hc0']; exact hyz)
      · intro s t hst
        have hmem := hc'.mem t
        rw [← hst] at hmem
        exact hHH (hS.eq_of_hex_common h6 h6' (hc.mem s) hmem)
      · intro t hyt
        have hmem := hc.mem t
        rw [← hyt] at hmem
        exact hy (mem_union_left _ hmem)
      · intro t hyt
        have hmem := hc'.mem t
        rw [← hyt] at hmem
        exact hy (mem_union_right _ hmem)

/-- `lem:words`(v): no gap of length exactly `2` when `G` has no `DB(6,6,2)` (with `noUnitGap`:
gaps at least `3`). -/
theorem noDoubleGap (hS : SimonLemmaS E) (h12 : TwelveVertexProperty G) {f : E.Face}
    (hf : 10 ≤ E.deg f) (hDB : db662Graph.Free G) : NoDoubleGap (E.deg_pos f) (E.word f) := by
  classical
  unfold NoDoubleGap
  rintro k ⟨h1, h2, h3, h4⟩
  have hd := E.deg_pos f
  have hH := E.word_eq_true.1 h1
  have hH' := E.word_eq_true.1 h4
  have hx : E.walk f (cycPrev hd k) ∈ E.vset (E.across ⟨f, cycPrev hd k⟩) :=
    E.mem_vset_of_mem_eset (E.sideEdge_mem_eset_across _) (E.walk_mem_sideEdge f _)
  have hz : E.walk f (cycNext hd k) ∈
      E.vset (E.across ⟨f, cycNext hd (cycNext hd k)⟩) := by
    have hmem := E.walk_prev_mem_sideEdge f (cycNext hd (cycNext hd k))
    rw [cycPrev_cycNext] at hmem
    exact E.mem_vset_of_mem_eset (E.sideEdge_mem_eset_across _) hmem
  have e2 : E.sideEdge ⟨f, cycNext hd k⟩ =
      s(E.walk f k, E.walk f (cycNext hd k)) := by
    show s(E.walk f (cycPrev hd (cycNext hd k)), E.walk f (cycNext hd k)) = _
    rw [cycPrev_cycNext]
  have hyz : G.Adj (E.walk f k) (E.walk f (cycNext hd k)) := E.adj_walk_next f k
  refine hDB (hS.dbl_gap_core h12 hH hH' hx hz (E.adj_walk_prev f k) hyz (hS.no_return f k)
    ?_ ?_)
  · rw [mem_union, not_or]
    exact ⟨E.sideEdge_not_mem_eset hf hH h2, E.sideEdge_not_mem_eset hf hH' h2⟩
  · rw [← e2, mem_union, not_or]
    exact ⟨E.sideEdge_not_mem_eset hf hH h3, E.sideEdge_not_mem_eset hf hH' h3⟩

end SimonLemmaS

/-! ### Main statements -/

section Main

variable {V : Type*} {G : SimpleGraph V}

/-- No octagonal face when `G` has no `8`-cycle: an octagonal face is bounded by a simple
`8`-cycle (Lemma S). -/
theorem deg_ne_eight_of_c8free {E : CellularFaceWalks G} (hS : SimonLemmaS E)
    (hC8 : (SimpleGraph.cycleGraph 8).Free G) (f : E.Face) : E.deg f ≠ 8 := by
  intro h8
  have hc := E.hasSimpleCycle_face (hS.short_simple f (by omega)) (by omega)
  rw [h8] at hc
  exact hC8 ((hasSimpleCycle_iff_isContained G (by norm_num)).1 hc)

/-- **Six-edge balance** (proof of Proposition `prop:core`). Without octagonal faces, the
opposite-side map is a bijection from the positions of the hexagonal faces onto the six-edges of
the faces of degree at least `10`, so `6 f₆ = ∑_{d(F) ≥ 10} h(F)`. -/
theorem six_balance_eq {E : CellularFaceWalks G} (hS : SimonLemmaS E)
    (hno8 : ∀ f, E.deg f ≠ 8) :
    ∑ f with E.deg f = 6, 6 = ∑ f with 10 ≤ E.deg f, E.load f := by
  classical
  have hA : ((univ.filter fun f => E.deg f = 6).sigma
      fun f => (univ : Finset (Fin (E.deg f)))).card = ∑ f with E.deg f = 6, 6 := by
    rw [card_sigma]
    refine sum_congr rfl fun f hf => ?_
    rw [card_univ, Fintype.card_fin]
    exact (mem_filter.1 hf).2
  have hB : ((univ.filter fun f => 10 ≤ E.deg f).sigma
      fun f => univ.filter fun i => E.word f i = true).card =
      ∑ f with 10 ≤ E.deg f, E.load f := by
    rw [card_sigma]
    rfl
  rw [← hA, ← hB, ← card_image_of_injective _ E.opp_injective]
  congr 1
  ext q
  rw [mem_image]
  constructor
  · rintro ⟨p, hp, rfl⟩
    rw [mem_sigma, mem_filter] at hp
    rw [mem_sigma, mem_filter, mem_filter, E.word_eq_true]
    refine ⟨⟨mem_univ _, hS.deg_across_hex_ge_ten hno8 p hp.1.2⟩, mem_univ _, ?_⟩
    show E.deg (E.across (E.opp p)) = 6
    rw [E.across_opp]
    exact hp.1.2
  · intro hq
    rw [mem_sigma, mem_filter, mem_filter, E.word_eq_true] at hq
    refine ⟨E.opp q, ?_, E.opp_opp q⟩
    rw [mem_sigma, mem_filter]
    exact ⟨⟨mem_univ _, hq.2.2⟩, mem_univ _⟩

/-- The face data of a cellular embedding with the cited properties of Lemma S and no
`8`-cycle in `G`, as a `LoadedEmbedding` of `ConwayThrackle.PaperDraft1`: `n = |V|`,
`m = |E(G)|`, the faces and degrees of the embedding, and `h(F)` the load of `F`. -/
noncomputable def CellularFaceWalks.toLoaded [Finite V] (E : CellularFaceWalks G)
    (hS : SimonLemmaS E) (hC8 : (SimpleGraph.cycleGraph 8).Free G) : LoadedEmbedding where
  n := Nat.card V
  m := Nat.card G.edgeSet
  chi := E.chi
  Face := E.Face
  instFintypeFace := inferInstance
  instDecidableEqFace := inferInstance
  faceDeg := E.deg
  chi_valid := E.chi_valid
  euler := E.euler
  handshaking := E.handshake
  face_even := hS.deg_even
  face_ge_six := hS.deg_ge_six
  no_octagons := deg_ne_eight_of_c8free hS hC8
  sixEdges := E.load
  six_balance := (six_balance_eq hS (deg_ne_eight_of_c8free hS hC8)).le

/-- **Lemma `lem:words` (runs and gaps).** Let the embedding satisfy the cited assertions of
Lemma S, let `G` have the twelve-vertex property, and let `f` be a face of degree `d ≥ 10` with
facial word `w`. Then (i) two cyclically consecutive six-edges have the same hexagonal face
across them, and `w` has runs at most `6`; (ii) `w` has gaps at least `2`; (iii) if `d = 10`,
`w` has runs at most `2`; (iv) if `G` contains no `θ(2,4,8)`, `w` has runs at most `1` when
`d = 10` and at most `3` when `d = 12`; (v) if `G` contains no `DB(6,6,2)`, `w` has no gap of
length exactly `2` (with (ii): gaps at least `3`). -/
theorem paper_words {E : CellularFaceWalks G} (hS : SimonLemmaS E)
    (h12 : TwelveVertexProperty G) (f : E.Face) (hf : 10 ≤ E.deg f) :
    ((∀ i, E.word f i = true → E.word f (cycNext (E.deg_pos f) i) = true →
        E.across ⟨f, i⟩ = E.across ⟨f, cycNext (E.deg_pos f) i⟩) ∧
      MaxRunLe (E.deg_pos f) 6 (E.word f)) ∧
    NoUnitGap (E.deg_pos f) (E.word f) ∧
    (E.deg f = 10 → MaxRunLe (E.deg_pos f) 2 (E.word f)) ∧
    (theta248Graph.Free G →
      (E.deg f = 10 → MaxRunLe (E.deg_pos f) 1 (E.word f)) ∧
      (E.deg f = 12 → MaxRunLe (E.deg_pos f) 3 (E.word f))) ∧
    (db662Graph.Free G → NoDoubleGap (E.deg_pos f) (E.word f)) := by
  refine ⟨⟨fun i h1 h2 => hS.across_eq_of_six_six i h1 h2, hS.maxRun_six hf⟩,
    hS.noUnitGap h12 hf, fun h10 => hS.maxRun_two_of_ten h12 h10, fun hθ => ⟨?_, ?_⟩,
    fun hDB => hS.noDoubleGap h12 hf hDB⟩
  · intro h10
    unfold MaxRunLe
    intro i
    by_contra hcon
    push Not at hcon
    exact hθ (hS.theta_of_run h12 (k := 2) (Or.inl rfl) (by omega) i
      (fun t ht => by simpa using hcon ⟨t, ht⟩))
  · intro h12'
    unfold MaxRunLe
    intro i
    by_contra hcon
    push Not at hcon
    exact hθ (hS.theta_of_run h12 (k := 4) (Or.inr rfl) (by omega) i
      (fun t ht => by simpa using hcon ⟨t, ht⟩))

/-- **Proposition `prop:core`, embedding level.** For a cellular embedding of `G` with the
cited properties of Lemma S, the twelve-vertex property and no `8`-cycle in `G`:
`16 m ≤ 21 (n - χ)`; if `G` has no `θ(2,4,8)`, `10 m ≤ 13 (n - χ)`; if `G` has neither
`θ(2,4,8)` nor `DB(6,6,2)`, `7 m ≤ 9 (n - χ)`. The proof feeds the loads of `paper_words`
(through `lem:loads` and `lem:loads3`) into the face-charge lemma `paper_face_charge`. -/
theorem core_bounds [Finite V] (E : CellularFaceWalks G) (hS : SimonLemmaS E)
    (h12 : TwelveVertexProperty G) (hC8 : (SimpleGraph.cycleGraph 8).Free G) :
    16 * (Nat.card G.edgeSet : ℤ) ≤ 21 * ((Nat.card V : ℤ) - E.chi) ∧
    (theta248Graph.Free G →
      10 * (Nat.card G.edgeSet : ℤ) ≤ 13 * ((Nat.card V : ℤ) - E.chi)) ∧
    (theta248Graph.Free G → db662Graph.Free G →
      7 * (Nat.card G.edgeSet : ℤ) ≤ 9 * ((Nat.card V : ℤ) - E.chi)) := by
  obtain ⟨c1, c2, c3⟩ := paper_face_charge (E.toLoaded hS hC8)
  refine ⟨c1 ?_ ?_, fun hθ => c2 ?_ ?_ ?_, fun hθ hDB => c3 ?_ ?_ ?_⟩
  · intro f hf
    have hf' : E.deg f = 10 := hf
    obtain ⟨-, hgap, h2, -, -⟩ := paper_words hS h12 f (by omega)
    exact load_le_four_of_eq_ten _ hf' hgap (h2 hf')
  · intro f hf
    have hf' : 12 ≤ E.deg f := hf
    obtain ⟨⟨-, h6⟩, hgap, -, -, -⟩ := paper_words hS h12 f (by omega)
    exact load_le_sub_four _ (by omega) hgap h6
  · intro f hf
    have hf' : E.deg f = 10 := hf
    obtain ⟨-, hgap, -, h4, -⟩ := paper_words hS h12 f (by omega)
    exact load_le_three_of_eq_ten _ hf' hgap ((h4 hθ).1 hf')
  · intro f hf
    have hf' : E.deg f = 12 := hf
    obtain ⟨-, hgap, -, h4, -⟩ := paper_words hS h12 f (by omega)
    exact load_le_six_of_eq_twelve _ hf' hgap ((h4 hθ).2 hf')
  · intro f hf
    have hf' : 14 ≤ E.deg f := hf
    obtain ⟨⟨-, h6⟩, hgap, -, -, -⟩ := paper_words hS h12 f (by omega)
    exact load_le_sub_four _ (by omega) hgap h6
  · intro f hf
    have hf' : E.deg f = 10 := hf
    obtain ⟨-, hgap, -, h4, h5⟩ := paper_words hS h12 f (by omega)
    exact load3_le_two_of_eq_ten _ hf' hgap (h5 hDB) ((h4 hθ).1 hf')
  · intro f hf
    have hf' : E.deg f = 12 := hf
    obtain ⟨-, hgap, -, h4, -⟩ := paper_words hS h12 f (by omega)
    exact load_le_six_of_eq_twelve _ hf' hgap ((h4 hθ).2 hf')
  · intro f hf
    have hf' : 14 ≤ E.deg f := hf
    obtain ⟨⟨-, h6⟩, hgap, -, -, h5⟩ := paper_words hS h12 f (by omega)
    exact load3_le_sub_six _ hf' hgap (h5 hDB) h6

end Main

end ConwayThrackle
