/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ConwayThrackle.HexDecBarrier
public import Mathlib.Combinatorics.SimpleGraph.Copy
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Data.Set.Card

import Mathlib.Tactic.Abel

/-!
# Shared vocabulary for the hardened statements of the Draft 1 paper

The following shared notions are defined in `ConwayThrackle.Defs` or developed here.

* graph predicates that are stated without decidability instances (`MinDegreeTwo`,
  `IsCycleGraph`, `TwelveVertexProperty`) and the two excluded graphs `θ(2,4,8)` and
  `DB(6,6,2)` of the paper, as explicit graphs on `Fin 13`;
* for `3 ≤ k`, the equivalence between the library's `HasSimpleCycle G k` and Mathlib's
  containment `cycleGraph k ⊑ G`;
* the cyclic-word condition "no gap of length exactly two" (`NoDoubleGap`), which together with
  `NoUnitGap` is the paper's "gaps at least 3";
* a combinatorial model of a cellular embedding by facial walks (`FaceSystem`,
  `CellularFaceWalks`), the facial word of a face (`FaceSystem.word`), and the five properties of
  such an embedding that the paper cites from Simon’s proofs of Lemmas 4–5, collected here as
  Lemma S (`SimonLemmaS`);
* an abstract predicate "thrackleable" (`ThrackleSetting`) and the three atomic external
  results that the paper cites and does not prove: Theorem P (`PammerTheoremP`), Theorem E(i)
  (`SimonNoFourCycle`) and Theorem E(ii),(iii) together with the cited assertions of Lemma S
  (`SimonEmbedding`).

No original proof step of the paper is placed inside these structures: each field is the
statement of one cited result, and every consequence is proved in the hardened modules.
-/

@[expose] public section

namespace ConwayThrackle

open Finset
open scoped SimpleGraph

/-! ### Excluded graphs -/

/-- The theta graph `θ(2,4,8)` (13 vertices, 14 edges). -/
abbrev theta248Graph : SimpleGraph (Fin 13) := graphOfEdgeList 13 theta248Edges

/-- The dumbbell `DB(6,6,2)` (13 vertices, 14 edges). -/
abbrev db662Graph : SimpleGraph (Fin 13) := graphOfEdgeList 13 db662Edges

theorem card_edges_theta248Graph : theta248Graph.edgeFinset.card = 14 := by decide

theorem card_edges_db662Graph : db662Graph.edgeFinset.card = 14 := by decide

/-! ### Simple cycles and `cycleGraph` -/

theorem cycNext_eq_add_one {n : ℕ} (s : Fin (n + 2)) :
    cycNext (by omega : 0 < n + 2) s = s + 1 := by
  ext
  simp [cycNext, Fin.val_add]

/-- The library's `HasSimpleCycle G k` is Mathlib's containment of the cycle graph `C_k`. -/
theorem hasSimpleCycle_iff_isContained {V : Type*} (G : SimpleGraph V) {k : ℕ} (hk : 3 ≤ k) :
    HasSimpleCycle G k ↔ SimpleGraph.cycleGraph k ⊑ G := by
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 2 := ⟨k - 2, by omega⟩
  constructor
  · rintro ⟨_, c, hinj, hadj⟩
    refine ⟨⟨⟨c, fun {a b} hab => ?_⟩, hinj⟩⟩
    rcases (SimpleGraph.cycleGraph_adj).mp hab with h | h
    · have hab' : a = b + 1 := by rw [← h]; abel
      have := hadj b
      rw [cycNext_eq_add_one] at this
      rw [hab']
      exact this.symm
    · have hab' : b = a + 1 := by rw [← h]; abel
      have := hadj a
      rw [cycNext_eq_add_one] at this
      rw [hab']
      exact this
  · rintro ⟨f⟩
    refine ⟨hk, f, f.injective, fun s => ?_⟩
    rw [cycNext_eq_add_one]
    apply f.toHom.map_adj
    rw [SimpleGraph.cycleGraph_adj]
    right
    abel

/-! ### Paths, cycles, and the three bicyclic shapes of `lem:bicyclic` -/

section Shapes

variable {V : Type*}

theorem GraphCycle.hasSimpleCycle {G : SimpleGraph V} {k : ℕ} (C : GraphCycle G k) :
    HasSimpleCycle G k :=
  ⟨C.three_le, C.vert, C.inj, C.adj⟩

end Shapes

/-! ### Facial walks of a cellular embedding -/

attribute [instance] FaceSystem.instFintypeFace FaceSystem.instDecidableEqFace

namespace FaceSystem

variable {V : Type*} (E : FaceSystem V)

/-- The load `h(f)`: the number of six-edges of `f`. -/
def load (f : E.Face) : ℕ := sixLoad (E.word f)

end FaceSystem

end ConwayThrackle
