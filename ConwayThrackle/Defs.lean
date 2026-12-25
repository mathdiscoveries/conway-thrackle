/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Module.Prod
public import Mathlib.Analysis.Convex.Segment
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
public import Mathlib.Combinatorics.SimpleGraph.Copy
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Rat.Defs
public import Mathlib.Data.Rat.Lemmas
public import Mathlib.Data.Set.Card
public import Mathlib.Data.Sym.Sym2
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Diagonal
public import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Shared specification definitions for `ConwayThrackle`

Verbatim mirror of the public definitions, structures, instances, and helper theorems of
`Challenge.lean`, declared with the exact same imports, `open`/namespace scopes, and
declaration order so every transitive constant and auxiliary proof elaborates to the exact
same kernel term in `Challenge` and `Solution`.
-/

@[expose] public section

namespace ConwayThrackle

open Finset

/-! ### Pairs of edges -/

section SimpleGraphCrossings

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Unordered pairs of distinct edges of `G` incident to a given vertex `v`. -/
def vertexEdgePairs (v : V) : Finset (Finset (Sym2 V)) :=
  (G.incidenceFinset v).powersetCard 2

/-- All unordered pairs of distinct edges of `G`. -/
def edgePairs : Finset (Finset (Sym2 V)) :=
  G.edgeFinset.powersetCard 2

/-- Unordered pairs of distinct edges of `G` that share an endpoint. -/
def adjacentEdgePairs : Finset (Finset (Sym2 V)) :=
  Finset.univ.biUnion (vertexEdgePairs G)

/-- Unordered pairs of vertex-disjoint edges of `G`. -/
def disjointEdgePairs : Finset (Finset (Sym2 V)) :=
  edgePairs G \ adjacentEdgePairs G

end SimpleGraphCrossings

/-! ### Face data of a cellular embedding -/

/-- Combinatorial/numerical face-degree relaxation of a cellular embedding of an $n$-vertex,
$m$-edge graph with Euler characteristic $\chi \in \{1, 2\}$, recording only the scalar counts
`n`, `m`, `chi`, a finite type `Face`, and face degrees `faceDeg` (even, $\ge 6$) obeying the
handshaking and Euler-characteristic identities (not a topological graph embedding). -/
structure CellularEmbedding where
  n : ℕ
  m : ℕ
  chi : ℕ
  Face : Type
  instFintypeFace : Fintype Face
  instDecidableEqFace : DecidableEq Face
  faceDeg : Face → ℕ
  chi_valid : chi = 1 ∨ chi = 2
  euler : n + @Fintype.card Face instFintypeFace = m + chi
  handshaking : ∑ f : Face, faceDeg f = 2 * m
  face_even : ∀ f : Face, Even (faceDeg f)
  face_ge_six : ∀ f : Face, 6 ≤ faceDeg f

/-! ### Scoppetto's matrices over `ZMod 2` -/

open Matrix

section ScoppettoUniversalF2

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Subtype of unordered vertex-disjoint edge pairs of `G`, indexing the crossing rows of $B_c$. -/
abbrev DisjointEdgePairSubtype : Type _ :=
  {P : Finset (Sym2 V) // P ∈ disjointEdgePairs G}

/-- Vertex-edge incidence matrix $B_v \in \mathbb{F}_2^{V \times E(G)}$. -/
def scoppettoBv : Matrix V G.edgeSet (ZMod 2) :=
  Matrix.of fun v e => if v ∈ (e : Sym2 V) then 1 else 0

/-- Disjoint-edge-pair incidence matrix $B_c \in \mathbb{F}_2^{X(G) \times E(G)}$, with row
$\mathbf{1}_e + \mathbf{1}_f$ for each unordered vertex-disjoint edge pair $\{e, f\}$. -/
def scoppettoBc : Matrix (DisjointEdgePairSubtype G) G.edgeSet (ZMod 2) :=
  Matrix.of fun P e => if (e : Sym2 V) ∈ P.1 then 1 else 0

/-- Scoppetto's stacked incidence matrix $B = \binom{B_v}{B_c} \in
\mathbb{F}_2^{(V \oplus X(G)) \times E(G)}$. -/
def scoppettoB : Matrix (V ⊕ DisjointEdgePairSubtype G) G.edgeSet (ZMod 2) :=
  Matrix.of fun r e =>
    match r with
    | Sum.inl v => scoppettoBv G v e
    | Sum.inr P => scoppettoBc G P e

/-- All-ones matrix $J_m \in \mathbb{F}_2^{E(G) \times E(G)}$. -/
def scoppettoJ : Matrix G.edgeSet G.edgeSet (ZMod 2) :=
  Matrix.of fun _ _ => 1

/-- Sum of endpoint degrees $d(u) + d(v)$ of an edge $e = s(u, v) \in E(G)$, defined canonically
without choosing endpoint order. -/
def edgeDegSum (e : G.edgeSet) : ℕ :=
  ∑ v ∈ (e : Sym2 V).toFinset, G.degree v

/-- Diagonal degree-parity matrix $D_G \in \mathbb{F}_2^{E(G) \times E(G)}$ with diagonal entry
$(D_G)_{ee} = m + 1 - (d(u) + d(v))$ in `ZMod 2`. -/
def scoppettoD : Matrix G.edgeSet G.edgeSet (ZMod 2) :=
  Matrix.diagonal fun e => (G.edgeFinset.card : ZMod 2) + 1 - (edgeDegSum G e : ZMod 2)

end ScoppettoUniversalF2

/-! ### Cyclic words -/

/-- Cyclic successor on `Fin d` (`d > 0`). -/
def cycNext {d : ℕ} (hd : 0 < d) (i : Fin d) : Fin d :=
  ⟨(i.val + 1) % d, Nat.mod_lt _ hd⟩

/-- Cyclic predecessor on `Fin d` (`d > 0`). -/
def cycPrev {d : ℕ} (hd : 0 < d) (i : Fin d) : Fin d :=
  ⟨(i.val + d - 1) % d, Nat.mod_lt _ hd⟩

/-- Cyclic forward shift by `k` steps on `Fin d` (`d > 0`). -/
def cycShift {d : ℕ} (hd : 0 < d) (i : Fin d) (k : ℕ) : Fin d :=
  ⟨(i.val + k) % d, Nat.mod_lt _ hd⟩

/-- Number of $6$-edges (`true` entries) along a cyclic facial walk `isSix : Fin d → Bool`. -/
def sixLoad {d : ℕ} (isSix : Fin d → Bool) : ℕ :=
  (Finset.univ.filter fun i : Fin d => isSix i = true).card

/-- Every gap of `false`s between `true`s has length $\ge 2$ (no isolated `true - false - true`). -/
def NoUnitGap {d : ℕ} (hd : 0 < d) (isSix : Fin d → Bool) : Prop :=
  ∀ k : Fin d, ¬(isSix (cycPrev hd k) = true ∧ isSix k = false ∧ isSix (cycNext hd k) = true)

/-- Every contiguous run of `true`s has length $\le R$ (no $R + 1$ consecutive `true`s). -/
def MaxRunLe {d : ℕ} (hd : 0 < d) (R : ℕ) (isSix : Fin d → Bool) : Prop :=
  ∀ i : Fin d, ∃ t : Fin (R + 1), isSix (cycShift hd i t.val) = false

/-- No gap of length exactly two: no `i` with `w (i - 1) = 1`, `w i = w (i + 1) = 0` and
`w (i + 2) = 1`. Together with `NoUnitGap` this is the paper's "gaps at least 3". -/
def NoDoubleGap {d : ℕ} (hd : 0 < d) (isSix : Fin d → Bool) : Prop :=
  ∀ k : Fin d, ¬(isSix (cycPrev hd k) = true ∧ isSix k = false ∧
    isSix (cycNext hd k) = false ∧ isSix (cycNext hd (cycNext hd k)) = true)

/-! ### Loaded face data -/

/-- Face data of a cellular embedding in which no face has degree `8`, together with, for every
face, the number `sixEdges f` of boundary incidences of `f` that have a face of degree `6` on
their other side. The only constraint linking the two is `six_balance`: the hexagonal faces have
at most as many boundary incidences in total as the faces of degree at least `10` have six-edges.
-/
structure LoadedEmbedding extends CellularEmbedding where
  no_octagons : ∀ f, faceDeg f ≠ 8
  sixEdges : Face → ℕ
  six_balance :
    ∑ f with faceDeg f = 6, 6 ≤ ∑ f with 10 ≤ faceDeg f, sixEdges f

/-! ### The disjoint-edge graph -/

open Module

section RankExact

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The number `p` of Proposition `prop:rank`: the edges `uv` with `d(u) + d(v) ≡ m (mod 2)`. -/
def sameParityCount : ℕ :=
  (Finset.univ.filter fun e : G.edgeSet => edgeDegSum G e % 2 = G.edgeFinset.card % 2).card

/-- The graph `\overline L(G)` of Proposition `prop:rank`: its vertices are the edges of `G`, and
two edges are adjacent when they are distinct and share no vertex. -/
def disjointEdgeGraph : SimpleGraph G.edgeSet where
  Adj e f := e ≠ f ∧ ∀ v : V, ¬ (v ∈ (e : Sym2 V) ∧ v ∈ (f : Sym2 V))
  symm := ⟨fun _ _ h => ⟨h.1.symm, fun v hv => h.2 v ⟨hv.2, hv.1⟩⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance instDecidableRelDisjointEdgeGraph : DecidableRel (disjointEdgeGraph G).Adj :=
  fun e f => inferInstanceAs
    (Decidable (e ≠ f ∧ ∀ v : V, ¬ (v ∈ (e : Sym2 V) ∧ v ∈ (f : Sym2 V))))

/-- The matrix `[B_v χ_1 ⋯ B_v χ_c]`: the column of a component `K` of `\overline L(G)` is
`B_v χ_K`, so its entry at `(v, K)` is `∑_{e ∈ K} (B_v)_{v e}`. -/
def componentIncidence : Matrix V (disjointEdgeGraph G).ConnectedComponent (ZMod 2) :=
  Matrix.of fun v K => ∑ e ∈ Finset.univ.filter (fun e => e ∈ K.supp), scoppettoBv G v e

end RankExact

/-! ### Graph predicates and the excluded graphs -/

open scoped SimpleGraph

section GraphPredicates

variable {V : Type*}

/-- Minimum degree at least two: every vertex has two distinct neighbours. -/
def MinDegreeTwo (G : SimpleGraph V) : Prop :=
  ∀ v, ∃ a b, a ≠ b ∧ G.Adj v a ∧ G.Adj v b

/-- `G` is a cycle: it is connected and every vertex has exactly two neighbours. For a finite
graph this is the same as being isomorphic to a cycle graph `C_k` with `k ≥ 3`. -/
def IsCycleGraph (G : SimpleGraph V) : Prop :=
  G.Connected ∧ ∀ v, (G.neighborSet v).ncard = 2

/-- The twelve-vertex property in the form in which the proofs use it: every subgraph of `G`
with at most `12` vertices (a vertex set `S` and a set `A` of edges of `G` with both ends in `S`)
has at most as many edges as vertices. For a connected subgraph this says it has at most one
cycle. -/
def TwelveVertexProperty (G : SimpleGraph V) : Prop :=
  ∀ (S : Finset V) (A : Finset (Sym2 V)), S.card ≤ 12 → (∀ e ∈ A, e ∈ G.edgeSet) →
    (∀ e ∈ A, ∀ v ∈ e, v ∈ S) → A.card ≤ S.card

end GraphPredicates

/-! ### Paths, cycles and the shapes of `lem_bicyclic` -/

section Shapes

variable {V : Type*}

/-- A path with `l` edges in `G`: `l + 1` distinct vertices, consecutive ones adjacent. -/
structure GraphPath (G : SimpleGraph V) (l : ℕ) where
  vert : Fin (l + 1) → V
  inj : Function.Injective vert
  adj : ∀ i : Fin l, G.Adj (vert i.castSucc) (vert i.succ)

/-- A cycle with `k ≥ 3` edges in `G`: `k` distinct vertices, cyclically consecutive ones
adjacent. -/
structure GraphCycle (G : SimpleGraph V) (k : ℕ) where
  three_le : 3 ≤ k
  vert : Fin k → V
  inj : Function.Injective vert
  adj : ∀ i, G.Adj (vert i) (vert (cycNext (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) three_le) i))

/-- A theta graph in `G` with all vertices in `S`: two distinct vertices joined by three
internally disjoint paths with `a`, `b`, `c ≥ 1` edges, at most one of which is a single
edge. -/
def HasThetaIn (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∃ (a b c : ℕ) (P : GraphPath G a) (Q : GraphPath G b) (R : GraphPath G c),
    1 ≤ a ∧ 1 ≤ b ∧ 1 ≤ c ∧ (2 ≤ a ∨ 2 ≤ b) ∧ (2 ≤ a ∨ 2 ≤ c) ∧ (2 ≤ b ∨ 2 ≤ c) ∧
    P.vert 0 = Q.vert 0 ∧ P.vert 0 = R.vert 0 ∧
    P.vert (Fin.last a) = Q.vert (Fin.last b) ∧ P.vert (Fin.last a) = R.vert (Fin.last c) ∧
    (∀ i j, P.vert i = Q.vert j → (i = 0 ∧ j = 0) ∨ (i = Fin.last a ∧ j = Fin.last b)) ∧
    (∀ i j, P.vert i = R.vert j → (i = 0 ∧ j = 0) ∨ (i = Fin.last a ∧ j = Fin.last c)) ∧
    (∀ i j, Q.vert i = R.vert j → (i = 0 ∧ j = 0) ∨ (i = Fin.last b ∧ j = Fin.last c)) ∧
    (∀ i, P.vert i ∈ S) ∧ (∀ i, Q.vert i ∈ S) ∧ (∀ i, R.vert i ∈ S)

/-- Two cycles of `G` with exactly one common vertex, all vertices in `S`. -/
def HasEightIn (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∃ (k₁ k₂ : ℕ) (C₁ : GraphCycle G k₁) (C₂ : GraphCycle G k₂) (i₀ : Fin k₁) (j₀ : Fin k₂),
    C₁.vert i₀ = C₂.vert j₀ ∧ (∀ i j, C₁.vert i = C₂.vert j → i = i₀ ∧ j = j₀) ∧
    (∀ i, C₁.vert i ∈ S) ∧ (∀ j, C₂.vert j ∈ S)

/-- Two vertex-disjoint cycles of `G` joined by a path with `l ≥ 1` edges whose inner vertices
lie on neither cycle, all vertices in `S`. -/
def HasDumbbellIn (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∃ (k₁ k₂ l : ℕ) (C₁ : GraphCycle G k₁) (C₂ : GraphCycle G k₂) (P : GraphPath G l),
    1 ≤ l ∧ (∀ i j, C₁.vert i ≠ C₂.vert j) ∧
    P.vert 0 ∈ Set.range C₁.vert ∧ P.vert (Fin.last l) ∈ Set.range C₂.vert ∧
    (∀ t : Fin (l + 1), 0 < t.val → t.val < l →
      P.vert t ∉ Set.range C₁.vert ∧ P.vert t ∉ Set.range C₂.vert) ∧
    (∀ i, C₁.vert i ∈ S) ∧ (∀ j, C₂.vert j ∈ S) ∧ (∀ t, P.vert t ∈ S)

/-- One of the three shapes of `lem:bicyclic` occurs in `G` with all vertices in `S`. -/
def BicyclicWitness (G : SimpleGraph V) (S : Finset V) : Prop :=
  HasThetaIn G S ∨ HasEightIn G S ∨ HasDumbbellIn G S

end Shapes

/-- Edge list of the theta graph `θ(2,4,8)`: the vertices `0` and `1` joined by the internally
disjoint paths `0-2-1`, `0-3-4-5-1` and `0-6-7-8-9-10-11-12-1`. -/
def theta248Edges : List (ℕ × ℕ) :=
  [(0, 2), (2, 1), (0, 3), (3, 4), (4, 5), (5, 1), (0, 6), (6, 7), (7, 8), (8, 9), (9, 10),
    (10, 11), (11, 12), (12, 1)]

/-- Edge list of the dumbbell `DB(6,6,2)`: the `6`-cycles `0-1-2-3-4-5-0` and
`6-7-8-9-10-11-6` joined by the path `0-12-6`. -/
def db662Edges : List (ℕ × ℕ) :=
  [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 0), (6, 7), (7, 8), (8, 9), (9, 10), (10, 11),
    (11, 6), (0, 12), (12, 6)]

/-- The theta graph `θ(2,4,8)` on `Fin 13`: the vertices `0` and `1` joined by the internally
disjoint paths `0-2-1`, `0-3-4-5-1` and `0-6-7-8-9-10-11-12-1`. -/
def theta248 : SimpleGraph (Fin 13) :=
  SimpleGraph.fromRel fun u v => (u.val, v.val) ∈ theta248Edges

/-- The dumbbell `DB(6,6,2)` on `Fin 13`: the `6`-cycles `0-1-2-3-4-5-0` and
`6-7-8-9-10-11-6` joined by the path `0-12-6`. -/
def dumbbell662 : SimpleGraph (Fin 13) :=
  SimpleGraph.fromRel fun u v => (u.val, v.val) ∈ db662Edges

/-! ### Facial walks and the cited assertions of Lemma S -/

/-- Raw facial-walk data on a vertex type `V`: a finite type of faces, the degree of each face,
its closed boundary walk `walk f : Fin (deg f) → V` (the walk `v_0 e_1 v_1 ⋯ e_d v_0`, read
cyclically), and the map `opp` sending each position (a side of an edge) to the other side of
the same edge. Position `i` of `f` is the side of the edge `e_i = v_{i-1} v_i` traversed by the
walk. -/
structure FaceSystem (V : Type*) where
  Face : Type
  instFintypeFace : Fintype Face
  instDecidableEqFace : DecidableEq Face
  deg : Face → ℕ
  deg_pos : ∀ f, 0 < deg f
  walk : (f : Face) → Fin (deg f) → V
  opp : (Σ f : Face, Fin (deg f)) → (Σ f : Face, Fin (deg f))

namespace FaceSystem

variable {V : Type*} (E : FaceSystem V)

/-- Positions of the faces: a face together with an index into its boundary walk. -/
abbrev Pos : Type := Σ f : E.Face, Fin (E.deg f)

/-- The edge `v_{i-1} v_i` whose side is the position `p = (f, i)`. -/
def sideEdge (p : E.Pos) : Sym2 V :=
  s(E.walk p.1 (cycPrev (E.deg_pos p.1) p.2), E.walk p.1 p.2)

/-- The face on the other side of the edge at position `p`. -/
def across (p : E.Pos) : E.Face := (E.opp p).1

/-- The facial word of a face: position `i` is `true` (a six-edge) when the face on the other
side of its edge is hexagonal. -/
def word (f : E.Face) : Fin (E.deg f) → Bool :=
  fun i => decide (E.deg (E.across ⟨f, i⟩) = 6)

end FaceSystem

/-- Combinatorial facial-walk relaxation of a surface embedding of `G` with `chi ∈ {1, 2}`:
every boundary step is an edge of `G`, `opp` is a fixed-point-free involution pairing the two
sides of each edge, the two sides of an edge are the only positions carrying it, every edge
occurs, and Euler's formula `n + f = m + chi` holds. This structure does not enforce a genuine
topological cellular embedding (for example, `emptyWalks` inhabits it on one vertex with zero
edges and zero faces); the discharging bounds proved from it are valid under these weaker
combinatorial conditions. -/
structure CellularFaceWalks {V : Type*} (G : SimpleGraph V) extends FaceSystem V where
  chi : ℕ
  chi_valid : chi = 1 ∨ chi = 2
  sideEdge_mem : ∀ p : toFaceSystem.Pos, toFaceSystem.sideEdge p ∈ G.edgeSet
  opp_opp : ∀ p, opp (opp p) = p
  opp_ne : ∀ p, opp p ≠ p
  sideEdge_opp : ∀ p, toFaceSystem.sideEdge (opp p) = toFaceSystem.sideEdge p
  two_sides : ∀ p q, toFaceSystem.sideEdge p = toFaceSystem.sideEdge q → q = p ∨ q = opp p
  covers : ∀ e ∈ G.edgeSet, ∃ p, toFaceSystem.sideEdge p = e
  euler : Nat.card V + Fintype.card Face = Nat.card G.edgeSet + chi

/-- The five assertions of Lemma S of the paper that are cited from Simon
(arXiv:2610.31589v2, proof of Lemma 4 and Lemma 5): every face has even degree at least `6`,
the facial walk of every face of degree at most `12` is a simple cycle, no facial walk
traverses an edge and immediately returns along it, and distinct hexagonal faces have
vertex-disjoint boundaries. (These combinatorial facial-walk axioms sit on top of the
combinatorial relaxation `CellularFaceWalks`, without formalizing topological cellularity; the
last assertion of Lemma S, which is the paper's own, is proved in `ConwayThrackle.FacialWords`.) -/
structure SimonLemmaS {V : Type*} {G : SimpleGraph V} (E : CellularFaceWalks G) : Prop where
  deg_even : ∀ f, Even (E.deg f)
  deg_ge_six : ∀ f, 6 ≤ E.deg f
  short_simple : ∀ f, E.deg f ≤ 12 → Function.Injective (E.walk f)
  no_return : ∀ f i, E.walk f (cycPrev (E.deg_pos f) i) ≠ E.walk f (cycNext (E.deg_pos f) i)
  hex_disjoint : ∀ f g, E.deg f = 6 → E.deg g = 6 → f ≠ g → ∀ i j, E.walk f i ≠ E.walk g j

/-! ### Thrackleability and the cited results -/

/-- An abstract predicate "has a thrackle drawing" on graphs. The only structural property
recorded is the one the paper states in Section 2: deleting vertices and edges from a thrackle
leaves a thrackle, so a graph contained in a thrackleable graph is thrackleable. -/
structure ThrackleSetting where
  Thrackleable : {V : Type} → SimpleGraph V → Prop
  of_isContained : ∀ {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W},
    H ⊑ G → Thrackleable G → Thrackleable H

/-- **Theorem P** (Pammer, Master's thesis, Observation 5.16, as stated by Simon,
arXiv:2610.31589v2, Theorem P; computer-assisted, cited and not reproved): any thrackle on at
most `12` vertices has at most as many edges as vertices. -/
structure PammerTheoremP (T : ThrackleSetting) : Prop where
  edges_le_vertices : ∀ {V : Type} [Finite V] (G : SimpleGraph V), T.Thrackleable G →
    Nat.card V ≤ 12 → Nat.card G.edgeSet ≤ Nat.card V

/-- **Theorem E(i)** (Simon, arXiv:2610.31589v2, Theorem 2(i), from Lovász–Pach–Szegedy): a
thrackleable graph contains no `4`-cycle. -/
structure SimonNoFourCycle (T : ThrackleSetting) : Prop where
  no_c4 : ∀ {V : Type} (G : SimpleGraph V), T.Thrackleable G →
    (SimpleGraph.cycleGraph 4).Free G

/-- **Theorem E(ii),(iii) with Lemma S** (Simon, arXiv:2610.31589v2, Theorem 2(ii),(iii), from
Lovász–Pach–Szegedy and Cairns–Nikolayevsky, and the proof of Lemma 4 and Lemma 5): a connected
thrackleable graph of minimum degree at least `2` that is not a cycle has an embedding in the
sphere if it is bipartite and a parity embedding in the projective plane otherwise; this
embedding is cellular and has the cited properties of Lemma S. -/
structure SimonEmbedding (T : ThrackleSetting) : Prop where
  embedding : ∀ {V : Type} [Finite V] (G : SimpleGraph V), T.Thrackleable G → G.Connected →
    MinDegreeTwo G → ¬ IsCycleGraph G →
    ∃ E : CellularFaceWalks G, (G.IsBipartite → E.chi = 2) ∧ (¬ G.IsBipartite → E.chi = 1) ∧
      SimonLemmaS E

/-! ### The brick wall `W_r` and the family `G₂₁(r)` -/

namespace G21Fam

/-- `(x, y)` is a point of the brick wall `W_r`. -/
def WallPt (r x y : ℕ) : Prop :=
  x ≤ 6 * r + 1 ∧ y ≤ 2 * r ∧ ¬(x = 6 * r + 1 ∧ y = 0) ∧ ¬(x = 0 ∧ y = 2 * r)

instance instDecidableWallPt (r x y : ℕ) : Decidable (WallPt r x y) :=
  inferInstanceAs (Decidable (x ≤ 6 * r + 1 ∧ y ≤ 2 * r ∧ ¬(x = 6 * r + 1 ∧ y = 0) ∧
    ¬(x = 0 ∧ y = 2 * r)))

/-- The index of the attachment vertex of the point `(x, y)` in the direction `d` (`0` right,
`2` up, `4` left) when the point is marked, and `0` otherwise. -/
def port (bl : ℕ → ℕ → Bool) (x y d : ℕ) : ℕ := if bl x y = true then d else 0

/-- Vertices of the blow-up `blowWall r bl`: triples `(x, y, k)` with `(x, y)` a point of `W_r`
and `k < 6`, where `k = 0` unless `(x, y)` is marked. -/
abbrev BWVert (r : ℕ) (bl : ℕ → ℕ → Bool) : Type :=
  {v : Fin (6 * r + 2) × Fin (2 * r + 1) × Fin 6 //
    WallPt r v.1.val v.2.1.val ∧ (v.2.2.val = 0 ∨ bl v.1.val v.2.1.val = true)}

section Accessors

variable {r : ℕ} {bl : ℕ → ℕ → Bool}

/-- The `x`-coordinate of the point of a vertex. -/
def vx (v : BWVert r bl) : ℕ := v.1.1.val

/-- The `y`-coordinate of the point of a vertex. -/
def vy (v : BWVert r bl) : ℕ := v.1.2.1.val

/-- Index of a vertex on the hexagon of its point (`0` for an unmarked point). -/
def vk (v : BWVert r bl) : ℕ := v.1.2.2.val

end Accessors

/-- Adjacency of `blowWall r bl` on coordinates `(x, y, k)` and `(x', y', k')`: an edge of a
hexagon, a horizontal edge of `W_r` (attached at `q_0` on the left end and `q_4` on the right
end of a marked point), or a vertical edge of `W_r` from a white point (attached at `q_2`) up to
a black point. -/
def BWAdj (bl : ℕ → ℕ → Bool) (x y k x' y' k' : ℕ) : Prop :=
  (x' = x ∧ y' = y ∧ bl x y = true ∧ ((k + 1) % 6 = k' ∨ (k' + 1) % 6 = k)) ∨
  (x' = x + 1 ∧ y' = y ∧ k = port bl x y 0 ∧ k' = port bl x' y' 4) ∨
  (x = x' + 1 ∧ y = y' ∧ k' = port bl x' y' 0 ∧ k = port bl x y 4) ∨
  (x' = x ∧ y' = y + 1 ∧ (x + y) % 2 = 0 ∧ k = port bl x y 2 ∧ k' = 0) ∨
  (x = x' ∧ y = y' + 1 ∧ (x' + y') % 2 = 0 ∧ k' = port bl x' y' 2 ∧ k = 0)

instance instDecidableBWAdj (bl : ℕ → ℕ → Bool) (x y k x' y' k' : ℕ) :
    Decidable (BWAdj bl x y k x' y' k') :=
  inferInstanceAs (Decidable (
    (x' = x ∧ y' = y ∧ bl x y = true ∧ ((k + 1) % 6 = k' ∨ (k' + 1) % 6 = k)) ∨
    (x' = x + 1 ∧ y' = y ∧ k = port bl x y 0 ∧ k' = port bl x' y' 4) ∨
    (x = x' + 1 ∧ y = y' ∧ k' = port bl x' y' 0 ∧ k = port bl x y 4) ∨
    (x' = x ∧ y' = y + 1 ∧ (x + y) % 2 = 0 ∧ k = port bl x y 2 ∧ k' = 0) ∨
    (x = x' ∧ y = y' + 1 ∧ (x' + y') % 2 = 0 ∧ k' = port bl x' y' 2 ∧ k = 0)))

theorem BWAdj.symm' {bl : ℕ → ℕ → Bool} {x y k x' y' k' : ℕ} (h : BWAdj bl x y k x' y' k') :
    BWAdj bl x' y' k' x y k :=
  Or.elim h
    (fun h1 => Or.inl ⟨h1.1.symm, h1.2.1.symm,
      Eq.subst (motive := fun n : ℕ => bl x' n = true) h1.2.1.symm
        (Eq.subst (motive := fun n : ℕ => bl n y = true) h1.1.symm h1.2.2.1),
      h1.2.2.2.symm⟩)
    (fun h2345 => Or.elim h2345
      (fun h2 => Or.inr (Or.inr (Or.inl h2)))
      (fun h345 => Or.elim h345
        (fun h3 => Or.inr (Or.inl h3))
        (fun h45 => Or.elim h45
          (fun h4 => Or.inr (Or.inr (Or.inr (Or.inr h4))))
          (fun h5 => Or.inr (Or.inr (Or.inr (Or.inl h5)))))))

theorem BWAdj.irrefl' {bl : ℕ → ℕ → Bool} {x y k : ℕ} (h : BWAdj bl x y k x y k) : False :=
  Or.elim h
    (fun h1 =>
      let step : (k + 1) % 6 = k → False := fun hk =>
        Or.elim (Nat.lt_or_ge (k + 1) 6)
          (fun hlt => Nat.add_one_ne_self k ((Nat.mod_eq_of_lt hlt).symm.trans hk))
          (fun hge => Or.elim (Nat.eq_or_lt_of_le hge)
            (fun heq =>
              Nat.ne_of_gt (Nat.succ_lt_succ (Nat.zero_lt_succ 4))
                (heq.trans (congrArg (fun n : ℕ => n + 1)
                  (hk.symm.trans ((congrArg (fun n : ℕ => n % 6) heq.symm).trans (Nat.mod_self 6))))))
            (fun hgt =>
              Nat.not_lt_of_ge (Nat.le_of_lt_add_one hgt)
                (Eq.subst (motive := fun n : ℕ => n < 6) hk
                  (Nat.mod_lt (k + 1) (Nat.zero_lt_succ 5)))))
      Or.elim h1.2.2.2 step step)
    (fun h2345 => Or.elim h2345
      (fun h2 => Nat.add_one_ne_self x h2.1.symm)
      (fun h345 => Or.elim h345
        (fun h3 => Nat.add_one_ne_self x h3.1.symm)
        (fun h45 => Or.elim h45
          (fun h4 => Nat.add_one_ne_self y h4.2.1.symm)
          (fun h5 => Nat.add_one_ne_self y h5.2.1.symm))))

/-- The blow-up of the brick wall `W_r` at the points marked by `bl`. -/
def blowWall (r : ℕ) (bl : ℕ → ℕ → Bool) : SimpleGraph (BWVert r bl) where
  Adj u v := BWAdj bl (vx u) (vy u) (vk u) (vx v) (vy v) (vk v)
  symm := ⟨fun _ _ h => BWAdj.symm' h⟩
  loopless := ⟨fun _ h => BWAdj.irrefl' h⟩

instance instDecidableRelBlowWall (r : ℕ) (bl : ℕ → ℕ → Bool) :
    DecidableRel (blowWall r bl).Adj :=
  fun u v => inferInstanceAs (Decidable (BWAdj bl (vx u) (vy u) (vk u) (vx v) (vy v) (vk v)))

/-- The marking of `G₂₁(r)`: the white points `(x, y)` with `x + 3y ≢ 0 (mod 6)`. -/
def blown21 (x y : ℕ) : Bool := decide ((x + y) % 2 = 0 ∧ (x + 3 * y) % 6 ≠ 0)

/-- The brick wall `W_r` (paper, Section 2): the blow-up at no point. -/
abbrev _root_.ConwayThrackle.brickWall (r : ℕ) : SimpleGraph (BWVert r (fun _ _ => false)) :=
  blowWall r (fun _ _ => false)

/-- Vertex type of `G₂₁(r)`. -/
abbrev _root_.ConwayThrackle.G21Vert (r : ℕ) : Type := BWVert r blown21

/-- The graph `G₂₁(r)` of the paper (Section 2): `W_r` with every white point `(x, y)` with
`x + 3y ≢ 0 (mod 6)` blown up to a hexagon. -/
abbrev _root_.ConwayThrackle.G21 (r : ℕ) : SimpleGraph (G21Vert r) := blowWall r blown21

/-- The point `(x, y)` is one of the six points `(x0 + i, y0 + j)`, `i ≤ 2`, `j ≤ 1`, of the
brick with lower left corner `(x0, y0)`. -/
def InBrick (x0 y0 x y : ℕ) : Prop := x0 ≤ x ∧ x ≤ x0 + 2 ∧ y0 ≤ y ∧ y ≤ y0 + 1

end G21Fam

/-! ### The family `G₁₃(r)` -/

/-- Vertices of `G₁₃(r)`. The hexagon vertex `hx i j t` is `q_t(i, j)` (`i, j < r`, `t < 6`);
`la i j 0` and `la i j 1` (`i < r - 1`) are the inner vertices of the path of length `3` from
`q₀(i, j)` to `q₃(i + 1, j)`, `la i j 0` next to `q₀(i, j)`; `lc i j` (`j < r - 1`) is the inner
vertex of the path of length `2` from `q₁(i, j)` to `q₄(i, j + 1)`; and `ld i j` (`i, j < r - 1`)
is the inner vertex of the path of length `2` from `q₂(i + 1, j)` to `q₅(i, j + 1)`. -/
inductive G13Vert (r : ℕ) : Type
  | hx (i j : Fin r) (t : Fin 6)
  | la (i : Fin (r - 1)) (j : Fin r) (e : Fin 2)
  | lc (i : Fin r) (j : Fin (r - 1))
  | ld (i j : Fin (r - 1))

/-- `G13Vert r` as a sum of products of finite types. -/
def G13Vert.equivSum (r : ℕ) : G13Vert r ≃
    (Fin r × Fin r × Fin 6) ⊕ (Fin (r - 1) × Fin r × Fin 2) ⊕ (Fin r × Fin (r - 1)) ⊕
      (Fin (r - 1) × Fin (r - 1)) where
  toFun v := match v with
    | .hx i j t => Sum.inl (i, j, t)
    | .la i j e => Sum.inr (Sum.inl (i, j, e))
    | .lc i j => Sum.inr (Sum.inr (Sum.inl (i, j)))
    | .ld i j => Sum.inr (Sum.inr (Sum.inr (i, j)))
  invFun z := match z with
    | Sum.inl (i, j, t) => .hx i j t
    | Sum.inr (Sum.inl (i, j, e)) => .la i j e
    | Sum.inr (Sum.inr (Sum.inl (i, j))) => .lc i j
    | Sum.inr (Sum.inr (Sum.inr (i, j))) => .ld i j
  left_inv v := match v with
    | .hx _ _ _ => rfl
    | .la _ _ _ => rfl
    | .lc _ _ => rfl
    | .ld _ _ => rfl
  right_inv z := match z with
    | Sum.inl (_, _, _) => rfl
    | Sum.inr (Sum.inl (_, _, _)) => rfl
    | Sum.inr (Sum.inr (Sum.inl (_, _))) => rfl
    | Sum.inr (Sum.inr (Sum.inr (_, _))) => rfl

/-- Decidable equality on `G13Vert r`, transported along `G13Vert.equivSum`. It is declared
explicitly rather than derived, so that every module declaring it builds the same term. -/
instance instDecidableEqG13Vert (r : ℕ) : DecidableEq (G13Vert r) :=
  (G13Vert.equivSum r).decidableEq

instance instFintypeG13Vert (r : ℕ) : Fintype (G13Vert r) :=
  Fintype.ofEquiv _ (G13Vert.equivSum r).symm

namespace G13Fam

variable {r : ℕ}

/-- Executable adjacency of `G₁₃(r)`, stated through the values of the indices. -/
def adjB (r : ℕ) : G13Vert r → G13Vert r → Bool
  | .hx i j t, .hx i' j' t' => decide (i.val = i'.val ∧ j.val = j'.val ∧
      ((t.val + 1) % 6 = t'.val ∨ (t'.val + 1) % 6 = t.val))
  | .hx i j t, .la i' j' e' => decide (j.val = j'.val ∧
      ((e'.val = 0 ∧ t.val = 0 ∧ i.val = i'.val) ∨ (e'.val = 1 ∧ t.val = 3 ∧ i.val = i'.val + 1)))
  | .hx i j t, .lc i' j' => decide (i.val = i'.val ∧
      ((t.val = 1 ∧ j.val = j'.val) ∨ (t.val = 4 ∧ j.val = j'.val + 1)))
  | .hx i j t, .ld i' j' => decide ((t.val = 2 ∧ i.val = i'.val + 1 ∧ j.val = j'.val) ∨
      (t.val = 5 ∧ i.val = i'.val ∧ j.val = j'.val + 1))
  | .la i j e, .hx i' j' t' => decide (j'.val = j.val ∧
      ((e.val = 0 ∧ t'.val = 0 ∧ i'.val = i.val) ∨ (e.val = 1 ∧ t'.val = 3 ∧ i'.val = i.val + 1)))
  | .la i j e, .la i' j' e' => decide (i.val = i'.val ∧ j.val = j'.val ∧ e.val ≠ e'.val)
  | .la _ _ _, .lc _ _ => false
  | .la _ _ _, .ld _ _ => false
  | .lc i j, .hx i' j' t' => decide (i'.val = i.val ∧
      ((t'.val = 1 ∧ j'.val = j.val) ∨ (t'.val = 4 ∧ j'.val = j.val + 1)))
  | .lc _ _, .la _ _ _ => false
  | .lc _ _, .lc _ _ => false
  | .lc _ _, .ld _ _ => false
  | .ld i j, .hx i' j' t' => decide ((t'.val = 2 ∧ i'.val = i.val + 1 ∧ j'.val = j.val) ∨
      (t'.val = 5 ∧ i'.val = i.val ∧ j'.val = j.val + 1))
  | .ld _ _, .la _ _ _ => false
  | .ld _ _, .lc _ _ => false
  | .ld _ _, .ld _ _ => false

theorem adjB_symm (u v : G13Vert r) : adjB r u v = adjB r v u :=
  G13Vert.casesOn (motive := fun u => adjB r u v = adjB r v u) u
    (fun i j t => G13Vert.casesOn (motive := fun v => adjB r (.hx i j t) v = adjB r v (.hx i j t)) v
      (fun _ _ _ => decide_eq_decide.mpr
        ⟨fun h => ⟨h.1.symm, h.2.1.symm, h.2.2.symm⟩,
         fun h => ⟨h.1.symm, h.2.1.symm, h.2.2.symm⟩⟩)
      (fun _ _ _ => rfl)
      (fun _ _ => rfl)
      (fun _ _ => rfl))
    (fun i j e => G13Vert.casesOn (motive := fun v => adjB r (.la i j e) v = adjB r v (.la i j e)) v
      (fun _ _ _ => rfl)
      (fun _ _ _ => decide_eq_decide.mpr
        ⟨fun h => ⟨h.1.symm, h.2.1.symm, h.2.2.symm⟩,
         fun h => ⟨h.1.symm, h.2.1.symm, h.2.2.symm⟩⟩)
      (fun _ _ => rfl)
      (fun _ _ => rfl))
    (fun i j => G13Vert.casesOn (motive := fun v => adjB r (.lc i j) v = adjB r v (.lc i j)) v
      (fun _ _ _ => rfl)
      (fun _ _ _ => rfl)
      (fun _ _ => rfl)
      (fun _ _ => rfl))
    (fun i j => G13Vert.casesOn (motive := fun v => adjB r (.ld i j) v = adjB r v (.ld i j)) v
      (fun _ _ _ => rfl)
      (fun _ _ _ => rfl)
      (fun _ _ => rfl)
      (fun _ _ => rfl))

theorem adjB_irrefl (v : G13Vert r) : adjB r v v = false :=
  G13Vert.casesOn (motive := fun v => adjB r v v = false) v
    (fun _ _ t => decide_eq_false_iff_not.mpr (fun h =>
      let step : (t.val + 1) % 6 = t.val → False := fun ht =>
        Or.elim (Nat.lt_or_ge (t.val + 1) 6)
          (fun hlt => Nat.add_one_ne_self t.val ((Nat.mod_eq_of_lt hlt).symm.trans ht))
          (fun hge => Or.elim (Nat.eq_or_lt_of_le hge)
            (fun heq =>
              Nat.ne_of_gt (Nat.succ_lt_succ (Nat.zero_lt_succ 4))
                (heq.trans (congrArg (fun n : ℕ => n + 1)
                  (ht.symm.trans ((congrArg (fun n : ℕ => n % 6) heq.symm).trans (Nat.mod_self 6))))))
            (fun hgt => Nat.not_lt_of_ge (Nat.le_of_lt_add_one hgt) t.isLt))
      Or.elim h.2.2 step step))
    (fun _ _ _ => decide_eq_false_iff_not.mpr (fun h => h.2.2 rfl))
    (fun _ _ => rfl)
    (fun _ _ => rfl)

end G13Fam

/-- The graph `G₁₃(r)` (`thm:families` (ii)): a hexagon `q₀ q₁ ⋯ q₅` on every site `(i, j)`,
`i, j < r`, and the linking paths through the vertices `la`, `lc`, `ld` (see `G13Vert`). -/
def G13 (r : ℕ) : SimpleGraph (G13Vert r) where
  Adj u v := G13Fam.adjB r u v = true
  symm := ⟨fun u v h => (G13Fam.adjB_symm u v).symm.trans h⟩
  loopless := ⟨fun v h => Bool.noConfusion ((G13Fam.adjB_irrefl v).symm.trans h)⟩

instance instDecidableRelG13 (r : ℕ) : DecidableRel (G13 r).Adj :=
  fun u v => inferInstanceAs (Decidable (G13Fam.adjB r u v = true))

/-! ### Plane straight-line drawings in `ℝ × ℝ` -/

/-- A crossing-free straight-line plane drawing of `G` in `ℝ × ℝ`: distinct vertices map to
distinct points, no vertex lies on the closed segment of a non-incident edge, and any two distinct
edge segments intersect only at the image of a common endpoint. -/
def IsPlaneDrawing {V : Type*} (G : SimpleGraph V) (pos : V → ℝ × ℝ) : Prop :=
  Function.Injective pos ∧
  (∀ u v w, G.Adj u v → pos w ∈ segment ℝ (pos u) (pos v) → w = u ∨ w = v) ∧
  (∀ u₁ v₁ u₂ v₂, G.Adj u₁ v₁ → G.Adj u₂ v₂ → s(u₁, v₁) ≠ s(u₂, v₂) →
    ∀ p, p ∈ segment ℝ (pos u₁) (pos v₁) → p ∈ segment ℝ (pos u₂) (pos v₂) →
      ∃ w, (w = u₁ ∨ w = v₁) ∧ (w = u₂ ∨ w = v₂) ∧ p = pos w)

/-- `G` is a plane graph in the straight-line sense: it admits a crossing-free straight-line
drawing in `ℝ × ℝ`. -/
def IsStraightLinePlanar {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ pos : V → ℝ × ℝ, IsPlaneDrawing G pos


end ConwayThrackle
