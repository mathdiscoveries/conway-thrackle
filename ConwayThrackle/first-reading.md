# Blind first reading: module `Challenge` (namespace `ConwayThrackle`)

I read this only from `fidelity-packet.json`. I used no paper, ledger, doc comment or proof file, and I did not run `lake` or `lean`.

## 1. Packet identity

| Item | Value |
|---|---|
| Canonical JSON SHA-256 (sorted keys, compact separators, UTF-8) | `5aba142bae49a6a4cc005ba4dfe103272b512753ca18b7c4a0568e9a3e9bd681` (recomputed, matches) |
| Raw file SHA-256 | `0e87a64fa093a5dfd773c814a903090088b817e74129bf4a7cdf2fba05c4e915` (recomputed, matches) |
| `kind` / `spec_module` | `ourotrix-fidelity-packet` / `Challenge` |
| Definitions / structures / inductives / instances | **71** (all 71 rendered in `backtranslation.json`) |
| Theorems | **18** (all 18 rendered) |
| Kernel footguns | **47**: 22 `nat_truncating_sub`, 11 `junk_value_api`, 11 `modulo_operator`, 3 `division_operator` |

## 2. Definitions (71), grouped

### 2a. Cyclic indices and binary words (7)
- `cycNext`, `cycPrev`, `cycShift`: maps on `Fin d` given a proof `0 < d`. They send i to `(i+1) % d`, `(i+d-1) % d` and `(i+k) % d`. In `cycPrev` the Nat subtraction never truncates, because `i + d ≥ 1`.
- `MaxRunLe hd R w`: every cyclic window of R+1 consecutive positions contains a `false`. In other words, no cyclic run of trues is longer than R. Windows wrap when R+1 > d.
- `NoUnitGap`: the word never contains T F T cyclically. For d = 1 this holds vacuously.
- `NoDoubleGap`: the word never contains T F F T cyclically.
- `sixLoad`: the number of `true` entries.

### 2b. Face systems and embeddings (10)
- `FaceSystem V` has these fields:
  - `Face : Type`, which is finite and has decidable equality;
  - `deg : Face → ℕ`, with every value positive;
  - `walk f : Fin (deg f) → V`;
  - `opp`, an arbitrary self-map on positions.
- `FaceSystem.Pos` is Σ f, Fin (deg f). `across p` is `(opp p).1`. `sideEdge ⟨f,i⟩` is `s(walk f (i−1), walk f i)`. `word f i` is `decide (deg (across ⟨f,i⟩) = 6)`.
- `CellularFaceWalks G` adds these conditions:
  - `chi ∈ {1,2}`;
  - every side is an edge of G;
  - `opp` is a fixed-point-free involution that preserves side edges;
  - two positions share a side edge only if they are equal or opposite;
  - every edge is covered;
  - `euler : Nat.card V + |Face| = Nat.card E(G) + chi`.

  Together these make every edge appear on exactly two positions. Nothing more is required for a surface: there is no rotation system and no vertex-link condition. The "cellular" content is the Euler count plus the double cover.
- `CellularEmbedding` is purely numerical: n, m, chi and abstract faces with `faceDeg`. It requires `chi ∈ {1,2}`, n + |F| = m + chi, Σ faceDeg = 2m, and every face degree even and ≥ 6. No graph is attached.
- `LoadedEmbedding` adds three things: no faces of degree 8, an unconstrained labelling `sixEdges : Face → ℕ`, and `six_balance`. The packet prints `six_balance` without parentheses. The only well-typed (Prop) reading is **6·#{hexagonal faces} ≤ Σ_{faceDeg ≥ 10} sixEdges f**.
- `SimonLemmaS E` requires:
  - every face has even degree ≥ 6;
  - faces of length ≤ 12 have injective walks;
  - `walk(i−1) ≠ walk(i+1)` everywhere (no u–v–u backtrack);
  - distinct hexagonal faces are vertex-disjoint.

### 2c. Abstract thrackle setting and the four hypothesis structures (4 + `ThrackleSetting`)
- `ThrackleSetting` is an **arbitrary** predicate `Thrackleable` on graphs `{V : Type}`, closed under `IsContained` (a non-induced subgraph copy). The packet never defines thrackles, curves or drawings of thrackles.
- `PammerTheoremP T`, field `edges_le_vertices`: for `[Finite V]`, if G is thrackleable and `Nat.card V ≤ 12`, then `Nat.card E ≤ Nat.card V`.
- `SimonNoFourCycle T`, field `no_c4`: every thrackleable G (on any `V : Type`, no finiteness) is `(cycleGraph 4).Free`.
- `SimonLemmaS E` (exact fields): `deg_even`, `deg_ge_six`, `short_simple` (deg ≤ 12 → injective walk), `no_return`, `hex_disjoint`.
- `SimonEmbedding T`, field `embedding`: suppose G is a `[Finite V]` thrackleable graph that is connected, has `MinDegreeTwo`, and is not `IsCycleGraph`. Then some `E : CellularFaceWalks G` exists with (bipartite → chi = 2), (non-bipartite → chi = 1) and `SimonLemmaS E`.

All four are assumed properties of T. No concrete T is shown to satisfy them. The trivial T (`Thrackleable := False`) satisfies all of them, so they are jointly consistent, but for that T they say nothing.

### 2d. Graph predicates, paths, cycles and bicyclic witnesses (11)
- `MinDegreeTwo`: every vertex has two distinct neighbours.
- `IsCycleGraph`: `Connected` and every vertex has neighbour set with `ncard = 2`. The junk value `ncard = 0` cannot fake the value 2. For infinite V a bi-infinite path would also qualify.
- `TwelveVertexProperty`: every vertex set S with |S| ≤ 12 spans at most |S| edges of G.
- `GraphCycle G k`: k ≥ 3, an injective `Fin k → V`, and cyclic adjacency.
- `GraphPath G l`: an injective `Fin (l+1) → V` with consecutive adjacency (l edges).
- `HasThetaIn G S`: three paths of lengths a, b, c ≥ 1, at most one of them of length 1, with common endpoints, pairwise internally disjoint, and all vertices in S.
- `HasEightIn G S`: two cycles that share exactly one vertex, inside S.
- `HasDumbbellIn G S`: two vertex-disjoint cycles joined by a path of length l ≥ 1 whose interior misses both cycles, all inside S. Here l ≥ 1 is redundant.
- `BicyclicWitness` = theta ∨ eight ∨ dumbbell.
- `IsPlaneDrawing G pos` has three parts:
  - `pos : V → ℝ×ℝ` is injective;
  - no vertex lies on a closed edge segment other than its endpoints;
  - two distinct edges' closed segments meet only at `pos w` for a common endpoint w.

  This is a straight-line crossing-free drawing. `IsStraightLinePlanar` means some such `pos` exists.

### 2e. Concrete graphs `theta248` and `dumbbell662` (4)
- `theta248Edges` = [(0,2),(2,1),(0,3),(3,4),(4,5),(5,1),(0,6),(6,7),(7,8),(8,9),(9,10),(10,11),(11,12),(12,1)].
- `theta248` = `fromRel` of that list on `Fin 13`. It is the theta graph with paths of lengths **2, 4, 8** between vertices 0 and 1 (13 vertices, 14 edges; its cycles have lengths 6, 10 and 12).
- `db662Edges` = [(0,1),…,(5,0),(6,7),…,(11,6),(0,12),(12,6)].
- `dumbbell662` is two disjoint hexagons joined by the path 0–12–6 of length 2 (13 vertices, 14 edges).

`fromRel` symmetrises the relation and drops loops.

### 2f. `G21Fam`: the blown-up brick wall (18)
- `WallPt r x y`: x ≤ 6r+1 and y ≤ 2r, minus the corners (6r+1, 0) and (0, 2r). That leaves 12r²+10r points.
- `instDecidableWallPt` decides `WallPt`.
- `InBrick x0 y0 x y` is the 3×2 block [x0, x0+2] × [y0, y0+1].
- `port bl x y d` is `d` if (x, y) is blown, and 0 otherwise.
- `blown21 x y` holds when (x+y) % 2 = 0 and (x+3y) % 6 ≠ 0.
- `BWVert r bl` is the subtype of `Fin (6r+2) × Fin (2r+1) × Fin 6` with `WallPt` and (k = 0 ∨ blown).
- `vx`, `vy`, `vk` are the Nat coordinates.
- `BWAdj` has five clauses:
  - a hexagon on the six copies of a blown point, with k ~ k±1 mod 6;
  - a horizontal edge from (x, y) at port 0 to (x+1, y) at port 4, and its mirror image;
  - a vertical edge from (x, y) at port 2 to (x, y+1) at copy 0 when x+y is even, and its mirror image.
- `blowWall r bl` is the simple graph defined by `BWAdj`. `instDecidableRelBlowWall` decides its adjacency with the same clauses.
- `brickWall r` = `blowWall r (fun _ _ => false)`, with no points blown.
- `G21Vert r` = `BWVert r blown21` and `G21 r` = `blowWall r blown21`.

### 2g. `G13Fam` (7)
- `G13Vert r` has four constructors:
  - `hx i j t` : Fin r × Fin r × Fin 6;
  - `la` : Fin (r−1) × Fin r × Fin 2;
  - `lc` : Fin r × Fin (r−1);
  - `ld` : Fin (r−1) × Fin (r−1).

  With truncated `r−1`, the cases r = 0 and r = 1 both make the `Fin (r−1)` factors empty.
- `equivSum` is the explicit bijection to the four-way sum. `instFintypeG13Vert` is built from it with `Fintype.ofEquiv`.
- `adjB` gives these adjacencies:
  - a 6-cycle on each cell (i, j);
  - for each (i, j), a 3-edge path hx(i,j,0)–la(i,j,0)–la(i,j,1)–hx(i+1,j,3);
  - lc(i,j) joins hx(i,j,1) and hx(i,j+1,4);
  - ld(i,j) joins hx(i+1,j,2) and hx(i,j+1,5);
  - every other pair is non-adjacent.
- `G13 r` is the graph `adjB = true`.
- `instDecidableRelG13` is built from an `_aux_1` whose body the packet does not show. This is harmless, because `Decidable` is a subsingleton.

### 2h. ZMod 2 matrices for the edge-disjointness structure (14)
- `edgePairs` is the set of 2-subsets of `edgeFinset`.
- `vertexEdgePairs v` is the set of 2-subsets of the edges at v. `adjacentEdgePairs` is their union over all v.
- `disjointEdgePairs` = `edgePairs \ adjacentEdgePairs`. `DisjointEdgePairSubtype` is its subtype.
- `scoppettoBv` is the vertex–edge incidence matrix. `scoppettoBc` is the disjoint-pair–edge incidence matrix. `scoppettoB` stacks them, with rows indexed by `V ⊕ pairs`.
- `scoppettoJ` is the all-ones matrix on edges.
- `edgeDegSum e` = deg u + deg w.
- `scoppettoD` is the diagonal with entries `|E| + 1 − edgeDegSum e`, computed in ZMod 2 (ring subtraction, Nat → ZMod 2 casts).
- `sameParityCount` is the number of edges whose `edgeDegSum ≡ |E|` (mod 2).
- `disjointEdgeGraph` is the graph on edges in which two edges are adjacent when they are distinct and disjoint. `instDecidableRelDisjointEdgeGraph` decides it.
- `componentIncidence (v, K)` is the parity of the number of edges in component K that are incident to v.

## 3. Theorems (18)

### 3a. Adjacency helpers (4)
- `G13Fam.adjB_irrefl`: `adjB r v v = false`.
- `G13Fam.adjB_symm`: `adjB r u v = adjB r v u`.
- `G21Fam.BWAdj.irrefl'`: `BWAdj bl x y k x y k → False`, stated for **all naturals**, not only for vertices.
- `G21Fam.BWAdj.symm'`: `BWAdj` is symmetric on all of ℕ³ × ℕ³.

### 3b. Main and supporting theorems (14)
- **`lem_bicyclic`** (`Type u_1`, `[Fintype W]`): if K is connected and |W| < |E|, then K has a theta, a figure-eight or a dumbbell, with S = univ.
- **`lem_charge`**: take P, T, Q ∈ ℕ with Q ≤ 6P + 6T, and suppose every face of degree ≥ 10 has Q + T·sixEdges ≤ P·deg. Then (Q − 2P)·m ≤ Q·(n − chi) **in ℤ**.
- **`cor_charge`**: three implications with consequents in ℤ:
  - 16m ≤ 21(n−chi), when deg-10 faces have sixEdges ≤ 4 and faces of degree ≥ 12 have sixEdges ≤ deg − 4;
  - 10m ≤ 13(n−chi), when the bounds are ≤ 3 (deg 10), ≤ 6 (deg 12) and ≤ deg − 4 (deg ≥ 14);
  - 7m ≤ 9(n−chi), when the bounds are ≤ 2, ≤ 6 and ≤ deg − 6.

  The Nat subtractions deg − 4 and deg − 6 occur only where deg ≥ 12 or deg ≥ 14, so they never truncate.
- **`lem_loads`**:
  - d = 10, NoUnitGap, MaxRunLe 2 → load ≤ 4;
  - d ≥ 10, NoUnitGap, MaxRunLe 6 → load ≤ d − 4;
  - d = 10, MaxRunLe 1 → load ≤ 3;
  - d = 12, MaxRunLe 3 → load ≤ 6.
- **`lem_loads3`** (with NoUnitGap and NoDoubleGap):
  - d = 10, MaxRunLe 1 → load ≤ 2;
  - d = 12, MaxRunLe 3 → load ≤ 6;
  - d ≥ 14, MaxRunLe 6 → load ≤ d − 6.

  Since d ≥ 10 and d ≥ 14 respectively, the subtractions in `lem_loads` and `lem_loads3` do not truncate.
- **`lem_words`** (`Type u_1`, **no finiteness**): given `SimonLemmaS E` and `TwelveVertexProperty G`, every face with deg ≥ 10 satisfies the following, where w is its word:
  - two consecutive hexagon-bordered sides border the same face;
  - MaxRunLe 6 w and NoUnitGap w;
  - deg 10 → MaxRunLe 2;
  - if G is theta248-free: deg 10 → MaxRunLe 1, and deg 12 → MaxRunLe 3;
  - if G is dumbbell662-free: NoDoubleGap.
- **`lem_wall`**:
  - every cycle in `brickWall r` has length 6 or ≥ 10;
  - every 6-cycle has vertex set exactly `InBrick (2b + y%2) y` for some b < 3r and y < 2r.

  For r = 0 the statement is vacuous.
- **`prop_f2`**: over GF(2), Bᵀ B = J − 1 + D and rank(J − 1 + D) ≤ rank B.
- **`prop_rank`** (assumes |E| ≥ 1, with s = sameParityCount):
  - rank(J − 1 + D) = |E| − s + 1 if s ≥ 1; otherwise |E| − 1 if |E| is odd and |E| if it is even;
  - rank B = |E| − #components(disjointEdgeGraph) + rank(componentIncidence);
  - if the disjointness graph is connected, rank B = |E| when some vertex has odd degree and |E| − 1 otherwise.

  The Nat subtractions are safe: s ≤ |E|, |E| ≥ 1, and #components ≤ |E|.
- **`prop_core`** (`Type u_1`, `[Finite V]`): suppose `E : CellularFaceWalks G` satisfies `SimonLemmaS`, G has `TwelveVertexProperty`, and G is C8-free. Then 16|E| ≤ 21(|V| − chi). If G is also theta-free, 10|E| ≤ 13(|V| − chi). If G is also dumbbell-free, 7|E| ≤ 9(|V| − chi). All of these are in ℤ, with `Nat.card` casts. The theorem has no connectivity hypothesis.
- **`lem_reduce`** (`V : Type`, ℚ casts, c ∈ [5/4, 4/3]): fix a subgraph-closed class `Mem` inside the thrackleable graphs, and assume `SimonNoFourCycle T`. Suppose |E| ≤ c(|V| − 1) holds for every finite connected, min-degree-2, non-cycle member. Then it holds for every finite member with |V| ≥ 5. This theorem does not use `PammerTheoremP` or `SimonEmbedding`.
- **`thm_c8`** (`V : Type`, `[Finite V]`): assume T satisfies all three hypothesis structures, and let G be thrackleable and C8-free with |V| ≥ 5. Then 16|E| ≤ 21(|V| − 1) **in ℕ** and |E| ≤ 21(|V| − 1)/16, using **ℕ floor division**. The two conjuncts are equivalent. |V| ≥ 5 rules out truncation, and connectivity is not assumed.
- **`thm_theta`**: under the same hypotheses plus theta248-free, 10|E| ≤ 13(|V| − 1). If G is also dumbbell662-free, 7|E| ≤ 9(|V| − 1). Both are in ℕ.
- **`thm_families`**:
  - For r ≥ 1, G21 r is connected, bipartite, straight-line planar, has min degree 2, has |V| = 32r²+25r and |E| = 42r²+28r−1, is C4-free and C8-free, and has the twelve-vertex property.
  - For r ≥ 2, G13 r has the same properties and is also theta248-free, with |V| = 10r²−5r+1 and |E| = 13r²−9r+2.
  - Two `Filter.Tendsto` statements say that the **closed-form rationals** (Nat expressions cast to ℝ) tend to 21/16 and 13/10.

  At r = 0, `42·0+0−1` truncates to 0 and the quotient is 0/0 = 0 in ℝ. This does not affect the limit.

### 3c. Observations visible from the Lean text alone
1. **The thrackle content is all assumption.** `thm_c8` and `thm_theta` are conditional on three Prop structures about an arbitrary subgraph-closed predicate. Whether real thrackles satisfy `PammerTheoremP`, `SimonNoFourCycle` and `SimonEmbedding` cannot be checked from this packet. A vacuous T satisfies all three.
2. **The extremal constants match.** 21/16 and 13/10 in `thm_families` are the constants in `thm_c8` and `thm_theta`. However, `thm_families` does not say that G21 or G13 is thrackleable, that either has a `CellularFaceWalks`/`SimonLemmaS` structure, or that either is dumbbell-free. G21 is also not claimed to be theta248-free. So these families show the bounds are asymptotically tight only for the listed combinatorial properties, not for thrackleability.
3. **`Nat.card` in `CellularFaceWalks.euler`.** The structure has no `Finite V`. For infinite V, `Nat.card V = 0` and the Euler field degenerates. Every theorem that consumes a `CellularFaceWalks` with Euler data (`prop_core`, `SimonEmbedding`) assumes `[Finite V]`. `lem_words` lacks `Finite V` but does not use the Euler count.
4. **`Set.ncard = 2` in `IsCycleGraph`.** The value 2 forces finite neighbour sets, so this junk-value flag is benign.
5. **Nat subtraction** in `G13Vert` (r−1), `lem_loads`, `lem_loads3`, `cor_charge`, `prop_rank`, `thm_c8`, `thm_theta` and `thm_families`: none of them truncates in the range the hypotheses allow (see section 4).
6. **Universes.** `ThrackleSetting`, the hypothesis structures, `lem_reduce`, `thm_c8` and `thm_theta` quantify only over `V : Type`. `prop_core`, `lem_words`, `lem_bicyclic` and the graph predicates are `Type u_1`. Face types are fixed to `Type`. `SimonNoFourCycle` has no finiteness assumption, while `PammerTheoremP` and `SimonEmbedding` use `[Finite V]`.
7. **`six_balance` is printed without parentheses.** It must be read as (Σ over hexagons of 6) ≤ Σ over faces of degree ≥ 10 of sixEdges.
8. **Non-vacuity is not shown.** No theorem builds a `CellularFaceWalks` satisfying `SimonLemmaS` for any graph. For example, C6 with its two hexagonal faces fails `hex_disjoint`.

### 3d. Extra numeric spot checks (Python, foreground, a few seconds; not proofs)
I evaluated the literal definitions directly:
- G21 r for r = 1..5 has 57/178/363/612/925 vertices and 69/223/461/783/1189 edges, matching 32r²+25r and 42r²+28r−1.
- G13 r for r = 1..5 matches 10r²−5r+1 and 13r²−9r+2, and `adjB` is symmetric and irreflexive there. At r = 0 the formulas give 1 and 2 but the type is empty, which is consistent with the r ≥ 2 guard.
- Exhaustive search finds that the word bounds in `lem_loads` and `lem_loads3` hold, and are attained, for d = 10, 12 and d up to 18 in the d ≥ 10 and d ≥ 14 clauses.

## 4. All 47 kernel footguns, checked
| # | Declaration(s) | Kind | Independent assessment |
|---|---|---|---|
| 1–4 | `CellularFaceWalks.mk`, `.mk.inj`, `.mk.injEq`, `.rec` | junk_value_api (`Nat.card`) | Real at the structure level: with infinite V, `Nat.card V = 0` and the Euler field becomes a junk equation. The edge set is always finite because it is covered. Every Euler consumer assumes `[Finite V]`, so no theorem statement is affected. |
| 5 | `G13Fam.adjB` | modulo | `(t+1) % 6` on `t : Fin 6` is the intended cyclic successor. Benign. |
| 6 | `G13Fam.adjB` | nat_truncating_sub | Comes from the `Fin (r−1)` index types. r = 0 behaves like r = 1 (empty). Benign, since uses need r ≥ 2. |
| 7–17 | `G13Vert.equivSum`, `G13Vert.la`/`.inj`/`.injEq`, `lc`/`.inj`/`.injEq`, `ld`/`.inj`/`.injEq`, `G13Vert.rec` | nat_truncating_sub | The same `Fin (r−1)` truncation. For r ≥ 1 it is the true r−1. Benign. |
| 18–21 | `G21Fam.BWAdj`, `blown21`, `instDecidableBWAdj`, `instDecidableRelBlowWall` | modulo | Parity `% 2` and hexagon or blow pattern `% 6`. Intended, and these are Nat values of in-range coordinates. Benign. |
| 22 | `IsCycleGraph` | junk_value_api (`Set.ncard`) | `ncard = 2` forces finiteness. An infinite 2-regular connected graph would count, but every use has `[Finite V]`. Benign. |
| 23–24 | `PammerTheoremP.mk`, `.rec` | junk_value_api (`Nat.card`) | The field assumes `[Finite V]`. Benign. |
| 25 | `cor_charge` | nat_truncating_sub | `faceDeg − 4` / `faceDeg − 6` appear only under faceDeg ≥ 12 or ≥ 14. No truncation. |
| 26–28 | `cycNext` (mod), `cycPrev` (mod, sub) | modulo / nat_sub | `i + d − 1` with d ≥ 1 never truncates. Mod d is the intended wrap. Benign. |
| 29 | `cycShift` | modulo | Intended wrap. Benign. |
| 30–31 | `instDecidableEqG13Vert`, `instFintypeG13Vert` | nat_truncating_sub | The `Fin (r−1)` types. Benign. |
| 32–33 | `lem_loads`, `lem_loads3` | nat_truncating_sub | `d − 4` (d ≥ 10) and `d − 6` (d ≥ 14). No truncation. |
| 34–35 | `lem_reduce` | division (ℚ), `Nat.card` | 5/4 and 4/3 are exact rationals. `[Finite V]` makes `Nat.card` correct. Benign. |
| 36 | `lem_wall` | modulo | `y % 2` is the brick offset. Intended. |
| 37 | `prop_core` | junk_value_api | `[Finite V]`. Benign. |
| 38–39 | `prop_rank` | modulo, nat_sub | `|E| % 2` is intended. `|E| − s + 1` (s ≤ |E|), `|E| − 1` (|E| ≥ 1 is assumed) and `|E| − #comp` (#comp ≤ |E|) do not truncate. |
| 40 | `sameParityCount` | modulo | Intended `% 2`. |
| 41–43 | `thm_c8` | division (ℕ), `Nat.card`, nat_sub | Floor division makes the second conjunct equivalent to the first. `[Finite V]` and |V| ≥ 5 rule out junk and truncation. |
| 44–45 | `thm_families` | division (ℝ), nat_sub | Real division is 0/0 = 0 only at r = 0, which is irrelevant to `atTop`. `42r²+28r−1` truncates only at r = 0. The G13 polynomials never truncate. The card claims are guarded by r ≥ 1 or r ≥ 2. |
| 46–47 | `thm_theta` | `Nat.card`, nat_sub | `[Finite V]` and |V| ≥ 5. Benign. |

The counts add up: 4 + 1 + 1 + 11 + 4 + 1 + 2 + 1 + 3 + 1 + 2 + 2 + 2 + 1 + 1 + 2 + 1 + 3 + 2 + 2 = **47**.

The scanner reports no other footguns, but I found three reading hazards it does not flag:
1. The unparenthesised `six_balance` printout.
2. The hidden `_aux_1` body of `instDecidableRelG13`.
3. The abstract `ThrackleSetting`, which means the main theorems carry no geometric thrackle content.
