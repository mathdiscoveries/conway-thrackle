/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ConwayThrackle

/-!
# Kernel Type and Axiom Verification Audit for `ConwayThrackle`

Verifies via `#check` and `#print axioms` that the 950 explicitly listed structures, definitions,
witnesses, and theorems of the `ConwayThrackle` library below compile and depend only on Lean 4's
three standard axioms (`propext`, `Classical.choice`, `Quot.sound`), never on `sorryAx`,
`Lean.ofReduceBool`, `Lean.trustCompiler` or a custom axiom (auxiliary instances and projections
such as `instDecidableRelAdjRestrictTo` and `CellularEmbedding.faceDeg` are not individually
queried here). The first part covers the modules
`Basic`, `DischargingLadder`, `HexDecBarrier` and `BicyclicAndF2`; the second part covers
`PaperDraft1`, `Interface`, `Loads3`, `FacialWords`, `RankExact`, `Reduce`, `MainBounds`,
`Claims` (11 of the 14 theorems compared with `Challenge.lean`) and `Witnesses`; the third part
covers `Bicyclic`, `FamilyG21`, `FamilyG13`, `PlanarDrawings` and `ClaimsGraphs` (the other 3
compared theorems).
-/

-- 1. Core SimpleGraph Crossings, Cellular Embeddings, & Spherical DCEL Witnesses (`Basic.lean`)
#check @ConwayThrackle.sym2_eq_of_mem_of_ne
#check @ConwayThrackle.edgePairs
#check @ConwayThrackle.card_edgePairs
#check @ConwayThrackle.vertexEdgePairs
#check @ConwayThrackle.card_vertexEdgePairs
#check @ConwayThrackle.vertexEdgePairs_subset_edgePairs
#check @ConwayThrackle.disjoint_vertexEdgePairs
#check @ConwayThrackle.adjacentEdgePairs
#check @ConwayThrackle.adjacentEdgePairs_subset_edgePairs
#check @ConwayThrackle.mem_adjacentEdgePairs_iff
#check @ConwayThrackle.card_adjacentEdgePairs
#check @ConwayThrackle.disjointEdgePairs
#check @ConwayThrackle.mem_disjointEdgePairs_iff
#check @ConwayThrackle.pair_mem_disjointEdgePairs_iff
#check @ConwayThrackle.thrackleCrossings
#check @ConwayThrackle.thrackleCrossings_add_sum_choose_two
#check @ConwayThrackle.sum_choose_two_le_choose_two_edges
#check @ConwayThrackle.thrackleCrossings_eq
#check @ConwayThrackle.thrackleCrossings_zint
#check @ConwayThrackle.disjointEdgesOf
#check @ConwayThrackle.incidenceFinset_inter_eq_singleton
#check @ConwayThrackle.card_incidenceFinset_union
#check @ConwayThrackle.degree_add_degree_le_edges_succ
#check @ConwayThrackle.disjointEdgesOf_eq_sdiff_union
#check @ConwayThrackle.card_disjointEdgesOf_add_degrees
#check @ConwayThrackle.card_disjointEdgesOf
#check @ConwayThrackle.CellularEmbedding
#check @ConwayThrackle.CellularEmbedding.chi_pos
#check @ConwayThrackle.CellularEmbedding.chi_le_two
#check @ConwayThrackle.CellularEmbedding.edge_bound_of_scaled_charge
#check @ConwayThrackle.CellularEmbedding.planar_edge_bound_of_scaled_charge
#check @ConwayThrackle.CellularEmbedding.edge_bound_rat
#check @ConwayThrackle.CellularEmbedding.cairns_nikolayevsky_bound
#check @ConwayThrackle.cellularC6
#check @ConwayThrackle.cellularC5RP2
#check @ConwayThrackle.edgeListAdjBool
#check @ConwayThrackle.nat_beq_comm
#check @ConwayThrackle.edgeListAdjBool_symm
#check @ConwayThrackle.edgeListAdjBool_irrefl
#check @ConwayThrackle.graphOfEdgeList
#check @ConwayThrackle.instDecidableRelGraphOfEdgeList
#check @ConwayThrackle.twinDart
#check @ConwayThrackle.halfDart
#check @ConwayThrackle.isOddNat
#check @ConwayThrackle.natLtBool
#check @ConwayThrackle.natListGet
#check @ConwayThrackle.pairListGet
#check @ConwayThrackle.natMemList
#check @ConwayThrackle.PlanarizedDCEL
#check @ConwayThrackle.isCycleMin
#check @ConwayThrackle.countFaceOrbits
#check @ConwayThrackle.boolListGet
#check @ConwayThrackle.boolListSetTrue
#check @ConwayThrackle.expandVisPairs
#check @ConwayThrackle.allBoolTrue
#check @ConwayThrackle.reachVisLoop
#check @ConwayThrackle.segConnectedFromZero
#check @ConwayThrackle.walkEdgeChain
#check @ConwayThrackle.checkEdgeChain
#check @ConwayThrackle.checkCrossingVertex
#check @ConwayThrackle.collectCrossingPairsAux
#check @ConwayThrackle.edgesShareEndpointBool
#check @ConwayThrackle.countPairOcc
#check @ConwayThrackle.countTriplePairs
#check @ConwayThrackle.noLoopSegments
#check @ConwayThrackle.checkSphericalDCEL
#check @ConwayThrackle.natMemList_eq_true_iff
#check @ConwayThrackle.ValidSphericalDCEL
#check @ConwayThrackle.validSphericalDCEL_of_check
#check @ConwayThrackle.c3Edges
#check @ConwayThrackle.c3Graph
#check @ConwayThrackle.card_edges_c3Graph
#check @ConwayThrackle.crossings_c3Graph
#check @ConwayThrackle.c3DCEL
#check @ConwayThrackle.check_c3DCEL
#check @ConwayThrackle.c3_is_thrackle
#check @ConwayThrackle.c5Edges
#check @ConwayThrackle.c5Graph
#check @ConwayThrackle.card_edges_c5Graph
#check @ConwayThrackle.crossings_c5Graph
#check @ConwayThrackle.c5DCEL
#check @ConwayThrackle.check_c5DCEL
#check @ConwayThrackle.c5_is_thrackle
#check @ConwayThrackle.c6Edges
#check @ConwayThrackle.c6Graph
#check @ConwayThrackle.card_edges_c6Graph
#check @ConwayThrackle.crossings_c6Graph
#check @ConwayThrackle.c6DCEL
#check @ConwayThrackle.check_c6DCEL
#check @ConwayThrackle.c6_is_thrackle
#check @ConwayThrackle.c3c6Edges
#check @ConwayThrackle.c3DisjointC6Graph
#check @ConwayThrackle.card_edges_c3DisjointC6
#check @ConwayThrackle.crossings_c3DisjointC6
#check @ConwayThrackle.c3c6DCEL
#check @ConwayThrackle.check_c3c6DCEL
#check @ConwayThrackle.c3_disjoint_c6_is_thrackle

#print axioms ConwayThrackle.sym2_eq_of_mem_of_ne
#print axioms ConwayThrackle.edgePairs
#print axioms ConwayThrackle.card_edgePairs
#print axioms ConwayThrackle.vertexEdgePairs
#print axioms ConwayThrackle.card_vertexEdgePairs
#print axioms ConwayThrackle.vertexEdgePairs_subset_edgePairs
#print axioms ConwayThrackle.disjoint_vertexEdgePairs
#print axioms ConwayThrackle.adjacentEdgePairs
#print axioms ConwayThrackle.adjacentEdgePairs_subset_edgePairs
#print axioms ConwayThrackle.mem_adjacentEdgePairs_iff
#print axioms ConwayThrackle.card_adjacentEdgePairs
#print axioms ConwayThrackle.disjointEdgePairs
#print axioms ConwayThrackle.mem_disjointEdgePairs_iff
#print axioms ConwayThrackle.pair_mem_disjointEdgePairs_iff
#print axioms ConwayThrackle.thrackleCrossings
#print axioms ConwayThrackle.thrackleCrossings_add_sum_choose_two
#print axioms ConwayThrackle.sum_choose_two_le_choose_two_edges
#print axioms ConwayThrackle.thrackleCrossings_eq
#print axioms ConwayThrackle.thrackleCrossings_zint
#print axioms ConwayThrackle.disjointEdgesOf
#print axioms ConwayThrackle.incidenceFinset_inter_eq_singleton
#print axioms ConwayThrackle.card_incidenceFinset_union
#print axioms ConwayThrackle.degree_add_degree_le_edges_succ
#print axioms ConwayThrackle.disjointEdgesOf_eq_sdiff_union
#print axioms ConwayThrackle.card_disjointEdgesOf_add_degrees
#print axioms ConwayThrackle.card_disjointEdgesOf
#print axioms ConwayThrackle.CellularEmbedding
#print axioms ConwayThrackle.CellularEmbedding.chi_pos
#print axioms ConwayThrackle.CellularEmbedding.chi_le_two
#print axioms ConwayThrackle.CellularEmbedding.edge_bound_of_scaled_charge
#print axioms ConwayThrackle.CellularEmbedding.planar_edge_bound_of_scaled_charge
#print axioms ConwayThrackle.CellularEmbedding.edge_bound_rat
#print axioms ConwayThrackle.CellularEmbedding.cairns_nikolayevsky_bound
#print axioms ConwayThrackle.cellularC6
#print axioms ConwayThrackle.cellularC5RP2
#print axioms ConwayThrackle.edgeListAdjBool
#print axioms ConwayThrackle.nat_beq_comm
#print axioms ConwayThrackle.edgeListAdjBool_symm
#print axioms ConwayThrackle.edgeListAdjBool_irrefl
#print axioms ConwayThrackle.graphOfEdgeList
#print axioms ConwayThrackle.instDecidableRelGraphOfEdgeList
#print axioms ConwayThrackle.twinDart
#print axioms ConwayThrackle.halfDart
#print axioms ConwayThrackle.isOddNat
#print axioms ConwayThrackle.natLtBool
#print axioms ConwayThrackle.natListGet
#print axioms ConwayThrackle.pairListGet
#print axioms ConwayThrackle.natMemList
#print axioms ConwayThrackle.PlanarizedDCEL
#print axioms ConwayThrackle.isCycleMin
#print axioms ConwayThrackle.countFaceOrbits
#print axioms ConwayThrackle.boolListGet
#print axioms ConwayThrackle.boolListSetTrue
#print axioms ConwayThrackle.expandVisPairs
#print axioms ConwayThrackle.allBoolTrue
#print axioms ConwayThrackle.reachVisLoop
#print axioms ConwayThrackle.segConnectedFromZero
#print axioms ConwayThrackle.walkEdgeChain
#print axioms ConwayThrackle.checkEdgeChain
#print axioms ConwayThrackle.checkCrossingVertex
#print axioms ConwayThrackle.collectCrossingPairsAux
#print axioms ConwayThrackle.edgesShareEndpointBool
#print axioms ConwayThrackle.countPairOcc
#print axioms ConwayThrackle.countTriplePairs
#print axioms ConwayThrackle.noLoopSegments
#print axioms ConwayThrackle.checkSphericalDCEL
#print axioms ConwayThrackle.natMemList_eq_true_iff
#print axioms ConwayThrackle.ValidSphericalDCEL
#print axioms ConwayThrackle.validSphericalDCEL_of_check
#print axioms ConwayThrackle.c3Edges
#print axioms ConwayThrackle.c3Graph
#print axioms ConwayThrackle.card_edges_c3Graph
#print axioms ConwayThrackle.crossings_c3Graph
#print axioms ConwayThrackle.c3DCEL
#print axioms ConwayThrackle.check_c3DCEL
#print axioms ConwayThrackle.c3_is_thrackle
#print axioms ConwayThrackle.c5Edges
#print axioms ConwayThrackle.c5Graph
#print axioms ConwayThrackle.card_edges_c5Graph
#print axioms ConwayThrackle.crossings_c5Graph
#print axioms ConwayThrackle.c5DCEL
#print axioms ConwayThrackle.check_c5DCEL
#print axioms ConwayThrackle.c5_is_thrackle
#print axioms ConwayThrackle.c6Edges
#print axioms ConwayThrackle.c6Graph
#print axioms ConwayThrackle.card_edges_c6Graph
#print axioms ConwayThrackle.crossings_c6Graph
#print axioms ConwayThrackle.c6DCEL
#print axioms ConwayThrackle.check_c6DCEL
#print axioms ConwayThrackle.c6_is_thrackle
#print axioms ConwayThrackle.c3c6Edges
#print axioms ConwayThrackle.c3DisjointC6Graph
#print axioms ConwayThrackle.card_edges_c3DisjointC6
#print axioms ConwayThrackle.crossings_c3DisjointC6
#print axioms ConwayThrackle.c3c6DCEL
#print axioms ConwayThrackle.check_c3c6DCEL
#print axioms ConwayThrackle.c3_disjoint_c6_is_thrackle

-- 2. Theorems 1.1 & 1.3: 8-Regime LP Ladder, 102/73 Bound, & C_8-Free 21/16 Bound (`DischargingLadder.lean`)
#check @ConwayThrackle.cFromDbar
#check @ConwayThrackle.Depth1LPCert
#check @ConwayThrackle.Depth1LPCert.weak_duality
#check @ConwayThrackle.regimeR0
#check @ConwayThrackle.regimeR1
#check @ConwayThrackle.FPLPCert
#check @ConwayThrackle.regimeR2a
#check @ConwayThrackle.regimeR2b
#check @ConwayThrackle.regimeR3
#check @ConwayThrackle.regimeR4
#check @ConwayThrackle.regimeR5Oct
#check @ConwayThrackle.regimeR5HexDec
#check @ConwayThrackle.regimeR6
#check @ConwayThrackle.lp_ladder_strict_chain
#check @ConwayThrackle.FulekPachEmbedding
#check @ConwayThrackle.fpFinalCharge
#check @ConwayThrackle.fpFinalCharge_ge_204
#check @ConwayThrackle.fulek_pach_scaled_charge_bound
#check @ConwayThrackle.fulek_pach_102_73_bound
#check @ConwayThrackle.fulek_pach_planar_102_73_bound
#check @ConwayThrackle.fulek_pach_exceptional_cases
#check @ConwayThrackle.fulek_pach_block_component_induction
#check @ConwayThrackle.fulek_pach_general_102_73
#check @ConwayThrackle.fulekPachWitnessRP2
#check @ConwayThrackle.HexCycle
#check @ConwayThrackle.HexCycle.edgeSet
#check @ConwayThrackle.HasChordedHexagon
#check @ConwayThrackle.HasDB66Plus1
#check @ConwayThrackle.inter_run_gap_ge_two
#check @ConwayThrackle.cycNext
#check @ConwayThrackle.cycPrev
#check @ConwayThrackle.cycShift
#check @ConwayThrackle.cycNext_cycPrev
#check @ConwayThrackle.cycPrev_cycNext
#check @ConwayThrackle.cycPrev_injective
#check @ConwayThrackle.cycShift_zero
#check @ConwayThrackle.cycShift_succ
#check @ConwayThrackle.cycShift_iterate_prev
#check @ConwayThrackle.sixLoad
#check @ConwayThrackle.NoUnitGap
#check @ConwayThrackle.MaxRunLe
#check @ConwayThrackle.runStarts
#check @ConwayThrackle.two_mul_runStarts_le_nonSix
#check @ConwayThrackle.exists_runStart_shift
#check @ConwayThrackle.sixLoad_le_mul_runStarts
#check @ConwayThrackle.decagon_load_le_four
#check @ConwayThrackle.face_load_le_sub_four
#check @ConwayThrackle.decagonTightWalk
#check @ConwayThrackle.decagonTightWalk_sharp
#check @ConwayThrackle.C8FreeEmbedding
#check @ConwayThrackle.c8FreeFinalCharge
#check @ConwayThrackle.c8FreeFinalCharge_ge_42
#check @ConwayThrackle.c8_free_scaled_charge_bound
#check @ConwayThrackle.c8_free_21_16_bound
#check @ConwayThrackle.c8_free_planar_21_16_bound
#check @ConwayThrackle.c8_free_general_21_16
#check @ConwayThrackle.multi_c3_component_slack
#check @ConwayThrackle.c8FreeWitnessRP2
#check @ConwayThrackle.Depth2Embedding
#check @ConwayThrackle.depth2_dodecagon_exact_slack
#check @ConwayThrackle.depth2FinalCharge
#check @ConwayThrackle.depth2FinalCharge_ge_target
#check @ConwayThrackle.depth2_octagon_curve
#check @ConwayThrackle.depth2_strict_sub_four_thirds_and_primal

#print axioms ConwayThrackle.cFromDbar
#print axioms ConwayThrackle.Depth1LPCert
#print axioms ConwayThrackle.Depth1LPCert.weak_duality
#print axioms ConwayThrackle.regimeR0
#print axioms ConwayThrackle.regimeR1
#print axioms ConwayThrackle.FPLPCert
#print axioms ConwayThrackle.regimeR2a
#print axioms ConwayThrackle.regimeR2b
#print axioms ConwayThrackle.regimeR3
#print axioms ConwayThrackle.regimeR4
#print axioms ConwayThrackle.regimeR5Oct
#print axioms ConwayThrackle.regimeR5HexDec
#print axioms ConwayThrackle.regimeR6
#print axioms ConwayThrackle.lp_ladder_strict_chain
#print axioms ConwayThrackle.FulekPachEmbedding
#print axioms ConwayThrackle.fpFinalCharge
#print axioms ConwayThrackle.fpFinalCharge_ge_204
#print axioms ConwayThrackle.fulek_pach_scaled_charge_bound
#print axioms ConwayThrackle.fulek_pach_102_73_bound
#print axioms ConwayThrackle.fulek_pach_planar_102_73_bound
#print axioms ConwayThrackle.fulek_pach_exceptional_cases
#print axioms ConwayThrackle.fulek_pach_block_component_induction
#print axioms ConwayThrackle.fulek_pach_general_102_73
#print axioms ConwayThrackle.fulekPachWitnessRP2
#print axioms ConwayThrackle.HexCycle
#print axioms ConwayThrackle.HexCycle.edgeSet
#print axioms ConwayThrackle.HasChordedHexagon
#print axioms ConwayThrackle.HasDB66Plus1
#print axioms ConwayThrackle.inter_run_gap_ge_two
#print axioms ConwayThrackle.cycNext
#print axioms ConwayThrackle.cycPrev
#print axioms ConwayThrackle.cycShift
#print axioms ConwayThrackle.cycNext_cycPrev
#print axioms ConwayThrackle.cycPrev_cycNext
#print axioms ConwayThrackle.cycPrev_injective
#print axioms ConwayThrackle.cycShift_zero
#print axioms ConwayThrackle.cycShift_succ
#print axioms ConwayThrackle.cycShift_iterate_prev
#print axioms ConwayThrackle.sixLoad
#print axioms ConwayThrackle.NoUnitGap
#print axioms ConwayThrackle.MaxRunLe
#print axioms ConwayThrackle.runStarts
#print axioms ConwayThrackle.two_mul_runStarts_le_nonSix
#print axioms ConwayThrackle.exists_runStart_shift
#print axioms ConwayThrackle.sixLoad_le_mul_runStarts
#print axioms ConwayThrackle.decagon_load_le_four
#print axioms ConwayThrackle.face_load_le_sub_four
#print axioms ConwayThrackle.decagonTightWalk
#print axioms ConwayThrackle.decagonTightWalk_sharp
#print axioms ConwayThrackle.C8FreeEmbedding
#print axioms ConwayThrackle.c8FreeFinalCharge
#print axioms ConwayThrackle.c8FreeFinalCharge_ge_42
#print axioms ConwayThrackle.c8_free_scaled_charge_bound
#print axioms ConwayThrackle.c8_free_21_16_bound
#print axioms ConwayThrackle.c8_free_planar_21_16_bound
#print axioms ConwayThrackle.c8_free_general_21_16
#print axioms ConwayThrackle.multi_c3_component_slack
#print axioms ConwayThrackle.c8FreeWitnessRP2
#print axioms ConwayThrackle.Depth2Embedding
#print axioms ConwayThrackle.depth2_dodecagon_exact_slack
#print axioms ConwayThrackle.depth2FinalCharge
#print axioms ConwayThrackle.depth2FinalCharge_ge_target
#print axioms ConwayThrackle.depth2_octagon_curve
#print axioms ConwayThrackle.depth2_strict_sub_four_thirds_and_primal

-- 3. Theorem 1.2: C_8-Free Hex-Dec Grid G_HD(r) & Subdivided Grid Barrier (`HexDecBarrier.lean`)
#check @ConwayThrackle.HasSimpleCycle
#check @ConwayThrackle.even_of_coloring_two_cycle
#check @ConwayThrackle.cycNext_ne_self_of_ge_two
#check @ConwayThrackle.cycNext_cycNext_ne_self_of_ge_three
#check @ConwayThrackle.cycPrev_ne_cycNext_of_ge_three
#check @ConwayThrackle.HDVert
#check @ConwayThrackle.card_hdVert
#check @ConwayThrackle.hexStepAdjBool
#check @ConwayThrackle.hexDecAdjBool
#check @ConwayThrackle.hexDecAdjBool_symm
#check @ConwayThrackle.hexDecAdjBool_irrefl
#check @ConwayThrackle.HexDecGrid
#check @ConwayThrackle.instDecidableRelHexDecGrid
#check @ConwayThrackle.hexDecGrid_adj_iff
#check @ConwayThrackle.hdColor
#check @ConwayThrackle.hdColor_ne_of_adj
#check @ConwayThrackle.hexDecColoring
#check @ConwayThrackle.hexDecGrid_isBipartite
#check @ConwayThrackle.hdHexEdges
#check @ConwayThrackle.hdHorizEdges
#check @ConwayThrackle.hdVertEdges
#check @ConwayThrackle.card_hdHexEdges
#check @ConwayThrackle.card_hdHorizEdges
#check @ConwayThrackle.card_hdVertEdges
#check @ConwayThrackle.hexDecGrid_edgeFinset_eq_union
#check @ConwayThrackle.card_edges_hexDecGrid
#check @ConwayThrackle.hexDecGrid_asymptotic_law
#check @ConwayThrackle.no_four_cycle_in_fin6
#check @ConwayThrackle.exists_step_into_and_out_of_max
#check @ConwayThrackle.hdOffset
#check @ConwayThrackle.hdPot
#check @ConwayThrackle.hdPot_unique_down_neighbor
#check @ConwayThrackle.exists_deg2_hex_vert_on_cycle
#check @ConwayThrackle.hexDecGrid_cycle_dichotomy
#check @ConwayThrackle.hexDecGrid_no_cycle_le_nine_ne_six
#check @ConwayThrackle.hexDecGrid_no_c3
#check @ConwayThrackle.hexDecGrid_no_c4
#check @ConwayThrackle.hexDecGrid_no_c8
#check @ConwayThrackle.hexDecSiteVert
#check @ConwayThrackle.hexDecGrid_hasSimpleCycle_six
#check @ConwayThrackle.hexDecSiteCycles_disjoint
#check @ConwayThrackle.hexDecPlaquette
#check @ConwayThrackle.hexDecGrid_hasSimpleCycle_ten
#check @ConwayThrackle.hexDecGrid_calibration_r2_r3
#check @ConwayThrackle.SGVert
#check @ConwayThrackle.card_sgVert
#check @ConwayThrackle.subdividedGridAdjBool
#check @ConwayThrackle.subdividedGridAdjBool_symm
#check @ConwayThrackle.subdividedGridAdjBool_irrefl
#check @ConwayThrackle.SubdividedGrid
#check @ConwayThrackle.instDecidableRelSubdividedGrid
#check @ConwayThrackle.sgColor
#check @ConwayThrackle.subdividedGridColoring
#check @ConwayThrackle.subdividedGrid_isBipartite
#check @ConwayThrackle.sgEdgeSet
#check @ConwayThrackle.card_edges_subdividedGrid
#check @ConwayThrackle.subdividedGrid_unique_common_sub
#check @ConwayThrackle.subdividedGrid_girth_ge_eight
#check @ConwayThrackle.subdividedGridOctagon
#check @ConwayThrackle.subdividedGrid_hasSimpleCycle_eight

#print axioms ConwayThrackle.HasSimpleCycle
#print axioms ConwayThrackle.even_of_coloring_two_cycle
#print axioms ConwayThrackle.cycNext_ne_self_of_ge_two
#print axioms ConwayThrackle.cycNext_cycNext_ne_self_of_ge_three
#print axioms ConwayThrackle.cycPrev_ne_cycNext_of_ge_three
#print axioms ConwayThrackle.HDVert
#print axioms ConwayThrackle.card_hdVert
#print axioms ConwayThrackle.hexStepAdjBool
#print axioms ConwayThrackle.hexDecAdjBool
#print axioms ConwayThrackle.hexDecAdjBool_symm
#print axioms ConwayThrackle.hexDecAdjBool_irrefl
#print axioms ConwayThrackle.HexDecGrid
#print axioms ConwayThrackle.instDecidableRelHexDecGrid
#print axioms ConwayThrackle.hexDecGrid_adj_iff
#print axioms ConwayThrackle.hdColor
#print axioms ConwayThrackle.hdColor_ne_of_adj
#print axioms ConwayThrackle.hexDecColoring
#print axioms ConwayThrackle.hexDecGrid_isBipartite
#print axioms ConwayThrackle.hdHexEdges
#print axioms ConwayThrackle.hdHorizEdges
#print axioms ConwayThrackle.hdVertEdges
#print axioms ConwayThrackle.card_hdHexEdges
#print axioms ConwayThrackle.card_hdHorizEdges
#print axioms ConwayThrackle.card_hdVertEdges
#print axioms ConwayThrackle.hexDecGrid_edgeFinset_eq_union
#print axioms ConwayThrackle.card_edges_hexDecGrid
#print axioms ConwayThrackle.hexDecGrid_asymptotic_law
#print axioms ConwayThrackle.no_four_cycle_in_fin6
#print axioms ConwayThrackle.exists_step_into_and_out_of_max
#print axioms ConwayThrackle.hdOffset
#print axioms ConwayThrackle.hdPot
#print axioms ConwayThrackle.hdPot_unique_down_neighbor
#print axioms ConwayThrackle.exists_deg2_hex_vert_on_cycle
#print axioms ConwayThrackle.hexDecGrid_cycle_dichotomy
#print axioms ConwayThrackle.hexDecGrid_no_cycle_le_nine_ne_six
#print axioms ConwayThrackle.hexDecGrid_no_c3
#print axioms ConwayThrackle.hexDecGrid_no_c4
#print axioms ConwayThrackle.hexDecGrid_no_c8
#print axioms ConwayThrackle.hexDecSiteVert
#print axioms ConwayThrackle.hexDecGrid_hasSimpleCycle_six
#print axioms ConwayThrackle.hexDecSiteCycles_disjoint
#print axioms ConwayThrackle.hexDecPlaquette
#print axioms ConwayThrackle.hexDecGrid_hasSimpleCycle_ten
#print axioms ConwayThrackle.hexDecGrid_calibration_r2_r3
#print axioms ConwayThrackle.SGVert
#print axioms ConwayThrackle.card_sgVert
#print axioms ConwayThrackle.subdividedGridAdjBool
#print axioms ConwayThrackle.subdividedGridAdjBool_symm
#print axioms ConwayThrackle.subdividedGridAdjBool_irrefl
#print axioms ConwayThrackle.SubdividedGrid
#print axioms ConwayThrackle.instDecidableRelSubdividedGrid
#print axioms ConwayThrackle.sgColor
#print axioms ConwayThrackle.subdividedGridColoring
#print axioms ConwayThrackle.subdividedGrid_isBipartite
#print axioms ConwayThrackle.sgEdgeSet
#print axioms ConwayThrackle.card_edges_subdividedGrid
#print axioms ConwayThrackle.subdividedGrid_unique_common_sub
#print axioms ConwayThrackle.subdividedGrid_girth_ge_eight
#print axioms ConwayThrackle.subdividedGridOctagon
#print axioms ConwayThrackle.subdividedGrid_hasSimpleCycle_eight

-- 4. Theorems 2.1, 3.1, 3.2 & 3.3: Scoppetto F_2 Factorization, Bicyclic Parity/Face-Data/Census, Doubling Parameter Identities, & Quasi DCEL Witnesses (`BicyclicAndF2.lean`)
#check @ConwayThrackle.DisjointEdgePairSubtype
#check @ConwayThrackle.card_disjointEdgePairSubtype
#check @ConwayThrackle.scoppettoBv
#check @ConwayThrackle.scoppettoBc
#check @ConwayThrackle.scoppettoB
#check @ConwayThrackle.scoppettoJ
#check @ConwayThrackle.edgeDegSum
#check @ConwayThrackle.edgeDegSum_mk
#check @ConwayThrackle.scoppettoD
#check @ConwayThrackle.sum_ite_one_zero_zmod2
#check @ConwayThrackle.card_disjointEdgePairs_containing
#check @ConwayThrackle.scoppetto_B_transpose_mul_B
#check @ConwayThrackle.scoppetto_rank_le
#check @ConwayThrackle.scoppetto_rank_le_min
#check @ConwayThrackle.c4Edges
#check @ConwayThrackle.c4Graph
#check @ConwayThrackle.k4Graph
#check @ConwayThrackle.k5Graph
#check @ConwayThrackle.k33Edges
#check @ConwayThrackle.k33Graph
#check @ConwayThrackle.scoppetto_nonvacuity_c4_k4_k5_k33
#check @ConwayThrackle.odd_mul_odd_mod_two
#check @ConwayThrackle.odd_odd_dumbbell_crossing_obstruction
#check @ConwayThrackle.c3_disjoint_c3_obstructed
#check @ConwayThrackle.BicyclicParam
#check @ConwayThrackle.BicyclicParam.numVerts
#check @ConwayThrackle.BicyclicParam.numEdges
#check @ConwayThrackle.BicyclicParam.ValidC4Free
#check @ConwayThrackle.BicyclicParam.isOddOddProperDumbbell
#check @ConwayThrackle.bicyclic_complementary_cellular_realization
#check @ConwayThrackle.enumerateBicyclicCandidates
#check @ConwayThrackle.bicyclic_census_n5_to_10
#check @ConwayThrackle.conway_doubling_deficit_invariance
#check @ConwayThrackle.conwayDoubleWedge_odd_odd
#check @ConwayThrackle.conwayDoubleWedge_odd_even
#check @ConwayThrackle.conwayDoubleTheta_laws
#check @ConwayThrackle.quasi_thrackle_excess_ge_two
#check @ConwayThrackle.bowtieEdges
#check @ConwayThrackle.bowtieGraph
#check @ConwayThrackle.card_edges_bowtieGraph
#check @ConwayThrackle.crossings_bowtieGraph
#check @ConwayThrackle.bowtieQuasiDCEL
#check @ConwayThrackle.check_bowtieQuasiDCEL
#check @ConwayThrackle.bowtie_quasi_thrackle_delta_two
#check @ConwayThrackle.theta333Edges
#check @ConwayThrackle.theta333Graph
#check @ConwayThrackle.card_edges_theta333Graph
#check @ConwayThrackle.crossings_theta333Graph
#check @ConwayThrackle.theta333QuasiDCEL
#check @ConwayThrackle.check_theta333QuasiDCEL
#check @ConwayThrackle.theta333_quasi_thrackle_delta_two

#print axioms ConwayThrackle.DisjointEdgePairSubtype
#print axioms ConwayThrackle.card_disjointEdgePairSubtype
#print axioms ConwayThrackle.scoppettoBv
#print axioms ConwayThrackle.scoppettoBc
#print axioms ConwayThrackle.scoppettoB
#print axioms ConwayThrackle.scoppettoJ
#print axioms ConwayThrackle.edgeDegSum
#print axioms ConwayThrackle.edgeDegSum_mk
#print axioms ConwayThrackle.scoppettoD
#print axioms ConwayThrackle.sum_ite_one_zero_zmod2
#print axioms ConwayThrackle.card_disjointEdgePairs_containing
#print axioms ConwayThrackle.scoppetto_B_transpose_mul_B
#print axioms ConwayThrackle.scoppetto_rank_le
#print axioms ConwayThrackle.scoppetto_rank_le_min
#print axioms ConwayThrackle.c4Edges
#print axioms ConwayThrackle.c4Graph
#print axioms ConwayThrackle.k4Graph
#print axioms ConwayThrackle.k5Graph
#print axioms ConwayThrackle.k33Edges
#print axioms ConwayThrackle.k33Graph
#print axioms ConwayThrackle.scoppetto_nonvacuity_c4_k4_k5_k33
#print axioms ConwayThrackle.odd_mul_odd_mod_two
#print axioms ConwayThrackle.odd_odd_dumbbell_crossing_obstruction
#print axioms ConwayThrackle.c3_disjoint_c3_obstructed
#print axioms ConwayThrackle.BicyclicParam
#print axioms ConwayThrackle.BicyclicParam.numVerts
#print axioms ConwayThrackle.BicyclicParam.numEdges
#print axioms ConwayThrackle.BicyclicParam.ValidC4Free
#print axioms ConwayThrackle.BicyclicParam.isOddOddProperDumbbell
#print axioms ConwayThrackle.bicyclic_complementary_cellular_realization
#print axioms ConwayThrackle.enumerateBicyclicCandidates
#print axioms ConwayThrackle.bicyclic_census_n5_to_10
#print axioms ConwayThrackle.conway_doubling_deficit_invariance
#print axioms ConwayThrackle.conwayDoubleWedge_odd_odd
#print axioms ConwayThrackle.conwayDoubleWedge_odd_even
#print axioms ConwayThrackle.conwayDoubleTheta_laws
#print axioms ConwayThrackle.quasi_thrackle_excess_ge_two
#print axioms ConwayThrackle.bowtieEdges
#print axioms ConwayThrackle.bowtieGraph
#print axioms ConwayThrackle.card_edges_bowtieGraph
#print axioms ConwayThrackle.crossings_bowtieGraph
#print axioms ConwayThrackle.bowtieQuasiDCEL
#print axioms ConwayThrackle.check_bowtieQuasiDCEL
#print axioms ConwayThrackle.bowtie_quasi_thrackle_delta_two
#print axioms ConwayThrackle.theta333Edges
#print axioms ConwayThrackle.theta333Graph
#print axioms ConwayThrackle.card_edges_theta333Graph
#print axioms ConwayThrackle.crossings_theta333Graph
#print axioms ConwayThrackle.theta333QuasiDCEL
#print axioms ConwayThrackle.check_theta333QuasiDCEL
#print axioms ConwayThrackle.theta333_quasi_thrackle_delta_two

-- Modules added for the Draft 1 claims (each line must report a subset of
-- [propext, Classical.choice, Quot.sound]).
-- `PaperDraft1.lean`
#print axioms ConwayThrackle.LoadedEmbedding
#print axioms ConwayThrackle.loadedCharge
#print axioms ConwayThrackle.loadedCharge_sum_le
#print axioms ConwayThrackle.paper_loaded_bound
#print axioms ConwayThrackle.paper_charge_21_16
#print axioms ConwayThrackle.paper_charge_13_10
#print axioms ConwayThrackle.paper_charge_9_7
#print axioms ConwayThrackle.paper_face_charge
#print axioms ConwayThrackle.paper_word_loads
#print axioms ConwayThrackle.paper_f2_identity
#print axioms ConwayThrackle.loadedWitnessRP2
#print axioms ConwayThrackle.sanity_loadedWitness_faces

-- `Interface.lean`
#print axioms ConwayThrackle.MinDegreeTwo
#print axioms ConwayThrackle.IsCycleGraph
#print axioms ConwayThrackle.TwelveVertexProperty
#print axioms ConwayThrackle.theta248Edges
#print axioms ConwayThrackle.theta248Graph
#print axioms ConwayThrackle.db662Edges
#print axioms ConwayThrackle.db662Graph
#print axioms ConwayThrackle.card_edges_theta248Graph
#print axioms ConwayThrackle.card_edges_db662Graph
#print axioms ConwayThrackle.cycNext_eq_add_one
#print axioms ConwayThrackle.hasSimpleCycle_iff_isContained
#print axioms ConwayThrackle.GraphPath
#print axioms ConwayThrackle.GraphCycle
#print axioms ConwayThrackle.GraphCycle.hasSimpleCycle
#print axioms ConwayThrackle.HasThetaIn
#print axioms ConwayThrackle.HasEightIn
#print axioms ConwayThrackle.HasDumbbellIn
#print axioms ConwayThrackle.BicyclicWitness
#print axioms ConwayThrackle.NoDoubleGap
#print axioms ConwayThrackle.FaceSystem
#print axioms ConwayThrackle.FaceSystem.Pos
#print axioms ConwayThrackle.FaceSystem.sideEdge
#print axioms ConwayThrackle.FaceSystem.across
#print axioms ConwayThrackle.FaceSystem.word
#print axioms ConwayThrackle.FaceSystem.load
#print axioms ConwayThrackle.CellularFaceWalks
#print axioms ConwayThrackle.SimonLemmaS
#print axioms ConwayThrackle.ThrackleSetting
#print axioms ConwayThrackle.PammerTheoremP
#print axioms ConwayThrackle.SimonNoFourCycle
#print axioms ConwayThrackle.SimonEmbedding

-- `Loads3.lean`
#print axioms ConwayThrackle.three_mul_runStarts_le_nonSix
#print axioms ConwayThrackle.load_le_four_of_eq_ten
#print axioms ConwayThrackle.load_le_three_of_eq_ten
#print axioms ConwayThrackle.load_le_six_of_eq_twelve
#print axioms ConwayThrackle.load_le_sub_four
#print axioms ConwayThrackle.load3_le_two_of_eq_ten
#print axioms ConwayThrackle.load3_le_six_of_eq_twelve
#print axioms ConwayThrackle.load3_le_sub_six
#print axioms ConwayThrackle.paper_word_loads3
#print axioms ConwayThrackle.decagonGap3Word
#print axioms ConwayThrackle.decagonGap3Word_sharp

-- `FacialWords.lean`
#print axioms ConwayThrackle.cycShift_congr
#print axioms ConwayThrackle.cycShift_mod
#print axioms ConwayThrackle.cycShift_add_self
#print axioms ConwayThrackle.cycShift_inj
#print axioms ConwayThrackle.cycShift_surj
#print axioms ConwayThrackle.cycShift_prev_succ
#print axioms ConwayThrackle.cyc_forall_of_prev
#print axioms ConwayThrackle.cyc_edge_injective
#print axioms ConwayThrackle.card_inter_edges_lt
#print axioms ConwayThrackle.copy_of_edgeList
#print axioms ConwayThrackle.thetaHexIndex
#print axioms ConwayThrackle.thetaHexIndex_inj
#print axioms ConwayThrackle.theta_of_hex_path
#print axioms ConwayThrackle.db662_of_hexes
#print axioms ConwayThrackle.CellularFaceWalks.vset
#print axioms ConwayThrackle.CellularFaceWalks.eset
#print axioms ConwayThrackle.CellularFaceWalks.mem_vset
#print axioms ConwayThrackle.CellularFaceWalks.mem_eset
#print axioms ConwayThrackle.CellularFaceWalks.walk_mem_vset
#print axioms ConwayThrackle.CellularFaceWalks.sideEdge_mem_eset
#print axioms ConwayThrackle.CellularFaceWalks.walk_mem_sideEdge
#print axioms ConwayThrackle.CellularFaceWalks.walk_prev_mem_sideEdge
#print axioms ConwayThrackle.CellularFaceWalks.mem_vset_of_mem_eset
#print axioms ConwayThrackle.CellularFaceWalks.adj_walk_prev
#print axioms ConwayThrackle.CellularFaceWalks.adj_walk_next
#print axioms ConwayThrackle.CellularFaceWalks.card_vset
#print axioms ConwayThrackle.CellularFaceWalks.card_eset
#print axioms ConwayThrackle.CellularFaceWalks.opp_injective
#print axioms ConwayThrackle.CellularFaceWalks.across_opp
#print axioms ConwayThrackle.CellularFaceWalks.word_eq_true
#print axioms ConwayThrackle.CellularFaceWalks.sideEdge_mem_eset_across
#print axioms ConwayThrackle.CellularFaceWalks.across_eq_of_sideEdge_mem_eset
#print axioms ConwayThrackle.CellularFaceWalks.sideEdge_not_mem_eset
#print axioms ConwayThrackle.CellularFaceWalks.hasSimpleCycle_face
#print axioms ConwayThrackle.CellularFaceWalks.handshake
#print axioms ConwayThrackle.HexRep
#print axioms ConwayThrackle.HexRep.reflect
#print axioms ConwayThrackle.HexRep.follow
#print axioms ConwayThrackle.SimonLemmaS.eq_of_hex_common
#print axioms ConwayThrackle.SimonLemmaS.across_ne_self_of_hex
#print axioms ConwayThrackle.SimonLemmaS.deg_across_hex_ge_ten
#print axioms ConwayThrackle.SimonLemmaS.exists_hexRep
#print axioms ConwayThrackle.SimonLemmaS.hexPair_cards
#print axioms ConwayThrackle.SimonLemmaS.no_extra_edge
#print axioms ConwayThrackle.SimonLemmaS.hex_face_counting
#print axioms ConwayThrackle.SimonLemmaS.twelve_contra
#print axioms ConwayThrackle.SimonLemmaS.across_eq_of_six_six
#print axioms ConwayThrackle.SimonLemmaS.across_run
#print axioms ConwayThrackle.SimonLemmaS.maxRun_six
#print axioms ConwayThrackle.SimonLemmaS.noUnitGap
#print axioms ConwayThrackle.SimonLemmaS.maxRun_two_of_ten
#print axioms ConwayThrackle.SimonLemmaS.theta_of_run
#print axioms ConwayThrackle.SimonLemmaS.dbl_gap_core
#print axioms ConwayThrackle.SimonLemmaS.noDoubleGap
#print axioms ConwayThrackle.deg_ne_eight_of_c8free
#print axioms ConwayThrackle.six_balance_eq
#print axioms ConwayThrackle.CellularFaceWalks.toLoaded
#print axioms ConwayThrackle.paper_words
#print axioms ConwayThrackle.core_bounds

-- `RankExact.lean`
#print axioms ConwayThrackle.finrank_range_eq_of_ker_eq
#print axioms ConwayThrackle.zmod2_eq_of_add_eq_zero
#print axioms ConwayThrackle.zmod2_add_self
#print axioms ConwayThrackle.sumRestrictMap
#print axioms ConwayThrackle.sumRestrictMap_apply
#print axioms ConwayThrackle.diffMap
#print axioms ConwayThrackle.diffMap_apply
#print axioms ConwayThrackle.SameParity
#print axioms ConwayThrackle.sameParityCount
#print axioms ConwayThrackle.scoppettoDiagEntry
#print axioms ConwayThrackle.scoppettoD_eq_diagonal
#print axioms ConwayThrackle.scoppettoDiagEntry_eq_one_iff
#print axioms ConwayThrackle.scoppettoDiagEntry_eq_zero_iff
#print axioms ConwayThrackle.jid_mulVec_apply
#print axioms ConwayThrackle.mem_ker_jid_iff
#print axioms ConwayThrackle.not_sameParity_of_count_eq_zero
#print axioms ConwayThrackle.rank_JID_of_pos
#print axioms ConwayThrackle.rank_JID_of_zero_odd
#print axioms ConwayThrackle.rank_JID_of_zero_even
#print axioms ConwayThrackle.rank_JID
#print axioms ConwayThrackle.disjointEdgeGraph
#print axioms ConwayThrackle.instDecidableRelDisjointEdgeGraph
#print axioms ConwayThrackle.disjointEdgeGraph_adj
#print axioms ConwayThrackle.componentIncidence
#print axioms ConwayThrackle.componentIndicatorMap
#print axioms ConwayThrackle.connectedComponentMk_disjointEdgeGraph_surjective
#print axioms ConwayThrackle.componentIndicatorMap_injective
#print axioms ConwayThrackle.card_components_le
#print axioms ConwayThrackle.componentIncidence_mulVec
#print axioms ConwayThrackle.scoppettoBc_mulVec_pair
#print axioms ConwayThrackle.scoppettoBc_mulVec_eq_zero_iff
#print axioms ConwayThrackle.eq_of_disjointEdgeGraph_walk
#print axioms ConwayThrackle.scoppettoBc_mulVec_eq_zero_iff_exists
#print axioms ConwayThrackle.scoppettoB_mulVec_inl
#print axioms ConwayThrackle.scoppettoB_mulVec_inr
#print axioms ConwayThrackle.ker_scoppettoB
#print axioms ConwayThrackle.rank_B_add_card_components
#print axioms ConwayThrackle.rank_B_eq
#print axioms ConwayThrackle.sum_scoppettoBv
#print axioms ConwayThrackle.componentIncidence_mulVec_one
#print axioms ConwayThrackle.componentIncidence_apply_of_subsingleton
#print axioms ConwayThrackle.card_components_of_connected
#print axioms ConwayThrackle.rank_componentIncidence_of_connected
#print axioms ConwayThrackle.rank_B_of_connected
#print axioms ConwayThrackle.paper_rank
#print axioms ConwayThrackle.sameParityCount_c4
#print axioms ConwayThrackle.sameParityCount_k5
#print axioms ConwayThrackle.sameParityCount_k33
#print axioms ConwayThrackle.rank_JID_examples

-- `Reduce.lean`
#print axioms ConwayThrackle.edgesIn
#print axioms ConwayThrackle.degIn
#print axioms ConwayThrackle.restrictTo
#print axioms ConwayThrackle.restrictTo_adj
#print axioms ConwayThrackle.edgeFinset_restrictTo
#print axioms ConwayThrackle.degree_restrictTo
#print axioms ConwayThrackle.degree_restrictTo_of_notMem
#print axioms ConwayThrackle.two_mul_edgesIn
#print axioms ConwayThrackle.degIn_le
#print axioms ConwayThrackle.two_mul_edgesIn_le
#print axioms ConwayThrackle.degIn_erase
#print axioms ConwayThrackle.edgesIn_erase
#print axioms ConwayThrackle.edgesIn_split
#print axioms ConwayThrackle.hasSimpleCycle_four
#print axioms ConwayThrackle.edgesIn_le_four
#print axioms ConwayThrackle.minDegreeTwo_induce
#print axioms ConwayThrackle.not_isCycleGraph_induce
#print axioms ConwayThrackle.exists_split_of_not_connected
#print axioms ConwayThrackle.small_bound
#print axioms ConwayThrackle.main_bound
#print axioms ConwayThrackle.reduce_core
#print axioms ConwayThrackle.natCard_edgeSet_induce
#print axioms ConwayThrackle.edgesIn_univ
#print axioms ConwayThrackle.paper_reduce

-- `MainBounds.lean`
#print axioms ConwayThrackle.coreChi
#print axioms ConwayThrackle.twelveVertexProperty_of_pammer
#print axioms ConwayThrackle.paper_core
#print axioms ConwayThrackle.coreChi_ge_one
#print axioms ConwayThrackle.rat_bound_of_core
#print axioms ConwayThrackle.nat_bound_of_rat
#print axioms ConwayThrackle.free_of_isContained
#print axioms ConwayThrackle.bound_of_core_class
#print axioms ConwayThrackle.paper_c8
#print axioms ConwayThrackle.paper_theta

-- `Claims.lean`
#print axioms ConwayThrackle.theta248
#print axioms ConwayThrackle.dumbbell662
#print axioms ConwayThrackle.theta248_adj_iff
#print axioms ConwayThrackle.dumbbell662_adj_iff
#print axioms ConwayThrackle.theta248_eq
#print axioms ConwayThrackle.dumbbell662_eq
#print axioms ConwayThrackle.prop_f2
#print axioms ConwayThrackle.prop_rank
#print axioms ConwayThrackle.lem_loads
#print axioms ConwayThrackle.lem_loads3
#print axioms ConwayThrackle.lem_charge
#print axioms ConwayThrackle.cor_charge
#print axioms ConwayThrackle.lem_words
#print axioms ConwayThrackle.prop_core
#print axioms ConwayThrackle.lem_reduce
#print axioms ConwayThrackle.thm_c8
#print axioms ConwayThrackle.thm_theta

-- `Witnesses.lean`
#print axioms ConwayThrackle.emptyThrackle
#print axioms ConwayThrackle.allThrackle
#print axioms ConwayThrackle.free_bot_of_adj
#print axioms ConwayThrackle.natCard_edgeSet_eq_zero_of_empty
#print axioms ConwayThrackle.pammer_emptyThrackle
#print axioms ConwayThrackle.cycleGraph_adj_zero_one
#print axioms ConwayThrackle.noFourCycle_emptyThrackle
#print axioms ConwayThrackle.embedding_emptyThrackle
#print axioms ConwayThrackle.emptyThrackle_bot
#print axioms ConwayThrackle.emptyThrackle_not_top
#print axioms ConwayThrackle.cycleGraph_free_bot
#print axioms ConwayThrackle.theta248_adj_zero_two
#print axioms ConwayThrackle.theta248_not_adj_zero_one
#print axioms ConwayThrackle.dumbbell662_adj_zero_one
#print axioms ConwayThrackle.dumbbell662_not_adj_zero_two
#print axioms ConwayThrackle.top4_card_edgeSet
#print axioms ConwayThrackle.top4_connected
#print axioms ConwayThrackle.top4_minDegreeTwo
#print axioms ConwayThrackle.top4_not_isCycleGraph
#print axioms ConwayThrackle.not_pammer_allThrackle
#print axioms ConwayThrackle.not_noFourCycle_allThrackle
#print axioms ConwayThrackle.top4_no_embedding
#print axioms ConwayThrackle.not_embedding_allThrackle
#print axioms ConwayThrackle.top3_isCycleGraph
#print axioms ConwayThrackle.bot1_not_minDegreeTwo
#print axioms ConwayThrackle.bot1_not_isCycleGraph
#print axioms ConwayThrackle.twelveVertexProperty_bot
#print axioms ConwayThrackle.top4_not_twelveVertexProperty
#print axioms ConwayThrackle.c7Graph
#print axioms ConwayThrackle.c7Faces
#print axioms ConwayThrackle.c7Faces_sideEdge_mem
#print axioms ConwayThrackle.c7Faces_opp_opp
#print axioms ConwayThrackle.c7Faces_opp_ne
#print axioms ConwayThrackle.c7Faces_sideEdge_opp
#print axioms ConwayThrackle.c7Faces_two_sides
#print axioms ConwayThrackle.c7Faces_covers_adj
#print axioms ConwayThrackle.c7_card_edgeSet
#print axioms ConwayThrackle.c7Walks
#print axioms ConwayThrackle.c7Walks_deg
#print axioms ConwayThrackle.c7Faces_no_return
#print axioms ConwayThrackle.simonLemmaS_c7Walks
#print axioms ConwayThrackle.c7Tail
#print axioms ConwayThrackle.c7Tail_comm
#print axioms ConwayThrackle.c7Tail_mem
#print axioms ConwayThrackle.c7Tail_inj
#print axioms ConwayThrackle.c7TailSym
#print axioms ConwayThrackle.twelveVertexProperty_c7
#print axioms ConwayThrackle.c7Walks_word
#print axioms ConwayThrackle.emptyWalks
#print axioms ConwayThrackle.simonLemmaS_emptyWalks
#print axioms ConwayThrackle.zmod2_ne_add_one
#print axioms ConwayThrackle.emptyThrackle_core_vacuous

-- 3. Subgraphs with two cycles, the brick wall and the families `G₂₁(r)`, `G₁₃(r)`
-- `ConwayThrackle/Bicyclic.lean`
#print axioms ConwayThrackle.GraphPath.liftLE
#print axioms ConwayThrackle.GraphCycle.liftLE
#print axioms ConwayThrackle.bicyclicWitness_mono
#print axioms ConwayThrackle.BicyclicProof.isChain_append_getElem_mod
#print axioms ConwayThrackle.BicyclicProof.nodup_cons_append_singleton
#print axioms ConwayThrackle.BicyclicProof.exists_maximal_list
#print axioms ConwayThrackle.GraphPath.ofList
#print axioms ConwayThrackle.GraphPath.ofEnds
#print axioms ConwayThrackle.GraphPath.ofEnds_vert_zero
#print axioms ConwayThrackle.GraphPath.ofEnds_vert_last
#print axioms ConwayThrackle.GraphPath.ofEnds_vert_mem
#print axioms ConwayThrackle.GraphPath.ofEnds_eq_zero
#print axioms ConwayThrackle.GraphPath.ofEnds_eq_last
#print axioms ConwayThrackle.GraphPath.ofEnds_inter
#print axioms ConwayThrackle.GraphCycle.ofList
#print axioms ConwayThrackle.GraphCycle.ofList_vert_zero
#print axioms ConwayThrackle.GraphCycle.ofList_vert_mem
#print axioms ConwayThrackle.GraphCycle.ofList_eq_zero
#print axioms ConwayThrackle.GraphCycle.ofList_mem_range
#print axioms ConwayThrackle.BicyclicProof.hasThetaIn_ofEnds
#print axioms ConwayThrackle.BicyclicProof.hasEightIn_ofList
#print axioms ConwayThrackle.BicyclicProof.hasDumbbellIn_ofList
#print axioms ConwayThrackle.BicyclicProof.hasThetaIn_of_cycle_ear
#print axioms ConwayThrackle.BicyclicProof.rotate_cycle_list
#print axioms ConwayThrackle.BicyclicProof.exists_cycle_list
#print axioms ConwayThrackle.BicyclicProof.bicyclic_of_ear
#print axioms ConwayThrackle.BicyclicProof.bicyclic_or_isolated
#print axioms ConwayThrackle.BicyclicProof.card_touching_le
#print axioms ConwayThrackle.BicyclicProof.fromEdgeSet_adj_iff
#print axioms ConwayThrackle.BicyclicProof.bicyclic_core
#print axioms ConwayThrackle.bicyclic_of_card_lt
#print axioms ConwayThrackle.paper_bicyclic
#print axioms ConwayThrackle.GraphPath.vert_congr
#print axioms ConwayThrackle.GraphPath.adj_succ
#print axioms ConwayThrackle.BicyclicProof.twoPathsVert
#print axioms ConwayThrackle.BicyclicProof.twoPathsVert_of_le
#print axioms ConwayThrackle.BicyclicProof.twoPathsVert_of_lt
#print axioms ConwayThrackle.BicyclicProof.twoPaths_one_le
#print axioms ConwayThrackle.BicyclicProof.twoPathsVert_injective
#print axioms ConwayThrackle.BicyclicProof.twoPathsVert_adj
#print axioms ConwayThrackle.GraphCycle.ofTwoPaths
#print axioms ConwayThrackle.GraphCycle.ofTwoPaths_mem_range
#print axioms ConwayThrackle.theta_card_vertices
#print axioms ConwayThrackle.HasThetaIn.exists_cycles
-- `ConwayThrackle/FamilyG21.lean`
#print axioms ConwayThrackle.G21Fam.WallPt
#print axioms ConwayThrackle.G21Fam.instDecidableWallPt
#print axioms ConwayThrackle.G21Fam.wallPt_between
#print axioms ConwayThrackle.G21Fam.port
#print axioms ConwayThrackle.G21Fam.port_of_true
#print axioms ConwayThrackle.G21Fam.port_of_false
#print axioms ConwayThrackle.G21Fam.port_cases
#print axioms ConwayThrackle.G21Fam.port_lt
#print axioms ConwayThrackle.G21Fam.port_valid
#print axioms ConwayThrackle.G21Fam.port_even
#print axioms ConwayThrackle.G21Fam.BWVert
#print axioms ConwayThrackle.G21Fam.vx
#print axioms ConwayThrackle.G21Fam.vy
#print axioms ConwayThrackle.G21Fam.vk
#print axioms ConwayThrackle.G21Fam.wallPt_v
#print axioms ConwayThrackle.G21Fam.vk_cases
#print axioms ConwayThrackle.G21Fam.vk_lt
#print axioms ConwayThrackle.G21Fam.bw_ext
#print axioms ConwayThrackle.G21Fam.mkV
#print axioms ConwayThrackle.G21Fam.vx_mkV
#print axioms ConwayThrackle.G21Fam.vy_mkV
#print axioms ConwayThrackle.G21Fam.vk_mkV
#print axioms ConwayThrackle.G21Fam.attV
#print axioms ConwayThrackle.G21Fam.ptV
#print axioms ConwayThrackle.G21Fam.BWAdj
#print axioms ConwayThrackle.G21Fam.instDecidableBWAdj
#print axioms ConwayThrackle.G21Fam.BWAdj.symm'
#print axioms ConwayThrackle.G21Fam.BWAdj.irrefl'
#print axioms ConwayThrackle.G21Fam.blowWall
#print axioms ConwayThrackle.G21Fam.instDecidableRelBlowWall
#print axioms ConwayThrackle.G21Fam.blowWall_adj
#print axioms ConwayThrackle.G21Fam.adj_mk
#print axioms ConwayThrackle.G21Fam.blown21
#print axioms ConwayThrackle.G21Fam.blown21_iff
#print axioms ConwayThrackle.G21Fam.blown21_white
#print axioms ConwayThrackle.brickWall
#print axioms ConwayThrackle.G21Vert
#print axioms ConwayThrackle.G21
#print axioms ConwayThrackle.G21Fam.card_subtype_add_two
#print axioms ConwayThrackle.G21Fam.WallPts
#print axioms ConwayThrackle.G21Fam.MarkedPts
#print axioms ConwayThrackle.G21Fam.card_WallPts
#print axioms ConwayThrackle.G21Fam.bwEnum
#print axioms ConwayThrackle.G21Fam.bwEnum_injective
#print axioms ConwayThrackle.G21Fam.bwEnum_surjective
#print axioms ConwayThrackle.G21Fam.card_BWVert
#print axioms ConwayThrackle.G21Fam.blown_mem_even
#print axioms ConwayThrackle.G21Fam.blown_mem_odd
#print axioms ConwayThrackle.G21Fam.blownEnum
#print axioms ConwayThrackle.G21Fam.blownEnum_injective
#print axioms ConwayThrackle.G21Fam.blownEnum_surjective
#print axioms ConwayThrackle.G21Fam.card_marked21
#print axioms ConwayThrackle.card_G21Vert_all
#print axioms ConwayThrackle.card_G21Vert
#print axioms ConwayThrackle.G21Fam.card_marked_false
#print axioms ConwayThrackle.card_brickWallVert
#print axioms ConwayThrackle.G21Fam.HorizIdx
#print axioms ConwayThrackle.G21Fam.card_HorizIdx
#print axioms ConwayThrackle.G21Fam.hexE
#print axioms ConwayThrackle.G21Fam.horE
#print axioms ConwayThrackle.G21Fam.wallPt_vert_low
#print axioms ConwayThrackle.G21Fam.wallPt_vert_high
#print axioms ConwayThrackle.G21Fam.verE
#print axioms ConwayThrackle.G21Fam.sym2_eq_of_eq
#print axioms ConwayThrackle.G21Fam.hexE_mem
#print axioms ConwayThrackle.G21Fam.horE_mem
#print axioms ConwayThrackle.G21Fam.verE_mem
#print axioms ConwayThrackle.G21Fam.edgeFinset_blowWall
#print axioms ConwayThrackle.G21Fam.hexE_injective
#print axioms ConwayThrackle.G21Fam.horE_injective
#print axioms ConwayThrackle.G21Fam.verE_injective
#print axioms ConwayThrackle.G21Fam.disjoint_hex_hor
#print axioms ConwayThrackle.G21Fam.disjoint_hexhor_ver
#print axioms ConwayThrackle.G21Fam.card_edges_blowWall
#print axioms ConwayThrackle.card_edges_G21
#print axioms ConwayThrackle.card_edges_brickWall
#print axioms ConwayThrackle.G21_calibration
#print axioms ConwayThrackle.G21Fam.bwColor
#print axioms ConwayThrackle.G21Fam.bwColor_ne
#print axioms ConwayThrackle.G21Fam.bwColoring
#print axioms ConwayThrackle.G21Fam.isBipartite_blowWall
#print axioms ConwayThrackle.G21Fam.adj_right
#print axioms ConwayThrackle.G21Fam.adj_left
#print axioms ConwayThrackle.G21Fam.adj_up
#print axioms ConwayThrackle.G21Fam.adj_down
#print axioms ConwayThrackle.G21Fam.minDegreeTwo_blowWall
#print axioms ConwayThrackle.G21Fam.reach_hex_aux
#print axioms ConwayThrackle.G21Fam.reach_hex
#print axioms ConwayThrackle.G21Fam.reach_right
#print axioms ConwayThrackle.G21Fam.reach_up
#print axioms ConwayThrackle.G21Fam.reach_line
#print axioms ConwayThrackle.G21Fam.reach_line'
#print axioms ConwayThrackle.G21Fam.connected_blowWall
#print axioms ConwayThrackle.isBipartite_G21
#print axioms ConwayThrackle.minDegreeTwo_G21
#print axioms ConwayThrackle.connected_G21
#print axioms ConwayThrackle.tendsto_G21
#print axioms ConwayThrackle.G21Fam.exists_cross
#print axioms ConwayThrackle.G21Fam.card_cross_ge
#print axioms ConwayThrackle.G21Fam.cyc_no_rev
#print axioms ConwayThrackle.G21Fam.cyc_prev_ne_next
#print axioms ConwayThrackle.G21Fam.adj_cases
#print axioms ConwayThrackle.G21Fam.lip_x
#print axioms ConwayThrackle.G21Fam.lip_y
#print axioms ConwayThrackle.G21Fam.edge_eq
#print axioms ConwayThrackle.G21Fam.odd_nbr
#print axioms ConwayThrackle.G21Fam.same_pt_hex
#print axioms ConwayThrackle.G21Fam.marked_ext
#print axioms ConwayThrackle.G21Fam.cross_x
#print axioms ConwayThrackle.G21Fam.cross_y
#print axioms ConwayThrackle.G21Fam.steps_count
#print axioms ConwayThrackle.G21Fam.cyc_no_rev_pt
#print axioms ConwayThrackle.G21Fam.cyc_black_corner
#print axioms ConwayThrackle.G21Fam.pick_row
#print axioms ConwayThrackle.G21Fam.step_up
#print axioms ConwayThrackle.G21Fam.step_down
#print axioms ConwayThrackle.G21Fam.step_horiz
#print axioms ConwayThrackle.G21Fam.cyc_one_line
#print axioms ConwayThrackle.G21Fam.cyc_vert_pair
#print axioms ConwayThrackle.G21Fam.cyc_column_pair
#print axioms ConwayThrackle.G21Fam.cyc_two_lines
#print axioms ConwayThrackle.G21Fam.cycle_cases
#print axioms ConwayThrackle.G21Fam.blown_visit
#print axioms ConwayThrackle.G21Fam.InBrick
#print axioms ConwayThrackle.G21Fam.hbl_false
#print axioms ConwayThrackle.G21Fam.bw0_eq
#print axioms ConwayThrackle.G21Fam.brickWall_cycle_aux
#print axioms ConwayThrackle.brickWall_cycle
#print axioms ConwayThrackle.brickWall_six_cycle
#print axioms ConwayThrackle.G21Fam.brickWall_lem_wall
#print axioms ConwayThrackle.G21Fam.G21_hbl
#print axioms ConwayThrackle.G21Fam.fiber_ge_one
#print axioms ConwayThrackle.G21Fam.fiber_ge_three
#print axioms ConwayThrackle.G21Fam.G21_cycle_aux
#print axioms ConwayThrackle.G21_cycle_ge_ten
#print axioms ConwayThrackle.G21_six_cycle_hexagon
#print axioms ConwayThrackle.G21_no_c4
#print axioms ConwayThrackle.G21_no_c8
#print axioms ConwayThrackle.G21_cycleGraph4_free
#print axioms ConwayThrackle.G21_cycleGraph8_free
#print axioms ConwayThrackle.G21Fam.path_adj
#print axioms ConwayThrackle.G21Fam.idx_cases
#print axioms ConwayThrackle.G21Fam.theta_count
#print axioms ConwayThrackle.G21Fam.twoPathsCyc
#print axioms ConwayThrackle.G21Fam.twoPathsCyc_P
#print axioms ConwayThrackle.G21Fam.twoPathsCyc_Q
#print axioms ConwayThrackle.G21Fam.twoPathsCyc_inj
#print axioms ConwayThrackle.G21Fam.twoPathsCyc_adj
#print axioms ConwayThrackle.G21Fam.cycles_sub
#print axioms ConwayThrackle.G21Fam.eight_count
#print axioms ConwayThrackle.G21Fam.disj_cycles_card
#print axioms ConwayThrackle.G21Fam.path_par
#print axioms ConwayThrackle.G21Fam.vk_even_of_three
#print axioms ConwayThrackle.G21Fam.theta_pair
#print axioms ConwayThrackle.G21Fam.G21_theta_card
#print axioms ConwayThrackle.G21Fam.hex_meet
#print axioms ConwayThrackle.G21Fam.G21_eight_card
#print axioms ConwayThrackle.G21Fam.G21_dumbbell_card
#print axioms ConwayThrackle.G21_witness_card
#print axioms ConwayThrackle.paper_family_G21
-- `ConwayThrackle/FamilyG13.lean`
#print axioms ConwayThrackle.G13Vert
#print axioms ConwayThrackle.G13Vert.equivSum
#print axioms ConwayThrackle.instDecidableEqG13Vert
#print axioms ConwayThrackle.instFintypeG13Vert
#print axioms ConwayThrackle.card_G13Vert_eq
#print axioms ConwayThrackle.card_G13Vert
#print axioms ConwayThrackle.G13Fam.fl
#print axioms ConwayThrackle.G13Fam.fr
#print axioms ConwayThrackle.G13Fam.fl_val
#print axioms ConwayThrackle.G13Fam.fr_val
#print axioms ConwayThrackle.G13Fam.s6
#print axioms ConwayThrackle.G13Fam.p6
#print axioms ConwayThrackle.G13Fam.s6_val
#print axioms ConwayThrackle.G13Fam.p6_val
#print axioms ConwayThrackle.G13Fam.adjB
#print axioms ConwayThrackle.G13Fam.adjB_symm
#print axioms ConwayThrackle.G13Fam.adjB_irrefl
#print axioms ConwayThrackle.G13
#print axioms ConwayThrackle.instDecidableRelG13
#print axioms ConwayThrackle.G13Fam.G13_adj_iff
#print axioms ConwayThrackle.G13Fam.adj_hx_hx
#print axioms ConwayThrackle.G13Fam.adj_hx_la
#print axioms ConwayThrackle.G13Fam.adj_hx_lc
#print axioms ConwayThrackle.G13Fam.adj_hx_ld
#print axioms ConwayThrackle.G13Fam.adj_la_hx
#print axioms ConwayThrackle.G13Fam.adj_la_la
#print axioms ConwayThrackle.G13Fam.adj_lc_hx
#print axioms ConwayThrackle.G13Fam.adj_ld_hx
#print axioms ConwayThrackle.G13Fam.not_adj_la_lc
#print axioms ConwayThrackle.G13Fam.not_adj_la_ld
#print axioms ConwayThrackle.G13Fam.not_adj_lc_la
#print axioms ConwayThrackle.G13Fam.not_adj_lc_lc
#print axioms ConwayThrackle.G13Fam.not_adj_lc_ld
#print axioms ConwayThrackle.G13Fam.not_adj_ld_la
#print axioms ConwayThrackle.G13Fam.not_adj_ld_lc
#print axioms ConwayThrackle.G13Fam.not_adj_ld_ld
#print axioms ConwayThrackle.G13Fam.EdgeIdx
#print axioms ConwayThrackle.G13Fam.edgeOf
#print axioms ConwayThrackle.G13Fam.edgeOf_injective
#print axioms ConwayThrackle.G13Fam.edgeOf_mem
#print axioms ConwayThrackle.G13Fam.exists_edgeOf_hx
#print axioms ConwayThrackle.G13Fam.exists_edgeOf
#print axioms ConwayThrackle.G13Fam.edgeFinset_G13
#print axioms ConwayThrackle.G13Fam.card_edges_G13_eq
#print axioms ConwayThrackle.card_edges_G13
#print axioms ConwayThrackle.G13_calibration
#print axioms ConwayThrackle.G13Fam.col
#print axioms ConwayThrackle.G13Fam.col_ne
#print axioms ConwayThrackle.G13Coloring
#print axioms ConwayThrackle.isBipartite_G13
#print axioms ConwayThrackle.minDegreeTwo_G13
#print axioms ConwayThrackle.G13Fam.reach_in_site
#print axioms ConwayThrackle.G13Fam.reach_site
#print axioms ConwayThrackle.G13Fam.reach_up
#print axioms ConwayThrackle.G13Fam.reach_right
#print axioms ConwayThrackle.G13Fam.reach_sites
#print axioms ConwayThrackle.connected_G13
#print axioms ConwayThrackle.G13_ratio_bounds
#print axioms ConwayThrackle.tendsto_G13
#print axioms ConwayThrackle.G13Fam.cycPos
#print axioms ConwayThrackle.G13Fam.cyc_adj_next
#print axioms ConwayThrackle.G13Fam.cyc_adj_prev
#print axioms ConwayThrackle.G13Fam.cyc_prev_ne_next
#print axioms ConwayThrackle.G13Fam.cycNext_bijective
#print axioms ConwayThrackle.G13Fam.cycPrev_bijective
#print axioms ConwayThrackle.G13Fam.cyc_const
#print axioms ConwayThrackle.G13Fam.even_cut
#print axioms ConwayThrackle.G13Fam.sum_step_eq_sum_pos
#print axioms ConwayThrackle.G13Fam.cyc_no_funnel
#print axioms ConwayThrackle.G13Fam.kind
#print axioms ConwayThrackle.G13Fam.ic
#print axioms ConwayThrackle.G13Fam.jc
#print axioms ConwayThrackle.G13Fam.ev
#print axioms ConwayThrackle.G13Fam.aI
#print axioms ConwayThrackle.G13Fam.bd
#print axioms ConwayThrackle.G13Fam.pi3
#print axioms ConwayThrackle.G13Fam.pj
#print axioms ConwayThrackle.G13Fam.sc
#print axioms ConwayThrackle.G13Fam.kind_le
#print axioms ConwayThrackle.G13Fam.kind_zero
#print axioms ConwayThrackle.G13Fam.aI_le
#print axioms ConwayThrackle.G13Fam.ev_le
#print axioms ConwayThrackle.G13Fam.bd_le
#print axioms ConwayThrackle.G13Fam.aI_kind
#print axioms ConwayThrackle.G13Fam.ev_kind
#print axioms ConwayThrackle.G13Fam.kind_one_split
#print axioms ConwayThrackle.G13Fam.bd_split
#print axioms ConwayThrackle.G13Fam.hex_inner_unique
#print axioms ConwayThrackle.G13Fam.cd_nbr_hex
#print axioms ConwayThrackle.G13Fam.la_inner_unique
#print axioms ConwayThrackle.G13Fam.jflip
#print axioms ConwayThrackle.G13Fam.cd_jflip_one
#print axioms ConwayThrackle.G13Fam.iflip
#print axioms ConwayThrackle.G13Fam.bd_iflip_one
#print axioms ConwayThrackle.G13Fam.lala
#print axioms ConwayThrackle.G13Fam.la_la_one
#print axioms ConwayThrackle.G13Fam.hex_step
#print axioms ConwayThrackle.G13Fam.s1_step
#print axioms ConwayThrackle.G13Fam.s1_move
#print axioms ConwayThrackle.G13Fam.s1_funnel
#print axioms ConwayThrackle.G13Fam.s2_step
#print axioms ConwayThrackle.G13Fam.s2_move
#print axioms ConwayThrackle.G13Fam.s2_funnel
#print axioms ConwayThrackle.G13Fam.s3_step
#print axioms ConwayThrackle.G13Fam.s3_move
#print axioms ConwayThrackle.G13Fam.s3_funnel
#print axioms ConwayThrackle.G13Fam.kcount
#print axioms ConwayThrackle.G13Fam.npCount
#print axioms ConwayThrackle.G13Fam.inCount
#print axioms ConwayThrackle.G13Fam.outCount
#print axioms ConwayThrackle.G13Fam.kcount_total
#print axioms ConwayThrackle.G13Fam.no_two_inner
#print axioms ConwayThrackle.G13Fam.la_side
#print axioms ConwayThrackle.G13Fam.cd_side
#print axioms ConwayThrackle.G13Fam.hexside_le
#print axioms ConwayThrackle.G13Fam.innerside_le
#print axioms ConwayThrackle.G13Fam.kind_ne_of_kcount_zero
#print axioms ConwayThrackle.G13Fam.exists_of_kcount_ne_zero
#print axioms ConwayThrackle.G13Fam.jT
#print axioms ConwayThrackle.G13Fam.cdX
#print axioms ConwayThrackle.G13Fam.iT
#print axioms ConwayThrackle.G13Fam.abT
#print axioms ConwayThrackle.G13Fam.aX
#print axioms ConwayThrackle.G13Fam.eX
#print axioms ConwayThrackle.G13Fam.bdX
#print axioms ConwayThrackle.G13Fam.jcut
#print axioms ConwayThrackle.G13Fam.icut
#print axioms ConwayThrackle.G13Fam.ab_count
#print axioms ConwayThrackle.G13Fam.kcount_one
#print axioms ConwayThrackle.G13Fam.cycle_funnel_false
#print axioms ConwayThrackle.G13Fam.s1_case
#print axioms ConwayThrackle.G13Fam.s2_case
#print axioms ConwayThrackle.G13Fam.s3_case
#print axioms ConwayThrackle.G13Fam.s0_case
#print axioms ConwayThrackle.G13Fam.cycle_classify
#print axioms ConwayThrackle.G13Fam.cyc_len
#print axioms ConwayThrackle.G13Fam.six_cycle_hex
#print axioms ConwayThrackle.G13Fam.hex_cover
#print axioms ConwayThrackle.G13_cycle_classify
#print axioms ConwayThrackle.G13_cycle_length
#print axioms ConwayThrackle.G13_six_cycle_hexagon
#print axioms ConwayThrackle.G13_no_c4
#print axioms ConwayThrackle.G13_no_c8
#print axioms ConwayThrackle.G13_cycleGraph4_free
#print axioms ConwayThrackle.G13_cycleGraph8_free
#print axioms ConwayThrackle.G13_ten_cycle_arc
#print axioms ConwayThrackle.G13Fam.pvert
#print axioms ConwayThrackle.G13Fam.pvert_of_le
#print axioms ConwayThrackle.G13Fam.pvert_fin
#print axioms ConwayThrackle.G13Fam.pvert_zero
#print axioms ConwayThrackle.G13Fam.pvert_last
#print axioms ConwayThrackle.G13Fam.pvert_adj
#print axioms ConwayThrackle.G13Fam.pvert_inj
#print axioms ConwayThrackle.G13Fam.TwoP
#print axioms ConwayThrackle.G13Fam.twoP_symm
#print axioms ConwayThrackle.G13Fam.twoP_pv
#print axioms ConwayThrackle.G13Fam.pcv
#print axioms ConwayThrackle.G13Fam.pcv_inj
#print axioms ConwayThrackle.G13Fam.pcv_adj
#print axioms ConwayThrackle.G13Fam.pathCyc
#print axioms ConwayThrackle.G13Fam.pathCyc_vert_le
#print axioms ConwayThrackle.G13Fam.pathCyc_mem_Y
#print axioms ConwayThrackle.G13Fam.card_le_of_inj
#print axioms ConwayThrackle.G13Fam.tri
#print axioms ConwayThrackle.G13Fam.three_path_card
#print axioms ConwayThrackle.G13Fam.mapPath
#print axioms ConwayThrackle.G13Fam.hexSet
#print axioms ConwayThrackle.G13Fam.hexSet_card
#print axioms ConwayThrackle.G13Fam.mem_hexSet
#print axioms ConwayThrackle.G13Fam.hex_kind
#print axioms ConwayThrackle.G13Fam.npCount_pos
#print axioms ConwayThrackle.G13Fam.cycPrev_one
#print axioms ConwayThrackle.G13Fam.cycNext_one
#print axioms ConwayThrackle.G13Fam.twoPath_summary
#print axioms ConwayThrackle.G13Fam.theta_hex
#print axioms ConwayThrackle.G13Fam.theta_sum
#print axioms ConwayThrackle.G13Fam.theta_card
#print axioms ConwayThrackle.G13Fam.eight_card
#print axioms ConwayThrackle.G13Fam.dumbbell_card
#print axioms ConwayThrackle.G13Fam.t248P
#print axioms ConwayThrackle.G13Fam.t248Q
#print axioms ConwayThrackle.G13Fam.t248R
#print axioms ConwayThrackle.G13Fam.t248P_inj
#print axioms ConwayThrackle.G13Fam.t248Q_inj
#print axioms ConwayThrackle.G13Fam.t248R_inj
#print axioms ConwayThrackle.G13Fam.t248P_adj
#print axioms ConwayThrackle.G13Fam.t248Q_adj
#print axioms ConwayThrackle.G13Fam.t248R_adj
#print axioms ConwayThrackle.G13Fam.t248PQ
#print axioms ConwayThrackle.G13Fam.t248PR
#print axioms ConwayThrackle.G13Fam.t248QR
#print axioms ConwayThrackle.G13_theta_card
#print axioms ConwayThrackle.G13_witness_card
#print axioms ConwayThrackle.G13_theta248_free
#print axioms ConwayThrackle.paper_family_G13
-- `ConwayThrackle/PlanarDrawings.lean`
#print axioms ConwayThrackle.IsPlaneDrawing
#print axioms ConwayThrackle.IsStraightLinePlanar
#print axioms ConwayThrackle.G21_isStraightLinePlanar
#print axioms ConwayThrackle.G13_isStraightLinePlanar
#print axioms ConwayThrackle.k4PlanarPos
#print axioms ConwayThrackle.k4SquarePos
#print axioms ConwayThrackle.k4_isPlaneDrawing
#print axioms ConwayThrackle.k4_isStraightLinePlanar
#print axioms ConwayThrackle.not_k4_square_isPlaneDrawing
#print axioms ConwayThrackle.not_k5_isStraightLinePlanar
-- `ConwayThrackle/ClaimsGraphs.lean`
#print axioms ConwayThrackle.lem_bicyclic
#print axioms ConwayThrackle.twelveVertexProperty_of_witness_card
#print axioms ConwayThrackle.lem_wall
#print axioms ConwayThrackle.thm_families
