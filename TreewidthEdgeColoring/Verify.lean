/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import TreewidthEdgeColoring

/-!
# Axiom and Type Verification (`TreewidthEdgeColoring`)

Explicitly checks the types and axiom footprints of the 104 explicitly listed public theorems and lemmas in
`TreewidthEdgeColoring` (all 8 compared theorems in `Challenge.lean` / `Solution.lean`
together with 96 explicitly listed public supporting lemmas across `Defs`, `CubicThreshold`, `Kempe`,
`CriticalLemmas`, `Averaging`, `Treewidth`, and `Main`; `Sanity.lean` is checked separately).
-/

-- Compared Main Theorems & Equivalent-Form Conversions (2 main + 2 conversions)
#check @TreewidthEdgeColoring.chromaticIndex_eq_maxDegree_of_treewidth_le
#print axioms TreewidthEdgeColoring.chromaticIndex_eq_maxDegree_of_treewidth_le

#check @TreewidthEdgeColoring.degree_condition_iff_rpow
#print axioms TreewidthEdgeColoring.degree_condition_iff_rpow

#check @TreewidthEdgeColoring.chromaticIndex_eq_maxDegree_of_rpow
#print axioms TreewidthEdgeColoring.chromaticIndex_eq_maxDegree_of_rpow

#check @TreewidthEdgeColoring.sufficient_excess_explicit
#print axioms TreewidthEdgeColoring.sufficient_excess_explicit

-- Compared Auxiliary Theorems (4 statements)
#check @TreewidthEdgeColoring.multifan_missing_pairwise_disjoint
#print axioms TreewidthEdgeColoring.multifan_missing_pairwise_disjoint

#check @TreewidthEdgeColoring.vizing_adjacency_lemma
#print axioms TreewidthEdgeColoring.vizing_adjacency_lemma

#check @TreewidthEdgeColoring.kierstead_four_vertex_overlap_le_one
#print axioms TreewidthEdgeColoring.kierstead_four_vertex_overlap_le_one

#check @TreewidthEdgeColoring.cubic_threshold_strict
#print axioms TreewidthEdgeColoring.cubic_threshold_strict

-- Public Supporting Lemmas in TreewidthEdgeColoring/Defs.lean (19)
#check @TreewidthEdgeColoring.IsMinimalNonColorable.exists_partialColoring
#print axioms TreewidthEdgeColoring.IsMinimalNonColorable.exists_partialColoring

#check @TreewidthEdgeColoring.PartialColoring.card_missing_of_other
#print axioms TreewidthEdgeColoring.PartialColoring.card_missing_of_other

#check @TreewidthEdgeColoring.PartialColoring.card_missing_of_uncolored
#print axioms TreewidthEdgeColoring.PartialColoring.card_missing_of_uncolored

#check @TreewidthEdgeColoring.PartialColoring.disjoint_missing_endpoints
#print axioms TreewidthEdgeColoring.PartialColoring.disjoint_missing_endpoints

#check @TreewidthEdgeColoring.PartialColoring.mem_missing_iff
#print axioms TreewidthEdgeColoring.PartialColoring.mem_missing_iff

#check @TreewidthEdgeColoring.PartialColoring.not_mem_missing_of_val
#print axioms TreewidthEdgeColoring.PartialColoring.not_mem_missing_of_val

#check @TreewidthEdgeColoring.PartialColoring.not_mem_missing_of_val_right
#print axioms TreewidthEdgeColoring.PartialColoring.not_mem_missing_of_val_right

#check @TreewidthEdgeColoring.PartialColoring.of_isEdgeColorable_deleteEdge
#print axioms TreewidthEdgeColoring.PartialColoring.of_isEdgeColorable_deleteEdge

#check @TreewidthEdgeColoring.PartialColoring.val_eq_none_of_not_colorable
#print axioms TreewidthEdgeColoring.PartialColoring.val_eq_none_of_not_colorable

#check @TreewidthEdgeColoring.chromaticIndex_eq_maxDegree_of_isEdgeColorable
#print axioms TreewidthEdgeColoring.chromaticIndex_eq_maxDegree_of_isEdgeColorable

#check @TreewidthEdgeColoring.degree_le_maxDegree
#print axioms TreewidthEdgeColoring.degree_le_maxDegree

#check @TreewidthEdgeColoring.exists_minimalNonColorable_le
#print axioms TreewidthEdgeColoring.exists_minimalNonColorable_le

#check @TreewidthEdgeColoring.exists_vertex_degree_eq_maxDegree
#print axioms TreewidthEdgeColoring.exists_vertex_degree_eq_maxDegree

#check @TreewidthEdgeColoring.hasTreewidthLe_mono
#print axioms TreewidthEdgeColoring.hasTreewidthLe_mono

#check @TreewidthEdgeColoring.isEdgeColorable_card_edgeSet
#print axioms TreewidthEdgeColoring.isEdgeColorable_card_edgeSet

#check @TreewidthEdgeColoring.isEdgeColorable_of_edgeless
#print axioms TreewidthEdgeColoring.isEdgeColorable_of_edgeless

#check @TreewidthEdgeColoring.isEdgeColorable_of_le
#print axioms TreewidthEdgeColoring.isEdgeColorable_of_le

#check @TreewidthEdgeColoring.maxDegree_le_iff
#print axioms TreewidthEdgeColoring.maxDegree_le_iff

#check @TreewidthEdgeColoring.maxDegree_le_of_isEdgeColorable
#print axioms TreewidthEdgeColoring.maxDegree_le_of_isEdgeColorable

-- Public Supporting Lemmas in TreewidthEdgeColoring/CubicThreshold.lean (1)
#check @TreewidthEdgeColoring.averaging_cubic_contradiction
#print axioms TreewidthEdgeColoring.averaging_cubic_contradiction

-- Public Supporting Lemmas in TreewidthEdgeColoring/Kempe.lean (27)
#check @TreewidthEdgeColoring.PartialColoring.mem_missing_swapComp_of_ne
#print axioms TreewidthEdgeColoring.PartialColoring.mem_missing_swapComp_of_ne

#check @TreewidthEdgeColoring.PartialColoring.mem_missing_swapComp_of_reachable
#print axioms TreewidthEdgeColoring.PartialColoring.mem_missing_swapComp_of_reachable

#check @TreewidthEdgeColoring.PartialColoring.missing_swapComp_of_both_present
#print axioms TreewidthEdgeColoring.PartialColoring.missing_swapComp_of_both_present

#check @TreewidthEdgeColoring.PartialColoring.missing_swapComp_of_not_reachable
#print axioms TreewidthEdgeColoring.PartialColoring.missing_swapComp_of_not_reachable

#check @TreewidthEdgeColoring.PartialColoring.swapComp_involutive
#print axioms TreewidthEdgeColoring.PartialColoring.swapComp_involutive

#check @TreewidthEdgeColoring.PartialColoring.swapComp_isTotalOn
#print axioms TreewidthEdgeColoring.PartialColoring.swapComp_isTotalOn

#check @TreewidthEdgeColoring.PartialColoring.swapComp_kempeGraph_eq
#print axioms TreewidthEdgeColoring.PartialColoring.swapComp_kempeGraph_eq

#check @TreewidthEdgeColoring.PartialColoring.swapComp_val_eq
#print axioms TreewidthEdgeColoring.PartialColoring.swapComp_val_eq

#check @TreewidthEdgeColoring.PartialColoring.swapComp_val_none
#print axioms TreewidthEdgeColoring.PartialColoring.swapComp_val_none

#check @TreewidthEdgeColoring.PartialColoring.swapComp_val_of_ne
#print axioms TreewidthEdgeColoring.PartialColoring.swapComp_val_of_ne

#check @TreewidthEdgeColoring.PartialColoring.swapComp_val_of_not_reachable
#print axioms TreewidthEdgeColoring.PartialColoring.swapComp_val_of_not_reachable

#check @TreewidthEdgeColoring.PartialColoring.swapComp_val_of_reachable
#print axioms TreewidthEdgeColoring.PartialColoring.swapComp_val_of_reachable

#check @TreewidthEdgeColoring.at_most_two_deg_one_in_component
#print axioms TreewidthEdgeColoring.at_most_two_deg_one_in_component

#check @TreewidthEdgeColoring.even_sum_degrees_component
#print axioms TreewidthEdgeColoring.even_sum_degrees_component

#check @TreewidthEdgeColoring.existsUnique_deg_one_partner
#print axioms TreewidthEdgeColoring.existsUnique_deg_one_partner

#check @TreewidthEdgeColoring.kempeGraph_degree_eq
#print axioms TreewidthEdgeColoring.kempeGraph_degree_eq

#check @TreewidthEdgeColoring.kempeGraph_degree_eq_one_of_xor
#print axioms TreewidthEdgeColoring.kempeGraph_degree_eq_one_of_xor

#check @TreewidthEdgeColoring.kempeGraph_degree_le_two
#print axioms TreewidthEdgeColoring.kempeGraph_degree_le_two

#check @TreewidthEdgeColoring.kempePartner_spec
#print axioms TreewidthEdgeColoring.kempePartner_spec

#check @TreewidthEdgeColoring.support_closed_of_path_deg_one
#print axioms TreewidthEdgeColoring.support_closed_of_path_deg_one

#check @TreewidthEdgeColoring.swapCompVal_eq
#print axioms TreewidthEdgeColoring.swapCompVal_eq

#check @TreewidthEdgeColoring.swapCompVal_only_edges
#print axioms TreewidthEdgeColoring.swapCompVal_only_edges

#check @TreewidthEdgeColoring.swapCompVal_proper
#print axioms TreewidthEdgeColoring.swapCompVal_proper

#check @TreewidthEdgeColoring.swapOpt_eq_none_iff
#print axioms TreewidthEdgeColoring.swapOpt_eq_none_iff

#check @TreewidthEdgeColoring.swapOpt_eq_some_iff
#print axioms TreewidthEdgeColoring.swapOpt_eq_some_iff

#check @TreewidthEdgeColoring.swapOpt_involutive
#print axioms TreewidthEdgeColoring.swapOpt_involutive

#check @TreewidthEdgeColoring.swapOpt_of_ne
#print axioms TreewidthEdgeColoring.swapOpt_of_ne

-- Public Supporting Lemmas in TreewidthEdgeColoring/CriticalLemmas.lean (22)
#check @TreewidthEdgeColoring.IsMultifan.take
#print axioms TreewidthEdgeColoring.IsMultifan.take

#check @TreewidthEdgeColoring.PartialColoring.shiftEdge_isTotalOn
#print axioms TreewidthEdgeColoring.PartialColoring.shiftEdge_isTotalOn

#check @TreewidthEdgeColoring.PartialColoring.shiftEdge_missing_other
#print axioms TreewidthEdgeColoring.PartialColoring.shiftEdge_missing_other

#check @TreewidthEdgeColoring.PartialColoring.shiftEdge_missing_x
#print axioms TreewidthEdgeColoring.PartialColoring.shiftEdge_missing_x

#check @TreewidthEdgeColoring.PartialColoring.shiftEdge_missing_y
#print axioms TreewidthEdgeColoring.PartialColoring.shiftEdge_missing_y

#check @TreewidthEdgeColoring.PartialColoring.shiftEdge_missing_z
#print axioms TreewidthEdgeColoring.PartialColoring.shiftEdge_missing_z

#check @TreewidthEdgeColoring.PartialColoring.shiftEdge_val_other
#print axioms TreewidthEdgeColoring.PartialColoring.shiftEdge_val_other

#check @TreewidthEdgeColoring.PartialColoring.shiftEdge_val_uncolored
#print axioms TreewidthEdgeColoring.PartialColoring.shiftEdge_val_uncolored

#check @TreewidthEdgeColoring.chain_disjoint_x
#print axioms TreewidthEdgeColoring.chain_disjoint_x

#check @TreewidthEdgeColoring.doubleShiftVal_only_edges
#print axioms TreewidthEdgeColoring.doubleShiftVal_only_edges

#check @TreewidthEdgeColoring.doubleShiftVal_proper
#print axioms TreewidthEdgeColoring.doubleShiftVal_proper

#check @TreewidthEdgeColoring.full_multifan_pairwise_disjoint
#print axioms TreewidthEdgeColoring.full_multifan_pairwise_disjoint

#check @TreewidthEdgeColoring.kempe_reachable_endpoints
#print axioms TreewidthEdgeColoring.kempe_reachable_endpoints

#check @TreewidthEdgeColoring.kierstead_K0
#print axioms TreewidthEdgeColoring.kierstead_K0

#check @TreewidthEdgeColoring.kierstead_K0b
#print axioms TreewidthEdgeColoring.kierstead_K0b

#check @TreewidthEdgeColoring.kierstead_K1
#print axioms TreewidthEdgeColoring.kierstead_K1

#check @TreewidthEdgeColoring.kierstead_K2
#print axioms TreewidthEdgeColoring.kierstead_K2

#check @TreewidthEdgeColoring.kierstead_shift_disjoint_of_mem_mx
#print axioms TreewidthEdgeColoring.kierstead_shift_disjoint_of_mem_mx

#check @TreewidthEdgeColoring.multifan_disjoint_x
#print axioms TreewidthEdgeColoring.multifan_disjoint_x

#check @TreewidthEdgeColoring.recolor_three_edges_contradiction
#print axioms TreewidthEdgeColoring.recolor_three_edges_contradiction

#check @TreewidthEdgeColoring.shiftEdgeVal_only_edges
#print axioms TreewidthEdgeColoring.shiftEdgeVal_only_edges

#check @TreewidthEdgeColoring.shiftEdgeVal_proper
#print axioms TreewidthEdgeColoring.shiftEdgeVal_proper

-- Public Supporting Lemmas in TreewidthEdgeColoring/Averaging.lean (9)
#check @TreewidthEdgeColoring.ColSpace.isTotalOn
#print axioms TreewidthEdgeColoring.ColSpace.isTotalOn

#check @TreewidthEdgeColoring.ColSpace.toPartial_injective
#print axioms TreewidthEdgeColoring.ColSpace.toPartial_injective

#check @TreewidthEdgeColoring.ColSpace.val_none
#print axioms TreewidthEdgeColoring.ColSpace.val_none

#check @TreewidthEdgeColoring.averaging_inequality
#print axioms TreewidthEdgeColoring.averaging_inequality

#check @TreewidthEdgeColoring.card_colC
#print axioms TreewidthEdgeColoring.card_colC

#check @TreewidthEdgeColoring.card_colU
#print axioms TreewidthEdgeColoring.card_colU

#check @TreewidthEdgeColoring.kempe_balance_identity
#print axioms TreewidthEdgeColoring.kempe_balance_identity

#check @TreewidthEdgeColoring.mark_budget_identity
#print axioms TreewidthEdgeColoring.mark_budget_identity

#check @TreewidthEdgeColoring.pointwise_minus_mark_bound
#print axioms TreewidthEdgeColoring.pointwise_minus_mark_bound

-- Public Supporting Lemmas in TreewidthEdgeColoring/Treewidth.lean (18)
#check @TreewidthEdgeColoring.bagTopSet_nonempty
#print axioms TreewidthEdgeColoring.bagTopSet_nonempty

#check @TreewidthEdgeColoring.bagTop_depth_min
#print axioms TreewidthEdgeColoring.bagTop_depth_min

#check @TreewidthEdgeColoring.bagTop_isTreeAnc
#print axioms TreewidthEdgeColoring.bagTop_isTreeAnc

#check @TreewidthEdgeColoring.depth_le_of_isTreeAnc
#print axioms TreewidthEdgeColoring.depth_le_of_isTreeAnc

#check @TreewidthEdgeColoring.eq_of_isTreeAnc_of_depth_eq
#print axioms TreewidthEdgeColoring.eq_of_isTreeAnc_of_depth_eq

#check @TreewidthEdgeColoring.exists_depth_order
#print axioms TreewidthEdgeColoring.exists_depth_order

#check @TreewidthEdgeColoring.exists_treewidth_edge_and_set
#print axioms TreewidthEdgeColoring.exists_treewidth_edge_and_set

#check @TreewidthEdgeColoring.isTreeAnc_iff_depth_le_of_common_desc
#print axioms TreewidthEdgeColoring.isTreeAnc_iff_depth_le_of_common_desc

#check @TreewidthEdgeColoring.isTreeAnc_refl
#print axioms TreewidthEdgeColoring.isTreeAnc_refl

#check @TreewidthEdgeColoring.isTreeAnc_root
#print axioms TreewidthEdgeColoring.isTreeAnc_root

#check @TreewidthEdgeColoring.isTreeAnc_trans
#print axioms TreewidthEdgeColoring.isTreeAnc_trans

#check @TreewidthEdgeColoring.maxDegree_lt_two_mul_treewidth
#print axioms TreewidthEdgeColoring.maxDegree_lt_two_mul_treewidth

#check @TreewidthEdgeColoring.mem_bagTopSet_iff
#print axioms TreewidthEdgeColoring.mem_bagTopSet_iff

#check @TreewidthEdgeColoring.mem_bagTop_of_adj_of_depth_le
#print axioms TreewidthEdgeColoring.mem_bagTop_of_adj_of_depth_le

#check @TreewidthEdgeColoring.mem_bag_bagTop
#print axioms TreewidthEdgeColoring.mem_bag_bagTop

#check @TreewidthEdgeColoring.mem_bag_of_isTreeAnc_between
#print axioms TreewidthEdgeColoring.mem_bag_of_isTreeAnc_between

#check @TreewidthEdgeColoring.takeUntil_treePath_eq
#print axioms TreewidthEdgeColoring.takeUntil_treePath_eq

#check @TreewidthEdgeColoring.treePath_unique
#print axioms TreewidthEdgeColoring.treePath_unique
