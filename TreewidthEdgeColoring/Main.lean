/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import TreewidthEdgeColoring.Treewidth
public import TreewidthEdgeColoring.CubicThreshold

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push

/-!
# Main Theorem: Integral Edge Coloring with Sublinear Excess Over Treewidth

Combines minimal critical reduction, Vizing's Adjacency Lemma (`D < 2k`), treewidth prefix
center selection, Kempe-exchange averaging `(4)`, and the cubic threshold contradiction using Lemma 8
to prove:

  `4 * (D - k)³ ≥ 27 * D² → χ'(G) = D`

for every integer `k ≥ 0` and every finite simple graph `G` of treewidth at most `k`,
together with its equivalent real fractional-power form `D - k ≥ 3 * (D / 2)^{2/3}`.
-/

@[expose] public section

namespace TreewidthEdgeColoring

open Finset SimpleGraph

/-- **Main Theorem (Integer Cubic Form):**
    For every integer `k ≥ 0` and every finite simple graph `G` of treewidth at most `k`,
    writing `D = maxDegree G`, if `4 * (D - k)³ ≥ 27 * D²` then `chromaticIndex G = D`. -/
theorem chromaticIndex_eq_maxDegree_of_treewidth_le
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ)
    (htw : HasTreewidthLe G k)
    (hdeg : 27 * (maxDegree G : ℤ) ^ 2 ≤ 4 * ((maxDegree G : ℤ) - (k : ℤ)) ^ 3) :
    chromaticIndex G = maxDegree G := by
  classical
  apply chromaticIndex_eq_maxDegree_of_isEdgeColorable
  set D : ℕ := maxDegree G
  by_cases hD0 : D = 0
  · rw [hD0]
    apply isEdgeColorable_of_edgeless
    intro u v huv
    have hdeg_pos : 1 ≤ G.degree u :=
      Finset.one_le_card.mpr ⟨v, (G.mem_neighborFinset u v).mpr huv⟩
    have hle := degree_le_maxDegree G u
    omega
  · have hD_pos : 0 < D := Nat.pos_of_ne_zero hD0
    have hk_lt_D : k < D := by
      by_contra hle
      push Not at hle
      have hsub : (D : ℤ) - (k : ℤ) ≤ 0 := by omega
      have hcube : ((D : ℤ) - (k : ℤ)) ^ 3 ≤ 0 := by
        have hsq : 0 ≤ ((D : ℤ) - (k : ℤ)) ^ 2 := sq_nonneg _
        nlinarith
      have hsqD : 0 < 27 * (D : ℤ) ^ 2 := by positivity
      linarith
    by_contra hnc
    obtain ⟨H, hHle, hHmin⟩ := exists_minimalNonColorable_le G hnc
    have hHmax_le : maxDegree H ≤ D := by
      rw [maxDegree_le_iff]
      intro v
      have hsub : H.neighborFinset v ⊆ G.neighborFinset v := by
        intro w hw
        exact (G.mem_neighborFinset v w).mpr (hHle ((H.mem_neighborFinset v w).mp hw))
      exact le_trans (Finset.card_le_card hsub) (degree_le_maxDegree G v)
    -- H has at least one edge (otherwise it is D-edge-colorable)
    have hHedge : ∃ a b : V, H.Adj a b := by
      by_contra hno
      push Not at hno
      exact hHmin.1 (isEdgeColorable_of_edgeless hno)
    obtain ⟨a, b, hab⟩ := hHedge
    -- By Vizing's Adjacency Lemma, a has at least D - d(b) + 1 ≥ 1 neighbors of degree D,
    -- hence maxDegree H = D!
    have hval_ab := vizing_adjacency_lemma hHmax_le hHmin hab
    have hdeg_b_le : H.degree b ≤ D := (maxDegree_le_iff H).mp hHmax_le b
    have hne_degD : ((H.neighborFinset a).filter (fun z => z ≠ b ∧ H.degree z = D)).Nonempty :=
      Finset.card_pos.mp (by omega)
    obtain ⟨z₀, hz₀⟩ := hne_degD
    have hz₀_deg : H.degree z₀ = D := (Finset.mem_filter.mp hz₀).2.2
    have hHmax_eq : maxDegree H = D :=
      le_antisymm hHmax_le (hz₀_deg ▸ degree_le_maxDegree H z₀)
    have hHtw : HasTreewidthLe H k := hasTreewidthLe_mono hHle htw
    have hD_lt_2k : D < 2 * k := maxDegree_lt_two_mul_treewidth hHmax_eq hD_pos hHmin hHtw
    -- Set q = D - k, m = (q + 2) / 3, s = q - m
    set q : ℕ := D - k
    set m : ℕ := (q + 2) / 3
    have hq_ge_28 : 28 ≤ q := by
      have hD_gt_2q : 2 * q < D := by omega
      have h1 : (27 * (2 * (q : ℤ)) ^ 2 : ℤ) < 27 * (D : ℤ) ^ 2 := by
        have hlt : (2 * (q : ℤ)) < (D : ℤ) := by omega
        have hq0 : (0 : ℤ) ≤ (q : ℤ) := by omega
        nlinarith
      have hq_cast : (D : ℤ) - (k : ℤ) = (q : ℤ) := by omega
      rw [hq_cast] at hdeg
      have h2 : 108 * (q : ℤ) ^ 2 < 4 * (q : ℤ) ^ 3 := by linarith
      have hq_pos_z : (0 : ℤ) < (q : ℤ) := by omega
      have h3 : (27 : ℤ) < (q : ℤ) := by nlinarith
      omega
    have hm_ge : 2 ≤ m := by omega
    have hm_lt : m < q := by omega
    obtain ⟨x, y, hxy, W, hWx, hWy, hWcard, hu_ge, hs_W, hreach_W⟩ :=
      exists_treewidth_edge_and_set hHmax_eq hHmin hHtw hk_lt_D hm_ge hm_lt
    let u : ℕ := (D + 1 - H.degree x) + (D + 1 - H.degree y)
    let c_size : ℕ := D - u
    have hu_le_D : u ≤ D := by
      obtain ⟨c₀, htot₀, hnone₀⟩ := hHmin.exists_partialColoring hxy
      have h1 := card_colU hHmax_le hHmin hxy (ColSpace.ofPartial c₀ htot₀ hnone₀)
      have h2 : (colU (ColSpace.ofPartial c₀ htot₀ hnone₀)).card ≤ D := by
        simpa using Finset.card_le_univ (colU (ColSpace.ofPartial c₀ htot₀ hnone₀))
      omega
    have huc : u + c_size = D := by omega
    refine averaging_cubic_contradiction hk_lt_D hD_lt_2k hdeg hu_ge huc ?_
    intro J hJ0 h2J hJ_le
    have havg := averaging_inequality hHmax_le hHmin hxy W hWx hWy hs_W hJ0 h2J
      (fun t ht c => le_trans hJ_le (hreach_W t ht c))
    simpa [hWcard] using havg

/-- **Main Theorem (Real Fractional-Power Form):**
    For every integer `k ≥ 0` and every finite simple graph `G` of treewidth at most `k`,
    writing `D = maxDegree G`, if `D - k ≥ 3 * (D / 2)^{2/3}` then `chromaticIndex G = D`. -/
theorem chromaticIndex_eq_maxDegree_of_rpow
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ)
    (htw : HasTreewidthLe G k)
    (hdeg : 3 * ((maxDegree G : ℝ) / 2) ^ ((2 : ℝ) / 3) ≤ (maxDegree G : ℝ) - (k : ℝ)) :
    chromaticIndex G = maxDegree G :=
  chromaticIndex_eq_maxDegree_of_treewidth_le G k htw
    ((degree_condition_iff_rpow (maxDegree G) k).mpr hdeg)

end TreewidthEdgeColoring
