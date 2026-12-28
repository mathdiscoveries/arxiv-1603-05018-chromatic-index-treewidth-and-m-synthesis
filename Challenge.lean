/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Order.Lattice.Nat

@[expose] public section

namespace TreewidthEdgeColoring

open Finset SimpleGraph

/-!
# Integral Edge Coloring with a Sublinear Excess Over Treewidth

For every integer `k ≥ 0` and every finite simple undirected graph `G` of treewidth at most `k`,
let `D = Δ(G)` be its maximum degree (taken as `0` for an empty graph). This specification states
8 compared declarations (2 main theorems, 2 equivalent fractional-power conversions, and
4 supporting lemmas):
- Main Theorem 1 (`chromaticIndex_eq_maxDegree_of_treewidth_le`):
  `4 * (D - k)³ ≥ 27 * D² → χ'(G) = D`.
- Main Theorem 2 (`sufficient_excess_explicit`): for all `D, k : ℕ`,
  `D ≥ k + 3(k/2)^{2/3} + 3(k/2)^{1/3} + 7 → 4(D - k)³ ≥ 27 D²` and
  `4(D - k)³ ≥ 27 D² → D ≥ k + 3(k/2)^{2/3}`.
- Equivalent-Form Conversions (`degree_condition_iff_rpow` and `chromaticIndex_eq_maxDegree_of_rpow`):
  `4 * (D - k)³ ≥ 27 * D² ↔ D - k ≥ 3 * (D / 2)^{2/3}` and its direct consequence
  `D - k ≥ 3 * (D / 2)^{2/3} → χ'(G) = D`.
- Supporting Lemmas (`multifan_missing_pairwise_disjoint`, `vizing_adjacency_lemma`,
  `kierstead_four_vertex_overlap_le_one`, `cubic_threshold_strict`): the statements
  of the direct-reach multifan disjointness corollary (derived from the full arbitrary-fan
  elementary property proved in `CriticalLemmas.lean` via `full_multifan_pairwise_disjoint` for
  arbitrary-fan pairwise disjointness and `multifan_disjoint_x` for disjointness from `M(x)`),
  Vizing's Adjacency Lemma, the 4-vertex Kierstead path overlap bound, and the strict cubic
  threshold inequality.

Every compared theorem in this file is a statement ending in `sorry`; the proofs are in the
`TreewidthEdgeColoring` library (`chromaticIndex_eq_maxDegree_of_treewidth_le` and
`chromaticIndex_eq_maxDegree_of_rpow` in `Main.lean`, `degree_condition_iff_rpow` and
`sufficient_excess_explicit` in `CubicThreshold.lean`, and the four supporting lemmas in
`CriticalLemmas.lean` and `CubicThreshold.lean`) and are re-exported by `Solution.lean`.
-/

/-- Maximum vertex degree of a finite simple graph, taken as `0` when the vertex set is empty. -/
def maxDegree {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] : ℕ :=
  Finset.univ.sup (fun v : V => G.degree v)

/-- A proper edge coloring of `G` with `r` colors assigns to each unordered edge of `G` a color
    in `Fin r` such that distinct edges sharing a vertex receive distinct colors. -/
def IsProperEdgeColoring {V : Type*} (G : SimpleGraph V) (r : ℕ)
    (c : G.edgeSet → Fin r) : Prop :=
  ∀ (u v w : V) (huv : G.Adj u v) (huw : G.Adj u w),
    v ≠ w → c ⟨s(u, v), huv⟩ ≠ c ⟨s(u, w), huw⟩

/-- `G` admits a proper edge coloring with `r` colors. -/
def IsEdgeColorable {V : Type*} (G : SimpleGraph V) (r : ℕ) : Prop :=
  ∃ c : G.edgeSet → Fin r, IsProperEdgeColoring G r c

/-- The chromatic index `χ'(G)`: the least nonnegative integer `r` such that `G` admits a proper
    edge coloring with `r` colors. -/
noncomputable def chromaticIndex {V : Type*} [Fintype V]
    (G : SimpleGraph V) : ℕ :=
  sInf {r : ℕ | IsEdgeColorable G r}

/-- A tree decomposition of a simple graph `G` indexed by nodes `I` with tree `T`. -/
structure TreeDecomposition {V : Type*} (G : SimpleGraph V) (I : Type*) where
  T : SimpleGraph I
  isTree : T.IsTree
  bag : I → Finset V
  cover : ∀ v : V, ∃ i : I, v ∈ bag i
  edge_mem : ∀ {u v : V}, G.Adj u v → ∃ i : I, u ∈ bag i ∧ v ∈ bag i
  connected : ∀ (v : V) (i j : I), v ∈ bag i → v ∈ bag j →
    ∃ p : T.Walk i j, ∀ u ∈ p.support, v ∈ bag u

/-- `G` has treewidth at most `k`: there is a finite nonempty tree decomposition of `G` whose
    bags each have size at most `k + 1`. -/
def HasTreewidthLe {V : Type*} (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ (m : ℕ) (_ : 0 < m) (td : TreeDecomposition G (Fin m)),
    ∀ i : Fin m, (td.bag i).card ≤ k + 1

/-- `H` is minimal non-`D`-edge-colorable: `H` has no proper `D`-edge-coloring, whereas every
    proper subgraph `H' < H` on the same vertex set does. -/
def IsMinimalNonColorable {V : Type*} (H : SimpleGraph V) (D : ℕ) : Prop :=
  ¬ IsEdgeColorable H D ∧ ∀ H' : SimpleGraph V, H' < H → IsEdgeColorable H' D

/-- A partial proper `D`-edge-coloring of `H`, assigning `some α` to colored edges of `H`
    and `none` to uncolored edges or non-edges. -/
@[ext]
structure PartialColoring {V : Type*} (H : SimpleGraph V) (D : ℕ) where
  val : Sym2 V → Option (Fin D)
  only_edges : ∀ {u v : V}, val s(u, v) ≠ none → H.Adj u v
  proper : ∀ {u v w : V} {α : Fin D},
    val s(u, v) = some α → val s(u, w) = some α → v = w

/-- A partial coloring `c` is total outside an unordered pair `e` if every edge of `H` other than
    `e` receives a color. -/
def PartialColoring.isTotalOn {V : Type*} {H : SimpleGraph V} {D : ℕ}
    (c : PartialColoring H D) (e : Sym2 V) : Prop :=
  ∀ e' : Sym2 V, e' ∈ H.edgeSet → e' ≠ e → c.val e' ≠ none

/-- The finset of colors in `Fin D` absent from all edges incident to vertex `v` under `c`. -/
noncomputable def PartialColoring.missing {V : Type*} {H : SimpleGraph V} {D : ℕ}
    (c : PartialColoring H D) (v : V) : Finset (Fin D) :=
  @Finset.filter (Fin D) (fun α : Fin D => ∀ u : V, c.val s(v, u) ≠ some α)
    (fun _ => Classical.propDecidable _) Finset.univ

/-! ## Compared Declarations (8 statements: 2 main theorems, 2 conversions, 4 supporting lemmas) -/

/-- Main: for every integer `k ≥ 0` and finite simple graph `G` of treewidth at most `k`,
    `4 * (Δ(G) - k)³ ≥ 27 * Δ(G)²` implies `χ'(G) = Δ(G)`. -/
theorem chromaticIndex_eq_maxDegree_of_treewidth_le
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ)
    (htw : HasTreewidthLe G k)
    (hdeg : 27 * (maxDegree G : ℤ) ^ 2 ≤ 4 * ((maxDegree G : ℤ) - (k : ℤ)) ^ 3) :
    chromaticIndex G = maxDegree G := by
  sorry

/-- Conversion: exact equivalence `4 * (D - k)³ ≥ 27 * D² ↔ D - k ≥ 3 * (D / 2)^{2/3}`. -/
theorem degree_condition_iff_rpow (D k : ℕ) :
    27 * (D : ℤ) ^ 2 ≤ 4 * ((D : ℤ) - (k : ℤ)) ^ 3 ↔
      3 * ((D : ℝ) / 2) ^ ((2 : ℝ) / 3) ≤ (D : ℝ) - (k : ℝ) := by
  sorry

/-- Conversion: real fractional-power form `Δ(G) - k ≥ 3 * (Δ(G) / 2)^{2/3} → χ'(G) = Δ(G)`. -/
theorem chromaticIndex_eq_maxDegree_of_rpow
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ)
    (htw : HasTreewidthLe G k)
    (hdeg : 3 * ((maxDegree G : ℝ) / 2) ^ ((2 : ℝ) / 3) ≤ (maxDegree G : ℝ) - (k : ℝ)) :
    chromaticIndex G = maxDegree G := by
  sorry

/-- Main: explicit two-sided natural-number implications for `4(D - k)³ ≥ 27 D²`:
    `D ≥ k + 3(k/2)^{2/3} + 3(k/2)^{1/3} + 7` suffices and `D ≥ k + 3(k/2)^{2/3}` is necessary. -/
theorem sufficient_excess_explicit (D k : ℕ) :
    ((k : ℝ) + 3 * ((k : ℝ) / 2) ^ ((2 : ℝ) / 3) + 3 * ((k : ℝ) / 2) ^ ((1 : ℝ) / 3) + 7 ≤ (D : ℝ) →
      27 * (D : ℤ) ^ 2 ≤ 4 * ((D : ℤ) - (k : ℤ)) ^ 3) ∧
    (27 * (D : ℤ) ^ 2 ≤ 4 * ((D : ℤ) - (k : ℤ)) ^ 3 →
      (k : ℝ) + 3 * ((k : ℝ) / 2) ^ ((2 : ℝ) / 3) ≤ (D : ℝ)) := by
  sorry

/-- Auxiliary (A1, direct-reach multifan disjointness corollary): missing color sets of `x`, `y`,
    and all directly reached neighbors `z` (`c(xz) ∈ M(y)`) are pairwise disjoint (the full
    arbitrary-fan elementary property is established outside Comparator selection in
    `CriticalLemmas.lean` by `full_multifan_pairwise_disjoint` for arbitrary-fan pairwise
    disjointness and `multifan_disjoint_x` for disjointness from the center's missing colors
    `M(x)`). -/
theorem multifan_missing_pairwise_disjoint
    {V : Type*} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} [DecidableRel H.Adj] {D : ℕ}
    (hmax : maxDegree H ≤ D) (hmin : IsMinimalNonColorable H D)
    {x y : V} (hxy : H.Adj x y) (c : PartialColoring H D)
    (htot : c.isTotalOn s(x, y)) (hnone : c.val s(x, y) = none) :
    Disjoint (c.missing x) (c.missing y) ∧
    (∀ z : V, ∀ γ : Fin D, c.val s(x, z) = some γ → γ ∈ c.missing y →
      Disjoint (c.missing x) (c.missing z) ∧ Disjoint (c.missing y) (c.missing z)) ∧
    (∀ z₁ z₂ : V, ∀ γ₁ γ₂ : Fin D,
      z₁ ≠ z₂ → c.val s(x, z₁) = some γ₁ → γ₁ ∈ c.missing y →
      c.val s(x, z₂) = some γ₂ → γ₂ ∈ c.missing y →
      Disjoint (c.missing z₁) (c.missing z₂)) := by
  sorry

/-- Auxiliary (Vizing's Adjacency Lemma): `x` has at least `D - H.degree y + 1` neighbors
    other than `y` of degree `D`. -/
theorem vizing_adjacency_lemma
    {V : Type*} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} [DecidableRel H.Adj] {D : ℕ}
    (hmax : maxDegree H ≤ D) (hmin : IsMinimalNonColorable H D)
    {x y : V} (hxy : H.Adj x y) :
    D - H.degree y + 1 ≤
      ((H.neighborFinset x).filter (fun z : V => z ≠ y ∧ H.degree z = D)).card := by
  sorry

/-- Auxiliary (4-vertex Kierstead path overlap bound): in any minimal non-`D`-edge-colorable
    graph `H` with `maxDegree H ≤ D`, for an edge `xy`, a proper `D`-edge-coloring `c` of `H - xy`,
    and pairwise distinct vertices `y, x, z, t` with `c(xz) ∈ M(y)` (`z` reached) and
    `c(zt) ∈ M(x) ∪ M(y)`, we have `|M(t) ∩ (M(x) ∪ M(y))| ≤ 1`. -/
theorem kierstead_four_vertex_overlap_le_one
    {V : Type*} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} [DecidableRel H.Adj] {D : ℕ}
    (hmax : maxDegree H ≤ D) (hmin : IsMinimalNonColorable H D)
    {y x z t : V} (hyx : y ≠ x) (hyz : y ≠ z) (hyt : y ≠ t)
    (hxz_ne : x ≠ z) (hxt : x ≠ t) (hzt_ne : z ≠ t)
    (hxy : H.Adj x y) (c : PartialColoring H D)
    (htot : c.isTotalOn s(x, y)) (hnone : c.val s(x, y) = none)
    {γ τ : Fin D} (hxz_val : c.val s(x, z) = some γ) (hγy : γ ∈ c.missing y)
    (hzt_val : c.val s(z, t) = some τ) (hτU : τ ∈ c.missing x ∪ c.missing y) :
    (c.missing t ∩ (c.missing x ∪ c.missing y)).card ≤ 1 := by
  sorry

/-- Auxiliary (Cubic threshold strict inequality, Lemma 8): for `h > 3` and `b ∈ [0, 1]`,
    `(2h³ - 2h² + h)(2h³ - 2h² - 1) < (h² + b - 1)(2h² - b + 1 - h)(2h² - b - 2h)`. -/
theorem cubic_threshold_strict (h b : ℝ) (hh : 3 < h) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    (2 * h ^ 3 - 2 * h ^ 2 + h) * (2 * h ^ 3 - 2 * h ^ 2 - 1) <
      (h ^ 2 + b - 1) * (2 * h ^ 2 - b + 1 - h) * (2 * h ^ 2 - b - 2 * h) := by
  sorry

end TreewidthEdgeColoring
