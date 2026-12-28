/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Order.Lattice.Nat

import Mathlib.Tactic.Push

/-!
# Core Definitions for Edge Coloring of Bounded-Treewidth Graphs

Defines maximum degree, proper edge colorings, chromatic index, tree decompositions,
treewidth bounds, minimal non-`D`-edge-colorable graphs, and partial proper edge colorings.
-/

@[expose] public section

namespace TreewidthEdgeColoring

open Finset SimpleGraph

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

section BasicFacts

variable {V : Type*}

theorem degree_le_maxDegree [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    G.degree v ≤ maxDegree G :=
  Finset.le_sup (f := fun w : V => G.degree w) (Finset.mem_univ v)

theorem maxDegree_le_iff [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] {D : ℕ} :
    maxDegree G ≤ D ↔ ∀ v : V, G.degree v ≤ D := by
  simp [maxDegree, Finset.sup_le_iff]

theorem exists_vertex_degree_eq_maxDegree [Fintype V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∃ v : V, G.degree v = maxDegree G := by
  obtain ⟨v, _, hv⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun w : V => G.degree w)
  exact ⟨v, hv.symm⟩

theorem isEdgeColorable_of_le {G H : SimpleGraph V} {r : ℕ}
    (hle : H ≤ G) (hc : IsEdgeColorable G r) : IsEdgeColorable H r := by
  obtain ⟨c, hprop⟩ := hc
  refine ⟨fun e => c ⟨e.1, SimpleGraph.edgeSet_mono hle e.2⟩, ?_⟩
  intro u v w huv huw hne
  exact hprop u v w (hle huv) (hle huw) hne

theorem isEdgeColorable_of_edgeless {G : SimpleGraph V} {r : ℕ}
    (h0 : ∀ u v : V, ¬ G.Adj u v) : IsEdgeColorable G r := by
  refine ⟨fun e => ?_, ?_⟩
  · exfalso
    rcases e with ⟨e, he⟩
    induction e using Sym2.ind with
    | _ u v => exact h0 u v he
  · intro u v _ huv
    exact (h0 u v huv).elim

theorem isEdgeColorable_card_edgeSet [Fintype V] (G : SimpleGraph V) :
    ∃ r : ℕ, IsEdgeColorable G r := by
  classical
  let e := Fintype.equivFin G.edgeSet
  refine ⟨Fintype.card G.edgeSet, e, ?_⟩
  intro u v w huv huw hne heq
  have hsym : (⟨s(u, v), huv⟩ : G.edgeSet) = ⟨s(u, w), huw⟩ := e.injective heq
  have hpair : s(u, v) = s(u, w) := congrArg Subtype.val hsym
  rcases Sym2.eq_iff.mp hpair with ⟨_, rfl⟩ | ⟨huv', hwu'⟩
  · exact hne rfl
  · exact huv.ne hwu'.symm

theorem maxDegree_le_of_isEdgeColorable [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {r : ℕ} (hc : IsEdgeColorable G r) : maxDegree G ≤ r := by
  obtain ⟨c, hprop⟩ := hc
  rw [maxDegree_le_iff]
  intro v
  by_cases hr : r = 0
  · subst hr
    have hno : ∀ w, ¬ G.Adj v w := fun w hw => Fin.elim0 (c ⟨s(v, w), hw⟩)
    have hempty : G.neighborFinset v = ∅ := by
      ext w
      simp [G.mem_neighborFinset, hno w]
    simp [SimpleGraph.degree, hempty]
  · have hrpos : 0 < r := Nat.pos_of_ne_zero hr
    let f : V → Fin r := fun w => if h : G.Adj v w then c ⟨s(v, w), h⟩ else ⟨0, hrpos⟩
    have hf : Set.InjOn f (G.neighborFinset v : Set V) := by
      intro w₁ hw₁ w₂ hw₂ heq
      have h1 : G.Adj v w₁ := (G.mem_neighborFinset v w₁).mp (by simpa using hw₁)
      have h2 : G.Adj v w₂ := (G.mem_neighborFinset v w₂).mp (by simpa using hw₂)
      by_contra hne
      have hcol : c ⟨s(v, w₁), h1⟩ = c ⟨s(v, w₂), h2⟩ := by
        simpa [f, h1, h2] using heq
      exact hprop v w₁ w₂ h1 h2 hne hcol
    calc G.degree v = (G.neighborFinset v).card := rfl
      _ = ((G.neighborFinset v).image f).card := by
            classical
            exact (Finset.card_image_of_injOn hf).symm
      _ ≤ (Finset.univ : Finset (Fin r)).card := by
            classical
            exact Finset.card_le_univ _
      _ = r := Fintype.card_fin r

theorem chromaticIndex_eq_maxDegree_of_isEdgeColorable [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hc : IsEdgeColorable G (maxDegree G)) :
    chromaticIndex G = maxDegree G := by
  apply le_antisymm
  · exact Nat.sInf_le hc
  · have hne : {r : ℕ | IsEdgeColorable G r}.Nonempty := ⟨maxDegree G, hc⟩
    exact maxDegree_le_of_isEdgeColorable G (Nat.sInf_mem hne)

theorem hasTreewidthLe_mono {G H : SimpleGraph V} {k : ℕ}
    (hle : H ≤ G) (htw : HasTreewidthLe G k) : HasTreewidthLe H k := by
  obtain ⟨m, hm, td, hcard⟩ := htw
  exact ⟨m, hm, ⟨td.T, td.isTree, td.bag, td.cover, fun huv => td.edge_mem (hle huv),
    td.connected⟩, hcard⟩

theorem exists_minimalNonColorable_le [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) {D : ℕ} (hnc : ¬ IsEdgeColorable G D) :
    ∃ H : SimpleGraph V, H ≤ G ∧ IsMinimalNonColorable H D := by
  classical
  let S : Finset (SimpleGraph V) := Finset.univ.filter (fun H => H ≤ G ∧ ¬ IsEdgeColorable H D)
  have hG : G ∈ S := by simp [S, hnc]
  obtain ⟨H, hHS, hmin⟩ := Finset.exists_min_image S (fun H => H.edgeFinset.card) ⟨G, hG⟩
  simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hHS
  refine ⟨H, hHS.1, hHS.2, ?_⟩
  intro H' hlt
  by_contra hnc'
  have hH'S : H' ∈ S := by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨le_trans hlt.le hHS.1, hnc'⟩
  have hcard_le := hmin H' hH'S
  have hsub : H'.edgeFinset ⊂ H.edgeFinset := by
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨?_, ?_⟩
    · intro e he
      rw [SimpleGraph.mem_edgeFinset] at he ⊢
      exact SimpleGraph.edgeSet_mono hlt.le he
    · intro heq
      apply hlt.ne
      ext u v
      have hiff : s(u, v) ∈ H'.edgeFinset ↔ s(u, v) ∈ H.edgeFinset := by rw [heq]
      simpa [SimpleGraph.mem_edgeFinset] using hiff
  exact Nat.not_lt.mpr hcard_le (Finset.card_lt_card hsub)

theorem PartialColoring.mem_missing_iff {H : SimpleGraph V} {D : ℕ}
    (c : PartialColoring H D) (v : V) (α : Fin D) :
    α ∈ c.missing v ↔ ∀ u : V, c.val s(v, u) ≠ some α := by
  classical
  simp [PartialColoring.missing]

theorem PartialColoring.not_mem_missing_of_val {H : SimpleGraph V} {D : ℕ}
    (c : PartialColoring H D) {u v : V} {α : Fin D} (h : c.val s(u, v) = some α) :
    α ∉ c.missing u := by
  rw [c.mem_missing_iff]
  push Not
  exact ⟨v, h⟩

theorem PartialColoring.not_mem_missing_of_val_right {H : SimpleGraph V} {D : ℕ}
    (c : PartialColoring H D) {u v : V} {α : Fin D} (h : c.val s(u, v) = some α) :
    α ∉ c.missing v := by
  apply c.not_mem_missing_of_val (v := u)
  rwa [Sym2.eq_swap]

theorem PartialColoring.val_eq_none_of_not_colorable {H : SimpleGraph V} {D : ℕ}
    (hnc : ¬ IsEdgeColorable H D) (c : PartialColoring H D) {e : Sym2 V}
    (htot : c.isTotalOn e) : c.val e = none := by
  by_contra hne
  apply hnc
  have hall : ∀ e' : H.edgeSet, c.val e'.1 ≠ none := by
    intro e'
    by_cases h : e'.1 = e
    · rwa [h]
    · exact htot e'.1 e'.2 h
  refine ⟨fun e' => Option.get (c.val e'.1) (Option.isSome_iff_ne_none.mpr (hall e')), ?_⟩
  intro u v w huv huw hne_vw heq
  dsimp only at heq
  have h1 : c.val s(u, v) = some (Option.get (c.val s(u, v))
      (Option.isSome_iff_ne_none.mpr (hall ⟨s(u, v), huv⟩))) := (Option.some_get _).symm
  have h2 : c.val s(u, w) = some (Option.get (c.val s(u, w))
      (Option.isSome_iff_ne_none.mpr (hall ⟨s(u, w), huw⟩))) := (Option.some_get _).symm
  rw [← heq] at h2
  exact hne_vw (c.proper h1 h2)

theorem PartialColoring.of_isEdgeColorable_deleteEdge [DecidableEq V]
    {H : SimpleGraph V} {D : ℕ} {x y : V}
    (hc : IsEdgeColorable (H.deleteEdges {s(x, y)}) D) :
    ∃ c : PartialColoring H D, c.isTotalOn s(x, y) ∧ c.val s(x, y) = none := by
  classical
  obtain ⟨f, hprop⟩ := hc
  let val : Sym2 V → Option (Fin D) := fun e =>
    if h : e ∈ (H.deleteEdges {s(x, y)}).edgeSet then some (f ⟨e, h⟩) else none
  refine ⟨⟨val, ?_, ?_⟩, ?_, ?_⟩
  · intro u v hne
    dsimp [val] at hne
    split_ifs at hne with h
    · exact (SimpleGraph.deleteEdges_le _ h)
    · exact (hne rfl).elim
  · intro u v w α h1 h2
    dsimp [val] at h1 h2
    split_ifs at h1 with hu1
    split_ifs at h2 with hu2
    have heq : f ⟨s(u, v), hu1⟩ = f ⟨s(u, w), hu2⟩ := by
      have : some (f ⟨s(u, v), hu1⟩) = some (f ⟨s(u, w), hu2⟩) := h1.trans h2.symm
      exact Option.some.inj this
    by_contra hne
    exact hprop u v w hu1 hu2 hne heq
  · intro e' he' hne
    dsimp [val]
    have hmem : e' ∈ (H.deleteEdges {s(x, y)}).edgeSet := by
      rw [SimpleGraph.edgeSet_deleteEdges]
      exact ⟨he', by simpa using hne⟩
    simp only [hmem, ↓reduceDIte, reduceCtorEq, not_false_eq_true]
  · dsimp [val]
    have hnot : s(x, y) ∉ (H.deleteEdges {s(x, y)}).edgeSet := by
      rw [SimpleGraph.edgeSet_deleteEdges]
      simp
    simp only [hnot, ↓reduceDIte]

theorem IsMinimalNonColorable.exists_partialColoring [DecidableEq V]
    {H : SimpleGraph V} {D : ℕ} (hmin : IsMinimalNonColorable H D)
    {x y : V} (hxy : H.Adj x y) :
    ∃ c : PartialColoring H D, c.isTotalOn s(x, y) ∧ c.val s(x, y) = none := by
  have hlt : H.deleteEdges {s(x, y)} < H := by
    refine lt_of_le_of_ne (SimpleGraph.deleteEdges_le _) ?_
    intro heq
    have hmem : s(x, y) ∈ (H.deleteEdges {s(x, y)}).edgeSet := by
      rw [heq]
      exact hxy
    rw [SimpleGraph.edgeSet_deleteEdges] at hmem
    exact hmem.2 rfl
  exact PartialColoring.of_isEdgeColorable_deleteEdge (hmin.2 _ hlt)

theorem PartialColoring.card_missing_of_uncolored [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} [DecidableRel H.Adj] {D : ℕ}
    (c : PartialColoring H D) {x y : V} (hxy : H.Adj x y)
    (htot : c.isTotalOn s(x, y)) (hnone : c.val s(x, y) = none) :
    (c.missing x).card + H.degree x = D + 1 := by
  classical
  let used : Finset (Fin D) := Finset.univ \ c.missing x
  have hcompl : (c.missing x).card + used.card = D := by
    have h := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (c.missing x))
    simpa [used, Fintype.card_fin, add_comm] using h
  -- Bijection between `H.neighborFinset x \ {y}` and `used`
  have hbij : used.card = (H.neighborFinset x \ {y}).card := by
    refine (Finset.card_bij
      (fun u (hu : u ∈ H.neighborFinset x \ {y}) =>
        Option.get (c.val s(x, u)) (Option.isSome_iff_ne_none.mpr (by
          have hmem := Finset.mem_sdiff.mp hu
          have hadj : H.Adj x u := (H.mem_neighborFinset x u).mp hmem.1
          have hne : u ≠ y := by simpa using hmem.2
          have hes : s(x, u) ≠ s(x, y) := by
            intro hpair
            rcases Sym2.eq_iff.mp hpair with ⟨_, rfl⟩ | ⟨hxu, _⟩
            · exact hne rfl
            · exact hxy.ne hxu
          exact htot s(x, u) hadj hes)))
      ?_ ?_ ?_).symm
    · intro u hu
      have hmem := Finset.mem_sdiff.mp hu
      have hadj : H.Adj x u := (H.mem_neighborFinset x u).mp hmem.1
      have hne : u ≠ y := by simpa using hmem.2
      have hes : s(x, u) ≠ s(x, y) := by
        intro hpair
        rcases Sym2.eq_iff.mp hpair with ⟨_, rfl⟩ | ⟨hxu, _⟩
        · exact hne rfl
        · exact hxy.ne hxu
      have hsome : c.val s(x, u) = some (Option.get (c.val s(x, u))
          (Option.isSome_iff_ne_none.mpr (htot s(x, u) hadj hes))) := (Option.some_get _).symm
      simp only [used, Finset.mem_sdiff, Finset.mem_univ, true_and]
      exact c.not_mem_missing_of_val hsome
    · intro u₁ hu₁ u₂ hu₂ heq
      generalize_proofs h₁ h₂ at heq
      have h1 : c.val s(x, u₁) = some ((c.val s(x, u₁)).get h₁) := (Option.some_get h₁).symm
      have h2 : c.val s(x, u₂) = some ((c.val s(x, u₂)).get h₂) := (Option.some_get h₂).symm
      rw [← heq] at h2
      exact c.proper h1 h2
    · intro α hα
      simp only [used, Finset.mem_sdiff, Finset.mem_univ, true_and, c.mem_missing_iff] at hα
      push Not at hα
      obtain ⟨u, hu⟩ := hα
      have hadj : H.Adj x u := c.only_edges (by simp [hu])
      have hne : u ≠ y := by
        intro rfl
        rw [hnone] at hu
        cases hu
      refine ⟨u, Finset.mem_sdiff.mpr ⟨(H.mem_neighborFinset x u).mpr hadj, by simpa using hne⟩, ?_⟩
      simp [hu]
  have hy_mem : y ∈ H.neighborFinset x := (H.mem_neighborFinset x y).mpr hxy
  have hdeg : (H.neighborFinset x \ {y}).card + 1 = H.degree x := by
    have h := Finset.card_erase_add_one hy_mem
    rw [Finset.sdiff_singleton_eq_erase]
    exact h
  omega

theorem PartialColoring.card_missing_of_other [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} [DecidableRel H.Adj] {D : ℕ}
    (c : PartialColoring H D) {x y t : V}
    (htot : c.isTotalOn s(x, y)) (htx : t ≠ x) (hty : t ≠ y) :
    (c.missing t).card + H.degree t = D := by
  classical
  let used : Finset (Fin D) := Finset.univ \ c.missing t
  have hcompl : (c.missing t).card + used.card = D := by
    have h := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (c.missing t))
    simpa [used, Fintype.card_fin, add_comm] using h
  have hbij : used.card = (H.neighborFinset t).card := by
    refine (Finset.card_bij
      (fun u (hu : u ∈ H.neighborFinset t) =>
        Option.get (c.val s(t, u)) (Option.isSome_iff_ne_none.mpr (by
          have hadj : H.Adj t u := (H.mem_neighborFinset t u).mp hu
          have hes : s(t, u) ≠ s(x, y) := by
            intro hpair
            rcases Sym2.eq_iff.mp hpair with ⟨rfl, _⟩ | ⟨rfl, _⟩
            · exact htx rfl
            · exact hty rfl
          exact htot s(t, u) hadj hes)))
      ?_ ?_ ?_).symm
    · intro u hu
      have hadj : H.Adj t u := (H.mem_neighborFinset t u).mp hu
      have hes : s(t, u) ≠ s(x, y) := by
        intro hpair
        rcases Sym2.eq_iff.mp hpair with ⟨rfl, _⟩ | ⟨rfl, _⟩
        · exact htx rfl
        · exact hty rfl
      have hsome : c.val s(t, u) = some (Option.get (c.val s(t, u))
          (Option.isSome_iff_ne_none.mpr (htot s(t, u) hadj hes))) := (Option.some_get _).symm
      simp only [used, Finset.mem_sdiff, Finset.mem_univ, true_and]
      exact c.not_mem_missing_of_val hsome
    · intro u₁ hu₁ u₂ hu₂ heq
      generalize_proofs h₁ h₂ at heq
      have h1 : c.val s(t, u₁) = some ((c.val s(t, u₁)).get h₁) := (Option.some_get h₁).symm
      have h2 : c.val s(t, u₂) = some ((c.val s(t, u₂)).get h₂) := (Option.some_get h₂).symm
      rw [← heq] at h2
      exact c.proper h1 h2
    · intro α hα
      simp only [used, Finset.mem_sdiff, Finset.mem_univ, true_and, c.mem_missing_iff] at hα
      push Not at hα
      obtain ⟨u, hu⟩ := hα
      have hadj : H.Adj t u := c.only_edges (by simp [hu])
      refine ⟨u, (H.mem_neighborFinset t u).mpr hadj, ?_⟩
      simp [hu]
  rw [hbij] at hcompl
  exact hcompl

/-- For an edge `xy` and a partial coloring total outside it, the missing color sets at `x` and `y`
    are disjoint if `H` has no full `D`-edge-coloring. -/
theorem PartialColoring.disjoint_missing_endpoints [DecidableEq V]
    {H : SimpleGraph V} {D : ℕ} (hnc : ¬ IsEdgeColorable H D)
    (c : PartialColoring H D) {x y : V} (hxy : H.Adj x y)
    (htot : c.isTotalOn s(x, y)) :
    Disjoint (c.missing x) (c.missing y) := by
  classical
  rw [Finset.disjoint_left]
  intro α hαx hαy
  rw [c.mem_missing_iff] at hαx hαy
  let c' : PartialColoring H D :=
    { val := fun e => if e = s(x, y) then some α else c.val e
      only_edges := by
        intro u v hne
        split_ifs at hne with h
        · rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hxy
          · exact hxy.symm
        · exact c.only_edges hne
      proper := by
        intro u v w β h1 h2
        split_ifs at h1 h2 with he1 he2 he2
        · rcases Sym2.eq_iff.mp he1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          rcases Sym2.eq_iff.mp he2 with ⟨h', rfl⟩ | ⟨h', rfl⟩
          · rfl
          · exact (hxy.ne h').elim
          · exact (hxy.ne h'.symm).elim
          · rfl
        · have hβα : β = α := (Option.some.inj h1).symm
          subst hβα
          rcases Sym2.eq_iff.mp he1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact (hαx w h2).elim
          · exact (hαy w h2).elim
        · have hβα : β = α := (Option.some.inj h2).symm
          subst hβα
          rcases Sym2.eq_iff.mp he2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact (hαx v h1).elim
          · exact (hαy v h1).elim
        · exact c.proper h1 h2 }
  have htot' : c'.isTotalOn s(x, y) := by
    intro e' he' hne
    dsimp [c']
    simp [hne, htot e' he' hne]
  have hnone' := c'.val_eq_none_of_not_colorable hnc htot'
  simp [c'] at hnone'

end BasicFacts

end TreewidthEdgeColoring
