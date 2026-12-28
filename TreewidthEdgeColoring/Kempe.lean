/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import TreewidthEdgeColoring.Defs
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Combinatorics.SimpleGraph.Paths
public import Mathlib.GroupTheory.Perm.Basic

import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

/-!
# Kempe Chains and Two-Color Component Switching

For a partial proper `D`-edge-coloring `c` of `H` and distinct colors `α ≠ β`:
- `kempeGraph c α β` is the subgraph of `α`- and `β`-colored edges.
- Every vertex has degree at most `2` in `kempeGraph c α β`, and degree `1` iff it misses
  exactly one of `α, β`.
- Every connected component of a finite simple graph with maximum degree `≤ 2` contains
  either `0` or `2` vertices of degree `1`; hence every degree-`1` vertex `u` has a unique
  other degree-`1` vertex (`kempePartner c hαβ u hu`) in its component.
- Switching `α ↔ β` on any connected component `K` of `kempeGraph c α β` yields a valid
  partial proper `D`-edge-coloring preserving uncolored edges, preserving `kempeGraph`,
  acting as an involution, and swapping `α ↔ β` in `missing` exclusively on `K`.
-/

@[expose] public section

namespace TreewidthEdgeColoring

open Finset SimpleGraph

section MaxDegTwo

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- In any graph where every vertex has degree at most `2`, any simple path between two
    degree-`1` vertices is closed under adjacency (every neighbor of a path vertex lies on
    the path). -/
lemma support_closed_of_path_deg_one (K : SimpleGraph V) [DecidableRel K.Adj]
    (hdeg2 : ∀ v : V, K.degree v ≤ 2) {u v : V}
    (hu1 : K.degree u = 1) (hv1 : K.degree v = 1) (huv : u ≠ v)
    (p : K.Walk u v) (hp : p.IsPath) :
    ∀ x ∈ p.support, ∀ y : V, K.Adj x y → y ∈ p.support := by
  classical
  have hnodup : p.support.Nodup := hp.support_nodup
  have hlen_pos : 0 < p.length := by
    cases p with
    | nil => exact (huv rfl).elim
    | cons _ _ => exact Nat.succ_pos _
  -- Show every vertex x ∈ p.support has at least `K.degree x` neighbors in `p.support`
  intro x hx y hxy
  -- Let `nbrs` be the neighbors of `x` in `p.support`
  let S : Finset V := p.support.toFinset
  have hsub : K.neighborFinset x ∩ S ⊆ K.neighborFinset x := Finset.inter_subset_left
  -- Case split on x = u, x = v, or internal vertex of p
  have hcard : K.degree x ≤ (K.neighborFinset x ∩ S).card := by
    by_cases hxu : x = u
    · subst hxu
      rw [hu1]
      cases p with
      | nil => exact (huv rfl).elim
      | @cons _ w _ hadj q =>
        have hw : w ∈ K.neighborFinset x ∩ S := by
          simp [S, SimpleGraph.mem_neighborFinset, hadj]
        exact Finset.one_le_card.mpr ⟨w, hw⟩
    · by_cases hxv : x = v
      · subst hxv
        rw [hv1]
        -- Reverse p to get a neighbor of v in p.support
        have hrev := p.reverse
        cases hq : p.reverse with
        | nil =>
          have hnil : p.reverse.length = 0 := by rw [hq]; rfl
          rw [SimpleGraph.Walk.length_reverse] at hnil
          omega
        | @cons _ w _ hadj q =>
          have hw_mem : w ∈ p.reverse.support := by
            rw [hq]
            simp
          have hw_p : w ∈ p.support := by simpa [SimpleGraph.Walk.support_reverse] using hw_mem
          have hw : w ∈ K.neighborFinset x ∩ S := by
            simp [S, SimpleGraph.mem_neighborFinset, hadj, hw_p]
          exact Finset.one_le_card.mpr ⟨w, hw⟩
      · -- Internal vertex of p: has two distinct neighbors along p!
        have hne_end : x ≠ u ∧ x ≠ v := ⟨hxu, hxv⟩
        -- Use index of x in p.support
        obtain ⟨i, hi_lt, hi_eq⟩ := List.getElem_of_mem hx
        have hsup_len : p.support.length = p.length + 1 := p.length_support
        have hi_pos : 0 < i := by
          by_contra hi0
          have hi0' : i = 0 := by omega
          subst hi0'
          have h0 : p.support[0]'(by omega) = u := by
            rw [← p.getVert_eq_support_getElem (by omega)]
            exact p.getVert_zero
          exact hxu (hi_eq.symm.trans h0)
        have hi_last : i + 1 < p.support.length := by
          by_contra hge
          have hil : i = p.length := by omega
          subst hil
          have : p.support[p.length] = v := by
            rw [← p.getVert_eq_support_getElem (by omega)]
            exact p.getVert_length
          exact hxv (hi_eq.symm.trans this)
        let w₁ : V := p.support[i - 1]'(by omega)
        let w₂ : V := p.support[i + 1]'hi_last
        have hw1_mem : w₁ ∈ p.support := List.getElem_mem _
        have hw2_mem : w₂ ∈ p.support := List.getElem_mem _
        have hw1_adj : K.Adj w₁ x := by
          have hstep := p.adj_getVert_succ (i := i - 1) (by omega)
          have heq1 : p.getVert (i - 1) = w₁ := p.getVert_eq_support_getElem (by omega)
          have heq2 : p.getVert (i - 1 + 1) = x := by
            have hidx : i - 1 + 1 = i := by omega
            rw [hidx, p.getVert_eq_support_getElem (by omega)]
            exact hi_eq
          rwa [heq1, heq2] at hstep
        have hw2_adj : K.Adj x w₂ := by
          have hstep := p.adj_getVert_succ (i := i) (by omega)
          have heq1 : p.getVert i = x := (p.getVert_eq_support_getElem (by omega)).trans hi_eq
          have heq2 : p.getVert (i + 1) = w₂ := p.getVert_eq_support_getElem (by omega)
          rwa [heq1, heq2] at hstep
        have hw12_ne : w₁ ≠ w₂ := by
          intro heq
          have hidx := (List.Nodup.getElem_inj_iff hnodup).mp heq
          omega
        have hpair_sub : ({w₁, w₂} : Finset V) ⊆ K.neighborFinset x ∩ S := by
          intro z hz
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl
          · exact Finset.mem_inter.mpr
              ⟨(K.mem_neighborFinset x w₁).mpr hw1_adj.symm, List.mem_toFinset.mpr hw1_mem⟩
          · exact Finset.mem_inter.mpr
              ⟨(K.mem_neighborFinset x w₂).mpr hw2_adj, List.mem_toFinset.mpr hw2_mem⟩
        have h2 : 2 ≤ (K.neighborFinset x ∩ S).card := by
          calc 2 = ({w₁, w₂} : Finset V).card := (Finset.card_pair hw12_ne).symm
            _ ≤ (K.neighborFinset x ∩ S).card := Finset.card_le_card hpair_sub
        exact le_trans (hdeg2 x) h2
  have heq : K.neighborFinset x ∩ S = K.neighborFinset x :=
    Finset.eq_of_subset_of_card_le hsub hcard
  have hy_in : y ∈ K.neighborFinset x ∩ S := by
    rw [heq]
    exact (K.mem_neighborFinset x y).mpr hxy
  exact List.mem_toFinset.mp (Finset.mem_inter.mp hy_in).2

/-- In any finite graph of max degree `≤ 2`, a connected component has at most `2` vertices
    of degree `1`. -/
theorem at_most_two_deg_one_in_component (K : SimpleGraph V) [DecidableRel K.Adj]
    (hdeg2 : ∀ v : V, K.degree v ≤ 2) {u v w : V}
    (hu1 : K.degree u = 1) (hv1 : K.degree v = 1) (hw1 : K.degree w = 1)
    (huv : K.Reachable u v) (huw : K.Reachable u w) :
    u = v ∨ u = w ∨ v = w := by
  by_contra h
  push Not at h
  rcases h with ⟨huv_ne, huw_ne, hvw_ne⟩
  obtain ⟨p, hp⟩ := huv.exists_isPath
  have hclosed := support_closed_of_path_deg_one K hdeg2 hu1 hv1 huv_ne p hp
  -- Every vertex reachable from u lies in p.support
  have hreach_in : ∀ {a b : V}, K.Walk a b → a ∈ p.support → b ∈ p.support := by
    intro a b q
    induction q with
    | nil => exact id
    | cons hadj _ ih => intro ha; exact ih (hclosed _ ha _ hadj)
  obtain ⟨q⟩ := huw
  have hw_mem : w ∈ p.support := hreach_in q p.start_mem_support
  -- Since w ≠ u and w ≠ v, w is an internal vertex of p, so degree w ≥ 2!
  obtain ⟨i, hi_lt, hi_eq⟩ := List.getElem_of_mem hw_mem
  have hsup_len : p.support.length = p.length + 1 := p.length_support
  have hi_pos : 0 < i := by
    by_contra hi0
    have hi0' : i = 0 := by omega
    subst hi0'
    have h0 : p.support[0]'(by omega) = u := by
      rw [← p.getVert_eq_support_getElem (by omega)]
      exact p.getVert_zero
    exact huw_ne (h0.symm.trans hi_eq)
  have hi_last : i + 1 < p.support.length := by
    by_contra hge
    have hil : i = p.length := by omega
    subst hil
    have : p.support[p.length] = v := by
      rw [← p.getVert_eq_support_getElem (by omega)]
      exact p.getVert_length
    exact hvw_ne (this.symm.trans hi_eq)
  let w₁ : V := p.support[i - 1]'(by omega)
  let w₂ : V := p.support[i + 1]'hi_last
  have hw1_adj : K.Adj w₁ w := by
    have hstep := p.adj_getVert_succ (i := i - 1) (by omega)
    have heq1 : p.getVert (i - 1) = w₁ := p.getVert_eq_support_getElem (by omega)
    have heq2 : p.getVert (i - 1 + 1) = w := by
      have hidx : i - 1 + 1 = i := by omega
      rw [hidx, p.getVert_eq_support_getElem (by omega)]
      exact hi_eq
    rwa [heq1, heq2] at hstep
  have hw2_adj : K.Adj w w₂ := by
    have hstep := p.adj_getVert_succ (i := i) (by omega)
    have heq1 : p.getVert i = w := (p.getVert_eq_support_getElem (by omega)).trans hi_eq
    have heq2 : p.getVert (i + 1) = w₂ := p.getVert_eq_support_getElem (by omega)
    rwa [heq1, heq2] at hstep
  have hw12_ne : w₁ ≠ w₂ := by
    intro heq
    have hidx := (List.Nodup.getElem_inj_iff hp.support_nodup).mp heq
    omega
  have h2 : 2 ≤ K.degree w := by
    calc 2 = ({w₁, w₂} : Finset V).card := (Finset.card_pair hw12_ne).symm
      _ ≤ (K.neighborFinset w).card := Finset.card_le_card (by
          intro z hz
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl
          · exact (K.mem_neighborFinset w w₁).mpr hw1_adj.symm
          · exact (K.mem_neighborFinset w w₂).mpr hw2_adj)
  omega

open scoped Classical in
/-- Handshaking on a connected component: the sum of degrees in any connected component is even. -/
lemma even_sum_degrees_component (K : SimpleGraph V) [DecidableRel K.Adj] (u : V) :
    Even (∑ x ∈ Finset.univ.filter (fun x => K.Reachable u x), K.degree x) := by
  let C : Finset V := Finset.univ.filter (fun x => K.Reachable u x)
  let K' : SimpleGraph V := SimpleGraph.fromRel (fun x y => K.Adj x y ∧ x ∈ C ∧ y ∈ C)
  have hdeg_C : ∀ x : V, x ∈ C → K'.degree x = K.degree x := by
    intro x hx
    have hnbr : K'.neighborFinset x = K.neighborFinset x := by
      ext y
      simp only [SimpleGraph.mem_neighborFinset, K', SimpleGraph.fromRel_adj]
      constructor
      · rintro ⟨_, h | h⟩
        · exact h.1
        · exact h.1.symm
      · intro hadj
        have hy : y ∈ C := by
          simp only [C, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
          exact hx.trans hadj.reachable
        exact ⟨hadj.ne, Or.inl ⟨hadj, hx, hy⟩⟩
    change (K'.neighborFinset x).card = (K.neighborFinset x).card
    rw [hnbr]
  have hdeg_notC : ∀ x : V, x ∉ C → K'.degree x = 0 := by
    intro x hx
    have hnbr : K'.neighborFinset x = ∅ := by
      ext y
      simp only [SimpleGraph.mem_neighborFinset, K', SimpleGraph.fromRel_adj, Finset.notMem_empty,
        iff_false]
      rintro ⟨_, ⟨_, hxC, _⟩ | ⟨_, _, hxC⟩⟩ <;> exact hx hxC
    change (K'.neighborFinset x).card = 0
    rw [hnbr]
    rfl
  have hsum : ∑ x ∈ C, K.degree x = ∑ x : V, K'.degree x := by
    calc ∑ x ∈ C, K.degree x
        = ∑ x ∈ C, K'.degree x := Finset.sum_congr rfl (fun x hx => (hdeg_C x hx).symm)
      _ = ∑ x : V, K'.degree x :=
          Finset.sum_subset (Finset.subset_univ C) (fun x _ hx => hdeg_notC x hx)
  rw [hsum, K'.sum_degrees_eq_twice_card_edges]
  exact ⟨K'.edgeFinset.card, by ring⟩

/-- Every degree-`1` vertex in a finite graph of max degree `≤ 2` has a unique other degree-`1`
    vertex in its connected component. -/
theorem existsUnique_deg_one_partner (K : SimpleGraph V) [DecidableRel K.Adj]
    (hdeg2 : ∀ v : V, K.degree v ≤ 2) {u : V} (hu1 : K.degree u = 1) :
    ∃! v : V, v ≠ u ∧ K.Reachable u v ∧ K.degree v = 1 := by
  classical
  let C : Finset V := Finset.univ.filter (fun x => K.Reachable u x)
  have heven : Even (∑ x ∈ C, K.degree x) := even_sum_degrees_component K u
  let C1 : Finset V := C.filter (fun x => K.degree x = 1)
  have hmod : (∑ x ∈ C, K.degree x) % 2 = C1.card % 2 := by
    have hsum_mod : (∑ x ∈ C, K.degree x) % 2 = (∑ x ∈ C, K.degree x % 2) % 2 :=
      Finset.sum_nat_mod _ _ _
    rw [hsum_mod]
    have hterm : ∀ x ∈ C, K.degree x % 2 = if K.degree x = 1 then 1 else 0 := by
      intro x _
      have := hdeg2 x
      split_ifs <;> omega
    rw [Finset.sum_congr rfl hterm, Finset.sum_boole]
    rfl
  have hC1_even : C1.card % 2 = 0 := by
    rw [← hmod]
    exact Nat.even_iff.mp heven
  have hu_mem : u ∈ C1 := by
    simp [C1, C, hu1]
  have hcard_ge_two : 2 ≤ C1.card := by
    have hpos : 1 ≤ C1.card := Finset.one_le_card.mpr ⟨u, hu_mem⟩
    omega
  have hne_empty : (C1.erase u).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem hu_mem]
    omega
  obtain ⟨v, hv⟩ := hne_empty
  have hv_ne : v ≠ u := (Finset.mem_erase.mp hv).1
  have hv_C1 := (Finset.mem_erase.mp hv).2
  simp only [C1, C, Finset.mem_filter, Finset.mem_univ, true_and] at hv_C1
  refine ⟨v, ⟨hv_ne, hv_C1.1, hv_C1.2⟩, ?_⟩
  intro w ⟨hw_ne, hw_reach, hw1⟩
  rcases at_most_two_deg_one_in_component K hdeg2 hu1 hv_C1.2 hw1 hv_C1.1 hw_reach with
    rfl | rfl | heq
  · exact (hv_ne rfl).elim
  · exact (hw_ne rfl).elim
  · exact heq.symm

end MaxDegTwo

section KempeOps

variable {V : Type*} {H : SimpleGraph V} {D : ℕ}

/-- The two-color Kempe subgraph induced by edges colored `α` or `β`. -/
def kempeGraph (c : PartialColoring H D) (α β : Fin D) : SimpleGraph V where
  Adj u v := u ≠ v ∧ (c.val s(u, v) = some α ∨ c.val s(u, v) = some β)
  symm := ⟨by
    intro u v ⟨hne, h⟩
    refine ⟨hne.symm, ?_⟩
    simpa [Sym2.eq_swap] using h⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- Swap colors `α` and `β` on an `Option (Fin D)`. -/
def swapOpt [DecidableEq (Fin D)] (α β : Fin D) : Option (Fin D) → Option (Fin D)
  | none => none
  | some γ => some (Equiv.swap α β γ)

lemma swapOpt_involutive [DecidableEq (Fin D)] (α β : Fin D) (x : Option (Fin D)) :
    swapOpt α β (swapOpt α β x) = x := by
  cases x with
  | none => rfl
  | some γ => simp [swapOpt]

lemma swapOpt_eq_some_iff [DecidableEq (Fin D)] (α β γ : Fin D) (x : Option (Fin D)) :
    swapOpt α β x = some γ ↔ x = some (Equiv.swap α β γ) := by
  cases x with
  | none => simp [swapOpt]
  | some δ =>
    simp only [swapOpt, Option.some.injEq]
    constructor
    · intro h; rw [← h]; simp
    · intro h; rw [h]; simp

lemma swapOpt_eq_none_iff [DecidableEq (Fin D)] (α β : Fin D) (x : Option (Fin D)) :
    swapOpt α β x = none ↔ x = none := by
  cases x <;> simp [swapOpt]

lemma swapOpt_of_ne [DecidableEq (Fin D)] {α β γ : Fin D} (h1 : γ ≠ α) (h2 : γ ≠ β) :
    swapOpt α β (some γ) = some γ := by
  simp [swapOpt, Equiv.swap_apply_of_ne_of_ne h1 h2]

/-- In `kempeGraph c α β` (with `α ≠ β`), every vertex has degree at most `2`. -/
theorem kempeGraph_degree_le_two [Fintype V] [DecidableEq V]
    (c : PartialColoring H D) {α β : Fin D} [DecidableRel (kempeGraph c α β).Adj] (v : V) :
    (kempeGraph c α β).degree v ≤ 2 := by
  classical
  let f : V → Fin 2 := fun w => if c.val s(v, w) = some α then 0 else 1
  have hinj : Set.InjOn f ((kempeGraph c α β).neighborFinset v : Set V) := by
    intro w₁ hw₁ w₂ hw₂ heq
    have h1 := ((kempeGraph c α β).mem_neighborFinset v w₁).mp (by simpa using hw₁)
    have h2 := ((kempeGraph c α β).mem_neighborFinset v w₂).mp (by simpa using hw₂)
    dsimp [f] at heq
    split_ifs at heq with ha1 ha2 ha2
    · exact c.proper ha1 ha2
    · cases heq
    · cases heq
    · have hb1 : c.val s(v, w₁) = some β := h1.2.resolve_left ha1
      have hb2 : c.val s(v, w₂) = some β := h2.2.resolve_left ha2
      exact c.proper hb1 hb2
  calc (kempeGraph c α β).degree v
      = ((kempeGraph c α β).neighborFinset v).card := rfl
    _ = (((kempeGraph c α β).neighborFinset v).image f).card :=
          (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.univ : Finset (Fin 2)).card := Finset.card_le_univ _
    _ = 2 := by decide

/-- Exact degree of vertex `v` in `kempeGraph c α β` when `α ≠ β`:
    `0` if both `α, β ∈ c.missing v`, `1` if exactly one is missing, `2` if neither is missing. -/
theorem kempeGraph_degree_eq [Fintype V] [DecidableEq V]
    (c : PartialColoring H D) {α β : Fin D} (hαβ : α ≠ β)
    [DecidableRel (kempeGraph c α β).Adj] (v : V) :
    (kempeGraph c α β).degree v =
      (if α ∈ c.missing v then 0 else 1) + (if β ∈ c.missing v then 0 else 1) := by
  classical
  have hdisj : Disjoint
      (Finset.univ.filter (fun w : V => c.val s(v, w) = some α))
      (Finset.univ.filter (fun w : V => c.val s(v, w) = some β)) := by
    rw [Finset.disjoint_left]
    intro w hw1 hw2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw1 hw2
    exact hαβ (Option.some.inj (hw1.symm.trans hw2))
  have hunion : (kempeGraph c α β).neighborFinset v =
      Finset.univ.filter (fun w : V => c.val s(v, w) = some α) ∪
      Finset.univ.filter (fun w : V => c.val s(v, w) = some β) := by
    ext w
    rw [SimpleGraph.mem_neighborFinset]
    simp only [kempeGraph, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · exact fun h => h.2
    · intro h
      refine ⟨?_, h⟩
      have hadj : H.Adj v w := c.only_edges (by rcases h with h | h <;> simp [h])
      exact hadj.ne
  have hcard_one : ∀ γ : Fin D,
      (Finset.univ.filter (fun w : V => c.val s(v, w) = some γ)).card =
        if γ ∈ c.missing v then 0 else 1 := by
    intro γ
    by_cases hm : γ ∈ c.missing v
    · simp only [hm, ↓reduceIte, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro w _
      exact (c.mem_missing_iff v γ).mp hm w
    · simp only [hm, ↓reduceIte]
      rw [c.mem_missing_iff] at hm
      push Not at hm
      obtain ⟨w, hw⟩ := hm
      have heq : Finset.univ.filter (fun u : V => c.val s(v, u) = some γ) = {w} := by
        ext u
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        exact ⟨fun hu => c.proper hu hw, fun hu => hu ▸ hw⟩
      rw [heq, Finset.card_singleton]
  calc (kempeGraph c α β).degree v
      = ((kempeGraph c α β).neighborFinset v).card := rfl
    _ = (Finset.univ.filter (fun w : V => c.val s(v, w) = some α)).card +
        (Finset.univ.filter (fun w : V => c.val s(v, w) = some β)).card := by
          rw [hunion, Finset.card_union_of_disjoint hdisj]
    _ = _ := by rw [hcard_one α, hcard_one β]

/-- Underlying edge-color function for swapping `α` and `β` on the component of `root`. -/
noncomputable def swapCompVal (c : PartialColoring H D) (α β : Fin D) (root : V)
    (e : Sym2 V) : Option (Fin D) :=
  letI : Decidable (∀ x ∈ e, (kempeGraph c α β).Reachable root x) := Classical.propDecidable _
  if ∀ x ∈ e, (kempeGraph c α β).Reachable root x then swapOpt α β (c.val e) else c.val e

lemma swapCompVal_eq (c : PartialColoring H D) (α β : Fin D) (root u v : V)
    [Decidable ((kempeGraph c α β).Reachable root u)] :
    swapCompVal c α β root s(u, v) =
      if (kempeGraph c α β).Reachable root u then
        swapOpt α β (c.val s(u, v))
      else c.val s(u, v) := by
  classical
  unfold swapCompVal
  by_cases hu : (kempeGraph c α β).Reachable root u
  · simp only [hu, ↓reduceIte]
    split_ifs with hall
    · rfl
    · have hv : ¬ (kempeGraph c α β).Reachable root v := by
        intro hv
        apply hall
        intro x hx
        rcases Sym2.mem_iff.mp hx with rfl | rfl <;> assumption
      cases hc : c.val s(u, v) with
      | none => simp [swapOpt]
      | some δ =>
        have hne1 : δ ≠ α := by
          intro h
          have hadj : (kempeGraph c α β).Adj u v :=
            ⟨(c.only_edges (by simp [hc])).ne, Or.inl (hc.trans (congrArg some h))⟩
          exact hv (hu.trans hadj.reachable)
        have hne2 : δ ≠ β := by
          intro h
          have hadj : (kempeGraph c α β).Adj u v :=
            ⟨(c.only_edges (by simp [hc])).ne, Or.inr (hc.trans (congrArg some h))⟩
          exact hv (hu.trans hadj.reachable)
        exact (swapOpt_of_ne hne1 hne2).symm
  · simp only [hu, ↓reduceIte]
    split_ifs with hall
    · exact (hu (hall u (Sym2.mem_mk_left u v))).elim
    · rfl

lemma swapCompVal_only_edges (c : PartialColoring H D) (α β : Fin D) (root : V)
    {u v : V} (hne : swapCompVal c α β root s(u, v) ≠ none) : H.Adj u v := by
  classical
  rw [swapCompVal_eq] at hne
  split_ifs at hne
  · rw [ne_eq, swapOpt_eq_none_iff] at hne
    exact c.only_edges hne
  · exact c.only_edges hne

lemma swapCompVal_proper (c : PartialColoring H D) (α β : Fin D) (root : V)
    {u v w : V} {γ : Fin D}
    (h1 : swapCompVal c α β root s(u, v) = some γ)
    (h2 : swapCompVal c α β root s(u, w) = some γ) : v = w := by
  classical
  rw [swapCompVal_eq] at h1 h2
  split_ifs at h1 h2
  · rw [swapOpt_eq_some_iff] at h1 h2
    exact c.proper h1 h2
  · exact c.proper h1 h2

/-- Swap `α` and `β` on the connected component of `root` in `kempeGraph c α β`. -/
noncomputable def PartialColoring.swapComp (c : PartialColoring H D) (α β : Fin D) (root : V) :
    PartialColoring H D where
  val := swapCompVal c α β root
  only_edges := swapCompVal_only_edges c α β root
  proper := swapCompVal_proper c α β root

lemma PartialColoring.swapComp_val_eq (c : PartialColoring H D) (α β : Fin D) (root u v : V)
    [Decidable ((kempeGraph c α β).Reachable root u)] :
    (c.swapComp α β root).val s(u, v) =
      if (kempeGraph c α β).Reachable root u then
        swapOpt α β (c.val s(u, v))
      else c.val s(u, v) :=
  swapCompVal_eq c α β root u v

lemma PartialColoring.swapComp_val_of_reachable (c : PartialColoring H D) (α β : Fin D)
    {root u : V} (v : V) (hu : (kempeGraph c α β).Reachable root u) :
    (c.swapComp α β root).val s(u, v) = swapOpt α β (c.val s(u, v)) := by
  classical
  rw [c.swapComp_val_eq]
  simp only [hu, ↓reduceIte]

lemma PartialColoring.swapComp_val_of_not_reachable (c : PartialColoring H D) (α β : Fin D)
    {root u : V} (v : V) (hu : ¬ (kempeGraph c α β).Reachable root u) :
    (c.swapComp α β root).val s(u, v) = c.val s(u, v) := by
  classical
  rw [c.swapComp_val_eq]
  simp only [hu, ↓reduceIte]

lemma PartialColoring.swapComp_isTotalOn (c : PartialColoring H D) (α β : Fin D) (root : V)
    {e : Sym2 V} (htot : c.isTotalOn e) :
    (c.swapComp α β root).isTotalOn e := by
  classical
  intro e' he' hne
  induction e' using Sym2.ind with
  | _ u v =>
    rw [c.swapComp_val_eq]
    split_ifs
    · rw [ne_eq, swapOpt_eq_none_iff]
      exact htot s(u, v) he' hne
    · exact htot s(u, v) he' hne

lemma PartialColoring.swapComp_val_none (c : PartialColoring H D) (α β : Fin D) (root : V)
    {u v : V} (h : c.val s(u, v) = none) :
    (c.swapComp α β root).val s(u, v) = none := by
  classical
  rw [c.swapComp_val_eq, h]
  split_ifs <;> simp [swapOpt]

lemma PartialColoring.swapComp_val_of_ne (c : PartialColoring H D) (α β : Fin D) (root : V)
    {u v : V} {γ : Fin D} (h : c.val s(u, v) = some γ) (h1 : γ ≠ α) (h2 : γ ≠ β) :
    (c.swapComp α β root).val s(u, v) = some γ := by
  classical
  rw [c.swapComp_val_eq, h]
  split_ifs
  · exact swapOpt_of_ne h1 h2
  · rfl

lemma PartialColoring.swapComp_kempeGraph_eq (c : PartialColoring H D) (α β : Fin D) (root : V) :
    kempeGraph (c.swapComp α β root) α β = kempeGraph c α β := by
  classical
  ext u v
  simp only [kempeGraph]
  rw [c.swapComp_val_eq]
  constructor
  · rintro ⟨hne, h⟩
    refine ⟨hne, ?_⟩
    split_ifs at h
    · rcases h with h | h <;> rw [swapOpt_eq_some_iff] at h
      · exact Or.inr (by simpa using h)
      · exact Or.inl (by simpa using h)
    · exact h
  · rintro ⟨hne, h⟩
    refine ⟨hne, ?_⟩
    split_ifs
    · rcases h with h | h <;> simp [h, swapOpt]
    · exact h

lemma PartialColoring.swapComp_involutive (c : PartialColoring H D) (α β : Fin D) (root : V) :
    (c.swapComp α β root).swapComp α β root = c := by
  classical
  ext e
  induction e using Sym2.ind with
  | _ u v =>
    by_cases hu : (kempeGraph c α β).Reachable root u
    · have hu' : (kempeGraph (c.swapComp α β root) α β).Reachable root u := by
        rwa [c.swapComp_kempeGraph_eq]
      rw [(c.swapComp α β root).swapComp_val_of_reachable α β v hu',
        c.swapComp_val_of_reachable α β v hu, swapOpt_involutive]
    · have hu' : ¬ (kempeGraph (c.swapComp α β root) α β).Reachable root u := by
        rwa [c.swapComp_kempeGraph_eq]
      rw [(c.swapComp α β root).swapComp_val_of_not_reachable α β v hu',
        c.swapComp_val_of_not_reachable α β v hu]

lemma PartialColoring.mem_missing_swapComp_of_reachable (c : PartialColoring H D) (α β : Fin D)
    {root v : V} (hv : (kempeGraph c α β).Reachable root v) (γ : Fin D) :
    γ ∈ (c.swapComp α β root).missing v ↔ Equiv.swap α β γ ∈ c.missing v := by
  rw [PartialColoring.mem_missing_iff, PartialColoring.mem_missing_iff]
  constructor
  · intro h u hu
    have := h u
    rw [c.swapComp_val_of_reachable α β u hv, hu] at this
    simp [swapOpt] at this
  · intro h u hu
    rw [c.swapComp_val_of_reachable α β u hv, swapOpt_eq_some_iff] at hu
    exact h u hu

lemma PartialColoring.missing_swapComp_of_not_reachable (c : PartialColoring H D) (α β : Fin D)
    (root v : V) (hnot : ¬ (kempeGraph c α β).Reachable root v) :
    (c.swapComp α β root).missing v = c.missing v := by
  ext γ
  rw [PartialColoring.mem_missing_iff, PartialColoring.mem_missing_iff]
  simp only [c.swapComp_val_of_not_reachable α β _ hnot]

lemma PartialColoring.missing_swapComp_of_both_present (c : PartialColoring H D) (α β : Fin D)
    (root v : V) (hα : α ∉ c.missing v) (hβ : β ∉ c.missing v) :
    (c.swapComp α β root).missing v = c.missing v := by
  by_cases hv : (kempeGraph c α β).Reachable root v
  · ext γ
    rw [c.mem_missing_swapComp_of_reachable α β hv]
    by_cases h1 : γ = α
    · subst h1; simp [hα, hβ]
    · by_cases h2 : γ = β
      · subst h2; simp [hα, hβ]
      · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
  · exact c.missing_swapComp_of_not_reachable α β root v hv

lemma PartialColoring.mem_missing_swapComp_of_ne (c : PartialColoring H D) (α β : Fin D)
    (root v : V) {γ : Fin D} (h1 : γ ≠ α) (h2 : γ ≠ β) :
    γ ∈ (c.swapComp α β root).missing v ↔ γ ∈ c.missing v := by
  by_cases hv : (kempeGraph c α β).Reachable root v
  · rw [c.mem_missing_swapComp_of_reachable α β hv, Equiv.swap_apply_of_ne_of_ne h1 h2]
  · rw [c.missing_swapComp_of_not_reachable α β root v hv]

lemma kempeGraph_degree_eq_one_of_xor [Fintype V] [DecidableEq V]
    (c : PartialColoring H D) {α β : Fin D} (hαβ : α ≠ β)
    [DecidableRel (kempeGraph c α β).Adj] (u : V)
    (hu : (α ∈ c.missing u ∧ β ∉ c.missing u) ∨ (α ∉ c.missing u ∧ β ∈ c.missing u)) :
    (kempeGraph c α β).degree u = 1 := by
  rw [kempeGraph_degree_eq c hαβ u]
  rcases hu with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2]

/-- When `u` has degree `1` in `kempeGraph c α β` (`α ≠ β`), its unique other degree-`1` partner
    in its Kempe component. -/
noncomputable def kempePartner [Fintype V] [DecidableEq V]
    (c : PartialColoring H D) {α β : Fin D} (hαβ : α ≠ β)
    (u : V) (hu : (α ∈ c.missing u ∧ β ∉ c.missing u) ∨ (α ∉ c.missing u ∧ β ∈ c.missing u)) :
    V :=
  let : DecidableRel (kempeGraph c α β).Adj := Classical.decRel _
  Classical.choose (existsUnique_deg_one_partner (kempeGraph c α β)
    (kempeGraph_degree_le_two c) (kempeGraph_degree_eq_one_of_xor c hαβ u hu))

theorem kempePartner_spec [Fintype V] [DecidableEq V]
    (c : PartialColoring H D) {α β : Fin D} (hαβ : α ≠ β)
    (u : V) (hu : (α ∈ c.missing u ∧ β ∉ c.missing u) ∨ (α ∉ c.missing u ∧ β ∈ c.missing u)) :
    let v := kempePartner c hαβ u hu
    v ≠ u ∧ (kempeGraph c α β).Reachable u v ∧
      ((α ∈ c.missing v ∧ β ∉ c.missing v) ∨ (α ∉ c.missing v ∧ β ∈ c.missing v)) ∧
      ∀ w : V, w ≠ u → (kempeGraph c α β).Reachable u w →
        ((α ∈ c.missing w ∧ β ∉ c.missing w) ∨ (α ∉ c.missing w ∧ β ∈ c.missing w)) → w = v := by
  let : DecidableRel (kempeGraph c α β).Adj := Classical.decRel _
  have hspec := Classical.choose_spec (existsUnique_deg_one_partner (kempeGraph c α β)
    (kempeGraph_degree_le_two c) (kempeGraph_degree_eq_one_of_xor c hαβ u hu))
  have hdeg_iff : ∀ w : V, (kempeGraph c α β).degree w = 1 ↔
      ((α ∈ c.missing w ∧ β ∉ c.missing w) ∨ (α ∉ c.missing w ∧ β ∈ c.missing w)) := by
    intro w
    rw [kempeGraph_degree_eq c hαβ w]
    by_cases h1 : α ∈ c.missing w <;> by_cases h2 : β ∈ c.missing w <;> simp [h1, h2]
  refine ⟨hspec.1.1, hspec.1.2.1, (hdeg_iff _).mp hspec.1.2.2, ?_⟩
  intro w hne hreach hxor
  exact hspec.2 w ⟨hne, hreach, (hdeg_iff w).mpr hxor⟩

end KempeOps

end TreewidthEdgeColoring
