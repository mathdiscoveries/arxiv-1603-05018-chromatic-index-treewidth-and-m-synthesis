/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import TreewidthEdgeColoring.Kempe

import Mathlib.Tactic.Push

/-!
# Critical-Graph Edge-Coloring Lemmas (Self-Contained Pure-Kernel Proofs)

Proves all three classical critical-graph lemmas from scratch for any minimal non-`D`-edge-colorable
graph `H` with `maxDegree H ≤ D`:
1. `multifan_missing_pairwise_disjoint`: direct-reach multifan disjointness corollary of the full
   multifan elementary property (restricting to neighbors `z` reached directly by a color missing
   at `y`; the full arbitrary-fan elementary property is established in the supporting library by
   `full_multifan_pairwise_disjoint` for arbitrary-fan pairwise disjointness and
   `multifan_disjoint_x` for disjointness from the center's missing colors `M(x)`).
2. `vizing_adjacency_lemma`: Vizing's Adjacency Lemma (Cao & Chen Lemma 2).
3. `kierstead_four_vertex_overlap_le_one`: 4-vertex Kierstead path overlap bound `|M(t) ∩ U| ≤ 1`
   (Cao & Chen Lemma 3), including the case `d(x) = d(z) = D`.
-/

@[expose] public section

namespace TreewidthEdgeColoring

open Finset SimpleGraph

section Helpers

variable {V : Type*} [DecidableEq V] {H : SimpleGraph V} {D : ℕ}

/-- Helper: if `c` colors `H - xy` and `c(xz) = γ ∈ M(y)`, shifting `γ` from `xz` to `xy` yields
    a valid partial coloring `c₁` of `H - xz`. -/
def shiftEdgeVal (c : PartialColoring H D) (x y z : V) (γ : Fin D) (e : Sym2 V) : Option (Fin D) :=
  if e = s(x, y) then some γ
  else if e = s(x, z) then none
  else c.val e

lemma shiftEdgeVal_only_edges (c : PartialColoring H D) {x y z : V} {γ : Fin D}
    (hxy : H.Adj x y) {u v : V} (hne : shiftEdgeVal c x y z γ s(u, v) ≠ none) : H.Adj u v := by
  unfold shiftEdgeVal at hne
  by_cases h1 : s(u, v) = s(x, y)
  · rcases Sym2.eq_iff.mp h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hxy
    · exact hxy.symm
  · by_cases h2 : s(u, v) = s(x, z)
    · simp only [h1, ↓reduceIte] at hne
      simp only [h2, ↓reduceIte] at hne
      exact (hne rfl).elim
    · simp only [h1, ↓reduceIte] at hne
      simp only [h2, ↓reduceIte] at hne
      exact c.only_edges hne

lemma shiftEdgeVal_proper (c : PartialColoring H D) {x y z : V} {γ : Fin D}
    (hxy : H.Adj x y) (_hnone : c.val s(x, y) = none)
    (hxz : c.val s(x, z) = some γ) (hγy : γ ∈ c.missing y)
    {u v w : V} {δ : Fin D}
    (h1 : shiftEdgeVal c x y z γ s(u, v) = some δ)
    (h2 : shiftEdgeVal c x y z γ s(u, w) = some δ) : v = w := by
  unfold shiftEdgeVal at h1 h2
  by_cases e1 : s(u, v) = s(x, y)
  · simp only [e1, ↓reduceIte] at h1
    cases Option.some.inj h1
    by_cases e2 : s(u, w) = s(x, y)
    · rcases Sym2.eq_iff.mp e1 with ⟨hux, hvy⟩ | ⟨huy, hvx⟩ <;>
      rcases Sym2.eq_iff.mp e2 with ⟨hux2, hwy⟩ | ⟨huy2, hwx⟩
      · exact hvy.trans hwy.symm
      · exact (hxy.ne (hux.symm.trans huy2)).elim
      · exact (hxy.ne (hux2.symm.trans huy)).elim
      · exact hvx.trans hwx.symm
    · simp only [e2, ↓reduceIte] at h2
      by_cases e2z : s(u, w) = s(x, z)
      · simp only [e2z, ↓reduceIte] at h2; cases h2
      · simp only [e2z, ↓reduceIte] at h2
        rcases Sym2.eq_iff.mp e1 with ⟨hux, _⟩ | ⟨huy, _⟩
        · rw [hux] at h2
          have hwz : w = z := c.proper h2 hxz
          exact (e2z (by rw [hux, hwz])).elim
        · rw [huy] at h2
          exact ((c.mem_missing_iff y γ).mp hγy w h2).elim
  · simp only [e1, ↓reduceIte] at h1
    by_cases e1z : s(u, v) = s(x, z)
    · simp only [e1z, ↓reduceIte] at h1; cases h1
    · simp only [e1z, ↓reduceIte] at h1
      by_cases e2 : s(u, w) = s(x, y)
      · simp only [e2, ↓reduceIte] at h2
        cases Option.some.inj h2
        rcases Sym2.eq_iff.mp e2 with ⟨hux, _⟩ | ⟨huy, _⟩
        · rw [hux] at h1
          have hvz : v = z := c.proper h1 hxz
          exact (e1z (by rw [hux, hvz])).elim
        · rw [huy] at h1
          exact ((c.mem_missing_iff y γ).mp hγy v h1).elim
      · simp only [e2, ↓reduceIte] at h2
        by_cases e2z : s(u, w) = s(x, z)
        · simp only [e2z, ↓reduceIte] at h2; cases h2
        · simp only [e2z, ↓reduceIte] at h2
          exact c.proper h1 h2

def PartialColoring.shiftEdge (c : PartialColoring H D) {x y z : V} {γ : Fin D}
    (hxy : H.Adj x y) (hnone : c.val s(x, y) = none)
    (hxz : c.val s(x, z) = some γ) (hγy : γ ∈ c.missing y) :
    PartialColoring H D where
  val := shiftEdgeVal c x y z γ
  only_edges := shiftEdgeVal_only_edges c hxy
  proper := shiftEdgeVal_proper c hxy hnone hxz hγy

lemma PartialColoring.shiftEdge_isTotalOn (c : PartialColoring H D) {x y z : V} {γ : Fin D}
    (hxy : H.Adj x y) (hnone : c.val s(x, y) = none)
    (hxz : c.val s(x, z) = some γ) (hγy : γ ∈ c.missing y)
    (htot : c.isTotalOn s(x, y)) :
    (c.shiftEdge hxy hnone hxz hγy).isTotalOn s(x, z) := by
  intro e' he' hne
  dsimp [PartialColoring.shiftEdge, shiftEdgeVal]
  by_cases h1 : e' = s(x, y)
  · simp [h1]
  · simp only [h1, hne, ↓reduceIte]
    exact htot e' he' h1

lemma PartialColoring.shiftEdge_val_uncolored (c : PartialColoring H D) {x y z : V} {γ : Fin D}
    (hxy : H.Adj x y) (hnone : c.val s(x, y) = none)
    (hxz : c.val s(x, z) = some γ) (hγy : γ ∈ c.missing y) :
    (c.shiftEdge hxy hnone hxz hγy).val s(x, z) = none := by
  have hyz : s(x, z) ≠ s(x, y) := by
    intro heq
    rw [heq, hnone] at hxz
    cases hxz
  simp [PartialColoring.shiftEdge, shiftEdgeVal, hyz]

lemma PartialColoring.shiftEdge_val_other (c : PartialColoring H D) {x y z : V} {γ : Fin D}
    (hxy : H.Adj x y) (hnone : c.val s(x, y) = none)
    (hxz : c.val s(x, z) = some γ) (hγy : γ ∈ c.missing y)
    {e : Sym2 V} (h1 : e ≠ s(x, y)) (h2 : e ≠ s(x, z)) :
    (c.shiftEdge hxy hnone hxz hγy).val e = c.val e := by
  simp [PartialColoring.shiftEdge, shiftEdgeVal, h1, h2]

lemma PartialColoring.shiftEdge_missing_x (c : PartialColoring H D) {x y z : V} {γ : Fin D}
    (hxy : H.Adj x y) (hnone : c.val s(x, y) = none)
    (hxz : c.val s(x, z) = some γ) (hγy : γ ∈ c.missing y) :
    (c.shiftEdge hxy hnone hxz hγy).missing x = c.missing x := by
  ext δ
  rw [PartialColoring.mem_missing_iff, PartialColoring.mem_missing_iff]
  constructor
  · intro h u hu
    by_cases huz : u = z
    · subst huz
      have hδγ : δ = γ := (Option.some.inj (hxz.symm.trans hu)).symm
      subst hδγ
      have := h y
      simp [PartialColoring.shiftEdge, shiftEdgeVal] at this
    · have hne1 : s(x, u) ≠ s(x, y) := by
        intro heq
        rw [heq, hnone] at hu
        cases hu
      have hne2 : s(x, u) ≠ s(x, z) := by
        intro heq
        rcases Sym2.eq_iff.mp heq with ⟨_, rfl⟩ | ⟨h', _⟩
        · exact huz rfl
        · exact (c.only_edges (by simp [hxz])).ne h'
      have := h u
      rw [c.shiftEdge_val_other hxy hnone hxz hγy hne1 hne2] at this
      exact this hu
  · intro h u hu
    dsimp [PartialColoring.shiftEdge, shiftEdgeVal] at hu
    by_cases h1 : s(x, u) = s(x, y)
    · simp only [h1, ↓reduceIte] at hu
      cases Option.some.inj hu
      exact h z hxz
    · simp only [h1, ↓reduceIte] at hu
      by_cases h2 : s(x, u) = s(x, z)
      · simp only [h2, ↓reduceIte] at hu; cases hu
      · simp only [h2, ↓reduceIte] at hu; exact h u hu

lemma PartialColoring.shiftEdge_missing_z (c : PartialColoring H D) {x y z : V} {γ : Fin D}
    (hxy : H.Adj x y) (hnone : c.val s(x, y) = none)
    (hxz : c.val s(x, z) = some γ) (hγy : γ ∈ c.missing y) :
    (c.shiftEdge hxy hnone hxz hγy).missing z = insert γ (c.missing z) := by
  have hyz : y ≠ z := by
    intro rfl
    rw [hnone] at hxz
    cases hxz
  have hxz_adj : H.Adj x z := c.only_edges (by simp [hxz])
  ext δ
  simp only [Finset.mem_insert, PartialColoring.mem_missing_iff]
  constructor
  · intro h
    by_cases hδγ : δ = γ
    · exact Or.inl hδγ
    · right
      intro u hu
      have hne1 : s(z, u) ≠ s(x, y) := by
        intro heq
        rcases Sym2.eq_iff.mp heq with ⟨h', _⟩ | ⟨h', _⟩
        · exact hxz_adj.ne h'.symm
        · exact hyz h'.symm
      have hne2 : s(z, u) ≠ s(x, z) := by
        intro heq
        rw [heq, hxz] at hu
        exact hδγ (Option.some.inj hu).symm
      have := h u
      rw [c.shiftEdge_val_other hxy hnone hxz hγy hne1 hne2] at this
      exact this hu
  · rintro (rfl | h) u hu
    · dsimp [PartialColoring.shiftEdge, shiftEdgeVal] at hu
      by_cases h1 : s(z, u) = s(x, y)
      · rcases Sym2.eq_iff.mp h1 with ⟨h', _⟩ | ⟨h', _⟩
        · exact hxz_adj.ne h'.symm
        · exact hyz h'.symm
      · simp only [h1, ↓reduceIte] at hu
        by_cases h2 : s(z, u) = s(x, z)
        · simp only [h2, ↓reduceIte] at hu; cases hu
        · simp only [h2, ↓reduceIte] at hu
          have hzx : c.val s(z, x) = some δ := by rwa [Sym2.eq_swap]
          have hux : u = x := c.proper hu hzx
          subst hux
          exact h2 Sym2.eq_swap
    · dsimp [PartialColoring.shiftEdge, shiftEdgeVal] at hu
      by_cases h1 : s(z, u) = s(x, y)
      · rcases Sym2.eq_iff.mp h1 with ⟨h', _⟩ | ⟨h', _⟩
        · exact hxz_adj.ne h'.symm
        · exact hyz h'.symm
      · simp only [h1, ↓reduceIte] at hu
        by_cases h2 : s(z, u) = s(x, z)
        · simp only [h2, ↓reduceIte] at hu; cases hu
        · simp only [h2, ↓reduceIte] at hu; exact h u hu

lemma PartialColoring.shiftEdge_missing_y (c : PartialColoring H D) {x y z : V} {γ : Fin D}
    (hxy : H.Adj x y) (hnone : c.val s(x, y) = none)
    (hxz : c.val s(x, z) = some γ) (hγy : γ ∈ c.missing y) :
    (c.shiftEdge hxy hnone hxz hγy).missing y = (c.missing y).erase γ := by
  have hyz : y ≠ z := by
    intro rfl
    rw [hnone] at hxz
    cases hxz
  ext δ
  simp only [Finset.mem_erase, PartialColoring.mem_missing_iff]
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · intro rfl
      have := h x
      simp [PartialColoring.shiftEdge, shiftEdgeVal, Sym2.eq_swap] at this
    · intro u hu
      have hne1 : s(y, u) ≠ s(x, y) := by
        intro heq
        rw [heq, hnone] at hu
        cases hu
      have hne2 : s(y, u) ≠ s(x, z) := by
        intro heq
        rcases Sym2.eq_iff.mp heq with ⟨h', _⟩ | ⟨h', _⟩
        · exact hxy.ne h'.symm
        · exact hyz h'
      have := h u
      rw [c.shiftEdge_val_other hxy hnone hxz hγy hne1 hne2] at this
      exact this hu
  · rintro ⟨hδγ, h⟩ u hu
    dsimp [PartialColoring.shiftEdge, shiftEdgeVal] at hu
    by_cases h1 : s(y, u) = s(x, y)
    · simp only [h1, ↓reduceIte] at hu
      exact hδγ (Option.some.inj hu).symm
    · simp only [h1, ↓reduceIte] at hu
      by_cases h2 : s(y, u) = s(x, z)
      · simp only [h2, ↓reduceIte] at hu; cases hu
      · simp only [h2, ↓reduceIte] at hu; exact h u hu

lemma PartialColoring.shiftEdge_missing_other (c : PartialColoring H D) {x y z w : V} {γ : Fin D}
    (hxy : H.Adj x y) (hnone : c.val s(x, y) = none)
    (hxz : c.val s(x, z) = some γ) (hγy : γ ∈ c.missing y)
    (hwx : w ≠ x) (hwy : w ≠ y) (hwz : w ≠ z) :
    (c.shiftEdge hxy hnone hxz hγy).missing w = c.missing w := by
  ext δ
  simp only [PartialColoring.mem_missing_iff]
  have hval : ∀ u, (c.shiftEdge hxy hnone hxz hγy).val s(w, u) = c.val s(w, u) := by
    intro u
    apply c.shiftEdge_val_other hxy hnone hxz hγy
    · intro heq
      rcases Sym2.eq_iff.mp heq with ⟨rfl, _⟩ | ⟨rfl, _⟩
      · exact hwx rfl
      · exact hwy rfl
    · intro heq
      rcases Sym2.eq_iff.mp heq with ⟨rfl, _⟩ | ⟨rfl, _⟩
      · exact hwx rfl
      · exact hwz rfl
  simp [hval]

/-- If `c` is total outside the edge `s(x, y)` in a non-`D`-colorable graph `H`, and `α ∈ M(x)`, `β ∈ M(y)`
    (`α ≠ β`), then `x` and `y` MUST lie in the same `(α, β)`-Kempe component. -/
lemma kempe_reachable_endpoints {H : SimpleGraph V} {D : ℕ}
    (hnc : ¬ IsEdgeColorable H D) (c : PartialColoring H D) {x y : V}
    (hxy : H.Adj x y) (htot : c.isTotalOn s(x, y))
    {α β : Fin D} (hαx : α ∈ c.missing x) (hβy : β ∈ c.missing y) :
    (kempeGraph c α β).Reachable x y := by
  by_contra hnot
  let c' := c.swapComp α β y
  have htot' : c'.isTotalOn s(x, y) := c.swapComp_isTotalOn α β y htot
  have hαx' : α ∈ c'.missing x := by
    rw [c.missing_swapComp_of_not_reachable α β y x (fun hr => hnot hr.symm)]
    exact hαx
  have hαy' : α ∈ c'.missing y := by
    rw [c.mem_missing_swapComp_of_reachable α β (SimpleGraph.Reachable.refl y)]
    simpa using hβy
  exact Finset.disjoint_left.mp (c'.disjoint_missing_endpoints hnc hxy htot') hαx' hαy'

/-- Three-edge simultaneous recoloring contradiction (helper K0a):
    given `c` total outside the uncolored edge `s(x, z)`, `c(xy) = γ`, `c(zt) = γ`, `τ ∈ M(x) ∩ M(y)`, `α ∈ M(z) ∩ M(t)`,
    `τ ≠ α`, and pairwise distinct `y, x, z, t`, setting `xy ← τ`, `xz ← γ`, `zt ← α` gives a
    full proper `D`-edge-coloring of `H`, contradicting `¬ IsEdgeColorable H D`. -/
lemma recolor_three_edges_contradiction {H : SimpleGraph V} {D : ℕ}
    (hnc : ¬ IsEdgeColorable H D) (c : PartialColoring H D)
    {y x z t : V} (hyx : y ≠ x) (hyz : y ≠ z) (hyt : y ≠ t)
    (hxz_ne : x ≠ z) (hxt : x ≠ t) (hzt_ne : z ≠ t)
    (hxz : H.Adj x z) (htot : c.isTotalOn s(x, z)) (hnone : c.val s(x, z) = none)
    {γ τ α : Fin D} (hxy_val : c.val s(x, y) = some γ) (hzt_val : c.val s(z, t) = some γ)
    (hτx : τ ∈ c.missing x) (hτy : τ ∈ c.missing y)
    (hαz : α ∈ c.missing z) (hαt : α ∈ c.missing t) : False := by
  have hxy_adj : H.Adj x y := c.only_edges (by simp [hxy_val])
  have hzt_adj : H.Adj z t := c.only_edges (by simp [hzt_val])
  have hne_xy_xz : s(x, y) ≠ s(x, z) := by
    intro h; rcases Sym2.eq_iff.mp h with ⟨_, h'⟩ | ⟨h', _⟩
    · exact hyz h'
    · exact hxz_ne h'
  have hne_xy_zt : s(x, y) ≠ s(z, t) := by
    intro h; rcases Sym2.eq_iff.mp h with ⟨h', _⟩ | ⟨h', _⟩
    · exact hxz_ne h'
    · exact hxt h'
  have hne_xz_zt : s(x, z) ≠ s(z, t) := by
    intro h; rcases Sym2.eq_iff.mp h with ⟨h', _⟩ | ⟨h', _⟩
    · exact hxz_ne h'
    · exact hxt h'
  let c' : PartialColoring H D :=
    { val := fun e =>
        if e = s(x, y) then some τ
        else if e = s(x, z) then some γ
        else if e = s(z, t) then some α
        else c.val e
      only_edges := by
        intro u v hne
        split_ifs at hne with h1 h2 h3
        · rcases Sym2.eq_iff.mp h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hxy_adj
          · exact hxy_adj.symm
        · rcases Sym2.eq_iff.mp h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hxz
          · exact hxz.symm
        · rcases Sym2.eq_iff.mp h3 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hzt_adj
          · exact hzt_adj.symm
        · exact c.only_edges hne
      proper := by
        have hτγ : τ ≠ γ := by
          intro rfl; exact c.not_mem_missing_of_val hxy_val hτx
        have hαγ : α ≠ γ := by
          intro rfl; exact c.not_mem_missing_of_val hzt_val hαz
        intro u v w δ h1 h2
        by_cases e1 : s(u, v) = s(x, y)
        · simp only [e1, ↓reduceIte] at h1
          cases Option.some.inj h1
          by_cases e2 : s(u, w) = s(x, y)
          · rcases Sym2.eq_iff.mp e1 with ⟨hux, hvy⟩ | ⟨huy, hvx⟩ <;>
            rcases Sym2.eq_iff.mp e2 with ⟨hux2, hwy⟩ | ⟨huy2, hwx⟩
            · exact hvy.trans hwy.symm
            · exact (hyx (huy2.symm.trans hux)).elim
            · exact (hyx (huy.symm.trans hux2)).elim
            · exact hvx.trans hwx.symm
          · simp only [e2, ↓reduceIte] at h2
            split_ifs at h2 with e2' e2''
            · exact (hτγ (Option.some.inj h2).symm).elim
            · rcases Sym2.eq_iff.mp e1 with ⟨hux, _⟩ | ⟨huy, _⟩ <;>
              rcases Sym2.eq_iff.mp e2'' with ⟨huz, _⟩ | ⟨hut, _⟩
              · exact (hxz_ne (hux.symm.trans huz)).elim
              · exact (hxt (hux.symm.trans hut)).elim
              · exact (hyz (huy.symm.trans huz)).elim
              · exact (hyt (huy.symm.trans hut)).elim
            · rcases Sym2.eq_iff.mp e1 with ⟨hux, _⟩ | ⟨huy, _⟩
              · rw [hux] at h2; exact ((c.mem_missing_iff x τ).mp hτx w h2).elim
              · rw [huy] at h2; exact ((c.mem_missing_iff y τ).mp hτy w h2).elim
        · simp only [e1, ↓reduceIte] at h1
          by_cases e1' : s(u, v) = s(x, z)
          · simp only [e1', ↓reduceIte] at h1
            cases Option.some.inj h1
            split_ifs at h2 with e2 e2' e2''
            · exact (hτγ (Option.some.inj h2)).elim
            · rcases Sym2.eq_iff.mp e1' with ⟨hux, hvz⟩ | ⟨huz, hvx⟩ <;>
              rcases Sym2.eq_iff.mp e2' with ⟨hux2, hwz⟩ | ⟨huz2, hwx⟩
              · exact hvz.trans hwz.symm
              · exact (hxz_ne (hux.symm.trans huz2)).elim
              · exact (hxz_ne (hux2.symm.trans huz)).elim
              · exact hvx.trans hwx.symm
            · exact (hαγ (Option.some.inj h2)).elim
            · rcases Sym2.eq_iff.mp e1' with ⟨hux, _⟩ | ⟨huz, _⟩
              · rw [hux] at h2
                have hwy : w = y := c.proper h2 hxy_val
                exact (e2 (by rw [hux, hwy])).elim
              · rw [huz] at h2
                have hwt : w = t := c.proper h2 hzt_val
                exact (e2'' (by rw [huz, hwt])).elim
          · simp only [e1', ↓reduceIte] at h1
            by_cases e1'' : s(u, v) = s(z, t)
            · simp only [e1'', ↓reduceIte] at h1
              cases Option.some.inj h1
              split_ifs at h2 with e2 e2' e2''
              · rcases Sym2.eq_iff.mp e1'' with ⟨huz, _⟩ | ⟨hut, _⟩ <;>
                rcases Sym2.eq_iff.mp e2 with ⟨hux, _⟩ | ⟨huy, _⟩
                · exact (hxz_ne (hux.symm.trans huz)).elim
                · exact (hyz (huy.symm.trans huz)).elim
                · exact (hxt (hux.symm.trans hut)).elim
                · exact (hyt (huy.symm.trans hut)).elim
              · exact (hαγ (Option.some.inj h2).symm).elim
              · rcases Sym2.eq_iff.mp e1'' with ⟨huz, hvt⟩ | ⟨hut, hvz⟩ <;>
                rcases Sym2.eq_iff.mp e2'' with ⟨huz2, hwt⟩ | ⟨hut2, hwz⟩
                · exact hvt.trans hwt.symm
                · exact (hzt_ne (huz.symm.trans hut2)).elim
                · exact (hzt_ne (huz2.symm.trans hut)).elim
                · exact hvz.trans hwz.symm
              · rcases Sym2.eq_iff.mp e1'' with ⟨huz, _⟩ | ⟨hut, _⟩
                · rw [huz] at h2; exact ((c.mem_missing_iff z α).mp hαz w h2).elim
                · rw [hut] at h2; exact ((c.mem_missing_iff t α).mp hαt w h2).elim
            · simp only [e1'', ↓reduceIte] at h1
              split_ifs at h2 with e2 e2' e2''
              · cases Option.some.inj h2
                rcases Sym2.eq_iff.mp e2 with ⟨hux, _⟩ | ⟨huy, _⟩
                · rw [hux] at h1; exact ((c.mem_missing_iff x τ).mp hτx v h1).elim
                · rw [huy] at h1; exact ((c.mem_missing_iff y τ).mp hτy v h1).elim
              · cases Option.some.inj h2
                rcases Sym2.eq_iff.mp e2' with ⟨hux, _⟩ | ⟨huz, _⟩
                · rw [hux] at h1
                  have hvy : v = y := c.proper h1 hxy_val
                  exact (e1 (by rw [hux, hvy])).elim
                · rw [huz] at h1
                  have hvt : v = t := c.proper h1 hzt_val
                  exact (e1'' (by rw [huz, hvt])).elim
              · cases Option.some.inj h2
                rcases Sym2.eq_iff.mp e2'' with ⟨huz, _⟩ | ⟨hut, _⟩
                · rw [huz] at h1; exact ((c.mem_missing_iff z α).mp hαz v h1).elim
                · rw [hut] at h1; exact ((c.mem_missing_iff t α).mp hαt v h1).elim
              · exact c.proper h1 h2 }
  have htot' : c'.isTotalOn s(x, z) := by
    intro e' he' hne
    dsimp [c']
    by_cases h1 : e' = s(x, y)
    · simp only [h1, ↓reduceIte]; simp
    · simp only [h1, ↓reduceIte]
      simp only [hne, ↓reduceIte]
      by_cases h3 : e' = s(z, t)
      · simp only [h3, ↓reduceIte]; simp
      · simp only [h3, ↓reduceIte]
        exact htot e' he' hne
  have hnone' := c'.val_eq_none_of_not_colorable hnc htot'
  simp [c', hne_xy_xz.symm] at hnone'

/-- Double-shift helper for K1/K2: for pairwise distinct `y, x, z, t`,
    given `c` total outside the uncolored edge `s(x, y)`, `c(xz) = γ ∈ M(y) ∩ M(t)`,
    `c(zt) = α'`, produces `c'''` total outside `s(x, z)` with `c'''(xy) = γ`, `c'''(xz) = none`,
    `c'''(zt) = γ`. -/
def doubleShiftVal (c : PartialColoring H D) (x y z t : V) (γ : Fin D) (e : Sym2 V) :
    Option (Fin D) :=
  if e = s(z, t) then some γ else shiftEdgeVal c x y z γ e

lemma doubleShiftVal_only_edges (c : PartialColoring H D)
    {x y z t : V} (hxy : H.Adj x y) {γ α' : Fin D} (hzt : c.val s(z, t) = some α')
    {u v : V} (hne : doubleShiftVal c x y z t γ s(u, v) ≠ none) : H.Adj u v := by
  unfold doubleShiftVal at hne
  by_cases h : s(u, v) = s(z, t)
  · have hzt_adj : H.Adj z t := c.only_edges (by simp [hzt])
    rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hzt_adj
    · exact hzt_adj.symm
  · simp only [h, ↓reduceIte] at hne
    exact shiftEdgeVal_only_edges c hxy hne

lemma doubleShiftVal_proper (c : PartialColoring H D)
    {y x z t : V} (hyt : y ≠ t) (hxt : x ≠ t) (hzt_ne : z ≠ t)
    (hxy : H.Adj x y) (hnone : c.val s(x, y) = none)
    {γ : Fin D} (hxz : c.val s(x, z) = some γ)
    (hγy : γ ∈ c.missing y) (hγt : γ ∈ c.missing t)
    {u v w : V} {δ : Fin D}
    (h1 : doubleShiftVal c x y z t γ s(u, v) = some δ)
    (h2 : doubleShiftVal c x y z t γ s(u, w) = some δ) : v = w := by
  let c₁ := c.shiftEdge hxy hnone hxz hγy
  have hγz₁ : γ ∈ c₁.missing z := by
    rw [c.shiftEdge_missing_z hxy hnone hxz hγy]
    exact Finset.mem_insert_self γ _
  have hγt₁ : γ ∈ c₁.missing t := by
    rw [c.shiftEdge_missing_other hxy hnone hxz hγy hxt.symm hyt.symm hzt_ne.symm]
    exact hγt
  unfold doubleShiftVal at h1 h2
  by_cases e1 : s(u, v) = s(z, t)
  · simp only [e1, ↓reduceIte] at h1
    cases Option.some.inj h1
    by_cases e2 : s(u, w) = s(z, t)
    · rcases Sym2.eq_iff.mp e1 with ⟨huz, hvt⟩ | ⟨hut, hvz⟩ <;>
      rcases Sym2.eq_iff.mp e2 with ⟨huz2, hwt⟩ | ⟨hut2, hwz⟩
      · exact hvt.trans hwt.symm
      · exact (hzt_ne (huz.symm.trans hut2)).elim
      · exact (hzt_ne (huz2.symm.trans hut)).elim
      · exact hvz.trans hwz.symm
    · simp only [e2, ↓reduceIte] at h2
      rcases Sym2.eq_iff.mp e1 with ⟨huz, _⟩ | ⟨hut, _⟩
      · rw [huz] at h2; exact ((c₁.mem_missing_iff z γ).mp hγz₁ w h2).elim
      · rw [hut] at h2; exact ((c₁.mem_missing_iff t γ).mp hγt₁ w h2).elim
  · simp only [e1, ↓reduceIte] at h1
    by_cases e2 : s(u, w) = s(z, t)
    · simp only [e2, ↓reduceIte] at h2
      cases Option.some.inj h2
      rcases Sym2.eq_iff.mp e2 with ⟨huz, _⟩ | ⟨hut, _⟩
      · rw [huz] at h1; exact ((c₁.mem_missing_iff z γ).mp hγz₁ v h1).elim
      · rw [hut] at h1; exact ((c₁.mem_missing_iff t γ).mp hγt₁ v h1).elim
    · simp only [e2, ↓reduceIte] at h2
      exact c₁.proper h1 h2

def PartialColoring.doubleShift (c : PartialColoring H D)
    {y x z t : V} (hyt : y ≠ t) (hxt : x ≠ t) (hzt_ne : z ≠ t)
    (hxy : H.Adj x y) (hnone : c.val s(x, y) = none)
    {γ α' : Fin D} (hxz : c.val s(x, z) = some γ) (hzt : c.val s(z, t) = some α')
    (hγy : γ ∈ c.missing y) (hγt : γ ∈ c.missing t) :
    PartialColoring H D where
  val := doubleShiftVal c x y z t γ
  only_edges := doubleShiftVal_only_edges c hxy hzt
  proper := doubleShiftVal_proper c hyt hxt hzt_ne hxy hnone hxz hγy hγt

end Helpers

section MultifanAndVizing

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A multifan around `x` starting from edge `xy` (the hypothesis that it is uncolored
    is supplied separately): a duplicate-free list `F` of
    neighbors of `x` beginning with `y` such that each subsequent `F[i]` (`i ≥ 1`) has
    `c(x, F[i]) ∈ M(F[j])` for some earlier `j < i`. -/
structure IsMultifan {H : SimpleGraph V} {D : ℕ} (c : PartialColoring H D)
    (x y : V) (F : List V) : Prop where
  nodup : F.Nodup
  head_eq : ∃ rest, F = y :: rest
  all_adj : ∀ w ∈ F, H.Adj x w
  step : ∀ (i : ℕ) (hi : i < F.length), 0 < i →
    ∃ (j : ℕ) (hj : j < i) (γ : Fin D),
      c.val s(x, F[i]) = some γ ∧ γ ∈ c.missing (F[j]'(lt_trans hj hi))

omit [Fintype V] in
/-- Shifting along a single chain `v₀ :: rest` proves `Disjoint (c.missing x) (c.missing last)`. -/
lemma chain_disjoint_x {H : SimpleGraph V} {D : ℕ}
    (hnc : ¬ IsEdgeColorable H D) (x : V) :
    ∀ (rest : List V) (v₀ : V) (c : PartialColoring H D),
      (v₀ :: rest).Nodup →
      (∀ w ∈ v₀ :: rest, H.Adj x w) →
      c.isTotalOn s(x, v₀) →
      c.val s(x, v₀) = none →
      (∀ (i : ℕ) (hi : i + 1 < (v₀ :: rest).length),
        ∃ γ : Fin D, c.val s(x, (v₀ :: rest)[i + 1]) = some γ ∧
          γ ∈ c.missing ((v₀ :: rest)[i]'(by omega))) →
      Disjoint (c.missing x) (c.missing ((v₀ :: rest).getLast (List.cons_ne_nil _ _))) := by
  intro rest
  induction rest with
  | nil =>
    intro v₀ c _ hadj htot _ _
    exact c.disjoint_missing_endpoints hnc (hadj v₀ (by simp)) htot
  | cons v₁ tl ih =>
    intro v₀ c hnodup hadj htot hnone hstep
    obtain ⟨γ, hγ_val, hγ_miss⟩ := hstep 0 (by simp)
    simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hγ_val hγ_miss
    have hv0_adj : H.Adj x v₀ := hadj v₀ (by simp)
    let c₁ := c.shiftEdge hv0_adj hnone hγ_val hγ_miss
    have hnodup₁ : (v₁ :: tl).Nodup := (List.nodup_cons.mp hnodup).2
    have hv0_not_mem : v₀ ∉ v₁ :: tl := (List.nodup_cons.mp hnodup).1
    have hsub_miss : ∀ w ∈ v₁ :: tl, c.missing w ⊆ c₁.missing w := by
      intro w hw
      by_cases hwv1 : w = v₁
      · subst hwv1
        rw [c.shiftEdge_missing_z hv0_adj hnone hγ_val hγ_miss]
        exact Finset.subset_insert _ _
      · have hwx : w ≠ x := (hadj w (by simp [hw])).ne.symm
        have hwv0 : w ≠ v₀ := fun h => hv0_not_mem (h ▸ hw)
        rw [c.shiftEdge_missing_other hv0_adj hnone hγ_val hγ_miss hwx hwv0 hwv1]
    have hstep₁ : ∀ (i : ℕ) (hi : i + 1 < (v₁ :: tl).length),
        ∃ δ : Fin D, c₁.val s(x, (v₁ :: tl)[i + 1]) = some δ ∧
          δ ∈ c₁.missing ((v₁ :: tl)[i]'(by omega)) := by
      intro i hi
      obtain ⟨δ, hδ_val, hδ_miss⟩ := hstep (i + 1) (by simpa using hi)
      refine ⟨δ, ?_, hsub_miss _ (List.getElem_mem _) hδ_miss⟩
      have hne0 : (v₁ :: tl)[i + 1] ≠ v₀ := fun h => hv0_not_mem (h ▸ List.getElem_mem _)
      have hne1 : (v₁ :: tl)[i + 1] ≠ v₁ := by
        intro heq
        have h0 : (v₁ :: tl)[0] = v₁ := rfl
        have hidx := (List.Nodup.getElem_inj_iff hnodup₁).mp (heq.trans h0.symm)
        omega
      have hxe0 : s(x, (v₁ :: tl)[i + 1]) ≠ s(x, v₀) := by
        intro h; rcases Sym2.eq_iff.mp h with ⟨_, h'⟩ | ⟨h', _⟩
        · exact hne0 h'
        · exact (hadj v₀ (by simp)).ne h'
      have hxe1 : s(x, (v₁ :: tl)[i + 1]) ≠ s(x, v₁) := by
        intro h; rcases Sym2.eq_iff.mp h with ⟨_, h'⟩ | ⟨h', _⟩
        · exact hne1 h'
        · exact (hadj v₁ (by simp)).ne h'
      rw [c.shiftEdge_val_other hv0_adj hnone hγ_val hγ_miss hxe0 hxe1]
      exact hδ_val
    have hres := ih v₁ c₁ hnodup₁ (fun w hw => hadj w (by simp [hw]))
      (c.shiftEdge_isTotalOn hv0_adj hnone hγ_val hγ_miss htot)
      (c.shiftEdge_val_uncolored hv0_adj hnone hγ_val hγ_miss)
      hstep₁
    rw [c.shiftEdge_missing_x hv0_adj hnone hγ_val hγ_miss] at hres
    have hlast_eq : (v₀ :: v₁ :: tl).getLast (List.cons_ne_nil _ _) =
        (v₁ :: tl).getLast (List.cons_ne_nil _ _) := rfl
    rw [hlast_eq]
    exact hres.mono_right (hsub_miss _ (List.getLast_mem _))

omit [Fintype V] in
/-- Every vertex in a multifan has a chain back to `y`, hence its missing set is disjoint
    from `M(x)`. -/
lemma multifan_disjoint_x {H : SimpleGraph V} {D : ℕ}
    (hnc : ¬ IsEdgeColorable H D) {c : PartialColoring H D} {x y : V}
    (htot : c.isTotalOn s(x, y)) (hnone : c.val s(x, y) = none)
    {F : List V} (hF : IsMultifan c x y F) :
    ∀ k : ℕ, ∀ hk : k < F.length, Disjoint (c.missing x) (c.missing F[k]) := by
  -- Build a chain from y to F[k] using indices ≤ k by strong induction on k
  have hex_chain : ∀ k : ℕ, ∀ hk : k < F.length,
      ∃ L : List V, (y :: L).Nodup ∧ (∀ w ∈ y :: L, ∃ m ≤ k, ∃ hm : m < F.length, w = F[m]) ∧
        (y :: L).getLast (List.cons_ne_nil _ _) = F[k] ∧
        (∀ (i : ℕ) (hi : i + 1 < (y :: L).length),
          ∃ γ : Fin D, c.val s(x, (y :: L)[i + 1]) = some γ ∧
            γ ∈ c.missing ((y :: L)[i]'(by omega))) := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro hk
      by_cases hk0 : k = 0
      · subst hk0
        obtain ⟨rest, hFeq⟩ := hF.head_eq
        refine ⟨[], by simp, ?_, ?_, ?_⟩
        · intro w hw
          simp only [List.mem_singleton] at hw
          refine ⟨0, le_refl 0, hk, ?_⟩
          simp [hw, hFeq]
        · simp [hFeq]
        · intro i hi; simp at hi
      · have hkpos : 0 < k := Nat.pos_of_ne_zero hk0
        obtain ⟨j, hj, γ, hγ_val, hγ_miss⟩ := hF.step k hk hkpos
        obtain ⟨L, hLnodup, hLmem, hLlast, hLstep⟩ := ih j hj (lt_trans hj hk)
        have hFk_not_mem : F[k] ∉ y :: L := by
          intro hmem
          obtain ⟨m, hmle, hm, heq⟩ := hLmem F[k] hmem
          have hkm := (List.Nodup.getElem_inj_iff hF.nodup).mp heq
          omega
        refine ⟨L ++ [F[k]], ?_, ?_, ?_, ?_⟩
        · have : y :: (L ++ [F[k]]) = (y :: L) ++ [F[k]] := rfl
          rw [this, List.nodup_append]
          refine ⟨hLnodup, List.nodup_singleton _, ?_⟩
          intro a ha b hb hab
          simp only [List.mem_singleton] at hb
          subst hb; subst hab
          exact hFk_not_mem ha
        · intro w hw
          have : w ∈ (y :: L) ++ [F[k]] := hw
          rw [List.mem_append, List.mem_singleton] at this
          rcases this with hwL | rfl
          · obtain ⟨m, hmle, hm, heq⟩ := hLmem w hwL
            exact ⟨m, by omega, hm, heq⟩
          · exact ⟨k, le_refl k, hk, rfl⟩
        · exact List.getLast_append_singleton (a := F[k]) (l := y :: L)
        · intro i hi
          have hlen : (y :: (L ++ [F[k]])).length = (y :: L).length + 1 := by simp
          have hlen_app : ((y :: L) ++ [F[k]]).length = (y :: L).length + 1 := by simp
          by_cases hil : i + 1 < (y :: L).length
          · have hi_lt_app : i < ((y :: L) ++ [F[k]]).length := by omega
            have hi_lt_yL : i < (y :: L).length := by omega
            have heq1 : (y :: (L ++ [F[k]]))[i + 1] = (y :: L)[i + 1] := by
              change ((y :: L) ++ [F[k]])[i + 1] = (y :: L)[i + 1]
              exact List.getElem_append_left hil
            have heq0 : (y :: (L ++ [F[k]]))[i]'(by omega) = (y :: L)[i]'hi_lt_yL := by
              change ((y :: L) ++ [F[k]])[i]'hi_lt_app = (y :: L)[i]'hi_lt_yL
              exact List.getElem_append_left hi_lt_yL
            rw [heq1, heq0]
            exact hLstep i hil
          · have hi_eq : i + 1 = (y :: L).length := by omega
            have hi_lt_yL : i < (y :: L).length := by omega
            have hi_lt_app : i < ((y :: L) ++ [F[k]]).length := by omega
            have heq1 : (y :: (L ++ [F[k]]))[i + 1] = F[k] := by
              change ((y :: L) ++ [F[k]])[i + 1] = F[k]
              rw [List.getElem_append_right (by omega)]
              simp [hi_eq]
            have heq0 : (y :: (L ++ [F[k]]))[i]'(by omega) = F[j]'(lt_trans hj hk) := by
              change ((y :: L) ++ [F[k]])[i]'hi_lt_app = F[j]'(lt_trans hj hk)
              rw [List.getElem_append_left hi_lt_yL]
              have hgetLast : (y :: L)[i]'hi_lt_yL = (y :: L).getLast (List.cons_ne_nil _ _) := by
                rw [List.getLast_eq_getElem]
                congr 1; omega
              rw [hgetLast, hLlast]
            rw [heq1, heq0]
            exact ⟨γ, hγ_val, hγ_miss⟩
  intro k hk
  obtain ⟨L, hnodup, hmem, hlast, hstep⟩ := hex_chain k hk
  have hadj : ∀ w ∈ y :: L, H.Adj x w := by
    intro w hw
    obtain ⟨m, _, hm, rfl⟩ := hmem w hw
    exact hF.all_adj _ (List.getElem_mem hm)
  have hdisj := chain_disjoint_x hnc x L y c hnodup hadj htot hnone hstep
  rwa [hlast] at hdisj

omit [Fintype V] [DecidableEq V] in
/-- Taking a prefix of a multifan (`length ≥ 1`) preserves `IsMultifan`. -/
lemma IsMultifan.take {H : SimpleGraph V} {D : ℕ} {c : PartialColoring H D} {x y : V}
    {F : List V} (hF : IsMultifan c x y F) {n : ℕ} (hn : 0 < n) :
    IsMultifan c x y (F.take n) where
  nodup := hF.nodup.take
  head_eq := by
    obtain ⟨rest, rfl⟩ := hF.head_eq
    cases n with
    | zero => omega
    | succ m => exact ⟨rest.take m, rfl⟩
  all_adj := fun w hw => hF.all_adj w (List.mem_of_mem_take hw)
  step := by
    intro i hi hipos
    have hi_le : i < F.length := by simp at hi; omega
    obtain ⟨j, hj, γ, hγ_val, hγ_miss⟩ := hF.step i hi_le hipos
    refine ⟨j, hj, γ, ?_, ?_⟩
    · rwa [List.getElem_take]
    · rwa [List.getElem_take]

/-- Arbitrary-fan pairwise disjointness: for any multifan `F` around `x` starting from `y`, the
    missing sets of all distinct vertices in `F` are pairwise disjoint (disjointness from the
    center's missing colors `M(x)` is supplied separately by `multifan_disjoint_x`; together the
    two declarations establish the full multifan elementary property). -/
theorem full_multifan_pairwise_disjoint {H : SimpleGraph V} [DecidableRel H.Adj] {D : ℕ}
    (hmax : maxDegree H ≤ D) (hnc : ¬ IsEdgeColorable H D)
    {x y : V} (hxy : H.Adj x y) :
    ∀ (n : ℕ) (F : List V) (c : PartialColoring H D),
      F.length = n →
      c.isTotalOn s(x, y) → c.val s(x, y) = none →
      IsMultifan c x y F →
      F.Pairwise (fun u v => Disjoint (c.missing u) (c.missing v)) := by
  classical
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro F c hlen htot hnone hF
    cases n with
    | zero =>
      obtain ⟨rest, hFeq⟩ := hF.head_eq
      simp [hFeq] at hlen
    | succ m =>
      cases m with
      | zero =>
        obtain ⟨rest, hFeq⟩ := hF.head_eq
        have hnil : rest = [] := by
          cases rest
          · rfl
          · simp [hFeq] at hlen
        subst hnil
        rw [hFeq]
        simp
      | succ p =>
        -- Write F = F_init ++ [vp] where F_init = F.take (p + 1) and vp = F[p + 1]
        let F_init := F.take (p + 1)
        have hFinit_len : F_init.length = p + 1 := by simp [F_init, hlen]
        have hFinit_mf : IsMultifan c x y F_init := hF.take (Nat.succ_pos p)
        have hpair_init : F_init.Pairwise (fun u v => Disjoint (c.missing u) (c.missing v)) :=
          ih (p + 1) (by omega) F_init c hFinit_len htot hnone hFinit_mf
        let vp : V := F[p + 1]'(by omega)
        have hF_split : F = F_init ++ [vp] := by
          apply List.ext_getElem
          · simp [F_init, hlen]
          · intro i h1 h2
            by_cases hil : i < p + 1
            · rw [List.getElem_append_left (by omega)]
              simp [F_init]
            · have hi : i = p + 1 := by omega
              subst hi
              rw [List.getElem_append_right (by omega)]
              simp [vp, hFinit_len]
        rw [hF_split, List.pairwise_append]
        refine ⟨hpair_init, List.pairwise_singleton _ _, ?_⟩
        intro va hva vb hvb
        simp only [List.mem_singleton] at hvb
        subst hvb
        -- Find index a < p + 1 with F[a] = va
        obtain ⟨a, ha_lt, ha_eq⟩ := List.getElem_of_mem hva
        have ha_lt_F : a < F.length := by omega
        have hFa_eq : F[a]'ha_lt_F = va := by
          simpa [F_init] using ha_eq
        -- Prove Disjoint (c.missing va) (c.missing vp) by contradiction
        rw [Finset.disjoint_left]
        intro α hαa hαp
        -- Pick δ ∈ c.missing x (nonempty since H.degree x ≤ D)
        have hmx_pos : 0 < (c.missing x).card := by
          have hcard := c.card_missing_of_uncolored hxy htot hnone
          have hdeg := maxDegree_le_iff H |>.mp hmax x
          omega
        obtain ⟨δ, hδx⟩ := Finset.card_pos.mp hmx_pos
        -- δ is missing at x and used at every F[j]. The color α is used at x.
        have hdisj_x := multifan_disjoint_x hnc htot hnone hF
        have hαx : α ∉ c.missing x := fun h => Finset.disjoint_left.mp (hdisj_x a ha_lt_F) h (hFa_eq ▸ hαa)
        have hδa : δ ∉ c.missing va := fun h => Finset.disjoint_left.mp (hdisj_x a ha_lt_F) hδx (hFa_eq ▸ h)
        have hδp : δ ∉ c.missing vp := fun h => Finset.disjoint_left.mp (hdisj_x (p + 1) (by omega)) hδx h
        have hδα : δ ≠ α := fun h => hαx (h ▸ hδx)
        -- Helper: every j < p + 1 with j ≠ a uses both δ and α
        have hboth_other : ∀ j : ℕ, ∀ hj : j < p + 1, j ≠ a →
            δ ∉ c.missing (F[j]'(by omega)) ∧ α ∉ c.missing (F[j]'(by omega)) := by
          intro j hj hja
          refine ⟨fun h => Finset.disjoint_left.mp (hdisj_x j (by omega)) hδx h, ?_⟩
          intro hαj
          have hpair_aj : Disjoint (c.missing (F_init[a]'ha_lt)) (c.missing (F_init[j]'(by omega))) := by
            rcases lt_or_gt_of_ne hja with hlt | hgt
            · exact (List.pairwise_iff_getElem.mp hpair_init) j a (by omega) ha_lt hlt |>.symm
            · exact (List.pairwise_iff_getElem.mp hpair_init) a j ha_lt (by omega) hgt
          have hFj_eq : F_init[j]'(by omega) = F[j]'(by omega) := List.getElem_take
          rw [ha_eq, hFj_eq] at hpair_aj
          exact Finset.disjoint_left.mp hpair_aj hαa hαj
        -- Case split on whether va is reachable from x in kempeGraph c δ α
        by_cases hreach : (kempeGraph c δ α).Reachable x va
        · -- Then x, va, vp are 3 distinct deg-1 vertices, so vp is NOT reachable from x or va!
          have hdeg_x : (kempeGraph c δ α).degree x = 1 := by
            rw [kempeGraph_degree_eq c hδα x]; simp [hδx, hαx]
          have hdeg_a : (kempeGraph c δ α).degree va = 1 := by
            rw [kempeGraph_degree_eq c hδα va]; simp [hδa, hαa]
          have hdeg_p : (kempeGraph c δ α).degree vp = 1 := by
            rw [kempeGraph_degree_eq c hδα vp]; simp [hδp, hαp]
          have hxa : x ≠ va := (hF.all_adj va (hFa_eq ▸ List.getElem_mem ha_lt_F)).ne
          have hxp : x ≠ vp := (hF.all_adj vp (List.getElem_mem (by omega))).ne
          have hap : va ≠ vp := by
            intro heq
            have := (List.Nodup.getElem_inj_iff hF.nodup).mp (hFa_eq.trans heq)
            omega
          have hnot_px : ¬ (kempeGraph c δ α).Reachable vp x := by
            intro hpx
            rcases at_most_two_deg_one_in_component (kempeGraph c δ α)
                (kempeGraph_degree_le_two c) hdeg_x hdeg_a hdeg_p hreach hpx.symm with
              h | h | h
            · exact hxa h
            · exact hxp h
            · exact hap h
          have hnot_pa : ¬ (kempeGraph c δ α).Reachable vp va :=
            fun hpa => hnot_px (hpa.trans hreach.symm)
          -- Swap (δ, α) on K(vp)!
          let c' := c.swapComp δ α vp
          have htot' := c.swapComp_isTotalOn δ α vp htot
          have hnone' := c.swapComp_val_none δ α vp hnone
          have hval_x : ∀ w, c'.val s(x, w) = c.val s(x, w) := fun w =>
            c.swapComp_val_of_not_reachable δ α w hnot_px
          have hmiss_init : ∀ j : ℕ, ∀ hj : j < p + 1,
              c'.missing (F[j]'(by omega)) = c.missing (F[j]'(by omega)) := by
            intro j hj
            by_cases hja : j = a
            · subst hja
              rw [hFa_eq]
              exact c.missing_swapComp_of_not_reachable δ α vp va hnot_pa
            · obtain ⟨h1, h2⟩ := hboth_other j hj hja
              exact c.missing_swapComp_of_both_present δ α vp _ h1 h2
          have hF' : IsMultifan c' x y F :=
            { nodup := hF.nodup
              head_eq := hF.head_eq
              all_adj := hF.all_adj
              step := by
                intro i hi hipos
                obtain ⟨j, hj, γ, hγ_val, hγ_miss⟩ := hF.step i hi hipos
                refine ⟨j, hj, γ, ?_, ?_⟩
                · rw [hval_x]; exact hγ_val
                · rw [hmiss_init j (by omega)]; exact hγ_miss }
          have hδx' : δ ∈ c'.missing x := by
            rw [c.missing_swapComp_of_not_reachable δ α vp x hnot_px]; exact hδx
          have hδp' : δ ∈ c'.missing vp := by
            rw [c.mem_missing_swapComp_of_reachable δ α (SimpleGraph.Reachable.refl vp)]
            simpa using hαp
          exact Finset.disjoint_left.mp
            (multifan_disjoint_x hnc htot' hnone' hF' (p + 1) (by omega)) hδx' hδp'
        · -- Swap (δ, α) on K(va)!
          have hnot_ax : ¬ (kempeGraph c δ α).Reachable va x := fun hr => hreach hr.symm
          let c' := c.swapComp δ α va
          have htot' := c.swapComp_isTotalOn δ α va htot
          have hnone' := c.swapComp_val_none δ α va hnone
          have hval_x : ∀ w, c'.val s(x, w) = c.val s(x, w) := fun w =>
            c.swapComp_val_of_not_reachable δ α w hnot_ax
          have hFtake : IsMultifan c' x y (F.take (a + 1)) :=
            { nodup := (hF.take (Nat.succ_pos a)).nodup
              head_eq := (hF.take (Nat.succ_pos a)).head_eq
              all_adj := (hF.take (Nat.succ_pos a)).all_adj
              step := by
                intro i hi hipos
                have hi_le : i < F.length := by simp at hi; omega
                have hi_a : i < a + 1 := by simp at hi; omega
                obtain ⟨j, hj, γ, hγ_val, hγ_miss⟩ := hF.step i hi_le hipos
                have hj_ne_a : j ≠ a := by omega
                obtain ⟨h1, h2⟩ := hboth_other j (by omega) hj_ne_a
                refine ⟨j, hj, γ, ?_, ?_⟩
                · rw [List.getElem_take, hval_x]; exact hγ_val
                · rw [List.getElem_take, c.missing_swapComp_of_both_present δ α va _ h1 h2]
                  exact hγ_miss }
          have hδx' : δ ∈ c'.missing x := by
            rw [c.missing_swapComp_of_not_reachable δ α va x hnot_ax]; exact hδx
          have hδa' : δ ∈ c'.missing va := by
            rw [c.mem_missing_swapComp_of_reachable δ α (SimpleGraph.Reachable.refl va)]
            simpa using hαa
          have ha_in_take : a < (F.take (a + 1)).length := by simp; omega
          have hget_take : (F.take (a + 1))[a]'ha_in_take = va := by
            rw [List.getElem_take]; exact hFa_eq
          exact Finset.disjoint_left.mp
            (multifan_disjoint_x hnc htot' hnone' hFtake a ha_in_take) hδx'
            (by rw [hget_take]; exact hδa')

end MultifanAndVizing

/-- **Compared Auxiliary Theorem (A1, direct-reach multifan disjointness corollary):**
    In any minimal non-`D`-edge-colorable graph `H` with `maxDegree H ≤ D`, for any edge `xy`
    and any proper `D`-edge-coloring `c` of `H - xy`, the missing color sets of `x`, `y`, and
    all directly reached neighbors `z` (`c(xz) ∈ M(y)`) are pairwise disjoint.
    Derived from the full arbitrary-fan elementary property established in the supporting library
    by `full_multifan_pairwise_disjoint` (arbitrary-fan pairwise disjointness) and
    `multifan_disjoint_x` (disjointness from the center's missing colors `M(x)`). -/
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
  refine ⟨c.disjoint_missing_endpoints hmin.1 hxy htot, ?_, ?_⟩
  · intro z γ hxz hγy
    have hzy : y ≠ z := by intro rfl; rw [hnone] at hxz; cases hxz
    have hxz_adj : H.Adj x z := c.only_edges (by simp [hxz])
    have hmf : IsMultifan c x y [y, z] :=
      { nodup := by simp [hzy]
        head_eq := ⟨[z], rfl⟩
        all_adj := by intro w hw; simp at hw; rcases hw with rfl | rfl <;> assumption
        step := by
          intro i hi hipos
          have hi1 : i = 1 := by simp at hi; omega
          subst hi1
          exact ⟨0, by omega, γ, hxz, hγy⟩ }
    have hdx := multifan_disjoint_x hmin.1 htot hnone hmf 1 (by simp)
    have hpair := full_multifan_pairwise_disjoint hmax hmin.1 hxy 2 [y, z] c rfl htot hnone hmf
    exact ⟨hdx, (List.pairwise_cons.mp hpair).1 z (by simp)⟩
  · intro z₁ z₂ γ₁ γ₂ hne h1 hγ1 h2 hγ2
    have hy1 : y ≠ z₁ := by intro rfl; rw [hnone] at h1; cases h1
    have hy2 : y ≠ z₂ := by intro rfl; rw [hnone] at h2; cases h2
    have hadj1 : H.Adj x z₁ := c.only_edges (by simp [h1])
    have hadj2 : H.Adj x z₂ := c.only_edges (by simp [h2])
    have hmf : IsMultifan c x y [y, z₁, z₂] :=
      { nodup := by simp [hy1, hy2, hne]
        head_eq := ⟨[z₁, z₂], rfl⟩
        all_adj := by intro w hw; simp at hw; rcases hw with rfl | rfl | rfl <;> assumption
        step := by
          intro i hi hipos
          have hi12 : i = 1 ∨ i = 2 := by simp at hi; omega
          rcases hi12 with rfl | rfl
          · exact ⟨0, by omega, γ₁, h1, hγ1⟩
          · exact ⟨0, by omega, γ₂, h2, hγ2⟩ }
    have hpair := full_multifan_pairwise_disjoint hmax hmin.1 hxy 3 [y, z₁, z₂] c rfl htot hnone hmf
    exact (List.pairwise_cons.mp (List.pairwise_cons.mp hpair).2).1 z₂ (by simp)

/-- **Compared Auxiliary Theorem (Vizing's Adjacency Lemma, Cao & Chen Lemma 2):**
    In any minimal non-`D`-edge-colorable graph `H` with `maxDegree H ≤ D`, for any edge `xy`,
    vertex `x` has at least `D - H.degree y + 1` neighbors `z ≠ y` of degree `D`. -/
theorem vizing_adjacency_lemma
    {V : Type*} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} [DecidableRel H.Adj] {D : ℕ}
    (hmax : maxDegree H ≤ D) (hmin : IsMinimalNonColorable H D)
    {x y : V} (hxy : H.Adj x y) :
    D - H.degree y + 1 ≤
      ((H.neighborFinset x).filter (fun z : V => z ≠ y ∧ H.degree z = D)).card := by
  classical
  obtain ⟨c, htot, hnone⟩ := hmin.exists_partialColoring hxy
  -- Choose a maximum-length multifan F around x starting from y
  have hbase : ∃ F : List V, IsMultifan c x y F :=
    ⟨[y], { nodup := List.nodup_singleton y
            head_eq := ⟨[], rfl⟩
            all_adj := by simp [hxy]
            step := by intro i hi hipos; simp at hi; omega }⟩
  have hlen_bdd : ∀ F : List V, IsMultifan c x y F → F.length ≤ Fintype.card V := by
    intro F hF
    rw [← List.toFinset_card_of_nodup hF.nodup]
    exact Finset.card_le_univ _
  let Lset : Finset ℕ := (Finset.range (Fintype.card V + 1)).filter
    (fun k => ∃ F : List V, IsMultifan c x y F ∧ F.length = k)
  have hLne : Lset.Nonempty := by
    obtain ⟨F, hF⟩ := hbase
    exact ⟨F.length, Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hlen_bdd F hF)), F, hF, rfl⟩⟩
  let kmax := Lset.max' hLne
  have hkmax_mem := Finset.max'_mem Lset hLne
  obtain ⟨F, hF, hFlen⟩ := (Finset.mem_filter.mp hkmax_mem).2
  have hF_maximal : ∀ F' : List V, IsMultifan c x y F' → F'.length ≤ F.length := by
    intro F' hF'
    have hmem : F'.length ∈ Lset := Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hlen_bdd F' hF')), F', hF', rfl⟩
    rw [hFlen]
    exact Finset.le_max' Lset F'.length hmem
  -- Every color in ⋃_{w ∈ F} M(w) appears on some edge x-z with z ∈ F \ {y}
  let R : Finset V := F.toFinset
  let R' : Finset V := R.erase y
  have hyR : y ∈ R := by
    obtain ⟨rest, hFeq⟩ := hF.head_eq
    simp [R, hFeq]
  have hdisj_F : (R : Set V).PairwiseDisjoint (fun w => c.missing w) := by
    have hpw := full_multifan_pairwise_disjoint hmax hmin.1 hxy F.length F c rfl htot hnone hF
    intro u hu v hv huv
    have huF : u ∈ F := List.mem_toFinset.mp hu
    have hvF : v ∈ F := List.mem_toFinset.mp hv
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem huF
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hvF
    have hij : i ≠ j := fun h => huv (by subst h; rfl)
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact (List.pairwise_iff_getElem.mp hpw) i j hi hj hlt
    · exact ((List.pairwise_iff_getElem.mp hpw) j i hj hi hgt).symm
  let U_R : Finset (Fin D) := R.biUnion (fun w => c.missing w)
  have hUR_card : U_R.card = ∑ w ∈ R, (c.missing w).card :=
    Finset.card_biUnion (fun u hu v hv huv => hdisj_F hu hv huv)
  -- Injection from U_R into R': each γ ∈ U_R appears on a unique edge xz with z ∈ R'
  have hUR_le_R' : U_R.card ≤ R'.card := by
    have hex_z : ∀ γ ∈ U_R, ∃ z ∈ R', c.val s(x, z) = some γ := by
      intro γ hγ
      obtain ⟨w, hwR, hγw⟩ := Finset.mem_biUnion.mp hγ
      have hwF : w ∈ F := List.mem_toFinset.mp hwR
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hwF
      have hγ_not_x : γ ∉ c.missing x := fun hx =>
        Finset.disjoint_left.mp (multifan_disjoint_x hmin.1 htot hnone hF j hj) hx hγw
      rw [c.mem_missing_iff] at hγ_not_x
      push Not at hγ_not_x
      obtain ⟨z, hxz⟩ := hγ_not_x
      have hzy : z ≠ y := by intro rfl; rw [hnone] at hxz; cases hxz
      have hzF : z ∈ F := by
        by_contra hnotF
        have hF' : IsMultifan c x y (F ++ [z]) :=
          { nodup := by
              rw [List.nodup_append]
              exact ⟨hF.nodup, List.nodup_singleton z, by
                intro a ha b hb hab; simp at hb; subst hb; subst hab; exact hnotF ha⟩
            head_eq := by
              obtain ⟨rest, hFeq⟩ := hF.head_eq
              exact ⟨rest ++ [z], by simp [hFeq]⟩
            all_adj := by
              intro u hu
              rw [List.mem_append, List.mem_singleton] at hu
              rcases hu with hu | rfl
              · exact hF.all_adj u hu
              · exact c.only_edges (by simp [hxz])
            step := by
              intro i hi hipos
              by_cases hil : i < F.length
              · obtain ⟨j', hj', δ, hδv, hδm⟩ := hF.step i hil hipos
                refine ⟨j', hj', δ, ?_, ?_⟩
                · rw [List.getElem_append_left hil]; exact hδv
                · rw [List.getElem_append_left (lt_trans hj' hil)]; exact hδm
              · have hi_eq : i = F.length := by simp at hi; omega
                refine ⟨j, by omega, γ, ?_, ?_⟩
                · rw [List.getElem_append_right (by omega)]
                  simp [hi_eq, hxz]
                · rw [List.getElem_append_left hj]; exact hγw }
        have hle := hF_maximal (F ++ [z]) hF'
        simp at hle
      exact ⟨z, Finset.mem_erase.mpr ⟨hzy, List.mem_toFinset.mpr hzF⟩, hxz⟩
    let f : Fin D → V := fun γ =>
      if h : γ ∈ U_R then Classical.choose (hex_z γ h) else x
    have hf_maps : ∀ γ ∈ U_R, f γ ∈ R' := by
      intro γ hγ
      simp only [f, hγ, ↓reduceDIte]
      exact (Classical.choose_spec (hex_z γ hγ)).1
    have hf_inj : Set.InjOn f (U_R : Set (Fin D)) := by
      intro γ₁ h1 γ₂ h2 heq
      have h1' : γ₁ ∈ U_R := h1
      have h2' : γ₂ ∈ U_R := h2
      have hval1 : c.val s(x, f γ₁) = some γ₁ := by
        simp only [f, h1', ↓reduceDIte]; exact (Classical.choose_spec (hex_z γ₁ h1')).2
      have hval2 : c.val s(x, f γ₂) = some γ₂ := by
        simp only [f, h2', ↓reduceDIte]; exact (Classical.choose_spec (hex_z γ₂ h2')).2
      rw [heq] at hval1
      exact Option.some.inj (hval1.symm.trans hval2)
    calc U_R.card = (U_R.image f).card := (Finset.card_image_of_injOn hf_inj).symm
      _ ≤ R'.card := Finset.card_le_card (Finset.image_subset_iff.mpr hf_maps)
  -- Split R' into S (deg = D) and T (deg < D)
  let S : Finset V := R'.filter (fun z => H.degree z = D)
  let T : Finset V := R'.filter (fun z => H.degree z < D)
  have hR'_split : R'.card = S.card + T.card := by
    have hdisj : Disjoint S T := by
      rw [Finset.disjoint_left]
      intro z h1 h2
      simp only [S, T, Finset.mem_filter] at h1 h2
      omega
    have hunion : S ∪ T = R' := by
      ext z
      simp only [S, T, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (h | h) <;> exact h.1
      · intro hz
        have hle := (maxDegree_le_iff H).mp hmax z
        by_cases heq : H.degree z = D
        · exact Or.inl ⟨hz, heq⟩
        · exact Or.inr ⟨hz, by omega⟩
    rw [← hunion, Finset.card_union_of_disjoint hdisj]
  have hT_le_sum : T.card ≤ ∑ z ∈ R', (c.missing z).card := by
    calc T.card = ∑ _z ∈ T, 1 := by simp
      _ ≤ ∑ z ∈ T, (c.missing z).card := by
          apply Finset.sum_le_sum
          intro z hz
          have hzR' := (Finset.mem_filter.mp hz).1
          have hdeg_lt := (Finset.mem_filter.mp hz).2
          have hzy : z ≠ y := (Finset.mem_erase.mp hzR').1
          have hzx : z ≠ x := (hF.all_adj z (List.mem_toFinset.mp (Finset.mem_erase.mp hzR').2)).ne.symm
          have hcard := c.card_missing_of_other htot hzx hzy
          omega
      _ ≤ ∑ z ∈ R', (c.missing z).card :=
          Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
  have hsum_R : ∑ w ∈ R, (c.missing w).card = (c.missing y).card + ∑ z ∈ R', (c.missing z).card :=
    (Finset.add_sum_erase R (fun w => (c.missing w).card) hyR).symm
  have hmy : (c.missing y).card = D - H.degree y + 1 := by
    have hnone_yx : c.val s(y, x) = none := by rwa [Sym2.eq_swap]
    have htot_yx : c.isTotalOn s(y, x) := by rwa [Sym2.eq_swap]
    have hcard := c.card_missing_of_uncolored hxy.symm htot_yx hnone_yx
    have hdeg_le := (maxDegree_le_iff H).mp hmax y
    have hdeg_pos : 1 ≤ H.degree y := by
      have : x ∈ H.neighborFinset y := (H.mem_neighborFinset y x).mpr hxy.symm
      exact Finset.one_le_card.mpr ⟨x, this⟩
    omega
  have hS_sub : S ⊆ (H.neighborFinset x).filter (fun z => z ≠ y ∧ H.degree z = D) := by
    intro z hz
    simp only [S, R', Finset.mem_filter, Finset.mem_erase] at hz
    simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset]
    exact ⟨hF.all_adj z (List.mem_toFinset.mp hz.1.2), hz.1.1, hz.2⟩
  have hS_ge : D - H.degree y + 1 ≤ S.card := by omega
  exact le_trans hS_ge (Finset.card_le_card hS_sub)

section Kierstead

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Helper K0b: for pairwise distinct `y, x, z, t` in a non-`D`-colorable graph,
    with `c` total outside the uncolored edge `s(x, z)`, `c(xy) = γ`, `c(zt) = γ`, `τ ∈ M(x) ∩ M(t)`,
    `α ∈ M(z) ∩ M(y) ∩ M(t)`, `τ ≠ α`, we derive `False`. -/
lemma kierstead_K0b {H : SimpleGraph V} {D : ℕ}
    (hnc : ¬ IsEdgeColorable H D) (c : PartialColoring H D)
    {y x z t : V} (hyx : y ≠ x) (hyz : y ≠ z) (hyt : y ≠ t)
    (hxz_ne : x ≠ z) (hxt : x ≠ t) (hzt_ne : z ≠ t)
    (hxz : H.Adj x z) (htot : c.isTotalOn s(x, z)) (hnone : c.val s(x, z) = none)
    {γ τ α : Fin D} (hxy_val : c.val s(x, y) = some γ) (hzt_val : c.val s(z, t) = some γ)
    (hτx : τ ∈ c.missing x) (hαz : α ∈ c.missing z)
    (hαy : α ∈ c.missing y) (hαt : α ∈ c.missing t) (hτt : τ ∈ c.missing t) : False := by
  classical
  by_cases hτy : τ ∈ c.missing y
  · exact recolor_three_edges_contradiction hnc c hyx hyz hyt hxz_ne hxt hzt_ne
      hxz htot hnone hxy_val hzt_val hτx hτy hαz hαt
  · have hdisj_xz := c.disjoint_missing_endpoints hnc hxz htot
    have hαx : α ∉ c.missing x := fun h => Finset.disjoint_left.mp hdisj_xz h hαz
    have hτz : τ ∉ c.missing z := fun h => Finset.disjoint_left.mp hdisj_xz hτx h
    have hτα : τ ≠ α := fun h => hαx (h ▸ hτx)
    have hγ_ne_τ : γ ≠ τ := fun h => c.not_mem_missing_of_val hxy_val (h ▸ hτx)
    have hγ_ne_α : γ ≠ α := fun h => c.not_mem_missing_of_val hzt_val (h ▸ hαz)
    have hreach_xz : (kempeGraph c τ α).Reachable x z :=
      kempe_reachable_endpoints hnc c hxz htot hτx hαz
    have hdeg_x : (kempeGraph c τ α).degree x = 1 := by
      rw [kempeGraph_degree_eq c hτα x]; simp [hτx, hαx]
    have hdeg_z : (kempeGraph c τ α).degree z = 1 := by
      rw [kempeGraph_degree_eq c hτα z]; simp [hτz, hαz]
    have hdeg_y : (kempeGraph c τ α).degree y = 1 := by
      rw [kempeGraph_degree_eq c hτα y]; simp [hτy, hαy]
    have hnot_yx : ¬ (kempeGraph c τ α).Reachable y x := by
      intro hyx_r
      rcases at_most_two_deg_one_in_component (kempeGraph c τ α)
          (kempeGraph_degree_le_two c) hdeg_x hdeg_z hdeg_y hreach_xz hyx_r.symm with
        h | h | h
      · exact hxz_ne h
      · exact hyx h.symm
      · exact hyz h.symm
    have hnot_yz : ¬ (kempeGraph c τ α).Reachable y z :=
      fun hyz_r => hnot_yx (hyz_r.trans hreach_xz.symm)
    -- t has degree 0 in kempeGraph c τ α, so t is not reachable from y
    have hnot_yt : ¬ (kempeGraph c τ α).Reachable y t := by
      intro hyt_r
      obtain ⟨p⟩ := hyt_r
      cases p.reverse with
      | nil => exact hyt rfl
      | cons hadj _ =>
        have hdeg_t : (kempeGraph c τ α).degree t = 0 := by
          rw [kempeGraph_degree_eq c hτα t]; simp [hτt, hαt]
        have hpos : 0 < (kempeGraph c τ α).degree t :=
          Finset.card_pos.mpr ⟨_, ((kempeGraph c τ α).mem_neighborFinset t _).mpr hadj⟩
        omega
    let c' := c.swapComp τ α y
    exact recolor_three_edges_contradiction hnc c' hyx hyz hyt hxz_ne hxt hzt_ne hxz
      (c.swapComp_isTotalOn τ α y htot) (c.swapComp_val_none τ α y hnone)
      (c.swapComp_val_of_ne τ α y hxy_val hγ_ne_τ hγ_ne_α)
      (c.swapComp_val_of_ne τ α y hzt_val hγ_ne_τ hγ_ne_α)
      (by rw [c.missing_swapComp_of_not_reachable τ α y x hnot_yx]; exact hτx)
      (by rw [c.mem_missing_swapComp_of_reachable τ α (SimpleGraph.Reachable.refl y)]; simpa using hαy)
      (by rw [c.missing_swapComp_of_not_reachable τ α y z hnot_yz]; exact hαz)
      (by rw [c.missing_swapComp_of_not_reachable τ α y t hnot_yt]; exact hαt)

/-- Helper K0: for pairwise distinct `y, x, z, t` in a non-`D`-colorable graph,
    with `c` total outside the uncolored edge `s(x, z)`, `c(xy) = γ`, `c(zt) = γ`, distinct `τ, α, β`,
    `τ ∈ M(x)`, `α ∈ M(z)`, `α, β ∈ M(y) ∩ M(t)`, `β ∉ M(x)`, `β ∉ M(z)`, we derive `False`. -/
lemma kierstead_K0 {H : SimpleGraph V} {D : ℕ}
    (hnc : ¬ IsEdgeColorable H D) (c : PartialColoring H D)
    {y x z t : V} (hyx : y ≠ x) (hyz : y ≠ z) (hyt : y ≠ t)
    (hxz_ne : x ≠ z) (hxt : x ≠ t) (hzt_ne : z ≠ t)
    (hxz : H.Adj x z) (htot : c.isTotalOn s(x, z)) (hnone : c.val s(x, z) = none)
    {γ τ α β : Fin D} (hαβ : α ≠ β) (hxy_val : c.val s(x, y) = some γ)
    (hzt_val : c.val s(z, t) = some γ)
    (hτx : τ ∈ c.missing x) (hαz : α ∈ c.missing z)
    (hαy : α ∈ c.missing y) (hβy : β ∈ c.missing y)
    (hαt : α ∈ c.missing t) (hβt : β ∈ c.missing t)
    (hβx : β ∉ c.missing x) (hβz : β ∉ c.missing z) : False := by
  classical
  by_cases hτy : τ ∈ c.missing y
  · exact recolor_three_edges_contradiction hnc c hyx hyz hyt hxz_ne hxt hzt_ne
      hxz htot hnone hxy_val hzt_val hτx hτy hαz hαt
  · by_cases hτt : τ ∈ c.missing t
    · exact kierstead_K0b hnc c hyx hyz hyt hxz_ne hxt hzt_ne hxz htot hnone
        hxy_val hzt_val hτx hαz hαy hαt hτt
    · have hdisj_xz := c.disjoint_missing_endpoints hnc hxz htot
      have hτz : τ ∉ c.missing z := fun h => Finset.disjoint_left.mp hdisj_xz hτx h
      have hτβ : τ ≠ β := fun h => hβx (h ▸ hτx)
      have hτα : τ ≠ α := fun h => Finset.disjoint_left.mp hdisj_xz hτx (h ▸ hαz)
      have hγ_ne_τ : γ ≠ τ := fun h => c.not_mem_missing_of_val hxy_val (h ▸ hτx)
      have hγ_ne_β : γ ≠ β := fun h => c.not_mem_missing_of_val_right hxy_val (h ▸ hβy)
      by_cases hxy_r : (kempeGraph c τ β).Reachable x y
      · -- Then t is not reachable from x or y in kempeGraph c τ β!
        have hdeg_x : (kempeGraph c τ β).degree x = 1 := by
          rw [kempeGraph_degree_eq c hτβ x]; simp [hτx, hβx]
        have hdeg_y : (kempeGraph c τ β).degree y = 1 := by
          rw [kempeGraph_degree_eq c hτβ y]; simp [hτy, hβy]
        have hdeg_t : (kempeGraph c τ β).degree t = 1 := by
          rw [kempeGraph_degree_eq c hτβ t]; simp [hτt, hβt]
        have hnot_tx : ¬ (kempeGraph c τ β).Reachable t x := by
          intro htx
          rcases at_most_two_deg_one_in_component (kempeGraph c τ β)
              (kempeGraph_degree_le_two c) hdeg_x hdeg_y hdeg_t hxy_r htx.symm with
            h | h | h
          · exact hyx h.symm
          · exact hxt h
          · exact hyt h
        have hnot_ty : ¬ (kempeGraph c τ β).Reachable t y :=
          fun hty => hnot_tx (hty.trans hxy_r.symm)
        let c' := c.swapComp τ β t
        exact kierstead_K0b hnc c' hyx hyz hyt hxz_ne hxt hzt_ne hxz
          (c.swapComp_isTotalOn τ β t htot) (c.swapComp_val_none τ β t hnone)
          (c.swapComp_val_of_ne τ β t hxy_val hγ_ne_τ hγ_ne_β)
          (c.swapComp_val_of_ne τ β t hzt_val hγ_ne_τ hγ_ne_β)
          (by rw [c.missing_swapComp_of_not_reachable τ β t x hnot_tx]; exact hτx)
          (by rw [c.missing_swapComp_of_both_present τ β t z hτz hβz]; exact hαz)
          (by rw [c.missing_swapComp_of_not_reachable τ β t y hnot_ty]; exact hαy)
          (by rw [c.mem_missing_swapComp_of_ne τ β t t hτα.symm hαβ]; exact hαt)
          (by rw [c.mem_missing_swapComp_of_reachable τ β (SimpleGraph.Reachable.refl t)]; simpa using hβt)
      · -- x is not reachable from y in kempeGraph c τ β; swap on K(y)!
        have hnot_yx : ¬ (kempeGraph c τ β).Reachable y x := fun hr => hxy_r hr.symm
        let c' := c.swapComp τ β y
        exact recolor_three_edges_contradiction hnc c' hyx hyz hyt hxz_ne hxt hzt_ne hxz
          (c.swapComp_isTotalOn τ β y htot) (c.swapComp_val_none τ β y hnone)
          (c.swapComp_val_of_ne τ β y hxy_val hγ_ne_τ hγ_ne_β)
          (c.swapComp_val_of_ne τ β y hzt_val hγ_ne_τ hγ_ne_β)
          (by rw [c.missing_swapComp_of_not_reachable τ β y x hnot_yx]; exact hτx)
          (by rw [c.mem_missing_swapComp_of_reachable τ β (SimpleGraph.Reachable.refl y)]; simpa using hβy)
          (by rw [c.missing_swapComp_of_both_present τ β y z hτz hβz]; exact hαz)
          (by rw [c.mem_missing_swapComp_of_ne τ β y t hτα.symm hαβ]; exact hαt)

/-- Helper K1: `c` colors `H - xy`, `c(xz) = γ ∈ M(y)`, `c(zt) = α' ∈ M(y)`, `γ ∈ M(t)`,
    and `β ∈ M(t) ∩ M(y)` with `β ≠ γ` gives `False`. -/
lemma kierstead_K1 {H : SimpleGraph V} [DecidableRel H.Adj] {D : ℕ}
    (hmax : maxDegree H ≤ D) (hmin : IsMinimalNonColorable H D)
    (c : PartialColoring H D)
    {y x z t : V} (hyx : y ≠ x) (hyz : y ≠ z) (hyt : y ≠ t)
    (hxz_ne : x ≠ z) (hxt : x ≠ t) (hzt_ne : z ≠ t)
    (hxy : H.Adj x y) (htot : c.isTotalOn s(x, y)) (hnone : c.val s(x, y) = none)
    {γ α' β : Fin D} (hxz_val : c.val s(x, z) = some γ) (hγy : γ ∈ c.missing y)
    (hzt_val : c.val s(z, t) = some α') (hα'y : α' ∈ c.missing y)
    (hγt : γ ∈ c.missing t) (hβt : β ∈ c.missing t) (hβy : β ∈ c.missing y) (hβγ : β ≠ γ) :
    False := by
  have hmx_pos : 0 < (c.missing x).card := by
    have hcard := c.card_missing_of_uncolored hxy htot hnone
    have hdeg := (maxDegree_le_iff H).mp hmax x
    omega
  obtain ⟨τ, hτx⟩ := Finset.card_pos.mp hmx_pos
  have hmf := multifan_missing_pairwise_disjoint hmax hmin hxy c htot hnone
  have hxz_adj : H.Adj x z := c.only_edges (by simp [hxz_val])
  have hα'β : α' ≠ β := fun h => c.not_mem_missing_of_val_right hzt_val (h ▸ hβt)
  have hα'γ : α' ≠ γ := by
    intro rfl
    have h1 : c.val s(z, x) = some α' := by rwa [Sym2.eq_swap]
    exact hxt (c.proper h1 hzt_val)
  have hne_xy_zt : s(x, y) ≠ s(z, t) := by
    intro h; rcases Sym2.eq_iff.mp h with ⟨rfl, _⟩ | ⟨rfl, _⟩
    · exact hxz_ne rfl
    · exact hxt rfl
  have hne_xz_zt : s(x, z) ≠ s(z, t) := by
    intro h; rcases Sym2.eq_iff.mp h with ⟨h', _⟩ | ⟨h', _⟩
    · exact hxz_ne h'
    · exact hxt h'
  let c₁ := c.shiftEdge hxy hnone hxz_val hγy
  let c₃ := c.doubleShift hyt hxt hzt_ne hxy hnone hxz_val hzt_val hγy hγt
  have htot₃ : c₃.isTotalOn s(x, z) := by
    intro e' he' hne
    dsimp [c₃, PartialColoring.doubleShift, doubleShiftVal]
    split_ifs
    · simp
    · exact c.shiftEdge_isTotalOn hxy hnone hxz_val hγy htot e' he' hne
  have hnone₃ : c₃.val s(x, z) = none := by
    dsimp [c₃, PartialColoring.doubleShift, doubleShiftVal]
    simp only [hne_xz_zt, ↓reduceIte]
    exact c.shiftEdge_val_uncolored hxy hnone hxz_val hγy
  have hxy₃ : c₃.val s(x, y) = some γ := by
    dsimp [c₃, PartialColoring.doubleShift, doubleShiftVal]
    simp only [hne_xy_zt, ↓reduceIte, shiftEdgeVal]
  have hzt₃ : c₃.val s(z, t) = some γ := by
    dsimp [c₃, PartialColoring.doubleShift, doubleShiftVal]
    simp
  have hmiss_eq_of_ne_zt : ∀ w : V, w ≠ z → w ≠ t → c₃.missing w = c₁.missing w := by
    intro w hwz hwt
    ext δ
    simp only [PartialColoring.mem_missing_iff]
    have hval : ∀ u, c₃.val s(w, u) = c₁.val s(w, u) := by
      intro u
      dsimp [c₃, c₁, PartialColoring.doubleShift, doubleShiftVal, PartialColoring.shiftEdge]
      have hne : s(w, u) ≠ s(z, t) := by
        intro h; rcases Sym2.eq_iff.mp h with ⟨rfl, _⟩ | ⟨rfl, _⟩
        · exact hwz rfl
        · exact hwt rfl
      simp only [hne, ↓reduceIte]
    simp [hval]
  have hτx₃ : τ ∈ c₃.missing x := by
    rw [hmiss_eq_of_ne_zt x hxz_ne hxt, c.shiftEdge_missing_x hxy hnone hxz_val hγy]; exact hτx
  have hβx₃ : β ∉ c₃.missing x := by
    rw [hmiss_eq_of_ne_zt x hxz_ne hxt, c.shiftEdge_missing_x hxy hnone hxz_val hγy]
    exact fun h => Finset.disjoint_left.mp hmf.1 h hβy
  have hα'y₃ : α' ∈ c₃.missing y := by
    rw [hmiss_eq_of_ne_zt y hyz hyt, c.shiftEdge_missing_y hxy hnone hxz_val hγy]
    exact Finset.mem_erase.mpr ⟨hα'γ, hα'y⟩
  have hβy₃ : β ∈ c₃.missing y := by
    rw [hmiss_eq_of_ne_zt y hyz hyt, c.shiftEdge_missing_y hxy hnone hxz_val hγy]
    exact Finset.mem_erase.mpr ⟨hβγ, hβy⟩
  have hα'z₃ : α' ∈ c₃.missing z := by
    rw [PartialColoring.mem_missing_iff]
    intro u hu
    dsimp [c₃, PartialColoring.doubleShift, doubleShiftVal] at hu
    split_ifs at hu with h1
    · exact hα'γ (Option.some.inj hu).symm
    · have h1' : s(z, u) ≠ s(x, y) := by
        intro h; rcases Sym2.eq_iff.mp h with ⟨h', _⟩ | ⟨h', _⟩
        · exact hxz_ne h'.symm
        · exact hyz h'.symm
      have h2' : s(z, u) ≠ s(x, z) := by
        intro h
        change (c.shiftEdge hxy hnone hxz_val hγy).val s(z, u) = some α' at hu
        rw [h, c.shiftEdge_val_uncolored hxy hnone hxz_val hγy] at hu; cases hu
      change (c.shiftEdge hxy hnone hxz_val hγy).val s(z, u) = some α' at hu
      rw [c.shiftEdge_val_other hxy hnone hxz_val hγy h1' h2'] at hu
      have hut : u = t := c.proper hu hzt_val
      subst hut; exact h1 rfl
  have hβz₃ : β ∉ c₃.missing z := by
    intro h
    have hβ_not_z : β ∉ c.missing z := fun hz =>
      Finset.disjoint_left.mp (hmf.2.1 z γ hxz_val hγy).2 hβy hz
    rw [c.mem_missing_iff] at hβ_not_z; push Not at hβ_not_z
    obtain ⟨u, hu⟩ := hβ_not_z
    have h1' : s(z, u) ≠ s(z, t) := by
      intro h'; rw [h', hzt_val] at hu; exact hα'β (Option.some.inj hu)
    have h2' : s(z, u) ≠ s(x, y) := by
      intro h'; rw [h', hnone] at hu; cases hu
    have h3' : s(z, u) ≠ s(x, z) := by
      intro h'; rw [h', hxz_val] at hu; exact hβγ (Option.some.inj hu).symm
    have hval : c₃.val s(z, u) = some β := by
      dsimp [c₃, PartialColoring.doubleShift, doubleShiftVal]
      simp only [h1', ↓reduceIte]
      have := c.shiftEdge_val_other hxy hnone hxz_val hγy h2' h3'
      exact this.trans hu
    exact (c₃.mem_missing_iff z β).mp h u hval
  have hα't₃ : α' ∈ c₃.missing t := by
    rw [PartialColoring.mem_missing_iff]
    intro u hu
    dsimp [c₃, PartialColoring.doubleShift, doubleShiftVal] at hu
    split_ifs at hu with h1
    · exact hα'γ (Option.some.inj hu).symm
    · have h1' : s(t, u) ≠ s(x, y) := by
        intro h; rcases Sym2.eq_iff.mp h with ⟨h', _⟩ | ⟨h', _⟩
        · exact hxt h'.symm
        · exact hyt h'.symm
      have h2' : s(t, u) ≠ s(x, z) := by
        intro h; rcases Sym2.eq_iff.mp h with ⟨h', _⟩ | ⟨h', _⟩
        · exact hxt h'.symm
        · exact hzt_ne h'.symm
      change (c.shiftEdge hxy hnone hxz_val hγy).val s(t, u) = some α' at hu
      rw [c.shiftEdge_val_other hxy hnone hxz_val hγy h1' h2'] at hu
      have htz : c.val s(t, z) = some α' := by rwa [Sym2.eq_swap]
      have huz : u = z := c.proper hu htz
      subst huz; exact h1 Sym2.eq_swap
  have hβt₃ : β ∈ c₃.missing t := by
    rw [PartialColoring.mem_missing_iff]
    intro u hu
    dsimp [c₃, PartialColoring.doubleShift, doubleShiftVal] at hu
    split_ifs at hu with h1
    · exact hβγ (Option.some.inj hu).symm
    · have h1' : s(t, u) ≠ s(x, y) := by
        intro h; rcases Sym2.eq_iff.mp h with ⟨h', _⟩ | ⟨h', _⟩
        · exact hxt h'.symm
        · exact hyt h'.symm
      have h2' : s(t, u) ≠ s(x, z) := by
        intro h; rcases Sym2.eq_iff.mp h with ⟨h', _⟩ | ⟨h', _⟩
        · exact hxt h'.symm
        · exact hzt_ne h'.symm
      change (c.shiftEdge hxy hnone hxz_val hγy).val s(t, u) = some β at hu
      rw [c.shiftEdge_val_other hxy hnone hxz_val hγy h1' h2'] at hu
      exact (c.mem_missing_iff t β).mp hβt u hu
  exact kierstead_K0 hmin.1 c₃ hyx hyz hyt hxz_ne hxt hzt_ne hxz_adj htot₃ hnone₃
    hα'β hxy₃ hzt₃ hτx₃ hα'z₃ hα'y₃ hβy₃ hα't₃ hβt₃ hβx₃ hβz₃

/-- Helper K2: `c` colors `H - xy`, `c(xz) = γ ∈ M(y)`, `c(zt) = α' ∈ M(y)`,
    `τ ∈ M(t) ∩ M(x)`, and `β ∈ M(t) ∩ M(y)` gives `False`. -/
lemma kierstead_K2 {H : SimpleGraph V} [DecidableRel H.Adj] {D : ℕ}
    (hmax : maxDegree H ≤ D) (hmin : IsMinimalNonColorable H D)
    (c : PartialColoring H D)
    {y x z t : V} (hyx : y ≠ x) (hyz : y ≠ z) (hyt : y ≠ t)
    (hxz_ne : x ≠ z) (hxt : x ≠ t) (hzt_ne : z ≠ t)
    (hxy : H.Adj x y) (htot : c.isTotalOn s(x, y)) (hnone : c.val s(x, y) = none)
    {γ α' τ β : Fin D} (hxz_val : c.val s(x, z) = some γ) (hγy : γ ∈ c.missing y)
    (hzt_val : c.val s(z, t) = some α') (hα'y : α' ∈ c.missing y)
    (hτt : τ ∈ c.missing t) (hτx : τ ∈ c.missing x)
    (hβt : β ∈ c.missing t) (hβy : β ∈ c.missing y) : False := by
  classical
  have hmf := multifan_missing_pairwise_disjoint hmax hmin hxy c htot hnone
  have hxz_adj : H.Adj x z := c.only_edges (by simp [hxz_val])
  have hα'γ : α' ≠ γ := by
    intro rfl
    have h1 : c.val s(z, x) = some α' := by rwa [Sym2.eq_swap]
    exact hxt (c.proper h1 hzt_val)
  by_cases hγt : γ ∈ c.missing t
  · -- Direct doubleShift -> K0b!
    have hne_xy_zt : s(x, y) ≠ s(z, t) := by
      intro h; rcases Sym2.eq_iff.mp h with ⟨rfl, _⟩ | ⟨rfl, _⟩
      · exact hxz_ne rfl
      · exact hxt rfl
    have hne_xz_zt : s(x, z) ≠ s(z, t) := by
      intro h; rcases Sym2.eq_iff.mp h with ⟨h', _⟩ | ⟨h', _⟩
      · exact hxz_ne h'
      · exact hxt h'
    let c₁ := c.shiftEdge hxy hnone hxz_val hγy
    let c₃ := c.doubleShift hyt hxt hzt_ne hxy hnone hxz_val hzt_val hγy hγt
    have htot₃ : c₃.isTotalOn s(x, z) := by
      intro e' he' hne
      dsimp [c₃, PartialColoring.doubleShift, doubleShiftVal]
      split_ifs
      · simp
      · exact c.shiftEdge_isTotalOn hxy hnone hxz_val hγy htot e' he' hne
    have hnone₃ : c₃.val s(x, z) = none := by
      dsimp [c₃, PartialColoring.doubleShift, doubleShiftVal]
      simp only [hne_xz_zt, ↓reduceIte]
      exact c.shiftEdge_val_uncolored hxy hnone hxz_val hγy
    have hxy₃ : c₃.val s(x, y) = some γ := by
      dsimp [c₃, PartialColoring.doubleShift, doubleShiftVal]
      simp only [hne_xy_zt, ↓reduceIte, shiftEdgeVal]
    have hzt₃ : c₃.val s(z, t) = some γ := by
      dsimp [c₃, PartialColoring.doubleShift, doubleShiftVal]; simp
    have hmiss_eq_of_ne_zt : ∀ w : V, w ≠ z → w ≠ t → c₃.missing w = c₁.missing w := by
      intro w hwz hwt; ext δ; simp only [PartialColoring.mem_missing_iff]
      have hval : ∀ u, c₃.val s(w, u) = c₁.val s(w, u) := by
        intro u
        dsimp [c₃, c₁, PartialColoring.doubleShift, doubleShiftVal, PartialColoring.shiftEdge]
        have hne : s(w, u) ≠ s(z, t) := by
          intro h; rcases Sym2.eq_iff.mp h with ⟨rfl, _⟩ | ⟨rfl, _⟩
          · exact hwz rfl
          · exact hwt rfl
        simp only [hne, ↓reduceIte]
      simp [hval]
    have hτx₃ : τ ∈ c₃.missing x := by
      rw [hmiss_eq_of_ne_zt x hxz_ne hxt, c.shiftEdge_missing_x hxy hnone hxz_val hγy]; exact hτx
    have hα'y₃ : α' ∈ c₃.missing y := by
      rw [hmiss_eq_of_ne_zt y hyz hyt, c.shiftEdge_missing_y hxy hnone hxz_val hγy]
      exact Finset.mem_erase.mpr ⟨hα'γ, hα'y⟩
    have hα'z₃ : α' ∈ c₃.missing z := by
      rw [PartialColoring.mem_missing_iff]; intro u hu
      dsimp [c₃, PartialColoring.doubleShift, doubleShiftVal] at hu; split_ifs at hu with h1
      · exact hα'γ (Option.some.inj hu).symm
      · have h1' : s(z, u) ≠ s(x, y) := by
          intro h; rcases Sym2.eq_iff.mp h with ⟨h', _⟩ | ⟨h', _⟩
          · exact hxz_ne h'.symm
          · exact hyz h'.symm
        have h2' : s(z, u) ≠ s(x, z) := by
          intro h
          change (c.shiftEdge hxy hnone hxz_val hγy).val s(z, u) = some α' at hu
          rw [h, c.shiftEdge_val_uncolored hxy hnone hxz_val hγy] at hu; cases hu
        change (c.shiftEdge hxy hnone hxz_val hγy).val s(z, u) = some α' at hu
        rw [c.shiftEdge_val_other hxy hnone hxz_val hγy h1' h2'] at hu
        have hut : u = t := c.proper hu hzt_val; subst hut; exact h1 rfl
    have hα't₃ : α' ∈ c₃.missing t := by
      rw [PartialColoring.mem_missing_iff]; intro u hu
      dsimp [c₃, PartialColoring.doubleShift, doubleShiftVal] at hu; split_ifs at hu with h1
      · exact hα'γ (Option.some.inj hu).symm
      · have h1' : s(t, u) ≠ s(x, y) := by
          intro h; rcases Sym2.eq_iff.mp h with ⟨h', _⟩ | ⟨h', _⟩
          · exact hxt h'.symm
          · exact hyt h'.symm
        have h2' : s(t, u) ≠ s(x, z) := by
          intro h; rcases Sym2.eq_iff.mp h with ⟨h', _⟩ | ⟨h', _⟩
          · exact hxt h'.symm
          · exact hzt_ne h'.symm
        change (c.shiftEdge hxy hnone hxz_val hγy).val s(t, u) = some α' at hu
        rw [c.shiftEdge_val_other hxy hnone hxz_val hγy h1' h2'] at hu
        have htz : c.val s(t, z) = some α' := by rwa [Sym2.eq_swap]
        have huz : u = z := c.proper hu htz; subst huz; exact h1 Sym2.eq_swap
    have hτγ : τ ≠ γ := fun h => Finset.disjoint_left.mp hmf.1 hτx (h ▸ hγy)
    have hτt₃ : τ ∈ c₃.missing t := by
      rw [PartialColoring.mem_missing_iff]; intro u hu
      dsimp [c₃, PartialColoring.doubleShift, doubleShiftVal] at hu; split_ifs at hu with h1
      · exact hτγ (Option.some.inj hu).symm
      · have h1' : s(t, u) ≠ s(x, y) := by
          intro h; rcases Sym2.eq_iff.mp h with ⟨h', _⟩ | ⟨h', _⟩
          · exact hxt h'.symm
          · exact hyt h'.symm
        have h2' : s(t, u) ≠ s(x, z) := by
          intro h; rcases Sym2.eq_iff.mp h with ⟨h', _⟩ | ⟨h', _⟩
          · exact hxt h'.symm
          · exact hzt_ne h'.symm
        change (c.shiftEdge hxy hnone hxz_val hγy).val s(t, u) = some τ at hu
        rw [c.shiftEdge_val_other hxy hnone hxz_val hγy h1' h2'] at hu
        exact (c.mem_missing_iff t τ).mp hτt u hu
    exact kierstead_K0b hmin.1 c₃ hyx hyz hyt hxz_ne hxt hzt_ne hxz_adj htot₃ hnone₃
      hxy₃ hzt₃ hτx₃ hα'z₃ hα'y₃ hα't₃ hτt₃
  · -- γ ∉ c.missing t: swap (γ, τ) on K(t) -> reduces to K1!
    have hβγ : β ≠ γ := fun h => hγt (h ▸ hβt)
    have hβτ : β ≠ τ := fun h => Finset.disjoint_left.mp hmf.1 (h ▸ hτx) hβy
    have hγx : γ ∉ c.missing x := c.not_mem_missing_of_val hxz_val
    have hτy : τ ∉ c.missing y := fun h => Finset.disjoint_left.mp hmf.1 hτx h
    have hγτ : γ ≠ τ := fun h => hτy (h ▸ hγy)
    have hα'τ : α' ≠ τ := fun h => hτy (h ▸ hα'y)
    have hreach_xy : (kempeGraph c γ τ).Reachable x y :=
      (kempe_reachable_endpoints hmin.1 c hxy.symm (by rwa [Sym2.eq_swap]) hγy hτx).symm
    have hdeg_x : (kempeGraph c γ τ).degree x = 1 := by
      rw [kempeGraph_degree_eq c hγτ x]; simp [hγx, hτx]
    have hdeg_y : (kempeGraph c γ τ).degree y = 1 := by
      rw [kempeGraph_degree_eq c hγτ y]; simp [hγy, hτy]
    have hdeg_t : (kempeGraph c γ τ).degree t = 1 := by
      rw [kempeGraph_degree_eq c hγτ t]; simp [hγt, hτt]
    have hnot_tx : ¬ (kempeGraph c γ τ).Reachable t x := by
      intro htx
      rcases at_most_two_deg_one_in_component (kempeGraph c γ τ)
          (kempeGraph_degree_le_two c) hdeg_x hdeg_y hdeg_t hreach_xy htx.symm with
        h | h | h
      · exact hyx h.symm
      · exact hxt h
      · exact hyt h
    have hnot_ty : ¬ (kempeGraph c γ τ).Reachable t y :=
      fun hty => hnot_tx (hty.trans hreach_xy.symm)
    let c' := c.swapComp γ τ t
    exact kierstead_K1 hmax hmin c' hyx hyz hyt hxz_ne hxt hzt_ne hxy
      (c.swapComp_isTotalOn γ τ t htot) (c.swapComp_val_none γ τ t hnone)
      (by rw [c.swapComp_val_of_not_reachable γ τ z hnot_tx]; exact hxz_val)
      (by rw [c.missing_swapComp_of_not_reachable γ τ t y hnot_ty]; exact hγy)
      (c.swapComp_val_of_ne γ τ t hzt_val hα'γ hα'τ)
      (by rw [c.missing_swapComp_of_not_reachable γ τ t y hnot_ty]; exact hα'y)
      (by rw [c.mem_missing_swapComp_of_reachable γ τ (SimpleGraph.Reachable.refl t)]; simpa using hτt)
      (by rw [c.mem_missing_swapComp_of_ne γ τ t t hβγ hβτ]; exact hβt)
      (by rw [c.missing_swapComp_of_not_reachable γ τ t y hnot_ty]; exact hβy)
      hβγ

/-- Sub-case of Kierstead Lemma 3 when `c(zt) = τ ∈ M(x)`: shifting `xy ← γ` gives
    `M(t) ∩ M(x) = ∅` and `γ ∉ M(t)`. -/
lemma kierstead_shift_disjoint_of_mem_mx {H : SimpleGraph V} [DecidableRel H.Adj] {D : ℕ}
    (hmax : maxDegree H ≤ D) (hmin : IsMinimalNonColorable H D)
    (c : PartialColoring H D)
    {y x z t : V} (_hyx : y ≠ x) (hyz : y ≠ z) (hyt : y ≠ t)
    (hxz_ne : x ≠ z) (hxt : x ≠ t) (hzt_ne : z ≠ t)
    (hxy : H.Adj x y) (htot : c.isTotalOn s(x, y)) (hnone : c.val s(x, y) = none)
    {γ τ : Fin D} (hxz_val : c.val s(x, z) = some γ) (hγy : γ ∈ c.missing y)
    (hzt_val : c.val s(z, t) = some τ) (hτx : τ ∈ c.missing x) :
    Disjoint (c.missing x) (c.missing t) ∧ γ ∉ c.missing t := by
  have hxz_adj : H.Adj x z := c.only_edges (by simp [hxz_val])
  let c₁ := c.shiftEdge hxy hnone hxz_val hγy
  have htot₁ : c₁.isTotalOn s(z, x) := by
    rw [Sym2.eq_swap]; exact c.shiftEdge_isTotalOn hxy hnone hxz_val hγy htot
  have hnone₁ : c₁.val s(z, x) = none := by
    rw [Sym2.eq_swap]; exact c.shiftEdge_val_uncolored hxy hnone hxz_val hγy
  have hzt₁ : c₁.val s(z, t) = some τ := by
    rw [c.shiftEdge_val_other hxy hnone hxz_val hγy]
    · exact hzt_val
    · intro h; rcases Sym2.eq_iff.mp h with ⟨h', _⟩ | ⟨h', _⟩
      · exact hxz_ne h'.symm
      · exact hyz h'.symm
    · intro h; rcases Sym2.eq_iff.mp h with ⟨h', _⟩ | ⟨_, h'⟩
      · exact hxz_ne h'.symm
      · exact hxt h'.symm
  have hτx₁ : τ ∈ c₁.missing x := by
    rw [c.shiftEdge_missing_x hxy hnone hxz_val hγy]; exact hτx
  have hmf₁ := multifan_missing_pairwise_disjoint hmax hmin hxz_adj.symm c₁ htot₁ hnone₁
  have hdt := hmf₁.2.1 t τ hzt₁ hτx₁
  have hmt₁ : c₁.missing t = c.missing t :=
    c.shiftEdge_missing_other hxy hnone hxz_val hγy hxt.symm hyt.symm hzt_ne.symm
  have hmx₁ : c₁.missing x = c.missing x := c.shiftEdge_missing_x hxy hnone hxz_val hγy
  have hγz₁ : γ ∈ c₁.missing z := by
    rw [c.shiftEdge_missing_z hxy hnone hxz_val hγy]; exact Finset.mem_insert_self γ _
  refine ⟨?_, ?_⟩
  · rw [← hmx₁, ← hmt₁]; exact hdt.2
  · intro hγt
    exact Finset.disjoint_left.mp hdt.1 hγz₁ (hmt₁.symm ▸ hγt)

end Kierstead

/-- **Compared Auxiliary Theorem (4-Vertex Kierstead Path Overlap Bound, Cao & Chen Lemma 3):**
    In any minimal non-`D`-edge-colorable graph `H` with `maxDegree H ≤ D`, for pairwise distinct
    vertices `y, x, z, t` with `H.Adj x y`, `c` a proper `D`-edge-coloring of `H - xy`,
    `c(xz) ∈ M(y)` (`z` reached), and `c(zt) ∈ U = M(x) ∪ M(y)`, we have `|M(t) ∩ U| ≤ 1`. -/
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
  classical
  by_contra hgt
  have hge2 : 2 ≤ (c.missing t ∩ (c.missing x ∪ c.missing y)).card := by omega
  obtain ⟨α, hα, β, hβ, hαβ⟩ := Finset.one_lt_card.mp
    (by omega : 1 < (c.missing t ∩ (c.missing x ∪ c.missing y)).card)
  simp only [Finset.mem_inter, Finset.mem_union] at hα hβ
  have hmf := multifan_missing_pairwise_disjoint hmax hmin hxy c htot hnone
  have hτ_not_t : τ ∉ c.missing t := c.not_mem_missing_of_val_right hzt_val
  have hτα : τ ≠ α := fun h => hτ_not_t (h ▸ hα.1)
  have hτβ : τ ≠ β := fun h => hτ_not_t (h ▸ hβ.1)
  rcases Finset.mem_union.mp hτU with hτx | hτy
  · -- Case 1: τ ∈ M(x)
    have hshift := kierstead_shift_disjoint_of_mem_mx hmax hmin c
      hyx hyz hyt hxz_ne hxt hzt_ne hxy htot hnone hxz_val hγy hzt_val hτx
    have hαy : α ∈ c.missing y :=
      hα.2.resolve_left (fun h => Finset.disjoint_left.mp hshift.1 h hα.1)
    have hβy : β ∈ c.missing y :=
      hβ.2.resolve_left (fun h => Finset.disjoint_left.mp hshift.1 h hβ.1)
    have hαγ : α ≠ γ := fun h => hshift.2 (h ▸ hα.1)
    have hτy : τ ∉ c.missing y := fun h => Finset.disjoint_left.mp hmf.1 hτx h
    have hαx : α ∉ c.missing x := fun h => Finset.disjoint_left.mp hmf.1 h hαy
    have hγ_ne_τ : γ ≠ τ := fun h => hτy (h ▸ hγy)
    have hreach_xy : (kempeGraph c τ α).Reachable x y :=
      kempe_reachable_endpoints hmin.1 c hxy htot hτx hαy
    have hdeg_x : (kempeGraph c τ α).degree x = 1 := by
      rw [kempeGraph_degree_eq c hτα x]; simp [hτx, hαx]
    have hdeg_y : (kempeGraph c τ α).degree y = 1 := by
      rw [kempeGraph_degree_eq c hτα y]; simp [hτy, hαy]
    have hdeg_t : (kempeGraph c τ α).degree t = 1 := by
      rw [kempeGraph_degree_eq c hτα t]; simp [hτ_not_t, hα.1]
    have hnot_tx : ¬ (kempeGraph c τ α).Reachable t x := by
      intro htx
      rcases at_most_two_deg_one_in_component (kempeGraph c τ α)
          (kempeGraph_degree_le_two c) hdeg_x hdeg_y hdeg_t hreach_xy htx.symm with
        h | h | h
      · exact hyx h.symm
      · exact hxt h
      · exact hyt h
    have hnot_ty : ¬ (kempeGraph c τ α).Reachable t y :=
      fun hty => hnot_tx (hty.trans hreach_xy.symm)
    -- Swap (τ, α) on K(t): zt becomes α ∈ M'(y), t misses τ ∈ M'(x) and β ∈ M'(y) -> K2!
    let c' := c.swapComp τ α t
    have htz_adj : (kempeGraph c τ α).Adj t z :=
      ⟨hzt_ne.symm, Or.inl (by rwa [Sym2.eq_swap])⟩
    have hzt' : c'.val s(z, t) = some α := by
      rw [c.swapComp_val_of_reachable τ α t htz_adj.reachable, hzt_val]
      simp [swapOpt]
    exact kierstead_K2 hmax hmin c' hyx hyz hyt hxz_ne hxt hzt_ne hxy
      (c.swapComp_isTotalOn τ α t htot) (c.swapComp_val_none τ α t hnone)
      (c.swapComp_val_of_ne τ α t hxz_val hγ_ne_τ hαγ.symm)
      (by rw [c.missing_swapComp_of_not_reachable τ α t y hnot_ty]; exact hγy)
      hzt'
      (by rw [c.missing_swapComp_of_not_reachable τ α t y hnot_ty]; exact hαy)
      (by rw [c.mem_missing_swapComp_of_reachable τ α (SimpleGraph.Reachable.refl t) τ]; simpa using hα.1)
      (by rw [c.missing_swapComp_of_not_reachable τ α t x hnot_tx]; exact hτx)
      (by rw [c.mem_missing_swapComp_of_ne τ α t t hτβ.symm hαβ.symm]; exact hβ.1)
      (by rw [c.missing_swapComp_of_not_reachable τ α t y hnot_ty]; exact hβy)
  · -- Case 2-4: τ ∈ M(y)
    rcases hα.2 with hαx | hαy
    · rcases hβ.2 with hβx | hβy
      · -- Case 3: both α, β ∈ M(x), τ ∈ M(y). Swap (α, τ) on K(t) -> c'(zt) = α ∈ M'(x), β ∈ M'(t) ∩ M'(x)!
        have hτx : τ ∉ c.missing x := fun h => Finset.disjoint_left.mp hmf.1 h hτy
        have hαy : α ∉ c.missing y := fun h => Finset.disjoint_left.mp hmf.1 hαx h
        have hγ_ne_α : γ ≠ α := fun h => hαy (h ▸ hγy)
        have hγ_ne_τ : γ ≠ τ := by
          intro rfl
          have h1 : c.val s(z, x) = some γ := by rwa [Sym2.eq_swap]
          exact hxt (c.proper h1 hzt_val)
        have hreach_xy : (kempeGraph c α τ).Reachable x y :=
          kempe_reachable_endpoints hmin.1 c hxy htot hαx hτy
        have hdeg_x : (kempeGraph c α τ).degree x = 1 := by
          rw [kempeGraph_degree_eq c hτα.symm x]; simp [hαx, hτx]
        have hdeg_y : (kempeGraph c α τ).degree y = 1 := by
          rw [kempeGraph_degree_eq c hτα.symm y]; simp [hαy, hτy]
        have hdeg_t : (kempeGraph c α τ).degree t = 1 := by
          rw [kempeGraph_degree_eq c hτα.symm t]; simp [hα.1, hτ_not_t]
        have hnot_tx : ¬ (kempeGraph c α τ).Reachable t x := by
          intro htx
          rcases at_most_two_deg_one_in_component (kempeGraph c α τ)
              (kempeGraph_degree_le_two c) hdeg_x hdeg_y hdeg_t hreach_xy htx.symm with
            h | h | h
          · exact hyx h.symm
          · exact hxt h
          · exact hyt h
        have hnot_ty : ¬ (kempeGraph c α τ).Reachable t y :=
          fun hty => hnot_tx (hty.trans hreach_xy.symm)
        let c' := c.swapComp α τ t
        have htz_adj : (kempeGraph c α τ).Adj t z :=
          ⟨hzt_ne.symm, Or.inr (by rwa [Sym2.eq_swap])⟩
        have hzt' : c'.val s(z, t) = some α := by
          rw [c.swapComp_val_of_reachable α τ t htz_adj.reachable, hzt_val]
          simp [swapOpt]
        have hshift := kierstead_shift_disjoint_of_mem_mx hmax hmin c'
          hyx hyz hyt hxz_ne hxt hzt_ne hxy
          (c.swapComp_isTotalOn α τ t htot) (c.swapComp_val_none α τ t hnone)
          (c.swapComp_val_of_ne α τ t hxz_val hγ_ne_α hγ_ne_τ)
          (by rw [c.missing_swapComp_of_not_reachable α τ t y hnot_ty]; exact hγy)
          hzt'
          (by rw [c.missing_swapComp_of_not_reachable α τ t x hnot_tx]; exact hαx)
        have hβx' : β ∈ c'.missing x := by
          rw [c.missing_swapComp_of_not_reachable α τ t x hnot_tx]; exact hβx
        have hβt' : β ∈ c'.missing t := by
          rw [c.mem_missing_swapComp_of_ne α τ t t hαβ.symm hτβ.symm]; exact hβ.1
        exact Finset.disjoint_left.mp hshift.1 hβx' hβt'
      · -- Case 2a: α ∈ M(x), β ∈ M(y), τ ∈ M(y) -> K2!
        exact kierstead_K2 hmax hmin c hyx hyz hyt hxz_ne hxt hzt_ne hxy htot hnone
          hxz_val hγy hzt_val hτy hα.1 hαx hβ.1 hβy
    · rcases hβ.2 with hβx | hβy
      · -- Case 2b: α ∈ M(y), β ∈ M(x), τ ∈ M(y) -> K2!
        exact kierstead_K2 hmax hmin c hyx hyz hyt hxz_ne hxt hzt_ne hxy htot hnone
          hxz_val hγy hzt_val hτy hβ.1 hβx hα.1 hαy
      · -- Case 4: both α, β ∈ M(y), τ ∈ M(y)
        by_cases hαγ : α = γ
        · subst hαγ
          exact kierstead_K1 hmax hmin c hyx hyz hyt hxz_ne hxt hzt_ne hxy htot hnone
            hxz_val hγy hzt_val hτy hα.1 hβ.1 hβy hαβ.symm
        · by_cases hβγ : β = γ
          · subst hβγ
            exact kierstead_K1 hmax hmin c hyx hyz hyt hxz_ne hxt hzt_ne hxy htot hnone
              hxz_val hγy hzt_val hτy hβ.1 hα.1 hαy hαβ
          · -- Pick δ ∈ M(x)
            have hmx_pos : 0 < (c.missing x).card := by
              have hcard := c.card_missing_of_uncolored hxy htot hnone
              have hdeg := (maxDegree_le_iff H).mp hmax x
              omega
            obtain ⟨δ, hδx⟩ := Finset.card_pos.mp hmx_pos
            by_cases hδt : δ ∈ c.missing t
            · exact kierstead_K2 hmax hmin c hyx hyz hyt hxz_ne hxt hzt_ne hxy htot hnone
                hxz_val hγy hzt_val hτy hδt hδx hα.1 hαy
            · -- Swap (δ, α) on K(t) -> t misses δ ∈ M'(x) and β ∈ M'(y) -> K2!
              have hδy : δ ∉ c.missing y := fun h => Finset.disjoint_left.mp hmf.1 hδx h
              have hαx : α ∉ c.missing x := fun h => Finset.disjoint_left.mp hmf.1 h hαy
              have hδα : δ ≠ α := fun h => hαx (h ▸ hδx)
              have hγ_ne_δ : γ ≠ δ := fun h => hδy (h ▸ hγy)
              have hτ_ne_δ : τ ≠ δ := fun h => hδy (h ▸ hτy)
              have hβ_ne_δ : β ≠ δ := fun h => hδy (h ▸ hβy)
              have hreach_xy : (kempeGraph c δ α).Reachable x y :=
                kempe_reachable_endpoints hmin.1 c hxy htot hδx hαy
              have hdeg_x : (kempeGraph c δ α).degree x = 1 := by
                rw [kempeGraph_degree_eq c hδα x]; simp [hδx, hαx]
              have hdeg_y : (kempeGraph c δ α).degree y = 1 := by
                rw [kempeGraph_degree_eq c hδα y]; simp [hδy, hαy]
              have hdeg_t : (kempeGraph c δ α).degree t = 1 := by
                rw [kempeGraph_degree_eq c hδα t]; simp [hδt, hα.1]
              have hnot_tx : ¬ (kempeGraph c δ α).Reachable t x := by
                intro htx
                rcases at_most_two_deg_one_in_component (kempeGraph c δ α)
                    (kempeGraph_degree_le_two c) hdeg_x hdeg_y hdeg_t hreach_xy htx.symm with
                  h | h | h
                · exact hyx h.symm
                · exact hxt h
                · exact hyt h
              have hnot_ty : ¬ (kempeGraph c δ α).Reachable t y :=
                fun hty => hnot_tx (hty.trans hreach_xy.symm)
              let c' := c.swapComp δ α t
              exact kierstead_K2 hmax hmin c' hyx hyz hyt hxz_ne hxt hzt_ne hxy
                (c.swapComp_isTotalOn δ α t htot) (c.swapComp_val_none δ α t hnone)
                (c.swapComp_val_of_ne δ α t hxz_val hγ_ne_δ (Ne.symm hαγ))
                (by rw [c.missing_swapComp_of_not_reachable δ α t y hnot_ty]; exact hγy)
                (c.swapComp_val_of_ne δ α t hzt_val hτ_ne_δ hτα)
                (by rw [c.missing_swapComp_of_not_reachable δ α t y hnot_ty]; exact hτy)
                (by rw [c.mem_missing_swapComp_of_reachable δ α (SimpleGraph.Reachable.refl t) δ]; simpa using hα.1)
                (by rw [c.missing_swapComp_of_not_reachable δ α t x hnot_tx]; exact hδx)
                (by rw [c.mem_missing_swapComp_of_ne δ α t t hβ_ne_δ hαβ.symm]; exact hβ.1)
                (by rw [c.missing_swapComp_of_not_reachable δ α t y hnot_ty]; exact hβy)

end TreewidthEdgeColoring
