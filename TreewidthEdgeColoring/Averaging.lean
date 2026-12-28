/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import TreewidthEdgeColoring.CriticalLemmas
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto

/-!
# Kempe-Exchange Averaging Over Colorings of `H - xy`

Proves the averaging framework of Subsection 3.1 of the paper for a fixed edge `xy` in a minimal
non-`D`-edge-colorable graph `H` with `maxDegree H ≤ D`:
1. Mark budget identity `(1)`: `∑_{t ≠ x, y} (B⁺ c t + B⁻ c t) = u * c_size`.
2. Kempe-path involution balance identity `(2)` for `t ∉ {x, y}`:
   `D * ∑_c T c t = u * a_t * |ColSpace| - ∑_c B⁺ c t + ∑_c B⁻ c t`.
3. Pointwise minus-mark bound `(3)`: if `t ∉ {x, y}` has at least `J ≥ 0` reached neighbors
   in coloring `c`, then `B⁻ c t ≥ J * (T c t - 2)`.
4. Averaging inequality `(4)`: if every `t ∈ W` (`W ⊆ univ \ {x, y}`) has `D - d(t) ≥ s` and
   at least `J` reached neighbors in every coloring (`0 ≤ J ≤ D / 2`), then
   `|W| * J * (u * s - 2 * D) ≤ (D - J) * u * c_size`.
-/

@[expose] public section

namespace TreewidthEdgeColoring

open Finset SimpleGraph

section Averaging

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Predicate for functions `Sym2 V → Option (Fin D)` forming a proper `D`-edge-coloring of
    `H - xy` (total outside `s(x, y)` and uncolored on `s(x, y)`). -/
def IsEdgeMinusColoring (H : SimpleGraph V) (D : ℕ) (x y : V)
    (f : Sym2 V → Option (Fin D)) : Prop :=
  (∀ u v : V, f s(u, v) ≠ none → H.Adj u v) ∧
  (∀ u v w : V, ∀ α : Fin D, f s(u, v) = some α → f s(u, w) = some α → v = w) ∧
  (∀ e : Sym2 V, e ∈ H.edgeSet → e ≠ s(x, y) → f e ≠ none) ∧
  f s(x, y) = none

/-- Finite space of all proper `D`-edge-colorings of `H - xy`. -/
abbrev ColSpace (H : SimpleGraph V) (D : ℕ) (x y : V) :=
  {f : Sym2 V → Option (Fin D) // IsEdgeMinusColoring H D x y f}

def ColSpace.toPartial {H : SimpleGraph V} {D : ℕ} {x y : V}
    (c : ColSpace H D x y) : PartialColoring H D :=
  ⟨c.1, fun h => c.2.1 _ _ h, fun h1 h2 => c.2.2.1 _ _ _ _ h1 h2⟩

omit [Fintype V] [DecidableEq V] in
lemma ColSpace.isTotalOn {H : SimpleGraph V} {D : ℕ} {x y : V}
    (c : ColSpace H D x y) : c.toPartial.isTotalOn s(x, y) :=
  c.2.2.2.1

omit [Fintype V] [DecidableEq V] in
lemma ColSpace.val_none {H : SimpleGraph V} {D : ℕ} {x y : V}
    (c : ColSpace H D x y) : c.toPartial.val s(x, y) = none :=
  c.2.2.2.2

def ColSpace.ofPartial {H : SimpleGraph V} {D : ℕ} {x y : V}
    (c : PartialColoring H D) (htot : c.isTotalOn s(x, y)) (hnone : c.val s(x, y) = none) :
    ColSpace H D x y :=
  ⟨c.val, fun _ _ h => c.only_edges h, fun _ _ _ _ h1 h2 => c.proper h1 h2, htot, hnone⟩

omit [Fintype V] [DecidableEq V] in
lemma ColSpace.toPartial_injective {H : SimpleGraph V} {D : ℕ} {x y : V} :
    Function.Injective (@ColSpace.toPartial V H D x y) := by
  intro c₁ c₂ h
  apply Subtype.ext
  exact congrArg PartialColoring.val h

/-- Union `U(c) = M(x) ∪ M(y)` for a coloring `c` of `H - xy`. -/
noncomputable def colU {H : SimpleGraph V} {D : ℕ} {x y : V}
    (c : ColSpace H D x y) : Finset (Fin D) :=
  c.toPartial.missing x ∪ c.toPartial.missing y

/-- Complement `C(c) = [D] \ U(c)` for a coloring `c` of `H - xy`. -/
noncomputable def colC {H : SimpleGraph V} {D : ℕ} {x y : V}
    (c : ColSpace H D x y) : Finset (Fin D) :=
  Finset.univ \ colU c

/-- For `α ∈ U(c)`, choose `x` if it misses `α`, and `y` otherwise.
    The choice is unique when the two missing sets are disjoint. -/
noncomputable def markRoot {H : SimpleGraph V} {D : ℕ} {x y : V}
    (c : ColSpace H D x y) (α : Fin D) : V := by
  classical
  exact if α ∈ c.toPartial.missing x then x else y

/-- The set of pairs `(α, β) ∈ U(c) × C(c)` producing a plus mark at `t`:
    `t` uses `α`, misses `β`, and lies in the `(α, β)`-Kempe component of `markRoot c α`. -/
noncomputable def plusMarkSet {H : SimpleGraph V} {D : ℕ} {x y : V}
    (c : ColSpace H D x y) (t : V) : Finset (Fin D × Fin D) := by
  classical
  exact (colU c ×ˢ colC c).filter (fun p =>
    p.1 ∉ c.toPartial.missing t ∧ p.2 ∈ c.toPartial.missing t ∧
    (kempeGraph c.toPartial p.1 p.2).Reachable (markRoot c p.1) t)

/-- The set of pairs `(α, β) ∈ U(c) × C(c)` producing a minus mark at `t`:
    `t` misses `α`, uses `β`, and lies in the `(α, β)`-Kempe component of `markRoot c α`. -/
noncomputable def minusMarkSet {H : SimpleGraph V} {D : ℕ} {x y : V}
    (c : ColSpace H D x y) (t : V) : Finset (Fin D × Fin D) := by
  classical
  exact (colU c ×ˢ colC c).filter (fun p =>
    p.1 ∈ c.toPartial.missing t ∧ p.2 ∉ c.toPartial.missing t ∧
    (kempeGraph c.toPartial p.1 p.2).Reachable (markRoot c p.1) t)

/-- Overlap count `T_t(c) = |M_c(t) ∩ U(c)|`. -/
noncomputable def overlapT {H : SimpleGraph V} {D : ℕ} {x y : V}
    (c : ColSpace H D x y) (t : V) : ℕ :=
  (c.toPartial.missing t ∩ colU c).card

/-- Reached neighbors of `t` in coloring `c` of `H - xy`: neighbors `z` of `t` such that
    `c(xz) ∈ M_c(y)`. -/
noncomputable def reachedNeighbors {H : SimpleGraph V} [DecidableRel H.Adj] {D : ℕ} {x y : V}
    (c : ColSpace H D x y) (t : V) : Finset V := by
  classical
  exact (H.neighborFinset t).filter (fun z =>
    ∃ γ ∈ c.toPartial.missing y, c.toPartial.val s(x, z) = some γ)

lemma card_colU {H : SimpleGraph V} [DecidableRel H.Adj] {D : ℕ}
    (hmax : maxDegree H ≤ D) (hmin : IsMinimalNonColorable H D)
    {x y : V} (hxy : H.Adj x y) (c : ColSpace H D x y) :
    (colU c).card = (D + 1 - H.degree x) + (D + 1 - H.degree y) := by
  have hdisj := c.toPartial.disjoint_missing_endpoints hmin.1 hxy c.isTotalOn
  rw [colU, Finset.card_union_of_disjoint hdisj]
  have hx := c.toPartial.card_missing_of_uncolored hxy c.isTotalOn c.val_none
  have hy := c.toPartial.card_missing_of_uncolored hxy.symm
    (by rw [Sym2.eq_swap]; exact c.isTotalOn)
    (by rw [Sym2.eq_swap]; exact c.val_none)
  have hdx := (maxDegree_le_iff H).mp hmax x
  have hdy := (maxDegree_le_iff H).mp hmax y
  omega

lemma card_colC {H : SimpleGraph V} [DecidableRel H.Adj] {D : ℕ}
    (hmax : maxDegree H ≤ D) (hmin : IsMinimalNonColorable H D)
    {x y : V} (hxy : H.Adj x y) (c : ColSpace H D x y) :
    (colC c).card = D - ((D + 1 - H.degree x) + (D + 1 - H.degree y)) := by
  have hcompl := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (colU c))
  rw [Finset.card_univ, Fintype.card_fin, card_colU hmax hmin hxy c] at hcompl
  change (colC c).card + ((D + 1 - H.degree x) + (D + 1 - H.degree y)) = D at hcompl
  omega

/-- Mark budget identity `(1)`: for each coloring `c`,
    `∑_{t ≠ x, y} (|B⁺_t(c)| + |B⁻_t(c)|) = |U(c)| * |C(c)|`. -/
theorem mark_budget_identity {H : SimpleGraph V} [DecidableRel H.Adj] {D : ℕ}
    (hmin : IsMinimalNonColorable H D) {x y : V} (hxy : H.Adj x y) (c : ColSpace H D x y) :
    ∑ t ∈ (Finset.univ : Finset V).filter (fun t => t ≠ x ∧ t ≠ y),
      ((plusMarkSet c t).card + (minusMarkSet c t).card) =
    (colU c).card * (colC c).card := by
  classical
  have hdisj_xy := c.toPartial.disjoint_missing_endpoints hmin.1 hxy c.isTotalOn
  -- Each p = (α, β) ∈ colU c ×ˢ colC c hits a unique t ≠ x, y, in exactly one of plusMarkSet/minusMarkSet
  have hpair_unique : ∀ p ∈ colU c ×ˢ colC c,
      ∃! t : V, (t ≠ x ∧ t ≠ y) ∧ (p ∈ plusMarkSet c t ∨ p ∈ minusMarkSet c t) := by
    intro p hp
    rcases p with ⟨α, β⟩
    obtain ⟨hαU, hβC⟩ := Finset.mem_product.mp hp
    have hβ_notU : β ∉ colU c := (Finset.mem_sdiff.mp hβC).2
    have hαβ : α ≠ β := fun h => hβ_notU (h ▸ hαU)
    have hβx : β ∉ c.toPartial.missing x := fun h => hβ_notU (Finset.mem_union_left _ h)
    have hβy : β ∉ c.toPartial.missing y := fun h => hβ_notU (Finset.mem_union_right _ h)
    have hr_xor : (α ∈ c.toPartial.missing (markRoot c α) ∧ β ∉ c.toPartial.missing (markRoot c α)) ∨
        (α ∉ c.toPartial.missing (markRoot c α) ∧ β ∈ c.toPartial.missing (markRoot c α)) := by
      left
      dsimp [markRoot]
      split_ifs with hαx
      · exact ⟨hαx, hβx⟩
      · exact ⟨(Finset.mem_union.mp hαU).resolve_left hαx, hβy⟩
    let t := kempePartner c.toPartial hαβ (markRoot c α) hr_xor
    have hspec := kempePartner_spec c.toPartial hαβ (markRoot c α) hr_xor
    change t ≠ markRoot c α ∧
      (kempeGraph c.toPartial α β).Reachable (markRoot c α) t ∧
      ((α ∈ c.toPartial.missing t ∧ β ∉ c.toPartial.missing t) ∨
       (α ∉ c.toPartial.missing t ∧ β ∈ c.toPartial.missing t)) ∧
      ∀ w : V, w ≠ markRoot c α → (kempeGraph c.toPartial α β).Reachable (markRoot c α) w →
        ((α ∈ c.toPartial.missing w ∧ β ∉ c.toPartial.missing w) ∨
         (α ∉ c.toPartial.missing w ∧ β ∈ c.toPartial.missing w)) → w = t at hspec
    have ht_ne_x : t ≠ x := by
      intro htx
      by_cases hαx : α ∈ c.toPartial.missing x
      · have hr : markRoot c α = x := by simp [markRoot, hαx]
        exact hspec.1 (htx.trans hr.symm)
      · rcases hspec.2.2.1 with ⟨h1, _⟩ | ⟨_, h2⟩
        · rw [htx] at h1; exact hαx h1
        · rw [htx] at h2; exact hβx h2
    have ht_ne_y : t ≠ y := by
      intro hty
      by_cases hαx : α ∈ c.toPartial.missing x
      · have hα_not_y : α ∉ c.toPartial.missing y :=
          fun h => Finset.disjoint_left.mp hdisj_xy hαx h
        rcases hspec.2.2.1 with ⟨h1, _⟩ | ⟨_, h2⟩
        · rw [hty] at h1; exact hα_not_y h1
        · rw [hty] at h2; exact hβy h2
      · have hr : markRoot c α = y := by simp [markRoot, hαx]
        exact hspec.1 (hty.trans hr.symm)
    refine ⟨t, ⟨⟨ht_ne_x, ht_ne_y⟩, ?_⟩, ?_⟩
    · rcases hspec.2.2.1 with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · right
        simp only [minusMarkSet, Finset.mem_filter, Finset.mem_product]
        exact ⟨⟨hαU, hβC⟩, h1, h2, hspec.2.1⟩
      · left
        simp only [plusMarkSet, Finset.mem_filter, Finset.mem_product]
        exact ⟨⟨hαU, hβC⟩, h1, h2, hspec.2.1⟩
    · intro w ⟨⟨hwx, hwy⟩, hw_mem⟩
      have hw_ne_r : w ≠ markRoot c α := by
        by_cases hαx : α ∈ c.toPartial.missing x <;> simp [markRoot, hαx, hwx, hwy]
      rcases hw_mem with hplus | hminus
      · simp only [plusMarkSet, Finset.mem_filter] at hplus
        exact hspec.2.2.2 w hw_ne_r hplus.2.2.2 (Or.inr ⟨hplus.2.1, hplus.2.2.1⟩)
      · simp only [minusMarkSet, Finset.mem_filter] at hminus
        exact hspec.2.2.2 w hw_ne_r hminus.2.2.2 (Or.inl ⟨hminus.2.1, hminus.2.2.1⟩)
  -- Express RHS as sum over fibers
  let S : Finset V := Finset.univ.filter (fun t => t ≠ x ∧ t ≠ y)
  have hdisj_pm : ∀ t ∈ S, Disjoint (plusMarkSet c t) (minusMarkSet c t) := by
    intro t _
    rw [Finset.disjoint_left]
    intro p h1 h2
    simp only [plusMarkSet, minusMarkSet, Finset.mem_filter] at h1 h2
    exact h1.2.1 h2.2.1
  have hsum_union : ∑ t ∈ S, ((plusMarkSet c t).card + (minusMarkSet c t).card) =
      ∑ t ∈ S, (plusMarkSet c t ∪ minusMarkSet c t).card := by
    refine Finset.sum_congr rfl (fun t ht => (Finset.card_union_of_disjoint (hdisj_pm t ht)).symm)
  rw [hsum_union, ← Finset.card_biUnion]
  · have heq : S.biUnion (fun t => plusMarkSet c t ∪ minusMarkSet c t) = colU c ×ˢ colC c := by
      ext p
      simp only [Finset.mem_biUnion, Finset.mem_union]
      constructor
      · rintro ⟨t, _, h | h⟩
        · exact (Finset.mem_filter.mp h).1
        · exact (Finset.mem_filter.mp h).1
      · intro hp
        obtain ⟨t, ⟨htne, htmem⟩, _⟩ := hpair_unique p hp
        exact ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ t, htne⟩, htmem⟩
    rw [heq, Finset.card_product]
  · intro t₁ ht₁ t₂ ht₂ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    have hpU : p ∈ colU c ×ˢ colC c := by
      rcases Finset.mem_union.mp hp1 with h | h <;> exact (Finset.mem_filter.mp h).1
    obtain ⟨t, _, huniq⟩ := hpair_unique p hpU
    have h1 := huniq t₁ ⟨(Finset.mem_filter.mp (Finset.mem_coe.mp ht₁)).2, Finset.mem_union.mp hp1⟩
    have h2 := huniq t₂ ⟨(Finset.mem_filter.mp (Finset.mem_coe.mp ht₂)).2, Finset.mem_union.mp hp2⟩
    exact hne (h1.trans h2.symm)

/-- Kempe-exchange balance identity `(2)` in `ℤ`: for `t ∉ {x, y}`,
    `D * ∑ c, T_t(c) = u * a_t * |ColSpace| - ∑ c, B⁺_t(c) + ∑ c, B⁻_t(c)`. -/
theorem kempe_balance_identity {H : SimpleGraph V} [DecidableRel H.Adj] {D : ℕ}
    (hmax : maxDegree H ≤ D) (hmin : IsMinimalNonColorable H D)
    {x y t : V} (hxy : H.Adj x y) (htx : t ≠ x) (hty : t ≠ y)
    [Fintype (ColSpace H D x y)] :
    let u : ℕ := (D + 1 - H.degree x) + (D + 1 - H.degree y)
    let a_t : ℕ := D - H.degree t
    (D : ℤ) * (∑ c : ColSpace H D x y, (overlapT c t : ℤ)) =
      (u : ℤ) * (a_t : ℤ) * (Fintype.card (ColSpace H D x y) : ℤ) -
      (∑ c : ColSpace H D x y, ((plusMarkSet c t).card : ℤ)) +
      (∑ c : ColSpace H D x y, ((minusMarkSet c t).card : ℤ)) := by
  classical
  -- Define UnmarkedPlus and UnmarkedMinus as finsets of (c, α, β)
  let UPlus : Finset (ColSpace H D x y × Fin D × Fin D) :=
    Finset.univ.filter (fun q =>
      q.2.1 ∈ colU q.1 ∧ q.2.2 ∈ colC q.1 ∧
      q.2.1 ∉ q.1.toPartial.missing t ∧ q.2.2 ∈ q.1.toPartial.missing t ∧
      ¬ (kempeGraph q.1.toPartial q.2.1 q.2.2).Reachable (markRoot q.1 q.2.1) t)
  let UMinus : Finset (ColSpace H D x y × Fin D × Fin D) :=
    Finset.univ.filter (fun q =>
      q.2.1 ∈ colU q.1 ∧ q.2.2 ∈ colC q.1 ∧
      q.2.1 ∈ q.1.toPartial.missing t ∧ q.2.2 ∉ q.1.toPartial.missing t ∧
      ¬ (kempeGraph q.1.toPartial q.2.1 q.2.2).Reachable (markRoot q.1 q.2.1) t)
  -- The Kempe swap map on K(t)
  let swapTriple : ColSpace H D x y × Fin D × Fin D → ColSpace H D x y × Fin D × Fin D :=
    fun q =>
      (ColSpace.ofPartial (q.1.toPartial.swapComp q.2.1 q.2.2 t)
        (q.1.toPartial.swapComp_isTotalOn q.2.1 q.2.2 t q.1.isTotalOn)
        (q.1.toPartial.swapComp_val_none q.2.1 q.2.2 t q.1.val_none),
       q.2.1, q.2.2)
  have hswap_invol : ∀ q, swapTriple (swapTriple q) = q := by
    intro ⟨c, α, β⟩
    refine Prod.ext ?_ rfl
    apply ColSpace.toPartial_injective
    exact c.toPartial.swapComp_involutive α β t
  have hswap_preserves_xy : ∀ (c : ColSpace H D x y) (α β : Fin D),
      α ∈ colU c → β ∈ colC c →
      ¬ (kempeGraph c.toPartial α β).Reachable (markRoot c α) t →
      let c' := (swapTriple (c, α, β)).1
      c'.toPartial.missing x = c.toPartial.missing x ∧
      c'.toPartial.missing y = c.toPartial.missing y := by
    intro c α β hαU hβC hnot
    have hdisj_xy := c.toPartial.disjoint_missing_endpoints hmin.1 hxy c.isTotalOn
    have hβ_notU : β ∉ colU c := (Finset.mem_sdiff.mp hβC).2
    have hβx : β ∉ c.toPartial.missing x := fun h => hβ_notU (Finset.mem_union_left _ h)
    have hβy : β ∉ c.toPartial.missing y := fun h => hβ_notU (Finset.mem_union_right _ h)
    dsimp [swapTriple, ColSpace.ofPartial, ColSpace.toPartial]
    dsimp [markRoot] at hnot
    split_ifs at hnot with hαx
    · have hαy : α ∉ c.toPartial.missing y := fun h => Finset.disjoint_left.mp hdisj_xy hαx h
      exact ⟨c.toPartial.missing_swapComp_of_not_reachable α β t x (fun hr => hnot hr.symm),
             c.toPartial.missing_swapComp_of_both_present α β t y hαy hβy⟩
    · exact ⟨c.toPartial.missing_swapComp_of_both_present α β t x hαx hβx,
             c.toPartial.missing_swapComp_of_not_reachable α β t y (fun hr => hnot hr.symm)⟩
  -- Bijection UPlus ↔ UMinus
  have hcard_eq : UPlus.card = UMinus.card := by
    refine Finset.card_bij (fun q _ => swapTriple q) ?_ ?_ ?_
    · intro ⟨c, α, β⟩ hq
      simp only [UPlus, Finset.mem_filter, Finset.mem_univ, true_and] at hq
      rcases hq with ⟨hαU, hβC, hαt, hβt, hnot⟩
      have hxy_eq := hswap_preserves_xy c α β hαU hβC hnot
      have hU_eq : colU (swapTriple (c, α, β)).1 = colU c := by
        simp [colU, hxy_eq.1, hxy_eq.2]
      have hC_eq : colC (swapTriple (c, α, β)).1 = colC c := by simp [colC, hU_eq]
      have hroot_eq : markRoot (swapTriple (c, α, β)).1 α = markRoot c α := by
        simp [markRoot, hxy_eq.1]
      have hswap_p : (swapTriple (c, α, β)).1.toPartial = c.toPartial.swapComp α β t := rfl
      simp only [UMinus, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨hU_eq ▸ hαU, hC_eq ▸ hβC, ?_, ?_, ?_⟩
      · rw [hswap_p, c.toPartial.mem_missing_swapComp_of_reachable α β (SimpleGraph.Reachable.refl t) α]
        simpa using hβt
      · rw [hswap_p, c.toPartial.mem_missing_swapComp_of_reachable α β (SimpleGraph.Reachable.refl t) β]
        simpa using hαt
      · rw [hswap_p, c.toPartial.swapComp_kempeGraph_eq, hroot_eq]
        exact hnot
    · intro q₁ _ q₂ _ h
      have := congrArg swapTriple h
      rwa [hswap_invol, hswap_invol] at this
    · intro ⟨c, α, β⟩ hq
      simp only [UMinus, Finset.mem_filter, Finset.mem_univ, true_and] at hq
      rcases hq with ⟨hαU, hβC, hαt, hβt, hnot⟩
      have hxy_eq := hswap_preserves_xy c α β hαU hβC hnot
      have hU_eq : colU (swapTriple (c, α, β)).1 = colU c := by
        simp [colU, hxy_eq.1, hxy_eq.2]
      have hC_eq : colC (swapTriple (c, α, β)).1 = colC c := by simp [colC, hU_eq]
      have hroot_eq : markRoot (swapTriple (c, α, β)).1 α = markRoot c α := by
        simp [markRoot, hxy_eq.1]
      have hswap_p : (swapTriple (c, α, β)).1.toPartial = c.toPartial.swapComp α β t := rfl
      refine ⟨swapTriple (c, α, β), ?_, hswap_invol _⟩
      simp only [UPlus, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨hU_eq ▸ hαU, hC_eq ▸ hβC, ?_, ?_, ?_⟩
      · rw [hswap_p, c.toPartial.mem_missing_swapComp_of_reachable α β (SimpleGraph.Reachable.refl t) α]
        simpa using hβt
      · rw [hswap_p, c.toPartial.mem_missing_swapComp_of_reachable α β (SimpleGraph.Reachable.refl t) β]
        simpa using hαt
      · rw [hswap_p, c.toPartial.swapComp_kempeGraph_eq, hroot_eq]
        exact hnot
  -- Expand UPlus.card and UMinus.card by fibers over c
  let u : ℕ := (D + 1 - H.degree x) + (D + 1 - H.degree y)
  let c_size : ℕ := D - u
  let a_t : ℕ := D - H.degree t
  have hplus_fiber : ∀ c : ColSpace H D x y,
      (((colU c ×ˢ colC c).filter (fun p =>
          p.1 ∉ c.toPartial.missing t ∧ p.2 ∈ c.toPartial.missing t ∧
          ¬ (kempeGraph c.toPartial p.1 p.2).Reachable (markRoot c p.1) t)).card : ℤ) =
        ((u : ℤ) - (overlapT c t : ℤ)) * ((a_t : ℤ) - (overlapT c t : ℤ)) -
          ((plusMarkSet c t).card : ℤ) := by
    intro c
    let allP := (colU c \ c.toPartial.missing t) ×ˢ (colC c ∩ c.toPartial.missing t)
    let unmP := (colU c ×ˢ colC c).filter (fun p =>
      p.1 ∉ c.toPartial.missing t ∧ p.2 ∈ c.toPartial.missing t ∧
      ¬ (kempeGraph c.toPartial p.1 p.2).Reachable (markRoot c p.1) t)
    have hpart : unmP ∪ plusMarkSet c t = allP := by
      ext ⟨α, β⟩
      simp only [unmP, plusMarkSet, allP, Finset.mem_union, Finset.mem_filter, Finset.mem_product,
        Finset.mem_sdiff, Finset.mem_inter]
      tauto
    have hdisj : Disjoint unmP (plusMarkSet c t) := by
      rw [Finset.disjoint_left]
      intro p h1 h2
      simp only [unmP, plusMarkSet, Finset.mem_filter] at h1 h2
      exact h1.2.2.2 h2.2.2.2
    have hsum := Finset.card_union_of_disjoint hdisj
    rw [hpart, Finset.card_product] at hsum
    have hU_card : (colU c).card = u := card_colU hmax hmin hxy c
    have hmt_card : (c.toPartial.missing t).card = a_t := by
      have h := c.toPartial.card_missing_of_other c.isTotalOn htx hty
      have hdeg := (maxDegree_le_iff H).mp hmax t
      omega
    have h1 : (colU c \ c.toPartial.missing t).card + overlapT c t = u := by
      have h := Finset.card_sdiff_add_card_inter (colU c) (c.toPartial.missing t)
      rw [Finset.inter_comm, hU_card] at h
      exact h
    have h2 : (colC c ∩ c.toPartial.missing t).card + overlapT c t = a_t := by
      have hdisj_UC : Disjoint (colC c ∩ c.toPartial.missing t) (c.toPartial.missing t ∩ colU c) := by
        rw [Finset.disjoint_left]
        intro γ h1 h2
        exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp h1).1).2 (Finset.mem_inter.mp h2).2
      have hunion_UC : (colC c ∩ c.toPartial.missing t) ∪ (c.toPartial.missing t ∩ colU c) =
          c.toPartial.missing t := by
        ext γ
        simp only [colC, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff, Finset.mem_univ,
          true_and]
        tauto
      have hc := Finset.card_union_of_disjoint hdisj_UC
      rw [hunion_UC, hmt_card] at hc
      exact hc.symm
    have hz1 : ((colU c \ c.toPartial.missing t).card : ℤ) = (u : ℤ) - (overlapT c t : ℤ) := by
      omega
    have hz2 : ((colC c ∩ c.toPartial.missing t).card : ℤ) = (a_t : ℤ) - (overlapT c t : ℤ) := by
      omega
    have hzsum : (unmP.card : ℤ) + ((plusMarkSet c t).card : ℤ) =
        ((colU c \ c.toPartial.missing t).card : ℤ) * ((colC c ∩ c.toPartial.missing t).card : ℤ) := by
      exact_mod_cast hsum.symm
    rw [hz1, hz2] at hzsum
    linarith
  have hminus_fiber : ∀ c : ColSpace H D x y,
      (((colU c ×ˢ colC c).filter (fun p =>
          p.1 ∈ c.toPartial.missing t ∧ p.2 ∉ c.toPartial.missing t ∧
          ¬ (kempeGraph c.toPartial p.1 p.2).Reachable (markRoot c p.1) t)).card : ℤ) =
        (overlapT c t : ℤ) * ((c_size : ℤ) - ((a_t : ℤ) - (overlapT c t : ℤ))) -
          ((minusMarkSet c t).card : ℤ) := by
    intro c
    let allM := (c.toPartial.missing t ∩ colU c) ×ˢ (colC c \ c.toPartial.missing t)
    let unmM := (colU c ×ˢ colC c).filter (fun p =>
      p.1 ∈ c.toPartial.missing t ∧ p.2 ∉ c.toPartial.missing t ∧
      ¬ (kempeGraph c.toPartial p.1 p.2).Reachable (markRoot c p.1) t)
    have hpart : unmM ∪ minusMarkSet c t = allM := by
      ext ⟨α, β⟩
      simp only [unmM, minusMarkSet, allM, Finset.mem_union, Finset.mem_filter, Finset.mem_product,
        Finset.mem_sdiff, Finset.mem_inter]
      tauto
    have hdisj : Disjoint unmM (minusMarkSet c t) := by
      rw [Finset.disjoint_left]
      intro p h1 h2
      simp only [unmM, minusMarkSet, Finset.mem_filter] at h1 h2
      exact h1.2.2.2 h2.2.2.2
    have hsum := Finset.card_union_of_disjoint hdisj
    rw [hpart, Finset.card_product] at hsum
    have hC_card : (colC c).card = c_size := card_colC hmax hmin hxy c
    have hmt_card : (c.toPartial.missing t).card = a_t := by
      have h := c.toPartial.card_missing_of_other c.isTotalOn htx hty
      have hdeg := (maxDegree_le_iff H).mp hmax t
      omega
    have h2 : (colC c ∩ c.toPartial.missing t).card + overlapT c t = a_t := by
      have hdisj_UC : Disjoint (colC c ∩ c.toPartial.missing t) (c.toPartial.missing t ∩ colU c) := by
        rw [Finset.disjoint_left]
        intro γ h1 h2
        exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp h1).1).2 (Finset.mem_inter.mp h2).2
      have hunion_UC : (colC c ∩ c.toPartial.missing t) ∪ (c.toPartial.missing t ∩ colU c) =
          c.toPartial.missing t := by
        ext γ
        simp only [colC, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff, Finset.mem_univ,
          true_and]
        tauto
      have hc := Finset.card_union_of_disjoint hdisj_UC
      rw [hunion_UC, hmt_card] at hc
      exact hc.symm
    have h3 : (colC c \ c.toPartial.missing t).card + (colC c ∩ c.toPartial.missing t).card = c_size := by
      rw [Finset.card_sdiff_add_card_inter, hC_card]
    have hz3 : ((colC c \ c.toPartial.missing t).card : ℤ) =
        (c_size : ℤ) - ((a_t : ℤ) - (overlapT c t : ℤ)) := by
      omega
    have hzsum : (unmM.card : ℤ) + ((minusMarkSet c t).card : ℤ) =
        (overlapT c t : ℤ) * ((colC c \ c.toPartial.missing t).card : ℤ) := by
      exact_mod_cast hsum.symm
    rw [hz3] at hzsum
    linarith
  -- Sum over c
  have hUPlus_sum : (UPlus.card : ℤ) = ∑ c : ColSpace H D x y,
      (((colU c ×ˢ colC c).filter (fun p =>
          p.1 ∉ c.toPartial.missing t ∧ p.2 ∈ c.toPartial.missing t ∧
          ¬ (kempeGraph c.toPartial p.1 p.2).Reachable (markRoot c p.1) t)).card : ℤ) := by
    have hnat : UPlus.card = ∑ c : ColSpace H D x y,
        ((colU c ×ˢ colC c).filter (fun p =>
          p.1 ∉ c.toPartial.missing t ∧ p.2 ∈ c.toPartial.missing t ∧
          ¬ (kempeGraph c.toPartial p.1 p.2).Reachable (markRoot c p.1) t)).card := by
      rw [← Finset.card_sigma]
      refine Finset.card_bij (fun q _ => ⟨q.1, q.2⟩) ?_ ?_ ?_
      · intro ⟨c, α, β⟩ hq
        simp only [UPlus, Finset.mem_filter, Finset.mem_univ, true_and] at hq
        simp [hq]
      · intro ⟨c₁, p₁⟩ _ ⟨c₂, p₂⟩ _ h
        cases h; rfl
      · intro ⟨c, α, β⟩ hq
        simp only [Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_filter,
          Finset.mem_product] at hq
        refine ⟨(c, α, β), ?_, rfl⟩
        simp [UPlus, hq]
    exact_mod_cast hnat
  have hUMinus_sum : (UMinus.card : ℤ) = ∑ c : ColSpace H D x y,
      (((colU c ×ˢ colC c).filter (fun p =>
          p.1 ∈ c.toPartial.missing t ∧ p.2 ∉ c.toPartial.missing t ∧
          ¬ (kempeGraph c.toPartial p.1 p.2).Reachable (markRoot c p.1) t)).card : ℤ) := by
    have hnat : UMinus.card = ∑ c : ColSpace H D x y,
        ((colU c ×ˢ colC c).filter (fun p =>
          p.1 ∈ c.toPartial.missing t ∧ p.2 ∉ c.toPartial.missing t ∧
          ¬ (kempeGraph c.toPartial p.1 p.2).Reachable (markRoot c p.1) t)).card := by
      rw [← Finset.card_sigma]
      refine Finset.card_bij (fun q _ => ⟨q.1, q.2⟩) ?_ ?_ ?_
      · intro ⟨c, α, β⟩ hq
        simp only [UMinus, Finset.mem_filter, Finset.mem_univ, true_and] at hq
        simp [hq]
      · intro ⟨c₁, p₁⟩ _ ⟨c₂, p₂⟩ _ h
        cases h; rfl
      · intro ⟨c, α, β⟩ hq
        simp only [Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_filter,
          Finset.mem_product] at hq
        refine ⟨(c, α, β), ?_, rfl⟩
        simp [UMinus, hq]
    exact_mod_cast hnat
  -- Combine with u + c_size = D (need at least one coloring to know u ≤ D)
  have hu_le_D : u ≤ D := by
    obtain ⟨c₀, htot₀, hnone₀⟩ := hmin.exists_partialColoring hxy
    have h1 := card_colU hmax hmin hxy (ColSpace.ofPartial c₀ htot₀ hnone₀)
    have h2 : (colU (ColSpace.ofPartial c₀ htot₀ hnone₀)).card ≤ D := by
      simpa using Finset.card_le_univ (colU (ColSpace.ofPartial c₀ htot₀ hnone₀))
    omega
  have hu_plus_c : (u : ℤ) + (c_size : ℤ) = (D : ℤ) := by omega
  have hdiff_zero : (UPlus.card : ℤ) - (UMinus.card : ℤ) = 0 := by
    have : (UPlus.card : ℤ) = (UMinus.card : ℤ) := by exact_mod_cast hcard_eq
    linarith
  rw [hUPlus_sum, hUMinus_sum] at hdiff_zero
  simp_rw [hplus_fiber, hminus_fiber] at hdiff_zero
  rw [← Finset.sum_sub_distrib] at hdiff_zero
  have hterm : ∀ c : ColSpace H D x y,
      (((u : ℤ) - (overlapT c t : ℤ)) * ((a_t : ℤ) - (overlapT c t : ℤ)) -
        ((plusMarkSet c t).card : ℤ)) -
      ((overlapT c t : ℤ) * ((c_size : ℤ) - ((a_t : ℤ) - (overlapT c t : ℤ))) -
        ((minusMarkSet c t).card : ℤ)) =
      (u : ℤ) * (a_t : ℤ) - (D : ℤ) * (overlapT c t : ℤ) -
        ((plusMarkSet c t).card : ℤ) + ((minusMarkSet c t).card : ℤ) := by
    intro c
    have : (c_size : ℤ) = (D : ℤ) - (u : ℤ) := by linarith
    rw [this]
    ring
  simp_rw [hterm] at hdiff_zero
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum] at hdiff_zero
  linarith

/-- Pointwise minus-mark bound `(3)`: if `t ∉ {x, y}` has `≥ J` reached neighbors in coloring `c`
    (with `0 ≤ J`), then `J * (T_t(c) - 2) ≤ B⁻_t(c)`. -/
theorem pointwise_minus_mark_bound {H : SimpleGraph V} [DecidableRel H.Adj] {D : ℕ}
    (hmax : maxDegree H ≤ D) (hmin : IsMinimalNonColorable H D)
    {x y t : V} (hxy : H.Adj x y) (htx : t ≠ x) (hty : t ≠ y)
    (c : ColSpace H D x y) {J : ℝ} (hJ0 : 0 ≤ J)
    (hJ : J ≤ ((reachedNeighbors c t).card : ℝ)) :
    J * ((overlapT c t : ℝ) - 2) ≤ ((minusMarkSet c t).card : ℝ) := by
  classical
  by_cases hT : overlapT c t ≤ 2
  · have hle : (overlapT c t : ℝ) - 2 ≤ 0 := by
      have : (overlapT c t : ℝ) ≤ 2 := by exact_mod_cast hT
      linarith
    have hmul : J * ((overlapT c t : ℝ) - 2) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hJ0 hle
    have hnonneg : (0 : ℝ) ≤ ((minusMarkSet c t).card : ℝ) := by positivity
    linarith
  · have hT3 : 3 ≤ overlapT c t := by omega
    -- Show (reachedNeighbors c t).card * (overlapT c t - 1) ≤ (minusMarkSet c t).card
    have hnat : (reachedNeighbors c t).card * (overlapT c t - 1) ≤ (minusMarkSet c t).card := by
      -- For each z ∈ reachedNeighbors c t, let β_z be the color of s(z, t) and γ_z the color of s(x, z)
      have hzt_some : ∀ z ∈ reachedNeighbors c t, ∃ β : Fin D, c.toPartial.val s(z, t) = some β := by
        intro z hz
        have hadj : H.Adj t z := (H.mem_neighborFinset t z).mp (Finset.mem_filter.mp hz).1
        have hne : s(z, t) ≠ s(x, y) := by
          intro h; rcases Sym2.eq_iff.mp h with ⟨_, rfl⟩ | ⟨_, rfl⟩
          · exact hty rfl
          · exact htx rfl
        have hsome := c.isTotalOn s(z, t) hadj.symm hne
        exact Option.ne_none_iff_exists'.mp hsome
      have hxz_some : ∀ z ∈ reachedNeighbors c t,
          ∃ γ ∈ c.toPartial.missing y, c.toPartial.val s(x, z) = some γ :=
        fun z hz => (Finset.mem_filter.mp hz).2
      let colZT : ∀ z, z ∈ reachedNeighbors c t → Fin D :=
        fun z hz => Classical.choose (hzt_some z hz)
      let colXZ : ∀ z, z ∈ reachedNeighbors c t → Fin D :=
        fun z hz => Classical.choose (hxz_some z hz)
      -- Build the sigma finset of (z, α) with z ∈ reachedNeighbors c t and α ∈ (M t ∩ U).erase (colXZ z)
      let pairs := (reachedNeighbors c t).attach.sigma (fun z =>
        (c.toPartial.missing t ∩ colU c).erase (colXZ z.1 z.2))
      have hpairs_card : (reachedNeighbors c t).card * (overlapT c t - 1) ≤ pairs.card := by
        rw [Finset.card_sigma]
        calc (reachedNeighbors c t).card * (overlapT c t - 1)
            = ∑ _z ∈ (reachedNeighbors c t).attach, (overlapT c t - 1) := by
                rw [Finset.sum_const, Finset.card_attach, smul_eq_mul]
          _ ≤ ∑ z ∈ (reachedNeighbors c t).attach,
                ((c.toPartial.missing t ∩ colU c).erase (colXZ z.1 z.2)).card := by
                apply Finset.sum_le_sum
                intro z _
                exact Finset.pred_card_le_card_erase
      -- Inject pairs into minusMarkSet c t via (z, α) ↦ (α, colZT z)
      have hinj_le : pairs.card ≤ (minusMarkSet c t).card := by
        refine Finset.card_le_card_of_injOn (fun q => (q.2, colZT q.1.1 q.1.2)) ?_ ?_
        · intro ⟨⟨z, hz⟩, α⟩ hq
          simp only [Finset.mem_coe, pairs, Finset.mem_sigma, Finset.mem_attach, true_and,
            Finset.mem_erase, Finset.mem_inter] at hq
          rcases hq with ⟨hαγ, hαt, hαU⟩
          let γ := colXZ z hz
          let β := colZT z hz
          have hγ_spec := Classical.choose_spec (hxz_some z hz)
          have hγy : γ ∈ c.toPartial.missing y := hγ_spec.1
          have hxz_val : c.toPartial.val s(x, z) = some γ := hγ_spec.2
          have hzt_val : c.toPartial.val s(z, t) = some β := Classical.choose_spec (hzt_some z hz)
          have hyx : y ≠ x := hxy.ne.symm
          have hyz : y ≠ z := by intro rfl; rw [c.val_none] at hxz_val; cases hxz_val
          have hxz_ne : x ≠ z := (c.toPartial.only_edges (by simp [hxz_val])).ne
          have hzt_ne : z ≠ t := (c.toPartial.only_edges (by simp [hzt_val])).ne
          -- By Kierstead Lemma 3, since T_t ≥ 3 > 1, β ∉ colU c, so β ∈ colC c!
          have hβ_notU : β ∉ colU c := by
            intro hβU
            have hle1 := kierstead_four_vertex_overlap_le_one hmax hmin
              hyx hyz hty.symm hxz_ne htx.symm hzt_ne hxy c.toPartial
              c.isTotalOn c.val_none hxz_val hγy hzt_val hβU
            change overlapT c t ≤ 1 at hle1
            omega
          have hβC : β ∈ colC c := Finset.mem_sdiff.mpr ⟨Finset.mem_univ β, hβ_notU⟩
          have hβ_not_t : β ∉ c.toPartial.missing t := c.toPartial.not_mem_missing_of_val_right hzt_val
          -- Prove Reachable (markRoot c α) t by contradiction via swap on K(t) + Kierstead Lemma 3!
          have hreach : (kempeGraph c.toPartial α β).Reachable (markRoot c α) t := by
            by_contra hnot
            have hdisj_xy := c.toPartial.disjoint_missing_endpoints hmin.1 hxy c.isTotalOn
            have hβx : β ∉ c.toPartial.missing x := fun h => hβ_notU (Finset.mem_union_left _ h)
            have hβy : β ∉ c.toPartial.missing y := fun h => hβ_notU (Finset.mem_union_right _ h)
            let c' := c.toPartial.swapComp α β t
            have hmx' : c'.missing x = c.toPartial.missing x := by
              dsimp [markRoot] at hnot
              split_ifs at hnot with hαx
              · exact c.toPartial.missing_swapComp_of_not_reachable α β t x (fun hr => hnot hr.symm)
              · exact c.toPartial.missing_swapComp_of_both_present α β t x hαx hβx
            have hmy' : c'.missing y = c.toPartial.missing y := by
              dsimp [markRoot] at hnot
              split_ifs at hnot with hαx
              · have hαy : α ∉ c.toPartial.missing y :=
                  fun h => Finset.disjoint_left.mp hdisj_xy hαx h
                exact c.toPartial.missing_swapComp_of_both_present α β t y hαy hβy
              · exact c.toPartial.missing_swapComp_of_not_reachable α β t y (fun hr => hnot hr.symm)
            have hγ_ne_β : γ ≠ β := fun h => hβ_notU (h ▸ Finset.mem_union_right _ hγy)
            have hxz' : c'.val s(x, z) = some γ :=
              c.toPartial.swapComp_val_of_ne α β t hxz_val (Ne.symm hαγ) hγ_ne_β
            have htz_adj : (kempeGraph c.toPartial α β).Adj t z :=
              ⟨hzt_ne.symm, Or.inr (by rwa [Sym2.eq_swap])⟩
            have hzt' : c'.val s(z, t) = some α := by
              rw [c.toPartial.swapComp_val_of_reachable α β t htz_adj.reachable, hzt_val]
              simp [swapOpt]
            have hαU' : α ∈ c'.missing x ∪ c'.missing y := by rw [hmx', hmy']; exact hαU
            have hle1 := kierstead_four_vertex_overlap_le_one hmax hmin
              hyx hyz hty.symm hxz_ne htx.symm hzt_ne hxy c'
              (c.toPartial.swapComp_isTotalOn α β t c.isTotalOn)
              (c.toPartial.swapComp_val_none α β t c.val_none)
              hxz' (hmy'.symm ▸ hγy) hzt' hαU'
            -- Show ((c.toPartial.missing t ∩ colU c).erase α) ⊆ c'.missing t ∩ (c'.missing x ∪ c'.missing y)
            have hsub : (c.toPartial.missing t ∩ colU c).erase α ⊆
                c'.missing t ∩ (c'.missing x ∪ c'.missing y) := by
              intro δ hδ
              obtain ⟨hδα, hδm⟩ := Finset.mem_erase.mp hδ
              obtain ⟨hδt, hδU⟩ := Finset.mem_inter.mp hδm
              have hδβ : δ ≠ β := fun h => hβ_notU (h ▸ hδU)
              rw [Finset.mem_inter, hmx', hmy']
              exact ⟨(c.toPartial.mem_missing_swapComp_of_ne α β t t hδα hδβ).mpr hδt, hδU⟩
            have hcard_ge : overlapT c t - 1 ≤ (c'.missing t ∩ (c'.missing x ∪ c'.missing y)).card := by
              calc overlapT c t - 1
                  ≤ ((c.toPartial.missing t ∩ colU c).erase α).card := Finset.pred_card_le_card_erase
                _ ≤ (c'.missing t ∩ (c'.missing x ∪ c'.missing y)).card := Finset.card_le_card hsub
            omega
          simp only [Finset.mem_coe, minusMarkSet, Finset.mem_filter, Finset.mem_product]
          exact ⟨⟨hαU, hβC⟩, hαt, hβ_not_t, hreach⟩
        · intro ⟨⟨z₁, hz₁⟩, α₁⟩ _ ⟨⟨z₂, hz₂⟩, α₂⟩ _ heq
          have hα : α₁ = α₂ := congrArg Prod.fst heq
          have hβ : colZT z₁ hz₁ = colZT z₂ hz₂ := congrArg Prod.snd heq
          have h1 : c.toPartial.val s(t, z₁) = some (colZT z₁ hz₁) := by
            rw [Sym2.eq_swap]; exact Classical.choose_spec (hzt_some z₁ hz₁)
          have h2 : c.toPartial.val s(t, z₂) = some (colZT z₂ hz₂) := by
            rw [Sym2.eq_swap]; exact Classical.choose_spec (hzt_some z₂ hz₂)
          rw [← hβ] at h2
          have hz_eq : z₁ = z₂ := c.toPartial.proper h1 h2
          subst hα; subst hz_eq; rfl
      exact le_trans hpairs_card hinj_le
    have hnat_r : ((reachedNeighbors c t).card : ℝ) * (((overlapT c t - 1 : ℕ) : ℝ)) ≤
        ((minusMarkSet c t).card : ℝ) := by exact_mod_cast hnat
    have hT_sub : (((overlapT c t - 1 : ℕ) : ℝ)) = (overlapT c t : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega)]; simp
    rw [hT_sub] at hnat_r
    have hT2_pos : 0 ≤ (overlapT c t : ℝ) - 2 := by
      have : (3 : ℝ) ≤ (overlapT c t : ℝ) := by exact_mod_cast hT3
      linarith
    have hstep1 : J * ((overlapT c t : ℝ) - 2) ≤ ((reachedNeighbors c t).card : ℝ) * ((overlapT c t : ℝ) - 2) :=
      mul_le_mul_of_nonneg_right hJ hT2_pos
    have hstep2 : ((reachedNeighbors c t).card : ℝ) * ((overlapT c t : ℝ) - 2) ≤
        ((reachedNeighbors c t).card : ℝ) * ((overlapT c t : ℝ) - 1) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith

/-- Averaging inequality `(4)`: if every `t ∈ W` (disjoint from `{x, y}`) has `D - d(t) ≥ s`
    and at least `J` reached neighbors in every coloring `c` of `H - xy` (with `0 ≤ J ≤ D / 2`),
    then `|W| * J * (u * s - 2 * D) ≤ (D - J) * u * c_size`. -/
theorem averaging_inequality {H : SimpleGraph V} [DecidableRel H.Adj] {D : ℕ}
    (hmax : maxDegree H ≤ D) (hmin : IsMinimalNonColorable H D)
    {x y : V} (hxy : H.Adj x y)
    (W : Finset V) (hWx : x ∉ W) (hWy : y ∉ W)
    {s : ℕ} (hs : ∀ t ∈ W, s ≤ D - H.degree t)
    {J : ℝ} (hJ0 : 0 ≤ J) (h2J : 2 * J ≤ (D : ℝ))
    (hJ_reach : ∀ t ∈ W, ∀ c : ColSpace H D x y, J ≤ ((reachedNeighbors c t).card : ℝ)) :
    let u : ℕ := (D + 1 - H.degree x) + (D + 1 - H.degree y)
    let c_size : ℕ := D - u
    (W.card : ℝ) * J * ((u : ℝ) * (s : ℝ) - 2 * (D : ℝ)) ≤
      ((D : ℝ) - J) * (u : ℝ) * (c_size : ℝ) := by
  classical
  let _ : Fintype (ColSpace H D x y) := inferInstance
  let u : ℕ := (D + 1 - H.degree x) + (D + 1 - H.degree y)
  let c_size : ℕ := D - u
  -- Nonempty coloring space
  obtain ⟨c₀, htot₀, hnone₀⟩ := hmin.exists_partialColoring hxy
  have hN_pos : (0 : ℝ) < (Fintype.card (ColSpace H D x y) : ℝ) := by
    have : Nonempty (ColSpace H D x y) := ⟨ColSpace.ofPartial c₀ htot₀ hnone₀⟩
    exact_mod_cast Fintype.card_pos
  -- Per-vertex bound for each t ∈ W
  have hvert : ∀ t ∈ W,
      J * ((u : ℝ) * (s : ℝ) - 2 * (D : ℝ)) * (Fintype.card (ColSpace H D x y) : ℝ) ≤
        ((D : ℝ) - J) *
          (∑ c : ColSpace H D x y,
            (((plusMarkSet c t).card : ℝ) + ((minusMarkSet c t).card : ℝ))) := by
    intro t ht
    have htx : t ≠ x := fun h => hWx (h ▸ ht)
    have hty : t ≠ y := fun h => hWy (h ▸ ht)
    have hbal_int := kempe_balance_identity hmax hmin hxy htx hty
    have hbal : (D : ℝ) * (∑ c : ColSpace H D x y, (overlapT c t : ℝ)) =
        (u : ℝ) * ((D - H.degree t : ℕ) : ℝ) * (Fintype.card (ColSpace H D x y) : ℝ) -
        (∑ c : ColSpace H D x y, ((plusMarkSet c t).card : ℝ)) +
        (∑ c : ColSpace H D x y, ((minusMarkSet c t).card : ℝ)) := by
      have hcast : ((D : ℤ) * (∑ c : ColSpace H D x y, (overlapT c t : ℤ)) : ℝ) =
          (((u : ℤ) * ((D - H.degree t : ℕ) : ℤ) * (Fintype.card (ColSpace H D x y) : ℤ) -
            (∑ c : ColSpace H D x y, ((plusMarkSet c t).card : ℤ)) +
            (∑ c : ColSpace H D x y, ((minusMarkSet c t).card : ℤ)) : ℤ) : ℝ) := by
        exact_mod_cast hbal_int
      push_cast at hcast
      exact hcast
    have hsum_minus :
        J * ((∑ c : ColSpace H D x y, (overlapT c t : ℝ)) -
          2 * (Fintype.card (ColSpace H D x y) : ℝ)) ≤
        ∑ c : ColSpace H D x y, ((minusMarkSet c t).card : ℝ) := by
      calc J * ((∑ c : ColSpace H D x y, (overlapT c t : ℝ)) -
              2 * (Fintype.card (ColSpace H D x y) : ℝ))
          = ∑ c : ColSpace H D x y, J * ((overlapT c t : ℝ) - 2) := by
              rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
                nsmul_eq_mul]
              ring
        _ ≤ ∑ c : ColSpace H D x y, ((minusMarkSet c t).card : ℝ) :=
              Finset.sum_le_sum (fun c _ =>
                pointwise_minus_mark_bound hmax hmin hxy htx hty c hJ0 (hJ_reach t ht c))
    -- Multiply by D ≥ 0 and substitute hbal
    have hD0 : (0 : ℝ) ≤ (D : ℝ) := by positivity
    have hmulD :
        J * ((D : ℝ) * (∑ c : ColSpace H D x y, (overlapT c t : ℝ)) -
          2 * (D : ℝ) * (Fintype.card (ColSpace H D x y) : ℝ)) ≤
        (D : ℝ) * (∑ c : ColSpace H D x y, ((minusMarkSet c t).card : ℝ)) := by
      have := mul_le_mul_of_nonneg_left hsum_minus hD0
      linarith
    rw [hbal] at hmulD
    have hsat : (s : ℝ) ≤ ((D - H.degree t : ℕ) : ℝ) := by exact_mod_cast hs t ht
    have hJle : J ≤ (D : ℝ) - J := by linarith
    have hsumP_nonneg : 0 ≤ ∑ c : ColSpace H D x y, ((plusMarkSet c t).card : ℝ) :=
      Finset.sum_nonneg (fun _ _ => by positivity)
    have hu_nonneg : (0 : ℝ) ≤ (u : ℝ) := by positivity
    have hstep_s : (u : ℝ) * (s : ℝ) ≤ (u : ℝ) * ((D - H.degree t : ℕ) : ℝ) :=
      mul_le_mul_of_nonneg_left hsat hu_nonneg
    have hstep_N : J * ((u : ℝ) * (s : ℝ) - 2 * (D : ℝ)) * (Fintype.card (ColSpace H D x y) : ℝ) ≤
        J * ((u : ℝ) * ((D - H.degree t : ℕ) : ℝ) - 2 * (D : ℝ)) * (Fintype.card (ColSpace H D x y) : ℝ) := by
      have : J * ((u : ℝ) * (s : ℝ) - 2 * (D : ℝ)) ≤
          J * ((u : ℝ) * ((D - H.degree t : ℕ) : ℝ) - 2 * (D : ℝ)) :=
        mul_le_mul_of_nonneg_left (by linarith) hJ0
      exact mul_le_mul_of_nonneg_right this hN_pos.le
    have hstep_J :
        ((D : ℝ) - J) * (∑ c : ColSpace H D x y, ((minusMarkSet c t).card : ℝ)) +
        J * (∑ c : ColSpace H D x y, ((plusMarkSet c t).card : ℝ)) ≤
        ((D : ℝ) - J) *
          (∑ c : ColSpace H D x y,
            (((plusMarkSet c t).card : ℝ) + ((minusMarkSet c t).card : ℝ))) := by
      rw [Finset.sum_add_distrib]
      nlinarith
    linarith
  -- Sum hvert over t ∈ W and apply mark_budget_identity
  have hsumW := Finset.sum_le_sum (fun t ht => hvert t ht)
  rw [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum, Finset.sum_comm] at hsumW
  have hW_sub : W ⊆ (Finset.univ : Finset V).filter (fun t => t ≠ x ∧ t ≠ y) := by
    intro t ht
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ t, fun h => hWx (h ▸ ht), fun h => hWy (h ▸ ht)⟩
  have hbudget :
      ∑ c : ColSpace H D x y, ∑ t ∈ W,
        (((plusMarkSet c t).card : ℝ) + ((minusMarkSet c t).card : ℝ)) ≤
      (u : ℝ) * (c_size : ℝ) * (Fintype.card (ColSpace H D x y) : ℝ) := by
    calc ∑ c : ColSpace H D x y, ∑ t ∈ W,
          (((plusMarkSet c t).card : ℝ) + ((minusMarkSet c t).card : ℝ))
        ≤ ∑ c : ColSpace H D x y,
          ∑ t ∈ (Finset.univ : Finset V).filter (fun t => t ≠ x ∧ t ≠ y),
            (((plusMarkSet c t).card : ℝ) + ((minusMarkSet c t).card : ℝ)) := by
          apply Finset.sum_le_sum
          intro c _
          exact Finset.sum_le_sum_of_subset_of_nonneg hW_sub (fun _ _ _ => by positivity)
      _ = ∑ c : ColSpace H D x y, ((u : ℝ) * (c_size : ℝ)) := by
          apply Finset.sum_congr rfl
          intro c _
          have h1 := mark_budget_identity hmin hxy c
          rw [card_colU hmax hmin hxy c, card_colC hmax hmin hxy c] at h1
          have h1r : (∑ t ∈ (Finset.univ : Finset V).filter (fun t => t ≠ x ∧ t ≠ y),
              (((plusMarkSet c t).card : ℝ) + ((minusMarkSet c t).card : ℝ))) =
              (u : ℝ) * (c_size : ℝ) := by
            exact_mod_cast h1
          exact h1r
      _ = (u : ℝ) * (c_size : ℝ) * (Fintype.card (ColSpace H D x y) : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  have hDJ0 : 0 ≤ (D : ℝ) - J := by linarith
  have hcomb :
      (W.card : ℝ) * J * ((u : ℝ) * (s : ℝ) - 2 * (D : ℝ)) * (Fintype.card (ColSpace H D x y) : ℝ) ≤
      ((D : ℝ) - J) * (u : ℝ) * (c_size : ℝ) * (Fintype.card (ColSpace H D x y) : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_left hbudget hDJ0
    linarith
  exact le_of_mul_le_mul_right hcomb hN_pos

end Averaging

end TreewidthEdgeColoring
