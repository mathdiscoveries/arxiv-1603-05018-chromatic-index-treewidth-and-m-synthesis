/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import TreewidthEdgeColoring

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Push
import Mathlib.Tactic.Tauto

/-!
# Definitional Sanity, Negative Boundary, and Hypothesis-Satisfiability Witnesses

Kernel-checked sanity suite for all 10 definitions/structures and all hypothesis-bearing compared
theorems in `Challenge.lean`:
1. Affirmative and negative named theorems covering every Spec definition:
   `maxDegree`, `IsProperEdgeColoring`, `IsEdgeColorable`, `chromaticIndex`,
   `TreeDecomposition`, `HasTreewidthLe`, `IsMinimalNonColorable`, `PartialColoring`,
   `PartialColoring.isTotalOn`, and `PartialColoring.missing`.
2. Exact kernel-bound hypothesis-satisfiability witnesses (`∃ binders, True`) for all 6
   compared theorems in `Challenge.lean` that carry substantive hypothesis binders:
   - `chromaticIndex_eq_maxDegree_of_treewidth_le` (witnessed by star `K_{1, 10}`, `k = 1`)
   - `chromaticIndex_eq_maxDegree_of_rpow` (witnessed by star `K_{1, 10}`, `k = 1`)
   - `cubic_threshold_strict` (witnessed by `h = 4, b = 1 / 2`)
   - `multifan_missing_pairwise_disjoint` (witnessed by `C₅`, `D = 2`)
   - `vizing_adjacency_lemma` (witnessed by `K₃`, `D = 2`)
   - `kierstead_four_vertex_overlap_le_one` (witnessed by `C₅`, `D = 2`, `y = 1, x = 0, z = 4, t = 3`)
-/

public section

namespace TreewidthEdgeColoring.Sanity

open Finset SimpleGraph

/-! ## Concrete Test Graphs (`K_{1, 10}` and `C₅`) -/

/-- Star graph `K_{1, 10}` on `Fin 11` (center `0`, leaves `1..10`). -/
@[expose] def star10 : SimpleGraph (Fin 11) where
  Adj u v := (u = 0 ∧ v ≠ 0) ∨ (v = 0 ∧ u ≠ 0)
  symm := ⟨by intro u v h; tauto⟩
  loopless := ⟨by intro u h; rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> exact h rfl⟩

instance : DecidableRel star10.Adj := fun u v => by
  unfold star10; infer_instance

/-- 5-cycle `C₅` on `Fin 5` (`0 - 1 - 2 - 3 - 4 - 0`). -/
@[expose] def cycle5 : SimpleGraph (Fin 5) where
  Adj u v := (u.val + 1) % 5 = v.val ∨ (v.val + 1) % 5 = u.val
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun u h => by fin_cases u <;> simp_all⟩

instance : DecidableRel cycle5.Adj := fun u v => by
  unfold cycle5; infer_instance

/-- Edge index `0..4` for the 5 edges of `C₅`. -/
@[expose] def cycle5EdgeIdx (e : Sym2 (Fin 5)) : Fin 5 :=
  if e = s(0, 1) then 0
  else if e = s(1, 2) then 1
  else if e = s(2, 3) then 2
  else if e = s(3, 4) then 3
  else 4

/-- Proper 2-edge-coloring of `C₅` minus the edge of index `m`. -/
@[expose] def cycle5PathCol (m : Fin 5) (e : Sym2 (Fin 5)) : Fin 2 :=
  ⟨(((cycle5EdgeIdx e).val + 5 - m.val) % 5) % 2, Nat.mod_lt _ (by decide)⟩

private lemma cycle5EdgeIdx_inj :
    ∀ u v a b : Fin 5, cycle5.Adj u v → cycle5.Adj a b →
      cycle5EdgeIdx s(u, v) = cycle5EdgeIdx s(a, b) → s(u, v) = s(a, b) := by
  decide

private lemma cycle5PathCol_proper :
    ∀ m u v w : Fin 5, cycle5.Adj u v → cycle5.Adj u w → v ≠ w →
      cycle5EdgeIdx s(u, v) ≠ m → cycle5EdgeIdx s(u, w) ≠ m →
      cycle5PathCol m s(u, v) ≠ cycle5PathCol m s(u, w) := by
  decide

/-- Proper 2-edge-coloring of `C₅ - s(0, 1)`:
    `s(1, 2) ↦ 0`, `s(2, 3) ↦ 1`, `s(3, 4) ↦ 0`, `s(4, 0) ↦ 1`, `s(0, 1) ↦ none`. -/
@[expose] def cycle5ColoringVal (e : Sym2 (Fin 5)) : Option (Fin 2) :=
  if e = s(1, 2) then some 0
  else if e = s(2, 3) then some 1
  else if e = s(3, 4) then some 0
  else if e = s(4, 0) then some 1
  else none

private lemma cycle5ColoringVal_only_edges :
    ∀ u v : Fin 5, cycle5ColoringVal s(u, v) ≠ none → cycle5.Adj u v := by
  decide

private lemma cycle5ColoringVal_proper :
    ∀ u v w : Fin 5, ∀ α : Fin 2,
      cycle5ColoringVal s(u, v) = some α → cycle5ColoringVal s(u, w) = some α → v = w := by
  decide

private lemma cycle5ColoringVal_total :
    ∀ u v : Fin 5, cycle5.Adj u v → s(u, v) ≠ s(0, 1) → cycle5ColoringVal s(u, v) ≠ none := by
  decide

def cycle5Coloring : PartialColoring cycle5 2 where
  val := cycle5ColoringVal
  only_edges := fun h => cycle5ColoringVal_only_edges _ _ h
  proper := fun h1 h2 => cycle5ColoringVal_proper _ _ _ _ h1 h2

/-- Empty partial coloring assigning `none` to all pairs. -/
def emptyPartialColoring {V : Type*} (H : SimpleGraph V) (D : ℕ) : PartialColoring H D where
  val := fun _ => none
  only_edges := fun h => (h rfl).elim
  proper := fun h _ => by cases h

/-! ## Part 1: Affirmative and Negative Definition Tests (All 10 Spec Definitions) -/

/-- `maxDegree`: affirmative on empty graph (`0`) and `K₃` (`2`). -/
theorem maxDegree_empty_aff : maxDegree (⊥ : SimpleGraph (Fin 0)) = 0 := by
  simp [maxDegree]

theorem maxDegree_triangle_aff : maxDegree (⊤ : SimpleGraph (Fin 3)) = 2 := by
  decide

/-- `maxDegree`: negative check (`K₃` does not have maximum degree `3`). -/
theorem maxDegree_triangle_neg : maxDegree (⊤ : SimpleGraph (Fin 3)) ≠ 3 := by
  rw [maxDegree_triangle_aff]; decide

/-- `IsProperEdgeColoring`: affirmative 3-edge-coloring of `K₃`. -/
theorem isProperEdgeColoring_triangle3_aff :
    IsProperEdgeColoring (⊤ : SimpleGraph (Fin 3)) 3
      (fun e => if e.1 = s(0, 1) then 0 else if e.1 = s(0, 2) then 1 else 2) := by
  intro u v w huv huw hne
  revert u v w huv huw hne
  decide

/-- `IsProperEdgeColoring`: negative check (constant color `0` fails at vertex `0` of `K₃`). -/
theorem isProperEdgeColoring_const_neg :
    ¬ IsProperEdgeColoring (⊤ : SimpleGraph (Fin 3)) 2 (fun _ => 0) := by
  intro hprop
  have h01 : (⊤ : SimpleGraph (Fin 3)).Adj 0 1 := by decide
  have h02 : (⊤ : SimpleGraph (Fin 3)).Adj 0 2 := by decide
  exact hprop 0 1 2 h01 h02 (by decide) rfl

/-- `IsEdgeColorable`: affirmative (`K₃` is 3-edge-colorable). -/
theorem isEdgeColorable_triangle3_aff : IsEdgeColorable (⊤ : SimpleGraph (Fin 3)) 3 :=
  ⟨_, isProperEdgeColoring_triangle3_aff⟩

/-- `IsEdgeColorable`: negative (`K₃` is NOT 2-edge-colorable, Class 2). -/
theorem isEdgeColorable_triangle2_neg : ¬ IsEdgeColorable (⊤ : SimpleGraph (Fin 3)) 2 := by
  rintro ⟨c, hprop⟩
  have h01 : (⊤ : SimpleGraph (Fin 3)).Adj 0 1 := by decide
  have h02 : (⊤ : SimpleGraph (Fin 3)).Adj 0 2 := by decide
  have h12 : (⊤ : SimpleGraph (Fin 3)).Adj 1 2 := by decide
  have c1 : c ⟨s(0, 1), h01⟩ ≠ c ⟨s(0, 2), h02⟩ := hprop 0 1 2 h01 h02 (by decide)
  have c2 : c ⟨s(1, 0), h01.symm⟩ ≠ c ⟨s(1, 2), h12⟩ := hprop 1 0 2 h01.symm h12 (by decide)
  have c3 : c ⟨s(2, 0), h02.symm⟩ ≠ c ⟨s(2, 1), h12.symm⟩ := hprop 2 0 1 h02.symm h12.symm (by decide)
  have he1 : (⟨s(1, 0), h01.symm⟩ : (⊤ : SimpleGraph (Fin 3)).edgeSet) = ⟨s(0, 1), h01⟩ := by
    apply Subtype.ext; exact Sym2.eq_swap
  have he2 : (⟨s(2, 0), h02.symm⟩ : (⊤ : SimpleGraph (Fin 3)).edgeSet) = ⟨s(0, 2), h02⟩ := by
    apply Subtype.ext; exact Sym2.eq_swap
  have he3 : (⟨s(2, 1), h12.symm⟩ : (⊤ : SimpleGraph (Fin 3)).edgeSet) = ⟨s(1, 2), h12⟩ := by
    apply Subtype.ext; exact Sym2.eq_swap
  rw [he1] at c2
  rw [he2, he3] at c3
  generalize c ⟨s(0, 1), h01⟩ = a at c1 c2
  generalize c ⟨s(0, 2), h02⟩ = b at c1 c3
  generalize c ⟨s(1, 2), h12⟩ = d at c2 c3
  fin_cases a <;> fin_cases b <;> fin_cases d <;> simp_all

/-- `chromaticIndex`: affirmative (`χ'(K₃) = 3`) and negative (`χ'(K₃) ≠ 2`). -/
theorem chromaticIndex_triangle_aff : chromaticIndex (⊤ : SimpleGraph (Fin 3)) = 3 := by
  apply le_antisymm (Nat.sInf_le isEdgeColorable_triangle3_aff)
  have hmem := Nat.sInf_mem
    (⟨3, isEdgeColorable_triangle3_aff⟩ :
      {r | IsEdgeColorable (⊤ : SimpleGraph (Fin 3)) r}.Nonempty)
  have hge2 : maxDegree (⊤ : SimpleGraph (Fin 3)) ≤ chromaticIndex (⊤ : SimpleGraph (Fin 3)) :=
    maxDegree_le_of_isEdgeColorable (⊤ : SimpleGraph (Fin 3)) hmem
  rw [maxDegree_triangle_aff] at hge2
  have hne2 : chromaticIndex (⊤ : SimpleGraph (Fin 3)) ≠ 2 :=
    fun h => isEdgeColorable_triangle2_neg (h ▸ hmem)
  change 3 ≤ chromaticIndex (⊤ : SimpleGraph (Fin 3))
  omega

theorem chromaticIndex_triangle_neg : chromaticIndex (⊤ : SimpleGraph (Fin 3)) ≠ 2 := by
  rw [chromaticIndex_triangle_aff]; decide

/-- `TreeDecomposition`: affirmative (`K₃` admits a 1-node decomposition with bag size `3`). -/
theorem treeDecomposition_triangle_aff :
    ∃ td : TreeDecomposition (⊤ : SimpleGraph (Fin 3)) (Fin 1), (td.bag 0).card = 3 := by
  let td : TreeDecomposition (⊤ : SimpleGraph (Fin 3)) (Fin 1) :=
    ⟨⊥,
      ⟨⟨fun i j => by rw [Subsingleton.elim i j]⟩,
       fun i c hc => by
         cases c with
         | nil => exact hc.ne_nil rfl
         | cons hadj _ => exact hadj.elim⟩,
      fun _ => Finset.univ,
      fun v => ⟨0, Finset.mem_univ v⟩,
      fun _ => ⟨0, Finset.mem_univ _, Finset.mem_univ _⟩,
      fun v i j _ _ => by
        have hij : i = j := Subsingleton.elim i j
        subst hij
        exact ⟨SimpleGraph.Walk.nil, by simp⟩⟩
  exact ⟨td, by decide⟩

/-- `TreeDecomposition`: negative (`K₃` has no 1-node tree decomposition with bag size `≤ 2`). -/
theorem treeDecomposition_triangle_bag_le2_neg :
    ¬ ∃ td : TreeDecomposition (⊤ : SimpleGraph (Fin 3)) (Fin 1), (td.bag 0).card ≤ 2 := by
  rintro ⟨td, hle⟩
  have hall : (Finset.univ : Finset (Fin 3)) ⊆ td.bag 0 := by
    intro v _
    obtain ⟨i, hi⟩ := td.cover v
    rwa [Subsingleton.elim i 0] at hi
  have h3 : 3 ≤ (td.bag 0).card := le_trans (by decide) (Finset.card_le_card hall)
  omega

/-- `HasTreewidthLe`: affirmative on `K₃` (`≤ 2`) and negative on `K₃` (`¬ ≤ 1`). -/
theorem hasTreewidthLe_triangle2_aff : HasTreewidthLe (⊤ : SimpleGraph (Fin 3)) 2 := by
  obtain ⟨td, hcard⟩ := treeDecomposition_triangle_aff
  refine ⟨1, by decide, td, fun i => ?_⟩
  rw [Subsingleton.elim i 0, hcard]

theorem hasTreewidthLe_triangle1_neg : ¬ HasTreewidthLe (⊤ : SimpleGraph (Fin 3)) 1 := by
  rintro ⟨m, hm, td, hcard⟩
  let r : Fin m := ⟨0, hm⟩
  obtain ⟨ord, hord⟩ := exists_depth_order td r
  let x := ord ⟨0, by decide⟩
  let y := ord ⟨1, by decide⟩
  let z := ord ⟨2, by decide⟩
  have hxy : (⊤ : SimpleGraph (Fin 3)).Adj x y := by
    simp only [SimpleGraph.top_adj]
    intro h; have := ord.injective h; simp at this
  have hxz : (⊤ : SimpleGraph (Fin 3)).Adj x z := by
    simp only [SimpleGraph.top_adj]
    intro h; have := ord.injective h; simp at this
  have hyz : y ≠ z := by
    intro h; have := ord.injective h; simp at this
  have hx_bag : x ∈ td.bag (bagTop td r x) := mem_bag_bagTop td r x
  have hy_bag : y ∈ td.bag (bagTop td r x) :=
    mem_bagTop_of_adj_of_depth_le td r hxy (hord ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide))
  have hz_bag : z ∈ td.bag (bagTop td r x) :=
    mem_bagTop_of_adj_of_depth_le td r hxz (hord ⟨0, by decide⟩ ⟨2, by decide⟩ (by decide))
  have hsub : ({x, y, z} : Finset (Fin 3)) ⊆ td.bag (bagTop td r x) := by
    intro w hw; simp at hw; rcases hw with rfl | rfl | rfl <;> assumption
  have h3 : 3 ≤ ({x, y, z} : Finset (Fin 3)).card := by
    rw [Finset.card_insert_of_notMem, Finset.card_pair hyz]
    simp [hxy.ne, hxz.ne]
  have hle := hcard (bagTop td r x)
  have hle' := Finset.card_le_card hsub
  omega

/-- `HasTreewidthLe` and `chromaticIndex` on the empty graph (`Fin 0`). -/
theorem empty_graph_treewidth_chromaticIndex_aff :
    HasTreewidthLe (⊥ : SimpleGraph (Fin 0)) 0 ∧
    chromaticIndex (⊥ : SimpleGraph (Fin 0)) = 0 := by
  have htw : HasTreewidthLe (⊥ : SimpleGraph (Fin 0)) 0 := by
    refine ⟨1, by decide, ⟨⊥, ?_, fun _ => ∅, ?_, ?_, ?_⟩, ?_⟩
    · constructor
      · refine ⟨fun i j => by rw [Subsingleton.elim i j]⟩
      · intro i c hc
        cases c with
        | nil => exact hc.ne_nil rfl
        | cons hadj _ => exact hadj.elim
    · intro v; exact Fin.elim0 v
    · intro u _ huv; exact huv.elim
    · intro v _ _ hv; exact Fin.elim0 v
    · intro _; simp
  have hchi : chromaticIndex (⊥ : SimpleGraph (Fin 0)) = 0 := by
    have h := chromaticIndex_eq_maxDegree_of_treewidth_le (⊥ : SimpleGraph (Fin 0)) 0 htw
      (by simp [maxDegree_empty_aff])
    simpa [maxDegree_empty_aff] using h
  exact ⟨htw, hchi⟩

/-- `HasTreewidthLe` and `chromaticIndex` on the star graph `K_{1, 10}` (`k = 1`, `D = 10`). -/
theorem star10_treewidth_chromaticIndex_aff :
    maxDegree star10 = 10 ∧ HasTreewidthLe star10 1 ∧ chromaticIndex star10 = 10 := by
  have hmax : maxDegree star10 = 10 := by decide
  have htw : HasTreewidthLe star10 1 := by
    refine ⟨11, by decide, ⟨star10, ?_, fun i => {0, i}, ?_, ?_, ?_⟩, ?_⟩
    · constructor
      · refine ⟨fun i j => ?_⟩
        by_cases hi : i = 0
        · subst hi
          by_cases hj : j = 0
          · subst hj; exact SimpleGraph.Reachable.refl 0
          · exact (show star10.Adj 0 j from Or.inl ⟨rfl, hj⟩).reachable
        · by_cases hj : j = 0
          · subst hj; exact (show star10.Adj i 0 from Or.inr ⟨rfl, hi⟩).reachable
          · exact (show star10.Adj i 0 from Or.inr ⟨rfl, hi⟩).reachable.trans
              (show star10.Adj 0 j from Or.inl ⟨rfl, hj⟩).reachable
      · intro v c hc
        have hlen3 : 3 ≤ c.length := hc.three_le_length
        have h0_every_two : ∀ i : ℕ, i + 1 ≤ c.length →
            c.getVert i = 0 ∨ c.getVert (i + 1) = 0 := by
          intro i hi
          have hadj := c.adj_getVert_succ (by omega : i < c.length)
          rcases hadj with ⟨h0, _⟩ | ⟨h0, _⟩
          · exact Or.inl h0
          · exact Or.inr h0
        have h0_step2 : ∀ i : ℕ, i + 2 ≤ c.length → c.getVert i = 0 → c.getVert (i + 2) = 0 := by
          intro i hi h0
          have hadj1 := c.adj_getVert_succ (by omega : i < c.length)
          have h1ne : c.getVert (i + 1) ≠ 0 := by
            rcases hadj1 with ⟨_, hne⟩ | ⟨h1, hne⟩
            · exact hne
            · exact (hne h0).elim
          rcases h0_every_two (i + 1) (by omega) with h1 | h2
          · exact (h1ne h1).elim
          · exact h2
        rcases h0_every_two 0 (by omega) with h0 | h1
        · have h2 := h0_step2 0 (by omega) h0
          have hmem : c.support.tail.Nodup := hc.support_nodup
          have hget0 : c.support.tail[c.length - 1]'(by simp [c.length_support]; omega) =
              c.getVert c.length := by
            rw [List.getElem_tail, ← c.getVert_eq_support_getElem (by omega)]
            congr 1; omega
          have hget2 : c.support.tail[1]'(by simp [c.length_support]; omega) = c.getVert 2 := by
            rw [List.getElem_tail, ← c.getVert_eq_support_getElem (by omega)]
          have hv0 : v = 0 := by simpa [c.getVert_zero] using h0
          have heq : c.support.tail[1]'(by simp [c.length_support]; omega) =
              c.support.tail[c.length - 1]'(by simp [c.length_support]; omega) := by
            rw [hget2, hget0, c.getVert_length, h2, hv0]
          have hidx := (List.Nodup.getElem_inj_iff hmem).mp heq
          omega
        · have h3 := h0_step2 1 (by omega) h1
          have hmem : c.support.tail.Nodup := hc.support_nodup
          have hget1 : c.support.tail[0]'(by simp [c.length_support]; omega) = c.getVert 1 := by
            rw [List.getElem_tail, ← c.getVert_eq_support_getElem (by omega)]
          have hget3 : c.support.tail[2]'(by simp [c.length_support]; omega) = c.getVert 3 := by
            rw [List.getElem_tail, ← c.getVert_eq_support_getElem (by omega)]
          have heq : c.support.tail[0]'(by simp [c.length_support]; omega) =
              c.support.tail[2]'(by simp [c.length_support]; omega) := by
            rw [hget1, hget3, h1, h3]
          have hidx := (List.Nodup.getElem_inj_iff hmem).mp heq
          omega
    · intro v; exact ⟨v, by simp⟩
    · intro u v huv
      rcases huv with ⟨rfl, _⟩ | ⟨rfl, _⟩
      · exact ⟨v, by simp, by simp⟩
      · exact ⟨u, by simp, by simp⟩
    · intro v i j hi hj
      by_cases hv : v = 0
      · subst hv
        by_cases hi0 : i = 0
        · subst hi0
          by_cases hj0 : j = 0
          · subst hj0; exact ⟨SimpleGraph.Walk.nil, by simp⟩
          · exact ⟨SimpleGraph.Walk.cons (Or.inl ⟨rfl, hj0⟩) SimpleGraph.Walk.nil, by simp⟩
        · by_cases hj0 : j = 0
          · subst hj0
            exact ⟨SimpleGraph.Walk.cons (Or.inr ⟨rfl, hi0⟩) SimpleGraph.Walk.nil, by simp⟩
          · exact ⟨SimpleGraph.Walk.cons (Or.inr ⟨rfl, hi0⟩)
              (SimpleGraph.Walk.cons (Or.inl ⟨rfl, hj0⟩) SimpleGraph.Walk.nil), by simp⟩
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hi hj
        have hiv : i = v := (hi.resolve_left hv).symm
        have hjv : j = v := (hj.resolve_left hv).symm
        subst hiv; subst hjv
        exact ⟨SimpleGraph.Walk.nil, by simp⟩
    · intro i
      exact le_trans (Finset.card_insert_le 0 {i}) (by simp)
  have hchi : chromaticIndex star10 = 10 := by
    have h := chromaticIndex_eq_maxDegree_of_treewidth_le star10 1 htw (by rw [hmax]; norm_num)
    rwa [hmax] at h
  exact ⟨hmax, htw, hchi⟩

private lemma triangle_sub_col_proper :
    ∀ a b u v w : Fin 3, a ≠ b → u ≠ v → u ≠ w → v ≠ w →
      s(u, v) ≠ s(a, b) → s(u, w) ≠ s(a, b) →
      (if a ∈ s(u, v) then (0 : Fin 2) else 1) ≠ (if a ∈ s(u, w) then 0 else 1) := by
  decide

/-- `IsMinimalNonColorable`: affirmative on `K₃` with `D = 2`. -/
theorem isMinimalNonColorable_triangle2_aff :
    IsMinimalNonColorable (⊤ : SimpleGraph (Fin 3)) 2 := by
  refine ⟨isEdgeColorable_triangle2_neg, ?_⟩
  intro H' hlt
  have hex : ∃ a b : Fin 3, a ≠ b ∧ ¬ H'.Adj a b := by
    by_contra hall
    push Not at hall
    apply hlt.ne
    apply le_antisymm hlt.le
    intro a b hab
    exact hall a b hab
  obtain ⟨a, b, hab, hnot⟩ := hex
  refine ⟨fun e => if a ∈ e.1 then 0 else 1, ?_⟩
  intro u v w huv huw hne
  have h1 : s(u, v) ≠ s(a, b) := by
    intro h; rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hnot huv
    · exact hnot huv.symm
  have h2 : s(u, w) ≠ s(a, b) := by
    intro h; rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hnot huw
    · exact hnot huw.symm
  exact triangle_sub_col_proper a b u v w hab huv.ne huw.ne hne h1 h2

/-- `IsMinimalNonColorable`: negative on `K₃` with `D = 3` (since `K₃` is 3-edge-colorable). -/
theorem isMinimalNonColorable_triangle3_neg :
    ¬ IsMinimalNonColorable (⊤ : SimpleGraph (Fin 3)) 3 :=
  fun h => h.1 isEdgeColorable_triangle3_aff

/-- `IsMinimalNonColorable`: affirmative on the 5-cycle `C₅` with `D = 2`. -/
theorem isMinimalNonColorable_cycle5_aff : IsMinimalNonColorable cycle5 2 := by
  constructor
  · rintro ⟨c, hprop⟩
    have h01 : cycle5.Adj 0 1 := by decide
    have h12 : cycle5.Adj 1 2 := by decide
    have h23 : cycle5.Adj 2 3 := by decide
    have h34 : cycle5.Adj 3 4 := by decide
    have h40 : cycle5.Adj 4 0 := by decide
    have c1 : c ⟨s(1, 0), h01.symm⟩ ≠ c ⟨s(1, 2), h12⟩ := hprop 1 0 2 h01.symm h12 (by decide)
    have c2 : c ⟨s(2, 1), h12.symm⟩ ≠ c ⟨s(2, 3), h23⟩ := hprop 2 1 3 h12.symm h23 (by decide)
    have c3 : c ⟨s(3, 2), h23.symm⟩ ≠ c ⟨s(3, 4), h34⟩ := hprop 3 2 4 h23.symm h34 (by decide)
    have c4 : c ⟨s(4, 3), h34.symm⟩ ≠ c ⟨s(4, 0), h40⟩ := hprop 4 3 0 h34.symm h40 (by decide)
    have c5 : c ⟨s(0, 4), h40.symm⟩ ≠ c ⟨s(0, 1), h01⟩ := hprop 0 4 1 h40.symm h01 (by decide)
    have e1 : (⟨s(1, 0), h01.symm⟩ : cycle5.edgeSet) = ⟨s(0, 1), h01⟩ :=
      Subtype.ext Sym2.eq_swap
    have e2 : (⟨s(2, 1), h12.symm⟩ : cycle5.edgeSet) = ⟨s(1, 2), h12⟩ :=
      Subtype.ext Sym2.eq_swap
    have e3 : (⟨s(3, 2), h23.symm⟩ : cycle5.edgeSet) = ⟨s(2, 3), h23⟩ :=
      Subtype.ext Sym2.eq_swap
    have e4 : (⟨s(4, 3), h34.symm⟩ : cycle5.edgeSet) = ⟨s(3, 4), h34⟩ :=
      Subtype.ext Sym2.eq_swap
    have e5 : (⟨s(0, 4), h40.symm⟩ : cycle5.edgeSet) = ⟨s(4, 0), h40⟩ :=
      Subtype.ext Sym2.eq_swap
    rw [e1] at c1; rw [e2] at c2; rw [e3] at c3; rw [e4] at c4; rw [e5] at c5
    generalize c ⟨s(0, 1), h01⟩ = x0 at c1 c5
    generalize c ⟨s(1, 2), h12⟩ = x1 at c1 c2
    generalize c ⟨s(2, 3), h23⟩ = x2 at c2 c3
    generalize c ⟨s(3, 4), h34⟩ = x3 at c3 c4
    generalize c ⟨s(4, 0), h40⟩ = x4 at c4 c5
    fin_cases x0 <;> fin_cases x1 <;> fin_cases x2 <;> fin_cases x3 <;> fin_cases x4 <;> simp_all
  · intro H' hlt
    have hex : ∃ a b : Fin 5, cycle5.Adj a b ∧ ¬ H'.Adj a b := by
      by_contra hall
      push Not at hall
      apply hlt.ne
      apply le_antisymm hlt.le
      intro a b hab
      exact hall a b hab
    obtain ⟨a, b, hab, hnot⟩ := hex
    let m : Fin 5 := cycle5EdgeIdx s(a, b)
    refine ⟨fun e => cycle5PathCol m e.1, ?_⟩
    intro u v w huv huw hne
    have huv5 : cycle5.Adj u v := hlt.le huv
    have huw5 : cycle5.Adj u w := hlt.le huw
    have hm1 : cycle5EdgeIdx s(u, v) ≠ m := by
      intro heq
      have hpair := cycle5EdgeIdx_inj u v a b huv5 hab heq
      rcases Sym2.eq_iff.mp hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hnot huv
      · exact hnot huv.symm
    have hm2 : cycle5EdgeIdx s(u, w) ≠ m := by
      intro heq
      have hpair := cycle5EdgeIdx_inj u w a b huw5 hab heq
      rcases Sym2.eq_iff.mp hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hnot huw
      · exact hnot huw.symm
    exact cycle5PathCol_proper m u v w huv5 huw5 hne hm1 hm2

/-- `PartialColoring`: affirmative (`cycle5Coloring` exists on `C₅`) and negative (no total
    2-edge `PartialColoring` exists on `K₃`). -/
theorem partialColoring_cycle5_aff :
    ∃ c : PartialColoring cycle5 2, c.val s(0, 1) = none :=
  ⟨cycle5Coloring, rfl⟩

theorem partialColoring_triangle2_total_neg :
    ¬ ∃ c : PartialColoring (⊤ : SimpleGraph (Fin 3)) 2,
      ∀ e ∈ (⊤ : SimpleGraph (Fin 3)).edgeSet, c.val e ≠ none := by
  rintro ⟨c, htot⟩
  apply isEdgeColorable_triangle2_neg
  refine ⟨fun e => (c.val e.1).get (Option.isSome_iff_ne_none.mpr (htot e.1 e.2)), ?_⟩
  intro u v w huv huw hne heq
  have huv' : s(u, v) ∈ (⊤ : SimpleGraph (Fin 3)).edgeSet := huv
  have huw' : s(u, w) ∈ (⊤ : SimpleGraph (Fin 3)).edgeSet := huw
  have h1 : c.val s(u, v) = some ((c.val s(u, v)).get
      (Option.isSome_iff_ne_none.mpr (htot s(u, v) huv'))) := (Option.some_get _).symm
  have h2 : c.val s(u, w) = some ((c.val s(u, w)).get
      (Option.isSome_iff_ne_none.mpr (htot s(u, w) huw'))) := (Option.some_get _).symm
  dsimp only at heq
  rw [← heq] at h2
  exact hne (c.proper h1 h2)

/-- `PartialColoring.isTotalOn`: affirmative (`cycle5Coloring` is total outside `s(0, 1)`)
    and negative (`emptyPartialColoring` is not total outside `s(0, 1)` on `K₃`). -/
theorem partialColoring_isTotalOn_cycle5_aff :
    PartialColoring.isTotalOn cycle5Coloring s(0, 1) := by
  intro e he hne
  induction e using Sym2.ind with
  | _ u v => exact cycle5ColoringVal_total u v he hne

theorem partialColoring_isTotalOn_empty_neg :
    ¬ PartialColoring.isTotalOn (emptyPartialColoring (⊤ : SimpleGraph (Fin 3)) 2) s(0, 1) := by
  intro htot
  exact htot s(0, 2) (by decide) (by decide) rfl

/-- `PartialColoring.missing`: affirmative (`1 ∈ M(1)` and `0 ∈ M(0)` for `cycle5Coloring`)
    and negative (`0 ∉ M(1)` for `cycle5Coloring`). -/
theorem partialColoring_missing_cycle5_aff :
    (1 : Fin 2) ∈ PartialColoring.missing cycle5Coloring 1 ∧
    (0 : Fin 2) ∈ PartialColoring.missing cycle5Coloring 0 := by
  constructor
  · rw [PartialColoring.mem_missing_iff]; decide
  · rw [PartialColoring.mem_missing_iff]; decide

theorem partialColoring_missing_cycle5_neg :
    (0 : Fin 2) ∉ PartialColoring.missing cycle5Coloring 1 := by
  rw [PartialColoring.mem_missing_iff]
  push Not
  exact ⟨2, rfl⟩

/-! ## Part 2: Kernel-Bound Hypothesis-Satisfiability Witnesses (All 6 Compared Theorems with Hypothesis Binders) -/

/-- Hypothesis-satisfiability witness for `chromaticIndex_eq_maxDegree_of_treewidth_le`. -/
theorem chromaticIndex_eq_maxDegree_of_treewidth_le_hyp_sat :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : SimpleGraph V) (_ : DecidableRel G.Adj)
      (k : ℕ) (_ : HasTreewidthLe G k)
      (_ : 27 * (maxDegree G : ℤ) ^ 2 ≤ 4 * ((maxDegree G : ℤ) - (k : ℤ)) ^ 3),
      True :=
  ⟨Fin 11, inferInstance, inferInstance, star10, inferInstance, 1,
    star10_treewidth_chromaticIndex_aff.2.1,
    by rw [star10_treewidth_chromaticIndex_aff.1]; norm_num,
    trivial⟩

/-- Hypothesis-satisfiability witness for `chromaticIndex_eq_maxDegree_of_rpow`. -/
theorem chromaticIndex_eq_maxDegree_of_rpow_hyp_sat :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : SimpleGraph V) (_ : DecidableRel G.Adj)
      (k : ℕ) (_ : HasTreewidthLe G k)
      (_ : 3 * ((maxDegree G : ℝ) / 2) ^ ((2 : ℝ) / 3) ≤ (maxDegree G : ℝ) - (k : ℝ)),
      True :=
  ⟨Fin 11, inferInstance, inferInstance, star10, inferInstance, 1,
    star10_treewidth_chromaticIndex_aff.2.1,
    (degree_condition_iff_rpow (maxDegree star10) 1).mp
      (by rw [star10_treewidth_chromaticIndex_aff.1]; norm_num),
    trivial⟩

/-- Hypothesis-satisfiability witness for `cubic_threshold_strict`. -/
theorem cubic_threshold_strict_hyp_sat :
    ∃ (h : ℝ) (b : ℝ) (_ : 3 < h) (_ : 0 ≤ b) (_ : b ≤ 1), True :=
  ⟨4, 1 / 2, by norm_num, by norm_num, by norm_num, trivial⟩

/-- Hypothesis-satisfiability witness for `multifan_missing_pairwise_disjoint`. -/
theorem multifan_missing_pairwise_disjoint_hyp_sat :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (H : SimpleGraph V) (_ : DecidableRel H.Adj)
      (D : ℕ) (_ : maxDegree H ≤ D) (_ : IsMinimalNonColorable H D)
      (x : V) (y : V) (_ : H.Adj x y)
      (c : PartialColoring H D) (_ : c.isTotalOn s(x, y)) (_ : c.val s(x, y) = none),
      True :=
  ⟨Fin 5, inferInstance, inferInstance, cycle5, inferInstance, 2,
    by decide, isMinimalNonColorable_cycle5_aff,
    0, 1, by decide,
    cycle5Coloring, partialColoring_isTotalOn_cycle5_aff, rfl,
    trivial⟩

/-- Hypothesis-satisfiability witness for `vizing_adjacency_lemma`. -/
theorem vizing_adjacency_lemma_hyp_sat :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (H : SimpleGraph V) (_ : DecidableRel H.Adj)
      (D : ℕ) (_ : maxDegree H ≤ D) (_ : IsMinimalNonColorable H D)
      (x : V) (y : V) (_ : H.Adj x y),
      True :=
  ⟨Fin 3, inferInstance, inferInstance, ⊤, inferInstance, 2,
    le_of_eq maxDegree_triangle_aff, isMinimalNonColorable_triangle2_aff,
    0, 1, by decide,
    trivial⟩

/-- Hypothesis-satisfiability witness for `kierstead_four_vertex_overlap_le_one`. -/
theorem kierstead_four_vertex_overlap_le_one_hyp_sat :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (H : SimpleGraph V) (_ : DecidableRel H.Adj)
      (D : ℕ) (_ : maxDegree H ≤ D) (_ : IsMinimalNonColorable H D)
      (y : V) (x : V) (z : V) (t : V)
      (_ : y ≠ x) (_ : y ≠ z) (_ : y ≠ t) (_ : x ≠ z) (_ : x ≠ t) (_ : z ≠ t)
      (_ : H.Adj x y)
      (c : PartialColoring H D) (_ : c.isTotalOn s(x, y)) (_ : c.val s(x, y) = none)
      (γ : Fin D) (τ : Fin D)
      (_ : c.val s(x, z) = some γ) (_ : γ ∈ c.missing y)
      (_ : c.val s(z, t) = some τ) (_ : τ ∈ c.missing x ∪ c.missing y),
      True :=
  ⟨Fin 5, inferInstance, inferInstance, cycle5, inferInstance, 2,
    by decide, isMinimalNonColorable_cycle5_aff,
    1, 0, 4, 3,
    by decide, by decide, by decide, by decide, by decide, by decide,
    by decide,
    cycle5Coloring, partialColoring_isTotalOn_cycle5_aff, rfl,
    1, 0,
    by decide, partialColoring_missing_cycle5_aff.1,
    by decide, Finset.mem_union_left _ partialColoring_missing_cycle5_aff.2,
    trivial⟩

end TreewidthEdgeColoring.Sanity
