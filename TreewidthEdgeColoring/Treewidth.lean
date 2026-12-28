/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import TreewidthEdgeColoring.Averaging
public import Mathlib.Data.List.Sort

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Push

/-!
# Rooted Tree Decompositions, Prefix Center Selection, and Bag Intersection Bounds

Given a finite simple graph `H` with `HasTreewidthLe H k`:
1. Roots the tree decomposition at node `0`, defines `treeDepth`, ancestor relation `IsTreeAnc`, and the
   unique minimum-depth node `bagTop td r v` (written `top v` below) containing each vertex `v`.
2. Proves the later-neighbor property (every neighbor of `v` whose `top` has depth `≤ depth (top v)`
   lies in `bag (top v)`, giving `≤ k` later neighbors) and the local propagation and boundary facts
   needed for the selected neighbors.
3. Proves `D < 2k` for any minimal non-`D`-edge-colorable graph `H` of treewidth `≤ k` and
   maximum degree `D ≥ 1`.
4. For `2 ≤ m < q = D - k` (`s = q - m`), selects the first prefix whose induced maximum degree
   reaches `m`, extracts center `x`, minimum-degree neighbor `y ∈ L`, and set `W = L \ {y}`
   of size `m - 1`, and proves both `(5)` and the reached-neighbor intersection bound `(6)`
   in every coloring of `H - xy`.
-/

@[expose] public section

namespace TreewidthEdgeColoring

open Finset SimpleGraph

section RootedTree

variable {V : Type*} {H : SimpleGraph V}

/-- Unique path from root `r` to node `i` in a tree `T`. -/
noncomputable def treePath {I : Type*} {T : SimpleGraph I} (hT : T.IsTree) (r i : I) :
    T.Path r i :=
  ⟨Classical.choose (hT.existsUnique_path r i).exists,
   Classical.choose_spec (hT.existsUnique_path r i).exists⟩

lemma treePath_unique {I : Type*} {T : SimpleGraph I} (hT : T.IsTree) {r i : I}
    (p : T.Path r i) : p = treePath hT r i := by
  apply Subtype.ext
  exact (hT.existsUnique_path r i).unique p.2 (treePath hT r i).2

/-- Depth of node `i` relative to root `r` in tree `T`. -/
noncomputable def treeDepth {I : Type*} {T : SimpleGraph I} (hT : T.IsTree) (r i : I) : ℕ :=
  (treePath hT r i).1.length

/-- Ancestor relation: `a` lies on the unique path from `r` to `b`. -/
def IsTreeAnc {I : Type*} {T : SimpleGraph I} (hT : T.IsTree) (r a b : I) : Prop :=
  a ∈ (treePath hT r b).1.support

lemma isTreeAnc_refl {I : Type*} {T : SimpleGraph I} (hT : T.IsTree) (r a : I) :
    IsTreeAnc hT r a a :=
  (treePath hT r a).1.end_mem_support

lemma isTreeAnc_root {I : Type*} {T : SimpleGraph I} (hT : T.IsTree) (r b : I) :
    IsTreeAnc hT r r b :=
  (treePath hT r b).1.start_mem_support

lemma takeUntil_treePath_eq {I : Type*} [DecidableEq I] {T : SimpleGraph I} (hT : T.IsTree)
    {r a b : I} (hab : IsTreeAnc hT r a b) :
    (treePath hT r b).1.takeUntil a hab = (treePath hT r a).1 := by
  have hp : ((treePath hT r b).1.takeUntil a hab).IsPath :=
    (treePath hT r b).2.takeUntil hab
  exact congrArg Subtype.val (treePath_unique hT ⟨_, hp⟩)

lemma isTreeAnc_trans {I : Type*} [DecidableEq I] {T : SimpleGraph I} (hT : T.IsTree)
    {r a b c : I} (hab : IsTreeAnc hT r a b) (hbc : IsTreeAnc hT r b c) :
    IsTreeAnc hT r a c := by
  have heq := takeUntil_treePath_eq hT hbc
  have hmem : a ∈ ((treePath hT r c).1.takeUntil b hbc).support := by rwa [heq]
  exact SimpleGraph.Walk.support_takeUntil_subset_support _ hbc hmem

lemma depth_le_of_isTreeAnc {I : Type*} [DecidableEq I] {T : SimpleGraph I} (hT : T.IsTree)
    {r a b : I} (hab : IsTreeAnc hT r a b) :
    treeDepth hT r a ≤ treeDepth hT r b := by
  dsimp [treeDepth]
  rw [← takeUntil_treePath_eq hT hab]
  exact SimpleGraph.Walk.length_takeUntil_le_length _ hab

lemma eq_of_isTreeAnc_of_depth_eq {I : Type*} [DecidableEq I] {T : SimpleGraph I} (hT : T.IsTree)
    {r a b : I} (hab : IsTreeAnc hT r a b) (heq : treeDepth hT r a = treeDepth hT r b) :
    a = b := by
  have hsplit := SimpleGraph.Walk.take_spec (treePath hT r b).1 hab
  have hlen := congrArg SimpleGraph.Walk.length hsplit
  rw [SimpleGraph.Walk.length_append, takeUntil_treePath_eq hT hab] at hlen
  have hdrop0 : ((treePath hT r b).1.dropUntil a hab).length = 0 := by
    dsimp [treeDepth] at heq; omega
  exact SimpleGraph.Walk.eq_of_length_eq_zero hdrop0

/-- Two ancestors `a, b` of a common descendant `z` are comparable by depth:
    `depth a ≤ depth b ↔ IsTreeAnc a b`. -/
lemma isTreeAnc_iff_depth_le_of_common_desc {I : Type*} [DecidableEq I]
    {T : SimpleGraph I} (hT : T.IsTree) {r a b z : I}
    (haz : IsTreeAnc hT r a z) (hbz : IsTreeAnc hT r b z) :
    IsTreeAnc hT r a b ↔ treeDepth hT r a ≤ treeDepth hT r b := by
  constructor
  · exact depth_le_of_isTreeAnc hT
  · intro hle
    have hbz' : b ∈ (treePath hT r z).1.support := hbz
    have hsplit := SimpleGraph.Walk.take_spec (treePath hT r z).1 hbz'
    have hmem_split : a ∈ (((treePath hT r z).1.takeUntil b hbz').append
        ((treePath hT r z).1.dropUntil b hbz')).support := by
      rw [hsplit]; exact haz
    rw [SimpleGraph.Walk.support_append, List.mem_append] at hmem_split
    rcases hmem_split with htake | hdrop
    · have hmem : a ∈ ((treePath hT r z).1.takeUntil b hbz').support := by
        cases hq : ((treePath hT r z).1.takeUntil b hbz').support with
        | nil => exact (SimpleGraph.Walk.support_ne_nil _ hq).elim
        | cons _ _ =>
          simpa [hq] using htake
      rwa [takeUntil_treePath_eq hT hbz] at hmem
    · -- a ∈ tail of dropUntil b: then b ∈ takeUntil a, so IsTreeAnc b a!
      have ha_drop : a ∈ ((treePath hT r z).1.dropUntil b hbz').support :=
        List.mem_of_mem_tail hdrop
      let hpath_b_a : T.Walk b a := ((treePath hT r z).1.dropUntil b hbz').takeUntil a ha_drop
      have hlen_ba : treeDepth hT r b + hpath_b_a.length = treeDepth hT r a := by
        have hcomp : ((treePath hT r z).1.takeUntil b hbz').append hpath_b_a =
            (treePath hT r a).1 := by
          have hsub : ((treePath hT r z).1.takeUntil b hbz').append
              (hpath_b_a.append (((treePath hT r z).1.dropUntil b hbz').dropUntil a ha_drop)) =
              (treePath hT r z).1 := by
            dsimp only [hpath_b_a]
            rw [SimpleGraph.Walk.take_spec _ ha_drop]
            exact hsplit
          have hnodup : (((treePath hT r z).1.takeUntil b hbz').append hpath_b_a).IsPath := by
            rw [SimpleGraph.Walk.append_assoc] at hsub
            have hp_all : ((((treePath hT r z).1.takeUntil b hbz').append hpath_b_a).append
                (((treePath hT r z).1.dropUntil b hbz').dropUntil a ha_drop)).IsPath := by
              rw [hsub]; exact (treePath hT r z).2
            exact hp_all.of_append_left
          exact congrArg Subtype.val (treePath_unique hT ⟨_, hnodup⟩)
        have hl := congrArg SimpleGraph.Walk.length hcomp
        rw [SimpleGraph.Walk.length_append, takeUntil_treePath_eq hT hbz] at hl
        exact hl
      have hba_zero : hpath_b_a.length = 0 := by omega
      have hba_eq : b = a := SimpleGraph.Walk.eq_of_length_eq_zero hba_zero
      subst hba_eq
      exact isTreeAnc_refl hT r b

/-- If `a` is an ancestor of `b` and `b` is an ancestor of `c`, and `v` is in both `bag a`
    and `bag c`, then `v ∈ bag b`. -/
lemma mem_bag_of_isTreeAnc_between {I : Type*} [DecidableEq I]
    (td : TreeDecomposition H I) (r : I) {a b c : I} {v : V}
    (hab : IsTreeAnc td.isTree r a b) (hbc : IsTreeAnc td.isTree r b c)
    (ha : v ∈ td.bag a) (hc : v ∈ td.bag c) : v ∈ td.bag b := by
  have hac : IsTreeAnc td.isTree r a c := isTreeAnc_trans td.isTree hab hbc
  -- The unique path from a to c is (treePath r c).dropUntil a hac, and b lies on it!
  let p_ac : td.T.Path a c :=
    ⟨(treePath td.isTree r c).1.dropUntil a hac, (treePath td.isTree r c).2.dropUntil hac⟩
  obtain ⟨w, hw⟩ := td.connected v a c ha hc
  have hp_eq : w.toPath.1 = p_ac.1 :=
    (td.isTree.existsUnique_path a c).unique w.toPath.2 p_ac.2
  -- Show b ∈ p_ac.1.support
  have hb_in_drop : b ∈ p_ac.1.support := by
    by_cases hba : b = a
    · subst hba; exact p_ac.1.start_mem_support
    · have hsplit := SimpleGraph.Walk.take_spec (treePath td.isTree r c).1 hac
      have hb_mem : b ∈ (((treePath td.isTree r c).1.takeUntil a hac).append p_ac.1).support := by
        rw [hsplit]; exact hbc
      rw [SimpleGraph.Walk.support_append, List.mem_append] at hb_mem
      rcases hb_mem with htake | hdrop
      · exfalso
        have hbtake : b ∈ ((treePath td.isTree r c).1.takeUntil a hac).support := by
          cases hq : ((treePath td.isTree r c).1.takeUntil a hac).support with
          | nil => exact (SimpleGraph.Walk.support_ne_nil _ hq).elim
          | cons _ _ => simpa [hq] using htake
        rw [takeUntil_treePath_eq td.isTree hac] at hbtake
        have hle1 := depth_le_of_isTreeAnc td.isTree hab
        have hle2 := depth_le_of_isTreeAnc td.isTree hbtake
        exact hba (eq_of_isTreeAnc_of_depth_eq td.isTree hab (le_antisymm hle1 hle2)).symm
      · exact List.mem_of_mem_tail hdrop
  rw [← hp_eq] at hb_in_drop
  exact hw b (SimpleGraph.Walk.support_toPath_subset_support w hb_in_drop)

/-- Finset of tree nodes whose bag contains vertex `v`. -/
noncomputable def bagTopSet {I : Type*} [Fintype I]
    (td : TreeDecomposition H I) (v : V) : Finset I :=
  @Finset.filter I (fun i => v ∈ td.bag i) (fun _ => Classical.propDecidable _) Finset.univ

lemma mem_bagTopSet_iff {I : Type*} [Fintype I]
    (td : TreeDecomposition H I) (v : V) (i : I) :
    i ∈ bagTopSet td v ↔ v ∈ td.bag i := by
  unfold bagTopSet
  rw [@Finset.mem_filter I (fun j => v ∈ td.bag j) (fun _ => Classical.propDecidable _) Finset.univ i]
  exact and_iff_right (Finset.mem_univ i)

lemma bagTopSet_nonempty {I : Type*} [Fintype I]
    (td : TreeDecomposition H I) (v : V) : (bagTopSet td v).Nonempty := by
  obtain ⟨i, hi⟩ := td.cover v
  exact ⟨i, (mem_bagTopSet_iff td v i).mpr hi⟩

/-- The top node of vertex `v`: a minimum-depth node in `{i | v ∈ td.bag i}`. -/
noncomputable def bagTop {I : Type*} [Fintype I]
    (td : TreeDecomposition H I) (r : I) (v : V) : I :=
  Classical.choose (Finset.exists_min_image (bagTopSet td v) (treeDepth td.isTree r)
    (bagTopSet_nonempty td v))

lemma mem_bag_bagTop {I : Type*} [Fintype I]
    (td : TreeDecomposition H I) (r : I) (v : V) :
    v ∈ td.bag (bagTop td r v) := by
  have hspec := Classical.choose_spec
    (Finset.exists_min_image (bagTopSet td v) (treeDepth td.isTree r) (bagTopSet_nonempty td v))
  exact (mem_bagTopSet_iff td v _).mp hspec.1

lemma bagTop_depth_min {I : Type*} [Fintype I]
    (td : TreeDecomposition H I) (r : I) {v : V} {i : I} (hi : v ∈ td.bag i) :
    treeDepth td.isTree r (bagTop td r v) ≤ treeDepth td.isTree r i := by
  have hspec := Classical.choose_spec
    (Finset.exists_min_image (bagTopSet td v) (treeDepth td.isTree r) (bagTopSet_nonempty td v))
  exact hspec.2 i ((mem_bagTopSet_iff td v i).mpr hi)

/-- `bagTop td r v` is an ancestor of EVERY node `u` whose bag contains `v`. -/
theorem bagTop_isTreeAnc {I : Type*} [Fintype I] [DecidableEq I]
    (td : TreeDecomposition H I) (r : I) {v : V} {u : I} (hu : v ∈ td.bag u) :
    IsTreeAnc td.isTree r (bagTop td r v) u := by
  classical
  let a := bagTop td r v
  have ha : v ∈ td.bag a := mem_bag_bagTop td r v
  -- Common ancestors of a and u
  let CA : Finset I :=
    (treePath td.isTree r a).1.support.toFinset ∩ (treePath td.isTree r u).1.support.toFinset
  have hrCA : r ∈ CA := Finset.mem_inter.mpr
    ⟨List.mem_toFinset.mpr (isTreeAnc_root td.isTree r a),
     List.mem_toFinset.mpr (isTreeAnc_root td.isTree r u)⟩
  obtain ⟨l, hlCA, hlmax⟩ := Finset.exists_max_image CA (treeDepth td.isTree r) ⟨r, hrCA⟩
  have hla : IsTreeAnc td.isTree r l a := List.mem_toFinset.mp (Finset.mem_inter.mp hlCA).1
  have hlu : IsTreeAnc td.isTree r l u := List.mem_toFinset.mp (Finset.mem_inter.mp hlCA).2
  -- Build the simple path from a to u through l
  let p1 : td.T.Walk a l := ((treePath td.isTree r a).1.dropUntil l hla).reverse
  let p2 : td.T.Walk l u := (treePath td.isTree r u).1.dropUntil l hlu
  have hp1 : p1.IsPath := ((treePath td.isTree r a).2.dropUntil hla).reverse
  have hp2 : p2.IsPath := (treePath td.isTree r u).2.dropUntil hlu
  -- Their supports intersect ONLY at l!
  have hinter : ∀ x : I, x ∈ p1.support → x ∈ p2.support → x = l := by
    intro x hx1 hx2
    have hx1' : x ∈ ((treePath td.isTree r a).1.dropUntil l hla).support := by
      simpa [p1, SimpleGraph.Walk.support_reverse] using hx1
    have hxa : IsTreeAnc td.isTree r x a :=
      SimpleGraph.Walk.support_dropUntil_subset_support _ hla hx1'
    have hxu : IsTreeAnc td.isTree r x u :=
      SimpleGraph.Walk.support_dropUntil_subset_support _ hlu hx2
    have hxCA : x ∈ CA := Finset.mem_inter.mpr
      ⟨List.mem_toFinset.mpr hxa, List.mem_toFinset.mpr hxu⟩
    have hdx_le : treeDepth td.isTree r x ≤ treeDepth td.isTree r l := hlmax x hxCA
    -- Also l is an ancestor of x (since x ∈ dropUntil l of treePath r u)!
    have hsplit := SimpleGraph.Walk.take_spec (treePath td.isTree r u).1 hlu
    have hlx : IsTreeAnc td.isTree r l x := by
      by_contra hnot
      have hxl : IsTreeAnc td.isTree r x l := by
        rw [isTreeAnc_iff_depth_le_of_common_desc td.isTree hxu hlu]
        exact hdx_le
      -- If x ≠ l and x ∈ dropUntil l, then x is in takeUntil l, contradicting nodup of treePath r u!
      have hxl_ne : x ≠ l := fun h => hnot (h ▸ isTreeAnc_refl td.isTree r l)
      have htake_mem : x ∈ ((treePath td.isTree r u).1.takeUntil l hlu).support := by
        rwa [takeUntil_treePath_eq td.isTree hlu]
      have hnodup := (treePath td.isTree r u).2.support_nodup
      rw [← hsplit, SimpleGraph.Walk.support_append, List.nodup_append] at hnodup
      have hx_tail : x ∈ p2.support.tail := by
        cases hq : p2.support with
        | nil => exact (SimpleGraph.Walk.support_ne_nil _ hq).elim
        | cons hd tl =>
          have hhd : hd = l := by simpa [hq] using p2.head_support
          rw [hq, List.mem_cons] at hx2
          rcases hx2 with rfl | htl
          · exact (hxl_ne hhd).elim
          · simpa using htl
      exact hnodup.2.2 x htake_mem x hx_tail rfl
    exact (eq_of_isTreeAnc_of_depth_eq td.isTree hlx
      (le_antisymm (depth_le_of_isTreeAnc td.isTree hlx) hdx_le)).symm
  -- Hence p1.append p2 is a path from a to u!
  have hp_au : (p1.append p2).IsPath := by
    rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_append, List.nodup_append]
    refine ⟨hp1.support_nodup, hp2.support_nodup.tail, ?_⟩
    intro x hx1 y hy2 hxy
    subst hxy
    have hx_l : x = l := hinter x hx1 (List.mem_of_mem_tail hy2)
    subst hx_l
    -- x (= l) cannot appear in p2.support.tail since p2 starts at x and is nodup!
    have hnd := hp2.support_nodup
    cases hq : p2.support with
    | nil => exact (SimpleGraph.Walk.support_ne_nil _ hq).elim
    | cons hd tl =>
      have hhd : hd = x := by simpa [hq] using p2.head_support
      rw [hq] at hy2 hnd
      subst hhd
      exact (List.nodup_cons.mp hnd).1 hy2
  -- Unique path from a to u coincides with connected-bag path, so v ∈ td.bag l!
  obtain ⟨w, hw⟩ := td.connected v a u ha hu
  have hp_eq : w.toPath.1 = p1.append p2 :=
    (td.isTree.existsUnique_path a u).unique w.toPath.2 hp_au
  have hl_in_p : l ∈ (p1.append p2).support := by
    rw [SimpleGraph.Walk.support_append, List.mem_append]
    exact Or.inl p1.end_mem_support
  have hl_in_w : l ∈ w.support :=
    SimpleGraph.Walk.support_toPath_subset_support w (by rw [hp_eq]; exact hl_in_p)
  have hvl : v ∈ td.bag l := hw l hl_in_w
  -- By minimality of depth a = bagTop td r v, depth a ≤ depth l ≤ depth a, so l = a!
  have hda_le : treeDepth td.isTree r a ≤ treeDepth td.isTree r l := bagTop_depth_min td r hvl
  have hdl_le : treeDepth td.isTree r l ≤ treeDepth td.isTree r a := depth_le_of_isTreeAnc td.isTree hla
  have hla_eq : l = a := eq_of_isTreeAnc_of_depth_eq td.isTree hla (le_antisymm hdl_le hda_le)
  change IsTreeAnc td.isTree r a u
  rwa [← hla_eq]

/-- Later-neighbor property: if `H.Adj u w` and `depth (top w) ≤ depth (top u)`,
    then `w ∈ bag (top u)`. -/
lemma mem_bagTop_of_adj_of_depth_le {I : Type*} [Fintype I] [DecidableEq I]
    (td : TreeDecomposition H I) (r : I) {u w : V}
    (hadj : H.Adj u w) (hdep : treeDepth td.isTree r (bagTop td r w) ≤
      treeDepth td.isTree r (bagTop td r u)) :
    w ∈ td.bag (bagTop td r u) := by
  obtain ⟨z, huz, hwz⟩ := td.edge_mem hadj
  have hau : IsTreeAnc td.isTree r (bagTop td r u) z := bagTop_isTreeAnc td r huz
  have haw : IsTreeAnc td.isTree r (bagTop td r w) z := bagTop_isTreeAnc td r hwz
  have hwa : IsTreeAnc td.isTree r (bagTop td r w) (bagTop td r u) :=
    (isTreeAnc_iff_depth_le_of_common_desc td.isTree haw hau).mpr hdep
  exact mem_bag_of_isTreeAnc_between td r hwa hau (mem_bag_bagTop td r w) hwz

/-- Ordering vertices of `V` by non-increasing `treeDepth (bagTop v)`. -/
lemma exists_depth_order [Fintype V] [DecidableEq V] {I : Type*} [Fintype I] [DecidableEq I]
    (td : TreeDecomposition H I) (r : I) :
    ∃ ord : Fin (Fintype.card V) ≃ V,
      ∀ i j : Fin (Fintype.card V), i ≤ j →
        treeDepth td.isTree r (bagTop td r (ord j)) ≤
          treeDepth td.isTree r (bagTop td r (ord i)) := by
  classical
  let L : List V := (Finset.univ : Finset V).toList.mergeSort
    (fun a b => decide (treeDepth td.isTree r (bagTop td r b) ≤
      treeDepth td.isTree r (bagTop td r a)))
  have hperm : L.Perm (Finset.univ : Finset V).toList := List.mergeSort_perm _ _
  have hnodup : L.Nodup := hperm.nodup_iff.mpr (Finset.nodup_toList _)
  have hlen : L.length = Fintype.card V := by
    rw [hperm.length_eq, Finset.length_toList, Finset.card_univ]
  have hpair : L.Pairwise (fun a b =>
      treeDepth td.isTree r (bagTop td r b) ≤ treeDepth td.isTree r (bagTop td r a)) := by
    have hsorted := List.pairwise_mergeSort (l := (Finset.univ : Finset V).toList)
      (le := fun a b => decide (treeDepth td.isTree r (bagTop td r b) ≤
        treeDepth td.isTree r (bagTop td r a)))
      (by intro a b c hab hbc; simp only [decide_eq_true_eq] at hab hbc ⊢; exact le_trans hbc hab)
      (by intro a b; simp only [Bool.or_eq_true, decide_eq_true_eq]; exact le_total _ _)
    exact hsorted.imp (fun h => by simpa using h)
  let f : Fin (Fintype.card V) → V := fun i => L[i.1]'(by omega)
  have hf_inj : Function.Injective f := by
    intro i j heq
    apply Fin.ext
    exact (List.Nodup.getElem_inj_iff hnodup).mp heq
  let ord : Fin (Fintype.card V) ≃ V := Equiv.ofBijective f
    ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, Fintype.card_fin _⟩)
  refine ⟨ord, ?_⟩
  intro i j hij
  by_cases heq : i = j
  · subst heq; exact le_refl _
  · have hlt : i.1 < j.1 := lt_of_le_of_ne hij (fun h => heq (Fin.ext h))
    exact (List.pairwise_iff_getElem.mp hpair) i.1 j.1 (by omega) (by omega) hlt

end RootedTree

section PrefixSelection

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- For a minimal non-`D`-edge-colorable graph `H` of treewidth `≤ k` with `maxDegree H = D > 0`,
    we necessarily have `D < 2 * k`. -/
theorem maxDegree_lt_two_mul_treewidth {H : SimpleGraph V} [DecidableRel H.Adj] {D k : ℕ}
    (hmax_eq : maxDegree H = D) (hD_pos : 0 < D) (hmin : IsMinimalNonColorable H D)
    (htw : HasTreewidthLe H k) : D < 2 * k := by
  classical
  by_contra hge
  push Not at hge
  obtain ⟨m_t, hm_t, td, hcard⟩ := htw
  let r : Fin m_t := ⟨0, hm_t⟩
  obtain ⟨ord, hord⟩ := exists_depth_order td r
  -- There exists a vertex of degree > k (since maxDegree H = D ≥ 2k and D > 0 -> k < D)
  have hk_lt_D : k < D := by omega
  have hVne : Nonempty V := by
    by_contra hempty
    have : IsEmpty V := not_nonempty_iff.mp hempty
    have : maxDegree H = 0 := by simp [maxDegree]
    omega
  obtain ⟨vmax, hvmax⟩ := exists_vertex_degree_eq_maxDegree H
  let S : Finset (Fin (Fintype.card V)) :=
    Finset.univ.filter (fun i => k < H.degree (ord i))
  have hSne : S.Nonempty := ⟨ord.symm vmax, Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, by rw [ord.apply_symm_apply, hvmax, hmax_eq]; exact hk_lt_D⟩⟩
  let i₀ := S.min' hSne
  have hi₀_mem := Finset.min'_mem S hSne
  have hi₀_deg : k < H.degree (ord i₀) := (Finset.mem_filter.mp hi₀_mem).2
  have hi₀_min : ∀ j : Fin (Fintype.card V), j < i₀ → H.degree (ord j) ≤ k := by
    intro j hj
    by_contra hgt
    push Not at hgt
    have hjS : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hgt⟩
    exact not_lt.mpr (Finset.min'_le S j hjS) hj
  let x := ord i₀
  -- Every later neighbor of x (index ≥ i₀) lies in bag(top x) \ {x}, which has size ≤ k
  let later : Finset V := (H.neighborFinset x).filter (fun w => i₀ ≤ ord.symm w)
  have hlater_sub : later ⊆ (td.bag (bagTop td r x)).erase x := by
    intro w hw
    obtain ⟨hadj, hle⟩ := Finset.mem_filter.mp hw
    have hadj' : H.Adj x w := (H.mem_neighborFinset x w).mp hadj
    refine Finset.mem_erase.mpr ⟨hadj'.ne.symm, ?_⟩
    have hdep := hord i₀ (ord.symm w) hle
    rw [ord.apply_symm_apply] at hdep
    exact mem_bagTop_of_adj_of_depth_le td r hadj' hdep
  have hlater_card : later.card ≤ k := by
    have hx_bag : x ∈ td.bag (bagTop td r x) := mem_bag_bagTop td r x
    have h1 := Finset.card_le_card hlater_sub
    rw [Finset.card_erase_of_mem hx_bag] at h1
    have h2 := hcard (bagTop td r x)
    omega
  -- Hence x must have an earlier neighbor y (index < i₀)!
  let earlier : Finset V := (H.neighborFinset x).filter (fun w => ord.symm w < i₀)
  have hsplit : earlier.card + later.card = H.degree x := by
    have hdisj : Disjoint earlier later := by
      rw [Finset.disjoint_left]
      intro w h1 h2
      have := (Finset.mem_filter.mp h1).2
      have := (Finset.mem_filter.mp h2).2
      exact absurd (lt_of_lt_of_le ‹_› ‹_›) (lt_irrefl _)
    have hunion : earlier ∪ later = H.neighborFinset x := by
      ext w
      simp only [earlier, later, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (h | h) <;> exact h.1
      · intro hw; rcases lt_or_ge (ord.symm w) i₀ with h | h
        · exact Or.inl ⟨hw, h⟩
        · exact Or.inr ⟨hw, h⟩
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
    rfl
  change k < H.degree x at hi₀_deg
  have hearlier_ne : earlier.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨y, hy⟩ := hearlier_ne
  have hxy : H.Adj x y := (H.mem_neighborFinset x y).mp (Finset.mem_filter.mp hy).1
  have hy_deg : H.degree y ≤ k := by
    have := hi₀_min (ord.symm y) (Finset.mem_filter.mp hy).2
    rwa [ord.apply_symm_apply] at this
  -- Apply Vizing's Adjacency Lemma to edge xy!
  have hval := vizing_adjacency_lemma (le_of_eq hmax_eq) hmin hxy
  -- Every neighbor z of x with H.degree z = D > k must lie in later!
  have hdegD_sub : (H.neighborFinset x).filter (fun z => z ≠ y ∧ H.degree z = D) ⊆ later := by
    intro z hz
    obtain ⟨hnbr, _, hdegD⟩ := Finset.mem_filter.mp hz
    refine Finset.mem_filter.mpr ⟨hnbr, ?_⟩
    by_contra hlt
    push Not at hlt
    have hle := hi₀_min (ord.symm z) hlt
    rw [ord.apply_symm_apply] at hle
    omega
  have hcard_D := Finset.card_le_card hdegD_sub
  omega

/-- Main structural treewidth selection theorem:
    For any minimal non-`D`-edge-colorable graph `H` of treewidth `≤ k`, `maxDegree H = D`,
    `k < D < 2k`, and `2 ≤ m < D - k` (setting `s = (D - k) - m`), there exist an edge `xy`
    and a set `W ⊆ univ \ {x, y}` of size `m - 1` such that:
    - `u = (D + 1 - d(x)) + (D + 1 - d(y)) ≥ s + 2`;
    - every `t ∈ W` has `D - d(t) ≥ s`;
    - in EVERY coloring `c : ColSpace H D x y`, every `t ∈ W` has at least `s + 1 - c_size / s`
      reached neighbors (where `c_size = D - u`). -/
theorem exists_treewidth_edge_and_set {H : SimpleGraph V} [DecidableRel H.Adj] {D k m : ℕ}
    (hmax_eq : maxDegree H = D) (hmin : IsMinimalNonColorable H D)
    (htw : HasTreewidthLe H k) (hk_lt_D : k < D)
    (hm_ge : 2 ≤ m) (hm_lt : m < D - k) :
    ∃ (x y : V) (_ : H.Adj x y) (W : Finset V),
      x ∉ W ∧ y ∉ W ∧ W.card = m - 1 ∧
      let s := (D - k) - m
      let u := (D + 1 - H.degree x) + (D + 1 - H.degree y)
      let c_size := D - u
      s + 2 ≤ u ∧
      (∀ t ∈ W, s ≤ D - H.degree t) ∧
      (∀ t ∈ W, ∀ c : ColSpace H D x y,
        (s : ℝ) + 1 - (c_size : ℝ) / (s : ℝ) ≤ ((reachedNeighbors c t).card : ℝ)) := by
  classical
  let s : ℕ := (D - k) - m
  have hs_pos : 0 < s := by omega
  obtain ⟨m_t, hm_t, td, hcard⟩ := htw
  let r : Fin m_t := ⟨0, hm_t⟩
  obtain ⟨ord, hord⟩ := exists_depth_order td r
  let pref : ℕ → Finset V := fun i =>
    Finset.univ.filter (fun w => (ord.symm w).1 < i)
  let hasDegM : ℕ → Prop := fun i =>
    ∃ u ∈ pref i, m ≤ (H.neighborFinset u ∩ pref i).card
  have hex_full : hasDegM (Fintype.card V) := by
    have hVne : Nonempty V := by
      by_contra hempty
      have : IsEmpty V := not_nonempty_iff.mp hempty
      have : maxDegree H = 0 := by simp [maxDegree]
      omega
    obtain ⟨vmax, hvmax⟩ := exists_vertex_degree_eq_maxDegree H
    have hpref_all : pref (Fintype.card V) = Finset.univ := by
      ext w; simp [pref]
    refine ⟨vmax, by simp [hpref_all], ?_⟩
    rw [hpref_all, Finset.inter_univ]
    change m ≤ H.degree vmax
    rw [hvmax, hmax_eq]
    omega
  let i₁ : ℕ := Nat.find ⟨Fintype.card V, hex_full⟩
  have hi₁_spec : hasDegM i₁ := Nat.find_spec ⟨Fintype.card V, hex_full⟩
  have hi₁_pos : 0 < i₁ := by
    by_contra hi0
    have h0 : i₁ = 0 := by omega
    rw [h0] at hi₁_spec
    obtain ⟨u, hu, _⟩ := hi₁_spec
    simp [pref] at hu
  have hi₁_le : i₁ ≤ Fintype.card V := Nat.find_min' ⟨Fintype.card V, hex_full⟩ hex_full
  let idx : Fin (Fintype.card V) := ⟨i₁ - 1, by omega⟩
  let v : V := ord idx
  let A : Finset V := pref (i₁ - 1)
  let P : Finset V := pref i₁
  let B : Finset V := td.bag (bagTop td r v)
  have hP_eq : P = insert v A := by
    ext w
    simp only [P, A, pref, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hlt
      by_cases heq : (ord.symm w).1 = i₁ - 1
      · left
        have : ord.symm w = idx := Fin.ext heq
        simpa [v] using (ord.symm_apply_eq.mp this)
      · right; omega
    · rintro (rfl | hlt)
      · simp [v, idx]; omega
      · omega
  have hv_not_A : v ∉ A := by
    simp [A, pref, v, idx]
  have hA_max : ∀ u ∈ A, (H.neighborFinset u ∩ A).card ≤ m - 1 := by
    intro u hu
    by_contra hgt
    push Not at hgt
    have hless : hasDegM (i₁ - 1) := ⟨u, hu, by change m ≤ (H.neighborFinset u ∩ A).card; omega⟩
    exact Nat.find_min ⟨Fintype.card V, hex_full⟩ (by omega : i₁ - 1 < i₁) hless
  -- Boundary property for vertices reachable from v inside A:
  -- Prove the base and propagation steps needed here. By iteration any vertex a ∈ A reachable from v via
  -- a step v ~ a₀ and walk in A has IsTreeAnc (top v) (top a), hence all neighbors outside A lie in B!
  have hstep_anc : ∀ a ∈ A, H.Adj v a → IsTreeAnc td.isTree r (bagTop td r v) (bagTop td r a) := by
    intro a ha hva
    obtain ⟨z, hvz, haz⟩ := td.edge_mem hva
    have hv_anc : IsTreeAnc td.isTree r (bagTop td r v) z := bagTop_isTreeAnc td r hvz
    have ha_anc : IsTreeAnc td.isTree r (bagTop td r a) z := bagTop_isTreeAnc td r haz
    have ha_lt : ord.symm a ≤ idx := by
      have : (ord.symm a).1 < i₁ - 1 := (Finset.mem_filter.mp ha).2
      exact le_of_lt (by simpa [Fin.lt_def, idx] using this)
    have hdep := hord (ord.symm a) idx ha_lt
    rw [ord.apply_symm_apply] at hdep
    exact (isTreeAnc_iff_depth_le_of_common_desc td.isTree hv_anc ha_anc).mpr hdep
  have hprop_anc : ∀ {a b : V}, a ∈ A → b ∈ A → H.Adj a b →
      IsTreeAnc td.isTree r (bagTop td r v) (bagTop td r a) →
      IsTreeAnc td.isTree r (bagTop td r v) (bagTop td r b) := by
    intro a b ha hb hab hva
    obtain ⟨z, haz, hbz⟩ := td.edge_mem hab
    have ha_anc : IsTreeAnc td.isTree r (bagTop td r a) z := bagTop_isTreeAnc td r haz
    have hb_anc : IsTreeAnc td.isTree r (bagTop td r b) z := bagTop_isTreeAnc td r hbz
    have hv_z : IsTreeAnc td.isTree r (bagTop td r v) z := isTreeAnc_trans td.isTree hva ha_anc
    have hb_lt : ord.symm b ≤ idx := by
      have : (ord.symm b).1 < i₁ - 1 := (Finset.mem_filter.mp hb).2
      exact le_of_lt (by simpa [Fin.lt_def, idx] using this)
    have hdep := hord (ord.symm b) idx hb_lt
    rw [ord.apply_symm_apply] at hdep
    exact (isTreeAnc_iff_depth_le_of_common_desc td.isTree hv_z hb_anc).mpr hdep
  have hbdry_of_anc : ∀ {a c : V}, IsTreeAnc td.isTree r (bagTop td r v) (bagTop td r a) →
      c ∉ A → H.Adj a c → c ∈ B := by
    intro a c hva hcA hac
    obtain ⟨z, haz, hcz⟩ := td.edge_mem hac
    have ha_anc : IsTreeAnc td.isTree r (bagTop td r a) z := bagTop_isTreeAnc td r haz
    have hc_anc : IsTreeAnc td.isTree r (bagTop td r c) z := bagTop_isTreeAnc td r hcz
    have hv_z : IsTreeAnc td.isTree r (bagTop td r v) z := isTreeAnc_trans td.isTree hva ha_anc
    have hc_ge : idx ≤ ord.symm c := by
      have hnotlt : ¬ (ord.symm c).1 < i₁ - 1 := by
        simpa [A, pref] using hcA
      simpa [Fin.le_iff_val_le_val, idx] using (Nat.le_of_not_lt hnotlt)
    have hdep := hord idx (ord.symm c) hc_ge
    rw [ord.apply_symm_apply] at hdep
    have hcv : IsTreeAnc td.isTree r (bagTop td r c) (bagTop td r v) :=
      (isTreeAnc_iff_depth_le_of_common_desc td.isTree hc_anc hv_z).mpr hdep
    exact mem_bag_of_isTreeAnc_between td r hcv hv_z (mem_bag_bagTop td r c) hcz
  -- Degree & outside-B bound for any a ∈ A with IsTreeAnc (top v) (top a)
  have hbound_anc : ∀ a ∈ A, IsTreeAnc td.isTree r (bagTop td r v) (bagTop td r a) →
      (H.neighborFinset a \ B).card ≤ m - 1 ∧ H.degree a ≤ k + m := by
    intro a ha hva
    have hsub : H.neighborFinset a \ B ⊆ H.neighborFinset a ∩ A := by
      intro c hc
      obtain ⟨hnbr, hcB⟩ := Finset.mem_sdiff.mp hc
      refine Finset.mem_inter.mpr ⟨hnbr, ?_⟩
      by_contra hcA
      exact hcB (hbdry_of_anc hva hcA ((H.mem_neighborFinset a c).mp hnbr))
    have hout : (H.neighborFinset a \ B).card ≤ m - 1 :=
      le_trans (Finset.card_le_card hsub) (hA_max a ha)
    have hdeg : H.degree a ≤ k + m := by
      have hsplit := Finset.card_sdiff_add_card_inter (H.neighborFinset a) B
      have hinter : (H.neighborFinset a ∩ B).card ≤ B.card :=
        Finset.card_le_card Finset.inter_subset_right
      have hBcard : B.card ≤ k + 1 := hcard (bagTop td r v)
      change (H.neighborFinset a \ B).card + (H.neighborFinset a ∩ B).card = H.degree a at hsplit
      omega
    exact ⟨hout, hdeg⟩
  -- Later-neighbor bound for v itself: H.neighborFinset v \ B ⊆ H.neighborFinset v ∩ A
  have hv_out_sub : H.neighborFinset v \ B ⊆ H.neighborFinset v ∩ A := by
    intro c hc
    obtain ⟨hnbr, hcB⟩ := Finset.mem_sdiff.mp hc
    refine Finset.mem_inter.mpr ⟨hnbr, ?_⟩
    by_contra hcA
    exact hcB (hbdry_of_anc (isTreeAnc_refl td.isTree r _) hcA ((H.mem_neighborFinset v c).mp hnbr))
  -- Choose center x and neighbor set L of size m satisfying (5)!
  have hex_xL : ∃ (x : V) (L : Finset V),
      L ⊆ H.neighborFinset x ∧ L.card = m ∧
      (∀ t ∈ L, (H.neighborFinset t \ B).card ≤ m - 1 ∧ H.degree t ≤ k + m) ∧
      (∀ z ∈ H.neighborFinset x \ B, H.degree z ≤ k + m) := by
    by_cases hv_big : m ≤ (H.neighborFinset v ∩ A).card
    · -- Case 1: x = v, L any m-subset of H.neighborFinset v ∩ A
      obtain ⟨L, hLsub, hLcard⟩ := Finset.exists_subset_card_eq hv_big
      refine ⟨v, L, Subset.trans hLsub Finset.inter_subset_left, hLcard, ?_, ?_⟩
      · intro t ht
        have ht_in := hLsub ht
        obtain ⟨hnbr, htA⟩ := Finset.mem_inter.mp ht_in
        exact hbound_anc t htA (hstep_anc t htA ((H.mem_neighborFinset v t).mp hnbr))
      · intro z hz
        have hz_in := hv_out_sub hz
        obtain ⟨hnbr, hzA⟩ := Finset.mem_inter.mp hz_in
        exact (hbound_anc z hzA (hstep_anc z hzA ((H.mem_neighborFinset v z).mp hnbr))).2
    · -- Case 2: some x ∈ A has (H.neighborFinset x ∩ P).card ≥ m
      push Not at hv_big
      obtain ⟨x, hxP, hxdeg⟩ := hi₁_spec
      change x ∈ P at hxP
      change m ≤ (H.neighborFinset x ∩ P).card at hxdeg
      have hxA : x ∈ A := by
        rw [hP_eq, Finset.mem_insert] at hxP
        rcases hxP with hxv_eq | hxA
        · -- Impossible since H.neighborFinset v ∩ P = H.neighborFinset v ∩ A (loopless)
          rw [hxv_eq] at hxdeg
          have heq : H.neighborFinset v ∩ P = H.neighborFinset v ∩ A := by
            ext w
            simp only [Finset.mem_inter, hP_eq, Finset.mem_insert, SimpleGraph.mem_neighborFinset]
            constructor
            · rintro ⟨hadj, hvw | hA⟩
              · rw [hvw] at hadj; exact (hadj.ne rfl).elim
              · exact ⟨hadj, hA⟩
            · rintro ⟨hadj, hA⟩
              exact ⟨hadj, Or.inr hA⟩
          rw [heq] at hxdeg
          omega
        · exact hxA
      have hx_prev := hA_max x hxA
      have hxv : H.Adj x v := by
        by_contra hnot
        have heq : H.neighborFinset x ∩ P = H.neighborFinset x ∩ A := by
          ext w
          simp only [Finset.mem_inter, hP_eq, Finset.mem_insert, SimpleGraph.mem_neighborFinset]
          constructor
          · rintro ⟨hadj, rfl | hA⟩
            · exact (hnot hadj).elim
            · exact ⟨hadj, hA⟩
          · rintro ⟨hadj, hA⟩
            exact ⟨hadj, Or.inr hA⟩
        rw [heq] at hxdeg
        omega
      have hx_anc : IsTreeAnc td.isTree r (bagTop td r v) (bagTop td r x) :=
        hstep_anc x hxA hxv.symm
      have hLcard : (H.neighborFinset x ∩ P).card = m := by
        have hsub : H.neighborFinset x ∩ P ⊆ insert v (H.neighborFinset x ∩ A) := by
          intro w hw
          obtain ⟨hnbr, hwP⟩ := Finset.mem_inter.mp hw
          rw [hP_eq, Finset.mem_insert] at hwP
          rcases hwP with rfl | hwA
          · exact Finset.mem_insert_self v _
          · exact Finset.mem_insert_of_mem (Finset.mem_inter.mpr ⟨hnbr, hwA⟩)
        have hle := le_trans (Finset.card_le_card hsub) (Finset.card_insert_le _ _)
        omega
      refine ⟨x, H.neighborFinset x ∩ P, Finset.inter_subset_left, hLcard, ?_, ?_⟩
      · intro t ht
        obtain ⟨hnbr, htP⟩ := Finset.mem_inter.mp ht
        rw [hP_eq, Finset.mem_insert] at htP
        rcases htP with rfl | htA
        · -- t = v!
          have hout : (H.neighborFinset v \ B).card ≤ m - 1 := by
            have := Finset.card_le_card hv_out_sub
            omega
          have hdeg : H.degree v ≤ k + m := by
            have hsplit := Finset.card_sdiff_add_card_inter (H.neighborFinset v) B
            have hinter : (H.neighborFinset v ∩ B).card ≤ B.card :=
              Finset.card_le_card Finset.inter_subset_right
            have hBcard : B.card ≤ k + 1 := hcard (bagTop td r v)
            change (H.neighborFinset v \ B).card + (H.neighborFinset v ∩ B).card = H.degree v at hsplit
            omega
          exact ⟨hout, hdeg⟩
        · exact hbound_anc t htA (hprop_anc hxA htA ((H.mem_neighborFinset x t).mp hnbr) hx_anc)
      · intro z hz
        obtain ⟨hnbr, hzB⟩ := Finset.mem_sdiff.mp hz
        have hxz : H.Adj x z := (H.mem_neighborFinset x z).mp hnbr
        have hzA : z ∈ A := by
          by_contra hznotA
          exact hzB (hbdry_of_anc hx_anc hznotA hxz)
        exact (hbound_anc z hzA (hprop_anc hxA hzA hxz hx_anc)).2
  obtain ⟨x, L, hLsub, hLcard, hLprop, hzprop⟩ := hex_xL
  have hLne : L.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨y, hyL, hymin⟩ := Finset.exists_min_image L (fun w => H.degree w) hLne
  have hxy : H.Adj x y := (H.mem_neighborFinset x y).mp (hLsub hyL)
  let W : Finset V := L.erase y
  have hWx : x ∉ W := by
    intro hxW
    have hxL := Finset.mem_of_mem_erase hxW
    exact ((H.mem_neighborFinset x x).mp (hLsub hxL)).ne rfl
  have hWy : y ∉ W := Finset.notMem_erase y L
  have hWcard : W.card = m - 1 := by rw [Finset.card_erase_of_mem hyL, hLcard]
  have hdeg_y : H.degree y ≤ k + m := (hLprop y hyL).2
  have hdeg_x : H.degree x ≤ D := (maxDegree_le_iff H).mp (le_of_eq hmax_eq) x
  have hu_ge : s + 2 ≤ (D + 1 - H.degree x) + (D + 1 - H.degree y) := by omega
  refine ⟨x, y, hxy, W, hWx, hWy, hWcard, hu_ge, ?_, ?_⟩
  · intro t ht
    have hdeg_t := (hLprop t (Finset.mem_of_mem_erase ht)).2
    omega
  · -- Prove (6): in every coloring c, every t ∈ W has ≥ s + 1 - c_size / s reached neighbors!
    intro t ht c
    have htL : t ∈ L := Finset.mem_of_mem_erase ht
    have hyt_deg : H.degree y ≤ H.degree t := hymin t htL
    have ht_out : (H.neighborFinset t \ B).card ≤ m - 1 := (hLprop t htL).1
    let u := (D + 1 - H.degree x) + (D + 1 - H.degree y)
    let c_size := D - u
    -- Set of all reached vertices from x in coloring c
    let R_c : Finset V := (H.neighborFinset x).filter
      (fun z => ∃ γ ∈ c.toPartial.missing y, c.toPartial.val s(x, z) = some γ)
    -- |R_c| = |M(y)| = D - H.degree y + 1
    have hRc_card : R_c.card = D - H.degree y + 1 := by
      have hdisj_xy := c.toPartial.disjoint_missing_endpoints hmin.1 hxy c.isTotalOn
      have hex_z : ∀ γ ∈ c.toPartial.missing y, ∃ z ∈ R_c, c.toPartial.val s(x, z) = some γ := by
        intro γ hγy
        have hγx : γ ∉ c.toPartial.missing x := fun h => Finset.disjoint_left.mp hdisj_xy h hγy
        rw [PartialColoring.mem_missing_iff] at hγx; push Not at hγx
        obtain ⟨z, hxz⟩ := hγx
        have hadj : H.Adj x z := c.toPartial.only_edges (by simp [hxz])
        exact ⟨z, Finset.mem_filter.mpr ⟨(H.mem_neighborFinset x z).mpr hadj, γ, hγy, hxz⟩, hxz⟩
      have hbij : R_c.card = (c.toPartial.missing y).card := by
        refine (Finset.card_bij
          (fun γ (hγ : γ ∈ c.toPartial.missing y) => Classical.choose (hex_z γ hγ))
          (fun γ hγ => (Classical.choose_spec (hex_z γ hγ)).1)
          ?_ ?_).symm
        · intro γ₁ h1 γ₂ h2 heq
          have hv1 := (Classical.choose_spec (hex_z γ₁ h1)).2
          have hv2 := (Classical.choose_spec (hex_z γ₂ h2)).2
          rw [heq] at hv1
          exact Option.some.inj (hv1.symm.trans hv2)
        · intro z hz
          obtain ⟨γ, hγy, hxz⟩ := (Finset.mem_filter.mp hz).2
          refine ⟨γ, hγy, ?_⟩
          have hv := (Classical.choose_spec (hex_z γ hγy)).2
          exact c.toPartial.proper hv hxz
      rw [hbij]
      have hy_card := c.toPartial.card_missing_of_uncolored hxy.symm
        (by rw [Sym2.eq_swap]; exact c.isTotalOn)
        (by rw [Sym2.eq_swap]; exact c.val_none)
      have hdy_pos : 1 ≤ H.degree y :=
        Finset.one_le_card.mpr ⟨x, (H.mem_neighborFinset y x).mpr hxy.symm⟩
      omega
    -- Bound |R_c \ B|: every z ∈ R_c \ B has H.degree z ≤ k + m = D - s, hence |M(z)| ≥ s,
    -- and their missing sets are pairwise disjoint subsets of colC c!
    have hRc_out : s * (R_c \ B).card ≤ c_size := by
      have hmf := multifan_missing_pairwise_disjoint (le_of_eq hmax_eq) hmin hxy
        c.toPartial c.isTotalOn c.val_none
      have hdisj_out : ((R_c \ B : Finset V) : Set V).PairwiseDisjoint
          (fun z => c.toPartial.missing z) := by
        intro z₁ hz₁ z₂ hz₂ hne
        obtain ⟨γ₁, hγ1y, hxz1⟩ := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hz₁).1).2
        obtain ⟨γ₂, hγ2y, hxz2⟩ := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hz₂).1).2
        exact hmf.2.2 z₁ z₂ γ₁ γ₂ hne hxz1 hγ1y hxz2 hγ2y
      have hbiUnion_sub : (R_c \ B).biUnion (fun z => c.toPartial.missing z) ⊆ colC c := by
        intro δ hδ
        obtain ⟨z, hz, hδz⟩ := Finset.mem_biUnion.mp hδ
        obtain ⟨γ, hγy, hxz⟩ := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hz).1).2
        have hd := hmf.2.1 z γ hxz hγy
        refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ δ, ?_⟩
        intro hδU
        rcases Finset.mem_union.mp hδU with hδx | hδy
        · exact Finset.disjoint_left.mp hd.1 hδx hδz
        · exact Finset.disjoint_left.mp hd.2 hδy hδz
      calc s * (R_c \ B).card
          = ∑ _z ∈ R_c \ B, s := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ z ∈ R_c \ B, (c.toPartial.missing z).card := by
            apply Finset.sum_le_sum
            intro z hz
            obtain ⟨hzR, hzB⟩ := Finset.mem_sdiff.mp hz
            obtain ⟨hnbr, γ, _, hxz⟩ := Finset.mem_filter.mp hzR
            have hzx : z ≠ x := ((H.mem_neighborFinset x z).mp hnbr).ne.symm
            have hzy : z ≠ y := by intro rfl; rw [c.val_none] at hxz; cases hxz
            have hcard_z := c.toPartial.card_missing_of_other c.isTotalOn hzx hzy
            have hdeg_z := hzprop z (Finset.mem_sdiff.mpr ⟨hnbr, hzB⟩)
            omega
        _ = ((R_c \ B).biUnion (fun z => c.toPartial.missing z)).card :=
            (Finset.card_biUnion (fun z₁ h1 z₂ h2 hne =>
              hdisj_out (Finset.mem_coe.mpr h1) (Finset.mem_coe.mpr h2) hne)).symm
        _ ≤ (colC c).card := Finset.card_le_card hbiUnion_sub
        _ = c_size := card_colC (le_of_eq hmax_eq) hmin hxy c
    -- Intersect (R_c ∩ B) with (H.neighborFinset t ∩ B) inside B!
    have hinter_sub : (R_c ∩ B) ∩ (H.neighborFinset t ∩ B) ⊆ reachedNeighbors c t := by
      intro z hz
      obtain ⟨hzRB, hztB⟩ := Finset.mem_inter.mp hz
      have hzR := (Finset.mem_inter.mp hzRB).1
      have hzt := (Finset.mem_inter.mp hztB).1
      exact Finset.mem_filter.mpr ⟨hzt, (Finset.mem_filter.mp hzR).2⟩
    have hcard_inter : (R_c ∩ B).card + (H.neighborFinset t ∩ B).card ≤
        B.card + (reachedNeighbors c t).card := by
      have hunion_sub : (R_c ∩ B) ∪ (H.neighborFinset t ∩ B) ⊆ B :=
        Finset.union_subset Finset.inter_subset_right Finset.inter_subset_right
      have h1 := Finset.card_union_add_card_inter (R_c ∩ B) (H.neighborFinset t ∩ B)
      have h2 := Finset.card_le_card hunion_sub
      have h3 := Finset.card_le_card hinter_sub
      omega
    have hR_split := Finset.card_sdiff_add_card_inter R_c B
    have ht_split := Finset.card_sdiff_add_card_inter (H.neighborFinset t) B
    have hB_le : B.card ≤ k + 1 := hcard (bagTop td r v)
    change (H.neighborFinset t \ B).card + (H.neighborFinset t ∩ B).card = H.degree t at ht_split
    have hs_pos_r : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs_pos
    have hRc_out_r : ((R_c \ B).card : ℝ) ≤ (c_size : ℝ) / (s : ℝ) := by
      rw [le_div_iff₀ hs_pos_r]
      have : (s : ℝ) * ((R_c \ B).card : ℝ) ≤ (c_size : ℝ) := by exact_mod_cast hRc_out
      linarith
    have hcomb_nat :
        (R_c.card : ℝ) - ((R_c \ B).card : ℝ) +
          ((H.degree t : ℝ) - ((H.neighborFinset t \ B).card : ℝ)) ≤
        (B.card : ℝ) + ((reachedNeighbors c t).card : ℝ) := by
      have h1 : ((R_c \ B).card : ℝ) + ((R_c ∩ B).card : ℝ) = (R_c.card : ℝ) := by
        exact_mod_cast hR_split
      have h2 : ((H.neighborFinset t \ B).card : ℝ) + ((H.neighborFinset t ∩ B).card : ℝ) =
          (H.degree t : ℝ) := by exact_mod_cast ht_split
      have h3 : ((R_c ∩ B).card : ℝ) + ((H.neighborFinset t ∩ B).card : ℝ) ≤
          (B.card : ℝ) + ((reachedNeighbors c t).card : ℝ) := by exact_mod_cast hcard_inter
      linarith
    have hRc_r : (R_c.card : ℝ) = (D : ℝ) - (H.degree y : ℝ) + 1 := by
      have hdy_le : H.degree y ≤ D := (maxDegree_le_iff H).mp (le_of_eq hmax_eq) y
      have h1 : ((D - H.degree y : ℕ) : ℝ) = (D : ℝ) - (H.degree y : ℝ) := Nat.cast_sub hdy_le
      have h2 : (R_c.card : ℝ) = ((D - H.degree y : ℕ) : ℝ) + 1 := by exact_mod_cast hRc_card
      linarith
    have hyt_r : (H.degree y : ℝ) ≤ (H.degree t : ℝ) := by exact_mod_cast hyt_deg
    have ht_out_r : ((H.neighborFinset t \ B).card : ℝ) ≤ (m : ℝ) - 1 := by
      have h1 : (((m - 1 : ℕ) : ℝ)) = (m : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
      have h2 : ((H.neighborFinset t \ B).card : ℝ) ≤ ((m - 1 : ℕ) : ℝ) := by exact_mod_cast ht_out
      linarith
    have hB_r : (B.card : ℝ) ≤ (k : ℝ) + 1 := by exact_mod_cast hB_le
    have hs_r : (s : ℝ) = (D : ℝ) - (k : ℝ) - (m : ℝ) := by
      have h1 : k + m + s = D := by omega
      have h2 : (k : ℝ) + (m : ℝ) + (s : ℝ) = (D : ℝ) := by exact_mod_cast h1
      linarith
    linarith

end PrefixSelection

end TreewidthEdgeColoring
