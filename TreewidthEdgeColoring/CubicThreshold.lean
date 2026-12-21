/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

/-!
# Cubic Threshold Inequalities and Explicit Asymptotic Bounds

Proves:
- `cubic_threshold_strict`: the degree-5 strict inequality (Lemma 8 of the companion manuscript)
  for all `h > 3`, `b ∈ [0, 1]`, proved purely algebraically via exact concavity in `b` without
  logarithms or calculus.
- `degree_condition_iff_rpow`: equivalence `4(D - k)^3 ≥ 27 D^2 ↔ D - k ≥ 3(D/2)^{2/3}` for all `D, k : ℕ`.
- `sufficient_excess_explicit`: explicit two-sided natural-number implications for `D, k : ℕ`:
  `D ≥ k + 3(k/2)^{2/3} + 3(k/2)^{1/3} + 7 → 4(D - k)^3 ≥ 27 D^2` and
  `4(D - k)^3 ≥ 27 D^2 → D ≥ k + 3(k/2)^{2/3}`.
- `averaging_cubic_contradiction`: combining the averaging inequality `(4)` with the cubic degree
  hypothesis `4(D - k)^3 ≥ 27 D^2` and `D < 2k` yields a contradiction.
-/

@[expose] public section

namespace TreewidthEdgeColoring

/-- The strict cubic threshold inequality (Lemma 8 of the companion manuscript): for every real
    `h > 3` and `b ∈ [0, 1]`,
    `(2h³ - 2h² + h)(2h³ - 2h² - 1) < (h² + b - 1)(2h² - b + 1 - h)(2h² - b - 2h)`. -/
theorem cubic_threshold_strict (h b : ℝ) (hh : 3 < h) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    (2 * h ^ 3 - 2 * h ^ 2 + h) * (2 * h ^ 3 - 2 * h ^ 2 - 1) <
      (h ^ 2 + b - 1) * (2 * h ^ 2 - b + 1 - h) * (2 * h ^ 2 - b - 2 * h) := by
  let w : ℝ := h - 3
  have hw : 0 < w := by linarith
  have hh_eq : h = w + 3 := by ring
  let lhs : ℝ → ℝ := fun x =>
    (h ^ 2 + x - 1) * (2 * h ^ 2 - x + 1 - h) * (2 * h ^ 2 - x - 2 * h)
  let rhs : ℝ := (2 * h ^ 3 - 2 * h ^ 2 + h) * (2 * h ^ 3 - 2 * h ^ 2 - 1)
  have h0 : 0 < lhs 0 - rhs := by
    have hpoly : lhs 0 - rhs =
        2 * w ^ 5 + 24 * w ^ 4 + 116 * w ^ 3 + 282 * w ^ 2 + 345 * w + 171 := by
      dsimp [lhs, rhs]
      rw [hh_eq]
      ring
    rw [hpoly]
    positivity
  have h1 : 0 < lhs 1 - rhs := by
    have hpoly : lhs 1 - rhs =
        2 * w ^ 5 + 24 * w ^ 4 + 113 * w ^ 3 + 259 * w ^ 2 + 286 * w + 120 := by
      dsimp [lhs, rhs]
      rw [hh_eq]
      ring
    rw [hpoly]
    positivity
  have hconc : lhs b - ((1 - b) * lhs 0 + b * lhs 1) =
      b * (1 - b) * (3 * h ^ 2 - 3 * h + 1 - b) := by
    dsimp [lhs]
    ring
  have hquad : 0 ≤ 3 * h ^ 2 - 3 * h + 1 - b := by
    nlinarith
  have hnonneg : 0 ≤ lhs b - ((1 - b) * lhs 0 + b * lhs 1) := by
    rw [hconc]
    exact mul_nonneg (mul_nonneg hb0 (by linarith)) hquad
  have hconv : 0 < (1 - b) * (lhs 0 - rhs) + b * (lhs 1 - rhs) := by
    by_cases hb : b = 0
    · subst hb
      simpa using h0
    · have hb_pos : 0 < b := lt_of_le_of_ne hb0 (Ne.symm hb)
      have hterm1 : 0 ≤ (1 - b) * (lhs 0 - rhs) := mul_nonneg (by linarith) h0.le
      have hterm2 : 0 < b * (lhs 1 - rhs) := mul_pos hb_pos h1
      linarith
  have hdiff : (1 - b) * (lhs 0 - rhs) + b * (lhs 1 - rhs) ≤ lhs b - rhs := by
    linarith
  linarith

/-- Exact equivalence between the integer cubic condition `4(D - k)³ ≥ 27 D²` and the real
    fractional-power condition `D - k ≥ 3 (D / 2)^{2/3}` for all `D, k : ℕ`. -/
theorem degree_condition_iff_rpow (D k : ℕ) :
    27 * (D : ℤ) ^ 2 ≤ 4 * ((D : ℤ) - (k : ℤ)) ^ 3 ↔
      3 * ((D : ℝ) / 2) ^ ((2 : ℝ) / 3) ≤ (D : ℝ) - (k : ℝ) := by
  have hD0 : (0 : ℝ) ≤ (D : ℝ) / 2 := by positivity
  have hcube : (3 * ((D : ℝ) / 2) ^ ((2 : ℝ) / 3)) ^ 3 = 27 * ((D : ℝ) ^ 2 / 4) := by
    have hrpow : (((D : ℝ) / 2) ^ ((2 : ℝ) / 3)) ^ (3 : ℕ) = ((D : ℝ) / 2) ^ (2 : ℕ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hD0]
      norm_num
    calc (3 * ((D : ℝ) / 2) ^ ((2 : ℝ) / 3)) ^ 3
        = 27 * (((D : ℝ) / 2) ^ ((2 : ℝ) / 3)) ^ (3 : ℕ) := by ring
      _ = 27 * ((D : ℝ) / 2) ^ (2 : ℕ) := by rw [hrpow]
      _ = 27 * ((D : ℝ) ^ 2 / 4) := by ring
  have hIntReal :
      27 * (D : ℤ) ^ 2 ≤ 4 * ((D : ℤ) - (k : ℤ)) ^ 3 ↔
        27 * (D : ℝ) ^ 2 ≤ 4 * ((D : ℝ) - (k : ℝ)) ^ 3 := by
    constructor
    · intro h
      exact_mod_cast h
    · intro h
      exact_mod_cast h
  rw [hIntReal]
  constructor
  · intro h
    have hnonneg : 0 ≤ (D : ℝ) - (k : ℝ) := by
      by_contra hlt
      push Not at hlt
      have hneg : ((D : ℝ) - (k : ℝ)) ^ 3 < 0 := Odd.pow_neg (by decide) hlt
      have hsq : 0 ≤ 27 * (D : ℝ) ^ 2 := by positivity
      linarith
    have hpow : (3 * ((D : ℝ) / 2) ^ ((2 : ℝ) / 3)) ^ 3 ≤ ((D : ℝ) - (k : ℝ)) ^ 3 := by
      rw [hcube]
      linarith
    have h3 : (0 : ℝ) ≤ 3 * ((D : ℝ) / 2) ^ ((2 : ℝ) / 3) := by positivity
    by_contra hlt
    push Not at hlt
    have hstrict : ((D : ℝ) - (k : ℝ)) ^ 3 < (3 * ((D : ℝ) / 2) ^ ((2 : ℝ) / 3)) ^ 3 :=
      pow_lt_pow_left₀ hlt hnonneg (by decide)
    linarith
  · intro h
    have h3 : (0 : ℝ) ≤ 3 * ((D : ℝ) / 2) ^ ((2 : ℝ) / 3) := by positivity
    have hpow : (3 * ((D : ℝ) / 2) ^ ((2 : ℝ) / 3)) ^ 3 ≤ ((D : ℝ) - (k : ℝ)) ^ 3 :=
      pow_le_pow_left₀ h3 h 3
    rw [hcube] at hpow
    linarith

/-- Explicit two-sided threshold characterization for `4(D - k)³ ≥ 27 D²`:
    - Suffices: `D ≥ k + 3(k/2)^{2/3} + 3(k/2)^{1/3} + 7`.
    - Necessary: `D ≥ k + 3(k/2)^{2/3}`. -/
theorem sufficient_excess_explicit (D k : ℕ) :
    ((k : ℝ) + 3 * ((k : ℝ) / 2) ^ ((2 : ℝ) / 3) + 3 * ((k : ℝ) / 2) ^ ((1 : ℝ) / 3) + 7 ≤ (D : ℝ) →
      27 * (D : ℤ) ^ 2 ≤ 4 * ((D : ℤ) - (k : ℤ)) ^ 3) ∧
    (27 * (D : ℤ) ^ 2 ≤ 4 * ((D : ℤ) - (k : ℤ)) ^ 3 →
      (k : ℝ) + 3 * ((k : ℝ) / 2) ^ ((2 : ℝ) / 3) ≤ (D : ℝ)) := by
  have hk0 : (0 : ℝ) ≤ (k : ℝ) / 2 := by positivity
  let u : ℝ := ((k : ℝ) / 2) ^ ((1 : ℝ) / 3)
  have hu0 : 0 ≤ u := by positivity
  have hu3 : u ^ 3 = (k : ℝ) / 2 := by
    dsimp [u]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hk0]
    norm_num
  have hu2 : u ^ 2 = ((k : ℝ) / 2) ^ ((2 : ℝ) / 3) := by
    dsimp [u]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hk0]
    norm_num
  have hk_eq : (k : ℝ) = 2 * u ^ 3 := by linarith
  constructor
  · intro hD
    have hq_ge : 3 * u ^ 2 + 3 * u + 7 ≤ (D : ℝ) - (k : ℝ) := by
      rw [hu2]
      dsimp [u] at *
      linarith
    set q : ℝ := (D : ℝ) - (k : ℝ)
    set r : ℝ := q - (3 * u ^ 2 + 3 * u + 7)
    have hr0 : 0 ≤ r := by linarith
    have hq_eq : q = 3 * u ^ 2 + 3 * u + 7 + r := by ring
    have hD_eq : (D : ℝ) = 2 * u ^ 3 + 3 * u ^ 2 + 3 * u + 7 + r := by
      have : (D : ℝ) = (k : ℝ) + q := by ring
      rw [this, hk_eq, hq_eq]
      ring
    have hreal : 27 * (D : ℝ) ^ 2 ≤ 4 * ((D : ℝ) - (k : ℝ)) ^ 3 := by
      have hdiff : 4 * q ^ 3 - 27 * (D : ℝ) ^ 2 =
          4 * r ^ 3 + (36 * u ^ 2 + 36 * u + 57) * r ^ 2 +
          (108 * u ^ 4 + 108 * u ^ 3 + 450 * u ^ 2 + 342 * u + 210) * r +
          (513 * u ^ 4 + 378 * u ^ 3 + 1143 * u ^ 2 + 630 * u + 49) := by
        rw [hq_eq, hD_eq]
        ring
      have hpos : 0 ≤ 4 * q ^ 3 - 27 * (D : ℝ) ^ 2 := by
        rw [hdiff]
        positivity
      have : q = (D : ℝ) - (k : ℝ) := rfl
      linarith
    exact_mod_cast hreal
  · intro h
    rw [degree_condition_iff_rpow] at h
    have hle : (k : ℝ) ≤ (D : ℝ) := by
      have h3 : (0 : ℝ) ≤ 3 * ((D : ℝ) / 2) ^ ((2 : ℝ) / 3) := by positivity
      linarith
    have hmono : ((k : ℝ) / 2) ^ ((2 : ℝ) / 3) ≤ ((D : ℝ) / 2) ^ ((2 : ℝ) / 3) :=
      Real.rpow_le_rpow hk0 (by linarith) (by positivity)
    linarith

/-- Core numerical contradiction from inequality `(4)` when `4 q³ ≥ 27 D²`, `0 < q < k`,
    `D = k + q`, `m = (q + 2) / 3`, and `s = q - m`. -/
theorem averaging_cubic_contradiction {D k u c_size : ℕ}
    (hk_lt_D : k < D) (hD_lt_2k : D < 2 * k)
    (hdeg : 27 * (D : ℤ) ^ 2 ≤ 4 * ((D : ℤ) - (k : ℤ)) ^ 3)
    (hu_ge : (D - k) - ((D - k) + 2) / 3 + 2 ≤ u)
    (huc : u + c_size = D)
    (havg : ∀ J : ℝ, 0 ≤ J → 2 * J ≤ (D : ℝ) →
      J ≤ (((D - k) - ((D - k) + 2) / 3 : ℕ) : ℝ) + 1 -
        (c_size : ℝ) / (((D - k) - ((D - k) + 2) / 3 : ℕ) : ℝ) →
      ((((D - k) + 2) / 3 - 1 : ℕ) : ℝ) * J *
          ((u : ℝ) * (((D - k) - ((D - k) + 2) / 3 : ℕ) : ℝ) - 2 * (D : ℝ)) ≤
        ((D : ℝ) - J) * (u : ℝ) * (c_size : ℝ)) :
    False := by
  set q : ℕ := D - k
  set m : ℕ := (q + 2) / 3
  set s : ℕ := q - m
  have hq_pos : 0 < q := by omega
  have hD_eq : D = k + q := by omega
  have hD_gt_2q : 2 * q < D := by omega
  have hq_cubed : 27 * (D : ℝ) ^ 2 ≤ 4 * (q : ℝ) ^ 3 := by
    have h1 : (27 * (D : ℤ) ^ 2 : ℝ) ≤ (4 * ((D : ℤ) - (k : ℤ)) ^ 3 : ℝ) := by exact_mod_cast hdeg
    push_cast at h1
    have hkq : (k : ℝ) + (q : ℝ) = (D : ℝ) := by exact_mod_cast hD_eq.symm
    have hq_cast : (D : ℝ) - (k : ℝ) = (q : ℝ) := by linarith
    rwa [hq_cast] at h1
  have hq_ge_28 : 28 ≤ q := by
    have h1 : 27 * (2 * (q : ℝ)) ^ 2 < 27 * (D : ℝ) ^ 2 := by
      have hlt : (2 * q : ℝ) < (D : ℝ) := by exact_mod_cast hD_gt_2q
      have hpos : (0 : ℝ) ≤ 2 * (q : ℝ) := by positivity
      nlinarith
    have h2 : 108 * (q : ℝ) ^ 2 < 4 * (q : ℝ) ^ 3 := by linarith
    have hq_r : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq_pos
    have h3 : (27 : ℝ) < (q : ℝ) := by nlinarith
    have h4 : 27 < q := by exact_mod_cast h3
    omega
  have hm_ge : 2 ≤ m := by omega
  have hm_lt : m < q := by omega
  have hs_pos : 0 < s := by omega
  let h : ℝ := Real.sqrt ((q : ℝ) / 3)
  have hh_sq : h ^ 2 = (q : ℝ) / 3 := Real.sq_sqrt (by positivity)
  have hh_gt_3 : 3 < h := by
    have h9 : (9 : ℝ) < (q : ℝ) / 3 := by
      have : (28 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq_ge_28
      linarith
    have h9' : (3 : ℝ) ^ 2 < h ^ 2 := by linarith
    nlinarith [Real.sqrt_nonneg ((q : ℝ) / 3)]
  have hD_le_2h3 : (D : ℝ) ≤ 2 * h ^ 3 := by
    have hD_sq : (D : ℝ) ^ 2 ≤ (2 * h ^ 3) ^ 2 := by
      have h27 : (2 * h ^ 3) ^ 2 = 4 * (h ^ 2) ^ 3 := by ring
      rw [h27, hh_sq]
      linarith
    have hpos : 0 ≤ 2 * h ^ 3 := by positivity
    nlinarith
  have hD_gt_6h2 : 6 * h ^ 2 < (D : ℝ) := by
    have : (2 * q : ℝ) < (D : ℝ) := by exact_mod_cast hD_gt_2q
    linarith
  let b : ℝ := (m : ℝ) - h ^ 2
  have hb0 : 0 ≤ b := by
    dsimp [b]
    rw [hh_sq]
    have hdiv : q ≤ 3 * m := by omega
    have hdiv_r : (q : ℝ) ≤ 3 * (m : ℝ) := by exact_mod_cast hdiv
    linarith
  have hb1 : b ≤ 1 := by
    dsimp [b]
    rw [hh_sq]
    have hdiv : 3 * m ≤ q + 2 := by omega
    have hdiv_r : 3 * (m : ℝ) ≤ (q : ℝ) + 2 := by exact_mod_cast hdiv
    linarith
  have hm_eq : (m : ℝ) = h ^ 2 + b := by dsimp [b]; ring
  have hs_eq : (s : ℝ) = 2 * h ^ 2 - b := by
    have hs_nat : m + s = q := by omega
    have hs_r : (m : ℝ) + (s : ℝ) = (q : ℝ) := by exact_mod_cast hs_nat
    linarith
  have hs_pos_r : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs_pos
  have hu_pos_r : (0 : ℝ) < (u : ℝ) := by
    have : 2 ≤ u := by omega
    exact_mod_cast (show 0 < u by omega)
  have hu_ge_r : (s : ℝ) + 2 ≤ (u : ℝ) := by
    have : s + 2 ≤ u := hu_ge
    exact_mod_cast this
  have hc_eq_r : (c_size : ℝ) = (D : ℝ) - (u : ℝ) := by
    have : (u : ℝ) + (c_size : ℝ) = (D : ℝ) := by exact_mod_cast huc
    linarith
  have hc_le : (c_size : ℝ) ≤ (D : ℝ) - (s : ℝ) - 2 := by linarith
  have hc_le_h : (c_size : ℝ) ≤ 2 * h ^ 3 - 2 * h ^ 2 - 1 := by linarith
  let J : ℝ := (s : ℝ) + 1 - h
  have hJ_eq : J = 2 * h ^ 2 - b + 1 - h := by dsimp [J]; linarith
  have hJ_pos : 0 < J := by nlinarith only [hJ_eq, hh_gt_3, hb1]
  have h2J_le_D : 2 * J ≤ (D : ℝ) := by nlinarith only [hJ_eq, hD_gt_6h2, hh_gt_3, hb0]
  have hD_div_s : (D : ℝ) / (s : ℝ) ≤ h + 1 := by
    rw [div_le_iff₀ hs_pos_r]
    have hbh : b * (h + 1) ≤ h + 1 := by nlinarith only [hb1, hh_gt_3]
    nlinarith only [hD_le_2h3, hs_eq, hbh, hh_gt_3]
  have hJ_le : J ≤ (s : ℝ) + 1 - (c_size : ℝ) / (s : ℝ) := by
    have hc_div : (c_size : ℝ) / (s : ℝ) ≤ (D : ℝ) / (s : ℝ) - 1 := by
      have hcs : (c_size : ℝ) + (s : ℝ) ≤ (D : ℝ) := by linarith
      have hsum : (c_size : ℝ) / (s : ℝ) + 1 = ((c_size : ℝ) + (s : ℝ)) / (s : ℝ) := by
        have hsne : (s : ℝ) ≠ 0 := ne_of_gt hs_pos_r
        field_simp
      have hdiv_le : ((c_size : ℝ) + (s : ℝ)) / (s : ℝ) ≤ (D : ℝ) / (s : ℝ) :=
        div_le_div_of_nonneg_right hcs hs_pos_r.le
      linarith
    have hstep : (c_size : ℝ) / (s : ℝ) ≤ h := by linarith
    dsimp [J]
    linarith
  have havgJ := havg J hJ_pos.le h2J_le_D hJ_le
  have hm1_cast : ((m - 1 : ℕ) : ℝ) = h ^ 2 + b - 1 := by
    have h1 : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega)]
      simp
    linarith
  have havgJ' : (h ^ 2 + b - 1) * J * ((u : ℝ) * (s : ℝ) - 2 * (D : ℝ)) ≤
      ((D : ℝ) - J) * (u : ℝ) * (c_size : ℝ) := by
    rwa [hm1_cast] at havgJ
  -- Divide by u > 0
  have hdiv : (h ^ 2 + b - 1) * J * ((s : ℝ) - 2 * (D : ℝ) / (u : ℝ)) ≤
      ((D : ℝ) - J) * (c_size : ℝ) := by
    have hu_ne : (u : ℝ) ≠ 0 := ne_of_gt hu_pos_r
    have heq : (h ^ 2 + b - 1) * J * ((s : ℝ) - 2 * (D : ℝ) / (u : ℝ)) * (u : ℝ) =
        (h ^ 2 + b - 1) * J * ((u : ℝ) * (s : ℝ) - 2 * (D : ℝ)) := by
      field_simp
    have hmul : (h ^ 2 + b - 1) * J * ((s : ℝ) - 2 * (D : ℝ) / (u : ℝ)) * (u : ℝ) ≤
        ((D : ℝ) - J) * (c_size : ℝ) * (u : ℝ) := by
      rw [heq]
      linarith
    exact le_of_mul_le_mul_right hmul hu_pos_r
  have h2D_div_u : 2 * (D : ℝ) / (u : ℝ) ≤ 2 * h := by
    rw [div_le_iff₀ hu_pos_r]
    nlinarith only [hD_le_2h3, hu_ge_r, hs_eq, hb1, hh_gt_3]
  have hfactor1_pos : 0 < h ^ 2 + b - 1 := by nlinarith only [hh_gt_3, hb0]
  have hfactor3_le : 2 * h ^ 2 - b - 2 * h ≤ (s : ℝ) - 2 * (D : ℝ) / (u : ℝ) := by linarith
  have hDJ_le : (D : ℝ) - J ≤ 2 * h ^ 3 - 2 * h ^ 2 + h := by linarith
  have hDJ_nonneg : 0 ≤ (D : ℝ) - J := by linarith
  have hc_nonneg : 0 ≤ (c_size : ℝ) := by positivity
  have hrhs_pos : 0 ≤ 2 * h ^ 3 - 2 * h ^ 2 + h := by nlinarith only [hh_gt_3]
  have hbound : (h ^ 2 + b - 1) * (2 * h ^ 2 - b + 1 - h) * (2 * h ^ 2 - b - 2 * h) ≤
      (2 * h ^ 3 - 2 * h ^ 2 + h) * (2 * h ^ 3 - 2 * h ^ 2 - 1) := by
    have hL : (h ^ 2 + b - 1) * (2 * h ^ 2 - b + 1 - h) * (2 * h ^ 2 - b - 2 * h) ≤
        (h ^ 2 + b - 1) * J * ((s : ℝ) - 2 * (D : ℝ) / (u : ℝ)) := by
      rw [← hJ_eq]
      exact mul_le_mul_of_nonneg_left hfactor3_le (mul_nonneg hfactor1_pos.le hJ_pos.le)
    have hR : ((D : ℝ) - J) * (c_size : ℝ) ≤
        (2 * h ^ 3 - 2 * h ^ 2 + h) * (2 * h ^ 3 - 2 * h ^ 2 - 1) :=
      mul_le_mul hDJ_le hc_le_h hc_nonneg hrhs_pos
    linarith
  exact absurd hbound (not_le_of_gt (cubic_threshold_strict h b hh_gt_3 hb0 hb1))

end TreewidthEdgeColoring
