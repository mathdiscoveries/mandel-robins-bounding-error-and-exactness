/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib

set_option autoImplicit false

/-!
# Part III: Elementary Trigonometric Toolkit and Certified Taylor Bounds

Proves Lemma III.2.1 (`cot_lt_inv`, `cot_ge_inv_sub`, `lt_tan_of_mem_Ioo`, `tan_le_div_of_mem_Ioo`)
and alternating Taylor inequalities on `[0, ∞)` through degree 12 for `Real.cos` and degree 13 for
`Real.sin`. This toolkit supports Theorems III.2–III.4.
-/

@[expose] public noncomputable section

namespace MandelRobinsBoundingErrorAndExactness

open Real

/-! ## Alternating Taylor bounds for `sin` and `cos` on `[0, ∞)` -/

private lemma nonneg_of_deriv_nonneg_on_Ici {f f' : ℝ → ℝ} (hf0 : 0 ≤ f 0)
    (hderiv : ∀ x : ℝ, HasDerivAt f (f' x) x) (hpos : ∀ x : ℝ, 0 ≤ x → 0 ≤ f' x)
    {x : ℝ} (hx : 0 ≤ x) : 0 ≤ f x := by
  have hmono : MonotoneOn f (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun y _ => (hderiv y).continuousAt.continuousWithinAt)
      (fun y _ => (hderiv y).differentiableAt.differentiableWithinAt)
      (fun y hy => by
        rw [(hderiv y).deriv]
        exact hpos y (le_of_lt (by simpa [interior_Ici] using hy)))
  exact le_trans hf0 (hmono le_rfl hx hx)

lemma sin_le_self_of_nonneg {x : ℝ} (hx : 0 ≤ x) : Real.sin x ≤ x := by
  have := nonneg_of_deriv_nonneg_on_Ici
    (f := fun t => t - Real.sin t) (f' := fun t => 1 - Real.cos t)
    (by simp)
    (fun t => (hasDerivAt_id t).sub (Real.hasDerivAt_sin t))
    (fun t _ => by linarith [Real.cos_le_one t]) hx
  linarith

lemma cos_ge_one_sub_sq_div_two {x : ℝ} (hx : 0 ≤ x) : 1 - x ^ 2 / 2 ≤ Real.cos x := by
  have := nonneg_of_deriv_nonneg_on_Ici
    (f := fun t => Real.cos t - (1 - t ^ 2 / 2)) (f' := fun t => t - Real.sin t)
    (by norm_num)
    (fun t => by
      have h1 := Real.hasDerivAt_cos t
      have h2 : HasDerivAt (fun s : ℝ => 1 - s ^ 2 / 2) (-t) t := by
        have := ((hasDerivAt_pow 2 t).div_const 2).const_sub 1
        convert this using 1; ring
      convert h1.sub h2 using 1; ring)
    (fun t ht => by linarith [sin_le_self_of_nonneg ht]) hx
  linarith

lemma sin_ge_sub_cube {x : ℝ} (hx : 0 ≤ x) : x - x ^ 3 / 6 ≤ Real.sin x := by
  have := nonneg_of_deriv_nonneg_on_Ici
    (f := fun t => Real.sin t - (t - t ^ 3 / 6)) (f' := fun t => Real.cos t - (1 - t ^ 2 / 2))
    (by norm_num)
    (fun t => by
      have h1 := Real.hasDerivAt_sin t
      have h2 : HasDerivAt (fun s : ℝ => s - s ^ 3 / 6) (1 - t ^ 2 / 2) t := by
        have := (hasDerivAt_id' t).sub ((hasDerivAt_pow 3 t).div_const 6)
        convert this using 1; ring
      exact h1.sub h2)
    (fun t ht => by linarith [cos_ge_one_sub_sq_div_two ht]) hx
  linarith

lemma cos_le_taylor4 {x : ℝ} (hx : 0 ≤ x) : Real.cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 := by
  have := nonneg_of_deriv_nonneg_on_Ici
    (f := fun t => 1 - t ^ 2 / 2 + t ^ 4 / 24 - Real.cos t)
    (f' := fun t => Real.sin t - (t - t ^ 3 / 6))
    (by norm_num)
    (fun t => by
      have h1 : HasDerivAt (fun s : ℝ => 1 - s ^ 2 / 2 + s ^ 4 / 24) (-t + t ^ 3 / 6) t := by
        have := (((hasDerivAt_pow 2 t).div_const 2).const_sub 1).add ((hasDerivAt_pow 4 t).div_const 24)
        convert this using 1; ring
      convert h1.sub (Real.hasDerivAt_cos t) using 1; ring)
    (fun t ht => by linarith [sin_ge_sub_cube ht]) hx
  linarith

lemma sin_le_taylor5 {x : ℝ} (hx : 0 ≤ x) : Real.sin x ≤ x - x ^ 3 / 6 + x ^ 5 / 120 := by
  have := nonneg_of_deriv_nonneg_on_Ici
    (f := fun t => t - t ^ 3 / 6 + t ^ 5 / 120 - Real.sin t)
    (f' := fun t => 1 - t ^ 2 / 2 + t ^ 4 / 24 - Real.cos t)
    (by norm_num)
    (fun t => by
      have h1 : HasDerivAt (fun s : ℝ => s - s ^ 3 / 6 + s ^ 5 / 120)
          (1 - t ^ 2 / 2 + t ^ 4 / 24) t := by
        have := ((hasDerivAt_id' t).sub ((hasDerivAt_pow 3 t).div_const 6)).add
          ((hasDerivAt_pow 5 t).div_const 120)
        convert this using 1; ring
      exact h1.sub (Real.hasDerivAt_sin t))
    (fun t ht => by linarith [cos_le_taylor4 ht]) hx
  linarith

lemma cos_ge_taylor6 {x : ℝ} (hx : 0 ≤ x) :
    1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 ≤ Real.cos x := by
  have := nonneg_of_deriv_nonneg_on_Ici
    (f := fun t => Real.cos t - (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720))
    (f' := fun t => t - t ^ 3 / 6 + t ^ 5 / 120 - Real.sin t)
    (by norm_num)
    (fun t => by
      have h1 : HasDerivAt (fun s : ℝ => 1 - s ^ 2 / 2 + s ^ 4 / 24 - s ^ 6 / 720)
          (-t + t ^ 3 / 6 - t ^ 5 / 120) t := by
        have := ((((hasDerivAt_pow 2 t).div_const 2).const_sub 1).add
          ((hasDerivAt_pow 4 t).div_const 24)).sub ((hasDerivAt_pow 6 t).div_const 720)
        convert this using 1; ring
      convert (Real.hasDerivAt_cos t).sub h1 using 1; ring)
    (fun t ht => by linarith [sin_le_taylor5 ht]) hx
  linarith

lemma sin_ge_taylor7 {x : ℝ} (hx : 0 ≤ x) :
    x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 ≤ Real.sin x := by
  have := nonneg_of_deriv_nonneg_on_Ici
    (f := fun t => Real.sin t - (t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040))
    (f' := fun t => Real.cos t - (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720))
    (by norm_num)
    (fun t => by
      have h1 : HasDerivAt (fun s : ℝ => s - s ^ 3 / 6 + s ^ 5 / 120 - s ^ 7 / 5040)
          (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720) t := by
        have := (((hasDerivAt_id' t).sub ((hasDerivAt_pow 3 t).div_const 6)).add
          ((hasDerivAt_pow 5 t).div_const 120)).sub ((hasDerivAt_pow 7 t).div_const 5040)
        convert this using 1; ring
      exact (Real.hasDerivAt_sin t).sub h1)
    (fun t ht => by linarith [cos_ge_taylor6 ht]) hx
  linarith

lemma cos_le_taylor8 {x : ℝ} (hx : 0 ≤ x) :
    Real.cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 + x ^ 8 / 40320 := by
  have := nonneg_of_deriv_nonneg_on_Ici
    (f := fun t => 1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720 + t ^ 8 / 40320 - Real.cos t)
    (f' := fun t => Real.sin t - (t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040))
    (by norm_num)
    (fun t => by
      have h1 : HasDerivAt (fun s : ℝ => 1 - s ^ 2 / 2 + s ^ 4 / 24 - s ^ 6 / 720 + s ^ 8 / 40320)
          (-t + t ^ 3 / 6 - t ^ 5 / 120 + t ^ 7 / 5040) t := by
        have := (((((hasDerivAt_pow 2 t).div_const 2).const_sub 1).add
          ((hasDerivAt_pow 4 t).div_const 24)).sub ((hasDerivAt_pow 6 t).div_const 720)).add
          ((hasDerivAt_pow 8 t).div_const 40320)
        convert this using 1; ring
      convert h1.sub (Real.hasDerivAt_cos t) using 1; ring)
    (fun t ht => by linarith [sin_ge_taylor7 ht]) hx
  linarith

lemma sin_le_taylor9 {x : ℝ} (hx : 0 ≤ x) :
    Real.sin x ≤ x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 + x ^ 9 / 362880 := by
  have := nonneg_of_deriv_nonneg_on_Ici
    (f := fun t => t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040 + t ^ 9 / 362880 - Real.sin t)
    (f' := fun t => 1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720 + t ^ 8 / 40320 - Real.cos t)
    (by norm_num)
    (fun t => by
      have h1 : HasDerivAt (fun s : ℝ => s - s ^ 3 / 6 + s ^ 5 / 120 - s ^ 7 / 5040 + s ^ 9 / 362880)
          (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720 + t ^ 8 / 40320) t := by
        have := ((((hasDerivAt_id' t).sub ((hasDerivAt_pow 3 t).div_const 6)).add
          ((hasDerivAt_pow 5 t).div_const 120)).sub ((hasDerivAt_pow 7 t).div_const 5040)).add
          ((hasDerivAt_pow 9 t).div_const 362880)
        convert this using 1; ring
      exact h1.sub (Real.hasDerivAt_sin t))
    (fun t ht => by linarith [cos_le_taylor8 ht]) hx
  linarith

lemma cos_ge_taylor10 {x : ℝ} (hx : 0 ≤ x) :
    1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 + x ^ 8 / 40320 - x ^ 10 / 3628800 ≤ Real.cos x := by
  have := nonneg_of_deriv_nonneg_on_Ici
    (f := fun t => Real.cos t -
      (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720 + t ^ 8 / 40320 - t ^ 10 / 3628800))
    (f' := fun t => t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040 + t ^ 9 / 362880 - Real.sin t)
    (by norm_num)
    (fun t => by
      have h1 : HasDerivAt (fun s : ℝ => 1 - s ^ 2 / 2 + s ^ 4 / 24 - s ^ 6 / 720 +
          s ^ 8 / 40320 - s ^ 10 / 3628800)
          (-t + t ^ 3 / 6 - t ^ 5 / 120 + t ^ 7 / 5040 - t ^ 9 / 362880) t := by
        have := ((((((hasDerivAt_pow 2 t).div_const 2).const_sub 1).add
          ((hasDerivAt_pow 4 t).div_const 24)).sub ((hasDerivAt_pow 6 t).div_const 720)).add
          ((hasDerivAt_pow 8 t).div_const 40320)).sub ((hasDerivAt_pow 10 t).div_const 3628800)
        convert this using 1; ring
      convert (Real.hasDerivAt_cos t).sub h1 using 1; ring)
    (fun t ht => by linarith [sin_le_taylor9 ht]) hx
  linarith

lemma sin_ge_taylor11 {x : ℝ} (hx : 0 ≤ x) :
    x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 + x ^ 9 / 362880 - x ^ 11 / 39916800 ≤ Real.sin x := by
  have := nonneg_of_deriv_nonneg_on_Ici
    (f := fun t => Real.sin t -
      (t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040 + t ^ 9 / 362880 - t ^ 11 / 39916800))
    (f' := fun t => Real.cos t -
      (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720 + t ^ 8 / 40320 - t ^ 10 / 3628800))
    (by norm_num)
    (fun t => by
      have h1 : HasDerivAt (fun s : ℝ => s - s ^ 3 / 6 + s ^ 5 / 120 - s ^ 7 / 5040 +
          s ^ 9 / 362880 - s ^ 11 / 39916800)
          (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720 + t ^ 8 / 40320 - t ^ 10 / 3628800) t := by
        have := (((((hasDerivAt_id' t).sub ((hasDerivAt_pow 3 t).div_const 6)).add
          ((hasDerivAt_pow 5 t).div_const 120)).sub ((hasDerivAt_pow 7 t).div_const 5040)).add
          ((hasDerivAt_pow 9 t).div_const 362880)).sub ((hasDerivAt_pow 11 t).div_const 39916800)
        convert this using 1; ring
      exact (Real.hasDerivAt_sin t).sub h1)
    (fun t ht => by linarith [cos_ge_taylor10 ht]) hx
  linarith

lemma cos_le_taylor12 {x : ℝ} (hx : 0 ≤ x) :
    Real.cos x ≤
      1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 + x ^ 8 / 40320 - x ^ 10 / 3628800 +
        x ^ 12 / 479001600 := by
  have := nonneg_of_deriv_nonneg_on_Ici
    (f := fun t => 1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720 + t ^ 8 / 40320 -
      t ^ 10 / 3628800 + t ^ 12 / 479001600 - Real.cos t)
    (f' := fun t => Real.sin t -
      (t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040 + t ^ 9 / 362880 - t ^ 11 / 39916800))
    (by norm_num)
    (fun t => by
      have h1 : HasDerivAt (fun s : ℝ => 1 - s ^ 2 / 2 + s ^ 4 / 24 - s ^ 6 / 720 +
          s ^ 8 / 40320 - s ^ 10 / 3628800 + s ^ 12 / 479001600)
          (-t + t ^ 3 / 6 - t ^ 5 / 120 + t ^ 7 / 5040 - t ^ 9 / 362880 + t ^ 11 / 39916800) t := by
        have := (((((((hasDerivAt_pow 2 t).div_const 2).const_sub 1).add
          ((hasDerivAt_pow 4 t).div_const 24)).sub ((hasDerivAt_pow 6 t).div_const 720)).add
          ((hasDerivAt_pow 8 t).div_const 40320)).sub ((hasDerivAt_pow 10 t).div_const 3628800)).add
          ((hasDerivAt_pow 12 t).div_const 479001600)
        convert this using 1; ring
      convert h1.sub (Real.hasDerivAt_cos t) using 1; ring)
    (fun t ht => by linarith [sin_ge_taylor11 ht]) hx
  linarith

lemma sin_le_taylor13 {x : ℝ} (hx : 0 ≤ x) :
    Real.sin x ≤
      x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 + x ^ 9 / 362880 - x ^ 11 / 39916800 +
        x ^ 13 / 6227020800 := by
  have := nonneg_of_deriv_nonneg_on_Ici
    (f := fun t => t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040 + t ^ 9 / 362880 -
      t ^ 11 / 39916800 + t ^ 13 / 6227020800 - Real.sin t)
    (f' := fun t => 1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720 + t ^ 8 / 40320 -
      t ^ 10 / 3628800 + t ^ 12 / 479001600 - Real.cos t)
    (by norm_num)
    (fun t => by
      have h1 : HasDerivAt (fun s : ℝ => s - s ^ 3 / 6 + s ^ 5 / 120 - s ^ 7 / 5040 +
          s ^ 9 / 362880 - s ^ 11 / 39916800 + s ^ 13 / 6227020800)
          (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720 + t ^ 8 / 40320 -
            t ^ 10 / 3628800 + t ^ 12 / 479001600) t := by
        have := ((((((hasDerivAt_id' t).sub ((hasDerivAt_pow 3 t).div_const 6)).add
          ((hasDerivAt_pow 5 t).div_const 120)).sub ((hasDerivAt_pow 7 t).div_const 5040)).add
          ((hasDerivAt_pow 9 t).div_const 362880)).sub ((hasDerivAt_pow 11 t).div_const 39916800)).add
          ((hasDerivAt_pow 13 t).div_const 6227020800)
        convert this using 1; ring
      exact h1.sub (Real.hasDerivAt_sin t))
    (fun t ht => by linarith [cos_le_taylor12 ht]) hx
  linarith

/-! ## Lemma III.2.1 (Cotangent and Tangent Bounds) -/

/-- Lemma III.2.1(3), lower bound: `x < tan x` for `x ∈ (0, π/2)`. -/
lemma lt_tan_of_mem_Ioo {x : ℝ} (hx : x ∈ Set.Ioo 0 (π / 2)) : x < Real.tan x := by
  have hcos : 0 < Real.cos x := Real.cos_pos_of_mem_Ioo ⟨by linarith [hx.1, Real.pi_pos], hx.2⟩
  rw [Real.tan_eq_sin_div_cos, lt_div_iff₀ hcos]
  have hstrict : StrictMonoOn (fun t : ℝ => Real.sin t - t * Real.cos t) (Set.Icc 0 (π / 2)) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
    · fun_prop
    · intro t ht
      rw [interior_Icc] at ht
      have hderiv : HasDerivAt (fun s : ℝ => Real.sin s - s * Real.cos s) (t * Real.sin t) t := by
        have := (Real.hasDerivAt_sin t).sub ((hasDerivAt_id' t).mul (Real.hasDerivAt_cos t))
        convert this using 1; ring
      rw [hderiv.deriv]
      exact mul_pos ht.1 (Real.sin_pos_of_pos_of_lt_pi ht.1 (by linarith [ht.2, Real.pi_pos]))
  have h0 := hstrict (Set.left_mem_Icc.mpr (by linarith [Real.pi_pos]))
    ⟨le_of_lt hx.1, le_of_lt hx.2⟩ hx.1
  simp only [Real.sin_zero, zero_mul, sub_zero] at h0
  linarith

/-- Lemma III.2.1(3), upper bound: `tan x ≤ x / (1 - x^2 / 2)` for `x ∈ (0, 1)`. -/
lemma tan_le_div_of_mem_Ioo {x : ℝ} (hx : x ∈ Set.Ioo 0 1) :
    Real.tan x ≤ x / (1 - x ^ 2 / 2) := by
  have hden : 0 < 1 - x ^ 2 / 2 := by nlinarith [hx.1, hx.2]
  have hcos_ge : 1 - x ^ 2 / 2 ≤ Real.cos x := cos_ge_one_sub_sq_div_two (le_of_lt hx.1)
  have hcos_pos : 0 < Real.cos x := lt_of_lt_of_le hden hcos_ge
  have hsin_le : Real.sin x ≤ x := sin_le_self_of_nonneg (le_of_lt hx.1)
  have hsin_nonneg : 0 ≤ Real.sin x :=
    le_of_lt (Real.sin_pos_of_pos_of_lt_pi hx.1 (by linarith [hx.2, Real.pi_gt_three]))
  rw [Real.tan_eq_sin_div_cos, div_le_div_iff₀ hcos_pos hden]
  nlinarith

/-- Lemma III.2.1(1): `cot x < 1 / x` for all `x ∈ (0, π)`. -/
lemma cot_lt_inv {x : ℝ} (hx : x ∈ Set.Ioo 0 π) : Real.cot x < x⁻¹ := by
  by_cases h : x < π / 2
  · have htan := lt_tan_of_mem_Ioo ⟨hx.1, h⟩
    have hcot : Real.cot x = (Real.tan x)⁻¹ := by
      rw [Real.cot_eq_cos_div_sin, Real.tan_eq_sin_div_cos, inv_div]
    rw [hcot]
    exact inv_strictAnti₀ hx.1 htan
  · have hcos : Real.cos x ≤ 0 :=
      Real.cos_nonpos_of_pi_div_two_le_of_le (not_lt.mp h) (by linarith [hx.2, Real.pi_pos])
    have hsin : 0 < Real.sin x := Real.sin_pos_of_pos_of_lt_pi hx.1 hx.2
    have hcot : Real.cot x ≤ 0 := by
      rw [Real.cot_eq_cos_div_sin]; exact div_nonpos_of_nonpos_of_nonneg hcos (le_of_lt hsin)
    have hinv : 0 < x⁻¹ := inv_pos.mpr hx.1
    linarith

/-- Lemma III.2.1(2): `1 / x - (π / 6) * x ≤ cot x` for all `x ∈ (0, π / 2]`. -/
lemma cot_ge_inv_sub {x : ℝ} (hx : x ∈ Set.Ioc 0 (π / 2)) :
    x⁻¹ - π / 6 * x ≤ Real.cot x := by
  have h1 : Real.sin x - x * Real.cos x ≤ x ^ 3 / 3 := by
    have := nonneg_of_deriv_nonneg_on_Ici
      (f := fun t => t ^ 3 / 3 - (Real.sin t - t * Real.cos t))
      (f' := fun t => t ^ 2 - t * Real.sin t)
      (by norm_num)
      (fun t => by
        have ha : HasDerivAt (fun s : ℝ => s ^ 3 / 3) (t ^ 2) t := by
          have := (hasDerivAt_pow 3 t).div_const 3
          convert this using 1; ring
        have hb : HasDerivAt (fun s : ℝ => Real.sin s - s * Real.cos s) (t * Real.sin t) t := by
          have := (Real.hasDerivAt_sin t).sub ((hasDerivAt_id' t).mul (Real.hasDerivAt_cos t))
          convert this using 1; ring
        exact ha.sub hb)
      (fun t ht => by
        have := sin_le_self_of_nonneg ht
        nlinarith) (le_of_lt hx.1)
    linarith
  have h2 : 2 / π * x ≤ Real.sin x := Real.mul_le_sin (le_of_lt hx.1) hx.2
  have hsin_pos : 0 < Real.sin x :=
    Real.sin_pos_of_pos_of_lt_pi hx.1 (by linarith [hx.2, Real.pi_pos])
  have hxsin : 0 < x * Real.sin x := mul_pos hx.1 hsin_pos
  have hdiff : x⁻¹ - Real.cot x = (Real.sin x - x * Real.cos x) / (x * Real.sin x) := by
    rw [Real.cot_eq_cos_div_sin]
    field_simp [hx.1.ne', hsin_pos.ne']
  have hle : (Real.sin x - x * Real.cos x) / (x * Real.sin x) ≤ π / 6 * x := by
    rw [div_le_iff₀ hxsin]
    have hpi : 0 < π := Real.pi_pos
    have hprod : 2 / π * x ^ 2 ≤ x * Real.sin x := by nlinarith [hx.1]
    have h3 : π / 6 * x * (2 / π * x ^ 2) = x ^ 3 / 3 := by
      field_simp [hpi.ne']; ring
    have hx0 : 0 < x := hx.1
    have h4 : π / 6 * x * (2 / π * x ^ 2) ≤ π / 6 * x * (x * Real.sin x) :=
      mul_le_mul_of_nonneg_left hprod (by positivity)
    linarith
  linarith [hdiff, hle]

/-! ## Monotonicity helpers for `tan` and `cot` -/

lemma strictMonoOn_tan_Ioo : StrictMonoOn Real.tan (Set.Ioo (-(π / 2)) (π / 2)) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioo _ _)
  · intro x hx
    exact (Real.continuousAt_tan.mpr (Real.cos_pos_of_mem_Ioo hx).ne').continuousWithinAt
  · intro x hx
    rw [interior_Ioo] at hx
    have hcos : Real.cos x ≠ 0 := (Real.cos_pos_of_mem_Ioo hx).ne'
    rw [(Real.hasDerivAt_tan hcos).deriv]
    positivity

lemma strictAntiOn_cot_Ioo : StrictAntiOn Real.cot (Set.Ioo 0 π) := by
  apply strictAntiOn_of_deriv_neg (convex_Ioo _ _)
  · intro x hx
    have hrew : Real.cot = fun y => Real.cos y / Real.sin y := by
      ext y; exact Real.cot_eq_cos_div_sin y
    rw [hrew]
    exact ((Real.continuous_cos.continuousAt).div (Real.continuous_sin.continuousAt)
      (Real.sin_pos_of_pos_of_lt_pi hx.1 hx.2).ne').continuousWithinAt
  · intro x hx
    rw [interior_Ioo] at hx
    have hsin : Real.sin x ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hx.1 hx.2).ne'
    have hderiv : HasDerivAt Real.cot (-(1 / Real.sin x ^ 2)) x := by
      have hrew : Real.cot = fun y => Real.cos y / Real.sin y := by
        ext y; exact Real.cot_eq_cos_div_sin y
      rw [hrew]
      have := (Real.hasDerivAt_cos x).div (Real.hasDerivAt_sin x) hsin
      convert this using 1
      have hsc := Real.sin_sq_add_cos_sq x
      field_simp [hsin]; linarith
    rw [hderiv.deriv]
    exact neg_lt_zero.mpr (by positivity)

/-! ## Certified rational evaluation helpers for `tan` and `cot` -/

def cosLo (x : ℝ) : ℝ :=
  1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 + x ^ 8 / 40320 - x ^ 10 / 3628800

def cosHi (x : ℝ) : ℝ :=
  1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 + x ^ 8 / 40320 - x ^ 10 / 3628800 + x ^ 12 / 479001600

def sinLo (x : ℝ) : ℝ :=
  x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 + x ^ 9 / 362880 - x ^ 11 / 39916800

def sinHi (x : ℝ) : ℝ :=
  x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 + x ^ 9 / 362880 - x ^ 11 / 39916800 +
    x ^ 13 / 6227020800

lemma tan_ge_of_bounds {x t L : ℝ} (ht0 : 0 ≤ t) (htx : t ≤ x) (hxpi : x < π / 2)
    (_hcos : 0 < cosHi t) (hL : L * cosHi t ≤ sinLo t) :
    L ≤ Real.tan x := by
  have ht_lt : t < π / 2 := lt_of_le_of_lt htx hxpi
  have hcos_t : 0 < Real.cos t := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], ht_lt⟩
  have hcos_le : Real.cos t ≤ cosHi t := cos_le_taylor12 ht0
  have hsin_ge : sinLo t ≤ Real.sin t := sin_ge_taylor11 ht0
  have htan_mono : Real.tan t ≤ Real.tan x :=
    strictMonoOn_tan_Ioo.monotoneOn ⟨by linarith [Real.pi_pos], ht_lt⟩
      ⟨by linarith [Real.pi_pos], hxpi⟩ htx
  have htan_t : L ≤ Real.tan t := by
    rw [Real.tan_eq_sin_div_cos, le_div_iff₀ hcos_t]
    have hL_nonneg_or : L ≤ 0 ∨ 0 ≤ L := le_total L 0
    rcases hL_nonneg_or with hL0 | hL0
    · have hsin_nn : 0 ≤ Real.sin t :=
        Real.sin_nonneg_of_nonneg_of_le_pi ht0 (by linarith [Real.pi_pos])
      nlinarith
    · nlinarith
  linarith

lemma tan_le_of_bounds {x t U : ℝ} (hx0 : 0 ≤ x) (hxt : x ≤ t) (htpi : t < π / 2)
    (hcos : 0 < cosLo t) (hU : sinHi t ≤ U * cosLo t) :
    Real.tan x ≤ U := by
  have hx_lt : x < π / 2 := lt_of_le_of_lt hxt htpi
  have hcos_t_ge : cosLo t ≤ Real.cos t := cos_ge_taylor10 (le_trans hx0 hxt)
  have hcos_t : 0 < Real.cos t := lt_of_lt_of_le hcos hcos_t_ge
  have hsin_le : Real.sin t ≤ sinHi t := sin_le_taylor13 (le_trans hx0 hxt)
  have htan_mono : Real.tan x ≤ Real.tan t :=
    strictMonoOn_tan_Ioo.monotoneOn ⟨by linarith [Real.pi_pos], hx_lt⟩
      ⟨by linarith [Real.pi_pos], htpi⟩ hxt
  have htan_t : Real.tan t ≤ U := by
    rw [Real.tan_eq_sin_div_cos, div_le_iff₀ hcos_t]
    have hsin_nn : 0 ≤ Real.sin t :=
      Real.sin_nonneg_of_nonneg_of_le_pi (le_trans hx0 hxt) (by linarith [Real.pi_pos])
    have hU_nn : 0 ≤ U := by nlinarith
    nlinarith
  linarith

lemma cot_ge_of_bounds {x t L : ℝ} (hx0 : 0 < x) (hxt : x ≤ t) (htpi : t < π / 2)
    (_hsin : 0 < sinHi t) (hL : L * sinHi t ≤ cosLo t) (hL_nn : 0 ≤ L) :
    L ≤ Real.cot x := by
  have ht0 : 0 < t := lt_of_lt_of_le hx0 hxt
  have hsin_pos : 0 < Real.sin t := Real.sin_pos_of_pos_of_lt_pi ht0 (by linarith [Real.pi_pos])
  have hsin_le : Real.sin t ≤ sinHi t := sin_le_taylor13 (le_of_lt ht0)
  have hcos_ge : cosLo t ≤ Real.cos t := cos_ge_taylor10 (le_of_lt ht0)
  have hcot_mono : Real.cot t ≤ Real.cot x :=
    strictAntiOn_cot_Ioo.antitoneOn ⟨hx0, by linarith [Real.pi_pos]⟩
      ⟨ht0, by linarith [Real.pi_pos]⟩ hxt
  have hcot_t : L ≤ Real.cot t := by
    rw [Real.cot_eq_cos_div_sin, le_div_iff₀ hsin_pos]
    nlinarith
  linarith

lemma cot_le_of_bounds {x t U : ℝ} (ht0 : 0 < t) (htx : t ≤ x) (hxpi : x < π)
    (hsin : 0 < sinLo t) (hU : cosHi t ≤ U * sinLo t) (hU_nn : 0 ≤ U) :
    Real.cot x ≤ U := by
  have hx0 : 0 < x := lt_of_lt_of_le ht0 htx
  have hsin_ge : sinLo t ≤ Real.sin t := sin_ge_taylor11 (le_of_lt ht0)
  have hsin_pos : 0 < Real.sin t := lt_of_lt_of_le hsin hsin_ge
  have hcos_le : Real.cos t ≤ cosHi t := cos_le_taylor12 (le_of_lt ht0)
  have hcot_mono : Real.cot x ≤ Real.cot t :=
    strictAntiOn_cot_Ioo.antitoneOn ⟨ht0, lt_of_le_of_lt htx hxpi⟩ ⟨hx0, hxpi⟩ htx
  have hcot_t : Real.cot t ≤ U := by
    rw [Real.cot_eq_cos_div_sin, div_le_iff₀ hsin_pos]
    nlinarith
  linarith

end MandelRobinsBoundingErrorAndExactness
