/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import MandelRobinsBoundingErrorAndExactness.Core.CircleAndCube

set_option autoImplicit false

/-! Part I, Theorem I.1 and Corollaries I.1–I.3:
- Lemma I.2 (Interlacing envelope for pencils with `cn(p) = 1`)
- Step 1: exact evaluation of `sinePoly n` via `(X^2 - 2 cos(π/n) X + 1) * sinePoly n = sin(π/n) * X * (X^n + 1)`
- Step 2: upper bound `be(p) ≤ BE(n)` and uniqueness of maximizers
- Step 3: asymptotics, `n = 2`, quadratic growth, Corollaries I.1 (`n = 4, 5`), I.2 (`coprimeSet`), I.3 (monotonicity). -/

@[expose] public noncomputable section

namespace MandelRobinsBoundingErrorAndExactness

open Polynomial Real Filter Topology

/-! ## Section 1: Trig helpers and Step 1 (`sinePoly n`) -/

/-- The target value `M(n) = (1 + cos(2π/n)) / (cos(π/n) - cos(2π/n))`. -/
def targetBE (n : ℕ) : ℝ :=
  (1 + Real.cos (2 * π / n)) / (Real.cos (π / n) - Real.cos (2 * π / n))

lemma targetBE_eq_sin_form {n : ℕ} (hn : 3 ≤ n) :
    targetBE n = Real.cos (π / n) ^ 2 / (Real.sin (3 * π / (2 * n)) * Real.sin (π / (2 * n))) := by
  unfold targetBE
  have h1 : 1 + Real.cos (2 * π / n) = 2 * Real.cos (π / n) ^ 2 := by
    have h2 : 2 * π / (n : ℝ) = 2 * (π / n) := by ring
    rw [h2, Real.cos_two_mul]
    ring
  have h2 : Real.cos (π / n) - Real.cos (2 * π / n) =
      2 * (Real.sin (3 * π / (2 * n)) * Real.sin (π / (2 * n))) := by
    have hsum := Real.cos_sub_cos (π / n) (2 * π / n)
    have ha : (π / (n : ℝ) + 2 * π / n) / 2 = 3 * π / (2 * n) := by ring
    have hb : (π / (n : ℝ) - 2 * π / n) / 2 = -(π / (2 * n)) := by ring
    rw [ha, hb, Real.sin_neg] at hsum
    linarith
  rw [h1, h2]
  have hsin_pos : 0 < Real.sin (3 * π / (2 * n)) * Real.sin (π / (2 * n)) := by
    have hn_pos : (0 : ℝ) < n := by positivity
    have h3 : 3 * π / (2 * (n : ℝ)) ∈ Set.Ioo 0 π := by
      refine ⟨by positivity, ?_⟩
      rw [div_lt_iff₀ (by positivity)]
      have : (3 : ℝ) ≤ n := by exact_mod_cast hn
      nlinarith [Real.pi_pos]
    have h1' : π / (2 * (n : ℝ)) ∈ Set.Ioo 0 π := by
      refine ⟨by positivity, ?_⟩
      rw [div_lt_iff₀ (by positivity)]
      have : (3 : ℝ) ≤ n := by exact_mod_cast hn
      nlinarith [Real.pi_pos]
    exact mul_pos (Real.sin_pos_of_mem_Ioo h3) (Real.sin_pos_of_mem_Ioo h1')
  have hne : Real.sin (3 * π / (2 * n)) * Real.sin (π / (2 * n)) ≠ 0 := ne_of_gt hsin_pos
  field_simp

lemma targetBE_pos {n : ℕ} (hn : 3 ≤ n) : 0 < targetBE n := by
  rw [targetBE_eq_sin_form hn]
  have hn_pos : (0 : ℝ) < n := by positivity
  have hcos_pos : 0 < Real.cos (π / n) := by
    apply Real.cos_pos_of_mem_Ioo
    refine ⟨by linarith [Real.pi_pos, show (0 : ℝ) < π / n by positivity], ?_⟩
    rw [div_lt_iff₀ hn_pos]
    have : (3 : ℝ) ≤ n := by exact_mod_cast hn
    nlinarith [Real.pi_pos]
  have h3 : 3 * π / (2 * (n : ℝ)) ∈ Set.Ioo 0 π := by
    refine ⟨by positivity, ?_⟩
    rw [div_lt_iff₀ (by positivity)]
    have : (3 : ℝ) ≤ n := by exact_mod_cast hn
    nlinarith [Real.pi_pos]
  have h1' : π / (2 * (n : ℝ)) ∈ Set.Ioo 0 π := by
    refine ⟨by positivity, ?_⟩
    rw [div_lt_iff₀ (by positivity)]
    have : (3 : ℝ) ≤ n := by exact_mod_cast hn
    nlinarith [Real.pi_pos]
  exact div_pos (sq_pos_of_pos hcos_pos)
    (mul_pos (Real.sin_pos_of_mem_Ioo h3) (Real.sin_pos_of_mem_Ioo h1'))

lemma sinePoly_coeff (n j : ℕ) :
    (sinePoly n).coeff j = if 0 < j ∧ j < n then Real.sin ((j : ℝ) * π / n) else 0 := by
  unfold sinePoly
  rw [Polynomial.finsetSum_coeff]
  simp only [coeff_C_mul, coeff_X_pow]
  by_cases hj : 0 < j ∧ j < n
  · simp only [hj.1, hj.2, and_self, ↓reduceIte]
    rw [Finset.sum_eq_single j]
    · simp
    · intro b _ hbj; simp [Ne.symm hbj]
    · intro hmem; exact absurd (Finset.mem_Ioo.mpr hj) hmem
  · simp only [hj, ↓reduceIte]
    apply Finset.sum_eq_zero
    intro b hb
    have hne : j ≠ b := fun h => hj (h ▸ Finset.mem_Ioo.mp hb)
    simp [hne]

lemma sinePoly_mem_Tspace {n : ℕ} (hn : 2 ≤ n) : sinePoly n ∈ Tspace n := by
  refine ⟨fun j hj => ?_, fun j hj1 hj2 => ?_⟩
  · rw [sinePoly_coeff]
    have hnot : ¬ (0 < j ∧ j < n) := by rcases hj with rfl | hge <;> omega
    simp only [hnot, ↓reduceIte]
  · rw [sinePoly_coeff, sinePoly_coeff]
    have h1 : 0 < j ∧ j < n := ⟨by omega, hj2⟩
    have h2 : 0 < n - j ∧ n - j < n := ⟨by omega, by omega⟩
    simp only [h1.1, h1.2, h2.1, h2.2, and_self, ↓reduceIte]
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have harg : ((n - j : ℕ) : ℝ) * π / (n : ℝ) = π - (j : ℝ) * π / (n : ℝ) := by
      rw [Nat.cast_sub (le_of_lt hj2)]; field_simp
    rw [harg, Real.sin_pi_sub]

lemma sinePoly_ne_zero {n : ℕ} (hn : 2 ≤ n) : sinePoly n ≠ 0 := by
  intro h0
  have h1 := congr_arg (fun p : ℝ[X] => p.coeff 1) h0
  rw [sinePoly_coeff, coeff_zero] at h1
  have hlt : 0 < 1 ∧ 1 < n := ⟨by omega, by omega⟩
  simp only [hlt.1, hlt.2, and_self, ↓reduceIte] at h1
  have hsin_pos : 0 < Real.sin ((1 : ℕ) * π / n) := by
    apply Real.sin_pos_of_pos_of_lt_pi
    · positivity
    · have hn_pos : (0 : ℝ) < n := by positivity
      rw [Nat.cast_one, one_mul, div_lt_iff₀ hn_pos]
      have : (2 : ℝ) ≤ n := by exact_mod_cast hn
      nlinarith [Real.pi_pos]
  linarith

/-- Key algebraic identity: `(X^2 - 2 cos(π/n) X + 1) * S_n(X) = sin(π/n) * X * (X^n + 1)`. -/
lemma quad_mul_sinePoly {n : ℕ} (hn : 2 ≤ n) :
    (X ^ 2 - C (2 * Real.cos (π / n)) * X + 1) * sinePoly n =
      C (Real.sin (π / n)) * X * (X ^ n + 1) := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  ext j
  have hlhs : ((X ^ 2 - C (2 * Real.cos (π / n)) * X + 1) * sinePoly n).coeff j =
      (X ^ 2 * sinePoly n).coeff j - 2 * Real.cos (π / n) * (X * sinePoly n).coeff j +
      (sinePoly n).coeff j := by
    have hrew : (X ^ 2 - C (2 * Real.cos (π / n)) * X + 1) * sinePoly n =
        X ^ 2 * sinePoly n - C (2 * Real.cos (π / n)) * (X * sinePoly n) + sinePoly n := by ring
    rw [hrew, coeff_add, coeff_sub, coeff_C_mul]
  have hrhs : (C (Real.sin (π / n)) * X * (X ^ n + 1)).coeff j =
      Real.sin (π / n) * ((if j = n + 1 then (1 : ℝ) else 0) + (if j = 1 then (1 : ℝ) else 0)) := by
    have hrew : C (Real.sin (π / n)) * X * (X ^ n + 1) =
        C (Real.sin (π / n)) * (X ^ (n + 1) + X ^ 1) := by ring
    rw [hrew, coeff_C_mul, coeff_add, coeff_X_pow, coeff_X_pow]
  rw [hlhs, hrhs]
  have hc2 : (X ^ 2 * sinePoly n).coeff j = if 2 ≤ j then (sinePoly n).coeff (j - 2) else 0 := by
    rw [Polynomial.coeff_X_pow_mul']
  have hc1 : (X * sinePoly n).coeff j = if 1 ≤ j then (sinePoly n).coeff (j - 1) else 0 := by
    cases j with
    | zero => simp
    | succ k => simp [Polynomial.coeff_X_mul]
  rw [hc2, hc1]
  by_cases hj0 : j = 0
  · rw [hj0]; simp [sinePoly_coeff]
  · by_cases hj1 : j = 1
    · rw [hj1]
      have hlt : 1 < n := by omega
      have hn0 : n ≠ 0 := by omega
      simp [sinePoly_coeff, hlt, hn0]
    · by_cases hj2 : j < n
      · have hne1 : j ≠ 1 := hj1
        have hne_n1 : j ≠ n + 1 := by omega
        have h1j : 1 ≤ j := by omega
        have h2j : 2 ≤ j := by omega
        simp only [h2j, h1j, hne_n1, hne1, ↓reduceIte, add_zero, mul_zero]
        rw [sinePoly_coeff, sinePoly_coeff, sinePoly_coeff]
        have h_j : 0 < j ∧ j < n := ⟨by omega, hj2⟩
        have h_j1 : 0 < j - 1 ∧ j - 1 < n := ⟨by omega, by omega⟩
        simp only [h_j.1, h_j.2, h_j1.1, h_j1.2, and_self, ↓reduceIte]
        have htrig : Real.sin (((j - 2 : ℕ) : ℝ) * π / n) + Real.sin ((j : ℝ) * π / n) =
            2 * Real.cos (π / n) * Real.sin (((j - 1 : ℕ) : ℝ) * π / n) := by
          have ha : ((j : ℝ) * π / n) = ((j - 1 : ℕ) : ℝ) * π / n + π / n := by
            rw [Nat.cast_sub h1j]; field_simp; ring
          have hb : (((j - 2 : ℕ) : ℝ) * π / n) = ((j - 1 : ℕ) : ℝ) * π / n - π / n := by
            rw [Nat.cast_sub h2j, Nat.cast_sub h1j]; field_simp; ring
          rw [ha, hb, Real.sin_add, Real.sin_sub]; ring
        by_cases hje2 : j = 2
        · rw [hje2] at htrig ⊢
          have hnot0 : ¬ (0 < 2 - 2 ∧ 2 - 2 < n) := by omega
          simp only [hnot0, ↓reduceIte]
          have : Real.sin (((2 - 2 : ℕ) : ℝ) * π / n) = 0 := by simp
          linarith
        · have h_j2 : 0 < j - 2 ∧ j - 2 < n := ⟨by omega, by omega⟩
          simp only [h_j2.1, h_j2.2, and_self, ↓reduceIte]
          linarith
      · by_cases hjn : j = n
        · rw [hjn]
          have h1n : 1 ≤ n := by omega
          have h2n : 2 ≤ n := hn
          have hne_n1 : n ≠ n + 1 := by omega
          have hne_1 : n ≠ 1 := by omega
          simp only [h2n, h1n, hne_n1, hne_1, ↓reduceIte, add_zero, mul_zero]
          rw [sinePoly_coeff, sinePoly_coeff, sinePoly_coeff]
          have h_n : ¬ (0 < n ∧ n < n) := by omega
          have h_n1 : 0 < n - 1 ∧ n - 1 < n := ⟨by omega, by omega⟩
          simp only [h_n, h_n1.1, h_n1.2, and_self, ↓reduceIte, add_zero]
          have htrig : Real.sin (((n - 2 : ℕ) : ℝ) * π / n) + Real.sin ((n : ℝ) * π / n) =
              2 * Real.cos (π / n) * Real.sin (((n - 1 : ℕ) : ℝ) * π / n) := by
            have ha : ((n : ℝ) * π / n) = ((n - 1 : ℕ) : ℝ) * π / n + π / n := by
              rw [Nat.cast_sub h1n]; field_simp; ring
            have hb : (((n - 2 : ℕ) : ℝ) * π / n) = ((n - 1 : ℕ) : ℝ) * π / n - π / n := by
              rw [Nat.cast_sub h2n, Nat.cast_sub h1n]; field_simp; ring
            rw [ha, hb, Real.sin_add, Real.sin_sub]; ring
          have hsinn : Real.sin ((n : ℝ) * π / n) = 0 := by
            rw [mul_div_cancel_left₀ π hn_ne, Real.sin_pi]
          by_cases hn2 : n = 2
          · rw [hn2] at htrig hsinn ⊢
            have hnot0 : ¬ (0 < 2 - 2 ∧ 2 - 2 < 2) := by omega
            simp only [hnot0, ↓reduceIte]
            have : Real.sin (((2 - 2 : ℕ) : ℝ) * π / 2) = 0 := by simp
            linarith
          · have h_n2 : 0 < n - 2 ∧ n - 2 < n := ⟨by omega, by omega⟩
            simp only [h_n2.1, h_n2.2, and_self, ↓reduceIte]
            linarith
        · by_cases hjn1 : j = n + 1
          · rw [hjn1]
            have h1 : 1 ≤ n + 1 := by omega
            have h2 : 2 ≤ n + 1 := by omega
            have hne1 : n + 1 ≠ 1 := by omega
            simp only [h2, h1, hne1, ↓reduceIte, add_zero, mul_one]
            rw [sinePoly_coeff, sinePoly_coeff, sinePoly_coeff]
            have h_a : 0 < n + 1 - 2 ∧ n + 1 - 2 < n := ⟨by omega, by omega⟩
            have h_b : ¬ (0 < n + 1 - 1 ∧ n + 1 - 1 < n) := by omega
            have h_c : ¬ (0 < n + 1 ∧ n + 1 < n) := by omega
            simp only [h_a.1, h_a.2, and_self, h_b, h_c, ↓reduceIte]
            have harg : ((n + 1 - 2 : ℕ) : ℝ) * π / (n : ℝ) = π - π / (n : ℝ) := by
              have : n + 1 - 2 = n - 1 := by omega
              rw [this, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
              field_simp
            rw [harg, Real.sin_pi_sub]; ring
          · have h1 : 1 ≤ j := by omega
            have h2 : 2 ≤ j := by omega
            simp only [h2, h1, hjn1, hj1, ↓reduceIte, add_zero, mul_zero]
            rw [sinePoly_coeff, sinePoly_coeff, sinePoly_coeff]
            have h_a : ¬ (0 < j - 2 ∧ j - 2 < n) := by omega
            have h_b : ¬ (0 < j - 1 ∧ j - 1 < n) := by omega
            have h_c : ¬ (0 < j ∧ j < n) := by omega
            simp only [h_a, h_b, h_c, ↓reduceIte]; ring

lemma quad_dvd_X_pow_add_one_top {n : ℕ} (hn : 2 ≤ n) :
    (X ^ 2 - C (2 * Real.cos (π / n)) * X + 1 : ℝ[X]) ∣ (X ^ n + 1) := by
  rw [X_pow_add_one_eq_prod hn]
  apply dvd_mul_of_dvd_right
  set i0 : Fin (n / 2) := ⟨n / 2 - 1, by omega⟩
  have ht : tNode0 n i0 = Real.cos (π / n) := by
    unfold tNode0
    dsimp only [i0]
    have h1 : 2 * (n / 2 - 1 - (n / 2 - 1)) + 1 = 1 := by omega
    rw [h1]; simp
  rw [← ht]
  exact Finset.dvd_prod_of_mem _ (Finset.mem_univ i0)

lemma circleRooted_quad_iff {a b : ℝ} (ha : 0 < a) :
    CircleRooted (C a * X ^ 2 + C b * X + C a : ℝ[X]) ↔ |b| ≤ 2 * a := by
  have hrew : (C a * X ^ 2 + C b * X + C a : ℝ[X]) =
      C a * (X ^ 2 - C (2 * (-b / (2 * a))) * X + 1) := by
    have ha' : a ≠ 0 := ne_of_gt ha
    ext j
    have h1 : C a * (X ^ 2 - C (2 * (-b / (2 * a))) * X + 1) =
        C a * X ^ 2 + C (-(a * (2 * (-b / (2 * a))))) * X + C a := by
      simp only [map_neg, map_mul]; ring
    rw [h1]
    have h2 : -(a * (2 * (-b / (2 * a)))) = b := by field_simp
    rw [h2]
  rw [hrew, circleRooted_C_mul_iff (ne_of_gt ha)]
  constructor
  · intro hcr
    by_contra hgt
    push Not at hgt
    set u : ℝ := -b / (2 * a)
    have hu_gt : 1 < |u| := by
      dsimp only [u]
      rw [abs_div, abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos ha]
      exact (one_lt_div (by positivity)).mpr hgt
    have hu2 : 0 < u ^ 2 - 1 := by
      have : 1 < u ^ 2 := by
        have h1 := sq_abs u
        nlinarith [abs_nonneg u]
      linarith
    set r : ℝ := u + Real.sqrt (u ^ 2 - 1)
    have hr_root : aeval (r : ℂ) (X ^ 2 - C (2 * u) * X + 1 : ℝ[X]) = 0 := by
      have hreal : r ^ 2 - 2 * u * r + 1 = 0 := by
        dsimp only [r]
        have hsq : Real.sqrt (u ^ 2 - 1) ^ 2 = u ^ 2 - 1 := Real.sq_sqrt (le_of_lt hu2)
        nlinarith
      have hc : ((r ^ 2 - 2 * u * r + 1 : ℝ) : ℂ) = 0 := by rw [hreal, Complex.ofReal_zero]
      simp only [map_add, map_sub, map_mul, map_pow, aeval_X, aeval_C, map_one, map_ofNat]
      push_cast at hc
      exact hc
    have hr_norm : ‖(r : ℂ)‖ = 1 := hcr (r : ℂ) hr_root
    rw [Complex.norm_real, Real.norm_eq_abs] at hr_norm
    -- Wait: r^2 = 1 implies r = ±1, so 0 = r^2 - 2ur + 1 = 2 - 2ur ⇒ u = ±1, contradicting |u| > 1!
    have hr2 : r ^ 2 = 1 := by rw [← sq_abs, hr_norm]; norm_num
    have hreal : r ^ 2 - 2 * u * r + 1 = 0 := by
      dsimp only [r]
      have hsq : Real.sqrt (u ^ 2 - 1) ^ 2 = u ^ 2 - 1 := Real.sq_sqrt (le_of_lt hu2)
      nlinarith
    have hur : u * r = 1 := by linarith
    have habs : |u| * |r| = 1 := by rw [← abs_mul, hur, abs_one]
    rw [hr_norm, mul_one] at habs
    linarith
  · intro hle
    apply quad_circleRooted_of_mem_Icc
    · rw [le_div_iff₀ (by positivity)]
      linarith [(abs_le.mp hle).2]
    · rw [div_le_iff₀ (by positivity)]
      linarith [(abs_le.mp hle).1]

lemma cn_sinePoly {n : ℕ} (hn : 3 ≤ n) :
    cn n (sinePoly n) = (1 / 2) * Real.tan (π / (2 * n)) := by
  have hn2 : 2 ≤ n := by omega
  have hcos_pos : 0 < Real.cos (π / n) := by
    apply Real.cos_pos_of_mem_Ioo
    refine ⟨by linarith [Real.pi_pos, show (0 : ℝ) < π / n by positivity], ?_⟩
    rw [div_lt_iff₀ (by positivity : (0 : ℝ) < n)]
    have : (3 : ℝ) ≤ n := by exact_mod_cast hn
    nlinarith [Real.pi_pos]
  have hsin_pos : 0 < Real.sin (π / n) := by
    apply Real.sin_pos_of_pos_of_lt_pi (by positivity)
    rw [div_lt_iff₀ (by positivity : (0 : ℝ) < n)]
    have : (3 : ℝ) ≤ n := by exact_mod_cast hn
    nlinarith [Real.pi_pos]
  have htan_eq : (1 / 2) * Real.tan (π / (2 * n)) = Real.sin (π / n) / (2 * (1 + Real.cos (π / n))) := by
    rw [Real.tan_eq_sin_div_cos]
    have h2 : π / (n : ℝ) = 2 * (π / (2 * n)) := by ring
    rw [h2, Real.sin_two_mul, Real.cos_two_mul]
    have hc : Real.cos (π / (2 * n)) ≠ 0 := by
      apply ne_of_gt
      apply Real.cos_pos_of_mem_Ioo
      refine ⟨by linarith [Real.pi_pos, show (0 : ℝ) < π / (2 * n) by positivity], ?_⟩
      rw [div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * n)]
      have : (3 : ℝ) ≤ n := by exact_mod_cast hn
      nlinarith [Real.pi_pos]
    field_simp
    ring
  rw [htan_eq]
  obtain ⟨H, hH⟩ := quad_dvd_X_pow_add_one_top hn2
  have hH_cr : CircleRooted H := by
    intro z hz
    have hz_xn : aeval z (X ^ n + 1 : ℝ[X]) = 0 := by rw [hH, map_mul, hz, mul_zero]
    rw [X_pow_add_one_eq_prod hn2] at hz_xn
    have hcr_xn : CircleRooted (C (1 : ℝ) * ((X + 1) ^ (n % 2) *
        ∏ i : Fin (n / 2), (X ^ 2 - C (2 * tNode0 n i) * X + 1))) :=
      circleRooted_of_prod_quad one_ne_zero (fun i => ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩)
    apply hcr_xn z
    rw [map_mul, aeval_C, map_one, one_mul]
    exact hz_xn
  have hH_ne : H ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hH
    have := congr_arg (fun q : ℝ[X] => q.eval 0) hH
    simp [show n ≠ 0 by omega] at this
  -- Factor pencil n (sinePoly n) α = H * (C α * X^2 + C (sin(π/n) - 2α cos(π/n)) * X + C α)
  have hfac : ∀ α : ℝ, pencil n (sinePoly n) α =
      H * (C α * X ^ 2 + C (Real.sin (π / n) - 2 * α * Real.cos (π / n)) * X + C α) := by
    intro α
    set Q : ℝ[X] := X ^ 2 - C (2 * Real.cos (π / n)) * X + 1
    have hQ_ne : Q ≠ 0 := by
      intro h0; rw [h0, zero_mul] at hH
      have := congr_arg (fun q : ℝ[X] => q.eval 0) hH
      simp [show n ≠ 0 by omega] at this
    apply mul_left_cancel₀ hQ_ne
    calc Q * pencil n (sinePoly n) α
        = Q * (C α * (X ^ n + 1) + sinePoly n) := rfl
      _ = C α * (Q * (X ^ n + 1)) + Q * sinePoly n := by ring
      _ = C α * (Q * (X ^ n + 1)) + C (Real.sin (π / n)) * X * (X ^ n + 1) := by
          rw [quad_mul_sinePoly hn2]
      _ = (X ^ n + 1) * (C α * Q + C (Real.sin (π / n)) * X) := by ring
      _ = Q * (H * (C α * X ^ 2 + C (Real.sin (π / n) - 2 * α * Real.cos (π / n)) * X + C α)) := by
          rw [hH]; dsimp only [Q]; simp only [map_sub, map_mul, map_ofNat]; ring
  have hcr_iff : ∀ α : ℝ, 0 < α →
      (CircleRooted (pencil n (sinePoly n) α) ↔
        Real.sin (π / n) / (2 * (1 + Real.cos (π / n))) ≤ α) := by
    intro α hα
    rw [hfac α]
    have hmul_cr : CircleRooted (H * (C α * X ^ 2 + C (Real.sin (π / n) - 2 * α * Real.cos (π / n)) * X + C α)) ↔
        CircleRooted (C α * X ^ 2 + C (Real.sin (π / n) - 2 * α * Real.cos (π / n)) * X + C α) := by
      constructor
      · intro h z hz; apply h z; rw [map_mul, hz, mul_zero]
      · intro h z hz
        rw [map_mul] at hz
        rcases mul_eq_zero.mp hz with h1 | h2
        · exact hH_cr z h1
        · exact h z h2
    rw [hmul_cr, circleRooted_quad_iff hα, abs_le]
    have h1cos : 0 < 1 + Real.cos (π / n) := by linarith
    have hcos_le1 : Real.cos (π / n) ≤ 1 := Real.cos_le_one _
    rw [div_le_iff₀ (by positivity)]
    constructor
    · intro ⟨_, hhi⟩; nlinarith
    · intro hle; constructor <;> nlinarith
  set c0 : ℝ := Real.sin (π / n) / (2 * (1 + Real.cos (π / n)))
  have hc0_pos : 0 < c0 := div_pos hsin_pos (by linarith)
  unfold cn
  have hset : {β : ℝ | 0 < β ∧ ∀ α : ℝ, β ≤ α → CircleRooted (pencil n (sinePoly n) α)} = Set.Ici c0 := by
    ext β
    simp only [Set.mem_ofPred_eq, Set.mem_Ici]
    constructor
    · rintro ⟨hβ, hcr⟩
      exact (hcr_iff β hβ).mp (hcr β le_rfl)
    · intro hle
      exact ⟨lt_of_lt_of_le hc0_pos hle, fun α hα =>
        (hcr_iff α (lt_of_lt_of_le (lt_of_lt_of_le hc0_pos hle) hα)).mpr (le_trans hle hα)⟩
  rw [hset, csInf_Ici]

lemma interlaceFun_sinePoly {n r : ℕ} (hn : 3 ≤ n) (hr : r ≤ n / 2) :
    interlaceFun n r (sinePoly n) =
      Real.sin (π / n) / (2 * (Real.cos (π / n) - cosNode n r)) := by
  have hn2 : 2 ≤ n := by omega
  have hne_diff : Real.cos (π / n) - cosNode n r ≠ 0 := by
    unfold cosNode
    intro heq
    have h1 : Real.cos (2 * π * r / n) = Real.cos (π / n) := by linarith
    have hn_pos : (0 : ℝ) < n := by positivity
    have hmem1 : 2 * π * (r : ℝ) / n ∈ Set.Icc 0 π := by
      refine ⟨by positivity, ?_⟩
      rw [div_le_iff₀ hn_pos]
      have : 2 * (r : ℝ) ≤ n := by exact_mod_cast (show 2 * r ≤ n by omega)
      nlinarith [Real.pi_pos]
    have hmem2 : π / (n : ℝ) ∈ Set.Icc 0 π := by
      refine ⟨by positivity, ?_⟩
      rw [div_le_iff₀ hn_pos]
      have : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
      nlinarith [Real.pi_pos]
    have hangle := Real.injOn_cos hmem1 hmem2 h1
    have hnat : (2 * r : ℕ) = 1 := by
      have hreal : (2 * (r : ℝ)) = 1 := by
        have := congr_arg (fun x => x * (n : ℝ) / π) hangle
        have hpi : π ≠ 0 := ne_of_gt Real.pi_pos
        have hn' : (n : ℝ) ≠ 0 := ne_of_gt hn_pos
        field_simp at this
        linarith
      exact_mod_cast hreal
    omega
  have hid := congr_arg (aeval (theta n ^ r)) (quad_mul_sinePoly hn2)
  rw [Polynomial.aeval_mul, Polynomial.aeval_mul, Polynomial.aeval_mul,
      Polynomial.aeval_C, Polynomial.aeval_X] at hid
  have hXn : aeval (theta n ^ r) (X ^ n + 1 : ℝ[X]) = 2 := by
    rw [map_add, map_pow, Polynomial.aeval_X, map_one, ← pow_mul, mul_comm r n, pow_mul,
        theta_pow_n (by omega), one_pow]; norm_num
  rw [hXn] at hid
  rw [theta_pow_eq] at hid
  rw [exp_quad_factor (Real.cos (π / n)) (2 * π * r / n)] at hid
  have hcos : Real.cos (2 * π * r / n) = cosNode n r := rfl
  rw [hcos, Complex.ofReal_sub] at hid
  have hexp_ne : Complex.exp (↑(2 * π * r / n) * Complex.I) ≠ 0 := Complex.exp_ne_zero _
  have hdiff_ne : ((cosNode n r : ℂ) - (Real.cos (π / n) : ℂ)) ≠ 0 := by
    rw [← Complex.ofReal_sub, ne_eq, Complex.ofReal_eq_zero]
    intro h; exact hne_diff (by linarith)
  have heval : aeval (theta n ^ r) (sinePoly n) =
      (((Real.sin (π / n) / (cosNode n r - Real.cos (π / n))) : ℝ) : ℂ) := by
    rw [theta_pow_eq]
    have h1 : 2 * ((cosNode n r : ℂ) - (Real.cos (π / n) : ℂ)) *
        aeval (Complex.exp (↑(2 * π * r / n) * Complex.I)) (sinePoly n) =
        2 * (Real.sin (π / n) : ℂ) := by
      apply mul_left_cancel₀ hexp_ne
      have hsin : (algebraMap ℝ ℂ) (Real.sin (π / n)) = (Real.sin (π / n) : ℂ) := rfl
      rw [hsin] at hid
      linear_combination hid
    have h2 : ((cosNode n r : ℂ) - (Real.cos (π / n) : ℂ)) *
        aeval (Complex.exp (↑(2 * π * r / n) * Complex.I)) (sinePoly n) =
        (Real.sin (π / n) : ℂ) := by
      have : (2 : ℂ) ≠ 0 := by norm_num
      apply mul_left_cancel₀ this
      linear_combination h1
    conv_rhs => rw [Complex.ofReal_div, Complex.ofReal_sub]
    exact eq_div_of_mul_eq hdiff_ne (by linear_combination h2)
  unfold interlaceFun
  rw [heval, Complex.ofReal_re]
  have hne2 : cosNode n r - Real.cos (π / n) ≠ 0 := fun h => hne_diff (by linarith)
  field_simp
  ring

lemma il_sinePoly {n : ℕ} (hn : 3 ≤ n) :
    il n (sinePoly n) = Real.sin (π / n) / (2 * (Real.cos (π / n) - Real.cos (2 * π / n))) := by
  have hn_pos : (0 : ℝ) < n := by positivity
  have hsin_pos : 0 < Real.sin (π / n) := by
    apply Real.sin_pos_of_pos_of_lt_pi (by positivity)
    rw [div_lt_iff₀ hn_pos]
    have : (3 : ℝ) ≤ n := by exact_mod_cast hn
    nlinarith [Real.pi_pos]
  have hcos1_lt : Real.cos (2 * π / n) < Real.cos (π / n) := by
    apply Real.strictAntiOn_cos
    · refine ⟨by positivity, ?_⟩
      rw [div_le_iff₀ hn_pos]
      have : (3 : ℝ) ≤ n := by exact_mod_cast hn
      nlinarith [Real.pi_pos]
    · refine ⟨by positivity, ?_⟩
      rw [div_le_iff₀ hn_pos]
      have : (3 : ℝ) ≤ n := by exact_mod_cast hn
      nlinarith [Real.pi_pos]
    · apply div_lt_div_of_pos_right _ hn_pos; linarith [Real.pi_pos]
  have h1_val : interlaceFun n 1 (sinePoly n) =
      Real.sin (π / n) / (2 * (Real.cos (π / n) - Real.cos (2 * π / n))) := by
    rw [interlaceFun_sinePoly hn (by omega)]
    unfold cosNode; simp
  have h1_pos : 0 < interlaceFun n 1 (sinePoly n) := by
    rw [h1_val]
    exact div_pos hsin_pos (by linarith)
  unfold il
  apply le_antisymm
  · rw [Finset.sup'_le_iff]
    intro r hr_mem
    have hr : r ≤ n / 2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr_mem)
    rw [interlaceFun_sinePoly hn hr]
    by_cases hr0 : r = 0
    · subst hr0
      rw [cosNode_zero]
      have hcos_lt1 : Real.cos (π / n) < 1 := by
        rw [← Real.cos_zero]
        apply Real.strictAntiOn_cos
        · exact ⟨le_rfl, le_of_lt Real.pi_pos⟩
        · refine ⟨by positivity, ?_⟩
          rw [div_le_iff₀ hn_pos]
          have : (3 : ℝ) ≤ n := by exact_mod_cast hn
          nlinarith [Real.pi_pos]
        · positivity
      have hneg : Real.sin (π / n) / (2 * (Real.cos (π / n) - 1)) < 0 :=
        div_neg_of_pos_of_neg hsin_pos (by linarith)
      linarith
    · have hr1 : 1 ≤ r := by omega
      have hle_cos : cosNode n r ≤ Real.cos (2 * π / n) := by
        have h := cosNode_antitone (by omega : 2 ≤ n) hr1 hr
        simpa [cosNode] using h
      apply div_le_div_of_nonneg_left (le_of_lt hsin_pos) (by linarith) (by linarith)
  · rw [← h1_val]
    exact Finset.le_sup' (fun k => interlaceFun n k (sinePoly n))
      (Finset.mem_range.mpr (by omega))

lemma be_sinePoly {n : ℕ} (hn : 3 ≤ n) : be n (sinePoly n) = targetBE n := by
  unfold be targetBE
  rw [il_sinePoly hn, cn_sinePoly hn]
  have hn_pos : (0 : ℝ) < n := by positivity
  have hcos_pos : 0 < Real.cos (π / n) := by
    apply Real.cos_pos_of_mem_Ioo
    refine ⟨by linarith [Real.pi_pos, show (0 : ℝ) < π / n by positivity], ?_⟩
    rw [div_lt_iff₀ hn_pos]
    have : (3 : ℝ) ≤ n := by exact_mod_cast hn
    nlinarith [Real.pi_pos]
  have hsin_pos : 0 < Real.sin (π / n) := by
    apply Real.sin_pos_of_pos_of_lt_pi (by positivity)
    rw [div_lt_iff₀ hn_pos]
    have : (3 : ℝ) ≤ n := by exact_mod_cast hn
    nlinarith [Real.pi_pos]
  have htan_eq : (1 / 2) * Real.tan (π / (2 * n)) = Real.sin (π / n) / (2 * (1 + Real.cos (π / n))) := by
    rw [Real.tan_eq_sin_div_cos]
    have h2 : π / (n : ℝ) = 2 * (π / (2 * n)) := by ring
    rw [h2, Real.sin_two_mul, Real.cos_two_mul]
    have hc : Real.cos (π / (2 * n)) ≠ 0 := by
      apply ne_of_gt
      apply Real.cos_pos_of_mem_Ioo
      refine ⟨by linarith [Real.pi_pos, show (0 : ℝ) < π / (2 * n) by positivity], ?_⟩
      rw [div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * n)]
      have : (3 : ℝ) ≤ n := by exact_mod_cast hn
      nlinarith [Real.pi_pos]
    field_simp
    ring
  rw [htan_eq]
  have hdiff_ne : Real.cos (π / n) - Real.cos (2 * π / n) ≠ 0 := by
    apply ne_of_gt
    have hlt : Real.cos (2 * π / n) < Real.cos (π / n) := by
      apply Real.strictAntiOn_cos
      · refine ⟨by positivity, ?_⟩
        rw [div_le_iff₀ hn_pos]
        have : (3 : ℝ) ≤ n := by exact_mod_cast hn
        nlinarith [Real.pi_pos]
      · refine ⟨by positivity, ?_⟩
        rw [div_le_iff₀ hn_pos]
        have : (3 : ℝ) ≤ n := by exact_mod_cast hn
        nlinarith [Real.pi_pos]
      · apply div_lt_div_of_pos_right _ hn_pos; linarith [Real.pi_pos]
    linarith
  have hsin_ne : Real.sin (π / n) ≠ 0 := ne_of_gt hsin_pos
  have h1c_ne : 1 + Real.cos (π / n) ≠ 0 := by linarith
  set c1 : ℝ := Real.cos (π / n)
  set c2 : ℝ := Real.cos (2 * π / n)
  set s1 : ℝ := Real.sin (π / n)
  field_simp
  ring

/-! ## Section 2: Lemma I.2 — Interlacing Envelope for Pencils with `cn(p) = 1` -/

/-- Sort an arbitrary tuple `u : Fin d → ℝ` into a monotone tuple `y : Fin d → ℝ` with the same
monic polynomial `∏ (X - y_j) = ∏ (X - u_j)`. -/
lemma exists_monotone_reordering {d : ℕ} (u : Fin d → ℝ) :
    ∃ y : Fin d → ℝ, Monotone y ∧
      (∀ j, ∃ i, y j = u i) ∧
      (∏ j : Fin d, (X - C (y j) : ℝ[X])) = ∏ i : Fin d, (X - C (u i)) := by
  let e : Fin d ≃ Fin d := Tuple.sort u
  refine ⟨u ∘ e, Tuple.monotone_sort u, fun j => ⟨e j, rfl⟩, ?_⟩
  exact Equiv.prod_comp e (fun i => (X - C (u i) : ℝ[X]))

/-- Count of roots strictly below `τ` in a factored polynomial `C c * ∏ (X - y_j)` equals the
count of `j` with `y j < τ`. -/
lemma countP_lt_roots_prod {d : ℕ} {c : ℝ} (hc : c ≠ 0) (y : Fin d → ℝ) (τ : ℝ) :
    Multiset.countP (fun x : ℝ => x < τ) (C c * ∏ j : Fin d, (X - C (y j) : ℝ[X])).roots =
      (Finset.univ.filter (fun j : Fin d => y j < τ)).card := by
  have hprod0 : (∏ j : Fin d, (X - C (y j) : ℝ[X])) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ => X_sub_C_ne_zero _
  rw [Polynomial.roots_C_mul _ hc, Polynomial.roots_prod _ _ hprod0]
  simp only [Polynomial.roots_X_sub_C, Multiset.bind_singleton]
  rw [Finset.card_filter]
  have hcard : ∀ s : Finset (Fin d),
      Multiset.countP (fun j : Fin d => y j < τ) s.val = ∑ j ∈ s, if y j < τ then 1 else 0 := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.insert_val_of_notMem ha, Multiset.countP_cons, Finset.sum_insert ha, ih]
      split_ifs <;> omega
  rw [Multiset.countP_map, ← Multiset.countP_eq_card_filter]
  exact hcard Finset.univ

/-- Lemma I.2 (Interlacing Envelope): for `p ∈ T(n) \ {0}` with `cn(p) = 1`, cancelling the common
roots of `q̃ = Dn + cosPoly n p` and `Dn` yields `1 ≤ d ≤ n / 2`, a strictly increasing subtuple
`τ : Fin d → ℝ` of `tNode0 n` (`-1 < τ_0 < ... < τ_{d-1} < 1`), and a sorted tuple
`y : Fin d → ℝ` in `[-1, 1]` such that:
1. For every `r ≤ n / 2`, `interlaceFun n r p - 1 = - ∏ j, ((v_r - y j) / (v_r - τ j))`;
2. `∀ k j, y j ≠ τ k`;
3. `L_k := #{j : y_j < τ_k} ∈ {k, k + 1}` (0-indexed: for `k : Fin d`, `k.1 ≤ L_k ≤ k.1 + 1`);
4. Consequently: `j > 0 → τ (j - 1) < y j` and `j + 1 < d → y j < τ (j + 1)`. -/
lemma interlacing_envelope {n : ℕ} (hn : 2 ≤ n) {p : ℝ[X]} (hp : p ∈ Tspace n) (hp0 : p ≠ 0)
    (hcn : cn n p = 1) :
    ∃ (d : ℕ) (hd : 1 ≤ d) (hdm : d ≤ n / 2)
      (emb : Fin d ↪o Fin (n / 2)) (y : Fin d → ℝ),
      Monotone y ∧
      (∀ j, -1 ≤ y j ∧ y j ≤ 1) ∧
      (∀ k j, y j ≠ tNode0 n (emb k)) ∧
      (C ((2 : ℝ) ^ (n / 2)) * ∏ i ∈ (Finset.univ.image emb)ᶜ, (X - C (tNode0 n i))) *
        (∏ j : Fin d, (X - C (y j))) = Dn n + cosPoly n p ∧
      (∀ r : ℕ, r ≤ n / 2 →
        interlaceFun n r p - 1 =
          - ∏ j : Fin d, ((cosNode n r - y j) / (cosNode n r - tNode0 n (emb j)))) ∧
      (∀ k : Fin d,
        k.1 ≤ (Finset.univ.filter (fun j : Fin d => y j < tNode0 n (emb k))).card ∧
        (Finset.univ.filter (fun j : Fin d => y j < tNode0 n (emb k))).card ≤ k.1 + 1) ∧
      (∀ j : Fin d, ∀ h : 0 < j.1, tNode0 n (emb ⟨j.1 - 1, by omega⟩) < y j) ∧
      (∀ j : Fin d, ∀ h : j.1 + 1 < d, y j < tNode0 n (emb ⟨j.1 + 1, h⟩)) := by
  set m := n / 2
  have h2m_ne : ((2 : ℝ) ^ m) ≠ 0 := pow_ne_zero m two_ne_zero
  set D0 : ℝ[X] := ∏ i : Fin m, (X - C (tNode0 n i))
  set q0 : ℝ[X] := C (((2 : ℝ) ^ m)⁻¹) * (Dn n + cosPoly n p)
  have hDn_eq : Dn n = C ((2 : ℝ) ^ m) * D0 := rfl
  have hq0_eq : Dn n + cosPoly n p = C ((2 : ℝ) ^ m) * q0 := by
    dsimp only [q0]
    rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ h2m_ne, map_one, one_mul]
  -- Split Fin m into S = {i | q0(t_i) ≠ 0} and Sᶜ = {i | q0(t_i) = 0}
  set S : Finset (Fin m) := Finset.univ.filter (fun i => q0.eval (tNode0 n i) ≠ 0)
  set d : ℕ := S.card
  set emb : Fin d ↪o Fin m := S.orderEmbOfFin rfl
  have himg : Finset.univ.image emb = S := by
    ext i
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨k, rfl⟩; exact Finset.orderEmbOfFin_mem S rfl k
    · intro hi
      have hrange : Set.range emb = (S : Set (Fin m)) := Finset.range_orderEmbOfFin S rfl
      have : i ∈ Set.range emb := by rw [hrange]; exact hi
      exact this
  set g : ℝ[X] := ∏ i ∈ Sᶜ, (X - C (tNode0 n i))
  set Dh : ℝ[X] := ∏ k : Fin d, (X - C (tNode0 n (emb k)))
  have hD0_fac : D0 = g * Dh := by
    dsimp only [D0, g, Dh]
    have hDh : (∏ k : Fin d, (X - C (tNode0 n (emb k)) : ℝ[X])) =
        ∏ i ∈ S, (X - C (tNode0 n i)) := by
      rw [← himg, Finset.prod_image (fun a _ b _ hab => emb.injective hab)]
    rw [hDh, Finset.prod_compl_mul_prod]
  have hg_dvd_q0 : g ∣ q0 := by
    dsimp only [g]
    apply Finset.prod_dvd_of_coprime
    · intro i _ j _ hij
      exact Polynomial.isCoprime_X_sub_C_of_isUnit_sub
        (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr ((tNode0_strictMono hn).injective.ne hij)))
    · intro i hi
      rw [Finset.mem_compl, Finset.mem_filter] at hi
      push Not at hi
      exact Polynomial.dvd_iff_isRoot.mpr (hi (Finset.mem_univ i))
  rcases hg_dvd_q0 with ⟨qh, hq0_fac⟩
  -- For every β ≥ 0, C(1+β)*Dn + cosPoly n p = C(2^m) * g * (qh + C β * Dh) has all roots in [-1, 1]
  have hP_fac : ∀ β : ℝ, 0 ≤ β →
      ∃ u : Fin d → ℝ, (∀ j, -1 ≤ u j ∧ u j ≤ 1) ∧
        qh + C β * Dh = C (1 + β) * ∏ j : Fin d, (X - C (u j)) := by
    intro β hβ
    have h1β_pos : 0 < 1 + β := by linarith
    have hcr : CircleRooted (pencil n p (1 + β)) :=
      circleRooted_pencil_of_ge_cn hn hp hp0 (by rw [hcn]; linarith)
    obtain ⟨w, hw_mem, hw_fac⟩ := (circleRooted_pencil_iff hn hp (ne_of_gt h1β_pos)).mp hcr
    have hEq : C ((2 : ℝ) ^ m) * (g * (qh + C β * Dh)) =
        C ((2 : ℝ) ^ m) * (C (1 + β) * ∏ i : Fin m, (X - C (w i))) := by
      have hlhs : C (1 + β) * Dn n + cosPoly n p = C ((2 : ℝ) ^ m) * (g * (qh + C β * Dh)) := by
        calc C (1 + β) * Dn n + cosPoly n p
            = (Dn n + cosPoly n p) + C β * Dn n := by simp only [map_add, map_one]; ring
          _ = C ((2 : ℝ) ^ m) * q0 + C β * (C ((2 : ℝ) ^ m) * D0) := by rw [hq0_eq, hDn_eq]
          _ = C ((2 : ℝ) ^ m) * (g * qh) + C β * (C ((2 : ℝ) ^ m) * (g * Dh)) := by
              rw [hq0_fac, hD0_fac]
          _ = C ((2 : ℝ) ^ m) * (g * (qh + C β * Dh)) := by ring
      rw [← hlhs, hw_fac, map_mul]; ring
    have hC2_ne : (C ((2 : ℝ) ^ m) : ℝ[X]) ≠ 0 := by rw [ne_eq, C_eq_zero]; exact h2m_ne
    have hcancel : g * (qh + C β * Dh) = C (1 + β) * ∏ i : Fin m, (X - C (w i)) :=
      mul_left_cancel₀ hC2_ne hEq
    -- Compare root multisets! g is monic with roots = image of tNode0 on Sᶜ
    have hprod_w_ne : (∏ i : Fin m, (X - C (w i) : ℝ[X])) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ => X_sub_C_ne_zero _
    have hg_ne : g ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => X_sub_C_ne_zero _
    have hPh_ne : qh + C β * Dh ≠ 0 := by
      intro h0; rw [h0, mul_zero] at hcancel
      have hC1β : (C (1 + β) : ℝ[X]) ≠ 0 := by rw [ne_eq, C_eq_zero]; exact ne_of_gt h1β_pos
      exact mul_ne_zero hC1β hprod_w_ne hcancel.symm
    have hroots_eq : g.roots + (qh + C β * Dh).roots = (Finset.univ.val).map w := by
      have h1 := congr_arg Polynomial.roots hcancel
      rw [Polynomial.roots_mul (mul_ne_zero hg_ne hPh_ne),
          Polynomial.roots_C_mul _ (ne_of_gt h1β_pos),
          Polynomial.roots_prod _ _ hprod_w_ne] at h1
      simpa only [Polynomial.roots_X_sub_C, Multiset.bind_singleton] using h1
    have hg_card : g.roots.card = Sᶜ.card := by
      dsimp only [g]
      rw [Polynomial.roots_prod _ _ hg_ne]
      simp [Polynomial.roots_X_sub_C]
    have hPh_card : (qh + C β * Dh).roots.card = d := by
      have h1 := congr_arg Multiset.card hroots_eq
      rw [Multiset.card_add, hg_card, Multiset.card_map, Finset.card_val, Finset.card_univ,
          Fintype.card_fin] at h1
      have hSc : Sᶜ.card = m - S.card := by rw [Finset.card_compl, Fintype.card_fin]
      have hSle : S.card ≤ m := by
        calc S.card ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_le_univ S
          _ = m := by simp
      omega
    have hPh_deg : (qh + C β * Dh).natDegree = d := by
      have h1 := congr_arg Polynomial.natDegree hcancel
      have hg_monic : g.Monic := Polynomial.monic_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)
      have hg_deg : g.natDegree = Sᶜ.card := by
        dsimp only [g]
        rw [Polynomial.natDegree_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)]
        simp
      have hw_deg : (C (1 + β) * ∏ i : Fin m, (X - C (w i) : ℝ[X])).natDegree = m := by
        rw [natDegree_C_mul (ne_of_gt h1β_pos),
            Polynomial.natDegree_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)]
        simp
      rw [Polynomial.natDegree_mul hg_ne hPh_ne, hg_deg, hw_deg] at h1
      have hSc : Sᶜ.card = m - S.card := by rw [Finset.card_compl, Fintype.card_fin]
      have hSle : S.card ≤ m := by
        calc S.card ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_le_univ S
          _ = m := by simp
      omega
    have hPh_lc : (qh + C β * Dh).leadingCoeff = 1 + β := by
      have h1 := congr_arg Polynomial.leadingCoeff hcancel
      have hg_monic : g.Monic := Polynomial.monic_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)
      have hw_monic : (∏ i : Fin m, (X - C (w i) : ℝ[X])).Monic :=
        Polynomial.monic_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)
      rw [leadingCoeff_mul, hg_monic.leadingCoeff, one_mul,
          leadingCoeff_mul, leadingCoeff_C, hw_monic.leadingCoeff, mul_one] at h1
      exact h1
    -- Extract tuple u : Fin d → ℝ from (qh + C β * Dh).roots
    set rlist : List ℝ := (qh + C β * Dh).roots.toList
    have hrlist_len : rlist.length = d := by
      rw [Multiset.length_toList, hPh_card]
    let u : Fin d → ℝ := fun j => rlist[j.1]'(by omega)
    have hu_mem : ∀ j, -1 ≤ u j ∧ u j ≤ 1 := by
      intro j
      have hmem1 : u j ∈ (qh + C β * Dh).roots := by
        rw [← Multiset.mem_toList]
        exact List.getElem_mem _
      have hmem2 : u j ∈ (Finset.univ.val).map w := by
        rw [← hroots_eq]; exact Multiset.mem_add.mpr (Or.inr hmem1)
      rw [Multiset.mem_map] at hmem2
      rcases hmem2 with ⟨i, _, hi⟩
      rw [← hi]; exact hw_mem i
    have hPh_prod : qh + C β * Dh = C (1 + β) * ∏ j : Fin d, (X - C (u j)) := by
      have hprod_roots := Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C (p := qh + C β * Dh)
        (by rw [hPh_card, hPh_deg])
      rw [hPh_lc] at hprod_roots
      rw [← hprod_roots]
      congr 1
      have hms : (qh + C β * Dh).roots = (Finset.univ.val).map u := by
        have h1 : Multiset.ofList rlist = (qh + C β * Dh).roots := Multiset.coe_toList _
        rw [← h1]
        have hlist : rlist = List.ofFn u := by
          apply List.ext_getElem (by simp [hrlist_len])
          intro k hk1 hk2
          simp [u]
        rw [hlist]
        have hfin : (Finset.univ.val : Multiset (Fin d)) = Multiset.ofList (List.finRange d) := rfl
        rw [hfin, Multiset.map_coe, List.ofFn_eq_map]
      rw [hms, Multiset.map_map]
      rfl
    exact ⟨u, hu_mem, hPh_prod⟩
  -- Check 1 ≤ d ≤ m (d = 0 would mean S = ∅ ⇒ q0 = g = D0 ⇒ cosPoly n p = 0 ⇒ p = 0)
  have hd : 1 ≤ d := by
    by_contra h0
    have hd0 : d = 0 := by omega
    have hDh1 : Dh = 1 := by
      dsimp only [Dh]
      exact Finset.prod_eq_one fun i _ => absurd i.2 (by omega)
    have hD0_g : D0 = g := by rw [hD0_fac, hDh1, mul_one]
    obtain ⟨u0, _, hqh_fac⟩ := hP_fac 0 le_rfl
    have hqh1 : qh = 1 := by
      rw [map_zero, zero_mul, add_zero, add_zero, map_one, one_mul] at hqh_fac
      rw [hqh_fac]
      exact Finset.prod_eq_one fun i _ => absurd i.2 (by omega)
    have hcos0 : cosPoly n p = 0 := by
      have h1 : Dn n + cosPoly n p = Dn n := by
        rw [hq0_eq, hq0_fac, hqh1, mul_one, ← hD0_g, ← hDn_eq]
      linear_combination h1
    exact hp0 ((cosPoly_eq_zero_iff hn hp).mp hcos0)
  have hdm : d ≤ m := by
    dsimp only [d, m]
    calc S.card ≤ (Finset.univ : Finset (Fin (n / 2))).card := Finset.card_le_univ S
      _ = n / 2 := by simp
  -- At β = 0, get sorted roots y : Fin d → ℝ in [-1, 1] of qh
  obtain ⟨u0, hu0_mem, hqh_fac0⟩ := hP_fac 0 le_rfl
  rw [map_zero, zero_mul, add_zero, add_zero, map_one, one_mul] at hqh_fac0
  obtain ⟨y, hy_mono, hy_perm, hy_prod⟩ := exists_monotone_reordering u0
  have hqh_y : qh = ∏ j : Fin d, (X - C (y j)) := by rw [hqh_fac0, hy_prod]
  have hy_mem : ∀ j, -1 ≤ y j ∧ y j ≤ 1 := fun j => by
    rcases hy_perm j with ⟨i, hi⟩; rw [hi]; exact hu0_mem i
  -- qh(t_emb k) ≠ 0 for all k : Fin d, so y j ≠ t_emb k for all k, j
  have hqh_ne : ∀ k : Fin d, qh.eval (tNode0 n (emb k)) ≠ 0 := by
    intro k hk
    have hmemS : emb k ∈ S := Finset.orderEmbOfFin_mem S rfl k
    have hq0_ne : q0.eval (tNode0 n (emb k)) ≠ 0 := (Finset.mem_filter.mp hmemS).2
    rw [hq0_fac, eval_mul, hk, mul_zero] at hq0_ne
    exact hq0_ne rfl
  have hy_ne_tau : ∀ k j : Fin d, y j ≠ tNode0 n (emb k) := by
    intro k j heq
    apply hqh_ne k
    rw [hqh_y, eval_prod_X_sub_C]
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by rw [heq, sub_self])
  -- Main invariance of L_k(β) on [0, ∞) via compactness + connectedness of Set.Ici 0!
  have hLk_bounds : ∀ k : Fin d,
      k.1 ≤ (Finset.univ.filter (fun j : Fin d => y j < tNode0 n (emb k))).card ∧
      (Finset.univ.filter (fun j : Fin d => y j < tNode0 n (emb k))).card ≤ k.1 + 1 := by
    intro k
    set τ := tNode0 n (emb k)
    have hτ_Ioo : -1 < τ ∧ τ < 1 := tNode0_mem_Ioo hn (emb k)
    let L : ℝ → ℕ := fun β => Multiset.countP (fun x : ℝ => x < τ) (qh + C β * Dh).roots
    -- For every β ≥ 0, (qh + C β * Dh)(τ) = qh(τ) ≠ 0
    have hP_eval_tau : ∀ β : ℝ, (qh + C β * Dh).eval τ = qh.eval τ := by
      intro β
      have hDh_tau : Dh.eval τ = 0 := by
        dsimp only [Dh]; rw [eval_prod_X_sub_C]
        exact Finset.prod_eq_zero (Finset.mem_univ k) (sub_self τ)
      rw [eval_add, eval_mul, hDh_tau, mul_zero, add_zero]
    -- Each level set A c = {β ≥ 0 | L β = c} is closed in ℝ!
    have hAc_closed : ∀ c : ℕ, IsClosed {β : ℝ | 0 ≤ β ∧ L β = c} := by
      intro c
      rw [← isSeqClosed_iff_isClosed]
      intro βseq β hmem hlim
      have hβ_nonneg : 0 ≤ β := ge_of_tendsto' hlim fun m => (hmem m).1
      refine ⟨hβ_nonneg, ?_⟩
      -- For each m, factor qh + C (βseq m) * Dh into c roots in [-1, τ] and (d-c) roots in [τ, 1]
      have hchoice : ∀ m, ∃ (a : Fin c → ℝ) (b : Fin (d - c) → ℝ),
          (∀ i, a i ∈ Set.Icc (-1 : ℝ) τ) ∧
          (∀ i, b i ∈ Set.Icc τ (1 : ℝ)) ∧
          qh + C (βseq m) * Dh = C (1 + βseq m) *
            ((∏ i : Fin c, (X - C (a i))) * ∏ i : Fin (d - c), (X - C (b i))) := by
        intro m
        obtain ⟨u, hu_mem, hfac⟩ := hP_fac (βseq m) (hmem m).1
        have h1β : 1 + βseq m ≠ 0 := by linarith [(hmem m).1]
        have hcnt : (Finset.univ.filter (fun j : Fin d => u j < τ)).card = c := by
          have hL := (hmem m).2
          dsimp only [L] at hL
          rw [hfac, countP_lt_roots_prod h1β u τ] at hL
          exact hL
        set Sl : Finset (Fin d) := Finset.univ.filter (fun j : Fin d => u j < τ)
        set Sr : Finset (Fin d) := Slᶜ
        have hSr_card : Sr.card = d - c := by
          have h1 : Sr.card = d - Sl.card := by dsimp only [Sr]; rw [Finset.card_compl, Fintype.card_fin]
          omega
        set el : Fin c ↪o Fin d := Sl.orderEmbOfFin hcnt
        set er : Fin (d - c) ↪o Fin d := Sr.orderEmbOfFin hSr_card
        refine ⟨fun i => u (el i), fun i => u (er i), ?_, ?_, ?_⟩
        · intro i
          have hm1 := Finset.orderEmbOfFin_mem Sl hcnt i
          have hlt := (Finset.mem_filter.mp hm1).2
          exact ⟨(hu_mem (el i)).1, le_of_lt hlt⟩
        · intro i
          have hm1 := Finset.orderEmbOfFin_mem Sr hSr_card i
          rw [Finset.mem_compl, Finset.mem_filter] at hm1
          push Not at hm1
          exact ⟨hm1 (Finset.mem_univ _), (hu_mem (er i)).2⟩
        · rw [hfac]
          congr 1
          have h1 : (∏ i : Fin c, (X - C (u (el i)) : ℝ[X])) = ∏ j ∈ Sl, (X - C (u j)) := by
            have himg_l : Finset.univ.image el = Sl := by
              ext j; simp only [Finset.mem_image, Finset.mem_univ, true_and]
              constructor
              · rintro ⟨i, rfl⟩; exact Finset.orderEmbOfFin_mem Sl hcnt i
              · intro hj
                have : j ∈ Set.range el := by rw [Finset.range_orderEmbOfFin]; exact hj
                exact this
            rw [← himg_l, Finset.prod_image (fun a _ b _ hab => el.injective hab)]
          have h2 : (∏ i : Fin (d - c), (X - C (u (er i)) : ℝ[X])) = ∏ j ∈ Sr, (X - C (u j)) := by
            have himg_r : Finset.univ.image er = Sr := by
              ext j; simp only [Finset.mem_image, Finset.mem_univ, true_and]
              constructor
              · rintro ⟨i, rfl⟩; exact Finset.orderEmbOfFin_mem Sr hSr_card i
              · intro hj
                have : j ∈ Set.range er := by rw [Finset.range_orderEmbOfFin]; exact hj
                exact this
            rw [← himg_r, Finset.prod_image (fun a _ b _ hab => er.injective hab)]
          rw [h1, h2, Finset.prod_mul_prod_compl]
      choose aseq bseq ha_mem hb_mem hfac_seq using hchoice
      have hc_le_d : c ≤ d := by
        obtain ⟨u, _, hfac⟩ := hP_fac (βseq 0) (hmem 0).1
        have h1β : 1 + βseq 0 ≠ 0 := by linarith [(hmem 0).1]
        have hL := (hmem 0).2
        dsimp only [L] at hL
        rw [hfac, countP_lt_roots_prod h1β u τ] at hL
        rw [← hL]
        calc (Finset.univ.filter (fun j : Fin d => u j < τ)).card
            ≤ (Finset.univ : Finset (Fin d)).card := Finset.card_filter_le _ _
          _ = d := by simp
      -- Compactness on [-1, τ]^c × [τ, 1]^{d-c}
      have hK_compact : IsCompact ((Set.pi Set.univ (fun _ : Fin c => Set.Icc (-1 : ℝ) τ)) ×ˢ
          (Set.pi Set.univ (fun _ : Fin (d - c) => Set.Icc τ (1 : ℝ)))) :=
        (isCompact_univ_pi fun _ => isCompact_Icc).prod (isCompact_univ_pi fun _ => isCompact_Icc)
      have hpair_mem : ∀ m, (aseq m, bseq m) ∈
          (Set.pi Set.univ (fun _ : Fin c => Set.Icc (-1 : ℝ) τ)) ×ˢ
          (Set.pi Set.univ (fun _ : Fin (d - c) => Set.Icc τ (1 : ℝ))) :=
        fun m => ⟨fun i _ => ha_mem m i, fun i _ => hb_mem m i⟩
      obtain ⟨⟨a, b⟩, ⟨ha, hb⟩, φ, hφ_mono, hφ_lim⟩ := hK_compact.tendsto_subseq hpair_mem
      have ha_lim : Tendsto (fun m => aseq (φ m)) atTop (𝓝 a) :=
        (continuous_fst.tendsto (a, b)).comp hφ_lim
      have hb_lim : Tendsto (fun m => bseq (φ m)) atTop (𝓝 b) :=
        (continuous_snd.tendsto (a, b)).comp hφ_lim
      have hfac_lim : qh + C β * Dh =
          C (1 + β) * ((∏ i : Fin c, (X - C (a i))) * ∏ i : Fin (d - c), (X - C (b i))) := by
        ext j
        have hl1 : Tendsto (fun m => (qh + C (βseq (φ m)) * Dh).coeff j) atTop
            (𝓝 ((qh + C β * Dh).coeff j)) := by
          simp only [coeff_add, coeff_C_mul]
          exact tendsto_const_nhds.add ((hlim.comp hφ_mono.tendsto_atTop).mul tendsto_const_nhds)
        have hl2 : Tendsto (fun m => (qh + C (βseq (φ m)) * Dh).coeff j) atTop
            (𝓝 ((C (1 + β) * ((∏ i : Fin c, (X - C (a i))) *
              ∏ i : Fin (d - c), (X - C (b i)))).coeff j)) := by
          simp_rw [hfac_seq, coeff_C_mul, coeff_mul]
          refine (tendsto_const_nhds.add (hlim.comp hφ_mono.tendsto_atTop)).mul ?_
          refine tendsto_finsetSum _ fun ab _ => ?_
          exact (((continuous_prod_linear_coeff ab.1).tendsto a).comp ha_lim).mul
            (((continuous_prod_linear_coeff ab.2).tendsto b).comp hb_lim)
        exact tendsto_nhds_unique hl1 hl2
      -- Since (qh + C β * Dh)(τ) = qh(τ) ≠ 0, all a i < τ and all b i > τ!
      have ha_lt : ∀ i : Fin c, a i < τ := by
        intro i
        have hle : a i ≤ τ := (ha i (Set.mem_univ i)).2
        refine lt_of_le_of_ne hle fun heq => hqh_ne k ?_
        rw [← hP_eval_tau β, hfac_lim, eval_mul, eval_mul, eval_prod_X_sub_C]
        rw [Finset.prod_eq_zero (Finset.mem_univ i) (by rw [heq, sub_self]), zero_mul, mul_zero]
      have hb_gt : ∀ i : Fin (d - c), τ < b i := by
        intro i
        have hge : τ ≤ b i := (hb i (Set.mem_univ i)).1
        refine lt_of_le_of_ne hge fun heq => hqh_ne k ?_
        rw [← hP_eval_tau β, hfac_lim, eval_mul, eval_mul, eval_prod_X_sub_C, eval_prod_X_sub_C]
        rw [Finset.prod_eq_zero (Finset.mem_univ i) (by rw [heq, sub_self]), mul_zero, mul_zero]
      -- Compute L β = c directly from hfac_lim!
      dsimp only [L]
      have h1β : 1 + β ≠ 0 := by linarith
      have hp1 : (∏ i : Fin c, (X - C (a i) : ℝ[X])) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun _ _ => X_sub_C_ne_zero _
      have hp2 : (∏ i : Fin (d - c), (X - C (b i) : ℝ[X])) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun _ _ => X_sub_C_ne_zero _
      rw [hfac_lim, Polynomial.roots_C_mul _ h1β, Polynomial.roots_mul (mul_ne_zero hp1 hp2),
          Multiset.countP_add]
      have hc1 : Multiset.countP (fun x : ℝ => x < τ) (∏ i : Fin c, (X - C (a i) : ℝ[X])).roots = c := by
        have h := countP_lt_roots_prod one_ne_zero a τ
        rw [map_one, one_mul] at h
        rw [h, Finset.filter_true_of_mem (fun i _ => ha_lt i), Finset.card_univ, Fintype.card_fin]
      have hc2 : Multiset.countP (fun x : ℝ => x < τ)
          (∏ i : Fin (d - c), (X - C (b i) : ℝ[X])).roots = 0 := by
        have h := countP_lt_roots_prod one_ne_zero b τ
        rw [map_one, one_mul] at h
        rw [h, Finset.filter_false_of_mem (fun i _ => not_lt_of_gt (hb_gt i)), Finset.card_empty]
      rw [hc1, hc2, add_zero]
    -- Connectedness of [0, ∞): L β = L 0 for all β ≥ 0!
    have hL_const : ∀ β : ℝ, 0 ≤ β → L β = L 0 := by
      intro β hβ
      set U : Set ℝ := {x : ℝ | 0 ≤ x ∧ L x = L 0}
      set V : Set ℝ := ⋃ c ∈ (Finset.range (d + 1)).erase (L 0), {x : ℝ | 0 ≤ x ∧ L x = c}
      have hU_cl : IsClosed U := hAc_closed (L 0)
      have hV_cl : IsClosed V :=
        Set.Finite.isClosed_biUnion (Finset.finite_toSet _) fun c _ => hAc_closed c
      have hcover : Set.Ici (0 : ℝ) ⊆ U ∪ V := by
        intro x hx
        by_cases hLx : L x = L 0
        · exact Or.inl ⟨hx, hLx⟩
        · right
          have hLx_le : L x ≤ d := by
            obtain ⟨u, _, hfac⟩ := hP_fac x hx
            have h1x : 1 + x ≠ 0 := by linarith [Set.mem_Ici.mp hx]
            dsimp only [L]
            rw [hfac, countP_lt_roots_prod h1x u τ]
            calc (Finset.univ.filter (fun j : Fin d => u j < τ)).card
                ≤ (Finset.univ : Finset (Fin d)).card := Finset.card_filter_le _ _
              _ = d := by simp
          exact Set.mem_biUnion (Finset.mem_erase.mpr ⟨hLx, Finset.mem_range.mpr (by omega)⟩) ⟨hx, rfl⟩
      have hdisj : Disjoint U V := by
        rw [Set.disjoint_left]
        rintro x ⟨_, h1⟩ hxV
        rcases Set.mem_iUnion₂.mp hxV with ⟨c, hc, _, h2⟩
        exact (Finset.mem_erase.mp hc).1 (h2.symm.trans h1)
      -- Connectedness of Set.Ici 0 implies Set.Ici 0 ∩ V = ∅
      have hconn := isPreconnected_Ici (a := (0 : ℝ))
      by_contra hne
      have hβV : β ∈ Set.Ici (0 : ℝ) ∩ V := by
        refine ⟨hβ, ?_⟩
        rcases hcover hβ with hU | hV
        · exact absurd hU.2 hne
        · exact hV
      have h0U : (0 : ℝ) ∈ Set.Ici (0 : ℝ) ∩ U := ⟨le_rfl, le_rfl, rfl⟩
      have hmeet := isPreconnected_closed_iff.mp hconn U V hU_cl hV_cl hcover ⟨0, h0U⟩ ⟨β, hβV⟩
      rcases hmeet with ⟨x, _, hxU, hxV⟩
      exact Set.disjoint_left.mp hdisj hxU hxV
    -- Large β asymptotics: for sufficiently large β, qh + C β * Dh has 1 root near each t_emb j!
    -- Choose η > 0 so intervals (t_emb j - η, t_emb j + η) are pairwise disjoint and inside (-1, 1)
    have hlarge : ∃ β : ℝ, 0 ≤ β ∧ k.1 ≤ L β ∧ L β ≤ k.1 + 1 := by
      -- Build explicit η > 0
      set pts : Fin (d + 2) → ℝ := fun idx =>
        if h0 : idx.1 = 0 then -1
        else if hd1 : idx.1 = d + 1 then 1
        else tNode0 n (emb ⟨idx.1 - 1, by omega⟩)
      have hpts_mono : StrictMono pts := by
        intro a b hab
        have hab' : a.1 < b.1 := hab
        dsimp only [pts]
        split_ifs with ha0 ha1 hb0 hb1
        all_goals try omega
        · linarith
        · exact (tNode0_mem_Ioo hn (emb ⟨b.1 - 1, by omega⟩)).1
        · exact (tNode0_mem_Ioo hn (emb ⟨a.1 - 1, by omega⟩)).2
        · exact (tNode0_strictMono hn) (emb.strictMono (Fin.mk_lt_mk.mpr (by omega)))
      set gaps : Finset ℝ := (Finset.univ : Finset (Fin (d + 1))).image
        (fun i => pts ⟨i.1 + 1, by omega⟩ - pts ⟨i.1, by omega⟩)
      have hgaps_ne : gaps.Nonempty := by
        refine ⟨pts ⟨1, by omega⟩ - pts ⟨0, by omega⟩,
          Finset.mem_image.mpr ⟨⟨0, by omega⟩, Finset.mem_univ _, rfl⟩⟩
      set δ : ℝ := gaps.min' hgaps_ne
      have hδ_pos : 0 < δ := by
        rw [Finset.lt_min'_iff]
        intro g hg
        rcases Finset.mem_image.mp hg with ⟨i, _, rfl⟩
        exact sub_pos.mpr (hpts_mono (Fin.mk_lt_mk.mpr (by omega)))
      set η : ℝ := δ / 3 with hη_def
      have hη_pos : 0 < η := by rw [hη_def]; linarith
      have hη_gap : ∀ i : Fin (d + 1), 3 * η ≤ pts ⟨i.1 + 1, by omega⟩ - pts ⟨i.1, by omega⟩ := by
        intro i
        have hmem : pts ⟨i.1 + 1, by omega⟩ - pts ⟨i.1, by omega⟩ ∈ gaps :=
          Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
        have hle : δ ≤ pts ⟨i.1 + 1, by omega⟩ - pts ⟨i.1, by omega⟩ := Finset.min'_le gaps _ hmem
        rw [hη_def]; linarith
      have hpts_mid : ∀ i : Fin d, pts ⟨i.1 + 1, by omega⟩ = tNode0 n (emb i) := by
        intro i; dsimp only [pts]
        simp only [Nat.succ_ne_zero, ↓reduceDIte, show i.1 + 1 ≠ d + 1 by omega]
        congr 1
      -- For every j : Fin d, Dh has opposite strict signs at τ_j - η and τ_j + η!
      have hDh_opp : ∀ j : Fin d,
          Dh.eval (tNode0 n (emb j) - η) * Dh.eval (tNode0 n (emb j) + η) < 0 := by
        intro j
        dsimp only [Dh]
        rw [eval_prod_X_sub_C, eval_prod_X_sub_C, ← Finset.prod_mul_distrib]
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
        have hj_neg : (tNode0 n (emb j) - η - tNode0 n (emb j)) *
            (tNode0 n (emb j) + η - tNode0 n (emb j)) < 0 := by
          have : (tNode0 n (emb j) - η - tNode0 n (emb j)) *
              (tNode0 n (emb j) + η - tNode0 n (emb j)) = -(η ^ 2) := by ring
          rw [this]; nlinarith
        have hrest_pos : 0 < ∏ i ∈ Finset.univ.erase j,
            ((tNode0 n (emb j) - η - tNode0 n (emb i)) *
              (tNode0 n (emb j) + η - tNode0 n (emb i))) := by
          apply Finset.prod_pos
          intro i hi
          have hij : i ≠ j := (Finset.mem_erase.mp hi).1
          have hdist : 3 * η ≤ |tNode0 n (emb j) - tNode0 n (emb i)| := by
            rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
            · have h1 : pts ⟨i.1 + 2, by omega⟩ ≤ pts ⟨j.1 + 1, by omega⟩ :=
                hpts_mono.monotone (Fin.mk_le_mk.mpr (by omega))
              have h2 := hη_gap ⟨i.1 + 1, by omega⟩
              rw [hpts_mid i] at h2; rw [hpts_mid j] at h1
              have hpos : 3 * η ≤ tNode0 n (emb j) - tNode0 n (emb i) := by linarith
              rw [abs_of_pos (by linarith)]; exact hpos
            · have h1 : pts ⟨j.1 + 2, by omega⟩ ≤ pts ⟨i.1 + 1, by omega⟩ :=
                hpts_mono.monotone (Fin.mk_le_mk.mpr (by omega))
              have h2 := hη_gap ⟨j.1 + 1, by omega⟩
              rw [hpts_mid j] at h2; rw [hpts_mid i] at h1
              have hneg : 3 * η ≤ tNode0 n (emb i) - tNode0 n (emb j) := by linarith
              rw [abs_of_neg (by linarith)]; linarith
          rcases le_or_gt 0 (tNode0 n (emb j) - tNode0 n (emb i)) with hnn | hneg
          · rw [abs_of_nonneg hnn] at hdist
            exact mul_pos (by linarith) (by linarith)
          · rw [abs_of_neg hneg] at hdist
            exact mul_pos_of_neg_of_neg (by linarith) (by linarith)
        exact mul_neg_of_neg_of_pos hj_neg hrest_pos
      -- Pick β > 0 large enough that for every j, |qh(τ_j ± η)| < β * |Dh(τ_j ± η)|!
      have hDh_ne_pm : ∀ j : Fin d,
          Dh.eval (tNode0 n (emb j) - η) ≠ 0 ∧ Dh.eval (tNode0 n (emb j) + η) ≠ 0 := by
        intro j
        have h := hDh_opp j
        constructor <;> intro hz <;> (rw [hz] at h; simp at h)
      set ratios : Finset ℝ := Finset.univ.image (fun j : Fin d =>
          max (|qh.eval (tNode0 n (emb j) - η)| / |Dh.eval (tNode0 n (emb j) - η)|)
              (|qh.eval (tNode0 n (emb j) + η)| / |Dh.eval (tNode0 n (emb j) + η)|))
      have hratios_ne : ratios.Nonempty := ⟨_, Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩⟩
      set β : ℝ := max 1 (ratios.max' hratios_ne + 1)
      have hβ_pos : 0 < β := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
      refine ⟨β, le_of_lt hβ_pos, ?_⟩
      -- For each j : Fin d, qh + C β * Dh has a root r j ∈ (τ_j - η, τ_j + η) by IVT!
      have hroot_j : ∀ j : Fin d, ∃ x : ℝ,
          tNode0 n (emb j) - η < x ∧ x < tNode0 n (emb j) + η ∧ (qh + C β * Dh).eval x = 0 := by
        intro j
        have hmem_r : max (|qh.eval (tNode0 n (emb j) - η)| / |Dh.eval (tNode0 n (emb j) - η)|)
            (|qh.eval (tNode0 n (emb j) + η)| / |Dh.eval (tNode0 n (emb j) + η)|) ∈ ratios :=
          Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩
        have hle_max : max (|qh.eval (tNode0 n (emb j) - η)| / |Dh.eval (tNode0 n (emb j) - η)|)
            (|qh.eval (tNode0 n (emb j) + η)| / |Dh.eval (tNode0 n (emb j) + η)|) < β :=
          lt_of_le_of_lt (Finset.le_max' ratios _ hmem_r)
            (lt_of_lt_of_le (by linarith) (le_max_right _ _))
        have h1 : |qh.eval (tNode0 n (emb j) - η)| < β * |Dh.eval (tNode0 n (emb j) - η)| := by
          have := lt_of_le_of_lt (le_max_left _ _) hle_max
          rwa [div_lt_iff₀ (abs_pos.mpr (hDh_ne_pm j).1)] at this
        have h2 : |qh.eval (tNode0 n (emb j) + η)| < β * |Dh.eval (tNode0 n (emb j) + η)| := by
          have := lt_of_le_of_lt (le_max_right _ _) hle_max
          rwa [div_lt_iff₀ (abs_pos.mpr (hDh_ne_pm j).2)] at this
        have hopp := hDh_opp j
        have hcont : ContinuousOn (fun x => (qh + C β * Dh).eval x)
            (Set.Icc (tNode0 n (emb j) - η) (tNode0 n (emb j) + η)) :=
          (qh + C β * Dh).continuous.continuousOn
        have hlo_lt_hi : tNode0 n (emb j) - η ≤ tNode0 n (emb j) + η := by linarith
        rcases lt_or_gt_of_ne (hDh_ne_pm j).1 with hDm_neg | hDm_pos
        · have hDp_pos : 0 < Dh.eval (tNode0 n (emb j) + η) := by nlinarith
          rw [abs_of_neg hDm_neg] at h1
          rw [abs_of_pos hDp_pos] at h2
          have hPm : (qh + C β * Dh).eval (tNode0 n (emb j) - η) < 0 := by
            rw [eval_add, eval_mul, eval_C]; linarith [(abs_lt.mp h1).2]
          have hPp : 0 < (qh + C β * Dh).eval (tNode0 n (emb j) + η) := by
            rw [eval_add, eval_mul, eval_C]; linarith [(abs_lt.mp h2).1]
          obtain ⟨x, hx, hx0⟩ := intermediate_value_Ioo hlo_lt_hi hcont ⟨hPm, hPp⟩
          exact ⟨x, hx.1, hx.2, hx0⟩
        · have hDp_neg : Dh.eval (tNode0 n (emb j) + η) < 0 := by nlinarith
          rw [abs_of_pos hDm_pos] at h1
          rw [abs_of_neg hDp_neg] at h2
          have hPm : 0 < (qh + C β * Dh).eval (tNode0 n (emb j) - η) := by
            rw [eval_add, eval_mul, eval_C]; linarith [(abs_lt.mp h1).1]
          have hPp : (qh + C β * Dh).eval (tNode0 n (emb j) + η) < 0 := by
            rw [eval_add, eval_mul, eval_C]; linarith [(abs_lt.mp h2).2]
          obtain ⟨x, hx, hx0⟩ := intermediate_value_Ioo' hlo_lt_hi hcont ⟨hPp, hPm⟩
          exact ⟨x, hx.1, hx.2, hx0⟩
      choose r hr_lo hr_hi hr_root using hroot_j
      -- The intervals (τ_j - η, τ_j + η) are strictly separated, so r is strictly increasing!
      have hr_strict : StrictMono r := by
        intro a b hab
        have h1 : pts ⟨a.1 + 2, by omega⟩ ≤ pts ⟨b.1 + 1, by omega⟩ :=
          hpts_mono.monotone (Fin.mk_le_mk.mpr (by omega))
        have h2 := hη_gap ⟨a.1 + 1, by omega⟩
        rw [hpts_mid a] at h2; rw [hpts_mid b] at h1
        linarith [hr_hi a, hr_lo b]
      -- Since qh + C β * Dh has degree d and leadingCoeff 1 + β, it equals C (1+β) * ∏ (X - r_j)!
      obtain ⟨uβ, _, hfacβ⟩ := hP_fac β (le_of_lt hβ_pos)
      have hPβ_deg : (qh + C β * Dh).natDegree = d := by
        rw [hfacβ, natDegree_C_mul (by linarith : 1 + β ≠ 0),
            Polynomial.natDegree_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)]
        simp
      have hPβ_lc : (qh + C β * Dh).leadingCoeff = 1 + β := by
        have hpm : (∏ j : Fin d, (X - C (uβ j) : ℝ[X])).Monic :=
          Polynomial.monic_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)
        rw [hfacβ, leadingCoeff_mul, leadingCoeff_C, hpm.leadingCoeff, mul_one]
      have hdvd_r : (∏ j : Fin d, (X - C (r j) : ℝ[X])) ∣ (qh + C β * Dh) := by
        apply Finset.prod_dvd_of_coprime
        · intro a _ b _ hab
          exact Polynomial.isCoprime_X_sub_C_of_isUnit_sub
            (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr (hr_strict.injective.ne hab)))
        · intro j _; exact Polynomial.dvd_iff_isRoot.mpr (hr_root j)
      rcases hdvd_r with ⟨Qβ, hQβ⟩
      have hrm : (∏ j : Fin d, (X - C (r j) : ℝ[X])).Monic :=
        Polynomial.monic_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)
      have hQβ0 : Qβ ≠ 0 := by
        intro h0; rw [h0, mul_zero] at hQβ
        have : (qh + C β * Dh).leadingCoeff = 0 := by rw [hQβ, leadingCoeff_zero]
        linarith
      have hQβ_deg : Qβ.natDegree = 0 := by
        have h1 := congr_arg Polynomial.natDegree hQβ
        rw [hPβ_deg, Polynomial.natDegree_mul hrm.ne_zero hQβ0,
            Polynomial.natDegree_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)] at h1
        simp at h1; omega
      have hPβ_r : qh + C β * Dh = C (1 + β) * ∏ j : Fin d, (X - C (r j)) := by
        have hlc := congr_arg Polynomial.leadingCoeff hQβ
        rw [hPβ_lc, leadingCoeff_mul, hrm.leadingCoeff, one_mul, Polynomial.leadingCoeff, hQβ_deg] at hlc
        rw [hQβ, Polynomial.eq_C_of_natDegree_eq_zero hQβ_deg, ← hlc, mul_comm]
      -- Compute L β: r j < τ for all j < k, and τ < r j for all j > k!
      have hr_lt_tau : ∀ j : Fin d, j.1 < k.1 → r j < τ := by
        intro j hjk
        have h1 : pts ⟨j.1 + 2, by omega⟩ ≤ pts ⟨k.1 + 1, by omega⟩ :=
          hpts_mono.monotone (Fin.mk_le_mk.mpr (by omega))
        have h2 := hη_gap ⟨j.1 + 1, by omega⟩
        rw [hpts_mid j] at h2; rw [hpts_mid k] at h1
        dsimp only [τ]; linarith [hr_hi j]
      have hr_gt_tau : ∀ j : Fin d, k.1 < j.1 → τ < r j := by
        intro j hkj
        have h1 : pts ⟨k.1 + 2, by omega⟩ ≤ pts ⟨j.1 + 1, by omega⟩ :=
          hpts_mono.monotone (Fin.mk_le_mk.mpr (by omega))
        have h2 := hη_gap ⟨k.1 + 1, by omega⟩
        rw [hpts_mid k] at h2; rw [hpts_mid j] at h1
        dsimp only [τ]; linarith [hr_lo j]
      dsimp only [L]
      rw [hPβ_r, countP_lt_roots_prod (by linarith : 1 + β ≠ 0) r τ]
      have hsub1 : (Finset.univ.filter (fun j : Fin d => j.1 < k.1)) ⊆
          (Finset.univ.filter (fun j : Fin d => r j < τ)) := by
        intro j hj
        rw [Finset.mem_filter] at hj ⊢
        exact ⟨Finset.mem_univ _, hr_lt_tau j hj.2⟩
      have hsub2 : (Finset.univ.filter (fun j : Fin d => r j < τ)) ⊆
          (Finset.univ.filter (fun j : Fin d => j.1 ≤ k.1)) := by
        intro j hj
        rw [Finset.mem_filter] at hj ⊢
        refine ⟨Finset.mem_univ _, ?_⟩
        by_contra hgt
        push Not at hgt
        linarith [hr_gt_tau j hgt, hj.2]
      have hcard_lt : (Finset.univ.filter (fun j : Fin d => j.1 < k.1)).card = k.1 := by
        have hbij : Finset.univ.filter (fun j : Fin d => j.1 < k.1) =
            (Finset.range k.1).attach.image (fun x => ⟨x.1, by have := Finset.mem_range.mp x.2; omega⟩) := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
            Finset.mem_attach]
          constructor
          · intro hj; exact ⟨⟨j.1, Finset.mem_range.mpr hj⟩, rfl⟩
          · rintro ⟨⟨x, hx⟩, hxj⟩
            have h1 : x < k.1 := Finset.mem_range.mp hx
            have h2 : j.1 = x := (congr_arg Fin.val hxj).symm
            omega
        rw [hbij, Finset.card_image_of_injective]
        · rw [Finset.card_attach, Finset.card_range]
        · intro a b hab; exact Subtype.ext (congr_arg Fin.val hab)
      have hcard_le : (Finset.univ.filter (fun j : Fin d => j.1 ≤ k.1)).card = k.1 + 1 := by
        have hbij : Finset.univ.filter (fun j : Fin d => j.1 ≤ k.1) =
            (Finset.range (k.1 + 1)).attach.image
              (fun x => ⟨x.1, by have := Finset.mem_range.mp x.2; omega⟩) := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
            Finset.mem_attach]
          constructor
          · intro hj; exact ⟨⟨j.1, Finset.mem_range.mpr (by omega)⟩, rfl⟩
          · rintro ⟨⟨x, hx⟩, hxj⟩
            have h1 : x < k.1 + 1 := Finset.mem_range.mp hx
            have h2 : j.1 = x := (congr_arg Fin.val hxj).symm
            omega
        rw [hbij, Finset.card_image_of_injective]
        · rw [Finset.card_attach, Finset.card_range]
        · intro a b hab; exact Subtype.ext (congr_arg Fin.val hab)
      exact ⟨by rw [← hcard_lt]; exact Finset.card_le_card hsub1,
             by rw [← hcard_le]; exact Finset.card_le_card hsub2⟩
    rcases hlarge with ⟨β, hβ, hlo, hhi⟩
    have hL0 : L 0 = (Finset.univ.filter (fun j : Fin d => y j < τ)).card := by
      dsimp only [L]
      rw [map_zero, zero_mul, add_zero, hqh_y]
      have h := countP_lt_roots_prod one_ne_zero y τ
      rwa [map_one, one_mul] at h
    rw [← hL0, ← hL_const β hβ]
    exact ⟨hlo, hhi⟩
  -- Deduce (2): τ_{j-1} < y_j (for j > 0) and y_j < τ_{j+1} (for j + 1 < d)
  have hlo_strict : ∀ j : Fin d, ∀ h : 0 < j.1, tNode0 n (emb ⟨j.1 - 1, by omega⟩) < y j := by
    intro j hj
    set k : Fin d := ⟨j.1 - 1, by omega⟩
    have hle := (hLk_bounds k).2
    by_contra hnot
    push Not at hnot
    have hlt : y j < tNode0 n (emb k) := lt_of_le_of_ne hnot (hy_ne_tau k j)
    have hsub : (Finset.univ.filter (fun i : Fin d => i.1 ≤ j.1)) ⊆
        (Finset.univ.filter (fun i : Fin d => y i < tNode0 n (emb k))) := by
      intro i hi
      rw [Finset.mem_filter] at hi ⊢
      exact ⟨Finset.mem_univ _, lt_of_le_of_lt (hy_mono (Fin.mk_le_mk.mpr hi.2)) hlt⟩
    have hcard_le : (Finset.univ.filter (fun i : Fin d => i.1 ≤ j.1)).card = j.1 + 1 := by
      have hbij : Finset.univ.filter (fun i : Fin d => i.1 ≤ j.1) =
          (Finset.range (j.1 + 1)).attach.image
            (fun x => ⟨x.1, by have := Finset.mem_range.mp x.2; omega⟩) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
          Finset.mem_attach]
        constructor
        · intro hi; exact ⟨⟨i.1, Finset.mem_range.mpr (by omega)⟩, rfl⟩
        · rintro ⟨⟨x, hx⟩, hxi⟩
          have h1 : x < j.1 + 1 := Finset.mem_range.mp hx
          have h2 : i.1 = x := (congr_arg Fin.val hxi).symm
          omega
      rw [hbij, Finset.card_image_of_injective]
      · rw [Finset.card_attach, Finset.card_range]
      · intro a b hab; exact Subtype.ext (congr_arg Fin.val hab)
    have h1 := Finset.card_le_card hsub
    rw [hcard_le] at h1
    have hk_val : k.1 = j.1 - 1 := rfl
    omega
  have hhi_strict : ∀ j : Fin d, ∀ h : j.1 + 1 < d, y j < tNode0 n (emb ⟨j.1 + 1, h⟩) := by
    intro j hj
    set k : Fin d := ⟨j.1 + 1, hj⟩
    have hge := (hLk_bounds k).1
    by_contra hnot
    push Not at hnot
    have hsub : (Finset.univ.filter (fun i : Fin d => y i < tNode0 n (emb k))) ⊆
        (Finset.univ.filter (fun i : Fin d => i.1 < j.1)) := by
      intro i hi
      rw [Finset.mem_filter] at hi ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      by_contra hge_ij
      push Not at hge_ij
      linarith [hy_mono (show j ≤ i from hge_ij), hi.2]
    have hcard_lt : (Finset.univ.filter (fun i : Fin d => i.1 < j.1)).card = j.1 := by
      have hbij : Finset.univ.filter (fun i : Fin d => i.1 < j.1) =
          (Finset.range j.1).attach.image
            (fun x => ⟨x.1, by have := Finset.mem_range.mp x.2; omega⟩) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
          Finset.mem_attach]
        constructor
        · intro hi; exact ⟨⟨i.1, Finset.mem_range.mpr hi⟩, rfl⟩
        · rintro ⟨⟨x, hx⟩, hxi⟩
          have h1 : x < j.1 := Finset.mem_range.mp hx
          have h2 : i.1 = x := (congr_arg Fin.val hxi).symm
          omega
      rw [hbij, Finset.card_image_of_injective]
      · rw [Finset.card_attach, Finset.card_range]
      · intro a b hab; exact Subtype.ext (congr_arg Fin.val hab)
    have h1 := Finset.card_le_card hsub
    rw [hcard_lt] at h1
    have hk_val : k.1 = j.1 + 1 := rfl
    omega
  -- Assemble all conclusions!
  refine ⟨d, hd, hdm, emb, y, hy_mono, hy_mem, hy_ne_tau, ?_, ?_, hLk_bounds, hlo_strict, hhi_strict⟩
  · rw [himg, mul_assoc, ← hqh_y, ← hq0_fac, ← hq0_eq]
  · intro r hr
    rw [interlaceFun_eq_neg_div_Dn hn hr hp]
    have hDn_ne := Dn_eval_cosNode_ne_zero hn hr
    have h1 : -(cosPoly n p).eval (cosNode n r) / (Dn n).eval (cosNode n r) - 1 =
        - ((Dn n + cosPoly n p).eval (cosNode n r) / (Dn n).eval (cosNode n r)) := by
      rw [eval_add]; field_simp; ring
    rw [h1]
    congr 1
    rw [hq0_eq, hq0_fac, hqh_y, hDn_eq, hD0_fac]
    simp only [eval_mul, eval_C, eval_prod_X_sub_C]
    have hg_ev_ne : g.eval (cosNode n r) ≠ 0 := by
      intro h0
      apply hDn_ne
      rw [hDn_eq, hD0_fac, eval_mul, eval_mul, h0, zero_mul, mul_zero]
    have hDh_ev_ne : Dh.eval (cosNode n r) ≠ 0 := by
      intro h0
      apply hDn_ne
      rw [hDn_eq, hD0_fac, eval_mul, eval_mul, h0, mul_zero, mul_zero]
    dsimp only [Dh] at hDh_ev_ne ⊢
    rw [eval_prod_X_sub_C] at hDh_ev_ne ⊢
    rw [Finset.prod_div_distrib]
    field_simp

/-! ## Section 3: Step 2 — Exact Upper Bound `be(p) ≤ targetBE n` and Uniqueness -/

/-- `x * cos x ≤ sin x` on `[0, π]`, hence `sin x / x` is antitone on `(0, π]`. -/
lemma mul_cos_le_sin {x : ℝ} (hx0 : 0 ≤ x) (hxpi : x ≤ π) : x * Real.cos x ≤ Real.sin x := by
  have hdiff : ∀ t ∈ Set.Icc (0 : ℝ) π,
      HasDerivAt (fun u => Real.sin u - u * Real.cos u) (t * Real.sin t) t := by
    intro t _
    have h1 : HasDerivAt Real.sin (Real.cos t) t := Real.hasDerivAt_sin t
    have h2 : HasDerivAt (fun u => u * Real.cos u) (1 * Real.cos t + t * (-Real.sin t)) t :=
      (hasDerivAt_id t).mul (Real.hasDerivAt_cos t)
    have h3 : HasDerivAt (fun u => Real.sin u - u * Real.cos u)
        (Real.cos t - (1 * Real.cos t + t * (-Real.sin t))) t := h1.sub h2
    convert h3 using 1
    ring
  have hmono : MonotoneOn (fun u => Real.sin u - u * Real.cos u) (Set.Icc 0 π) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 π)
    · exact (Real.continuous_sin.sub (continuous_id.mul Real.continuous_cos)).continuousOn
    · intro t ht; exact (hdiff t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [(hdiff t (interior_subset ht)).deriv]
      have ht' := interior_subset ht
      exact mul_nonneg ht'.1 (Real.sin_nonneg_of_nonneg_of_le_pi ht'.1 ht'.2)
  have h0 := hmono ⟨le_rfl, le_of_lt Real.pi_pos⟩ ⟨hx0, hxpi⟩ hx0
  simp at h0
  linarith

lemma sin_div_antitone {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) (hypi : y ≤ π) :
    Real.sin y / y ≤ Real.sin x / x := by
  have hmono : AntitoneOn (fun u => Real.sin u / u) (Set.Ioc 0 π) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ioc 0 π)
    · refine Real.continuous_sin.continuousOn.div continuousOn_id fun t ht => ne_of_gt ht.1
    · intro t ht
      have ht' := interior_subset ht
      have hd : HasDerivAt (fun u => Real.sin u / u)
          ((Real.cos t * t - Real.sin t * 1) / t ^ 2) t :=
        (Real.hasDerivAt_sin t).div (hasDerivAt_id t) (ne_of_gt ht'.1)
      exact hd.differentiableAt.differentiableWithinAt
    · intro t ht
      have ht' := interior_subset ht
      have hd : HasDerivAt (fun u => Real.sin u / u)
          ((Real.cos t * t - Real.sin t * 1) / t ^ 2) t :=
        (Real.hasDerivAt_sin t).div (hasDerivAt_id t) (ne_of_gt ht'.1)
      rw [hd.deriv]
      have hnum : Real.cos t * t - Real.sin t * 1 ≤ 0 := by
        linarith [mul_cos_le_sin (le_of_lt ht'.1) ht'.2]
      exact div_nonpos_of_nonpos_of_nonneg hnum (sq_nonneg t)
  exact hmono ⟨hx, le_trans hxy hypi⟩ ⟨lt_of_lt_of_le hx hxy, hypi⟩ hxy

lemma sin_sub_div_sin_mono {c φ₁ φ₂ : ℝ} (hc0 : 0 < c) (hcpi : c < π / 2)
    (h1 : 0 < φ₁) (h12 : φ₁ ≤ φ₂) (h2 : φ₂ < π) :
    Real.sin (φ₁ - c) / Real.sin φ₁ ≤ Real.sin (φ₂ - c) / Real.sin φ₂ := by
  have hs1 : 0 < Real.sin φ₁ := Real.sin_pos_of_pos_of_lt_pi h1 (lt_of_le_of_lt h12 h2)
  have hs2 : 0 < Real.sin φ₂ := Real.sin_pos_of_pos_of_lt_pi (lt_of_lt_of_le h1 h12) h2
  have hsc : 0 < Real.sin c := Real.sin_pos_of_pos_of_lt_pi hc0 (by linarith [Real.pi_pos])
  have hs12 : 0 ≤ Real.sin (φ₂ - φ₁) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have hdiff : Real.sin (φ₂ - c) / Real.sin φ₂ - Real.sin (φ₁ - c) / Real.sin φ₁ =
      Real.sin c * Real.sin (φ₂ - φ₁) / (Real.sin φ₁ * Real.sin φ₂) := by
    rw [Real.sin_sub φ₂ c, Real.sin_sub φ₁ c, Real.sin_sub φ₂ φ₁]
    field_simp
    ring
  have hnn : 0 ≤ Real.sin (φ₂ - c) / Real.sin φ₂ - Real.sin (φ₁ - c) / Real.sin φ₁ := by
    rw [hdiff]
    exact div_nonneg (mul_nonneg (le_of_lt hsc) hs12) (le_of_lt (mul_pos hs1 hs2))
  linarith

lemma one_sub_sq_div_two_le_cos {x : ℝ} (hx : 0 ≤ x) : 1 - x ^ 2 / 2 ≤ Real.cos x := by
  have hsin : ∀ t : ℝ, 0 ≤ t → Real.sin t ≤ t := fun t ht => Real.sin_le ht
  have hmono : MonotoneOn (fun u => Real.cos u - (1 - u ^ 2 / 2)) (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact (Real.continuous_cos.sub (continuous_const.sub ((continuous_pow 2).div_const 2))).continuousOn
    · intro t _
      exact ((Real.hasDerivAt_cos t).sub ((hasDerivAt_const t (1 : ℝ)).sub
        ((hasDerivAt_pow 2 t).div_const 2))).differentiableAt.differentiableWithinAt
    · intro t ht
      have hder : HasDerivAt (fun u => Real.cos u - (1 - u ^ 2 / 2)) (t - Real.sin t) t := by
        convert (Real.hasDerivAt_cos t).sub ((hasDerivAt_const t (1 : ℝ)).sub
          ((hasDerivAt_pow 2 t).div_const 2)) using 1
        ring
      rw [hder.deriv]
      linarith [hsin t (le_of_lt (by simpa [interior_Ici] using ht))]
  have h0 := hmono (show (0 : ℝ) ∈ Set.Ici 0 from le_rfl) hx hx
  simp at h0
  linarith

/-- Subcase A2 & B2 uniform strict bound: for `n ≥ 5`, `α = π / n`, and `4α ≤ φ ≤ π - α`,
`sin² φ / (4 sin(φ - α/2) sin(α/2) sin(φ - 3α/2) sin(3α/2)) < targetBE n`. -/
lemma subcase_A2_strict_bound {n : ℕ} (hn : 5 ≤ n) {φ : ℝ}
    (hφ_lo : 4 * (π / n) ≤ φ) (hφ_hi : φ ≤ π - π / n) :
    Real.sin φ ^ 2 /
      (4 * Real.sin (φ - (π / n) / 2) * Real.sin ((π / n) / 2) *
        Real.sin (φ - 3 * (π / n) / 2) * Real.sin (3 * (π / n) / 2)) < targetBE n := by
  set α : ℝ := π / n
  have hn_pos : (0 : ℝ) < n := by positivity
  have hα_pos : 0 < α := by positivity
  have hα_le : α ≤ π / 5 := by
    dsimp only [α]
    exact div_le_div_of_nonneg_left (le_of_lt Real.pi_pos) (by norm_num) (by exact_mod_cast hn)
  have hφ_pos : 0 < φ := by linarith
  have hφ_lt : φ < π := by linarith
  have hs_phi : 0 < Real.sin φ := Real.sin_pos_of_pos_of_lt_pi hφ_pos hφ_lt
  have hs_4 : 0 < Real.sin (4 * α) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hs_1 : 0 < Real.sin (φ - α / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hs_2 : 0 < Real.sin (φ - 3 * α / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hs_7 : 0 < Real.sin (7 * α / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hs_5 : 0 < Real.sin (5 * α / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hs_a2 : 0 < Real.sin (α / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hs_3a2 : 0 < Real.sin (3 * α / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hm1 : Real.sin (7 * α / 2) / Real.sin (4 * α) ≤ Real.sin (φ - α / 2) / Real.sin φ := by
    have h := sin_sub_div_sin_mono (c := α / 2) (by linarith) (by linarith) (by linarith) hφ_lo hφ_lt
    rwa [show 4 * α - α / 2 = 7 * α / 2 by ring] at h
  have hm2 : Real.sin (5 * α / 2) / Real.sin (4 * α) ≤ Real.sin (φ - 3 * α / 2) / Real.sin φ := by
    have h := sin_sub_div_sin_mono (c := 3 * α / 2) (by linarith) (by linarith) (by linarith) hφ_lo hφ_lt
    rwa [show 4 * α - 3 * α / 2 = 5 * α / 2 by ring] at h
  have hr1 : Real.sin (4 * α) / Real.sin (7 * α / 2) ≤ 8 / 7 := by
    have h := sin_div_antitone (x := 7 * α / 2) (y := 4 * α) (by linarith) (by linarith) (by linarith)
    rw [div_le_div_iff₀ (by linarith) (by linarith)] at h
    rw [div_le_iff₀ hs_7]
    have : (7 * α / 2) * (8 / 7) = 4 * α := by ring
    nlinarith
  have hr2 : Real.sin (4 * α) / Real.sin (5 * α / 2) ≤ 8 / 5 := by
    have h := sin_div_antitone (x := 5 * α / 2) (y := 4 * α) (by linarith) (by linarith) (by linarith)
    rw [div_le_div_iff₀ (by linarith) (by linarith)] at h
    rw [div_le_iff₀ hs_5]
    nlinarith
  have hprod_le : Real.sin φ ^ 2 / (4 * Real.sin (φ - α / 2) * Real.sin (φ - 3 * α / 2)) ≤ 16 / 35 := by
    have h1 : Real.sin φ / Real.sin (φ - α / 2) ≤ Real.sin (4 * α) / Real.sin (7 * α / 2) := by
      have := inv_anti₀ (div_pos hs_7 hs_4) hm1
      simpa only [inv_div] using this
    have h2 : Real.sin φ / Real.sin (φ - 3 * α / 2) ≤ Real.sin (4 * α) / Real.sin (5 * α / 2) := by
      have := inv_anti₀ (div_pos hs_5 hs_4) hm2
      simpa only [inv_div] using this
    have hrew : Real.sin φ ^ 2 / (4 * Real.sin (φ - α / 2) * Real.sin (φ - 3 * α / 2)) =
        (1 / 4) * (Real.sin φ / Real.sin (φ - α / 2)) * (Real.sin φ / Real.sin (φ - 3 * α / 2)) := by
      ring
    rw [hrew]
    have h3 : Real.sin φ / Real.sin (φ - α / 2) ≤ 8 / 7 := le_trans h1 hr1
    have h4 : Real.sin φ / Real.sin (φ - 3 * α / 2) ≤ 8 / 5 := le_trans h2 hr2
    have hnn1 : 0 ≤ Real.sin φ / Real.sin (φ - α / 2) := div_nonneg (le_of_lt hs_phi) (le_of_lt hs_1)
    have hnn2 : 0 ≤ Real.sin φ / Real.sin (φ - 3 * α / 2) := div_nonneg (le_of_lt hs_phi) (le_of_lt hs_2)
    nlinarith
  have hcos_gt : (16 : ℝ) / 35 < Real.cos α ^ 2 := by
    have hpi : π < 3.15 := Real.pi_lt_d2
    have hα_lt : α < 0.63 := by linarith
    have hc : 1 - α ^ 2 / 2 ≤ Real.cos α := one_sub_sq_div_two_le_cos (le_of_lt hα_pos)
    have hc_gt : (4 : ℝ) / 5 < Real.cos α := by nlinarith
    nlinarith
  rw [targetBE_eq_sin_form (by omega)]
  have hrew_target : Real.cos (π / n) ^ 2 / (Real.sin (3 * π / (2 * n)) * Real.sin (π / (2 * n))) =
      Real.cos α ^ 2 / (Real.sin (3 * α / 2) * Real.sin (α / 2)) := by
    dsimp only [α]
    have h1 : 3 * π / (2 * (n : ℝ)) = 3 * (π / n) / 2 := by ring
    have h2 : π / (2 * (n : ℝ)) = (π / n) / 2 := by ring
    rw [h1, h2]
  rw [hrew_target]
  have hrew_lhs : Real.sin φ ^ 2 /
      (4 * Real.sin (φ - α / 2) * Real.sin (α / 2) * Real.sin (φ - 3 * α / 2) * Real.sin (3 * α / 2)) =
      (Real.sin φ ^ 2 / (4 * Real.sin (φ - α / 2) * Real.sin (φ - 3 * α / 2))) /
        (Real.sin (3 * α / 2) * Real.sin (α / 2)) := by
    ring
  rw [hrew_lhs]
  exact div_lt_div_of_pos_right (lt_of_le_of_lt hprod_le hcos_gt) (mul_pos hs_3a2 hs_a2)

/-- Elementary telescoping products over `Finset.Ico`. -/
lemma prod_Ico_div_succ {a b : ℕ} (hab : a ≤ b) {f : ℕ → ℝ} (hf : ∀ k, a ≤ k → k ≤ b → f k ≠ 0) :
    (∏ k ∈ Finset.Ico a b, (f k / f (k + 1))) = f a / f b := by
  induction b with
  | zero =>
    have ha : a = 0 := by omega
    subst ha; simp [hf 0 le_rfl le_rfl]
  | succ b ih =>
    rcases eq_or_lt_of_le hab with rfl | hlt
    · simp [hf (b + 1) le_rfl le_rfl]
    · have hab' : a ≤ b := by omega
      rw [Finset.prod_Ico_succ_top hab', ih hab' (fun k h1 h2 => hf k h1 (by omega))]
      have hfb : f b ≠ 0 := hf b hab' (by omega)
      field_simp

lemma prod_Ico_succ_div {a b : ℕ} (hab : a ≤ b) {f : ℕ → ℝ} (hf : ∀ k, a ≤ k → k ≤ b → f k ≠ 0) :
    (∏ k ∈ Finset.Ico a b, (f (k + 1) / f k)) = f b / f a := by
  induction b with
  | zero =>
    have ha : a = 0 := by omega
    subst ha; simp [hf 0 le_rfl le_rfl]
  | succ b ih =>
    rcases eq_or_lt_of_le hab with rfl | hlt
    · simp [hf (b + 1) le_rfl le_rfl]
    · have hab' : a ≤ b := by omega
      rw [Finset.prod_Ico_succ_top hab', ih hab' (fun k h1 h2 => hf k h1 (by omega))]
      have hfb : f b ≠ 0 := hf b hab' (by omega)
      field_simp

lemma coeff_comp_neg_X_aux (p : ℝ[X]) (j : ℕ) : (p.comp (-X)).coeff j = (-1 : ℝ) ^ j * p.coeff j := by
  induction p using Polynomial.induction_on' with
  | add p q ihp ihq => rw [Polynomial.add_comp, coeff_add, coeff_add, ihp, ihq]; ring
  | monomial k a =>
    have hrew : C a * (X ^ k * (-1 : ℝ[X]) ^ k) = C (a * (-1 : ℝ) ^ k) * X ^ k := by
      rw [map_mul, map_pow, map_neg, map_one]; ring
    rw [Polynomial.monomial_comp, neg_pow, mul_comm ((-1 : ℝ[X]) ^ k) (X ^ k), hrew,
        Polynomial.C_mul_X_pow_eq_monomial, coeff_monomial, coeff_monomial]
    split_ifs with h
    · subst h; ring
    · ring

/-- Helper: `p.comp (-X)` for even `n` preserves `Tspace n`, `cn`, `il`, and `be`. -/
lemma comp_neg_X_mem_Tspace {n : ℕ} (heven : Even n) {p : ℝ[X]} (hp : p ∈ Tspace n) :
    p.comp (-X) ∈ Tspace n := by
  have hcoeff := coeff_comp_neg_X_aux p
  refine ⟨fun j hj => ?_, fun j hj1 hj2 => ?_⟩
  · rw [hcoeff, hp.1 j hj, mul_zero]
  · rw [hcoeff, hcoeff, hp.2 j hj1 hj2]
    rcases heven with ⟨k, rfl⟩
    have hpow : (-1 : ℝ) ^ (k + k - j) = (-1 : ℝ) ^ j := by
      have h1 : (k + k - j) + j = 2 * k := by omega
      have h2 : (-1 : ℝ) ^ (k + k - j) * (-1 : ℝ) ^ j = 1 := by
        rw [← pow_add, h1, pow_mul]; norm_num
      have h3 : (-1 : ℝ) ^ j * (-1 : ℝ) ^ j = 1 := by rw [← pow_add, ← two_mul, pow_mul]; norm_num
      have hne : (-1 : ℝ) ^ j ≠ 0 := pow_ne_zero j (by norm_num)
      exact mul_right_cancel₀ hne (h2.trans h3.symm)
    rw [hpow]

lemma circleRooted_comp_neg_X_iff (f : ℝ[X]) : CircleRooted (f.comp (-X)) ↔ CircleRooted f := by
  have haeval : ∀ z : ℂ, aeval z (f.comp (-X)) = aeval (-z) f := by
    intro z
    rw [Polynomial.aeval_comp, map_neg, aeval_X]
  constructor
  · intro h z hz
    have := h (-z) (by rw [haeval, neg_neg]; exact hz)
    rwa [norm_neg] at this
  · intro h z hz
    rw [haeval] at hz
    have := h (-z) hz
    rwa [norm_neg] at this

lemma cn_comp_neg_X {n : ℕ} (heven : Even n) (p : ℝ[X]) :
    cn n (p.comp (-X)) = cn n p := by
  unfold cn
  congr 1
  ext β
  simp only [Set.mem_ofPred_eq]
  have hpen : ∀ α : ℝ, pencil n (p.comp (-X)) α = (pencil n p α).comp (-X) := by
    intro α
    unfold pencil
    rw [Polynomial.add_comp, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.add_comp,
        Polynomial.pow_comp, Polynomial.X_comp, Polynomial.one_comp, neg_pow]
    rcases heven with ⟨k, rfl⟩
    have h1 : (-1 : ℝ[X]) ^ (k + k) = 1 := by
      rw [← two_mul, pow_mul]; norm_num
    rw [h1, one_mul]
  simp_rw [hpen, circleRooted_comp_neg_X_iff]

lemma il_comp_neg_X {n : ℕ} (hn : 2 ≤ n) (heven : Even n) {p : ℝ[X]} (hp : p ∈ Tspace n) :
    il n (p.comp (-X)) = il n p := by
  have hI : ∀ r : ℕ, r ≤ n / 2 → interlaceFun n r (p.comp (-X)) = interlaceFun n (n / 2 - r) p := by
    intro r hr
    unfold interlaceFun
    rw [Polynomial.aeval_comp, map_neg, aeval_X]
    have hneg : -(theta n ^ r) = theta n ^ (n / 2 + r) := by
      rw [theta_pow_eq, theta_pow_eq]
      have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rcases heven with ⟨k, rfl⟩
      have h2k : (k + k) / 2 = k := by omega
      rw [h2k]
      have harg : (2 * π * ((k + r : ℕ) : ℝ) / ((k + k : ℕ) : ℝ) : ℝ) =
          π + 2 * π * (r : ℝ) / ((k + k : ℕ) : ℝ) := by
        have hk_ne : (k : ℝ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
        push_cast; field_simp; ring
      rw [harg, Complex.ofReal_add, add_mul, Complex.exp_add, Complex.exp_pi_mul_I]
      ring
    rw [hneg]
    have hsym : interlaceFun n (n / 2 + r) p = interlaceFun n (n / 2 - r) p := by
      have h1 := interlaceFun_symm hn (r := n / 2 + r) (by rcases heven with ⟨k, rfl⟩; omega) hp
      have h2 : n - (n / 2 + r) = n / 2 - r := by rcases heven with ⟨k, rfl⟩; omega
      rw [h2] at h1
      exact h1.symm
    exact hsym
  unfold il
  apply le_antisymm
  · rw [Finset.sup'_le_iff]
    intro r hr_mem
    have hr : r ≤ n / 2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr_mem)
    rw [hI r hr]
    exact Finset.le_sup' (fun k => interlaceFun n k p) (Finset.mem_range.mpr (by omega))
  · rw [Finset.sup'_le_iff]
    intro r hr_mem
    have hr : r ≤ n / 2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr_mem)
    have hsub : n / 2 - (n / 2 - r) = r := by omega
    rw [← hsub, ← hI (n / 2 - r) (by omega)]
    exact Finset.le_sup' (fun k => interlaceFun n k (p.comp (-X))) (Finset.mem_range.mpr (by omega))

lemma be_comp_neg_X {n : ℕ} (hn : 2 ≤ n) (heven : Even n) {p : ℝ[X]} (hp : p ∈ Tspace n) :
    be n (p.comp (-X)) = be n p := by
  unfold be
  rw [il_comp_neg_X hn heven hp, cn_comp_neg_X heven p]

/-- Helper: monotonicity and strict monotonicity of a positive `Finset.Ico` product. -/
private lemma prod_Ico_le_strict (a b : ℕ) (f g : ℕ → ℝ)
    (hf_pos : ∀ k ∈ Finset.Ico a b, 0 < f k)
    (hfg : ∀ k ∈ Finset.Ico a b, f k ≤ g k) :
    (∏ k ∈ Finset.Ico a b, f k) ≤ (∏ k ∈ Finset.Ico a b, g k) ∧
    ((∃ k ∈ Finset.Ico a b, f k < g k) →
      (∏ k ∈ Finset.Ico a b, f k) < (∏ k ∈ Finset.Ico a b, g k)) := by
  have hle : ∀ s : Finset ℕ, (∀ k ∈ s, 0 < f k) → (∀ k ∈ s, f k ≤ g k) →
      (∏ k ∈ s, f k) ≤ (∏ k ∈ s, g k) := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro _ _; simp
    | insert x s hx ih =>
      intro hp hle'
      rw [Finset.prod_insert hx, Finset.prod_insert hx]
      exact mul_le_mul (hle' x (Finset.mem_insert_self x s))
        (ih (fun k hk => hp k (Finset.mem_insert_of_mem hk))
            (fun k hk => hle' k (Finset.mem_insert_of_mem hk)))
        (Finset.prod_nonneg fun k hk => le_of_lt (hp k (Finset.mem_insert_of_mem hk)))
        (le_trans (le_of_lt (hp x (Finset.mem_insert_self x s))) (hle' x (Finset.mem_insert_self x s)))
  refine ⟨hle _ hf_pos hfg, ?_⟩
  rintro ⟨k0, hk0, hlt⟩
  rw [← Finset.mul_prod_erase _ f hk0, ← Finset.mul_prod_erase _ g hk0]
  have hrest_pos : 0 < ∏ k ∈ (Finset.Ico a b).erase k0, f k :=
    Finset.prod_pos fun k hk => hf_pos k (Finset.mem_of_mem_erase hk)
  have hrest_le : ∏ k ∈ (Finset.Ico a b).erase k0, f k ≤
      ∏ k ∈ (Finset.Ico a b).erase k0, g k :=
    hle _ (fun k hk => hf_pos k (Finset.mem_of_mem_erase hk))
          (fun k hk => hfg k (Finset.mem_of_mem_erase hk))
  calc f k0 * ∏ k ∈ (Finset.Ico a b).erase k0, f k
      < g k0 * ∏ k ∈ (Finset.Ico a b).erase k0, f k := mul_lt_mul_of_pos_right hlt hrest_pos
    _ ≤ g k0 * ∏ k ∈ (Finset.Ico a b).erase k0, g k :=
        mul_le_mul_of_nonneg_left hrest_le (le_of_lt (lt_trans (hf_pos k0 hk0) hlt))

/-- Shared trig comparison for Subcases A1 (`m = 2r ≥ 4`) and B1 (`m = k0 ≥ 3`). -/
private lemma cos_sq_div_sin_lt_targetBE {n m : ℕ} (hn : 3 ≤ n) (hm_lo : 3 ≤ m) (hm_hi : m + 1 ≤ n) :
    Real.cos ((m : ℝ) * (π / n) / 2) ^ 2 /
      (Real.sin (((m : ℝ) - 1 / 2) * (π / n)) * Real.sin ((π / n) / 2)) < targetBE n := by
  set α : ℝ := π / n
  have hn_pos : (0 : ℝ) < n := by positivity
  have hα_pos : 0 < α := by positivity
  rw [targetBE_eq_sin_form hn]
  have hrew : Real.cos (π / n) ^ 2 / (Real.sin (3 * π / (2 * n)) * Real.sin (π / (2 * n))) =
      Real.cos α ^ 2 / (Real.sin (3 * α / 2) * Real.sin (α / 2)) := by
    dsimp only [α]
    have h1 : 3 * π / (2 * (n : ℝ)) = 3 * (π / n) / 2 := by ring
    have h2 : π / (2 * (n : ℝ)) = (π / n) / 2 := by ring
    rw [h1, h2]
  rw [hrew]
  have hcos_pos_k : 0 < Real.cos ((m : ℝ) * α / 2) := by
    apply Real.cos_pos_of_mem_Ioo
    refine ⟨by linarith [Real.pi_pos, show (0 : ℝ) < (m : ℝ) * α / 2 by positivity], ?_⟩
    dsimp only [α]
    rw [div_lt_iff₀ (by norm_num : (0 : ℝ) < 2), mul_div_assoc', div_lt_iff₀ hn_pos]
    have : (m : ℝ) < n := by exact_mod_cast (show m < n by omega)
    nlinarith [Real.pi_pos]
  have hcos_lt : Real.cos ((m : ℝ) * α / 2) < Real.cos α := by
    apply Real.strictAntiOn_cos
    · refine ⟨by positivity, ?_⟩
      dsimp only [α]; rw [div_le_iff₀ hn_pos]
      have : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
      nlinarith [Real.pi_pos]
    · refine ⟨by positivity, ?_⟩
      dsimp only [α]; rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 2), mul_div_assoc', div_le_iff₀ hn_pos]
      have : (m : ℝ) ≤ 2 * n := by exact_mod_cast (show m ≤ 2 * n by omega)
      nlinarith [Real.pi_pos]
    · have : (3 : ℝ) ≤ m := by exact_mod_cast hm_lo
      nlinarith
  have hcos_sq_lt : Real.cos ((m : ℝ) * α / 2) ^ 2 < Real.cos α ^ 2 := by nlinarith
  have hsin_ge : Real.sin (3 * α / 2) ≤ Real.sin (((m : ℝ) - 1 / 2) * α) := by
    have hlo_3 : 3 * α / 2 ≤ ((m : ℝ) - 1 / 2) * α := by
      have : (3 : ℝ) ≤ m := by exact_mod_cast hm_lo
      nlinarith
    have hhi_3 : ((m : ℝ) - 1 / 2) * α ≤ π - 3 * α / 2 := by
      dsimp only [α]
      have hle : (m : ℝ) + 1 ≤ n := by exact_mod_cast hm_hi
      have : ((m : ℝ) - 1 / 2) * (π / n) + 3 * (π / n) / 2 = ((m : ℝ) + 1) * (π / n) := by ring
      have hle2 : ((m : ℝ) + 1) * (π / n) ≤ π := by
        rw [mul_div_assoc', div_le_iff₀ hn_pos]
        nlinarith [Real.pi_pos]
      linarith
    have h3a_le : 3 * α / 2 ≤ π / 2 := by
      dsimp only [α]; rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 2), mul_div_assoc', div_le_iff₀ hn_pos]
      have : (3 : ℝ) ≤ n := by exact_mod_cast hn
      nlinarith [Real.pi_pos]
    by_cases hhalf : ((m : ℝ) - 1 / 2) * α ≤ π / 2
    · exact Real.strictMonoOn_sin.monotoneOn
        ⟨by linarith [Real.pi_pos], h3a_le⟩ ⟨by linarith [Real.pi_pos], hhalf⟩ hlo_3
    · push Not at hhalf
      rw [← Real.sin_pi_sub (((m : ℝ) - 1 / 2) * α)]
      exact Real.strictMonoOn_sin.monotoneOn
        ⟨by linarith [Real.pi_pos], h3a_le⟩ ⟨by linarith [Real.pi_pos], by linarith⟩ (by linarith)
  have hs3_pos : 0 < Real.sin (3 * α / 2) := by
    apply Real.sin_pos_of_pos_of_lt_pi (by linarith)
    dsimp only [α]; rw [div_lt_iff₀ (by norm_num : (0 : ℝ) < 2), mul_div_assoc', div_lt_iff₀ hn_pos]
    have : (3 : ℝ) ≤ n := by exact_mod_cast hn
    nlinarith [Real.pi_pos]
  have hsa_pos : 0 < Real.sin (α / 2) := by
    apply Real.sin_pos_of_pos_of_lt_pi (by linarith)
    dsimp only [α]; rw [div_lt_iff₀ (by norm_num : (0 : ℝ) < 2), div_lt_iff₀ hn_pos]
    have : (3 : ℝ) ≤ n := by exact_mod_cast hn
    nlinarith [Real.pi_pos]
  have hden_le : Real.sin (3 * α / 2) * Real.sin (α / 2) ≤
      Real.sin (((m : ℝ) - 1 / 2) * α) * Real.sin (α / 2) :=
    mul_le_mul_of_nonneg_right hsin_ge (le_of_lt hsa_pos)
  have h1 : Real.cos ((m : ℝ) * α / 2) ^ 2 / (Real.sin (((m : ℝ) - 1 / 2) * α) * Real.sin (α / 2)) ≤
      Real.cos ((m : ℝ) * α / 2) ^ 2 / (Real.sin (3 * α / 2) * Real.sin (α / 2)) :=
    div_le_div_of_nonneg_left (sq_nonneg _) (mul_pos hs3_pos hsa_pos) hden_le
  have h2 : Real.cos ((m : ℝ) * α / 2) ^ 2 / (Real.sin (3 * α / 2) * Real.sin (α / 2)) <
      Real.cos α ^ 2 / (Real.sin (3 * α / 2) * Real.sin (α / 2)) :=
    div_lt_div_of_pos_right hcos_sq_lt (mul_pos hs3_pos hsa_pos)
  linarith

/-- Shared trig combine for Subcases A2 and B2: given `4α ≤ φ ≤ π - α` and positive denominators
`d1 ≥ cos(φ - α) - cos φ`, `d2 ≥ cos(φ - 3α) - cos φ`, we get `sin² φ / (d1 * d2) < targetBE n`. -/
private lemma subcase_A2_combine {n : ℕ} (hn5 : 5 ≤ n) {φ d1 d2 : ℝ}
    (hφ_lo : 4 * (π / n) ≤ φ) (hφ_hi : φ ≤ π - π / n)
    (hd1_le : Real.cos (φ - π / n) - Real.cos φ ≤ d1)
    (hd2_le : Real.cos (φ - 3 * (π / n)) - Real.cos φ ≤ d2) :
    Real.sin φ ^ 2 / (d1 * d2) < targetBE n := by
  set α : ℝ := π / n
  have hn_pos : (0 : ℝ) < n := by positivity
  have hα_pos : 0 < α := by positivity
  have hd1 : Real.cos (φ - α) - Real.cos φ = 2 * Real.sin (φ - α / 2) * Real.sin (α / 2) := by
    rw [Real.cos_sub_cos]
    have ha : (φ - α + φ) / 2 = φ - α / 2 := by ring
    have hb : (φ - α - φ) / 2 = -(α / 2) := by ring
    rw [ha, hb, Real.sin_neg]; ring
  have hd2 : Real.cos (φ - 3 * α) - Real.cos φ = 2 * Real.sin (φ - 3 * α / 2) * Real.sin (3 * α / 2) := by
    rw [Real.cos_sub_cos]
    have ha : (φ - 3 * α + φ) / 2 = φ - 3 * α / 2 := by ring
    have hb : (φ - 3 * α - φ) / 2 = -(3 * α / 2) := by ring
    rw [ha, hb, Real.sin_neg]; ring
  have hd1_pos : 0 < Real.cos (φ - α) - Real.cos φ := by
    rw [hd1]
    have h1 : 0 < Real.sin (φ - α / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    have h2 : 0 < Real.sin (α / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    positivity
  have hd2_pos : 0 < Real.cos (φ - 3 * α) - Real.cos φ := by
    rw [hd2]
    have h1 : 0 < Real.sin (φ - 3 * α / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    have h2 : 0 < Real.sin (3 * α / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    positivity
  have hden_ge : (Real.cos (φ - α) - Real.cos φ) * (Real.cos (φ - 3 * α) - Real.cos φ) ≤ d1 * d2 :=
    mul_le_mul hd1_le hd2_le (le_of_lt hd2_pos) (by linarith)
  have hdiv_le : Real.sin φ ^ 2 / (d1 * d2) ≤
      Real.sin φ ^ 2 /
        (4 * Real.sin (φ - α / 2) * Real.sin (α / 2) *
          Real.sin (φ - 3 * α / 2) * Real.sin (3 * α / 2)) := by
    have h1 := div_le_div_of_nonneg_left (sq_nonneg (Real.sin φ)) (mul_pos hd1_pos hd2_pos) hden_ge
    have hden_eq : (Real.cos (φ - α) - Real.cos φ) * (Real.cos (φ - 3 * α) - Real.cos φ) =
        4 * Real.sin (φ - α / 2) * Real.sin (α / 2) *
          Real.sin (φ - 3 * α / 2) * Real.sin (3 * α / 2) := by
      rw [hd1, hd2]; ring
    rwa [hden_eq] at h1
  exact lt_of_le_of_lt hdiv_le (subcase_A2_strict_bound hn5 hφ_lo hφ_hi)

/-- Helper for Subcase A2 (`s + 2 ≤ d`): right telescoping product + strict bound `< targetBE n`. -/
private lemma caseA_subcaseA2_helper {n d r s K : ℕ} (hn : 3 ≤ n) (h2r_lt : 2 * r < n)
    (emb : Fin d ↪o Fin (n / 2)) (y : Fin d → ℝ)
    (hy_mem : ∀ j : Fin d, -1 ≤ y j ∧ y j ≤ 1)
    (hhi_strict : ∀ (j : Fin d) (h : j.1 + 1 < d), y j < tNode0 n (emb ⟨j.1 + 1, h⟩))
    (hv_Ioo : -1 < cosNode n r ∧ cosNode n r < 1)
    (hv_ne_tau : ∀ j : Fin d, cosNode n r ≠ tNode0 n (emb j))
    (hy_hit : ∀ j : Fin d, y j ≠ cosNode n r)
    (hτ_lt_iff : ∀ j : Fin d, tNode0 n (emb j) < cosNode n r ↔ j.1 < s)
    (hy_lt_iff : ∀ j : Fin d, y j < cosNode n r ↔ j.1 < K)
    (hCaseA : K = s + 1) (hs2_le : s + 2 ≤ d)
    (hang_s : 2 * (n / 2 - 1 - (emb ⟨s, by omega⟩).1) + 1 < 2 * r)
    (hτs_ge : Real.cos (((2 * r - 1 : ℕ) : ℝ) * (π / n)) ≤ tNode0 n (emb ⟨s, by omega⟩))
    (hτs_gt_v : cosNode n r < tNode0 n (emb ⟨s, by omega⟩))
    (hleft_le : (∏ k ∈ Finset.Ico 0 (s + 1),
        (|cosNode n r - (if h : k < d then y ⟨k, h⟩ else 0)| /
         |cosNode n r - (if h : k < d then tNode0 n (emb ⟨k, h⟩) else 0)|)) ≤
        (1 + cosNode n r) / (tNode0 n (emb ⟨s, by omega⟩) - cosNode n r)) :
    (∏ k ∈ Finset.Ico 0 (s + 1),
        (|cosNode n r - (if h : k < d then y ⟨k, h⟩ else 0)| /
         |cosNode n r - (if h : k < d then tNode0 n (emb ⟨k, h⟩) else 0)|)) *
      (∏ k ∈ Finset.Ico (s + 1) d,
        (|cosNode n r - (if h : k < d then y ⟨k, h⟩ else 0)| /
         |cosNode n r - (if h : k < d then tNode0 n (emb ⟨k, h⟩) else 0)|)) <
      targetBE n := by
  set v : ℝ := cosNode n r
  set τ : Fin d → ℝ := fun k => tNode0 n (emb k)
  let τe : ℕ → ℝ := fun idx =>
    if h0 : idx = 0 then -1
    else if hd1 : idx ≤ d then τ ⟨idx - 1, by omega⟩
    else 1
  let yNat : ℕ → ℝ := fun k => if h : k < d then y ⟨k, h⟩ else 0
  let τNat : ℕ → ℝ := fun k => if h : k < d then τ ⟨k, h⟩ else 0
  have hs_lt_d : s < d := by omega
  have hs1_lt_d : s + 1 < d := by omega
  have hterm_pos : ∀ k, k < d → 0 < |v - yNat k| / |v - τNat k| := by
    intro k hk
    dsimp only [yNat, τNat]; simp only [hk, ↓reduceDIte]
    exact div_pos (abs_pos.mpr (sub_ne_zero.mpr (Ne.symm (hy_hit ⟨k, hk⟩))))
      (abs_pos.mpr (sub_ne_zero.mpr (hv_ne_tau ⟨k, hk⟩)))
  have hτe_hi : ∀ j : Fin d, y j ≤ τe (j.1 + 2) := by
    intro j; dsimp only [τe]
    by_cases hj1 : j.1 + 1 < d
    · have hne0 : j.1 + 2 ≠ 0 := by omega
      have hle : j.1 + 2 ≤ d := by omega
      simp only [hne0, hle, ↓reduceDIte]
      have hstr := hhi_strict j hj1
      have heq : (⟨j.1 + 2 - 1, by omega⟩ : Fin d) = ⟨j.1 + 1, hj1⟩ := by ext; dsimp
      rw [heq]; exact le_of_lt hstr
    · have hne0 : j.1 + 2 ≠ 0 := by omega
      have hgt : ¬ j.1 + 2 ≤ d := by omega
      simp only [hne0, hgt, ↓reduceDIte]
      exact (hy_mem j).2
  have hright_le : (∏ k ∈ Finset.Ico (s + 1) d, (|v - yNat k| / |v - τNat k|)) ≤
      (1 - v) / (τ ⟨s + 1, hs1_lt_d⟩ - v) := by
    have hstep : ∀ k ∈ Finset.Ico (s + 1) d,
        |v - yNat k| / |v - τNat k| ≤ (τe (k + 2) - v) / (τe (k + 1) - v) := by
      intro k hk
      have hks1 : s + 1 ≤ k := (Finset.mem_Ico.mp hk).1
      have hkd : k < d := (Finset.mem_Ico.mp hk).2
      have hy_gt_v : v < y ⟨k, hkd⟩ := by
        have hnot : ¬ y ⟨k, hkd⟩ < v := mt (hy_lt_iff ⟨k, hkd⟩).mp (by dsimp; omega)
        push Not at hnot; exact lt_of_le_of_ne hnot (Ne.symm (hy_hit ⟨k, hkd⟩))
      have hτ_gt_v : v < τ ⟨k, hkd⟩ := by
        have hnot : ¬ τ ⟨k, hkd⟩ < v := mt (hτ_lt_iff ⟨k, hkd⟩).mp (by dsimp; omega)
        push Not at hnot; exact lt_of_le_of_ne hnot (hv_ne_tau ⟨k, hkd⟩)
      have hnum : |v - yNat k| = y ⟨k, hkd⟩ - v := by
        dsimp only [yNat]; simp only [hkd, ↓reduceDIte]; rw [abs_of_neg (by linarith)]; ring
      have hden : |v - τNat k| = τ ⟨k, hkd⟩ - v := by
        dsimp only [τNat]; simp only [hkd, ↓reduceDIte]; rw [abs_of_neg (by linarith)]; ring
      have hτek1 : τe (k + 1) = τ ⟨k, hkd⟩ := by
        dsimp only [τe]; simp only [show k + 1 ≠ 0 by omega, show k + 1 ≤ d by omega, ↓reduceDIte]; congr 1
      rw [hnum, hden, hτek1]
      exact div_le_div_of_nonneg_right (by linarith [hτe_hi ⟨k, hkd⟩]) (by linarith)
    have htele : (∏ k ∈ Finset.Ico (s + 1) d, ((τe (k + 2) - v) / (τe (k + 1) - v))) =
        (1 - v) / (τ ⟨s + 1, hs1_lt_d⟩ - v) := by
      have h1 := prod_Ico_succ_div (a := s + 1) (b := d) (by omega)
        (f := fun k => τe (k + 1) - v) (fun k hk1 hk2 => by
          by_cases hkd : k < d
          · have hτek : τe (k + 1) = τ ⟨k, hkd⟩ := by
              dsimp only [τe]; simp only [show k + 1 ≠ 0 by omega, show k + 1 ≤ d by omega, ↓reduceDIte]; congr 1
            rw [hτek]
            have hnot : ¬ τ ⟨k, hkd⟩ < v := mt (hτ_lt_iff ⟨k, hkd⟩).mp (by dsimp; omega)
            push Not at hnot
            have hgt : v < τ ⟨k, hkd⟩ := lt_of_le_of_ne hnot (hv_ne_tau ⟨k, hkd⟩)
            linarith
          · have hkd_eq : k = d := by omega
            rw [hkd_eq]
            have hτed : τe (d + 1) = 1 := by
              dsimp only [τe]; simp only [show d + 1 ≠ 0 by omega, show ¬ d + 1 ≤ d by omega, ↓reduceDIte]
            rw [hτed]; linarith [hv_Ioo.2])
      have hτed : τe (d + 1) = 1 := by
        dsimp only [τe]; simp only [show d + 1 ≠ 0 by omega, show ¬ d + 1 ≤ d by omega, ↓reduceDIte]
      have hτes2 : τe (s + 2) = τ ⟨s + 1, hs1_lt_d⟩ := by
        dsimp only [τe]; simp only [show s + 2 ≠ 0 by omega, show s + 2 ≤ d by omega, ↓reduceDIte]; congr 1
      simpa only [show ∀ k, k + 1 + 1 = k + 2 from fun _ => rfl, hτed, hτes2] using h1
    rw [← htele]
    exact (prod_Ico_le_strict (s + 1) d _ _ (fun k hk => hterm_pos k (Finset.mem_Ico.mp hk).2) hstep).1
  set α : ℝ := π / n
  have hα_pos : 0 < α := by positivity
  have hn_pos : (0 : ℝ) < n := by positivity
  have hemb_lt : (emb ⟨s, hs_lt_d⟩).1 < (emb ⟨s + 1, hs1_lt_d⟩).1 :=
    emb.strictMono (Fin.mk_lt_mk.mpr (by omega))
  have h2r_ge4 : 4 ≤ 2 * r := by have h1 := (emb ⟨s + 1, hs1_lt_d⟩).2; omega
  have hn5 : 5 ≤ n := by omega
  have hτs1_ge : Real.cos ((2 * (r : ℝ) - 3) * α) ≤ τ ⟨s + 1, hs1_lt_d⟩ := by
    have hnat_le : 2 * (n / 2 - 1 - (emb ⟨s + 1, hs1_lt_d⟩).1) + 1 ≤ 2 * r - 3 := by
      have := (emb ⟨s + 1, hs1_lt_d⟩).2; omega
    dsimp only [τ]; unfold tNode0
    have harg : ((2 * (n / 2 - 1 - (emb ⟨s + 1, hs1_lt_d⟩).1) + 1 : ℕ) : ℝ) * π / n =
        ((2 * (n / 2 - 1 - (emb ⟨s + 1, hs1_lt_d⟩).1) + 1 : ℕ) : ℝ) * α := by dsimp only [α]; ring
    rw [harg]
    apply Real.strictAntiOn_cos.antitoneOn
    · refine ⟨by positivity, ?_⟩
      dsimp only [α]; rw [mul_div_assoc', div_le_iff₀ hn_pos]
      have hlt : 2 * (n / 2 - 1 - (emb ⟨s + 1, hs1_lt_d⟩).1) + 1 ≤ n := by have := (emb ⟨s + 1, hs1_lt_d⟩).2; omega
      have : ((2 * (n / 2 - 1 - (emb ⟨s + 1, hs1_lt_d⟩).1) + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast hlt
      nlinarith [Real.pi_pos]
    · refine ⟨?_, ?_⟩
      · have : (2 : ℝ) ≤ r := by exact_mod_cast (show 2 ≤ r by omega)
        nlinarith
      · dsimp only [α]; rw [mul_div_assoc', div_le_iff₀ hn_pos]
        have : (2 * r : ℝ) ≤ n := by exact_mod_cast (show 2 * r ≤ n by omega)
        nlinarith [Real.pi_pos]
    · have hcast : ((2 * (n / 2 - 1 - (emb ⟨s + 1, hs1_lt_d⟩).1) + 1 : ℕ) : ℝ) ≤ 2 * (r : ℝ) - 3 := by
        have h1 : ((2 * (n / 2 - 1 - (emb ⟨s + 1, hs1_lt_d⟩).1) + 1 : ℕ) : ℝ) ≤ ((2 * r - 3 : ℕ) : ℝ) := by
          exact_mod_cast hnat_le
        have h2 : ((2 * r - 3 : ℕ) : ℝ) = 2 * (r : ℝ) - 3 := by
          rw [Nat.cast_sub (by omega : 3 ≤ 2 * r)]; push_cast; ring
        linarith
      exact mul_le_mul_of_nonneg_right hcast (le_of_lt hα_pos)
  set φ : ℝ := 2 * (r : ℝ) * α
  have hφ_lo : 4 * (π / n) ≤ φ := by
    dsimp only [φ, α]; have : (2 : ℝ) ≤ r := by exact_mod_cast (show 2 ≤ r by omega)
    nlinarith
  have hφ_hi : φ ≤ π - π / n := by
    dsimp only [φ, α]
    have hle : 2 * (r : ℝ) + 1 ≤ n := by exact_mod_cast (show 2 * r + 1 ≤ n by omega)
    have : (2 * (r : ℝ) + 1) * (π / n) ≤ π := by
      rw [mul_div_assoc', div_le_iff₀ hn_pos]
      nlinarith [Real.pi_pos]
    linarith
  have hv_phi : v = Real.cos φ := by dsimp only [v, φ, α]; unfold cosNode; congr 1; ring
  have hmul1 := mul_le_mul hleft_le hright_le
    (Finset.prod_nonneg fun k hk => le_of_lt (hterm_pos k (Finset.mem_Ico.mp hk).2))
    (div_nonneg (by linarith [hv_Ioo.1]) (by linarith))
  have h1_v2 : (1 + v) / (τ ⟨s, hs_lt_d⟩ - v) * ((1 - v) / (τ ⟨s + 1, hs1_lt_d⟩ - v)) =
      Real.sin φ ^ 2 / ((τ ⟨s, hs_lt_d⟩ - v) * (τ ⟨s + 1, hs1_lt_d⟩ - v)) := by
    rw [hv_phi, div_mul_div_comm]
    have hsin2 : (1 + Real.cos φ) * (1 - Real.cos φ) = Real.sin φ ^ 2 := by
      nlinarith [Real.sin_sq_add_cos_sq φ]
    rw [hsin2]
  rw [h1_v2] at hmul1
  have hd1_le : Real.cos (φ - π / n) - Real.cos φ ≤ τ ⟨s, hs_lt_d⟩ - v := by
    rw [← hv_phi]
    have : φ - π / n = ((2 * r - 1 : ℕ) : ℝ) * α := by
      dsimp only [φ, α]; rw [Nat.cast_sub (by omega : 1 ≤ 2 * r)]; push_cast; ring
    rw [this]; linarith
  have hd2_le : Real.cos (φ - 3 * (π / n)) - Real.cos φ ≤ τ ⟨s + 1, hs1_lt_d⟩ - v := by
    rw [← hv_phi]; have : φ - 3 * (π / n) = (2 * (r : ℝ) - 3) * α := by dsimp only [φ, α]; ring
    rw [this]; linarith
  exact lt_of_le_of_lt hmul1 (subcase_A2_combine hn5 hφ_lo hφ_hi hd1_le hd2_le)

/-- Case A (`K = s + 1`) bound on `∏ |v - y_j| / |v - τ_j|` at an interior node `v = cos(2πr/n)`. -/
private lemma caseA_interlace_bound {n d r s K : ℕ} (hn : 3 ≤ n) (hd : 1 ≤ d)
    (h2r_lt : 2 * r < n) (hr0 : r ≠ 0)
    (emb : Fin d ↪o Fin (n / 2)) (y : Fin d → ℝ)
    (hy_mem : ∀ j : Fin d, -1 ≤ y j ∧ y j ≤ 1)
    (hlo_strict : ∀ (j : Fin d) (h : 0 < j.1), tNode0 n (emb ⟨j.1 - 1, by omega⟩) < y j)
    (hhi_strict : ∀ (j : Fin d) (h : j.1 + 1 < d), y j < tNode0 n (emb ⟨j.1 + 1, h⟩))
    (hv_Ioo : -1 < cosNode n r ∧ cosNode n r < 1)
    (hv_ne_tau : ∀ j : Fin d, cosNode n r ≠ tNode0 n (emb j))
    (hy_hit : ∀ j : Fin d, y j ≠ cosNode n r)
    (hτ_lt_iff : ∀ j : Fin d, tNode0 n (emb j) < cosNode n r ↔ j.1 < s)
    (hy_lt_iff : ∀ j : Fin d, y j < cosNode n r ↔ j.1 < K)
    (hK_le : K ≤ d) (hCaseA : K = s + 1) :
    (∏ j : Fin d, (|cosNode n r - y j| / |cosNode n r - tNode0 n (emb j)|)) ≤ targetBE n ∧
    ((∏ j : Fin d, (|cosNode n r - y j| / |cosNode n r - tNode0 n (emb j)|)) = targetBE n →
      d = 1 ∧ r = 1 ∧ tNode0 n (emb ⟨0, hd⟩) = Real.cos (π / n) ∧ y ⟨0, hd⟩ = -1) := by
  set v : ℝ := cosNode n r
  set τ : Fin d → ℝ := fun k => tNode0 n (emb k)
  let τe : ℕ → ℝ := fun idx =>
    if h0 : idx = 0 then -1
    else if hd1 : idx ≤ d then τ ⟨idx - 1, by omega⟩
    else 1
  have hτe_lo : ∀ j : Fin d, τe j.1 ≤ y j ∧ (0 < j.1 → τe j.1 < y j) := by
    intro j; dsimp only [τe]
    by_cases hj0 : j.1 = 0
    · simp only [hj0, ↓reduceDIte]; exact ⟨(hy_mem j).1, fun h => by omega⟩
    · have hle : j.1 ≤ d := le_of_lt j.2
      simp only [hj0, hle, ↓reduceDIte]
      have hstr := hlo_strict j (by omega)
      exact ⟨le_of_lt hstr, fun _ => hstr⟩
  have hτe_hi : ∀ j : Fin d, y j ≤ τe (j.1 + 2) ∧ (j.1 + 1 < d → y j < τe (j.1 + 2)) := by
    intro j; dsimp only [τe]
    by_cases hjd : j.1 + 1 < d
    · have h1 : j.1 + 2 ≠ 0 := by omega
      have h2 : j.1 + 2 ≤ d := by omega
      simp only [h1, h2, ↓reduceDIte]
      have hstr := hhi_strict j hjd
      have heq_idx : (⟨j.1 + 2 - 1, by omega⟩ : Fin d) = ⟨j.1 + 1, hjd⟩ := by ext; simp
      rw [heq_idx]; exact ⟨le_of_lt hstr, fun _ => hstr⟩
    · have h1 : j.1 + 2 ≠ 0 := by omega
      have h2 : ¬ j.1 + 2 ≤ d := by omega
      simp only [h1, h2, ↓reduceDIte]; exact ⟨(hy_mem j).2, fun h => by omega⟩
  let yNat : ℕ → ℝ := fun k => if h : k < d then y ⟨k, h⟩ else 0
  let τNat : ℕ → ℝ := fun k => if h : k < d then τ ⟨k, h⟩ else 0
  have hprod_Ico : (∏ j : Fin d, (|v - y j| / |v - τ j|)) =
      ∏ k ∈ Finset.Ico 0 d, (|v - yNat k| / |v - τNat k|) := by
    rw [Nat.Ico_zero_eq_range, ← Fin.prod_univ_eq_prod_range]
    refine Finset.prod_congr rfl fun j _ => ?_
    dsimp only [yNat, τNat]; simp only [j.2, ↓reduceDIte]
  have hterm_pos : ∀ k < d, 0 < |v - yNat k| / |v - τNat k| := by
    intro k hk; dsimp only [yNat, τNat]; simp only [hk, ↓reduceDIte]
    exact div_pos (abs_pos.mpr (sub_ne_zero.mpr (Ne.symm (hy_hit ⟨k, hk⟩))))
                  (abs_pos.mpr (sub_ne_zero.mpr (hv_ne_tau ⟨k, hk⟩)))
  have hs_lt_d : s < d := by omega
  rw [hprod_Ico, ← Finset.prod_Ico_consecutive _ (Nat.zero_le (s + 1)) hs_lt_d]
  have hleft_step : ∀ k ∈ Finset.Ico 0 (s + 1),
      |v - yNat k| / |v - τNat k| ≤ (v - τe k) / |v - τNat k| ∧
      (0 < k → |v - yNat k| / |v - τNat k| < (v - τe k) / |v - τNat k|) ∧
      (k = 0 → -1 < y ⟨0, hd⟩ → |v - yNat k| / |v - τNat k| < (v - τe k) / |v - τNat k|) := by
    intro k hk
    have hkd : k < d := by have := (Finset.mem_Ico.mp hk).2; omega
    have hks1 : k < s + 1 := (Finset.mem_Ico.mp hk).2
    have hy_lt_v : y ⟨k, hkd⟩ < v := (hy_lt_iff ⟨k, hkd⟩).mpr (by dsimp; omega)
    have hden_pos : 0 < |v - τNat k| := by
      dsimp only [τNat]; simp only [hkd, ↓reduceDIte]
      exact abs_pos.mpr (sub_ne_zero.mpr (hv_ne_tau ⟨k, hkd⟩))
    have hnum_eq : |v - yNat k| = v - y ⟨k, hkd⟩ := by
      dsimp only [yNat]; simp only [hkd, ↓reduceDIte]
      exact abs_of_pos (by linarith)
    have hlo := hτe_lo ⟨k, hkd⟩
    rw [hnum_eq]
    refine ⟨div_le_div_of_nonneg_right (by linarith [hlo.1]) (le_of_lt hden_pos),
      fun hk0 => div_lt_div_of_pos_right (by linarith [hlo.2 hk0]) hden_pos,
      fun hk0 hy0 => ?_⟩
    have hτe0 : τe k = -1 := by rw [hk0]; dsimp only [τe]; simp
    have heq0 : (⟨k, hkd⟩ : Fin d) = ⟨0, hd⟩ := by ext; exact hk0
    rw [hτe0, heq0]
    exact div_lt_div_of_pos_right (by linarith) hden_pos
  have hτs_gt_v : v < τ ⟨s, hs_lt_d⟩ := by
    have hnot : ¬ τ ⟨s, hs_lt_d⟩ < v := mt (hτ_lt_iff ⟨s, hs_lt_d⟩).mp (by simp)
    push Not at hnot
    exact lt_of_le_of_ne hnot (hv_ne_tau ⟨s, hs_lt_d⟩)
  have hleft_tele : (∏ k ∈ Finset.Ico 0 (s + 1), ((v - τe k) / |v - τNat k|)) =
      (1 + v) / (τ ⟨s, hs_lt_d⟩ - v) := by
    rw [Finset.prod_Ico_succ_top (Nat.zero_le s)]
    have hfirst : (∏ k ∈ Finset.Ico 0 s, ((v - τe k) / |v - τNat k|)) =
        (v - τe 0) / (v - τe s) := by
      have hcongr : (∏ k ∈ Finset.Ico 0 s, ((v - τe k) / |v - τNat k|)) =
          ∏ k ∈ Finset.Ico 0 s, ((v - τe k) / (v - τe (k + 1))) := by
        refine Finset.prod_congr rfl fun k hk => ?_
        have hks : k < s := (Finset.mem_Ico.mp hk).2
        have hkd : k < d := by omega
        have hτlt : τ ⟨k, hkd⟩ < v := (hτ_lt_iff ⟨k, hkd⟩).mpr hks
        have h1 : |v - τNat k| = v - τ ⟨k, hkd⟩ := by
          dsimp only [τNat]; simp only [hkd, ↓reduceDIte]; exact abs_of_pos (by linarith)
        have h2 : τe (k + 1) = τ ⟨k, hkd⟩ := by
          dsimp only [τe]
          have hne0 : k + 1 ≠ 0 := by omega
          have hle : k + 1 ≤ d := by omega
          simp only [hne0, hle, ↓reduceDIte]; congr 1
        rw [h1, h2]
      rw [hcongr]
      apply prod_Ico_div_succ (Nat.zero_le s)
      intro k _ hks
      by_cases hk0 : k = 0
      · rw [hk0]; dsimp only [τe]; simp; linarith [hv_Ioo.1]
      · have hk1d : k - 1 < d := by omega
        have hτlt : τ ⟨k - 1, hk1d⟩ < v := (hτ_lt_iff ⟨k - 1, hk1d⟩).mpr (by dsimp; omega)
        have h2 : τe k = τ ⟨k - 1, hk1d⟩ := by
          dsimp only [τe]; simp only [hk0, show k ≤ d by omega, ↓reduceDIte]
        rw [h2]; linarith
    rw [hfirst]
    have hτe0 : v - τe 0 = 1 + v := by dsimp only [τe]; simp; ring
    have hτes_ne : v - τe s ≠ 0 := by
      by_cases hs0 : s = 0
      · rw [hs0]; dsimp only [τe]; simp; linarith [hv_Ioo.1]
      · have hs1d : s - 1 < d := by omega
        have hτlt : τ ⟨s - 1, hs1d⟩ < v := (hτ_lt_iff ⟨s - 1, hs1d⟩).mpr (by dsimp; omega)
        have h2 : τe s = τ ⟨s - 1, hs1d⟩ := by
          dsimp only [τe]; simp only [hs0, show s ≤ d by omega, ↓reduceDIte]
        rw [h2]; linarith
    have hlast : |v - τNat s| = τ ⟨s, hs_lt_d⟩ - v := by
      dsimp only [τNat]; simp only [hs_lt_d, ↓reduceDIte]
      rw [abs_of_neg (by linarith)]; ring
    rw [hτe0, hlast]
    have hden_ne : τ ⟨s, hs_lt_d⟩ - v ≠ 0 := by linarith
    field_simp
  have hleft_b := prod_Ico_le_strict 0 (s + 1)
    (fun k => |v - yNat k| / |v - τNat k|)
    (fun k => (v - τe k) / |v - τNat k|)
    (fun k hk => hterm_pos k (by have := (Finset.mem_Ico.mp hk).2; omega))
    (fun k hk => (hleft_step k hk).1)
  rw [hleft_tele] at hleft_b
  set α : ℝ := π / n
  have hα_pos : 0 < α := by positivity
  have hn_pos : (0 : ℝ) < n := by positivity
  have hang_s : 2 * (n / 2 - 1 - (emb ⟨s, hs_lt_d⟩).1) + 1 < 2 * r := by
    have hlt_ang : ((2 * (n / 2 - 1 - (emb ⟨s, hs_lt_d⟩).1) + 1 : ℕ) : ℝ) * α <
        ((2 * r : ℕ) : ℝ) * α := by
      by_contra hge_ang; push Not at hge_ang
      have hle_cos : τ ⟨s, hs_lt_d⟩ ≤ v := by
        dsimp only [τ, v]; unfold tNode0 cosNode
        apply Real.strictAntiOn_cos.antitoneOn
        · refine ⟨by positivity, ?_⟩
          rw [div_le_iff₀ hn_pos]; have : 2 * (r : ℝ) ≤ n := by exact_mod_cast (show 2 * r ≤ n by omega)
          nlinarith [Real.pi_pos]
        · refine ⟨by positivity, ?_⟩
          rw [div_le_iff₀ hn_pos]
          have hlt : 2 * (n / 2 - 1 - (emb ⟨s, hs_lt_d⟩).1) + 1 ≤ n := by have := (emb ⟨s, hs_lt_d⟩).2; omega
          have : ((2 * (n / 2 - 1 - (emb ⟨s, hs_lt_d⟩).1) + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast hlt
          nlinarith [Real.pi_pos]
        · dsimp only [α] at hge_ang
          have h1 : 2 * π * (r : ℝ) / n = ((2 * r : ℕ) : ℝ) * (π / n) := by push_cast; ring
          have h2 : ((2 * (n / 2 - 1 - (emb ⟨s, hs_lt_d⟩).1) + 1 : ℕ) : ℝ) * π / n =
              ((2 * (n / 2 - 1 - (emb ⟨s, hs_lt_d⟩).1) + 1 : ℕ) : ℝ) * (π / n) := by ring
          linarith
      linarith
    exact_mod_cast lt_of_mul_lt_mul_right hlt_ang (le_of_lt hα_pos)
  have hτs_ge : Real.cos (((2 * r - 1 : ℕ) : ℝ) * α) ≤ τ ⟨s, hs_lt_d⟩ := by
    have hnat_le : 2 * (n / 2 - 1 - (emb ⟨s, hs_lt_d⟩).1) + 1 ≤ 2 * r - 1 := by omega
    dsimp only [τ]; unfold tNode0
    have harg : ((2 * (n / 2 - 1 - (emb ⟨s, hs_lt_d⟩).1) + 1 : ℕ) : ℝ) * π / n =
        ((2 * (n / 2 - 1 - (emb ⟨s, hs_lt_d⟩).1) + 1 : ℕ) : ℝ) * α := by dsimp only [α]; ring
    rw [harg]
    apply Real.strictAntiOn_cos.antitoneOn
    · refine ⟨by positivity, ?_⟩
      dsimp only [α]
      have hlt : 2 * (n / 2 - 1 - (emb ⟨s, hs_lt_d⟩).1) + 1 ≤ n := by have := (emb ⟨s, hs_lt_d⟩).2; omega
      have : ((2 * (n / 2 - 1 - (emb ⟨s, hs_lt_d⟩).1) + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast hlt
      rw [mul_div_assoc', div_le_iff₀ hn_pos]; nlinarith [Real.pi_pos]
    · refine ⟨by positivity, ?_⟩
      dsimp only [α]
      have : ((2 * r - 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast (show 2 * r - 1 ≤ n by omega)
      rw [mul_div_assoc', div_le_iff₀ hn_pos]; nlinarith [Real.pi_pos]
    · exact mul_le_mul_of_nonneg_right (by exact_mod_cast hnat_le) (le_of_lt hα_pos)
  -- Split into Subcase A1 (s + 1 = d) and Subcase A2 (s + 2 ≤ d)!
  by_cases hA1 : s + 1 = d
  · have hright1 : (∏ k ∈ Finset.Ico (s + 1) d, (|v - yNat k| / |v - τNat k|)) = 1 := by
      rw [hA1, Finset.Ico_self, Finset.prod_empty]
    rw [hright1, mul_one]
    have hdiff_pos : 0 < Real.cos (((2 * r - 1 : ℕ) : ℝ) * α) - v := by
      have hv_eq : v = Real.cos (((2 * r : ℕ) : ℝ) * α) := by
        dsimp only [v, α]; unfold cosNode; congr 1; push_cast; ring
      rw [hv_eq]
      have hlt : Real.cos (((2 * r : ℕ) : ℝ) * α) < Real.cos (((2 * r - 1 : ℕ) : ℝ) * α) := by
        apply Real.strictAntiOn_cos
        · refine ⟨by positivity, ?_⟩
          dsimp only [α]; rw [mul_div_assoc', div_le_iff₀ hn_pos]
          have : ((2 * r - 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast (show 2 * r - 1 ≤ n by omega)
          nlinarith [Real.pi_pos]
        · refine ⟨by positivity, ?_⟩
          dsimp only [α]; rw [mul_div_assoc', div_le_iff₀ hn_pos]
          have : ((2 * r : ℕ) : ℝ) ≤ n := by exact_mod_cast (show 2 * r ≤ n by omega)
          nlinarith [Real.pi_pos]
        · exact mul_lt_mul_of_pos_right (by exact_mod_cast (show 2 * r - 1 < 2 * r by omega)) hα_pos
      linarith
    have hA1_step : (1 + v) / (τ ⟨s, hs_lt_d⟩ - v) ≤
        (1 + v) / (Real.cos (((2 * r - 1 : ℕ) : ℝ) * α) - v) :=
      div_le_div_of_nonneg_left (by linarith [hv_Ioo.1]) hdiff_pos (by linarith)
    by_cases hr1 : r = 1
    · have hA1_eq : (1 + v) / (Real.cos (((2 * r - 1 : ℕ) : ℝ) * α) - v) = targetBE n := by
        dsimp only [v, α]; rw [hr1]; unfold cosNode targetBE; simp
      have hle_M : (∏ k ∈ Finset.Ico 0 (s + 1), (|v - yNat k| / |v - τNat k|)) ≤ targetBE n :=
        le_trans hleft_b.1 (le_trans hA1_step (le_of_eq hA1_eq))
      refine ⟨hle_M, fun heq => ?_⟩
      have hs0 : s = 0 := by
        by_contra hs_ne
        have hlt := hleft_b.2 ⟨1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩,
          (hleft_step 1 (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)).2.1 (by omega)⟩
        linarith
      have hd1 : d = 1 := by omega
      have hy0_eq : y ⟨0, hd⟩ = -1 := by
        by_contra hy_ne
        have hy_gt : -1 < y ⟨0, hd⟩ := lt_of_le_of_ne (hy_mem ⟨0, hd⟩).1 (Ne.symm hy_ne)
        have hlt := hleft_b.2 ⟨0, Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩,
          (hleft_step 0 (Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩)).2.2 rfl hy_gt⟩
        linarith
      have hτ0_eq : τ ⟨0, hd⟩ = Real.cos (π / n) := by
        have hEq_div : (1 + v) / (τ ⟨s, hs_lt_d⟩ - v) =
            (1 + v) / (Real.cos (((2 * r - 1 : ℕ) : ℝ) * α) - v) := by linarith
        have h1v_ne : 1 + v ≠ 0 := by linarith [hv_Ioo.1]
        have hden_eq : τ ⟨s, hs_lt_d⟩ - v = Real.cos (((2 * r - 1 : ℕ) : ℝ) * α) - v := by
          have h1 := (div_eq_div_iff (by linarith) (ne_of_gt hdiff_pos)).mp hEq_div
          exact (mul_left_cancel₀ h1v_ne (by linarith :
            (1 + v) * (Real.cos (((2 * r - 1 : ℕ) : ℝ) * α) - v) =
            (1 + v) * (τ ⟨s, hs_lt_d⟩ - v))).symm
        have hidx : (⟨0, hd⟩ : Fin d) = ⟨s, hs_lt_d⟩ := by ext; exact hs0.symm
        rw [hidx]
        have hcos_eq : Real.cos (((2 * r - 1 : ℕ) : ℝ) * α) = Real.cos (π / n) := by
          rw [hr1]; dsimp only [α]; simp
        linarith
      exact ⟨hd1, hr1, hτ0_eq, hy0_eq⟩
    · have hr2 : 2 ≤ r := by omega
      have hA1_form : (1 + v) / (Real.cos (((2 * r - 1 : ℕ) : ℝ) * α) - v) =
          Real.cos (((2 * r : ℕ) : ℝ) * (π / n) / 2) ^ 2 /
            (Real.sin ((((2 * r : ℕ) : ℝ) - 1 / 2) * (π / n)) * Real.sin ((π / n) / 2)) := by
        have hv_eq : v = Real.cos (2 * ((r : ℝ) * α)) := by
          dsimp only [v, α]; unfold cosNode; congr 1; ring
        have hnum : 1 + v = 2 * Real.cos ((r : ℝ) * α) ^ 2 := by rw [hv_eq, Real.cos_two_mul]; ring
        have h2r1 : ((2 * r - 1 : ℕ) : ℝ) * α = (2 * (r : ℝ) - 1) * α := by
          rw [Nat.cast_sub (by omega : 1 ≤ 2 * r)]; push_cast; ring
        have hden : Real.cos (((2 * r - 1 : ℕ) : ℝ) * α) - v =
            2 * (Real.sin ((2 * (r : ℝ) - 1 / 2) * α) * Real.sin (α / 2)) := by
          rw [h2r1, hv_eq, Real.cos_sub_cos]
          have ha : ((2 * (r : ℝ) - 1) * α + 2 * ((r : ℝ) * α)) / 2 = (2 * (r : ℝ) - 1 / 2) * α := by ring
          have hb : ((2 * (r : ℝ) - 1) * α - 2 * ((r : ℝ) * α)) / 2 = -(α / 2) := by ring
          rw [ha, hb, Real.sin_neg]; ring
        have harg1 : ((2 * r : ℕ) : ℝ) * (π / n) / 2 = (r : ℝ) * α := by dsimp only [α]; push_cast; ring
        have harg2 : (((2 * r : ℕ) : ℝ) - 1 / 2) * (π / n) = (2 * (r : ℝ) - 1 / 2) * α := by
          dsimp only [α]; push_cast; ring
        rw [hnum, hden, harg1, harg2]
        have hden_ne : Real.sin ((2 * (r : ℝ) - 1 / 2) * α) * Real.sin (α / 2) ≠ 0 := by
          intro hz; rw [hz, mul_zero] at hden; linarith
        dsimp only [α] at hden_ne ⊢
        field_simp
      have hlt_M : (1 + v) / (Real.cos (((2 * r - 1 : ℕ) : ℝ) * α) - v) < targetBE n := by
        rw [hA1_form]
        exact cos_sq_div_sin_lt_targetBE hn (by omega) (by omega)
      have hstrict := lt_of_le_of_lt (le_trans hleft_b.1 hA1_step) hlt_M
      exact ⟨le_of_lt hstrict, fun heq => absurd heq (ne_of_lt hstrict)⟩
  · -- SUBCASE A2: s + 2 ≤ d
    have hstrict := caseA_subcaseA2_helper hn h2r_lt emb y hy_mem hhi_strict hv_Ioo hv_ne_tau
      hy_hit hτ_lt_iff hy_lt_iff hCaseA (by omega) hang_s hτs_ge hτs_gt_v hleft_b.1
    exact ⟨le_of_lt hstrict, fun heq => absurd heq (ne_of_lt hstrict)⟩

/-- Helper for Subcase B2 (`2 ≤ s`): left telescoping product + strict bound `< targetBE n`. -/
private lemma caseB_subcaseB2_helper {n d r s K : ℕ} (hn : 3 ≤ n) (h2r_lt : 2 * r < n)
    (hr0 : r ≠ 0) (emb : Fin d ↪o Fin (n / 2)) (y : Fin d → ℝ)
    (hy_mem : ∀ j : Fin d, -1 ≤ y j ∧ y j ≤ 1)
    (hlo_strict : ∀ (j : Fin d) (h : 0 < j.1), tNode0 n (emb ⟨j.1 - 1, by omega⟩) < y j)
    (hv_Ioo : -1 < cosNode n r ∧ cosNode n r < 1)
    (hv_ne_tau : ∀ j : Fin d, cosNode n r ≠ tNode0 n (emb j))
    (hy_hit : ∀ j : Fin d, y j ≠ cosNode n r)
    (hτ_lt_iff : ∀ j : Fin d, tNode0 n (emb j) < cosNode n r ↔ j.1 < s)
    (hy_lt_iff : ∀ j : Fin d, y j < cosNode n r ↔ j.1 < K)
    (hs_le : s ≤ d) (hCaseB : s = K + 1) (hs2 : 2 ≤ s)
    (hang_s1 : 2 * r < 2 * (n / 2 - 1 - (emb ⟨s - 1, by omega⟩).1) + 1)
    (hτs1_le : tNode0 n (emb ⟨s - 1, by omega⟩) ≤ -Real.cos (((n - 2 * r - 1 : ℕ) : ℝ) * (π / n)))
    (_hτs1_lt_v : tNode0 n (emb ⟨s - 1, by omega⟩) < cosNode n r)
    (hv_k0 : cosNode n r = -Real.cos (((n - 2 * r : ℕ) : ℝ) * (π / n)))
    (hright_le : (∏ k ∈ Finset.Ico (s - 1) d,
        (|cosNode n r - (if h : k < d then y ⟨k, h⟩ else 0)| /
         |cosNode n r - (if h : k < d then tNode0 n (emb ⟨k, h⟩) else 0)|)) ≤
        (1 - cosNode n r) / (cosNode n r - tNode0 n (emb ⟨s - 1, by omega⟩))) :
    (∏ k ∈ Finset.Ico 0 (s - 1),
        (|cosNode n r - (if h : k < d then y ⟨k, h⟩ else 0)| /
         |cosNode n r - (if h : k < d then tNode0 n (emb ⟨k, h⟩) else 0)|)) *
      (∏ k ∈ Finset.Ico (s - 1) d,
        (|cosNode n r - (if h : k < d then y ⟨k, h⟩ else 0)| /
         |cosNode n r - (if h : k < d then tNode0 n (emb ⟨k, h⟩) else 0)|)) <
      targetBE n := by
  set v : ℝ := cosNode n r
  set τ : Fin d → ℝ := fun k => tNode0 n (emb k)
  let τe : ℕ → ℝ := fun idx =>
    if h0 : idx = 0 then -1
    else if hd1 : idx ≤ d then τ ⟨idx - 1, by omega⟩
    else 1
  let yNat : ℕ → ℝ := fun k => if h : k < d then y ⟨k, h⟩ else 0
  let τNat : ℕ → ℝ := fun k => if h : k < d then τ ⟨k, h⟩ else 0
  have hs1_lt_d : s - 1 < d := by omega
  have hs2_lt_d : s - 2 < d := by omega
  have hterm_pos : ∀ k, k < d → 0 < |v - yNat k| / |v - τNat k| := by
    intro k hk
    dsimp only [yNat, τNat]; simp only [hk, ↓reduceDIte]
    exact div_pos (abs_pos.mpr (sub_ne_zero.mpr (Ne.symm (hy_hit ⟨k, hk⟩))))
      (abs_pos.mpr (sub_ne_zero.mpr (hv_ne_tau ⟨k, hk⟩)))
  have hτe_lo : ∀ j : Fin d, τe j.1 ≤ y j := by
    intro j; dsimp only [τe]
    by_cases hj0 : j.1 = 0
    · simp only [hj0, ↓reduceDIte]; exact (hy_mem j).1
    · have hle : j.1 ≤ d := le_of_lt j.2
      simp only [hj0, hle, ↓reduceDIte]
      exact le_of_lt (hlo_strict j (by omega))
  have hleft_le : (∏ k ∈ Finset.Ico 0 (s - 1), (|v - yNat k| / |v - τNat k|)) ≤
      (1 + v) / (v - τ ⟨s - 2, hs2_lt_d⟩) := by
    have hstep : ∀ k ∈ Finset.Ico 0 (s - 1),
        |v - yNat k| / |v - τNat k| ≤ (v - τe k) / (v - τe (k + 1)) := by
      intro k hk
      have hks : k < s - 1 := (Finset.mem_Ico.mp hk).2
      have hkd : k < d := by omega
      have hy_lt_v : y ⟨k, hkd⟩ < v := (hy_lt_iff ⟨k, hkd⟩).mpr (by dsimp; omega)
      have hτ_lt_v : τ ⟨k, hkd⟩ < v := (hτ_lt_iff ⟨k, hkd⟩).mpr (by dsimp; omega)
      have hnum : |v - yNat k| = v - y ⟨k, hkd⟩ := by
        dsimp only [yNat]; simp only [hkd, ↓reduceDIte]; exact abs_of_pos (by linarith)
      have hden : |v - τNat k| = v - τ ⟨k, hkd⟩ := by
        dsimp only [τNat]; simp only [hkd, ↓reduceDIte]; exact abs_of_pos (by linarith)
      have hτek1 : τe (k + 1) = τ ⟨k, hkd⟩ := by
        dsimp only [τe]; simp only [show k + 1 ≠ 0 by omega, show k + 1 ≤ d by omega, ↓reduceDIte]; congr 1
      rw [hnum, hden, hτek1]
      exact div_le_div_of_nonneg_right (by linarith [hτe_lo ⟨k, hkd⟩]) (by linarith)
    have htele : (∏ k ∈ Finset.Ico 0 (s - 1), ((v - τe k) / (v - τe (k + 1)))) =
        (1 + v) / (v - τ ⟨s - 2, hs2_lt_d⟩) := by
      have h1 := prod_Ico_div_succ (Nat.zero_le (s - 1))
        (f := fun k => v - τe k) (fun k _ hks => by
          by_cases hk0 : k = 0
          · rw [hk0]; dsimp only [τe]; simp; linarith [hv_Ioo.1]
          · have hk1d : k - 1 < d := by omega
            have hτlt : τ ⟨k - 1, hk1d⟩ < v := (hτ_lt_iff ⟨k - 1, hk1d⟩).mpr (by dsimp; omega)
            have h2 : τe k = τ ⟨k - 1, hk1d⟩ := by
              dsimp only [τe]; simp only [hk0, show k ≤ d by omega, ↓reduceDIte]
            rw [h2]; linarith)
      have hτe0 : v - τe 0 = 1 + v := by dsimp only [τe]; simp; ring
      have hτes1 : τe (s - 1) = τ ⟨s - 2, hs2_lt_d⟩ := by
        dsimp only [τe]
        simp only [show s - 1 ≠ 0 by omega, show s - 1 ≤ d by omega, ↓reduceDIte]
        congr 1
      rw [h1, hτe0, hτes1]
    rw [← htele]
    exact (prod_Ico_le_strict 0 (s - 1) _ _
      (fun k hk => hterm_pos k (by have := (Finset.mem_Ico.mp hk).2; omega)) hstep).1
  set α : ℝ := π / n
  set k0 : ℕ := n - 2 * r
  have hα_pos : 0 < α := by positivity
  have hn_pos : (0 : ℝ) < n := by positivity
  have hemb_lt : (emb ⟨s - 2, hs2_lt_d⟩).1 < (emb ⟨s - 1, hs1_lt_d⟩).1 :=
    emb.strictMono (Fin.mk_lt_mk.mpr (by omega))
  have hk0_ge4 : 4 ≤ k0 := by
    have h1 : 2 * (n / 2 - 1 - (emb ⟨s - 2, hs2_lt_d⟩).1) + 1 < n := by
      have := (emb ⟨s - 2, hs2_lt_d⟩).2; omega
    omega
  have hn5 : 5 ≤ n := by omega
  have hτs2_le : τ ⟨s - 2, hs2_lt_d⟩ ≤ -Real.cos (((k0 - 3 : ℕ) : ℝ) * α) := by
    have hnat_ge : 2 * r + 3 ≤ 2 * (n / 2 - 1 - (emb ⟨s - 2, hs2_lt_d⟩).1) + 1 := by omega
    have hneg_cos : -Real.cos (((k0 - 3 : ℕ) : ℝ) * α) = Real.cos (((2 * r + 3 : ℕ) : ℝ) * α) := by
      rw [← Real.cos_pi_sub]; congr 1
      have hk3 : ((k0 - 3 : ℕ) : ℝ) = (n : ℝ) - ((2 * r + 3 : ℕ) : ℝ) := by
        have hnat : k0 - 3 = n - (2 * r + 3) := by omega
        rw [hnat, Nat.cast_sub (by omega : 2 * r + 3 ≤ n)]
      rw [hk3]; dsimp only [α]; field_simp; ring
    rw [hneg_cos]; dsimp only [τ]; unfold tNode0
    have harg : ((2 * (n / 2 - 1 - (emb ⟨s - 2, hs2_lt_d⟩).1) + 1 : ℕ) : ℝ) * π / n =
        ((2 * (n / 2 - 1 - (emb ⟨s - 2, hs2_lt_d⟩).1) + 1 : ℕ) : ℝ) * α := by dsimp only [α]; ring
    rw [harg]
    apply Real.strictAntiOn_cos.antitoneOn
    · refine ⟨by positivity, ?_⟩
      dsimp only [α]; rw [mul_div_assoc', div_le_iff₀ hn_pos]
      have : ((2 * r + 3 : ℕ) : ℝ) ≤ n := by exact_mod_cast (show 2 * r + 3 ≤ n by omega)
      nlinarith [Real.pi_pos]
    · refine ⟨by positivity, ?_⟩
      dsimp only [α]; rw [mul_div_assoc', div_le_iff₀ hn_pos]
      have hlt : 2 * (n / 2 - 1 - (emb ⟨s - 2, hs2_lt_d⟩).1) + 1 ≤ n := by
        have := (emb ⟨s - 2, hs2_lt_d⟩).2; omega
      have : ((2 * (n / 2 - 1 - (emb ⟨s - 2, hs2_lt_d⟩).1) + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast hlt
      nlinarith [Real.pi_pos]
    · exact mul_le_mul_of_nonneg_right (by exact_mod_cast hnat_ge) (le_of_lt hα_pos)
  set ψ : ℝ := (k0 : ℝ) * α
  have hψ_lo : 4 * (π / n) ≤ ψ := by
    dsimp only [ψ, α]; have : (4 : ℝ) ≤ k0 := by exact_mod_cast hk0_ge4
    nlinarith
  have hψ_hi : ψ ≤ π - π / n := by
    dsimp only [ψ, α]
    have hle : (k0 : ℝ) + 1 ≤ n := by exact_mod_cast (show k0 + 1 ≤ n by omega)
    have : ((k0 : ℝ) + 1) * (π / n) ≤ π := by
      rw [mul_div_assoc', div_le_iff₀ hn_pos]
      nlinarith [Real.pi_pos]
    linarith
  have hτs2_lt_v : τ ⟨s - 2, hs2_lt_d⟩ < v := (hτ_lt_iff ⟨s - 2, hs2_lt_d⟩).mpr (by dsimp; omega)
  have hmul1 := mul_le_mul hleft_le hright_le
    (Finset.prod_nonneg fun k hk => le_of_lt (hterm_pos k (Finset.mem_Ico.mp hk).2))
    (div_nonneg (by linarith [hv_Ioo.1]) (by linarith))
  have h1_v2 : (1 + v) / (v - τ ⟨s - 2, hs2_lt_d⟩) * ((1 - v) / (v - τ ⟨s - 1, hs1_lt_d⟩)) =
      Real.sin ψ ^ 2 / ((v - τ ⟨s - 1, hs1_lt_d⟩) * (v - τ ⟨s - 2, hs2_lt_d⟩)) := by
    rw [hv_k0, div_mul_div_comm]
    have hsin2 : (1 + -Real.cos ψ) * (1 - -Real.cos ψ) = Real.sin ψ ^ 2 := by
      nlinarith [Real.sin_sq_add_cos_sq ψ]
    rw [hsin2]; ring
  rw [h1_v2] at hmul1
  have hd1_le : Real.cos (ψ - π / n) - Real.cos ψ ≤ v - τ ⟨s - 1, hs1_lt_d⟩ := by
    have : ψ - π / n = ((k0 - 1 : ℕ) : ℝ) * α := by
      dsimp only [ψ, α]; rw [Nat.cast_sub (by omega : 1 ≤ k0)]; push_cast; ring
    rw [this]; linarith [hv_k0, hτs1_le]
  have hd2_le : Real.cos (ψ - 3 * (π / n)) - Real.cos ψ ≤ v - τ ⟨s - 2, hs2_lt_d⟩ := by
    have : ψ - 3 * (π / n) = ((k0 - 3 : ℕ) : ℝ) * α := by
      dsimp only [ψ, α]; rw [Nat.cast_sub (by omega : 3 ≤ k0)]; push_cast; ring
    rw [this]; linarith [hv_k0, hτs2_le]
  exact lt_of_le_of_lt hmul1 (subcase_A2_combine hn5 hψ_lo hψ_hi hd1_le hd2_le)

/-- Case B (`s = K + 1`) bound on `∏ |v - y_j| / |v - τ_j|` at an interior node `v = cos(2πr/n)`. -/
private lemma caseB_interlace_bound {n d r s K : ℕ} (hn : 3 ≤ n) (hd : 1 ≤ d)
    (h2r_lt : 2 * r < n) (hr0 : r ≠ 0)
    (emb : Fin d ↪o Fin (n / 2)) (y : Fin d → ℝ)
    (hy_mem : ∀ j : Fin d, -1 ≤ y j ∧ y j ≤ 1)
    (hlo_strict : ∀ (j : Fin d) (h : 0 < j.1), tNode0 n (emb ⟨j.1 - 1, by omega⟩) < y j)
    (hhi_strict : ∀ (j : Fin d) (h : j.1 + 1 < d), y j < tNode0 n (emb ⟨j.1 + 1, h⟩))
    (hv_Ioo : -1 < cosNode n r ∧ cosNode n r < 1)
    (hv_ne_tau : ∀ j : Fin d, cosNode n r ≠ tNode0 n (emb j))
    (hy_hit : ∀ j : Fin d, y j ≠ cosNode n r)
    (hτ_lt_iff : ∀ j : Fin d, tNode0 n (emb j) < cosNode n r ↔ j.1 < s)
    (hy_lt_iff : ∀ j : Fin d, y j < cosNode n r ↔ j.1 < K)
    (hs_le : s ≤ d) (hCaseB : s = K + 1) :
    (∏ j : Fin d, (|cosNode n r - y j| / |cosNode n r - tNode0 n (emb j)|)) ≤ targetBE n ∧
    ((∏ j : Fin d, (|cosNode n r - y j| / |cosNode n r - tNode0 n (emb j)|)) = targetBE n →
      d = 1 ∧ Even n ∧ r = n / 2 - 1 ∧ tNode0 n (emb ⟨0, hd⟩) = -Real.cos (π / n) ∧ y ⟨0, hd⟩ = 1) := by
  set v : ℝ := cosNode n r
  set τ : Fin d → ℝ := fun k => tNode0 n (emb k)
  let τe : ℕ → ℝ := fun idx =>
    if h0 : idx = 0 then -1
    else if hd1 : idx ≤ d then τ ⟨idx - 1, by omega⟩
    else 1
  have hτe_lo : ∀ j : Fin d, τe j.1 ≤ y j ∧ (0 < j.1 → τe j.1 < y j) := by
    intro j; dsimp only [τe]
    by_cases hj0 : j.1 = 0
    · simp only [hj0, ↓reduceDIte]; exact ⟨(hy_mem j).1, fun h => by omega⟩
    · have hle : j.1 ≤ d := le_of_lt j.2
      simp only [hj0, hle, ↓reduceDIte]
      have hstr := hlo_strict j (by omega)
      exact ⟨le_of_lt hstr, fun _ => hstr⟩
  have hτe_hi : ∀ j : Fin d, y j ≤ τe (j.1 + 2) ∧ (j.1 + 1 < d → y j < τe (j.1 + 2)) := by
    intro j; dsimp only [τe]
    by_cases hjd : j.1 + 1 < d
    · have h1 : j.1 + 2 ≠ 0 := by omega
      have h2 : j.1 + 2 ≤ d := by omega
      simp only [h1, h2, ↓reduceDIte]
      have hstr := hhi_strict j hjd
      have heq_idx : (⟨j.1 + 2 - 1, by omega⟩ : Fin d) = ⟨j.1 + 1, hjd⟩ := by ext; simp
      rw [heq_idx]; exact ⟨le_of_lt hstr, fun _ => hstr⟩
    · have h1 : j.1 + 2 ≠ 0 := by omega
      have h2 : ¬ j.1 + 2 ≤ d := by omega
      simp only [h1, h2, ↓reduceDIte]; exact ⟨(hy_mem j).2, fun h => by omega⟩
  let yNat : ℕ → ℝ := fun k => if h : k < d then y ⟨k, h⟩ else 0
  let τNat : ℕ → ℝ := fun k => if h : k < d then τ ⟨k, h⟩ else 0
  have hprod_Ico : (∏ j : Fin d, (|v - y j| / |v - τ j|)) =
      ∏ k ∈ Finset.Ico 0 d, (|v - yNat k| / |v - τNat k|) := by
    rw [Nat.Ico_zero_eq_range, ← Fin.prod_univ_eq_prod_range]
    refine Finset.prod_congr rfl fun j _ => ?_
    dsimp only [yNat, τNat]; simp only [j.2, ↓reduceDIte]
  have hterm_pos : ∀ k < d, 0 < |v - yNat k| / |v - τNat k| := by
    intro k hk; dsimp only [yNat, τNat]; simp only [hk, ↓reduceDIte]
    exact div_pos (abs_pos.mpr (sub_ne_zero.mpr (Ne.symm (hy_hit ⟨k, hk⟩))))
                  (abs_pos.mpr (sub_ne_zero.mpr (hv_ne_tau ⟨k, hk⟩)))
  have hs_pos : 1 ≤ s := by omega
  have hs1_lt_d : s - 1 < d := by omega
  rw [hprod_Ico, ← Finset.prod_Ico_consecutive _ (Nat.zero_le (s - 1)) (by omega : s - 1 ≤ d)]
  have hright_step : ∀ k ∈ Finset.Ico (s - 1) d,
      |v - yNat k| / |v - τNat k| ≤ (τe (k + 2) - v) / |v - τNat k| ∧
      (k + 1 < d → |v - yNat k| / |v - τNat k| < (τe (k + 2) - v) / |v - τNat k|) ∧
      (k + 1 = d → y ⟨d - 1, by omega⟩ < 1 →
        |v - yNat k| / |v - τNat k| < (τe (k + 2) - v) / |v - τNat k|) := by
    intro k hk
    have hks : s - 1 ≤ k := (Finset.mem_Ico.mp hk).1
    have hkd : k < d := (Finset.mem_Ico.mp hk).2
    have hy_gt_v : v < y ⟨k, hkd⟩ := by
      have hnot : ¬ y ⟨k, hkd⟩ < v := mt (hy_lt_iff ⟨k, hkd⟩).mp (by dsimp; omega)
      push Not at hnot; exact lt_of_le_of_ne hnot (Ne.symm (hy_hit ⟨k, hkd⟩))
    have hden_pos : 0 < |v - τNat k| := by
      dsimp only [τNat]; simp only [hkd, ↓reduceDIte]
      exact abs_pos.mpr (sub_ne_zero.mpr (hv_ne_tau ⟨k, hkd⟩))
    have hnum : |v - yNat k| = y ⟨k, hkd⟩ - v := by
      dsimp only [yNat]; simp only [hkd, ↓reduceDIte]; rw [abs_of_neg (by linarith)]; ring
    have hhi := hτe_hi ⟨k, hkd⟩
    rw [hnum]
    refine ⟨div_le_div_of_nonneg_right (by linarith [hhi.1]) (le_of_lt hden_pos),
      fun hlt => div_lt_div_of_pos_right (by linarith [hhi.2 hlt]) hden_pos,
      fun heq hyd => ?_⟩
    have hτed : τe (k + 2) = 1 := by
      dsimp only [τe]; simp only [show k + 2 ≠ 0 by omega, show ¬ k + 2 ≤ d by omega, ↓reduceDIte]
    have hidx : (⟨k, hkd⟩ : Fin d) = ⟨d - 1, by omega⟩ := by ext; dsimp; omega
    rw [hτed, hidx]
    exact div_lt_div_of_pos_right (by linarith) hden_pos
  have hτs1_lt_v : τ ⟨s - 1, hs1_lt_d⟩ < v := (hτ_lt_iff ⟨s - 1, hs1_lt_d⟩).mpr (by dsimp; omega)
  have hright_tele : (∏ k ∈ Finset.Ico (s - 1) d, ((τe (k + 2) - v) / |v - τNat k|)) =
      (1 - v) / (v - τ ⟨s - 1, hs1_lt_d⟩) := by
    rw [← Finset.prod_Ico_consecutive _ (by omega : s - 1 ≤ s) hs_le]
    have hfirst : (∏ k ∈ Finset.Ico (s - 1) s, ((τe (k + 2) - v) / |v - τNat k|)) =
        (τe (s + 1) - v) / (v - τ ⟨s - 1, hs1_lt_d⟩) := by
      have hico : Finset.Ico (s - 1) s = {s - 1} := by
        ext x; simp only [Finset.mem_Ico, Finset.mem_singleton]; omega
      rw [hico, Finset.prod_singleton]
      have hsub : s - 1 + 2 = s + 1 := by omega
      have habs : |v - τNat (s - 1)| = v - τ ⟨s - 1, hs1_lt_d⟩ := by
        dsimp only [τNat]; simp only [hs1_lt_d, ↓reduceDIte]; exact abs_of_pos (by linarith)
      rw [hsub, habs]
    have hrest : (∏ k ∈ Finset.Ico s d, ((τe (k + 2) - v) / |v - τNat k|)) =
        (1 - v) / (τe (s + 1) - v) := by
      have hcongr : (∏ k ∈ Finset.Ico s d, ((τe (k + 2) - v) / |v - τNat k|)) =
          ∏ k ∈ Finset.Ico s d, ((τe (k + 2) - v) / (τe (k + 1) - v)) := by
        refine Finset.prod_congr rfl fun k hk => ?_
        have hks : s ≤ k := (Finset.mem_Ico.mp hk).1
        have hkd : k < d := (Finset.mem_Ico.mp hk).2
        have hτgt : v < τ ⟨k, hkd⟩ := by
          have hnot : ¬ τ ⟨k, hkd⟩ < v := mt (hτ_lt_iff ⟨k, hkd⟩).mp (by dsimp; omega)
          push Not at hnot; exact lt_of_le_of_ne hnot (hv_ne_tau ⟨k, hkd⟩)
        have habs : |v - τNat k| = τ ⟨k, hkd⟩ - v := by
          dsimp only [τNat]; simp only [hkd, ↓reduceDIte]; rw [abs_of_neg (by linarith)]; ring
        have hτek1 : τe (k + 1) = τ ⟨k, hkd⟩ := by
          dsimp only [τe]; simp only [show k + 1 ≠ 0 by omega, show k + 1 ≤ d by omega, ↓reduceDIte]; congr 1
        rw [habs, hτek1]
      rw [hcongr]
      have h1 := prod_Ico_succ_div (a := s) (b := d) hs_le
        (f := fun k => τe (k + 1) - v) (fun k hk1 hk2 => by
          by_cases hkd : k < d
          · have hτek : τe (k + 1) = τ ⟨k, hkd⟩ := by
              dsimp only [τe]; simp only [show k + 1 ≠ 0 by omega, show k + 1 ≤ d by omega, ↓reduceDIte]; congr 1
            rw [hτek]
            have hnot : ¬ τ ⟨k, hkd⟩ < v := mt (hτ_lt_iff ⟨k, hkd⟩).mp (by dsimp; omega)
            push Not at hnot
            have hgt : v < τ ⟨k, hkd⟩ := lt_of_le_of_ne hnot (hv_ne_tau ⟨k, hkd⟩)
            linarith
          · have hkd_eq : k = d := by omega
            rw [hkd_eq]
            have hτed : τe (d + 1) = 1 := by
              dsimp only [τe]; simp only [show d + 1 ≠ 0 by omega, show ¬ d + 1 ≤ d by omega, ↓reduceDIte]
            rw [hτed]; linarith [hv_Ioo.2])
      have hτed : τe (d + 1) = 1 := by
        dsimp only [τe]; simp only [show d + 1 ≠ 0 by omega, show ¬ d + 1 ≤ d by omega, ↓reduceDIte]
      simpa only [show ∀ k, k + 1 + 1 = k + 2 from fun _ => rfl, hτed] using h1
    rw [hfirst, hrest]
    have hτes1_ne : τe (s + 1) - v ≠ 0 := by
      by_cases hsd : s < d
      · have hτek : τe (s + 1) = τ ⟨s, hsd⟩ := by
          dsimp only [τe]; simp only [show s + 1 ≠ 0 by omega, show s + 1 ≤ d by omega, ↓reduceDIte]; congr 1
        rw [hτek]
        have hnot : ¬ τ ⟨s, hsd⟩ < v := mt (hτ_lt_iff ⟨s, hsd⟩).mp (by simp)
        push Not at hnot
        have hgt : v < τ ⟨s, hsd⟩ := lt_of_le_of_ne hnot (hv_ne_tau ⟨s, hsd⟩)
        linarith
      · have hsd_eq : s = d := by omega
        rw [hsd_eq]
        have hτed : τe (d + 1) = 1 := by
          dsimp only [τe]; simp only [show d + 1 ≠ 0 by omega, show ¬ d + 1 ≤ d by omega, ↓reduceDIte]
        rw [hτed]; linarith [hv_Ioo.2]
    have hden_ne : v - τ ⟨s - 1, hs1_lt_d⟩ ≠ 0 := by linarith
    field_simp
  have hright_b := prod_Ico_le_strict (s - 1) d
    (fun k => |v - yNat k| / |v - τNat k|)
    (fun k => (τe (k + 2) - v) / |v - τNat k|)
    (fun k hk => hterm_pos k (Finset.mem_Ico.mp hk).2)
    (fun k hk => (hright_step k hk).1)
  rw [hright_tele] at hright_b
  set α : ℝ := π / n
  have hα_pos : 0 < α := by positivity
  have hn_pos : (0 : ℝ) < n := by positivity
  set k0 : ℕ := n - 2 * r
  have hang_s1 : 2 * r < 2 * (n / 2 - 1 - (emb ⟨s - 1, hs1_lt_d⟩).1) + 1 := by
    have hgt_ang : ((2 * r : ℕ) : ℝ) * α <
        ((2 * (n / 2 - 1 - (emb ⟨s - 1, hs1_lt_d⟩).1) + 1 : ℕ) : ℝ) * α := by
      by_contra hle_ang; push Not at hle_ang
      have hge_cos : v ≤ τ ⟨s - 1, hs1_lt_d⟩ := by
        dsimp only [τ, v]; unfold tNode0 cosNode
        apply Real.strictAntiOn_cos.antitoneOn
        · refine ⟨by positivity, ?_⟩
          rw [div_le_iff₀ hn_pos]
          have hlt : 2 * (n / 2 - 1 - (emb ⟨s - 1, hs1_lt_d⟩).1) + 1 ≤ n := by
            have := (emb ⟨s - 1, hs1_lt_d⟩).2; omega
          have : ((2 * (n / 2 - 1 - (emb ⟨s - 1, hs1_lt_d⟩).1) + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast hlt
          nlinarith [Real.pi_pos]
        · refine ⟨by positivity, ?_⟩
          rw [div_le_iff₀ hn_pos]; have : 2 * (r : ℝ) ≤ n := by exact_mod_cast (show 2 * r ≤ n by omega)
          nlinarith [Real.pi_pos]
        · dsimp only [α] at hle_ang
          have h1 : 2 * π * (r : ℝ) / n = ((2 * r : ℕ) : ℝ) * (π / n) := by push_cast; ring
          have h2 : ((2 * (n / 2 - 1 - (emb ⟨s - 1, hs1_lt_d⟩).1) + 1 : ℕ) : ℝ) * π / n =
              ((2 * (n / 2 - 1 - (emb ⟨s - 1, hs1_lt_d⟩).1) + 1 : ℕ) : ℝ) * (π / n) := by ring
          linarith
      linarith
    exact_mod_cast lt_of_mul_lt_mul_right hgt_ang (le_of_lt hα_pos)
  have hk0_ge2 : 2 ≤ k0 := by
    have hlt : 2 * (n / 2 - 1 - (emb ⟨s - 1, hs1_lt_d⟩).1) + 1 < n := by
      have := (emb ⟨s - 1, hs1_lt_d⟩).2; omega
    omega
  have hk0_le : k0 ≤ n - 2 := by omega
  have hv_k0 : v = -Real.cos ((k0 : ℝ) * α) := by
    dsimp only [v, α]; unfold cosNode
    have harg : 2 * π * (r : ℝ) / n = π - (k0 : ℝ) * (π / n) := by
      have hkcast : (k0 : ℝ) = (n : ℝ) - 2 * (r : ℝ) := by
        dsimp only [k0]; rw [Nat.cast_sub (by omega : 2 * r ≤ n)]; push_cast; ring
      rw [hkcast]; field_simp; ring
    rw [harg, Real.cos_pi_sub]
  have hτs1_le : τ ⟨s - 1, hs1_lt_d⟩ ≤ -Real.cos (((k0 - 1 : ℕ) : ℝ) * α) := by
    have hnat_ge : 2 * r + 1 ≤ 2 * (n / 2 - 1 - (emb ⟨s - 1, hs1_lt_d⟩).1) + 1 := by omega
    have hneg_cos : -Real.cos (((k0 - 1 : ℕ) : ℝ) * α) = Real.cos (((2 * r + 1 : ℕ) : ℝ) * α) := by
      rw [← Real.cos_pi_sub]; congr 1
      have hk1 : ((k0 - 1 : ℕ) : ℝ) = (n : ℝ) - ((2 * r + 1 : ℕ) : ℝ) := by
        have hnat : k0 - 1 = n - (2 * r + 1) := by omega
        rw [hnat, Nat.cast_sub (by omega : 2 * r + 1 ≤ n)]
      rw [hk1]; dsimp only [α]; field_simp; ring
    rw [hneg_cos]; dsimp only [τ]; unfold tNode0
    have harg : ((2 * (n / 2 - 1 - (emb ⟨s - 1, hs1_lt_d⟩).1) + 1 : ℕ) : ℝ) * π / n =
        ((2 * (n / 2 - 1 - (emb ⟨s - 1, hs1_lt_d⟩).1) + 1 : ℕ) : ℝ) * α := by dsimp only [α]; ring
    rw [harg]
    apply Real.strictAntiOn_cos.antitoneOn
    · refine ⟨by positivity, ?_⟩
      dsimp only [α]; rw [mul_div_assoc', div_le_iff₀ hn_pos]
      have : ((2 * r + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast (show 2 * r + 1 ≤ n by omega)
      nlinarith [Real.pi_pos]
    · refine ⟨by positivity, ?_⟩
      dsimp only [α]; rw [mul_div_assoc', div_le_iff₀ hn_pos]
      have hlt : 2 * (n / 2 - 1 - (emb ⟨s - 1, hs1_lt_d⟩).1) + 1 ≤ n := by
        have := (emb ⟨s - 1, hs1_lt_d⟩).2; omega
      have : ((2 * (n / 2 - 1 - (emb ⟨s - 1, hs1_lt_d⟩).1) + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast hlt
      nlinarith [Real.pi_pos]
    · exact mul_le_mul_of_nonneg_right (by exact_mod_cast hnat_ge) (le_of_lt hα_pos)
  by_cases hB1 : s = 1
  · have hleft1 : (∏ k ∈ Finset.Ico 0 (s - 1), (|v - yNat k| / |v - τNat k|)) = 1 := by
      rw [hB1]; simp
    rw [hleft1, one_mul]
    have hdiff_pos : 0 < Real.cos (((k0 - 1 : ℕ) : ℝ) * α) - Real.cos ((k0 : ℝ) * α) := by
      have hlt : Real.cos ((k0 : ℝ) * α) < Real.cos (((k0 - 1 : ℕ) : ℝ) * α) := by
        apply Real.strictAntiOn_cos
        · refine ⟨by positivity, ?_⟩
          dsimp only [α]; rw [mul_div_assoc', div_le_iff₀ hn_pos]
          have : ((k0 - 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast (show k0 - 1 ≤ n by omega)
          nlinarith [Real.pi_pos]
        · refine ⟨by positivity, ?_⟩
          dsimp only [α]; rw [mul_div_assoc', div_le_iff₀ hn_pos]
          have : (k0 : ℝ) ≤ n := by exact_mod_cast (show k0 ≤ n by omega)
          nlinarith [Real.pi_pos]
        · exact mul_lt_mul_of_pos_right (by exact_mod_cast (show k0 - 1 < k0 by omega)) hα_pos
      linarith
    have hB1_step : (1 - v) / (v - τ ⟨s - 1, hs1_lt_d⟩) ≤
        (1 + Real.cos ((k0 : ℝ) * α)) /
          (Real.cos (((k0 - 1 : ℕ) : ℝ) * α) - Real.cos ((k0 : ℝ) * α)) := by
      have h1 : 1 - v = 1 + Real.cos ((k0 : ℝ) * α) := by rw [hv_k0]; ring
      rw [h1]
      exact div_le_div_of_nonneg_left (by linarith [hv_Ioo.2]) hdiff_pos (by linarith [hv_k0, hτs1_le])
    by_cases hk02 : k0 = 2
    · have heven_n : Even n := ⟨r + 1, by omega⟩
      have hr_eq : r = n / 2 - 1 := by omega
      have hB1_eq : (1 + Real.cos ((k0 : ℝ) * α)) /
          (Real.cos (((k0 - 1 : ℕ) : ℝ) * α) - Real.cos ((k0 : ℝ) * α)) = targetBE n := by
        rw [hk02]; dsimp only [α]; unfold targetBE
        have h1 : ((2 - 1 : ℕ) : ℝ) * (π / n) = π / n := by norm_num
        have h2 : ((2 : ℕ) : ℝ) * (π / n) = 2 * π / n := by push_cast; ring
        rw [h1, h2]
      have hle_M : (∏ k ∈ Finset.Ico (s - 1) d, (|v - yNat k| / |v - τNat k|)) ≤ targetBE n :=
        le_trans hright_b.1 (le_trans hB1_step (le_of_eq hB1_eq))
      refine ⟨hle_M, fun heq => ?_⟩
      have hd1 : d = 1 := by
        by_contra hd_ne
        have hlt := hright_b.2 ⟨0, Finset.mem_Ico.mpr ⟨by omega, by omega⟩,
          (hright_step 0 (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)).2.1 (by omega)⟩
        linarith
      have hy0_eq : y ⟨0, hd⟩ = 1 := by
        by_contra hy_ne
        have hy_lt : y ⟨0, hd⟩ < 1 := lt_of_le_of_ne (hy_mem ⟨0, hd⟩).2 hy_ne
        have hidx : (⟨d - 1, by omega⟩ : Fin d) = ⟨0, hd⟩ := by ext; omega
        have hlt := hright_b.2 ⟨0, Finset.mem_Ico.mpr ⟨by omega, by omega⟩,
          (hright_step 0 (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)).2.2 (by omega) (by rwa [hidx])⟩
        linarith
      have hτ0_eq : τ ⟨0, hd⟩ = -Real.cos (π / n) := by
        have hEq_div : (1 - v) / (v - τ ⟨s - 1, hs1_lt_d⟩) =
            (1 + Real.cos ((k0 : ℝ) * α)) /
              (Real.cos (((k0 - 1 : ℕ) : ℝ) * α) - Real.cos ((k0 : ℝ) * α)) := by linarith
        have h1v : 1 - v = 1 + Real.cos ((k0 : ℝ) * α) := by rw [hv_k0]; ring
        have h1v_ne : 1 - v ≠ 0 := by linarith [hv_Ioo.2]
        rw [← h1v] at hEq_div
        have hden_eq : v - τ ⟨s - 1, hs1_lt_d⟩ =
            Real.cos (((k0 - 1 : ℕ) : ℝ) * α) - Real.cos ((k0 : ℝ) * α) := by
          have h1 := (div_eq_div_iff (by linarith) (ne_of_gt hdiff_pos)).mp hEq_div
          exact (mul_left_cancel₀ h1v_ne (by linarith :
            (1 - v) * (Real.cos (((k0 - 1 : ℕ) : ℝ) * α) - Real.cos ((k0 : ℝ) * α)) =
            (1 - v) * (v - τ ⟨s - 1, hs1_lt_d⟩))).symm
        have hidx : (⟨0, hd⟩ : Fin d) = ⟨s - 1, hs1_lt_d⟩ := by ext; omega
        rw [hidx]
        have hcos_eq : Real.cos (((k0 - 1 : ℕ) : ℝ) * α) = Real.cos (π / n) := by
          rw [hk02]; dsimp only [α]; simp
        linarith [hv_k0]
      exact ⟨hd1, heven_n, hr_eq, hτ0_eq, hy0_eq⟩
    · have hk03 : 3 ≤ k0 := by omega
      have hB1_form : (1 + Real.cos ((k0 : ℝ) * α)) /
          (Real.cos (((k0 - 1 : ℕ) : ℝ) * α) - Real.cos ((k0 : ℝ) * α)) =
          Real.cos ((k0 : ℝ) * (π / n) / 2) ^ 2 /
            (Real.sin (((k0 : ℝ) - 1 / 2) * (π / n)) * Real.sin ((π / n) / 2)) := by
        have hnum : 1 + Real.cos ((k0 : ℝ) * α) = 2 * Real.cos ((k0 : ℝ) * α / 2) ^ 2 := by
          have : (k0 : ℝ) * α = 2 * ((k0 : ℝ) * α / 2) := by ring
          rw [this, Real.cos_two_mul]; ring
        have hk1 : ((k0 - 1 : ℕ) : ℝ) * α = ((k0 : ℝ) - 1) * α := by
          rw [Nat.cast_sub (by omega : 1 ≤ k0)]; push_cast; ring
        have hden : Real.cos (((k0 - 1 : ℕ) : ℝ) * α) - Real.cos ((k0 : ℝ) * α) =
            2 * (Real.sin (((k0 : ℝ) - 1 / 2) * α) * Real.sin (α / 2)) := by
          rw [hk1, Real.cos_sub_cos]
          have ha : (((k0 : ℝ) - 1) * α + (k0 : ℝ) * α) / 2 = ((k0 : ℝ) - 1 / 2) * α := by ring
          have hb : (((k0 : ℝ) - 1) * α - (k0 : ℝ) * α) / 2 = -(α / 2) := by ring
          rw [ha, hb, Real.sin_neg]; ring
        rw [hnum, hden]
        have hden_ne : Real.sin (((k0 : ℝ) - 1 / 2) * α) * Real.sin (α / 2) ≠ 0 := by
          intro hz; rw [hz, mul_zero] at hden; linarith
        dsimp only [α] at hden_ne ⊢
        field_simp
      have hlt_M : (1 + Real.cos ((k0 : ℝ) * α)) /
          (Real.cos (((k0 - 1 : ℕ) : ℝ) * α) - Real.cos ((k0 : ℝ) * α)) < targetBE n := by
        rw [hB1_form]
        exact cos_sq_div_sin_lt_targetBE hn hk03 (by omega)
      have hstrict := lt_of_le_of_lt (le_trans hright_b.1 hB1_step) hlt_M
      exact ⟨le_of_lt hstrict, fun heq => absurd heq (ne_of_lt hstrict)⟩
  · -- SUBCASE B2: 2 ≤ s
    have hstrict := caseB_subcaseB2_helper hn h2r_lt hr0 emb y hy_mem hlo_strict hv_Ioo hv_ne_tau
      hy_hit hτ_lt_iff hy_lt_iff hs_le hCaseB (by omega) hang_s1 hτs1_le hτs1_lt_v hv_k0 hright_b.1
    exact ⟨le_of_lt hstrict, fun heq => absurd heq (ne_of_lt hstrict)⟩

/-- The negative ratio product at a single node is at most `targetBE n`. Equality forces `d = 1` and
one of the indicated endpoint configurations. For envelope data with `cn(p) = 1` the product with
its minus sign equals `I_r(p) - 1`. -/
private lemma interlace_node_bound {n d : ℕ} (hn : 3 ≤ n) (hd : 1 ≤ d)
    (emb : Fin d ↪o Fin (n / 2)) (y : Fin d → ℝ)
    (hy_mono : Monotone y)
    (hy_mem : ∀ j : Fin d, -1 ≤ y j ∧ y j ≤ 1)
    (hLk : ∀ k : Fin d, k.1 ≤ (Finset.univ.filter (fun j : Fin d => y j < tNode0 n (emb k))).card ∧
      (Finset.univ.filter (fun j : Fin d => y j < tNode0 n (emb k))).card ≤ k.1 + 1)
    (hlo_strict : ∀ (j : Fin d) (h : 0 < j.1), tNode0 n (emb ⟨j.1 - 1, by omega⟩) < y j)
    (hhi_strict : ∀ (j : Fin d) (h : j.1 + 1 < d), y j < tNode0 n (emb ⟨j.1 + 1, h⟩))
    (r : ℕ) (hr : r ≤ n / 2) :
    - ∏ j : Fin d, ((cosNode n r - y j) / (cosNode n r - tNode0 n (emb j))) ≤ targetBE n ∧
    (- ∏ j : Fin d, ((cosNode n r - y j) / (cosNode n r - tNode0 n (emb j))) = targetBE n →
      d = 1 ∧
      ((r = 1 ∧ tNode0 n (emb ⟨0, hd⟩) = Real.cos (π / n) ∧ y ⟨0, hd⟩ = -1) ∨
       (Even n ∧ r = n / 2 - 1 ∧ tNode0 n (emb ⟨0, hd⟩) = -Real.cos (π / n) ∧ y ⟨0, hd⟩ = 1))) := by
  have hn2 : 2 ≤ n := by omega
  set v : ℝ := cosNode n r
  set τ : Fin d → ℝ := fun k => tNode0 n (emb k)
  have hτ_strict : StrictMono τ := fun a b hab => (tNode0_strictMono hn2) (emb.strictMono hab)
  have hτ_Ioo : ∀ k : Fin d, -1 < τ k ∧ τ k < 1 := fun k => tNode0_mem_Ioo hn2 (emb k)
  have hM_pos : 0 < targetBE n := targetBE_pos hn
  by_cases hr0 : r = 0
  · subst hr0
    have hv1 : v = 1 := cosNode_zero n
    have hprod_nn : 0 ≤ ∏ j : Fin d, ((v - y j) / (v - τ j)) := by
      apply Finset.prod_nonneg; intro j _; rw [hv1]
      exact div_nonneg (by linarith [(hy_mem j).2]) (by linarith [(hτ_Ioo j).2])
    exact ⟨by linarith, fun heq => absurd heq (by linarith)⟩
  · by_cases hrm_even : Even n ∧ r = n / 2
    · have hvm1 : v = -1 := by
        dsimp only [v]; rw [hrm_even.2]
        exact ((def_roots_nodes n hn2).2.2.2.2.1).mpr hrm_even.1
      have hprod_nn : 0 ≤ ∏ j : Fin d, ((v - y j) / (v - τ j)) := by
        apply Finset.prod_nonneg; intro j _; rw [hvm1]
        exact div_nonneg_of_nonpos (by linarith [(hy_mem j).1]) (by linarith [(hτ_Ioo j).1])
      exact ⟨by linarith, fun heq => absurd heq (by linarith)⟩
    · have h2r_lt : 2 * r < n := by
        by_contra hge
        have h2r_eq : 2 * r = n := by omega
        exact hrm_even ⟨⟨r, by omega⟩, by omega⟩
      have hv_Ioo : -1 < v ∧ v < 1 := by
        dsimp only [v]; unfold cosNode
        have hn_pos : (0 : ℝ) < n := by positivity
        have hlo : 0 < 2 * π * (r : ℝ) / n := by
          have : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by omega)
          positivity
        have hhi : 2 * π * (r : ℝ) / n < π := by
          rw [div_lt_iff₀ hn_pos]
          have : 2 * (r : ℝ) < n := by exact_mod_cast h2r_lt
          nlinarith [Real.pi_pos]
        constructor
        · rw [← Real.cos_pi]
          exact Real.strictAntiOn_cos ⟨le_of_lt hlo, le_of_lt hhi⟩ ⟨le_of_lt Real.pi_pos, le_rfl⟩ hhi
        · rw [← Real.cos_zero]
          exact Real.strictAntiOn_cos ⟨le_rfl, le_of_lt Real.pi_pos⟩ ⟨le_of_lt hlo, le_of_lt hhi⟩ hlo
      have hv_ne_tau : ∀ j : Fin d, v ≠ τ j := by
        intro j heq
        have hDn_ne := Dn_eval_cosNode_ne_zero hn2 hr
        apply hDn_ne; unfold Dn; rw [eval_mul, eval_C, eval_prod_X_sub_C]
        rw [Finset.prod_eq_zero (Finset.mem_univ (emb j)) (by dsimp only [v, τ] at heq; rw [heq, sub_self]), mul_zero]
      by_cases hy_hit : ∃ j : Fin d, y j = v
      · rcases hy_hit with ⟨j0, hj0⟩
        have hprod0 : ∏ j : Fin d, ((v - y j) / (v - τ j)) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ j0) (by rw [hj0, sub_self, zero_div])
        rw [hprod0, neg_zero]
        exact ⟨le_of_lt hM_pos, fun heq => absurd heq (ne_of_lt hM_pos)⟩
      · push Not at hy_hit
        set s : ℕ := (Finset.univ.filter (fun j : Fin d => τ j < v)).card with hs_def
        set K : ℕ := (Finset.univ.filter (fun j : Fin d => y j < v)).card with hK_def
        have hs_le : s ≤ d := by
          calc s ≤ (Finset.univ : Finset (Fin d)).card := Finset.card_filter_le _ _
            _ = d := by simp
        have hK_le : K ≤ d := by
          calc K ≤ (Finset.univ : Finset (Fin d)).card := Finset.card_filter_le _ _
            _ = d := by simp
        have hinit_iff : ∀ (f : Fin d → ℝ) (hf : Monotone f) (c : ℕ),
            c = (Finset.univ.filter (fun i : Fin d => f i < v)).card →
            ∀ j : Fin d, f j < v ↔ j.1 < c := by
          intro f hf c hc j
          have hc_le : c ≤ d := by
            rw [hc]; calc _ ≤ (Finset.univ : Finset (Fin d)).card := Finset.card_filter_le _ _
              _ = d := by simp
          have hcard_rhs : (Finset.univ.filter (fun i : Fin d => i.1 < c)).card = c := by
            have hbij : Finset.univ.filter (fun i : Fin d => i.1 < c) =
                (Finset.range c).attach.image (fun x => ⟨x.1, by have := Finset.mem_range.mp x.2; omega⟩) := by
              ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_attach]
              constructor
              · intro hi; exact ⟨⟨i.1, Finset.mem_range.mpr hi⟩, rfl⟩
              · rintro ⟨⟨x, hx⟩, hxi⟩
                have h1 := Finset.mem_range.mp hx
                have h2 : i.1 = x := (congr_arg Fin.val hxi).symm
                omega
            rw [hbij, Finset.card_image_of_injective]
            · rw [Finset.card_attach, Finset.card_range]
            · intro a b hab; exact Subtype.ext (congr_arg Fin.val hab)
          have hset_eq : Finset.univ.filter (fun i : Fin d => f i < v) =
              Finset.univ.filter (fun i : Fin d => i.1 < c) := by
            by_cases hsub : Finset.univ.filter (fun i : Fin d => f i < v) ⊆
                Finset.univ.filter (fun i : Fin d => i.1 < c)
            · exact Finset.eq_of_subset_of_card_le hsub (by rw [hcard_rhs, hc])
            · exfalso
              rw [Finset.not_subset] at hsub
              rcases hsub with ⟨i0, hi0_in, hi0_out⟩
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi0_in hi0_out
              have hsup : Finset.univ.filter (fun i : Fin d => i.1 ≤ i0.1) ⊆
                  Finset.univ.filter (fun i : Fin d => f i < v) := by
                intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
                exact lt_of_le_of_lt (hf (Fin.mk_le_mk.mpr hi)) hi0_in
              have hcard_le : (Finset.univ.filter (fun i : Fin d => i.1 ≤ i0.1)).card = i0.1 + 1 := by
                have hbij : Finset.univ.filter (fun i : Fin d => i.1 ≤ i0.1) =
                    (Finset.range (i0.1 + 1)).attach.image
                      (fun x => ⟨x.1, by have := Finset.mem_range.mp x.2; omega⟩) := by
                  ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_attach]
                  constructor
                  · intro hi; exact ⟨⟨i.1, Finset.mem_range.mpr (by omega)⟩, rfl⟩
                  · rintro ⟨⟨x, hx⟩, hxi⟩
                    have h1 := Finset.mem_range.mp hx
                    have h2 : i.1 = x := (congr_arg Fin.val hxi).symm
                    omega
                rw [hbij, Finset.card_image_of_injective]
                · rw [Finset.card_attach, Finset.card_range]
                · intro a b hab; exact Subtype.ext (congr_arg Fin.val hab)
              have h1 := Finset.card_le_card hsup
              rw [hcard_le, ← hc] at h1
              omega
          have := Finset.ext_iff.mp hset_eq j
          simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using this
        have hτ_lt_iff : ∀ j : Fin d, τ j < v ↔ j.1 < s := hinit_iff τ hτ_strict.monotone s hs_def
        have hy_lt_iff : ∀ j : Fin d, y j < v ↔ j.1 < K := hinit_iff y hy_mono K hK_def
        have hKs_lo : s ≤ K + 1 := by
          by_cases hs0 : s = 0
          · omega
          · set j0 : Fin d := ⟨s - 1, by omega⟩
            have hτ_lt : τ j0 < v := (hτ_lt_iff j0).mpr (by dsimp only [j0]; omega)
            have hsub : Finset.univ.filter (fun j : Fin d => y j < τ j0) ⊆
                Finset.univ.filter (fun j : Fin d => y j < v) := by
              intro j hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
              exact lt_trans hj hτ_lt
            have h1 : (Finset.univ.filter (fun j : Fin d => y j < τ j0)).card ≤ K := Finset.card_le_card hsub
            have h2 := (hLk j0).1
            change j0.1 ≤ (Finset.univ.filter (fun j : Fin d => y j < τ j0)).card at h2
            dsimp only [j0] at h1 h2
            omega
        have hKs_hi : K ≤ s + 1 := by
          by_cases hsd : s = d
          · omega
          · set j0 : Fin d := ⟨s, by omega⟩
            have hτ_gt : v < τ j0 := by
              have hnot : ¬ τ j0 < v := mt (hτ_lt_iff j0).mp (by dsimp only [j0]; omega)
              push Not at hnot; exact lt_of_le_of_ne hnot (hv_ne_tau j0)
            have hsub : Finset.univ.filter (fun j : Fin d => y j < v) ⊆
                Finset.univ.filter (fun j : Fin d => y j < τ j0) := by
              intro j hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
              exact lt_trans hj hτ_gt
            have h1 : K ≤ (Finset.univ.filter (fun j : Fin d => y j < τ j0)).card := Finset.card_le_card hsub
            have h2 := (hLk j0).2
            change (Finset.univ.filter (fun j : Fin d => y j < τ j0)).card ≤ j0.1 + 1 at h2
            dsimp only [j0] at h1 h2
            omega
        have hsign_prod : ∏ j : Fin d, ((v - y j) / (v - τ j)) =
            (-1 : ℝ) ^ ((d - K) + (d - s)) * ∏ j : Fin d, (|v - y j| / |v - τ j|) := by
          have h1 : ∏ j : Fin d, (v - y j) = (-1 : ℝ) ^ (d - K) * ∏ j : Fin d, |v - y j| := by
            have hcard : (Finset.univ.filter (fun j : Fin d => ¬ y j < v)).card = d - K := by
              have hsum : (Finset.univ.filter (fun j : Fin d => y j < v)).card +
                  (Finset.univ.filter (fun j : Fin d => ¬ y j < v)).card = d := by
                rw [Finset.card_filter_add_card_filter_not, Finset.card_univ, Fintype.card_fin]
              omega
            have hsgn : (-1 : ℝ) ^ (d - K) = ∏ j : Fin d, (if y j < v then (1 : ℝ) else -1) := by
              rw [Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const, hcard]
            rw [hsgn, ← Finset.prod_mul_distrib]
            refine Finset.prod_congr rfl fun j _ => ?_
            split_ifs with hlt
            · rw [one_mul, abs_of_pos (by linarith)]
            · push Not at hlt
              have hgt : v < y j := lt_of_le_of_ne hlt (Ne.symm (hy_hit j))
              rw [abs_of_neg (by linarith)]; ring
          have h2 : ∏ j : Fin d, (v - τ j) = (-1 : ℝ) ^ (d - s) * ∏ j : Fin d, |v - τ j| := by
            have hcard : (Finset.univ.filter (fun j : Fin d => ¬ τ j < v)).card = d - s := by
              have hsum : (Finset.univ.filter (fun j : Fin d => τ j < v)).card +
                  (Finset.univ.filter (fun j : Fin d => ¬ τ j < v)).card = d := by
                rw [Finset.card_filter_add_card_filter_not, Finset.card_univ, Fintype.card_fin]
              omega
            have hsgn : (-1 : ℝ) ^ (d - s) = ∏ j : Fin d, (if τ j < v then (1 : ℝ) else -1) := by
              rw [Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const, hcard]
            rw [hsgn, ← Finset.prod_mul_distrib]
            refine Finset.prod_congr rfl fun j _ => ?_
            split_ifs with hlt
            · rw [one_mul, abs_of_pos (by linarith)]
            · push Not at hlt
              have hgt : v < τ j := lt_of_le_of_ne hlt (hv_ne_tau j)
              rw [abs_of_neg (by linarith)]; ring
          have hsq : (-1 : ℝ) ^ (d - s) * (-1 : ℝ) ^ (d - s) = 1 := by
            rw [← pow_add, ← two_mul, pow_mul]; norm_num
          have hinv : ((-1 : ℝ) ^ (d - s))⁻¹ = (-1 : ℝ) ^ (d - s) :=
            inv_eq_of_mul_eq_one_right hsq
          rw [Finset.prod_div_distrib, Finset.prod_div_distrib, h1, h2, pow_add,
              mul_div_mul_comm, div_eq_mul_inv, hinv]
        by_cases hKs : K = s
        · rw [hsign_prod, hKs, ← two_mul, pow_mul]
          have h1 : ((-1 : ℝ) ^ 2) ^ (d - s) = 1 := by norm_num
          rw [h1, one_mul]
          have hnn : 0 ≤ ∏ j : Fin d, (|v - y j| / |v - τ j|) :=
            Finset.prod_nonneg fun j _ => div_nonneg (abs_nonneg _) (abs_nonneg _)
          exact ⟨by linarith, fun heq => absurd heq (by linarith)⟩
        · have hneg_sign : - ∏ j : Fin d, ((v - y j) / (v - τ j)) =
              ∏ j : Fin d, (|v - y j| / |v - τ j|) := by
            rw [hsign_prod]
            have hodd : (-1 : ℝ) ^ ((d - K) + (d - s)) = -1 := by
              have hpar : ((d - K) + (d - s)) % 2 = 1 := by omega
              have hdiv : (d - K) + (d - s) = 2 * (((d - K) + (d - s)) / 2) + 1 := by omega
              rw [hdiv, pow_succ, pow_mul]; norm_num
            rw [hodd]; ring
          rw [hneg_sign]
          rcases (show K = s + 1 ∨ s = K + 1 by omega) with hCaseA | hCaseB
          · have hA := caseA_interlace_bound hn hd h2r_lt hr0 emb y hy_mem hlo_strict hhi_strict
              hv_Ioo hv_ne_tau hy_hit hτ_lt_iff hy_lt_iff hK_le hCaseA
            exact ⟨hA.1, fun heq => let ⟨h1, h2, h3, h4⟩ := hA.2 heq; ⟨h1, Or.inl ⟨h2, h3, h4⟩⟩⟩
          · have hB := caseB_interlace_bound hn hd h2r_lt hr0 emb y hy_mem hlo_strict hhi_strict
              hv_Ioo hv_ne_tau hy_hit hτ_lt_iff hy_lt_iff hs_le hCaseB
            exact ⟨hB.1, fun heq => let ⟨h1, h2, h3, h4, h5⟩ := hB.2 heq; ⟨h1, Or.inr ⟨h2, h3, h4, h5⟩⟩⟩

/-- Step 2 Main Theorem: for `n ≥ 3` and `p ∈ T(n) \ {0}` with `cn(p) = 1`:
1. `be n p ≤ targetBE n`;
2. If `be n p = targetBE n`, then `p = C c * sinePoly n` (with `c > 0`) or
   `Even n ∧ p = C c * (sinePoly n).comp (-X)` (with `c > 0`);
3. Moreover, if `n ≥ 4` and `p ∈ coprimeSet n`, then `be n p < targetBE n` strictly! -/
lemma be_le_targetBE_and_uniqueness {n : ℕ} (hn : 3 ≤ n) {p : ℝ[X]} (hp : p ∈ Tspace n)
    (hp0 : p ≠ 0) (hcn : cn n p = 1) :
    be n p ≤ targetBE n ∧
    (be n p = targetBE n → ∃ c : ℝ, 0 < c ∧
      (p = C c * sinePoly n ∨ (Even n ∧ p = C c * (sinePoly n).comp (-X)))) ∧
    (4 ≤ n → p ∈ coprimeSet n → be n p < targetBE n) := by
  have hn2 : 2 ≤ n := by omega
  have hbe_eq : be n p = il n p - 1 := by unfold be; rw [hcn, div_one]
  obtain ⟨d, hd, hdm, emb, y, hy_mono, hy_mem, hy_ne_tau, hfac_q, hinterlace, hLk, hlo_strict, hhi_strict⟩ :=
    interlacing_envelope hn2 hp hp0 hcn
  set τ : Fin d → ℝ := fun k => tNode0 n (emb k)
  have hr_bound : ∀ r : ℕ, r ≤ n / 2 →
      interlaceFun n r p - 1 ≤ targetBE n ∧
      (interlaceFun n r p - 1 = targetBE n →
        d = 1 ∧
        ((r = 1 ∧ τ ⟨0, hd⟩ = Real.cos (π / n) ∧ y ⟨0, hd⟩ = -1) ∨
         (Even n ∧ r = n / 2 - 1 ∧ τ ⟨0, hd⟩ = -Real.cos (π / n) ∧ y ⟨0, hd⟩ = 1))) := by
    intro r hr
    rw [hinterlace r hr]
    exact interlace_node_bound hn hd emb y hy_mono hy_mem hLk hlo_strict hhi_strict r hr
  have hbe_le : be n p ≤ targetBE n := by
    rw [hbe_eq]
    have hsup : il n p ≤ targetBE n + 1 := by
      unfold il; rw [Finset.sup'_le_iff]
      intro r hr_mem
      have h1 := (hr_bound r (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr_mem))).1
      linarith
    linarith
  have huniq : be n p = targetBE n → ∃ c : ℝ, 0 < c ∧
      (p = C c * sinePoly n ∨ (Even n ∧ p = C c * (sinePoly n).comp (-X))) := by
    intro hbe_eq_M
    obtain ⟨r, hr_mem, hr_eq⟩ := Finset.exists_mem_eq_sup'
      (s := Finset.range (n / 2 + 1)) Finset.nonempty_range_add_one
      (fun k => interlaceFun n k p)
    have hr : r ≤ n / 2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr_mem)
    have hIr_eq : interlaceFun n r p - 1 = targetBE n := by
      change il n p = interlaceFun n r p at hr_eq; linarith
    obtain ⟨hd1, hcase⟩ := (hr_bound r hr).2 hIr_eq
    have hq_rel : (X - C (τ ⟨0, hd⟩)) * (Dn n + cosPoly n p) = (X - C (y ⟨0, hd⟩)) * Dn n := by
      have himg_eq : Finset.univ.image emb = {emb ⟨0, hd⟩} := by
        ext i; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · rintro ⟨k, rfl⟩; congr 1; ext; omega
        · rintro rfl; exact ⟨⟨0, hd⟩, rfl⟩
      have hprod_y : (∏ j : Fin d, (X - C (y j) : ℝ[X])) = X - C (y ⟨0, hd⟩) := by
        have huniv : (Finset.univ : Finset (Fin d)) = {⟨0, hd⟩} := by
          ext j; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]; ext; omega
        rw [huniv, Finset.prod_singleton]
      have hDn_split : Dn n = (C ((2 : ℝ) ^ (n / 2)) *
          ∏ i ∈ (Finset.univ.image emb)ᶜ, (X - C (tNode0 n i))) * (X - C (τ ⟨0, hd⟩)) := by
        unfold Dn; rw [himg_eq, mul_assoc]; congr 1
        have h1 : (∏ i ∈ ({emb ⟨0, hd⟩} : Finset (Fin (n / 2)))ᶜ, (X - C (tNode0 n i) : ℝ[X])) *
            (∏ i ∈ ({emb ⟨0, hd⟩} : Finset (Fin (n / 2))), (X - C (tNode0 n i) : ℝ[X])) =
            ∏ i : Fin (n / 2), (X - C (tNode0 n i) : ℝ[X]) :=
          Finset.prod_compl_mul_prod _ _
        rw [Finset.prod_singleton] at h1; exact h1.symm
      rw [← hfac_q, hprod_y, hDn_split]; ring
    have hcos_rel : (X - C (τ ⟨0, hd⟩)) * cosPoly n p = C (τ ⟨0, hd⟩ - y ⟨0, hd⟩) * Dn n := by
      have h1 : (X - C (τ ⟨0, hd⟩)) * (Dn n + cosPoly n p) - (X - C (τ ⟨0, hd⟩)) * Dn n =
          ((X - C (y ⟨0, hd⟩)) - (X - C (τ ⟨0, hd⟩))) * Dn n := by linear_combination hq_rel
      have h2 : (X - C (y ⟨0, hd⟩)) - (X - C (τ ⟨0, hd⟩)) = C (τ ⟨0, hd⟩ - y ⟨0, hd⟩) := by
        rw [map_sub]; ring
      rw [h2] at h1; linear_combination h1
    have hlift_rel : (X ^ 2 - C (2 * τ ⟨0, hd⟩) * X + 1) * p =
        C (2 * (τ ⟨0, hd⟩ - y ⟨0, hd⟩)) * X * (X ^ n + 1) := by
      apply eq_of_aeval_exp_eq
      intro φ
      rw [← liftTspace_cosPoly hn2 hp, ← liftTspace_Dn hn2]
      unfold liftTspace
      rw [Polynomial.aeval_mul, Polynomial.aeval_mul, Polynomial.aeval_mul,
          Polynomial.aeval_mul, Polynomial.aeval_mul, map_pow,
          Polynomial.aeval_C, Polynomial.aeval_X,
          exp_quad_factor (τ ⟨0, hd⟩) φ,
          aeval_exp_liftEven (le_of_lt (cosPoly_natDegree_lt hn2 p)) φ,
          aeval_exp_liftEven (le_of_eq (Dn_natDegree hn2)) φ]
      have hEv := congr_arg (fun q : ℝ[X] => ((q.eval (Real.cos φ) : ℝ) : ℂ)) hcos_rel
      simp only [eval_mul, eval_sub, eval_X, eval_C, Complex.ofReal_mul, Complex.ofReal_sub] at hEv
      have h2c : (algebraMap ℝ ℂ) (2 * (τ ⟨0, hd⟩ - y ⟨0, hd⟩)) =
          2 * ((τ ⟨0, hd⟩ : ℂ) - (y ⟨0, hd⟩ : ℂ)) := by
        show ((2 * (τ ⟨0, hd⟩ - y ⟨0, hd⟩) : ℝ) : ℂ) = _; push_cast; ring
      rw [h2c, Complex.ofReal_sub]
      linear_combination 2 * Complex.exp (↑φ * Complex.I) *
        (aeval (Complex.exp (↑φ * Complex.I)) (X + 1 : ℝ[X])) ^ (n % 2) *
        Complex.exp (↑((n / 2 : ℕ) * φ) * Complex.I) * hEv
    have hsin_pos : 0 < Real.sin (π / n) := by
      apply Real.sin_pos_of_pos_of_lt_pi (by positivity)
      rw [div_lt_iff₀ (by positivity : (0 : ℝ) < n)]
      have : (3 : ℝ) ≤ n := by exact_mod_cast hn
      nlinarith [Real.pi_pos]
    have hcos_pos : 0 < Real.cos (π / n) := by
      apply Real.cos_pos_of_mem_Ioo
      refine ⟨by linarith [Real.pi_pos, show (0 : ℝ) < π / n by positivity], ?_⟩
      rw [div_lt_iff₀ (by positivity : (0 : ℝ) < n)]
      have : (3 : ℝ) ≤ n := by exact_mod_cast hn
      nlinarith [Real.pi_pos]
    rcases hcase with ⟨_, hτ0, hy0⟩ | ⟨heven_n, _, hτ0, hy0⟩
    · rw [hτ0, hy0] at hlift_rel
      set c : ℝ := 2 * (1 + Real.cos (π / n)) / Real.sin (π / n)
      have hc_pos : 0 < c := div_pos (by linarith) hsin_pos
      refine ⟨c, hc_pos, Or.inl ?_⟩
      set Q : ℝ[X] := X ^ 2 - C (2 * Real.cos (π / n)) * X + 1
      have hQ_ne : Q ≠ 0 := by
        intro h0; have := congr_arg (fun q : ℝ[X] => q.eval 0) h0; simp [Q] at this
      apply mul_left_cancel₀ hQ_ne
      calc Q * p = C (2 * (Real.cos (π / n) - -1)) * X * (X ^ n + 1) := hlift_rel
        _ = C c * (C (Real.sin (π / n)) * X * (X ^ n + 1)) := by
            dsimp only [c]; rw [← mul_assoc, ← mul_assoc, ← map_mul]
            congr 2; congr 1
            have hsin_ne : Real.sin (π / n) ≠ 0 := ne_of_gt hsin_pos
            field_simp; ring
        _ = C c * (Q * sinePoly n) := by rw [← quad_mul_sinePoly hn2]
        _ = Q * (C c * sinePoly n) := by ring
    · rw [hτ0, hy0] at hlift_rel
      set c : ℝ := 2 * (1 + Real.cos (π / n)) / Real.sin (π / n)
      have hc_pos : 0 < c := div_pos (by linarith) hsin_pos
      refine ⟨c, hc_pos, Or.inr ⟨heven_n, ?_⟩⟩
      set Q : ℝ[X] := X ^ 2 + C (2 * Real.cos (π / n)) * X + 1
      have hQ_ne : Q ≠ 0 := by
        intro h0; have := congr_arg (fun q : ℝ[X] => q.eval 0) h0; simp [Q] at this
      have hQ_comp : Q * (sinePoly n).comp (-X) = C (-Real.sin (π / n)) * X * (X ^ n + 1) := by
        have hcomp := congr_arg (fun q : ℝ[X] => q.comp (-X)) (quad_mul_sinePoly hn2)
        rw [Polynomial.mul_comp, Polynomial.mul_comp, Polynomial.mul_comp] at hcomp
        rcases heven_n with ⟨k, rfl⟩
        have hneg_pow : (-X : ℝ[X]) ^ (k + k) = X ^ (k + k) := by
          rw [neg_pow, show (-1 : ℝ[X]) ^ (k + k) = 1 by rw [← two_mul, pow_mul]; norm_num, one_mul]
        have hQ_eq : (X ^ 2 - C (2 * Real.cos (π / ↑(k + k))) * X + 1 : ℝ[X]).comp (-X) = Q := by
          dsimp only [Q]
          simp only [Polynomial.add_comp, Polynomial.sub_comp, Polynomial.mul_comp, Polynomial.pow_comp,
            Polynomial.X_comp, Polynomial.C_comp, Polynomial.one_comp]
          ring
        have hXn_eq : (X ^ (k + k) + 1 : ℝ[X]).comp (-X) = X ^ (k + k) + 1 := by
          rw [Polynomial.add_comp, Polynomial.pow_comp, Polynomial.X_comp, Polynomial.one_comp, hneg_pow]
        rw [hQ_eq, hXn_eq, Polynomial.C_comp, Polynomial.X_comp] at hcomp
        rw [hcomp, map_neg]; ring
      apply mul_left_cancel₀ hQ_ne
      have hQ_lhs : X ^ 2 - C (2 * -Real.cos (π / n)) * X + 1 = Q := by
        dsimp only [Q]; rw [mul_neg, map_neg]; ring
      rw [hQ_lhs] at hlift_rel
      calc Q * p = C (2 * (-Real.cos (π / n) - 1)) * X * (X ^ n + 1) := hlift_rel
        _ = C c * (C (-Real.sin (π / n)) * X * (X ^ n + 1)) := by
            dsimp only [c]; rw [← mul_assoc, ← mul_assoc, ← map_mul]
            congr 2; congr 1
            have hsin_ne : Real.sin (π / n) ≠ 0 := ne_of_gt hsin_pos
            field_simp; ring
        _ = C c * (Q * (sinePoly n).comp (-X)) := by rw [← hQ_comp]
        _ = Q * (C c * (sinePoly n).comp (-X)) := by ring
  refine ⟨hbe_le, huniq, ?_⟩
  intro hn4 hcop
  refine lt_of_le_of_ne hbe_le fun heq => ?_
  obtain ⟨r, hr_mem, hr_eq⟩ := Finset.exists_mem_eq_sup'
    (s := Finset.range (n / 2 + 1)) Finset.nonempty_range_add_one
    (fun k => interlaceFun n k p)
  have hr : r ≤ n / 2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr_mem)
  have hIr_eq : interlaceFun n r p - 1 = targetBE n := by
    change il n p = interlaceFun n r p at hr_eq; linarith
  obtain ⟨hd1, _⟩ := (hr_bound r hr).2 hIr_eq
  have hcompl_card : (Finset.univ.image emb)ᶜ.card = n / 2 - d := by
    rw [Finset.card_compl, Finset.card_image_of_injective _ emb.injective,
        Finset.card_univ, Fintype.card_fin, Fintype.card_fin]
  have hcompl_ne : (Finset.univ.image emb)ᶜ.Nonempty := Finset.card_pos.mp (by omega)
  rcases hcompl_ne with ⟨i0, hi0⟩
  set Q0 : ℝ[X] := X ^ 2 - C (2 * tNode0 n i0) * X + 1
  have hdiv_xn : (X ^ n + 1 : ℝ[X]) / (X + 1) ^ (n % 2) =
      ∏ i : Fin (n / 2), (X ^ 2 - C (2 * tNode0 n i) * X + 1) := by
    have hX1_ne : ((X + 1 : ℝ[X]) ^ (n % 2)) ≠ 0 := by
      apply pow_ne_zero; intro h0
      have := congr_arg (fun q : ℝ[X] => q.eval 0) h0; simp at this
    rw [X_pow_add_one_eq_prod hn2, mul_div_cancel_left₀ _ hX1_ne]
  have hQ0_dvd_xn : Q0 ∣ (X ^ n + 1 : ℝ[X]) / (X + 1) ^ (n % 2) := by
    rw [hdiv_xn]; exact Finset.dvd_prod_of_mem _ (Finset.mem_univ i0)
  have hQ0_dvd_p : Q0 ∣ p := by
    have hpen1 : pencil n p 1 = (X + 1) ^ (n % 2) *
        (∏ i ∈ (Finset.univ.image emb)ᶜ, (X ^ 2 - C (2 * tNode0 n i) * X + 1)) *
        (∏ j : Fin d, (X ^ 2 - C (2 * y j) * X + 1)) := by
      apply eq_of_aeval_exp_eq
      intro φ
      rw [cosPoly_pencil hn2 hp 1, map_one, one_mul, ← hfac_q]
      unfold liftTspace
      rw [map_mul, map_pow, aeval_exp_liftEven (le_of_eq (by
        rw [hfac_q]
        simpa only [map_one, one_mul] using cosPoly_pencil_natDegree hn2 p one_ne_zero)) φ]
      rw [Polynomial.aeval_mul, Polynomial.aeval_mul, map_pow, map_prod, map_prod]
      rw [eval_mul, eval_mul, eval_pow, eval_C, eval_prod, eval_prod_X_sub_C]
      simp only [eval_sub, eval_X, eval_C]
      have hprod1 : ∏ i ∈ (Finset.univ.image emb)ᶜ,
          aeval (Complex.exp (↑φ * Complex.I)) (X ^ 2 - C (2 * tNode0 n i) * X + 1 : ℝ[X]) =
          (2 : ℂ) ^ (Finset.univ.image emb)ᶜ.card *
            Complex.exp (↑((Finset.univ.image emb)ᶜ.card * φ) * Complex.I) *
            ∏ i ∈ (Finset.univ.image emb)ᶜ, ((Real.cos φ - tNode0 n i : ℝ) : ℂ) := by
        simp_rw [exp_quad_factor]
        rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const,
            Finset.prod_const, ← Complex.exp_nat_mul]
        congr 2; congr 1; push_cast; ring
      have hprod2 : ∏ j : Fin d,
          aeval (Complex.exp (↑φ * Complex.I)) (X ^ 2 - C (2 * y j) * X + 1 : ℝ[X]) =
          (2 : ℂ) ^ d * Complex.exp (↑(d * φ) * Complex.I) *
            ∏ j : Fin d, ((Real.cos φ - y j : ℝ) : ℂ) := by
        simp_rw [exp_quad_factor]
        rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const,
            Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Complex.exp_nat_mul]
        congr 2; congr 1; push_cast; ring
      rw [hprod1, hprod2]
      have hcard_sum : (Finset.univ.image emb)ᶜ.card + d = n / 2 := by omega
      have hexp_mul : Complex.exp (↑((n / 2 : ℕ) * φ) * Complex.I) =
          Complex.exp (↑((Finset.univ.image emb)ᶜ.card * φ) * Complex.I) *
          Complex.exp (↑(d * φ) * Complex.I) := by
        rw [← Complex.exp_add]; congr 1
        have : ((n / 2 : ℕ) : ℂ) = ((Finset.univ.image emb)ᶜ.card : ℂ) + (d : ℂ) := by
          exact_mod_cast hcard_sum.symm
        push_cast; rw [this]; ring
      have h2pow : (((2 : ℝ) ^ (n / 2) : ℝ) : ℂ) = (2 : ℂ) ^ (Finset.univ.image emb)ᶜ.card * (2 : ℂ) ^ d := by
        rw [← pow_add, hcard_sum]; push_cast; rfl
      have hval_c : ((((2 : ℝ) ^ (n / 2) * ∏ x ∈ (Finset.univ.image emb)ᶜ, (Real.cos φ - tNode0 n x)) *
          ∏ i : Fin d, (Real.cos φ - y i) : ℝ) : ℂ) =
          (2 : ℂ) ^ (Finset.univ.image emb)ᶜ.card * (2 : ℂ) ^ d *
            (∏ x ∈ (Finset.univ.image emb)ᶜ, ((Real.cos φ - tNode0 n x : ℝ) : ℂ)) *
            (∏ i : Fin d, ((Real.cos φ - y i : ℝ) : ℂ)) := by
        rw [Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_prod, Complex.ofReal_prod, h2pow]
      rw [hexp_mul, map_pow, hval_c]
      ring
    have hQ0_dvd_pen1 : Q0 ∣ pencil n p 1 := by
      rw [hpen1]; apply dvd_mul_of_dvd_left; apply dvd_mul_of_dvd_right
      exact Finset.dvd_prod_of_mem _ hi0
    have hQ0_dvd_xn1 : Q0 ∣ (X ^ n + 1 : ℝ[X]) := by
      rw [X_pow_add_one_eq_prod hn2]; apply dvd_mul_of_dvd_right
      exact Finset.dvd_prod_of_mem _ (Finset.mem_univ i0)
    have hp_sub : p = pencil n p 1 - (X ^ n + 1) := by unfold pencil; rw [map_one, one_mul]; ring
    rw [hp_sub]
    exact dvd_sub hQ0_dvd_pen1 hQ0_dvd_xn1
  have hQ0_dvd_1 : Q0 ∣ (1 : ℝ[X]) := by
    rw [← hcop.2.2]; exact dvd_gcd hQ0_dvd_p hQ0_dvd_xn
  have hdeg_le : Q0.natDegree ≤ (1 : ℝ[X]).natDegree :=
    Polynomial.natDegree_le_of_dvd hQ0_dvd_1 one_ne_zero
  rw [quad_natDegree, natDegree_one] at hdeg_le
  omega

/-! ## Section 4: Theorem I.1 and Corollaries I.1–I.3 (10 Spec Theorems) -/

/-- Theorem I.1: for `n ≥ 3`,
`BE(n) = (1 + cos(2π/n))/(cos(π/n) - cos(2π/n)) = cos²(π/n)/(sin(3π/(2n)) sin(π/(2n)))`,
and the supremum is attained. -/
theorem thm_I_1_value (n : ℕ) (hn : 3 ≤ n) :
    BE n = (1 + Real.cos (2 * π / n)) / (Real.cos (π / n) - Real.cos (2 * π / n)) ∧
      BE n = Real.cos (π / n) ^ 2 / (Real.sin (3 * π / (2 * n)) * Real.sin (π / (2 * n))) ∧
      IsGreatest (beSet n) (BE n) := by
  have hn2 : 2 ≤ n := by omega
  have hgreatest : IsGreatest (beSet n) (targetBE n) := by
    refine ⟨⟨sinePoly n, sinePoly_mem_Tspace hn2, sinePoly_ne_zero hn2, be_sinePoly hn⟩, ?_⟩
    rintro b ⟨p, hp, hp0, rfl⟩
    have hcn_pos : 0 < cn n p := cn_pos_of_ne_zero hn2 hp hp0
    set c : ℝ := (cn n p)⁻¹
    have hc_pos : 0 < c := inv_pos.mpr hcn_pos
    have hcp_mem : C c * p ∈ Tspace n := Tspace_C_mul c hp
    have hcp_ne : C c * p ≠ 0 := mul_ne_zero (by rw [ne_eq, C_eq_zero]; exact ne_of_gt hc_pos) hp0
    have hcp_cn : cn n (C c * p) = 1 := by
      rw [cn_C_mul hc_pos]; dsimp only [c]; exact inv_mul_cancel₀ (ne_of_gt hcn_pos)
    rw [← be_C_mul hc_pos]
    exact (be_le_targetBE_and_uniqueness hn hcp_mem hcp_ne hcp_cn).1
  have hBE_eq : BE n = targetBE n := hgreatest.csSup_eq
  refine ⟨hBE_eq, by rw [hBE_eq]; exact targetBE_eq_sin_form hn, by rwa [hBE_eq]⟩

/-- Theorem I.1: `S_n ∈ T(n) \ {0}` attains `BE(n)`, with `cn(S_n) = ½ tan(π/(2n))` and
`il(S_n) = sin(π/n)/(2(cos(π/n) - cos(2π/n)))`. -/
theorem thm_I_1_attained (n : ℕ) (hn : 3 ≤ n) :
    sinePoly n ∈ Tspace n ∧ sinePoly n ≠ 0 ∧ be n (sinePoly n) = BE n ∧
      IsGreatest (beSet n) (BE n) ∧
      cn n (sinePoly n) = (1 / 2) * Real.tan (π / (2 * n)) ∧
      il n (sinePoly n) = Real.sin (π / n) / (2 * (Real.cos (π / n) - Real.cos (2 * π / n))) := by
  have hn2 : 2 ≤ n := by omega
  have hv := thm_I_1_value n hn
  refine ⟨sinePoly_mem_Tspace hn2, sinePoly_ne_zero hn2, ?_, hv.2.2, cn_sinePoly hn, il_sinePoly hn⟩
  rw [be_sinePoly hn, hv.1]; rfl

/-- Theorem I.1: up to a positive scalar, the maximizers of `be` on `T(n) \ {0}` are exactly
`S_n(x)` for odd `n ≥ 3`, and `S_n(x)` and `S_n(-x)` for even `n ≥ 4`. -/
theorem thm_I_1_maximizers (n : ℕ) (hn : 3 ≤ n) (p : ℝ[X]) (hp : p ∈ Tspace n) (hp0 : p ≠ 0) :
    be n p = BE n ↔ ∃ c : ℝ, 0 < c ∧
      (p = C c * sinePoly n ∨ (Even n ∧ p = C c * (sinePoly n).comp (-X))) := by
  have hn2 : 2 ≤ n := by omega
  have hBE : BE n = targetBE n := (thm_I_1_value n hn).1
  rw [hBE]
  constructor
  · intro hbe
    have hcn_pos : 0 < cn n p := cn_pos_of_ne_zero hn2 hp hp0
    set s : ℝ := (cn n p)⁻¹
    have hs_pos : 0 < s := inv_pos.mpr hcn_pos
    have hsp_mem : C s * p ∈ Tspace n := Tspace_C_mul s hp
    have hsp_ne : C s * p ≠ 0 := mul_ne_zero (by rw [ne_eq, C_eq_zero]; exact ne_of_gt hs_pos) hp0
    have hsp_cn : cn n (C s * p) = 1 := by
      rw [cn_C_mul hs_pos]; dsimp only [s]; exact inv_mul_cancel₀ (ne_of_gt hcn_pos)
    have hsp_be : be n (C s * p) = targetBE n := by rw [be_C_mul hs_pos, hbe]
    obtain ⟨c0, hc0_pos, hcase⟩ := (be_le_targetBE_and_uniqueness hn hsp_mem hsp_ne hsp_cn).2.1 hsp_be
    refine ⟨cn n p * c0, mul_pos hcn_pos hc0_pos, ?_⟩
    have hp_rec : p = C (cn n p) * (C s * p) := by
      rw [← mul_assoc, ← map_mul]
      dsimp only [s]; rw [mul_inv_cancel₀ (ne_of_gt hcn_pos), map_one, one_mul]
    rcases hcase with h1 | ⟨heven, h2⟩
    · left; conv_lhs => rw [hp_rec, h1]
      rw [← mul_assoc, ← map_mul]
    · right; refine ⟨heven, ?_⟩; conv_lhs => rw [hp_rec, h2]
      rw [← mul_assoc, ← map_mul]
  · rintro ⟨c, hc_pos, h1 | ⟨heven, h2⟩⟩
    · rw [h1, be_C_mul hc_pos, be_sinePoly hn]
    · rw [h2, be_C_mul hc_pos, be_comp_neg_X hn2 heven (sinePoly_mem_Tspace hn2), be_sinePoly hn]

/-- Theorem I.1: `BE(2) = 0`. -/
theorem thm_I_1_two : IsLUB (beSet 2) 0 ∧ BE 2 = 0 := by
  have hbeSet : beSet 2 = {0} := by
    ext b
    simp only [beSet, Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨p, hp, hp0, rfl⟩
      have hp_eq : p = C (p.coeff 1) * X := by
        ext j
        rw [coeff_C_mul, coeff_X]
        by_cases hj1 : j = 1
        · subst hj1; simp
        · simp only [Ne.symm hj1, ↓reduceIte, mul_zero]
          by_cases hj0 : j = 0
          · subst hj0; exact hp.1 0 (Or.inl rfl)
          · exact hp.1 j (Or.inr (by omega))
      set a : ℝ := p.coeff 1
      have ha_ne : a ≠ 0 := by
        intro h0; apply hp0; rw [hp_eq, h0, map_zero, zero_mul]
      have ha_pos : 0 < |a| / 2 := by positivity
      have hcn : cn 2 p = |a| / 2 := by
        unfold cn
        have hset : {β : ℝ | 0 < β ∧ ∀ α : ℝ, β ≤ α → CircleRooted (pencil 2 p α)} =
            Set.Ici (|a| / 2) := by
          ext β; simp only [Set.mem_ofPred_eq, Set.mem_Ici]
          have hcr_iff : ∀ α : ℝ, 0 < α → (CircleRooted (pencil 2 p α) ↔ |a| / 2 ≤ α) := by
            intro α hα
            have hpen : pencil 2 p α = C α * X ^ 2 + C a * X + C α := by
              unfold pencil; rw [hp_eq]; ring
            rw [hpen, circleRooted_quad_iff hα]
            constructor <;> intro h <;> linarith
          constructor
          · rintro ⟨hβ, hcr⟩; exact (hcr_iff β hβ).mp (hcr β le_rfl)
          · intro hle
            exact ⟨lt_of_lt_of_le ha_pos hle, fun α hα =>
              (hcr_iff α (lt_of_lt_of_le (lt_of_lt_of_le ha_pos hle) hα)).mpr (le_trans hle hα)⟩
        rw [hset, csInf_Ici]
      have hil : il 2 p = |a| / 2 := by
        have hI0 : interlaceFun 2 0 p = -(a / 2) := by
          unfold interlaceFun; rw [hp_eq, pow_zero, map_mul, aeval_C, aeval_X, mul_one]; simp; ring
        have hI1 : interlaceFun 2 1 p = a / 2 := by
          unfold interlaceFun; rw [hp_eq, pow_one, map_mul, aeval_C, aeval_X]
          have ht : theta 2 = -1 := by
            unfold theta
            have h1 : (2 * (π : ℂ) * Complex.I / (2 : ℕ)) = ↑π * Complex.I := by push_cast; ring
            rw [h1]; exact Complex.exp_pi_mul_I
          rw [ht]; simp; ring
        apply le_antisymm
        · unfold il; rw [Finset.sup'_le_iff]; intro r hr
          have hr1 : r = 0 ∨ r = 1 := by have := Finset.mem_range.mp hr; omega
          rcases hr1 with rfl | rfl
          · rw [hI0]; linarith [neg_le_abs a]
          · rw [hI1]; linarith [le_abs_self a]
        · rcases le_or_gt 0 a with ha | ha
          · rw [abs_of_nonneg ha, ← hI1]
            exact Finset.le_sup' (fun k => interlaceFun 2 k p) (Finset.mem_range.mpr (by omega))
          · have hneg : |a| / 2 = interlaceFun 2 0 p := by rw [hI0, abs_of_neg ha]; ring
            rw [hneg]
            exact Finset.le_sup' (fun k => interlaceFun 2 k p) (Finset.mem_range.mpr (by omega))
      unfold be
      rw [hil, hcn, div_self (ne_of_gt ha_pos), sub_self]
    · rintro rfl
      refine ⟨X, ?_, X_ne_zero, ?_⟩
      · refine ⟨fun j hj => ?_, fun j hj1 hj2 => ?_⟩
        · rw [coeff_X]
          rcases hj with rfl | hge
          · simp
          · simp [show 1 ≠ j by omega]
        · have hj1' : j = 1 := by omega
          subst hj1'; simp
      · have hcn : cn 2 X = 1 / 2 := by
          unfold cn
          have hset : {β : ℝ | 0 < β ∧ ∀ α : ℝ, β ≤ α → CircleRooted (pencil 2 X α)} =
              Set.Ici (1 / 2 : ℝ) := by
            ext β; simp only [Set.mem_ofPred_eq, Set.mem_Ici]
            have hcr_iff : ∀ α : ℝ, 0 < α → (CircleRooted (pencil 2 X α) ↔ 1 / 2 ≤ α) := by
              intro α hα
              have hpen : pencil 2 X α = C α * X ^ 2 + C 1 * X + C α := by
                unfold pencil; simp only [map_one, one_mul]; ring
              rw [hpen, circleRooted_quad_iff hα]; norm_num
              constructor <;> intro h <;> linarith
            constructor
            · rintro ⟨hβ, hcr⟩; exact (hcr_iff β hβ).mp (hcr β le_rfl)
            · intro hle
              exact ⟨by linarith, fun α hα => (hcr_iff α (by linarith)).mpr (by linarith)⟩
          rw [hset, csInf_Ici]
        have hil : il 2 X = 1 / 2 := by
          have hI0 : interlaceFun 2 0 X = -(1 / 2 : ℝ) := by unfold interlaceFun; simp
          have hI1 : interlaceFun 2 1 X = 1 / 2 := by
            unfold interlaceFun
            have ht : theta 2 = -1 := by
              unfold theta
              have h1 : (2 * (π : ℂ) * Complex.I / (2 : ℕ)) = ↑π * Complex.I := by push_cast; ring
              rw [h1]; exact Complex.exp_pi_mul_I
            rw [pow_one, aeval_X, ht]; simp
          apply le_antisymm
          · unfold il; rw [Finset.sup'_le_iff]; intro r hr
            have hr1 : r = 0 ∨ r = 1 := by have := Finset.mem_range.mp hr; omega
            rcases hr1 with rfl | rfl
            · rw [hI0]; norm_num
            · rw [hI1]
          · rw [← hI1]
            exact Finset.le_sup' (fun k => interlaceFun 2 k X) (Finset.mem_range.mpr (by omega))
        unfold be; rw [hil, hcn]; norm_num
  have hlub : IsLUB (beSet 2) 0 := by rw [hbeSet]; exact isLUB_singleton
  exact ⟨hlub, by unfold BE; exact hlub.csSup_eq (by rw [hbeSet]; exact Set.singleton_nonempty 0)⟩

/-! ### Elementary 6th-order cosine Taylor bounds for `thm_I_1_asymptotic` and `thm_I_1_growth` -/

private lemma sin_ge_sub_cube {t : ℝ} (ht : 0 ≤ t) : t - t ^ 3 / 6 ≤ Real.sin t := by
  have hmono : MonotoneOn (fun u => Real.sin u - (u - u ^ 3 / 6)) (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact (Real.continuous_sin.sub (continuous_id.sub ((continuous_pow 3).div_const 6))).continuousOn
    · intro u _
      exact ((Real.hasDerivAt_sin u).sub ((hasDerivAt_id u).sub
        ((hasDerivAt_pow 3 u).div_const 6))).differentiableAt.differentiableWithinAt
    · intro u hu
      have hd0 : HasDerivAt (fun x : ℝ => Real.sin x - (x - x ^ 3 / 6))
          (Real.cos u - (1 - (3 : ℕ) * u ^ (3 - 1) / 6)) u :=
        (Real.hasDerivAt_sin u).sub ((hasDerivAt_id u).sub ((hasDerivAt_pow 3 u).div_const 6))
      rw [hd0.deriv]
      have hrew : Real.cos u - (1 - ((3 : ℕ) : ℝ) * u ^ (3 - 1) / 6) = Real.cos u - (1 - u ^ 2 / 2) := by
        norm_num; ring
      rw [hrew]
      linarith [one_sub_sq_div_two_le_cos (le_of_lt (by simpa [interior_Ici] using hu))]
  have h0 := hmono (show (0 : ℝ) ∈ Set.Ici 0 from le_rfl) ht ht
  simp at h0; linarith

lemma cos_le_fourth {t : ℝ} (ht : 0 ≤ t) : Real.cos t ≤ 1 - t ^ 2 / 2 + t ^ 4 / 24 := by
  have hmono : MonotoneOn (fun u => (1 - u ^ 2 / 2 + u ^ 4 / 24) - Real.cos u) (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact (((continuous_const.sub ((continuous_pow 2).div_const 2)).add
        ((continuous_pow 4).div_const 24)).sub Real.continuous_cos).continuousOn
    · intro u _
      exact ((((hasDerivAt_const u (1 : ℝ)).sub ((hasDerivAt_pow 2 u).div_const 2)).add
        ((hasDerivAt_pow 4 u).div_const 24)).sub (Real.hasDerivAt_cos u)).differentiableAt.differentiableWithinAt
    · intro u hu
      have hd0 : HasDerivAt (fun x : ℝ => (1 - x ^ 2 / 2 + x ^ 4 / 24) - Real.cos x)
          ((0 - (2 : ℕ) * u ^ (2 - 1) / 2 + (4 : ℕ) * u ^ (4 - 1) / 24) - -Real.sin u) u :=
        (((hasDerivAt_const u (1 : ℝ)).sub ((hasDerivAt_pow 2 u).div_const 2)).add
          ((hasDerivAt_pow 4 u).div_const 24)).sub (Real.hasDerivAt_cos u)
      rw [hd0.deriv]
      have hrew : (0 - ((2 : ℕ) : ℝ) * u ^ (2 - 1) / 2 + ((4 : ℕ) : ℝ) * u ^ (4 - 1) / 24) - -Real.sin u =
          Real.sin u - (u - u ^ 3 / 6) := by norm_num; ring
      rw [hrew]
      linarith [sin_ge_sub_cube (le_of_lt (by simpa [interior_Ici] using hu))]
  have h0 := hmono (show (0 : ℝ) ∈ Set.Ici 0 from le_rfl) ht ht
  simp at h0; linarith

lemma sin_le_fifth {t : ℝ} (ht : 0 ≤ t) : Real.sin t ≤ t - t ^ 3 / 6 + t ^ 5 / 120 := by
  have hmono : MonotoneOn (fun u => (u - u ^ 3 / 6 + u ^ 5 / 120) - Real.sin u) (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact (((continuous_id.sub ((continuous_pow 3).div_const 6)).add
        ((continuous_pow 5).div_const 120)).sub Real.continuous_sin).continuousOn
    · intro u _
      exact ((((hasDerivAt_id u).sub ((hasDerivAt_pow 3 u).div_const 6)).add
        ((hasDerivAt_pow 5 u).div_const 120)).sub (Real.hasDerivAt_sin u)).differentiableAt.differentiableWithinAt
    · intro u hu
      have hd0 : HasDerivAt (fun x : ℝ => (x - x ^ 3 / 6 + x ^ 5 / 120) - Real.sin x)
          ((1 - (3 : ℕ) * u ^ (3 - 1) / 6 + (5 : ℕ) * u ^ (5 - 1) / 120) - Real.cos u) u :=
        (((hasDerivAt_id u).sub ((hasDerivAt_pow 3 u).div_const 6)).add
          ((hasDerivAt_pow 5 u).div_const 120)).sub (Real.hasDerivAt_sin u)
      rw [hd0.deriv]
      have hrew : (1 - ((3 : ℕ) : ℝ) * u ^ (3 - 1) / 6 + ((5 : ℕ) : ℝ) * u ^ (5 - 1) / 120) - Real.cos u =
          (1 - u ^ 2 / 2 + u ^ 4 / 24) - Real.cos u := by norm_num; ring
      rw [hrew]
      linarith [cos_le_fourth (le_of_lt (by simpa [interior_Ici] using hu))]
  have h0 := hmono (show (0 : ℝ) ∈ Set.Ici 0 from le_rfl) ht ht
  simp at h0; linarith

lemma cos_ge_sixth {t : ℝ} (ht : 0 ≤ t) : 1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720 ≤ Real.cos t := by
  have hmono : MonotoneOn (fun u => Real.cos u - (1 - u ^ 2 / 2 + u ^ 4 / 24 - u ^ 6 / 720)) (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact (Real.continuous_cos.sub (((continuous_const.sub ((continuous_pow 2).div_const 2)).add
        ((continuous_pow 4).div_const 24)).sub ((continuous_pow 6).div_const 720))).continuousOn
    · intro u _
      exact ((Real.hasDerivAt_cos u).sub ((((hasDerivAt_const u (1 : ℝ)).sub
        ((hasDerivAt_pow 2 u).div_const 2)).add ((hasDerivAt_pow 4 u).div_const 24)).sub
        ((hasDerivAt_pow 6 u).div_const 720))).differentiableAt.differentiableWithinAt
    · intro u hu
      have hd0 : HasDerivAt (fun x : ℝ => Real.cos x - (1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720))
          (-Real.sin u - ((0 - (2 : ℕ) * u ^ (2 - 1) / 2 + (4 : ℕ) * u ^ (4 - 1) / 24) -
            (6 : ℕ) * u ^ (6 - 1) / 720)) u :=
        (Real.hasDerivAt_cos u).sub ((((hasDerivAt_const u (1 : ℝ)).sub
          ((hasDerivAt_pow 2 u).div_const 2)).add ((hasDerivAt_pow 4 u).div_const 24)).sub
          ((hasDerivAt_pow 6 u).div_const 720))
      rw [hd0.deriv]
      have hrew : -Real.sin u - ((0 - ((2 : ℕ) : ℝ) * u ^ (2 - 1) / 2 + ((4 : ℕ) : ℝ) * u ^ (4 - 1) / 24) -
          ((6 : ℕ) : ℝ) * u ^ (6 - 1) / 720) = (u - u ^ 3 / 6 + u ^ 5 / 120) - Real.sin u := by norm_num; ring
      rw [hrew]
      linarith [sin_le_fifth (le_of_lt (by simpa [interior_Ici] using hu))]
  have h0 := hmono (show (0 : ℝ) ∈ Set.Ici 0 from le_rfl) ht ht
  simp at h0; linarith

/-- Theorem I.1: `BE(n) = 4n²/(3π²) - 7/9 + O(1/n²)` as `n → ∞`. -/
theorem thm_I_1_asymptotic :
    Asymptotics.IsBigO atTop (fun n : ℕ => BE n - (4 / (3 * π ^ 2) * (n : ℝ) ^ 2 - 7 / 9))
      (fun n : ℕ => ((n : ℝ) ^ 2)⁻¹) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨100 * π ^ 2, Filter.eventually_atTop.mpr ⟨6, fun n hn => ?_⟩⟩
  have hn3 : 3 ≤ n := by omega
  rw [(thm_I_1_value n hn3).1]
  set x : ℝ := π / n
  have hn_pos : (0 : ℝ) < n := by positivity
  have hx_pos : 0 < x := by positivity
  have hx_lt1 : x < 1 := by
    dsimp only [x]
    rw [div_lt_one hn_pos]
    have hpi : π < 3.15 := Real.pi_lt_d2
    have : (6 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hx_eq : 4 / (3 * π ^ 2) * (n : ℝ) ^ 2 - 7 / 9 = 4 / (3 * x ^ 2) - 7 / 9 := by
    dsimp only [x]; have hpi : π ≠ 0 := ne_of_gt Real.pi_pos; field_simp
  have harg2 : 2 * π / (n : ℝ) = 2 * x := by dsimp only [x]; ring
  rw [hx_eq, harg2]
  have hcos_x_lo := cos_ge_sixth (le_of_lt hx_pos)
  have hcos_x_hi := cos_le_fourth (le_of_lt hx_pos)
  have hcos_2x_lo := cos_ge_sixth (by linarith : 0 ≤ 2 * x)
  have hcos_2x_hi := cos_le_fourth (by linarith : 0 ≤ 2 * x)
  have hden_pos : x ^ 2 ≤ Real.cos x - Real.cos (2 * x) := by
    have hx_le : x ≤ 0.55 := by
      dsimp only [x]
      rw [div_le_iff₀ hn_pos]
      have hpi : π < 3.15 := Real.pi_lt_d2
      have : (6 : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    have hx2_le : x ^ 2 ≤ 0.35 := by nlinarith
    have hx4_le : x ^ 4 ≤ 0.35 * x ^ 2 := by nlinarith
    have hx6_le : x ^ 6 ≤ 0.35 * x ^ 4 := by nlinarith
    have h2pow : (2 * x) ^ 4 / 24 = 2 * x ^ 4 / 3 := by ring
    have h2sq : (2 * x) ^ 2 / 2 = 2 * x ^ 2 := by ring
    linarith
  have hden_gt0 : 0 < Real.cos x - Real.cos (2 * x) := lt_of_lt_of_le (sq_pos_of_pos hx_pos) hden_pos
  have hdiff : (1 + Real.cos (2 * x)) / (Real.cos x - Real.cos (2 * x)) - (4 / (3 * x ^ 2) - 7 / 9) =
      (9 * x ^ 2 * (1 + Real.cos (2 * x)) - (12 - 7 * x ^ 2) * (Real.cos x - Real.cos (2 * x))) /
        (9 * x ^ 2 * (Real.cos x - Real.cos (2 * x))) := by
    have h1 : x ^ 2 ≠ 0 := ne_of_gt (sq_pos_of_pos hx_pos)
    have h2 : Real.cos x - Real.cos (2 * x) ≠ 0 := ne_of_gt hden_gt0
    field_simp
    ring
  rw [hdiff, Real.norm_eq_abs, Real.norm_eq_abs, abs_div,
      abs_of_pos (mul_pos (mul_pos (by norm_num) (sq_pos_of_pos hx_pos)) hden_gt0),
      abs_of_pos (inv_pos.mpr (sq_pos_of_pos hn_pos))]
  have hnum_abs : |9 * x ^ 2 * (1 + Real.cos (2 * x)) - (12 - 7 * x ^ 2) * (Real.cos x - Real.cos (2 * x))| ≤
      20 * x ^ 6 := by
    have h1 : 0 ≤ 12 - 7 * x ^ 2 := by nlinarith
    have h2pow4 : (2 * x) ^ 4 / 24 = 2 * x ^ 4 / 3 := by ring
    have h2pow6 : (2 * x) ^ 6 / 720 = 4 * x ^ 6 / 45 := by ring
    have h2sq : (2 * x) ^ 2 / 2 = 2 * x ^ 2 := by ring
    have hx8_le : x ^ 8 ≤ x ^ 6 := by
      have : x ^ 2 ≤ 1 := by nlinarith
      nlinarith [pow_nonneg (le_of_lt hx_pos) 6]
    rw [abs_le]
    constructor
    · -- Lower bound: ≥ -20 x^6
      have hA : 9 * x ^ 2 * (2 - 2 * x ^ 2 + 2 * x ^ 4 / 3 - 4 * x ^ 6 / 45) ≤
          9 * x ^ 2 * (1 + Real.cos (2 * x)) := by nlinarith
      have hB : (12 - 7 * x ^ 2) * (Real.cos x - Real.cos (2 * x)) ≤
          (12 - 7 * x ^ 2) * (3 * x ^ 2 / 2 - 5 * x ^ 4 / 8 + 4 * x ^ 6 / 45) := by
        apply mul_le_mul_of_nonneg_left _ h1; linarith
      nlinarith
    · -- Upper bound: ≤ 20 x^6
      have hA : 9 * x ^ 2 * (1 + Real.cos (2 * x)) ≤
          9 * x ^ 2 * (2 - 2 * x ^ 2 + 2 * x ^ 4 / 3) := by nlinarith
      have hB : (12 - 7 * x ^ 2) * (3 * x ^ 2 / 2 - 5 * x ^ 4 / 8 - x ^ 6 / 720) ≤
          (12 - 7 * x ^ 2) * (Real.cos x - Real.cos (2 * x)) := by
        apply mul_le_mul_of_nonneg_left _ h1; linarith
      nlinarith
  have hdiv_le : |9 * x ^ 2 * (1 + Real.cos (2 * x)) - (12 - 7 * x ^ 2) * (Real.cos x - Real.cos (2 * x))| /
      (9 * x ^ 2 * (Real.cos x - Real.cos (2 * x))) ≤ 100 * x ^ 2 := by
    rw [div_le_iff₀ (mul_pos (mul_pos (by norm_num) (sq_pos_of_pos hx_pos)) hden_gt0)]
    have h1 : 9 * x ^ 4 ≤ 9 * x ^ 2 * (Real.cos x - Real.cos (2 * x)) := by nlinarith
    have h2 : 20 * x ^ 6 ≤ 100 * x ^ 2 * (9 * x ^ 4) := by nlinarith [pow_nonneg (le_of_lt hx_pos) 6]
    nlinarith [pow_nonneg (le_of_lt hx_pos) 2]
  have hx2_eq : 100 * x ^ 2 = 100 * π ^ 2 * ((n : ℝ) ^ 2)⁻¹ := by
    dsimp only [x]; field_simp
  linarith

/-- Theorem I.1: `BE(n)` grows quadratically in `n`, so it is not close to linear. -/
theorem thm_I_1_growth :
    Asymptotics.IsTheta atTop (fun n : ℕ => BE n) (fun n : ℕ => (n : ℝ) ^ 2) ∧
      ¬ Asymptotics.IsBigO atTop (fun n : ℕ => BE n) (fun n : ℕ => (n : ℝ)) := by
  have hasymp := thm_I_1_asymptotic
  rw [Asymptotics.isBigO_iff] at hasymp
  rcases hasymp with ⟨C, hC⟩
  rw [Filter.eventually_atTop] at hC
  rcases hC with ⟨N0, hN0⟩
  -- For large n, (1 / (2 * π^2)) * n^2 ≤ BE n ≤ (2 / π^2) * n^2
  have hbounds : ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      (1 / (2 * π ^ 2)) * (n : ℝ) ^ 2 ≤ BE n ∧ BE n ≤ (2 / π ^ 2) * (n : ℝ) ^ 2 := by
    obtain ⟨N1, hN1⟩ := exists_nat_gt (max (|C| + 10) (10 * π ^ 2))
    refine ⟨max (max N0 N1) 10, fun n hn => ?_⟩
    have hn0 : N0 ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
    have hn1 : N1 ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
    have hn10 : 10 ≤ n := le_trans (le_max_right _ _) hn
    have hbound := hN0 n hn0
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (by positivity : (0 : ℝ) < (n : ℝ) ^ 2))] at hbound
    have hn_gt_C : |C| + 10 < (n : ℝ) := lt_of_le_of_lt (le_max_left _ _)
      (lt_of_lt_of_le hN1 (by exact_mod_cast hn1))
    have hn_gt_pi : 10 * π ^ 2 < (n : ℝ) := lt_of_le_of_lt (le_max_right _ _)
      (lt_of_lt_of_le hN1 (by exact_mod_cast hn1))
    have hn_pos : (0 : ℝ) < n := by positivity
    have hC_inv : C * ((n : ℝ) ^ 2)⁻¹ ≤ 1 := by
      have h1 : C ≤ |C| := le_abs_self C
      have h2 : |C| ≤ (n : ℝ) ^ 2 := by nlinarith [abs_nonneg C]
      calc C * ((n : ℝ) ^ 2)⁻¹ ≤ (n : ℝ) ^ 2 * ((n : ℝ) ^ 2)⁻¹ :=
            mul_le_mul_of_nonneg_right (le_trans h1 h2) (by positivity)
        _ = 1 := mul_inv_cancel₀ (by positivity)
    have hpi2 : 0 < π ^ 2 := sq_pos_of_pos Real.pi_pos
    have hn10_r : (10 : ℝ) ≤ n := by exact_mod_cast hn10
    have hlo_err : (5 / (6 * π ^ 2)) * (n : ℝ) ^ 2 ≥ 2 := by
      rw [ge_iff_le]
      have : 10 * π ^ 2 < (n : ℝ) ^ 2 := by nlinarith
      have h1 : (5 / (6 * π ^ 2)) * (10 * π ^ 2) = 25 / 3 := by field_simp; ring
      have h2 : (5 / (6 * π ^ 2)) * (10 * π ^ 2) ≤ (5 / (6 * π ^ 2)) * (n : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_left (le_of_lt this) (by positivity)
      linarith
    have hhi_err : (2 / (3 * π ^ 2)) * (n : ℝ) ^ 2 ≥ 1 := by
      rw [ge_iff_le]
      have : 10 * π ^ 2 < (n : ℝ) ^ 2 := by nlinarith
      have h1 : (2 / (3 * π ^ 2)) * (10 * π ^ 2) = 20 / 3 := by field_simp; ring
      have h2 : (2 / (3 * π ^ 2)) * (10 * π ^ 2) ≤ (2 / (3 * π ^ 2)) * (n : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_left (le_of_lt this) (by positivity)
      linarith
    have habs := abs_le.mp hbound
    have hfrac1 : 4 / (3 * π ^ 2) * (n : ℝ) ^ 2 - 1 / (2 * π ^ 2) * (n : ℝ) ^ 2 =
        5 / (6 * π ^ 2) * (n : ℝ) ^ 2 := by field_simp; ring
    have hfrac2 : 2 / π ^ 2 * (n : ℝ) ^ 2 - 4 / (3 * π ^ 2) * (n : ℝ) ^ 2 =
        2 / (3 * π ^ 2) * (n : ℝ) ^ 2 := by field_simp; ring
    constructor <;> linarith
  rcases hbounds with ⟨N, hN⟩
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [Asymptotics.isBigO_iff]
    refine ⟨2 / π ^ 2, Filter.eventually_atTop.mpr ⟨N, fun n hn => ?_⟩⟩
    have h := hN n hn
    have hnn : 0 ≤ BE n := le_trans (by positivity) h.1
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hnn, abs_of_nonneg (sq_nonneg _)]
    exact h.2
  · rw [Asymptotics.isBigO_iff]
    refine ⟨2 * π ^ 2, Filter.eventually_atTop.mpr ⟨N, fun n hn => ?_⟩⟩
    have h := hN n hn
    have hnn : 0 ≤ BE n := le_trans (by positivity) h.1
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), abs_of_nonneg hnn]
    have h1 := mul_le_mul_of_nonneg_left h.1 (by positivity : (0 : ℝ) ≤ 2 * π ^ 2)
    have h2 : 2 * π ^ 2 * (1 / (2 * π ^ 2) * (n : ℝ) ^ 2) = (n : ℝ) ^ 2 := by
      have : π ^ 2 ≠ 0 := ne_of_gt (sq_pos_of_pos Real.pi_pos); field_simp
    linarith
  · intro hbig
    rw [Asymptotics.isBigO_iff] at hbig
    rcases hbig with ⟨M, hM⟩
    rw [Filter.eventually_atTop] at hM
    rcases hM with ⟨N2, hN2⟩
    obtain ⟨n, hn⟩ := exists_nat_gt (max (max (N : ℝ) (N2 : ℝ)) (2 * π ^ 2 * (|M| + 1)))
    have hnN : N ≤ n := by
      have : (N : ℝ) < n := lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_left _ _)) hn
      exact_mod_cast le_of_lt this
    have hnN2 : N2 ≤ n := by
      have : (N2 : ℝ) < n := lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_left _ _)) hn
      exact_mod_cast le_of_lt this
    have h1 := (hN n hnN).1
    have h2 := hN2 n hnN2
    have hnn : 0 ≤ BE n := le_trans (by positivity) h1
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hnn, abs_of_nonneg (Nat.cast_nonneg n)] at h2
    have hn_gt : 2 * π ^ 2 * (|M| + 1) < (n : ℝ) := lt_of_le_of_lt (le_max_right _ _) hn
    have hn_pos : (0 : ℝ) < n := by
      have : (0 : ℝ) ≤ 2 * π ^ 2 * (|M| + 1) := by positivity
      linarith
    have hM_le : M ≤ |M| := le_abs_self M
    have h3 : (1 / (2 * π ^ 2)) * (n : ℝ) ^ 2 ≤ M * (n : ℝ) := le_trans h1 h2
    have h4 : (1 / (2 * π ^ 2)) * (n : ℝ) ≤ M := by
      have := mul_le_mul_of_nonneg_right h3 (inv_nonneg.mpr (le_of_lt hn_pos))
      have hne : (n : ℝ) ≠ 0 := ne_of_gt hn_pos
      have hl : 1 / (2 * π ^ 2) * (n : ℝ) ^ 2 * (n : ℝ)⁻¹ = 1 / (2 * π ^ 2) * (n : ℝ) := by field_simp
      have hr : M * (n : ℝ) * (n : ℝ)⁻¹ = M := by field_simp
      linarith
    have h5 : (n : ℝ) ≤ 2 * π ^ 2 * M := by
      have := mul_le_mul_of_nonneg_left h4 (by positivity : (0 : ℝ) ≤ 2 * π ^ 2)
      have hpi : π ^ 2 ≠ 0 := ne_of_gt (sq_pos_of_pos Real.pi_pos)
      have hl : 2 * π ^ 2 * (1 / (2 * π ^ 2) * (n : ℝ)) = (n : ℝ) := by field_simp
      linarith
    nlinarith [sq_pos_of_pos Real.pi_pos]

/-- Helper: exact `gcd` in `ℝ[X]` from explicit monic common divisor and Bezout witness for cofactors. -/
lemma polynomial_gcd_eq_of_bezout {f g d qf qg a b : ℝ[X]} (hd : d.Monic)
    (hf : f = d * qf) (hg : g = d * qg) (hbez : a * qf + b * qg = 1) :
    gcd f g = d := by
  have hd_dvd : d ∣ gcd f g := dvd_gcd ⟨qf, hf⟩ ⟨qg, hg⟩
  have hgcd_dvd : gcd f g ∣ d := by
    have h1 : gcd f g ∣ d * qf := hf ▸ gcd_dvd_left f g
    have h2 : gcd f g ∣ d * qg := hg ▸ gcd_dvd_right f g
    have h3 : gcd f g ∣ a * (d * qf) + b * (d * qg) :=
      dvd_add (dvd_mul_of_dvd_right h1 a) (dvd_mul_of_dvd_right h2 b)
    have h4 : a * (d * qf) + b * (d * qg) = d := by
      calc a * (d * qf) + b * (d * qg) = d * (a * qf + b * qg) := by ring
        _ = d * 1 := by rw [hbez]
        _ = d := mul_one d
    rwa [h4] at h3
  have hassoc : Associated (gcd f g) d := associated_of_dvd_dvd hgcd_dvd hd_dvd
  have hnorm_gcd : normalize (gcd f g) = gcd f g := normalize_gcd f g
  have hnorm_d : normalize d = d :=
    (Polynomial.normalize_eq_self_iff_monic hd.ne_zero).mpr hd
  rw [← hnorm_gcd, ← hnorm_d]
  exact normalize_eq_normalize_iff_associated.mpr hassoc

/-- Corollary I.1, `n = 4`: `BE(4) = √2` is attained by `p = √2(x³ + x) + 2x² = 2S_4(x)`, with
`gcd(p, x⁴ + 1) = x² + √2x + 1`, `cn(p) = √2 - 1`, `il(p) = 1` and `be(p) = √2`. -/
theorem cor_I_1_four :
    BE 4 = Real.sqrt 2 ∧ IsGreatest (beSet 4) (Real.sqrt 2) ∧
      C (Real.sqrt 2) * (X ^ 3 + X) + C 2 * X ^ 2 = C 2 * sinePoly 4 ∧
      C (Real.sqrt 2) * (X ^ 3 + X) + C 2 * X ^ 2 ∈ Tspace 4 ∧
      gcd (C (Real.sqrt 2) * (X ^ 3 + X) + C 2 * X ^ 2) (X ^ 4 + 1) =
        X ^ 2 + C (Real.sqrt 2) * X + 1 ∧
      cn 4 (C (Real.sqrt 2) * (X ^ 3 + X) + C 2 * X ^ 2) = Real.sqrt 2 - 1 ∧
      il 4 (C (Real.sqrt 2) * (X ^ 3 + X) + C 2 * X ^ 2) = 1 ∧
      be 4 (C (Real.sqrt 2) * (X ^ 3 + X) + C 2 * X ^ 2) = Real.sqrt 2 := by
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsq2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsq2_ne : Real.sqrt 2 ≠ 0 := ne_of_gt hsq2_pos
  have hv4 := thm_I_1_value 4 (by omega)
  have ha4 := thm_I_1_attained 4 (by omega)
  have hBE4 : BE 4 = Real.sqrt 2 := by
    rw [hv4.1]
    have h1 : 2 * π / (4 : ℕ) = π / 2 := by push_cast; ring
    have h2 : π / (4 : ℕ) = π / 4 := by push_cast; ring
    rw [h1, h2, Real.cos_pi_div_two, Real.cos_pi_div_four]
    field_simp
    nlinarith
  have hp_eq : C (Real.sqrt 2) * (X ^ 3 + X) + C 2 * X ^ 2 = C 2 * sinePoly 4 := by
    unfold sinePoly
    have hioo : Finset.Ioo 0 4 = {1, 2, 3} := by decide
    rw [hioo, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    have h1 : ((1 : ℕ) : ℝ) * π / (4 : ℕ) = π / 4 := by push_cast; ring
    have h2 : ((2 : ℕ) : ℝ) * π / (4 : ℕ) = π / 2 := by push_cast; ring
    have h3 : ((3 : ℕ) : ℝ) * π / (4 : ℕ) = π - π / 4 := by push_cast; ring
    rw [h1, h2, h3, Real.sin_pi_sub, Real.sin_pi_div_four, Real.sin_pi_div_two]
    have hC2 : C (2 : ℝ) * C (Real.sqrt 2 / 2) = C (Real.sqrt 2) := by
      rw [← map_mul]; congr 1; ring
    simp only [map_one, one_mul, pow_one]
    linear_combination (X + X ^ 3) * hC2.symm
  have hcn4 : cn 4 (C (Real.sqrt 2) * (X ^ 3 + X) + C 2 * X ^ 2) = Real.sqrt 2 - 1 := by
    rw [hp_eq, cn_C_mul (by norm_num : (0 : ℝ) < 2), ha4.2.2.2.2.1]
    have htan : Real.tan (π / (2 * (4 : ℕ))) = Real.sqrt 2 - 1 := by
      rw [Real.tan_eq_sin_div_cos]
      have h2 : π / 4 = 2 * (π / (2 * (4 : ℕ))) := by push_cast; ring
      have hs := Real.sin_pi_div_four
      have hc := Real.cos_pi_div_four
      rw [h2, Real.sin_two_mul] at hs
      rw [h2, Real.cos_two_mul] at hc
      have hcos_pos : 0 < Real.cos (π / (2 * (4 : ℕ))) := by
        apply Real.cos_pos_of_mem_Ioo
        constructor
        · linarith [Real.pi_pos, show (0 : ℝ) < π / (2 * (4 : ℕ)) by positivity]
        · push_cast; linarith [Real.pi_pos]
      have hcos_ne : Real.cos (π / (2 * (4 : ℕ))) ≠ 0 := ne_of_gt hcos_pos
      have h1 : 2 * Real.cos (π / (2 * (4 : ℕ))) ^ 2 = 1 + Real.sqrt 2 / 2 := by linarith
      rw [div_eq_iff hcos_ne]
      have h2' : Real.sin (π / (2 * (4 : ℕ))) * (2 * Real.cos (π / (2 * (4 : ℕ)))) = Real.sqrt 2 / 2 := by linarith
      have h3 : (Real.sqrt 2 - 1) * (2 * Real.cos (π / (2 * (4 : ℕ))) ^ 2) = Real.sqrt 2 / 2 := by
        rw [h1]; nlinarith
      nlinarith
    rw [htan]; ring
  have hil4 : il 4 (C (Real.sqrt 2) * (X ^ 3 + X) + C 2 * X ^ 2) = 1 := by
    rw [hp_eq, il_C_mul_pos 4 (by norm_num : (0 : ℝ) < 2), ha4.2.2.2.2.2]
    have h1 : 2 * π / (4 : ℕ) = π / 2 := by push_cast; ring
    have h2 : π / (4 : ℕ) = π / 4 := by push_cast; ring
    rw [h1, h2, Real.sin_pi_div_four, Real.cos_pi_div_four, Real.cos_pi_div_two]
    field_simp; ring
  have hbe4 : be 4 (C (Real.sqrt 2) * (X ^ 3 + X) + C 2 * X ^ 2) = Real.sqrt 2 := by
    rw [hp_eq, be_C_mul (by norm_num : (0 : ℝ) < 2), ha4.2.2.1, hBE4]
  have hgcd4 : gcd (C (Real.sqrt 2) * (X ^ 3 + X) + C 2 * X ^ 2) (X ^ 4 + 1) =
      X ^ 2 + C (Real.sqrt 2) * X + 1 := by
    apply polynomial_gcd_eq_of_bezout
      (qf := C (Real.sqrt 2) * X)
      (qg := X ^ 2 - C (Real.sqrt 2) * X + 1)
      (a := C (-1 / Real.sqrt 2) * X + 1)
      (b := 1)
    · have h1 := quad_monic (-Real.sqrt 2 / 2)
      have hrew : X ^ 2 + C (Real.sqrt 2) * X + 1 = X ^ 2 - C (2 * (-Real.sqrt 2 / 2)) * X + 1 := by
        have : 2 * (-Real.sqrt 2 / 2) = -Real.sqrt 2 := by ring
        rw [this, map_neg]; ring
      rwa [hrew]
    · have hC2 : C (Real.sqrt 2) * C (Real.sqrt 2) = C 2 := by rw [← map_mul, ← sq, hsq2]
      linear_combination -(X ^ 2) * hC2
    · have hC2 : C (Real.sqrt 2) * C (Real.sqrt 2) = 2 := by
        rw [← map_mul, ← sq, hsq2, map_ofNat]
      linear_combination (X ^ 2) * hC2
    · have hC1 : C (-1 / Real.sqrt 2) * C (Real.sqrt 2) = C (-1 : ℝ) := by
        rw [← map_mul]; congr 1; field_simp
      rw [map_neg, map_one] at hC1
      linear_combination (X ^ 2) * hC1
  refine ⟨hBE4, by rw [← hBE4]; exact hv4.2.2, hp_eq,
    by rw [hp_eq]; exact Tspace_C_mul 2 ha4.1, hgcd4, hcn4, hil4, hbe4⟩

/-- Helper: exact values `cos(π/5) = (1 + √5)/4` and `cos(2π/5) = (√5 - 1)/4`. -/
lemma cos_pi_div_five_eq : Real.cos (π / 5) = (1 + Real.sqrt 5) / 4 ∧
    Real.cos (2 * π / 5) = (Real.sqrt 5 - 1) / 4 := by
  set c : ℝ := Real.cos (π / 5)
  have hc_pos : 0 < c := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hcos3 : Real.cos (3 * (π / 5)) = -Real.cos (2 * (π / 5)) := by
    rw [← Real.cos_pi_sub]; congr 1; ring
  have h3 : Real.cos (3 * (π / 5)) = 4 * c ^ 3 - 3 * c := by
    have : 3 * (π / 5) = 2 * (π / 5) + π / 5 := by ring
    rw [this, Real.cos_add, Real.cos_two_mul, Real.sin_two_mul]
    have hsin2 : Real.sin (π / 5) ^ 2 = 1 - c ^ 2 := by
      dsimp only [c]; linarith [Real.sin_sq_add_cos_sq (π / 5)]
    dsimp only [c]; nlinarith
  have h2 : Real.cos (2 * (π / 5)) = 2 * c ^ 2 - 1 := Real.cos_two_mul (π / 5)
  have hpoly : (c + 1) * (4 * c ^ 2 - 2 * c - 1) = 0 := by linarith
  have hquad : 4 * c ^ 2 - 2 * c - 1 = 0 := (mul_eq_zero.mp hpoly).resolve_left (by linarith)
  have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hfac : (4 * c - (1 + Real.sqrt 5)) * (4 * c - (1 - Real.sqrt 5)) = 0 := by nlinarith
  have hsq5_gt1 : 1 < Real.sqrt 5 := by
    have : (1 : ℝ) < 5 := by norm_num
    nlinarith [Real.sqrt_nonneg 5]
  have hc_eq : c = (1 + Real.sqrt 5) / 4 := by
    rcases mul_eq_zero.mp hfac with h | h
    · linarith
    · exfalso; linarith
  have hc2_eq : Real.cos (2 * π / 5) = (Real.sqrt 5 - 1) / 4 := by
    have harg : 2 * π / 5 = 2 * (π / 5) := by ring
    rw [harg, h2, hc_eq]; nlinarith
  exact ⟨hc_eq, hc2_eq⟩

/-- Corollary I.1, `n = 5`: `BE(5) = (3 + √5)/2` is attained by
`p = ((√5 - 1)/2)(x⁴ + x) + (x³ + x²)`, a positive multiple of `S_5(x)`, with
`gcd(p, x⁵ + 1) = (x + 1)(x² + ((√5 - 1)/2)x + 1)`, `cn(p) = (3√5 - 5)/10`,
`il(p) = (√5 - 1)/2` and `be(p) = (3 + √5)/2`. -/
theorem cor_I_1_five :
    BE 5 = (3 + Real.sqrt 5) / 2 ∧ IsGreatest (beSet 5) ((3 + Real.sqrt 5) / 2) ∧
      (∃ c : ℝ, 0 < c ∧
        C ((Real.sqrt 5 - 1) / 2) * (X ^ 4 + X) + (X ^ 3 + X ^ 2) = C c * sinePoly 5) ∧
      C ((Real.sqrt 5 - 1) / 2) * (X ^ 4 + X) + (X ^ 3 + X ^ 2) ∈ Tspace 5 ∧
      gcd (C ((Real.sqrt 5 - 1) / 2) * (X ^ 4 + X) + (X ^ 3 + X ^ 2)) (X ^ 5 + 1) =
        (X + 1) * (X ^ 2 + C ((Real.sqrt 5 - 1) / 2) * X + 1) ∧
      cn 5 (C ((Real.sqrt 5 - 1) / 2) * (X ^ 4 + X) + (X ^ 3 + X ^ 2)) =
        (3 * Real.sqrt 5 - 5) / 10 ∧
      il 5 (C ((Real.sqrt 5 - 1) / 2) * (X ^ 4 + X) + (X ^ 3 + X ^ 2)) = (Real.sqrt 5 - 1) / 2 ∧
      be 5 (C ((Real.sqrt 5 - 1) / 2) * (X ^ 4 + X) + (X ^ 3 + X ^ 2)) =
        (3 + Real.sqrt 5) / 2 := by
  have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hsq5_gt2 : 2 < Real.sqrt 5 := by nlinarith [Real.sqrt_nonneg 5]
  have hcos := cos_pi_div_five_eq
  have hv5 := thm_I_1_value 5 (by omega)
  have ha5 := thm_I_1_attained 5 (by omega)
  set b5 : ℝ := (Real.sqrt 5 - 1) / 2
  set φ5 : ℝ := (1 + Real.sqrt 5) / 2
  have hb5_pos : 0 < b5 := by dsimp only [b5]; linarith
  have hb5_φ5 : b5 * φ5 = 1 := by dsimp only [b5, φ5]; nlinarith
  have hBE5 : BE 5 = (3 + Real.sqrt 5) / 2 := by
    rw [hv5.1]
    have h1 : 2 * π / (5 : ℕ) = 2 * π / 5 := by push_cast; ring
    have h2 : π / (5 : ℕ) = π / 5 := by push_cast; ring
    rw [h1, h2, hcos.1, hcos.2]
    have hden : (1 + Real.sqrt 5) / 4 - (Real.sqrt 5 - 1) / 4 = 1 / 2 := by ring
    rw [hden]; ring
  have hs1_pos : 0 < Real.sin (π / 5) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
  set c5 : ℝ := b5 / Real.sin (π / 5)
  have hc5_pos : 0 < c5 := div_pos hb5_pos hs1_pos
  have hp_eq : C b5 * (X ^ 4 + X) + (X ^ 3 + X ^ 2) = C c5 * sinePoly 5 := by
    unfold sinePoly
    have hioo : Finset.Ioo 0 5 = {1, 2, 3, 4} := by decide
    rw [hioo, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_singleton]
    have h1 : ((1 : ℕ) : ℝ) * π / (5 : ℕ) = π / 5 := by push_cast; ring
    have h2 : ((2 : ℕ) : ℝ) * π / (5 : ℕ) = 2 * (π / 5) := by push_cast; ring
    have h3 : ((3 : ℕ) : ℝ) * π / (5 : ℕ) = π - 2 * (π / 5) := by push_cast; ring
    have h4 : ((4 : ℕ) : ℝ) * π / (5 : ℕ) = π - π / 5 := by push_cast; ring
    rw [h1, h2, h3, h4, Real.sin_pi_sub, Real.sin_pi_sub, Real.sin_two_mul, hcos.1]
    have hC1 : C c5 * C (Real.sin (π / 5)) = C b5 := by
      rw [← map_mul]; congr 1; dsimp only [c5]; field_simp
    have hC2 : C c5 * C (2 * Real.sin (π / 5) * ((1 + Real.sqrt 5) / 4)) = 1 := by
      rw [← map_mul, ← map_one (f := C)]; congr 1
      dsimp only [c5]; have hsne : Real.sin (π / 5) ≠ 0 := ne_of_gt hs1_pos
      field_simp; dsimp only [b5]; nlinarith
    simp only [pow_one]
    linear_combination -(X + X ^ 4) * hC1 - (X ^ 2 + X ^ 3) * hC2
  have hil5 : il 5 (C b5 * (X ^ 4 + X) + (X ^ 3 + X ^ 2)) = b5 := by
    rw [hp_eq, il_C_mul_pos 5 hc5_pos, ha5.2.2.2.2.2]
    have h1 : 2 * π / (5 : ℕ) = 2 * π / 5 := by push_cast; ring
    have h2 : π / (5 : ℕ) = π / 5 := by push_cast; ring
    rw [h1, h2, hcos.1, hcos.2]
    dsimp only [c5]
    have hsne : Real.sin (π / 5) ≠ 0 := ne_of_gt hs1_pos
    field_simp; ring
  have hbe5 : be 5 (C b5 * (X ^ 4 + X) + (X ^ 3 + X ^ 2)) = (3 + Real.sqrt 5) / 2 := by
    rw [hp_eq, be_C_mul hc5_pos, ha5.2.2.1, hBE5]
  have hcn5 : cn 5 (C b5 * (X ^ 4 + X) + (X ^ 3 + X ^ 2)) = (3 * Real.sqrt 5 - 5) / 10 := by
    have h1 := hbe5
    unfold be at h1
    rw [hil5] at h1
    have hcn_pos : 0 < cn 5 (C b5 * (X ^ 4 + X) + (X ^ 3 + X ^ 2)) := by
      rw [hp_eq, cn_C_mul hc5_pos]; exact mul_pos hc5_pos (cn_pos_of_ne_zero (by omega) ha5.1 ha5.2.1)
    have hcn_ne : cn 5 (C b5 * (X ^ 4 + X) + (X ^ 3 + X ^ 2)) ≠ 0 := ne_of_gt hcn_pos
    have h2 : b5 / cn 5 (C b5 * (X ^ 4 + X) + (X ^ 3 + X ^ 2)) = (5 + Real.sqrt 5) / 2 := by linarith
    have h3 : b5 = (5 + Real.sqrt 5) / 2 * cn 5 (C b5 * (X ^ 4 + X) + (X ^ 3 + X ^ 2)) := by
      have := (div_eq_iff hcn_ne).mp h2; linarith
    dsimp only [b5] at h3
    nlinarith
  have hgcd5 : gcd (C b5 * (X ^ 4 + X) + (X ^ 3 + X ^ 2)) (X ^ 5 + 1) =
      (X + 1) * (X ^ 2 + C b5 * X + 1) := by
    apply polynomial_gcd_eq_of_bezout
      (qf := C b5 * X)
      (qg := X ^ 2 - C φ5 * X + 1)
      (a := C (-1 / b5) * X + C (φ5 / b5))
      (b := 1)
    · have hX1 : (X + 1 : ℝ[X]).Monic := by simpa [map_one] using Polynomial.monic_X_add_C (1 : ℝ)
      have hq : (X ^ 2 + C b5 * X + 1 : ℝ[X]).Monic := by
        have h1 := quad_monic (-b5 / 2)
        have hrew : X ^ 2 + C b5 * X + 1 = X ^ 2 - C (2 * (-b5 / 2)) * X + 1 := by
          have : 2 * (-b5 / 2) = -b5 := by ring
          rw [this, map_neg]; ring
        rwa [hrew]
      exact hX1.mul hq
    · have hCb : C b5 * C b5 + C b5 = 1 := by
        rw [← map_mul, ← map_add, ← map_one (f := C)]; congr 1; dsimp only [b5]; nlinarith
      linear_combination -(X ^ 2 + X ^ 3) * hCb
    · have hqprod : (X ^ 2 + C b5 * X + 1) * (X ^ 2 - C φ5 * X + 1) = X ^ 4 - X ^ 3 + X ^ 2 - X + 1 := by
        have hC1 : C b5 - C φ5 = -1 := by
          rw [← map_sub, ← map_one (f := C), ← map_neg]; congr 1; dsimp only [b5, φ5]; ring
        have hC2 : C b5 * C φ5 = 1 := by rw [← map_mul, hb5_φ5, map_one]
        linear_combination (X ^ 3 + X) * hC1 - X ^ 2 * hC2
      rw [mul_assoc, hqprod]; ring
    · have hC1 : C (-1 / b5) * C b5 = C (-1 : ℝ) := by
        rw [← map_mul]; congr 1; field_simp
      have hC2 : C (φ5 / b5) * C b5 = C φ5 := by
        rw [← map_mul]; congr 1; field_simp
      rw [map_neg, map_one] at hC1
      linear_combination (X ^ 2) * hC1 + X * hC2
  refine ⟨hBE5, by rw [← hBE5]; exact hv5.2.2, ⟨c5, hc5_pos, hp_eq⟩,
    by rw [hp_eq]; exact Tspace_C_mul c5 ha5.1, hgcd5, hcn5, hil5, hbe5⟩

/-- Corollary I.2: for `n ≥ 4`, `be(p) < BE(n)` on `T_cop(n)`, and
`sup_{p ∈ T_cop(n)} be(p) = BE(n)`. -/
theorem cor_I_2 (n : ℕ) (hn : 4 ≤ n) :
    (∀ p ∈ coprimeSet n, be n p < BE n) ∧ IsLUB (be n '' coprimeSet n) (BE n) := by
  have hn3 : 3 ≤ n := by omega
  have hn2 : 2 ≤ n := by omega
  have hBE : BE n = targetBE n := (thm_I_1_value n hn3).1
  have hstrict : ∀ p ∈ coprimeSet n, be n p < BE n := by
    intro p hcop
    have hp : p ∈ Tspace n := hcop.1
    have hp0 : p ≠ 0 := hcop.2.1
    have hcn_pos : 0 < cn n p := cn_pos_of_ne_zero hn2 hp hp0
    set s : ℝ := (cn n p)⁻¹
    have hs_pos : 0 < s := inv_pos.mpr hcn_pos
    have hsp_mem : C s * p ∈ Tspace n := Tspace_C_mul s hp
    have hsp_ne : C s * p ≠ 0 := mul_ne_zero (by rw [ne_eq, C_eq_zero]; exact ne_of_gt hs_pos) hp0
    have hsp_cn : cn n (C s * p) = 1 := by
      rw [cn_C_mul hs_pos]; dsimp only [s]; exact inv_mul_cancel₀ (ne_of_gt hcn_pos)
    have hsp_cop : C s * p ∈ coprimeSet n := by
      refine ⟨hsp_mem, hsp_ne, ?_⟩
      set D := (X ^ n + 1 : ℝ[X]) / (X + 1) ^ (n % 2)
      have hunit : IsUnit (C s : ℝ[X]) := isUnit_C.mpr (isUnit_iff_ne_zero.mpr (ne_of_gt hs_pos))
      have hd1 : gcd (C s * p) D ∣ gcd p D := by
        apply dvd_gcd
        · have h := gcd_dvd_left (C s * p) D
          have hinv : p = C s⁻¹ * (C s * p) := by
            rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ (ne_of_gt hs_pos), map_one, one_mul]
          conv_rhs => rw [hinv]
          exact dvd_mul_of_dvd_right h _
        · exact gcd_dvd_right _ _
      have hd2 : gcd p D ∣ gcd (C s * p) D :=
        dvd_gcd (dvd_mul_of_dvd_right (gcd_dvd_left p D) _) (gcd_dvd_right p D)
      have hassoc : Associated (gcd (C s * p) D) (gcd p D) := associated_of_dvd_dvd hd1 hd2
      rw [hcop.2.2] at hassoc
      rw [← normalize_gcd, normalize_eq_normalize_iff_associated.mpr hassoc, normalize_one]
    rw [hBE, ← be_C_mul hs_pos]
    exact (be_le_targetBE_and_uniqueness hn3 hsp_mem hsp_ne hsp_cn).2.2 hn hsp_cop
  refine ⟨hstrict, ?_, ?_⟩
  · rintro _ ⟨p, hp, rfl⟩
    exact le_of_lt (hstrict p hp)
  · -- Show every upper bound B of be n '' coprimeSet n satisfies BE n ≤ B!
    intro B hB
    by_contra hlt
    push Not at hlt
    -- Construct p_ε for ε ∈ (0, 1) with u_0 = -1 and u_k = t_{k-1} + ε (t_k - t_{k-1}) (1 ≤ k < m)
    set m : ℕ := n / 2
    have hm2 : 2 ≤ m := by omega
    let uε : ℝ → Fin m → ℝ := fun ε k =>
      if h0 : k.1 = 0 then -1
      else tNode0 n ⟨k.1 - 1, by omega⟩ + ε * (tNode0 n k - tNode0 n ⟨k.1 - 1, by omega⟩)
    let pε : ℝ → ℝ[X] := fun ε =>
      liftTspace n (C ((2 : ℝ) ^ m) * ∏ k : Fin m, (X - C (uε ε k)) - Dn n)
    -- Show for every ε ∈ (0, 1): pε ε ∈ coprimeSet n, cn n (pε ε) = 1, and
    -- be n (pε ε) ≥ - ∏ k, (v_1 - uε ε k) / (v_1 - tNode0 n k)!
    have hpε_props : ∀ ε : ℝ, 0 < ε → ε < 1 →
        pε ε ∈ coprimeSet n ∧
        - ∏ k : Fin m, ((cosNode n 1 - uε ε k) / (cosNode n 1 - tNode0 n k)) ≤ be n (pε ε) := by
      intro ε hε0 hε1
      have hu_order : ∀ k : Fin m,
          (k.1 = 0 → uε ε k = -1) ∧
          (0 < k.1 → tNode0 n ⟨k.1 - 1, by omega⟩ < uε ε k ∧ uε ε k < tNode0 n k) := by
        intro k
        constructor
        · intro h0; dsimp only [uε]; simp only [h0, ↓reduceDIte]
        · intro hpos
          dsimp only [uε]; simp only [show k.1 ≠ 0 by omega, ↓reduceDIte]
          have hlt_t : tNode0 n ⟨k.1 - 1, by omega⟩ < tNode0 n k :=
            (tNode0_strictMono hn2) (Fin.mk_lt_mk.mpr (by omega))
          exact ⟨by nlinarith, by nlinarith⟩
      have hu_Icc : ∀ k : Fin m, -1 ≤ uε ε k ∧ uε ε k ≤ 1 := by
        intro k
        by_cases h0 : k.1 = 0
        · rw [(hu_order k).1 h0]; norm_num
        · have h := (hu_order k).2 (by omega)
          have h1 := tNode0_mem_Ioo hn2 ⟨k.1 - 1, by omega⟩
          have h2 := tNode0_mem_Ioo hn2 k
          exact ⟨by linarith [h1.1, h.1], by linarith [h2.2, h.2]⟩
      have hp_eq_Phi : pε ε = Phi n (uε ε) := (Phi_eq_liftTspace hn2 (uε ε)).symm
      have hp_mem : pε ε ∈ Tspace n := by rw [hp_eq_Phi]; exact Phi_mem_Tspace hn2 _
      -- Check uε ε k ≠ tNode0 n i for all k, i
      have hu_ne_t : ∀ k i : Fin m, uε ε k ≠ tNode0 n i := by
        intro k i
        by_cases h0 : k.1 = 0
        · rw [(hu_order k).1 h0]; linarith [(tNode0_mem_Ioo hn2 i).1]
        · have h := (hu_order k).2 (by omega)
          by_cases hik : i.1 < k.1
          · have hle : tNode0 n i ≤ tNode0 n ⟨k.1 - 1, by omega⟩ :=
              (tNode0_strictMono hn2).monotone (Fin.mk_le_mk.mpr (by omega))
            linarith
          · have hle : tNode0 n k ≤ tNode0 n i :=
              (tNode0_strictMono hn2).monotone (Fin.mk_le_mk.mpr (by omega))
            linarith
      have hp_ne : pε ε ≠ 0 := by
        intro h0
        have hcos := cosPoly_Phi hn2 (uε ε)
        rw [← hp_eq_Phi, h0, (cosPoly_eq_zero_iff hn2 (zero_mem_Tspace_core n)).mpr rfl] at hcos
        have hEv := congr_arg (fun q : ℝ[X] => q.eval (tNode0 n ⟨0, by omega⟩)) hcos
        simp only [eval_zero, eval_sub, eval_mul, eval_C, eval_prod_X_sub_C] at hEv
        have hDn0 : (Dn n).eval (tNode0 n ⟨0, by omega⟩) = 0 := by
          unfold Dn; rw [eval_mul, eval_C, eval_prod_X_sub_C,
            Finset.prod_eq_zero (Finset.mem_univ ⟨0, by omega⟩) (sub_self _), mul_zero]
        rw [hDn0, sub_zero] at hEv
        have hprod_ne : (∏ k : Fin m, (tNode0 n ⟨0, by omega⟩ - uε ε k)) ≠ 0 :=
          Finset.prod_ne_zero_iff.mpr fun k _ => sub_ne_zero.mpr (Ne.symm (hu_ne_t k ⟨0, by omega⟩))
        exact mul_ne_zero (pow_ne_zero m two_ne_zero) hprod_ne hEv.symm
      -- Show pε ε ∈ coprimeSet n!
      have hcop : pε ε ∈ coprimeSet n := by
        refine ⟨hp_mem, hp_ne, ?_⟩
        have hdiv_xn : (X ^ n + 1 : ℝ[X]) / (X + 1) ^ (n % 2) =
            ∏ i : Fin m, (X ^ 2 - C (2 * tNode0 n i) * X + 1) := by
          have hX1_ne : ((X + 1 : ℝ[X]) ^ (n % 2)) ≠ 0 := by
            apply pow_ne_zero; intro h0
            have := congr_arg (fun q : ℝ[X] => q.eval 0) h0; simp at this
          rw [X_pow_add_one_eq_prod hn2, mul_div_cancel_left₀ _ hX1_ne]
        rw [hdiv_xn]
        -- Show IsCoprime (pε ε) (X^2 - 2 t_i X + 1) for every i : Fin m!
        have hcop_i : ∀ i : Fin m, IsCoprime (pε ε) (X ^ 2 - C (2 * tNode0 n i) * X + 1) := by
          intro i
          set Q : ℝ[X] := X ^ 2 - C (2 * tNode0 n i) * X + 1
          have hQ_irr : Irreducible Q := by
            apply Polynomial.irreducible_of_degree_le_three_of_not_isRoot
            · dsimp only [Q]; rw [quad_natDegree]; decide
            · intro r hr
              dsimp only [Q] at hr
              simp only [Polynomial.IsRoot, eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_C, eval_one] at hr
              have ht_lt1 : tNode0 n i ^ 2 < 1 := by
                have h := tNode0_mem_Ioo hn2 i; nlinarith [h.1, h.2]
              nlinarith [sq_nonneg (r - tNode0 n i)]
          have hnot_dvd : ¬ Q ∣ pε ε := by
            intro hdvd
            set θ : ℝ := ((2 * (m - 1 - i.1) + 1 : ℕ) : ℝ) * π / n
            set z : ℂ := Complex.exp (↑θ * Complex.I)
            have hQz : aeval z Q = 0 := by
              dsimp only [Q, z]; rw [exp_quad_factor]; unfold tNode0
              have : Real.cos θ = Real.cos (((2 * (n / 2 - 1 - i.1) + 1 : ℕ) : ℝ) * π / n) := rfl
              rw [this, sub_self, Complex.ofReal_zero, mul_zero]
            have hpz : aeval z (pε ε) = 0 := by
              rcases hdvd with ⟨r, hr⟩; rw [hr, map_mul, hQz, zero_mul]
            have hXnz : aeval z (X ^ n + 1 : ℝ[X]) = 0 := by
              rw [X_pow_add_one_eq_prod hn2, map_mul, map_prod]
              rw [Finset.prod_eq_zero (Finset.mem_univ i) hQz, mul_zero]
            have hpenz : aeval z (pencil n (pε ε) 1) = 0 := by
              unfold pencil; rw [map_add, map_mul, map_one, map_one, one_mul, hXnz, hpz, add_zero]
            rw [hp_eq_Phi, pencil_Phi_one, map_mul, map_pow, map_prod] at hpenz
            have hX1_ne : aeval z (X + 1 : ℝ[X]) ≠ 0 := by
              simp only [map_add, aeval_X, map_one]
              intro h0
              have hre := congr_arg Complex.re h0
              dsimp only [z] at hre
              rw [Complex.add_re, Complex.exp_ofReal_mul_I_re, Complex.one_re, Complex.zero_re] at hre
              have : Real.cos θ = tNode0 n i := rfl
              linarith [(tNode0_mem_Ioo hn2 i).1]
            have hprod0 := (mul_eq_zero.mp hpenz).resolve_left (pow_ne_zero _ hX1_ne)
            rw [Finset.prod_eq_zero_iff] at hprod0
            rcases hprod0 with ⟨k, _, hk⟩
            dsimp only [z] at hk
            rw [exp_quad_factor] at hk
            have hcos_eq : Real.cos θ = tNode0 n i := rfl
            rw [hcos_eq] at hk
            have hdiff0 := (mul_eq_zero.mp hk).resolve_left
              (mul_ne_zero (by norm_num) (Complex.exp_ne_zero _))
            have hreal := Complex.ofReal_eq_zero.mp hdiff0
            exact hu_ne_t k i (by linarith)
          -- Irreducible Q not dividing pε ε ⇒ IsCoprime (pε ε) Q via EuclideanDomain.gcd_eq_gcd_ab!
          have hunit_gcd : IsUnit (EuclideanDomain.gcd (pε ε) Q) := by
            rcases hQ_irr.dvd_iff.mp (EuclideanDomain.gcd_dvd_right (pε ε) Q) with hu | hassoc
            · exact hu
            · exfalso; exact hnot_dvd (hassoc.dvd.trans (EuclideanDomain.gcd_dvd_left (pε ε) Q))
          rcases hunit_gcd with ⟨u, hu⟩
          refine ⟨EuclideanDomain.gcdA (pε ε) Q * ↑u⁻¹, EuclideanDomain.gcdB (pε ε) Q * ↑u⁻¹, ?_⟩
          have hbez := EuclideanDomain.gcd_eq_gcd_ab (pε ε) Q
          rw [← hu] at hbez
          calc EuclideanDomain.gcdA (pε ε) Q * ↑u⁻¹ * pε ε + EuclideanDomain.gcdB (pε ε) Q * ↑u⁻¹ * Q
              = (pε ε * EuclideanDomain.gcdA (pε ε) Q + Q * EuclideanDomain.gcdB (pε ε) Q) * ↑u⁻¹ := by ring
            _ = ↑u * ↑u⁻¹ := by rw [← hbez]
            _ = 1 := u.mul_inv
        have hcop_prod : IsCoprime (pε ε) (∏ i : Fin m, (X ^ 2 - C (2 * tNode0 n i) * X + 1)) :=
          IsCoprime.prod_right fun i _ => hcop_i i
        rcases hcop_prod with ⟨a, b, hab⟩
        have hdvd1 : gcd (pε ε) (∏ i : Fin m, (X ^ 2 - C (2 * tNode0 n i) * X + 1)) ∣ 1 := by
          conv_rhs => rw [← hab]
          exact dvd_add (dvd_mul_of_dvd_right (gcd_dvd_left _ _) a)
            (dvd_mul_of_dvd_right (gcd_dvd_right _ _) b)
        have hunit : IsUnit (gcd (pε ε) (∏ i : Fin m, (X ^ 2 - C (2 * tNode0 n i) * X + 1))) :=
          isUnit_of_dvd_one hdvd1
        rw [← normalize_gcd, normalize_eq_one.mpr hunit]
      -- Prove cn n (pε ε) = 1!
      have hcn_eq1 : cn n (pε ε) = 1 := by
        have hle1 : cn n (pε ε) ≤ 1 := by
          unfold cn
          apply csInf_le ⟨0, fun β hβ => le_of_lt hβ.1⟩
          refine ⟨zero_lt_one, fun α hα => ?_⟩
          by_cases hα1 : α = 1
          · rw [hα1, hp_eq_Phi, pencil_Phi_one]
            simpa only [map_one, one_mul] using circleRooted_of_prod_quad one_ne_zero hu_Icc
          · have hβ_pos : 0 < α - 1 := lt_of_le_of_ne (by linarith) (Ne.symm (sub_ne_zero.mpr hα1))
            set P : ℝ[X] := C α * Dn n + cosPoly n (pε ε)
            have hP_eq : P = C ((2 : ℝ) ^ m) * ∏ k : Fin m, (X - C (uε ε k)) + C (α - 1) * Dn n := by
              dsimp only [P]
              rw [hp_eq_Phi, cosPoly_Phi hn2 (uε ε), map_sub, map_one]; ring
            -- P strictly alternates sign at the m+1 points -1 < t_0 < ... < t_{m-1}!
            let pts : Fin (m + 1) → ℝ := fun j =>
              if h0 : j.1 = 0 then -1 else tNode0 n ⟨j.1 - 1, by omega⟩
            have hpts_mono : StrictMono pts := by
              intro a b hab
              dsimp only [pts]
              split_ifs with ha0 hb0
              all_goals try omega
              · exact (tNode0_mem_Ioo hn2 _).1
              · exact (tNode0_strictMono hn2) (Fin.mk_lt_mk.mpr (by omega))
            have hsign_pts : ∀ j : Fin (m + 1), 0 < (-1 : ℝ) ^ (m - j.1) * P.eval (pts j) := by
              intro j
              rw [hP_eq, eval_add, eval_mul, eval_C, eval_prod_X_sub_C, eval_mul, eval_C]
              by_cases hj0 : j.1 = 0
              · have hpts0 : pts j = -1 := by dsimp only [pts]; simp only [hj0, ↓reduceDIte]
                rw [hpts0]
                have hprod0 : ∏ k : Fin m, (-1 - uε ε k) = 0 :=
                  Finset.prod_eq_zero (Finset.mem_univ ⟨0, by omega⟩) (by rw [(hu_order ⟨0, by omega⟩).1 rfl]; ring)
                rw [hprod0, mul_zero, zero_add]
                unfold Dn; rw [eval_mul, eval_C, eval_prod_X_sub_C]
                have hneg_prod : (-1 : ℝ) ^ (m - j.1) * ∏ k : Fin m, (-1 - tNode0 n k) =
                    ∏ k : Fin m, (tNode0 n k + 1) := by
                  rw [hj0, Nat.sub_zero]
                  have : (-1 : ℝ) ^ m = ∏ _k : Fin m, (-1 : ℝ) := by simp
                  rw [this, ← Finset.prod_mul_distrib]
                  refine Finset.prod_congr rfl fun k _ => by ring
                have hrew : (-1 : ℝ) ^ (m - j.1) * ((α - 1) * ((2 : ℝ) ^ m * ∏ k : Fin m, (-1 - tNode0 n k))) =
                    (α - 1) * (2 : ℝ) ^ m * ((-1 : ℝ) ^ (m - j.1) * ∏ k : Fin m, (-1 - tNode0 n k)) := by ring
                rw [hrew, hneg_prod]
                exact mul_pos (mul_pos hβ_pos (by positivity))
                  (Finset.prod_pos fun k _ => by linarith [(tNode0_mem_Ioo hn2 k).1])
              · have hptsj : pts j = tNode0 n ⟨j.1 - 1, by omega⟩ := by
                  dsimp only [pts]; simp only [hj0, ↓reduceDIte]
                rw [hptsj]
                have hDn0 : (Dn n).eval (tNode0 n ⟨j.1 - 1, by omega⟩) = 0 := by
                  unfold Dn; rw [eval_mul, eval_C, eval_prod_X_sub_C,
                    Finset.prod_eq_zero (Finset.mem_univ ⟨j.1 - 1, by omega⟩) (sub_self _), mul_zero]
                rw [hDn0, mul_zero, add_zero]
                set i0 : Fin m := ⟨j.1 - 1, by omega⟩
                have hsign_f : (-1 : ℝ) ^ (m - j.1) * ∏ k : Fin m, (tNode0 n i0 - uε ε k) =
                    ∏ k : Fin m, (if k.1 < j.1 then tNode0 n i0 - uε ε k else uε ε k - tNode0 n i0) := by
                  have hcard : (Finset.univ.filter (fun k : Fin m => ¬ k.1 < j.1)).card = m - j.1 := by
                    have hbij : Finset.univ.filter (fun k : Fin m => ¬ k.1 < j.1) =
                        (Finset.Ico j.1 m).attach.image (fun x => ⟨x.1, (Finset.mem_Ico.mp x.2).2⟩) := by
                      ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
                        Finset.mem_attach]
                      constructor
                      · intro hk; exact ⟨⟨k.1, Finset.mem_Ico.mpr ⟨by omega, k.2⟩⟩, rfl⟩
                      · rintro ⟨⟨x, hx⟩, hxk⟩
                        have h1 := (Finset.mem_Ico.mp hx).1
                        have h2 : k.1 = x := (congr_arg Fin.val hxk).symm; omega
                    rw [hbij, Finset.card_image_of_injective]
                    · rw [Finset.card_attach, Nat.card_Ico]
                    · intro a b hab; exact Subtype.ext (congr_arg Fin.val hab)
                  have hsgn : (-1 : ℝ) ^ (m - j.1) =
                      ∏ k : Fin m, (if k.1 < j.1 then (1 : ℝ) else -1) := by
                    rw [Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const, hcard]
                  rw [hsgn, ← Finset.prod_mul_distrib]
                  refine Finset.prod_congr rfl fun k _ => by split_ifs <;> ring
                have hrew : (-1 : ℝ) ^ (m - j.1) * ((2 : ℝ) ^ m * ∏ k : Fin m, (tNode0 n i0 - uε ε k)) =
                    (2 : ℝ) ^ m * ((-1 : ℝ) ^ (m - j.1) * ∏ k : Fin m, (tNode0 n i0 - uε ε k)) := by ring
                rw [hrew, hsign_f]
                apply mul_pos (by positivity)
                apply Finset.prod_pos
                intro k _
                split_ifs with hlt
                · by_cases hk0 : k.1 = 0
                  · rw [(hu_order k).1 hk0]; linarith [(tNode0_mem_Ioo hn2 i0).1]
                  · have h1 := ((hu_order k).2 (by omega)).2
                    have h2 : tNode0 n k ≤ tNode0 n i0 :=
                      (tNode0_strictMono hn2).monotone (Fin.mk_le_mk.mpr (by omega))
                    linarith
                · have h1 := ((hu_order k).2 (by omega)).1
                  have h2 : tNode0 n i0 ≤ tNode0 n ⟨k.1 - 1, by omega⟩ :=
                    (tNode0_strictMono hn2).monotone (Fin.mk_le_mk.mpr (by omega))
                  linarith
            -- By IVT, P has m distinct roots in (-1, t_{m-1}) ⊂ [-1, 1], hence CircleRooted!
            have hroots : ∀ k : Fin m, ∃ x : ℝ,
                pts ⟨k.1, by omega⟩ < x ∧ x < pts ⟨k.1 + 1, by omega⟩ ∧ P.eval x = 0 := by
              intro k
              have hab : pts ⟨k.1, by omega⟩ < pts ⟨k.1 + 1, by omega⟩ :=
                hpts_mono (Fin.mk_lt_mk.mpr (by omega))
              have hcont : ContinuousOn (fun x => P.eval x)
                  (Set.Icc (pts ⟨k.1, by omega⟩) (pts ⟨k.1 + 1, by omega⟩)) := P.continuous.continuousOn
              have ha := hsign_pts ⟨k.1, by omega⟩
              have hb := hsign_pts ⟨k.1 + 1, by omega⟩
              have hpow : (-1 : ℝ) ^ (m - k.1) = -((-1 : ℝ) ^ (m - (k.1 + 1))) := by
                have hsucc : m - k.1 = (m - (k.1 + 1)) + 1 := by omega
                conv_lhs => rw [hsucc]
                rw [pow_succ]; ring
              dsimp only at ha hb
              rw [hpow] at ha
              by_cases hpos : 0 < (-1 : ℝ) ^ (m - (k.1 + 1))
              · have hPa : P.eval (pts ⟨k.1, by omega⟩) < 0 := by nlinarith
                have hPb : 0 < P.eval (pts ⟨k.1 + 1, by omega⟩) := by nlinarith
                obtain ⟨x, hx, hx0⟩ := intermediate_value_Ioo (le_of_lt hab) hcont ⟨hPa, hPb⟩
                exact ⟨x, hx.1, hx.2, hx0⟩
              · have hneg : (-1 : ℝ) ^ (m - (k.1 + 1)) < 0 := by
                  push Not at hpos; exact lt_of_le_of_ne hpos (pow_ne_zero _ (by norm_num))
                have hPa : 0 < P.eval (pts ⟨k.1, by omega⟩) := by nlinarith
                have hPb : P.eval (pts ⟨k.1 + 1, by omega⟩) < 0 := by nlinarith
                obtain ⟨x, hx, hx0⟩ := intermediate_value_Ioo' (le_of_lt hab) hcont ⟨hPb, hPa⟩
                exact ⟨x, hx.1, hx.2, hx0⟩
            choose w hw_lo hw_hi hw_root using hroots
            have hw_strict : StrictMono w := fun a b hab => by
              have h1 : pts ⟨a.1 + 1, by omega⟩ ≤ pts ⟨b.1, by omega⟩ :=
                hpts_mono.monotone (Fin.mk_le_mk.mpr (by omega))
              linarith [hw_hi a, hw_lo b]
            have hw_Icc : ∀ k : Fin m, -1 ≤ w k ∧ w k ≤ 1 := fun k => by
              have h1 : -1 = pts ⟨0, by omega⟩ := by dsimp only [pts]; simp
              have h2 : pts ⟨0, by omega⟩ ≤ pts ⟨k.1, by omega⟩ :=
                hpts_mono.monotone (Fin.mk_le_mk.mpr (Nat.zero_le _))
              have h3 : pts ⟨k.1 + 1, by omega⟩ ≤ pts ⟨m, by omega⟩ :=
                hpts_mono.monotone (Fin.mk_le_mk.mpr (by omega))
              have h4 : pts ⟨m, by omega⟩ < 1 := by
                dsimp only [pts]; simp only [show m ≠ 0 by omega, ↓reduceDIte]
                exact (tNode0_mem_Ioo hn2 _).2
              exact ⟨by linarith [hw_lo k], by linarith [hw_hi k]⟩
            have hdvd : (∏ k : Fin m, (X - C (w k) : ℝ[X])) ∣ P := by
              apply Finset.prod_dvd_of_coprime
              · intro a _ b _ hab
                exact Polynomial.isCoprime_X_sub_C_of_isUnit_sub
                  (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr (hw_strict.injective.ne hab)))
              · intro k _; exact Polynomial.dvd_iff_isRoot.mpr (hw_root k)
            rcases hdvd with ⟨Q, hPQ⟩
            have hα_pos : 0 < α := by linarith
            have hP_deg : P.natDegree = m := cosPoly_pencil_natDegree hn2 (pε ε) (ne_of_gt hα_pos)
            have hP_lc : P.leadingCoeff = α * (2 : ℝ) ^ m := cosPoly_pencil_leadingCoeff hn2 (pε ε) (ne_of_gt hα_pos)
            have hpm : (∏ k : Fin m, (X - C (w k) : ℝ[X])).Monic :=
              Polynomial.monic_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)
            have hQ0 : Q ≠ 0 := by
              intro h0; rw [h0, mul_zero] at hPQ
              have hlc : P.leadingCoeff = 0 := by rw [hPQ, leadingCoeff_zero]
              rw [hP_lc] at hlc; exact mul_ne_zero (ne_of_gt hα_pos) (pow_ne_zero m two_ne_zero) hlc
            have hQ_deg : Q.natDegree = 0 := by
              have h1 := congr_arg Polynomial.natDegree hPQ
              rw [hP_deg, Polynomial.natDegree_mul hpm.ne_zero hQ0,
                  Polynomial.natDegree_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)] at h1
              simp at h1; omega
            have hP_fac : P = C (α * (2 : ℝ) ^ m) * ∏ k : Fin m, (X - C (w k)) := by
              have hlc := congr_arg Polynomial.leadingCoeff hPQ
              rw [hP_lc, leadingCoeff_mul, hpm.leadingCoeff, one_mul, Polynomial.leadingCoeff, hQ_deg] at hlc
              rw [hPQ, Polynomial.eq_C_of_natDegree_eq_zero hQ_deg, ← hlc, mul_comm]
            exact circleRooted_of_cosPoly_factor hn2 hp_mem (ne_of_gt hα_pos) hw_Icc hP_fac
        have hge1 : 1 ≤ cn n (pε ε) := by
          -- For any 0 < α < 1, P_α has a real root < -1, hence ¬ CircleRooted!
          have hnot_cr : ∀ α : ℝ, 0 < α → α < 1 → ¬ CircleRooted (pencil n (pε ε) α) := by
            intro α hα0 hα1 hcr
            obtain ⟨w, hw_mem, hw_fac⟩ := (circleRooted_pencil_iff hn2 hp_mem (ne_of_gt hα0)).mp hcr
            -- Evaluate P_α at -1: P_α(-1) = (α - 1) * Dn(-1) has sign (-1)^{m+1}!
            -- While from hw_fac, P_α(-1) = α * 2^m * ∏ (-1 - w k) has sign (-1)^m (or 0)!
            have hEv := congr_arg (fun q : ℝ[X] => (-1 : ℝ) ^ m * q.eval (-1)) hw_fac
            have hlhs : (-1 : ℝ) ^ m * (C α * Dn n + cosPoly n (pε ε)).eval (-1) =
                (α - 1) * (2 : ℝ) ^ m * ∏ k : Fin m, (tNode0 n k + 1) := by
              rw [hp_eq_Phi, cosPoly_Phi hn2 (uε ε)]
              simp only [eval_add, eval_sub, eval_mul, eval_C, eval_prod_X_sub_C]
              have hprod0 : ∏ k : Fin m, (-1 - uε ε k) = 0 :=
                Finset.prod_eq_zero (Finset.mem_univ ⟨0, by omega⟩) (by rw [(hu_order ⟨0, by omega⟩).1 rfl]; ring)
              rw [hprod0, mul_zero, zero_sub]
              unfold Dn; rw [eval_mul, eval_C, eval_prod_X_sub_C]
              have hneg : (-1 : ℝ) ^ m * ∏ k : Fin m, (-1 - tNode0 n k) = ∏ k : Fin m, (tNode0 n k + 1) := by
                have : (-1 : ℝ) ^ m = ∏ _k : Fin m, (-1 : ℝ) := by simp
                rw [this, ← Finset.prod_mul_distrib]
                refine Finset.prod_congr rfl fun k _ => by ring
              have hrew : (-1 : ℝ) ^ m * (α * ((2 : ℝ) ^ m * ∏ k : Fin m, (-1 - tNode0 n k)) +
                  -((2 : ℝ) ^ m * ∏ k : Fin m, (-1 - tNode0 n k))) =
                  (α - 1) * (2 : ℝ) ^ m * ((-1 : ℝ) ^ m * ∏ k : Fin m, (-1 - tNode0 n k)) := by ring
              rw [hrew, hneg]
            have hrhs : (-1 : ℝ) ^ m * (C (α * (2 : ℝ) ^ m) * ∏ k : Fin m, (X - C (w k))).eval (-1) =
                α * (2 : ℝ) ^ m * ∏ k : Fin m, (w k + 1) := by
              simp only [eval_mul, eval_C, eval_prod_X_sub_C]
              have hneg : (-1 : ℝ) ^ m * ∏ k : Fin m, (-1 - w k) = ∏ k : Fin m, (w k + 1) := by
                have : (-1 : ℝ) ^ m = ∏ _k : Fin m, (-1 : ℝ) := by simp
                rw [this, ← Finset.prod_mul_distrib]
                refine Finset.prod_congr rfl fun k _ => by ring
              have hrew : (-1 : ℝ) ^ m * (α * (2 : ℝ) ^ m * ∏ k : Fin m, (-1 - w k)) =
                  α * (2 : ℝ) ^ m * ((-1 : ℝ) ^ m * ∏ k : Fin m, (-1 - w k)) := by ring
              rw [hrew, hneg]
            rw [hlhs, hrhs] at hEv
            have hneg_lhs : (α - 1) * (2 : ℝ) ^ m * ∏ k : Fin m, (tNode0 n k + 1) < 0 :=
              mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by linarith) (by positivity))
                (Finset.prod_pos fun k _ => by linarith [(tNode0_mem_Ioo hn2 k).1])
            have hnn_rhs : 0 ≤ α * (2 : ℝ) ^ m * ∏ k : Fin m, (w k + 1) :=
              mul_nonneg (by positivity) (Finset.prod_nonneg fun k _ => by linarith [(hw_mem k).1])
            linarith
          unfold cn
          have hne_cn : {β : ℝ | 0 < β ∧ ∀ α : ℝ, β ≤ α → CircleRooted (pencil n (pε ε) α)}.Nonempty :=
            ⟨il n (pε ε), il_pos_of_ne_zero hn2 hp_mem hp_ne, fun α hα =>
              circleRooted_of_il_le hn2 hp_mem (lt_of_lt_of_le (il_pos_of_ne_zero hn2 hp_mem hp_ne) hα) hα⟩
          apply le_csInf hne_cn
          intro β hβ
          by_contra hlt1
          push Not at hlt1
          exact hnot_cr β hβ.1 hlt1 (hβ.2 β le_rfl)
        exact le_antisymm hle1 hge1
      -- Finally compute be n (pε ε) ≥ interlaceFun n 1 (pε ε) - 1!
      refine ⟨hcop, ?_⟩
      unfold be
      rw [hcn_eq1, div_one]
      have hI1_le : interlaceFun n 1 (pε ε) ≤ il n (pε ε) :=
        Finset.le_sup' (fun k => interlaceFun n k (pε ε)) (Finset.mem_range.mpr (by omega))
      have hI1_eq : interlaceFun n 1 (pε ε) - 1 =
          - ∏ k : Fin m, ((cosNode n 1 - uε ε k) / (cosNode n 1 - tNode0 n k)) := by
        rw [hp_eq_Phi, interlaceFun_Phi_eq hn2 (by omega) (uε ε)]
        unfold Dn; rw [eval_mul, eval_C, eval_prod_X_sub_C]
        have h2ne : ((2 : ℝ) ^ m) ≠ 0 := pow_ne_zero m two_ne_zero
        rw [mul_div_mul_left _ _ h2ne, Finset.prod_div_distrib]; ring
      linarith
    -- As ε → 0+, - ∏ k, (v_1 - uε ε k)/(v_1 - t_k) → (1 + v_1)/(t_{m-1} - v_1) = BE n!
    let F : ℝ → ℝ := fun ε => - ∏ k : Fin m, ((cosNode n 1 - uε ε k) / (cosNode n 1 - tNode0 n k))
    have hF_cont : Continuous F := by
      dsimp only [F]
      refine Continuous.neg (continuous_finsetProd _ fun k _ => ?_)
      refine (continuous_const.sub ?_).div_const _
      dsimp only [uε]
      split_ifs
      · exact continuous_const
      · exact continuous_const.add (continuous_id.mul continuous_const)
    have hF0 : F 0 = BE n := by
      dsimp only [F]
      have hprod0 : ∏ k : Fin m, ((cosNode n 1 - uε 0 k) / (cosNode n 1 - tNode0 n k)) =
          (cosNode n 1 + 1) / (cosNode n 1 - tNode0 n ⟨m - 1, by omega⟩) := by
        let f : ℕ → ℝ := fun j =>
          if h0 : j = 0 then cosNode n 1 + 1
          else if hle : j ≤ m then cosNode n 1 - tNode0 n ⟨j - 1, by omega⟩ else 1
        have hstep : (∏ k : Fin m, ((cosNode n 1 - uε 0 k) / (cosNode n 1 - tNode0 n k))) =
            ∏ j ∈ Finset.Ico 0 m, (f j / f (j + 1)) := by
          rw [Nat.Ico_zero_eq_range, ← Fin.prod_univ_eq_prod_range]
          refine Finset.prod_congr rfl fun k _ => ?_
          have hk_le : k.1 ≤ m := le_of_lt k.2
          have hk1_ne : k.1 + 1 ≠ 0 := by omega
          have hk1_le : k.1 + 1 ≤ m := by omega
          have hfk1 : f (k.1 + 1) = cosNode n 1 - tNode0 n k := by
            dsimp only [f]
            simp only [hk1_ne, hk1_le, ↓reduceDIte]
            congr 2
          rw [hfk1]
          congr 1
          dsimp only [uε, f]
          by_cases hk0 : k.1 = 0
          · simp only [hk0, ↓reduceDIte]; ring
          · simp only [hk0, hk_le, ↓reduceDIte]; ring
        have hf_ne : ∀ j, 0 ≤ j → j ≤ m → f j ≠ 0 := by
          intro j _ hj
          dsimp only [f]
          by_cases hj0 : j = 0
          · simp only [hj0, ↓reduceDIte]
            have hlt_1 : -1 < cosNode n 1 := by
              unfold cosNode
              rw [← Real.cos_pi]
              apply Real.strictAntiOn_cos
              · refine ⟨by positivity, ?_⟩
                rw [div_le_iff₀ (by positivity : (0 : ℝ) < n), Nat.cast_one, mul_one]
                have : (4 : ℝ) ≤ n := by exact_mod_cast hn
                nlinarith [Real.pi_pos]
              · exact ⟨le_of_lt Real.pi_pos, le_rfl⟩
              · rw [div_lt_iff₀ (by positivity : (0 : ℝ) < n), Nat.cast_one, mul_one]
                have : (4 : ℝ) ≤ n := by exact_mod_cast hn
                nlinarith [Real.pi_pos]
            linarith
          · simp only [hj0, hj, ↓reduceDIte]
            intro h0
            have hDn := Dn_eval_cosNode_ne_zero hn2 (r := 1) (by omega)
            apply hDn; unfold Dn; rw [eval_mul, eval_C, eval_prod_X_sub_C]
            rw [Finset.prod_eq_zero (Finset.mem_univ ⟨j - 1, by omega⟩) h0, mul_zero]
        rw [hstep, prod_Ico_div_succ (Nat.zero_le m) hf_ne]
        dsimp only [f]
        simp only [↓reduceDIte, show m ≠ 0 by omega, le_rfl]
      rw [hprod0, hBE]
      unfold targetBE cosNode tNode0
      have htop : 2 * (n / 2 - 1 - (m - 1)) + 1 = 1 := by omega
      rw [htop]
      have h1 : ((1 : ℕ) : ℝ) * π / n = π / n := by simp
      have h2 : 2 * π * ((1 : ℕ) : ℝ) / n = 2 * π / n := by simp
      rw [h1, h2]
      have hne : Real.cos (π / n) - Real.cos (2 * π / n) ≠ 0 := by
        have h := targetBE_pos hn3; unfold targetBE at h
        intro hz; rw [hz, div_zero] at h; linarith
      have hne2 : Real.cos (2 * π / n) - Real.cos (π / n) ≠ 0 := fun h => hne (by linarith)
      field_simp; ring
    have hnhds : Tendsto F (𝓝 0) (𝓝 (BE n)) := by rw [← hF0]; exact hF_cont.tendsto 0
    have hev := (hnhds.eventually (lt_mem_nhds hlt)).and (Metric.ball_mem_nhds (0 : ℝ) zero_lt_one)
    rw [Metric.eventually_nhds_iff] at hev
    rcases hev with ⟨δ, hδ_pos, hδ⟩
    set ε : ℝ := min (δ / 2) (1 / 2)
    have hε_pos : 0 < ε := lt_min (by linarith) (by norm_num)
    have hε_lt1 : ε < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
    have hε_dist : dist ε 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hε_pos]
      exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
    have hF_gt : B < F ε := (hδ hε_dist).1
    have hp_p := hpε_props ε hε_pos hε_lt1
    have hle_B : be n (pε ε) ≤ B := hB ⟨pε ε, hp_p.1, rfl⟩
    linarith

/-- Corollary I.3: `BE(n) < BE(n + 1)` for every `n ≥ 2`. -/
theorem cor_I_3 (n : ℕ) (hn : 2 ≤ n) : BE n < BE (n + 1) := by
  by_cases hn2 : n = 2
  · subst hn2
    rw [thm_I_1_two.2, (thm_I_1_value 3 (by omega)).1]
    exact targetBE_pos (by omega)
  · have hn3 : 3 ≤ n := by omega
    rw [(thm_I_1_value n hn3).2.1, (thm_I_1_value (n + 1) (by omega)).2.1]
    have hn_pos : (0 : ℝ) < n := by positivity
    have hn1_pos : (0 : ℝ) < (n + 1 : ℕ) := by positivity
    have hlt_x : π / ((n + 1 : ℕ) : ℝ) < π / (n : ℝ) :=
      div_lt_div_of_pos_left Real.pi_pos hn_pos (by exact_mod_cast Nat.lt_succ_self n)
    have hcos_pos : 0 < Real.cos (π / n) := by
      apply Real.cos_pos_of_mem_Ioo
      refine ⟨by linarith [Real.pi_pos, show (0 : ℝ) < π / n by positivity], ?_⟩
      rw [div_lt_iff₀ hn_pos]
      have : (3 : ℝ) ≤ n := by exact_mod_cast hn3
      nlinarith [Real.pi_pos]
    have hcos_lt : Real.cos (π / n) < Real.cos (π / ((n + 1 : ℕ) : ℝ)) := by
      apply Real.strictAntiOn_cos
      · refine ⟨by positivity, ?_⟩
        rw [div_le_iff₀ hn1_pos]
        have : (4 : ℝ) ≤ (n + 1 : ℕ) := by exact_mod_cast (show 4 ≤ n + 1 by omega)
        nlinarith [Real.pi_pos]
      · refine ⟨by positivity, ?_⟩
        rw [div_le_iff₀ hn_pos]
        have : (3 : ℝ) ≤ n := by exact_mod_cast hn3
        nlinarith [Real.pi_pos]
      · exact hlt_x
    have hcos_sq : Real.cos (π / n) ^ 2 < Real.cos (π / ((n + 1 : ℕ) : ℝ)) ^ 2 := by nlinarith
    have hs3_lt : Real.sin (3 * π / (2 * ((n + 1 : ℕ) : ℝ))) < Real.sin (3 * π / (2 * (n : ℝ))) := by
      apply Real.strictMonoOn_sin
      · refine ⟨by linarith [Real.pi_pos, show (0 : ℝ) < 3 * π / (2 * ((n + 1 : ℕ) : ℝ)) by positivity], ?_⟩
        rw [div_le_iff₀ (by positivity)]
        have : (4 : ℝ) ≤ (n + 1 : ℕ) := by exact_mod_cast (show 4 ≤ n + 1 by omega)
        nlinarith [Real.pi_pos]
      · refine ⟨by linarith [Real.pi_pos, show (0 : ℝ) < 3 * π / (2 * (n : ℝ)) by positivity], ?_⟩
        rw [div_le_iff₀ (by positivity)]
        have : (3 : ℝ) ≤ n := by exact_mod_cast hn3
        nlinarith [Real.pi_pos]
      · refine div_lt_div_of_pos_left (by positivity) (by positivity) ?_
        have : (n : ℝ) < (n + 1 : ℕ) := by exact_mod_cast Nat.lt_succ_self n
        linarith
    have hs1_lt : Real.sin (π / (2 * ((n + 1 : ℕ) : ℝ))) < Real.sin (π / (2 * (n : ℝ))) := by
      apply Real.strictMonoOn_sin
      · refine ⟨by linarith [Real.pi_pos, show (0 : ℝ) < π / (2 * ((n + 1 : ℕ) : ℝ)) by positivity], ?_⟩
        rw [div_le_iff₀ (by positivity)]
        have : (4 : ℝ) ≤ (n + 1 : ℕ) := by exact_mod_cast (show 4 ≤ n + 1 by omega)
        nlinarith [Real.pi_pos]
      · refine ⟨by linarith [Real.pi_pos, show (0 : ℝ) < π / (2 * (n : ℝ)) by positivity], ?_⟩
        rw [div_le_iff₀ (by positivity)]
        have : (3 : ℝ) ≤ n := by exact_mod_cast hn3
        nlinarith [Real.pi_pos]
      · refine div_lt_div_of_pos_left Real.pi_pos (by positivity) ?_
        have : (n : ℝ) < (n + 1 : ℕ) := by exact_mod_cast Nat.lt_succ_self n
        linarith
    have hs3_pos : 0 < Real.sin (3 * π / (2 * ((n + 1 : ℕ) : ℝ))) := by
      apply Real.sin_pos_of_pos_of_lt_pi (by positivity)
      rw [div_lt_iff₀ (by positivity)]
      have : (4 : ℝ) ≤ (n + 1 : ℕ) := by exact_mod_cast (show 4 ≤ n + 1 by omega)
      nlinarith [Real.pi_pos]
    have hs1_pos : 0 < Real.sin (π / (2 * ((n + 1 : ℕ) : ℝ))) := by
      apply Real.sin_pos_of_pos_of_lt_pi (by positivity)
      rw [div_lt_iff₀ (by positivity)]
      have : (4 : ℝ) ≤ (n + 1 : ℕ) := by exact_mod_cast (show 4 ≤ n + 1 by omega)
      nlinarith [Real.pi_pos]
    have hden_lt : Real.sin (3 * π / (2 * ((n + 1 : ℕ) : ℝ))) * Real.sin (π / (2 * ((n + 1 : ℕ) : ℝ))) <
        Real.sin (3 * π / (2 * (n : ℝ))) * Real.sin (π / (2 * (n : ℝ))) :=
      mul_lt_mul'' hs3_lt hs1_lt (le_of_lt hs3_pos) (le_of_lt hs1_pos)
    have h1 : Real.cos (π / n) ^ 2 / (Real.sin (3 * π / (2 * n)) * Real.sin (π / (2 * n))) <
        Real.cos (π / n) ^ 2 /
          (Real.sin (3 * π / (2 * ((n + 1 : ℕ) : ℝ))) * Real.sin (π / (2 * ((n + 1 : ℕ) : ℝ)))) :=
      div_lt_div_of_pos_left (sq_pos_of_pos hcos_pos) (mul_pos hs3_pos hs1_pos) hden_lt
    have h2 : Real.cos (π / n) ^ 2 /
          (Real.sin (3 * π / (2 * ((n + 1 : ℕ) : ℝ))) * Real.sin (π / (2 * ((n + 1 : ℕ) : ℝ)))) <
        Real.cos (π / ((n + 1 : ℕ) : ℝ)) ^ 2 /
          (Real.sin (3 * π / (2 * ((n + 1 : ℕ) : ℝ))) * Real.sin (π / (2 * ((n + 1 : ℕ) : ℝ)))) :=
      div_lt_div_of_pos_right hcos_sq (mul_pos hs3_pos hs1_pos)
    exact lt_trans h1 h2

end MandelRobinsBoundingErrorAndExactness
