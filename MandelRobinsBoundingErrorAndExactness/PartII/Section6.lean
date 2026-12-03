/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import MandelRobinsBoundingErrorAndExactness.PartII.Exactness

set_option autoImplicit false

/-! Part II, Theorem II.3(c) (Mandel–Robins Section 8.5 collapse at `n = 6`):
- `thm_II_3_c_param`: parametrization of `C_1 ∩ ∂Î*` by `(a, b) ∈ Δ`, `p_1(x) = (x^2 - x + 1) q_4(x)`,
  `q_4(e^{iθ}) = e^{2iθ} Q_2(cos θ)`, and `Disc_u(Q_2) = 4[(a - 1)^2 + 4(2 - b)]`.
- `thm_II_3_c_set`: `E(6) ∩ C_1 ∩ ∂Î*` collapses to `tripod6 ∪ {(1, 2)}` with `(1, 2) ∉ closure tripod6`,
  `poly6 1 2 1 = x^5 + 2x^4 + x^3 + 2x^2 + x`, and `p(x) ↦ p(-x)` maps `E(6) ∩ C_1 ∩ ∂Î*` onto
  `E(6) ∩ C_2 ∩ ∂Î*`. -/

@[expose] public noncomputable section

namespace MandelRobinsBoundingErrorAndExactness

open Polynomial Real Filter Topology
open scoped Classical

/-! ## Section 1: Explicit `n = 6` coordinate and interlace calculations -/

private lemma poly6_eq_ofCoeffs (a b c : ℝ) :
    poly6 a b c = ofCoeffs 6 ![a, b, c / 2] := by
  unfold poly6 ofCoeffs sigmaBasis
  rw [Fin.sum_univ_three]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
  have hhalf : C (c / 2) * (X ^ 3 + X ^ 3) = C c * X ^ 3 := by
    have h2 : (X ^ 3 + X ^ 3 : ℝ[X]) = C 2 * X ^ 3 := by
      rw [map_ofNat]; ring
    rw [h2, ← mul_assoc, ← map_mul]
    congr 2; ring
  norm_num only
  rw [hhalf]
  ring

private lemma poly6_mem_Tspace (a b c : ℝ) : poly6 a b c ∈ Tspace 6 := by
  rw [poly6_eq_ofCoeffs]; exact ofCoeffs_mem_Tspace 6 _

private lemma interlaceFun_poly6_vals (a b c : ℝ) :
    interlaceFun 6 0 (poly6 a b c) = -a - b - c / 2 ∧
    interlaceFun 6 1 (poly6 a b c) = (-a + b + c) / 2 ∧
    interlaceFun 6 2 (poly6 a b c) = (a + b - c) / 2 ∧
    interlaceFun 6 3 (poly6 a b c) = a - b + c / 2 := by
  have heval : ∀ r : ℕ, interlaceFun 6 r (poly6 a b c) =
      -(a * Real.cos (2 * π * r / 6) + b * Real.cos (4 * π * r / 6) +
        (c / 2) * Real.cos (6 * π * r / 6)) := by
    intro r
    rw [poly6_eq_ofCoeffs]
    unfold interlaceFun
    rw [aeval_theta_pow_ofCoeffs (by omega : 2 ≤ 6) r ![a, b, c / 2]]
    rw [Fin.sum_univ_three]
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, Complex.ofReal_re]
    have h1 : 2 * π * (r : ℝ) * ((0 + 1 : ℕ) : ℝ) / (6 : ℕ) = 2 * π * (r : ℝ) / 6 := by push_cast; ring
    have h2 : 2 * π * (r : ℝ) * ((1 + 1 : ℕ) : ℝ) / (6 : ℕ) = 4 * π * (r : ℝ) / 6 := by push_cast; ring
    have h3 : 2 * π * (r : ℝ) * ((2 + 1 : ℕ) : ℝ) / (6 : ℕ) = 6 * π * (r : ℝ) / 6 := by push_cast; ring
    rw [h1, h2, h3]; ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [heval 0]; simp; ring
  · rw [heval 1]
    have h1 : 2 * π * (1 : ℕ) / 6 = π / 3 := by push_cast; ring
    have h2 : 4 * π * (1 : ℕ) / 6 = π - π / 3 := by push_cast; ring
    have h3 : 6 * π * (1 : ℕ) / 6 = π := by push_cast; ring
    rw [h1, h2, h3, Real.cos_pi_sub, Real.cos_pi_div_three, Real.cos_pi]; ring
  · rw [heval 2]
    have h1 : 2 * π * (2 : ℕ) / 6 = π - π / 3 := by push_cast; ring
    have h2 : 4 * π * (2 : ℕ) / 6 = 2 * π - (π - π / 3) := by push_cast; ring
    have h3 : 6 * π * (2 : ℕ) / 6 = 2 * π := by push_cast; ring
    rw [h1, h2, h3, Real.cos_two_pi_sub, Real.cos_pi_sub, Real.cos_pi_div_three, Real.cos_two_pi]; ring
  · rw [heval 3]
    have h1 : 2 * π * (3 : ℕ) / 6 = π := by push_cast; ring
    have h2 : 4 * π * (3 : ℕ) / 6 = 2 * π := by push_cast; ring
    have h3 : 6 * π * (3 : ℕ) / 6 = π + 2 * π := by push_cast; ring
    rw [h1, h2, h3, Real.cos_add_two_pi, Real.cos_pi, Real.cos_two_pi]; ring

private lemma il_poly6_le_iff (a b c t : ℝ) :
    il 6 (poly6 a b c) ≤ t ↔
      -a - b - c / 2 ≤ t ∧ (-a + b + c) / 2 ≤ t ∧ (a + b - c) / 2 ≤ t ∧ a - b + c / 2 ≤ t := by
  have hv := interlaceFun_poly6_vals a b c
  unfold il
  rw [Finset.sup'_le_iff]
  constructor
  · intro h
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [← hv.1]; exact h 0 (Finset.mem_range.mpr (by omega))
    · rw [← hv.2.1]; exact h 1 (Finset.mem_range.mpr (by omega))
    · rw [← hv.2.2.1]; exact h 2 (Finset.mem_range.mpr (by omega))
    · rw [← hv.2.2.2]; exact h 3 (Finset.mem_range.mpr (by omega))
  · rintro ⟨h0, h1, h2, h3⟩ r hr
    have hr4 : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by have := Finset.mem_range.mp hr; omega
    rcases hr4 with rfl | rfl | rfl | rfl
    · rwa [hv.1]
    · rwa [hv.2.1]
    · rwa [hv.2.2.1]
    · rwa [hv.2.2.2]

private lemma hyperplaneH_poly6_iff (a b c : ℝ) :
    (poly6 a b c ∈ hyperplaneH 6 1 ↔ 2 * a + b = 0) ∧
    (poly6 a b c ∈ hyperplaneH 6 2 ↔ 2 * a - b = 0) := by
  have hmem : ∀ r : ℕ, poly6 a b c ∈ hyperplaneH 6 r ↔
      a * 4 * Real.sin (2 * π * r / 6) + b * 2 * Real.sin (4 * π * r / 6) = 0 := by
    intro r
    unfold hyperplaneH
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨v, hv, hsum⟩
      have hveq : v = ![a, b, c / 2] := ofCoeffs_injective 6 (hv.symm.trans (poly6_eq_ofCoeffs a b c))
      rw [hveq, Fin.sum_univ_three] at hsum
      simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at hsum
      have h1 : 2 * π * (r : ℝ) * (((0 : ℕ) : ℝ) + 1) / (6 : ℕ) = 2 * π * (r : ℝ) / 6 := by push_cast; ring
      have h2 : 2 * π * (r : ℝ) * (((1 : ℕ) : ℝ) + 1) / (6 : ℕ) = 4 * π * (r : ℝ) / 6 := by push_cast; ring
      have h3 : ((6 : ℕ) : ℝ) - 2 * (((2 : ℕ) : ℝ) + 1) = 0 := by norm_num
      have h4 : ((6 : ℕ) : ℝ) - 2 * (((0 : ℕ) : ℝ) + 1) = 4 := by norm_num
      have h5 : ((6 : ℕ) : ℝ) - 2 * (((1 : ℕ) : ℝ) + 1) = 2 := by norm_num
      rw [h1, h2, h3, h4, h5] at hsum
      linarith
    · intro h0
      refine ⟨![a, b, c / 2], poly6_eq_ofCoeffs a b c, ?_⟩
      rw [Fin.sum_univ_three]
      simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
      have h1 : 2 * π * (r : ℝ) * (((0 : ℕ) : ℝ) + 1) / (6 : ℕ) = 2 * π * (r : ℝ) / 6 := by push_cast; ring
      have h2 : 2 * π * (r : ℝ) * (((1 : ℕ) : ℝ) + 1) / (6 : ℕ) = 4 * π * (r : ℝ) / 6 := by push_cast; ring
      have h3 : ((6 : ℕ) : ℝ) - 2 * (((2 : ℕ) : ℝ) + 1) = 0 := by norm_num
      have h4 : ((6 : ℕ) : ℝ) - 2 * (((0 : ℕ) : ℝ) + 1) = 4 := by norm_num
      have h5 : ((6 : ℕ) : ℝ) - 2 * (((1 : ℕ) : ℝ) + 1) = 2 := by norm_num
      rw [h1, h2, h3, h4, h5]; linarith
  have hsq3 : Real.sqrt 3 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  constructor
  · rw [hmem 1]
    have h1 : 2 * π * (1 : ℕ) / 6 = π / 3 := by push_cast; ring
    have h2 : 4 * π * (1 : ℕ) / 6 = π - π / 3 := by push_cast; ring
    rw [h1, h2, Real.sin_pi_sub, Real.sin_pi_div_three]
    have hrew : a * 4 * (Real.sqrt 3 / 2) + b * 2 * (Real.sqrt 3 / 2) = (2 * a + b) * Real.sqrt 3 := by ring
    rw [hrew, mul_eq_zero]
    exact ⟨fun h => h.resolve_right hsq3, fun h => Or.inl h⟩
  · rw [hmem 2]
    have h1 : 2 * π * (2 : ℕ) / 6 = π - π / 3 := by push_cast; ring
    have h2 : 4 * π * (2 : ℕ) / 6 = π / 3 + π := by push_cast; ring
    rw [h1, h2, Real.sin_pi_sub, Real.sin_add_pi, Real.sin_pi_div_three]
    have hrew : a * 4 * (Real.sqrt 3 / 2) + b * 2 * -(Real.sqrt 3 / 2) = (2 * a - b) * Real.sqrt 3 := by ring
    rw [hrew, mul_eq_zero]
    exact ⟨fun h => h.resolve_right hsq3, fun h => Or.inl h⟩

/-! ## Section 2: Theorems `thm_II_3_c_param` and `thm_II_3_c_set` -/

/-- Theorem II.3(c): for `n = 6`, `p = aσ_{6,1} + bσ_{6,2} + cx³` lies in `C_1 ∩ ∂Î*` iff
`c = 2 + a - b` and `(a, b) ∈ Δ`; there `p_1(x) = (x² - x + 1) q_4(x)` with
`q_4(e^{iθ}) = e^{2iθ} Q_2(cos θ)`, and `Disc_u(Q_2) = 4[(a - 1)² + 4(2 - b)]`. -/
theorem thm_II_3_c_param :
    (∀ a b c : ℝ, poly6 a b c ∈ certCone 6 1 ∩ IstarBdry 6 ↔ c = 2 + a - b ∧ (a, b) ∈ triangle6) ∧
    ∀ a b : ℝ, (a, b) ∈ triangle6 →
      (∃ q4 : ℝ[X], pencil 6 (poly6 a b (2 + a - b)) 1 = (X ^ 2 - X + 1) * q4 ∧
        ∀ θ : ℝ, aeval (Complex.exp ((θ : ℂ) * Complex.I)) q4 =
          Complex.exp (2 * (θ : ℂ) * Complex.I) *
            (((4 * Real.cos θ ^ 2 + 2 * (a + 1) * Real.cos θ + (a + b - 2)) : ℝ) : ℂ)) ∧
      discrim 4 (2 * (a + 1)) (a + b - 2) = 4 * ((a - 1) ^ 2 + 4 * (2 - b)) := by
  have hbdry_eq := (thm_II_1 6 (by omega)).2.2.2.1
  constructor
  · intro a b c
    have hv := interlaceFun_poly6_vals a b c
    rw [Set.mem_inter_iff, hbdry_eq]
    simp only [certCone, Set.mem_ofPred_eq, triangle6]
    constructor
    · rintro ⟨⟨_, hI1⟩, ⟨_, hil1⟩⟩
      have hI1_one : (-a + b + c) / 2 = 1 := by rw [← hv.2.1, hI1, hil1]
      have hle := (il_poly6_le_iff a b c 1).mp (le_of_eq hil1)
      exact ⟨by linarith, by linarith, by linarith, by linarith⟩
    · rintro ⟨hc, h1, h2, h3⟩
      have hI1_one : interlaceFun 6 1 (poly6 a b c) = 1 := by rw [hv.2.1]; linarith
      have hil_le : il 6 (poly6 a b c) ≤ 1 :=
        (il_poly6_le_iff a b c 1).mpr ⟨by linarith, by linarith, by linarith, by linarith⟩
      have hil_ge : 1 ≤ il 6 (poly6 a b c) := by
        rw [← hI1_one]; exact Finset.le_sup' (fun k => interlaceFun 6 k (poly6 a b c)) (Finset.mem_range.mpr (by omega))
      have hil1 : il 6 (poly6 a b c) = 1 := le_antisymm hil_le hil_ge
      exact ⟨⟨poly6_mem_Tspace a b c, by rw [hI1_one, hil1]⟩, ⟨poly6_mem_Tspace a b c, hil1⟩⟩
  · intro a b _
    constructor
    · set q4 : ℝ[X] := X ^ 4 + C (a + 1) * X ^ 3 + C (a + b) * X ^ 2 + C (a + 1) * X + 1
      refine ⟨q4, ?_, ?_⟩
      · unfold pencil poly6
        dsimp only [q4]
        simp only [map_one, one_mul, map_add, map_sub, map_ofNat]
        ring
      · intro θ
        set Q2 : ℝ[X] := C 4 * X ^ 2 + C (2 * (a + 1)) * X + C (a + b - 2)
        have hQ2_deg : Q2.natDegree ≤ 2 := by
          dsimp only [Q2]
          have h1 : (C 4 * X ^ 2 : ℝ[X]).natDegree ≤ 2 := le_trans (natDegree_C_mul_le _ _) (by simp)
          have h2 : (C (2 * (a + 1)) * X : ℝ[X]).natDegree ≤ 2 := le_trans (natDegree_C_mul_le _ _) (by simp)
          have h3 : (C (a + b - 2) : ℝ[X]).natDegree ≤ 2 := by simp
          exact le_trans (natDegree_add_le _ _) (max_le (le_trans (natDegree_add_le _ _) (max_le h1 h2)) h3)
        have hq4_lift : q4 = liftEven 2 Q2 := by
          unfold liftEven
          rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
          have hc0 : Q2.coeff 0 = a + b - 2 := by
            dsimp only [Q2]; rw [coeff_add, coeff_add, coeff_C_mul, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]; norm_num
          have hc1 : Q2.coeff 1 = 2 * (a + 1) := by
            dsimp only [Q2]; rw [coeff_add, coeff_add, coeff_C_mul, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]; norm_num
          have hc2 : Q2.coeff 2 = 4 := by
            dsimp only [Q2]; rw [coeff_add, coeff_add, coeff_C_mul, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]; norm_num
          rw [hc0, hc1, hc2]
          dsimp only [q4]
          have h0 : C ((a + b - 2) / (2 : ℝ) ^ 0) = C (a + b - 2) := by congr 1; ring
          have h1 : C (2 * (a + 1) / (2 : ℝ) ^ 1) = C (a + 1) := by congr 1; ring
          have h2 : C ((4 : ℝ) / (2 : ℝ) ^ 2) = 1 := by
            have : (4 : ℝ) / (2 : ℝ) ^ 2 = 1 := by norm_num
            rw [this, map_one]
          rw [h0, h1, h2]
          simp only [map_add, map_sub, map_ofNat, map_one]
          ring
        rw [hq4_lift, aeval_exp_liftEven hQ2_deg θ]
        have hev : Q2.eval (Real.cos θ) = 4 * Real.cos θ ^ 2 + 2 * (a + 1) * Real.cos θ + (a + b - 2) := by
          dsimp only [Q2]; simp [eval_add, eval_mul, eval_C, eval_pow, eval_X]
        rw [hev]; congr 1; push_cast; ring
    · unfold discrim; ring

/-- Helper: `p ↦ p.comp (-X)` on `T(6)` preserves `exactSet 6` and `IstarBdry 6`, and swaps
`certCone 6 1 ↔ certCone 6 2`. -/
private lemma comp_neg_X_n6 {p : ℝ[X]} (hp : p ∈ Tspace 6) :
    p.comp (-X) ∈ Tspace 6 ∧
    (p.comp (-X)).comp (-X) = p ∧
    interlaceFun 6 0 (p.comp (-X)) = interlaceFun 6 3 p ∧
    interlaceFun 6 1 (p.comp (-X)) = interlaceFun 6 2 p ∧
    interlaceFun 6 2 (p.comp (-X)) = interlaceFun 6 1 p ∧
    interlaceFun 6 3 (p.comp (-X)) = interlaceFun 6 0 p ∧
    il 6 (p.comp (-X)) = il 6 p ∧
    cn 6 (p.comp (-X)) = cn 6 p := by
  have hcomp_T : p.comp (-X) ∈ Tspace 6 := by
    have hcoeff : ∀ j : ℕ, (p.comp (-X)).coeff j = (-1 : ℝ) ^ j * p.coeff j := coeff_comp_neg_X p
    refine ⟨fun j hj => ?_, fun j hj1 hj2 => ?_⟩
    · rw [hcoeff, hp.1 j hj, mul_zero]
    · rw [hcoeff, hcoeff, hp.2 j hj1 hj2]
      have hpow : (-1 : ℝ) ^ (6 - j) = (-1 : ℝ) ^ j := by
        have h1 : (-1 : ℝ) ^ j * (-1 : ℝ) ^ (6 - j) = 1 := by
          rw [← pow_add, show j + (6 - j) = 6 by omega]; norm_num
        have h2 : (-1 : ℝ) ^ j * (-1 : ℝ) ^ j = 1 := by rw [← sq, ← pow_mul, mul_comm, pow_mul]; norm_num
        exact mul_left_cancel₀ (pow_ne_zero j (by norm_num)) (h1.trans h2.symm)
      rw [hpow]
  have hinv : (p.comp (-X)).comp (-X) = p := by
    rw [Polynomial.comp_assoc, Polynomial.neg_comp, Polynomial.X_comp, neg_neg, Polynomial.comp_X]
  have hneg_th : ∀ r : ℕ, -theta 6 ^ r = theta 6 ^ (r + 3) := by
    intro r
    have h3 : theta 6 ^ 3 = -1 := by
      rw [theta_pow_eq]; have : (2 * π * ((3 : ℕ) : ℝ) / ((6 : ℕ) : ℝ)) = π := by push_cast; ring
      rw [this]; exact Complex.exp_pi_mul_I
    rw [pow_add, h3]; ring
  have hI_shift : ∀ r : ℕ, interlaceFun 6 r (p.comp (-X)) = interlaceFun 6 (r + 3) p := by
    intro r
    unfold interlaceFun
    rw [Polynomial.aeval_comp, map_neg, aeval_X, hneg_th r]
  have hI_period : ∀ r : ℕ, interlaceFun 6 (r + 6) p = interlaceFun 6 r p := by
    intro r; unfold interlaceFun
    rw [pow_add, theta_pow_n (by omega : 0 < 6), mul_one]
  have hI_conj : ∀ r ≤ 6, interlaceFun 6 (6 - r) p = interlaceFun 6 r p := by
    intro r hr; unfold interlaceFun
    rw [← theta_pow_conj (by omega : 0 < 6) hr, Polynomial.aeval_conj, Complex.conj_re]
  have hI0 : interlaceFun 6 0 (p.comp (-X)) = interlaceFun 6 3 p := hI_shift 0
  have hI1 : interlaceFun 6 1 (p.comp (-X)) = interlaceFun 6 2 p := by
    rw [hI_shift 1, show (1 : ℕ) + 3 = 6 - 2 by omega, hI_conj 2 (by omega)]
  have hI2 : interlaceFun 6 2 (p.comp (-X)) = interlaceFun 6 1 p := by
    rw [hI_shift 2, show (2 : ℕ) + 3 = 6 - 1 by omega, hI_conj 1 (by omega)]
  have hI3 : interlaceFun 6 3 (p.comp (-X)) = interlaceFun 6 0 p := by
    rw [hI_shift 3, show (3 : ℕ) + 3 = 0 + 6 by omega, hI_period 0]
  have hil_eq : il 6 (p.comp (-X)) = il 6 p := by
    apply le_antisymm
    · unfold il; rw [Finset.sup'_le_iff]; intro r hr
      have hr4 : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by have := Finset.mem_range.mp hr; omega
      rcases hr4 with rfl | rfl | rfl | rfl
      · rw [hI0]; exact Finset.le_sup' (fun k => interlaceFun 6 k p) (Finset.mem_range.mpr (by omega))
      · rw [hI1]; exact Finset.le_sup' (fun k => interlaceFun 6 k p) (Finset.mem_range.mpr (by omega))
      · rw [hI2]; exact Finset.le_sup' (fun k => interlaceFun 6 k p) (Finset.mem_range.mpr (by omega))
      · rw [hI3]; exact Finset.le_sup' (fun k => interlaceFun 6 k p) (Finset.mem_range.mpr (by omega))
    · unfold il; rw [Finset.sup'_le_iff]; intro r hr
      have hr4 : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by have := Finset.mem_range.mp hr; omega
      rcases hr4 with rfl | rfl | rfl | rfl
      · rw [← hI3]; exact Finset.le_sup' (fun k => interlaceFun 6 k (p.comp (-X))) (Finset.mem_range.mpr (by omega))
      · rw [← hI2]; exact Finset.le_sup' (fun k => interlaceFun 6 k (p.comp (-X))) (Finset.mem_range.mpr (by omega))
      · rw [← hI1]; exact Finset.le_sup' (fun k => interlaceFun 6 k (p.comp (-X))) (Finset.mem_range.mpr (by omega))
      · rw [← hI0]; exact Finset.le_sup' (fun k => interlaceFun 6 k (p.comp (-X))) (Finset.mem_range.mpr (by omega))
  have hcr_iff : ∀ α : ℝ, CircleRooted (pencil 6 (p.comp (-X)) α) ↔ CircleRooted (pencil 6 p α) := by
    intro α
    have hpen : pencil 6 (p.comp (-X)) α = (pencil 6 p α).comp (-X) := by
      unfold pencil
      rw [Polynomial.add_comp, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.add_comp,
          Polynomial.pow_comp, Polynomial.X_comp, Polynomial.one_comp]
      have h6 : (-X : ℝ[X]) ^ 6 = X ^ 6 := by rw [neg_pow]; norm_num
      rw [h6]
    rw [hpen]
    constructor <;> intro h z hz
    · have h1 := h (-z) (by rw [Polynomial.aeval_comp, map_neg, aeval_X, neg_neg]; exact hz)
      simpa using h1
    · have h1 := h (-z) (by rw [Polynomial.aeval_comp, map_neg, aeval_X] at hz; exact hz)
      simpa using h1
  have hcn_eq : cn 6 (p.comp (-X)) = cn 6 p := by
    unfold cn; congr 1; ext β; simp only [Set.mem_ofPred_eq, hcr_iff]
  exact ⟨hcomp_T, hinv, hI0, hI1, hI2, hI3, hil_eq, hcn_eq⟩

/-- Theorem II.3(c): `E(6) ∩ C_1 ∩ ∂Î*` is the union of the tripod and the isolated rational
point `(a, b, c) = (1, 2, 1)`, `p(x) = x⁵ + 2x⁴ + x³ + 2x² + x`; `E(6) ∩ C_2 ∩ ∂Î*` is its image
under `p(x) ↦ p(-x)`. -/
theorem thm_II_3_c_set :
    {ab : ℝ × ℝ | poly6 ab.1 ab.2 (2 + ab.1 - ab.2) ∈ exactSet 6 ∩ certCone 6 1 ∩ IstarBdry 6} =
      tripod6 ∪ {((1 : ℝ), (2 : ℝ))} ∧
    ((1 : ℝ), (2 : ℝ)) ∉ closure tripod6 ∧
    poly6 1 2 1 = X ^ 5 + C 2 * X ^ 4 + X ^ 3 + C 2 * X ^ 2 + X ∧
    (fun p : ℝ[X] => p.comp (-X)) '' (exactSet 6 ∩ certCone 6 1 ∩ IstarBdry 6) =
      exactSet 6 ∩ certCone 6 2 ∩ IstarBdry 6 := by
  have hparam := thm_II_3_c_param.1
  have hdecomp := (thm_II_2_b 6 (by omega)).1
  -- Characterize each of the 3 segments in `tripod6` explicitly:
  have hseg1 : ∀ a b : ℝ, (a, b) ∈ segment ℝ ((-2 : ℝ), (2 : ℝ)) ((-1 : ℝ), (-1 : ℝ)) ↔
      (a, b) ∈ triangle6 ∧ 3 * a + b = -4 := by
    intro a b
    rw [segment_eq_image]
    simp only [Set.mem_image, Set.mem_Icc, Prod.smul_mk, smul_eq_mul, Prod.mk_add_mk, Prod.mk.injEq,
      triangle6, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨t, ⟨ht0, ht1⟩, ha, hb⟩
      exact ⟨⟨by linarith, by linarith, by linarith⟩, by linarith⟩
    · rintro ⟨⟨_, h2, h3⟩, h4⟩
      exact ⟨a + 2, ⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  have hseg2 : ∀ a b : ℝ, (a, b) ∈ segment ℝ ((-1 : ℝ), (-1 : ℝ)) ((2 : ℝ), (2 : ℝ)) ↔
      (a, b) ∈ triangle6 ∧ a = b := by
    intro a b
    rw [segment_eq_image]
    simp only [Set.mem_image, Set.mem_Icc, Prod.smul_mk, smul_eq_mul, Prod.mk_add_mk, Prod.mk.injEq,
      triangle6, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨t, ⟨ht0, ht1⟩, ha, hb⟩
      exact ⟨⟨by linarith, by linarith, by linarith⟩, by linarith⟩
    · rintro ⟨⟨h1, h2, _⟩, h4⟩
      exact ⟨(a + 1) / 3, ⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  have hseg3 : ∀ a b : ℝ, (a, b) ∈ segment ℝ ((-1 : ℝ), (2 : ℝ)) ((0 : ℝ), (0 : ℝ)) ↔
      (a, b) ∈ triangle6 ∧ 2 * a + b = 0 := by
    intro a b
    rw [segment_eq_image]
    simp only [Set.mem_image, Set.mem_Icc, Prod.smul_mk, smul_eq_mul, Prod.mk_add_mk, Prod.mk.injEq,
      triangle6, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨t, ⟨ht0, ht1⟩, ha, hb⟩
      exact ⟨⟨by linarith, by linarith, by linarith⟩, by linarith⟩
    · rintro ⟨⟨_, h2, h3⟩, h4⟩
      exact ⟨a + 1, ⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext ⟨a, b⟩
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_union, Set.mem_singleton_iff,
      Prod.mk.injEq, tripod6]
    set p := poly6 a b (2 + a - b)
    have hv := interlaceFun_poly6_vals a b (2 + a - b)
    have hH := hyperplaneH_poly6_iff a b (2 + a - b)
    have hC1_bdry : p ∈ certCone 6 1 ∩ IstarBdry 6 ↔ (a, b) ∈ triangle6 := by
      rw [hparam a b (2 + a - b)]; simp
    rw [hseg1 a b, hseg2 a b, hseg3 a b]
    constructor
    · rintro ⟨⟨hex, hC1⟩, hbdry⟩
      have htri : (a, b) ∈ triangle6 := hC1_bdry.mp ⟨hC1, hbdry⟩
      have hil1 : il 6 p = 1 := by
        rw [(thm_II_1 6 (by omega)).2.2.2.1] at hbdry; exact hbdry.2
      rw [hdecomp] at hex
      rcases hex with (hC0 | hCh) | hR
      · left; left; left
        have hI0 : -a - b - (2 + a - b) / 2 = 1 := by rw [← hv.1, hC0.2, hil1]
        exact ⟨htri, by linarith⟩
      · left; left; right
        have hI3 : a - b + (2 + a - b) / 2 = 1 := by rw [← hv.2.2.2, hCh.2.2, hil1]
        exact ⟨htri, by linarith⟩
      · simp only [Set.mem_iUnion, Finset.mem_Ico] at hR
        rcases hR with ⟨r, ⟨hr1, hr2⟩, hCr, hHr⟩
        have hr_or : r = 1 ∨ r = 2 := by omega
        rcases hr_or with rfl | rfl
        · left; right; exact ⟨htri, hH.1.mp hHr⟩
        · right
          have hI2 : (a + b - (2 + a - b)) / 2 = 1 := by rw [← hv.2.2.1, hCr.2, hil1]
          have hH2 : 2 * a - b = 0 := hH.2.mp hHr
          exact ⟨by linarith, by linarith⟩
    · rintro (((⟨htri, heq⟩ | ⟨htri, heq⟩) | ⟨htri, heq⟩) | ⟨rfl, rfl⟩)
      · obtain ⟨hC1, hbdry⟩ := hC1_bdry.mpr htri
        have hil1 : il 6 p = 1 := by rw [(thm_II_1 6 (by omega)).2.2.2.1] at hbdry; exact hbdry.2
        refine ⟨⟨?_, hC1⟩, hbdry⟩
        rw [hdecomp]; left; left
        exact ⟨poly6_mem_Tspace _ _ _, by rw [hv.1, hil1]; linarith⟩
      · obtain ⟨hC1, hbdry⟩ := hC1_bdry.mpr htri
        have hil1 : il 6 p = 1 := by rw [(thm_II_1 6 (by omega)).2.2.2.1] at hbdry; exact hbdry.2
        refine ⟨⟨?_, hC1⟩, hbdry⟩
        rw [hdecomp]; left; right
        exact ⟨⟨3, rfl⟩, poly6_mem_Tspace _ _ _, by rw [hv.2.2.2, hil1]; linarith⟩
      · obtain ⟨hC1, hbdry⟩ := hC1_bdry.mpr htri
        refine ⟨⟨?_, hC1⟩, hbdry⟩
        rw [hdecomp]; right
        exact Set.mem_iUnion.mpr ⟨1, Set.mem_iUnion.mpr
          ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, hC1, hH.1.mpr heq⟩⟩
      · have htri : ((1 : ℝ), (2 : ℝ)) ∈ triangle6 := by unfold triangle6; norm_num
        obtain ⟨hC1, hbdry⟩ := hC1_bdry.mpr htri
        have hil1 : il 6 p = 1 := by rw [(thm_II_1 6 (by omega)).2.2.2.1] at hbdry; exact hbdry.2
        refine ⟨⟨?_, hC1⟩, hbdry⟩
        rw [hdecomp]; right
        refine Set.mem_iUnion.mpr ⟨2, Set.mem_iUnion.mpr
          ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, ?_, hH.2.mpr (by norm_num)⟩⟩
        exact ⟨poly6_mem_Tspace _ _ _, by rw [hv.2.2.1, hil1]; norm_num⟩
  · have hseg_cl : ∀ a b : ℝ × ℝ, IsClosed (segment ℝ a b) := fun a b => by
      rw [segment_eq_image]
      exact (isCompact_Icc.image (by fun_prop)).isClosed
    have hcl : IsClosed tripod6 := by
      unfold tripod6
      exact ((hseg_cl _ _).union (hseg_cl _ _)).union (hseg_cl _ _)
    rw [hcl.closure_eq]
    unfold tripod6
    simp only [Set.mem_union, hseg1, hseg2, hseg3]
    rintro ((⟨_, h⟩ | ⟨_, h⟩) | ⟨_, h⟩) <;> linarith
  · unfold poly6; simp only [map_one]; ring
  · ext q
    simp only [Set.mem_image, Set.mem_inter_iff]
    constructor
    · rintro ⟨p, ⟨⟨hex, hC1⟩, hbdry⟩, rfl⟩
      have hc := comp_neg_X_n6 hex.1
      rw [(thm_II_1 6 (by omega)).2.2.2.1] at hbdry ⊢
      refine ⟨⟨⟨hc.1, by rw [hc.2.2.2.2.2.2.2, hc.2.2.2.2.2.2.1, hex.2]⟩,
               ⟨hc.1, by rw [hc.2.2.2.2.1, hc.2.2.2.2.2.2.1, hC1.2]⟩⟩,
              ⟨hc.1, by rw [hc.2.2.2.2.2.2.1, hbdry.2]⟩⟩
    · rintro ⟨⟨hex, hC2⟩, hbdry⟩
      have hc := comp_neg_X_n6 hex.1
      rw [(thm_II_1 6 (by omega)).2.2.2.1] at hbdry ⊢
      refine ⟨q.comp (-X), ⟨⟨⟨hc.1, by rw [hc.2.2.2.2.2.2.2, hc.2.2.2.2.2.2.1, hex.2]⟩,
                             ⟨hc.1, by rw [hc.2.2.2.1, hc.2.2.2.2.2.2.1, hC2.2]⟩⟩,
                            ⟨hc.1, by rw [hc.2.2.2.2.2.2.1, hbdry.2]⟩⟩, hc.2.1⟩

end MandelRobinsBoundingErrorAndExactness
