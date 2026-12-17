/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import MandelRobinsBoundingErrorAndExactness.Main

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-! Hypothesis-satisfiability witnesses for every bounded-binder theorem in `Challenge.lean`
(including Theorem III.1(c) witnessed at `n = 4, k = 1, r = 1`), plus affirmative and negative
(planted-mutant) definition tests covering all 68 definitions in `Challenge.lean`. -/

@[expose] public section

namespace MandelRobinsBoundingErrorAndExactness

open Polynomial Real Filter Topology

/-! ## Core `n = 2` and `n = 4` computations for definition sanity -/

theorem zero_mem_Tspace (n : ℕ) : (0 : ℝ[X]) ∈ Tspace n := by
  refine ⟨fun _ _ => by simp, fun _ _ _ => by simp⟩

theorem X_mem_Tspace_two : (X : ℝ[X]) ∈ Tspace 2 := by
  refine ⟨fun j hj => ?_, fun j hj1 hj2 => ?_⟩
  · rcases hj with rfl | hj
    · simp
    · rw [coeff_X]; simp [show 1 ≠ j by omega]
  · have : j = 1 := by omega
    subst this; simp

theorem X2_add_X_mem_Tspace_three : (X ^ 2 + X : ℝ[X]) ∈ Tspace 3 := by
  refine ⟨fun j hj => ?_, fun j hj1 hj2 => ?_⟩
  · rcases hj with rfl | hj
    · simp
    · simp [coeff_X_pow, coeff_X, show j ≠ 2 by omega, show 1 ≠ j by omega]
  · interval_cases j <;> simp [coeff_X_pow, coeff_X]

theorem not_mem_Tspace_nonpalindromic : (X ^ 2 + C 2 * X : ℝ[X]) ∉ Tspace 3 := by
  intro h
  have h1 := h.2 1 (by omega) (by omega)
  simp [coeff_X_pow] at h1

theorem not_mem_Tspace_nontrim : (1 : ℝ[X]) ∉ Tspace 2 := by
  intro h
  have h0 := h.1 0 (Or.inl rfl)
  simp at h0

theorem Tspace_two_eq_C_mul_X (p : ℝ[X]) (hp : p ∈ Tspace 2) :
    p = C (p.coeff 1) * X := by
  ext j
  by_cases hj : j = 1
  · subst hj; simp
  · have h0 : j = 0 ∨ 2 ≤ j := by omega
    rw [hp.1 j h0]
    cases j with
    | zero => simp
    | succ k => simp [coeff_C, show k ≠ 0 by omega]

theorem darga_X_eq_two : darga (X : ℝ[X]) = 2 := by
  simp [darga]

theorem darga_X2_add_X_ne_four : darga (X ^ 2 + X : ℝ[X]) ≠ 4 := by
  have h1 : (X ^ 2 + X : ℝ[X]).natDegree = 2 := by
    compute_degree!
  have h2 : (X ^ 2 + X : ℝ[X]).natTrailingDegree = 1 := by
    have hcoeff0 : (X ^ 2 + X : ℝ[X]).coeff 0 = 0 := by simp
    have hcoeff1 : (X ^ 2 + X : ℝ[X]).coeff 1 ≠ 0 := by simp
    have hle : (X ^ 2 + X : ℝ[X]).natTrailingDegree ≤ 1 :=
      natTrailingDegree_le_of_ne_zero hcoeff1
    have hne : (X ^ 2 + X : ℝ[X]).natTrailingDegree ≠ 0 := by
      intro h0
      have hnz : (X ^ 2 + X : ℝ[X]) ≠ 0 := by
        intro hz; rw [hz] at hcoeff1; simp at hcoeff1
      have := coeff_natTrailingDegree_eq_zero.not.mpr hnz
      rw [h0] at this
      exact this hcoeff0
    omega
  rw [darga, h1, h2]
  decide

theorem sigmaBasis_four_two : sigmaBasis 4 2 = C 2 * X ^ 2 := by
  simp only [sigmaBasis, Nat.reduceSub, map_ofNat]
  ring

theorem sigmaBasis_four_one_ne : sigmaBasis 4 1 ≠ C 2 * X ^ 2 := by
  intro h
  have h1 := congr_arg (fun q : ℝ[X] => q.coeff 1) h
  simp [sigmaBasis, coeff_X_pow] at h1

theorem ofCoeffs_two_apply (c : Fin 1 → ℝ) :
    ofCoeffs 2 c = C (2 * c 0) * X := by
  simp only [ofCoeffs, sigmaBasis, Nat.reduceDiv, Fin.sum_univ_one, Fin.val_zero, zero_add,
    Nat.reduceSub, pow_one, map_mul, map_ofNat]
  ring

theorem ofCoeffs_two_one : ofCoeffs 2 (fun _ => 1) = C 2 * X := by
  rw [ofCoeffs_two_apply]; norm_num

theorem ofCoeffs_two_one_ne_X : ofCoeffs 2 (fun _ => 1) ≠ X := by
  rw [ofCoeffs_two_one]
  intro h
  have h1 := congr_arg (fun q : ℝ[X] => q.coeff 1) h
  simp at h1

theorem pencil_two_X_one : pencil 2 X 1 = X ^ 2 + X + 1 := by
  simp [pencil]; ring

theorem pencil_two_X_one_ne : pencil 2 X 1 ≠ X ^ 2 + 1 := by
  rw [pencil_two_X_one]
  intro h
  have h1 := congr_arg (fun q : ℝ[X] => q.coeff 1) h
  simp [coeff_X_pow] at h1

theorem theta_two_eq : theta 2 = -1 := by
  simp only [theta, Nat.cast_ofNat]
  have h : 2 * (π : ℂ) * Complex.I / 2 = (π : ℂ) * Complex.I := by ring
  rw [h, Complex.exp_pi_mul_I]

theorem theta_two_ne_one : theta 2 ≠ 1 := by
  rw [theta_two_eq]; norm_num

theorem theta_four_eq : theta 4 = Complex.I := by
  simp only [theta, Nat.cast_ofNat]
  have h : 2 * (π : ℂ) * Complex.I / 4 = ((π / 2 : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [h, Complex.exp_mul_I]
  simp

theorem neg_one_mem_unityRoots_two : (-1 : ℂ) ∈ unityRoots 2 :=
  ⟨1, by decide, by rw [pow_one, theta_two_eq]⟩

theorem zero_notMem_unityRoots_two : (0 : ℂ) ∉ unityRoots 2 := by
  rintro ⟨r, -, hr⟩
  have : theta 2 ^ r ≠ 0 := pow_ne_zero r (by rw [theta_two_eq]; norm_num)
  exact this hr.symm

theorem one_mem_upperRoots_two : (1 : ℂ) ∈ upperRoots 2 :=
  ⟨0, by decide, by simp⟩

theorem neg_I_notMem_upperRoots_four : (-Complex.I) ∉ upperRoots 4 := by
  rintro ⟨r, hr, h⟩
  have hr' : r ≤ 2 := hr
  interval_cases r
  · simp at h
    have := congr_arg Complex.im h
    norm_num at this
  · rw [pow_one, theta_four_eq] at h
    have := congr_arg Complex.im h
    norm_num at this
  · rw [theta_four_eq, Complex.I_sq] at h
    have := congr_arg Complex.im h
    norm_num at this

theorem cosNode_two_zero : cosNode 2 0 = 1 := by
  simp [cosNode]

theorem cosNode_two_one : cosNode 2 1 = -1 := by
  simp only [cosNode, Nat.cast_one, Nat.cast_ofNat]
  have h : 2 * π * 1 / 2 = π := by ring
  rw [h, Real.cos_pi]

theorem cosNode_four_one_ne_one : cosNode 4 1 ≠ 1 := by
  simp only [cosNode, Nat.cast_one, Nat.cast_ofNat]
  have h : 2 * π * 1 / 4 = π / 2 := by ring
  rw [h, Real.cos_pi_div_two]
  norm_num

theorem circleRooted_X2_add_one : CircleRooted (X ^ 2 + 1) := by
  intro z hz
  simp only [map_add, map_pow, aeval_X, map_one] at hz
  have hz2 : z ^ 2 = -1 := eq_neg_of_add_eq_zero_left hz
  have hn : ‖z‖ ^ 2 = 1 := by
    rw [← norm_pow, hz2, norm_neg, norm_one]
  nlinarith [norm_nonneg z]

theorem not_circleRooted_X_sub_two : ¬ CircleRooted (X - C 2) := by
  intro h
  have hz : aeval (2 : ℂ) (X - C 2 : ℝ[X]) = 0 := by simp
  have h1 := h 2 hz
  norm_num at h1

theorem not_circleRooted_zero : ¬ CircleRooted (0 : ℝ[X]) := by
  intro h
  have h1 := h 0 (by simp)
  norm_num at h1

theorem interlaceFun_two_zero_X : interlaceFun 2 0 X = -(1 / 2) := by
  simp [interlaceFun]

theorem interlaceFun_two_one_X : interlaceFun 2 1 X = 1 / 2 := by
  simp [interlaceFun, theta_two_eq]

theorem interlaceFun_two_zero_X_ne : interlaceFun 2 0 X ≠ 1 / 2 := by
  rw [interlaceFun_two_zero_X]; norm_num

theorem interlaceFun_two_C_mul_X (c : ℝ) :
    interlaceFun 2 0 (C c * X) = -(c / 2) ∧ interlaceFun 2 1 (C c * X) = c / 2 := by
  constructor <;> simp [interlaceFun, theta_two_eq] <;> ring

theorem il_two_C_mul_X (c : ℝ) : il 2 (C c * X) = |c| / 2 := by
  unfold il
  refine le_antisymm ?_ ?_
  · refine Finset.sup'_le _ _ fun r hr => ?_
    have hr' : r < 2 := Finset.mem_range.mp hr
    interval_cases r
    · rw [(interlaceFun_two_C_mul_X c).1]; linarith [neg_le_abs c]
    · rw [(interlaceFun_two_C_mul_X c).2]; linarith [le_abs_self c]
  · rcases le_total 0 c with hc | hc
    · rw [abs_of_nonneg hc]
      exact le_trans (by rw [(interlaceFun_two_C_mul_X c).2])
        (Finset.le_sup' (fun r => interlaceFun 2 r (C c * X))
          (by decide : 1 ∈ Finset.range (2 / 2 + 1)))
    · rw [abs_of_nonpos hc]
      exact le_trans (by rw [(interlaceFun_two_C_mul_X c).1]; linarith)
        (Finset.le_sup' (fun r => interlaceFun 2 r (C c * X))
          (by decide : 0 ∈ Finset.range (2 / 2 + 1)))

theorem il_two_X : il 2 X = 1 / 2 := by
  have h := il_two_C_mul_X 1
  simpa [one_div] using h

theorem il_two_X_ne_zero : il 2 X ≠ 0 := by
  rw [il_two_X]; norm_num

theorem I_mem_sector_two_zero : Complex.I ∈ sector 2 0 := by
  refine ⟨1, one_pos, π / 2, ⟨by linarith [Real.pi_pos], ?_⟩, ?_⟩
  · have : 2 * π * ((0 : ℕ) + 1) / (2 : ℕ) = π := by push_cast; ring
    rw [this]; linarith [Real.pi_pos]
  · simp [Complex.exp_mul_I]

theorem one_notMem_sector_two_zero : (1 : ℂ) ∉ sector 2 0 := by
  rintro ⟨t, ht, φ, ⟨hφ0, hφ1⟩, h1⟩
  have hφ0' : 0 < φ := by simpa using hφ0
  have hφ1' : φ < π := by
    have : 2 * π * ((0 : ℕ) + 1) / (2 : ℕ) = π := by push_cast; ring
    linarith
  have him := congr_arg Complex.im h1
  simp [Complex.exp_mul_I, Complex.sin_ofReal_re] at him
  have hsin : 0 < Real.sin φ := Real.sin_pos_of_pos_of_lt_pi hφ0' hφ1'
  rcases him with rfl | h0 <;> linarith

theorem neg_I_mem_sector_two_one : (-Complex.I) ∈ sector 2 1 := by
  refine ⟨1, one_pos, 3 * π / 2, ⟨?_, ?_⟩, ?_⟩
  · have : 2 * π * (1 : ℕ) / (2 : ℕ) = π := by push_cast; ring
    rw [this]; linarith [Real.pi_pos]
  · have : 2 * π * ((1 : ℕ) + 1) / (2 : ℕ) = 2 * π := by push_cast; ring
    rw [this]; linarith [Real.pi_pos]
  · have h3 : ((3 * π / 2 : ℝ) : ℂ) * Complex.I =
        (π : ℂ) * Complex.I + ((π / 2 : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [h3, Complex.exp_add, Complex.exp_pi_mul_I, Complex.exp_mul_I]
    simp

theorem strictlyAngleInterlaces_two_X2_add_one : StrictlyAngleInterlaces 2 (X ^ 2 + 1) := by
  classical
  have hne : (X ^ 2 + 1 : ℝ[X]) ≠ 0 := by
    intro h
    have := congr_arg (fun q : ℝ[X] => q.coeff 0) h
    simp at this
  refine ⟨hne, fun r hr => ?_⟩
  have hmap : ((X ^ 2 + 1 : ℝ[X]).map (algebraMap ℝ ℂ)) =
      (X - C Complex.I) * (X - C (-Complex.I)) := by
    simp only [Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_one]
    have hI : (C Complex.I : ℂ[X]) * C Complex.I = -1 := by
      rw [← map_mul, Complex.I_mul_I, map_neg, map_one]
    rw [map_neg]
    calc (X ^ 2 + 1 : ℂ[X]) = X ^ 2 - C Complex.I * C Complex.I := by rw [hI]; ring
      _ = (X - C Complex.I) * (X - -C Complex.I) := by ring
  have hroots : ((X ^ 2 + 1 : ℝ[X]).map (algebraMap ℝ ℂ)).roots =
      {Complex.I, -Complex.I} := by
    rw [hmap, Polynomial.roots_mul]
    · rw [Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C]; rfl
    · exact mul_ne_zero (Polynomial.X_sub_C_ne_zero _) (Polynomial.X_sub_C_ne_zero _)
  rw [hroots]
  have hInot1 : Complex.I ∉ sector 2 1 := by
    rintro ⟨t, ht, φ, ⟨hφ0, hφ1⟩, hI⟩
    have hφ0' : π < φ := by
      have : 2 * π * (1 : ℕ) / (2 : ℕ) = π := by push_cast; ring
      linarith
    have hφ1' : φ < 2 * π := by
      have : 2 * π * ((1 : ℕ) + 1) / (2 : ℕ) = 2 * π := by push_cast; ring
      linarith
    have him := congr_arg Complex.im hI
    simp [Complex.exp_mul_I, Complex.sin_ofReal_re] at him
    have hsin : Real.sin φ < 0 := by
      have h1 : Real.sin (φ - π) > 0 :=
        Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
      rw [Real.sin_sub_pi] at h1
      linarith
    nlinarith
  have hnegInot0 : (-Complex.I) ∉ sector 2 0 := by
    rintro ⟨t, ht, φ, ⟨hφ0, hφ1⟩, hI⟩
    have hφ0' : 0 < φ := by simpa using hφ0
    have hφ1' : φ < π := by
      have : 2 * π * ((0 : ℕ) + 1) / (2 : ℕ) = π := by push_cast; ring
      linarith
    have him := congr_arg Complex.im hI
    simp [Complex.exp_mul_I, Complex.sin_ofReal_re] at him
    have hsin : 0 < Real.sin φ := Real.sin_pos_of_pos_of_lt_pi hφ0' hφ1'
    nlinarith
  interval_cases r
  · rw [Multiset.insert_eq_cons, Multiset.countP_cons_of_pos _ I_mem_sector_two_zero,
      show ({-Complex.I} : Multiset ℂ) = (-Complex.I) ::ₘ 0 from rfl,
      Multiset.countP_cons_of_neg _ hnegInot0, Multiset.countP_zero]
  · rw [Multiset.insert_eq_cons, Multiset.countP_cons_of_neg _ hInot1,
      show ({-Complex.I} : Multiset ℂ) = (-Complex.I) ::ₘ 0 from rfl,
      Multiset.countP_cons_of_pos _ neg_I_mem_sector_two_one, Multiset.countP_zero]

theorem not_strictlyAngleInterlaces_two_X2_sub_one :
    ¬ StrictlyAngleInterlaces 2 (X ^ 2 - 1) := by
  classical
  intro h
  have h0 := h.2 0 (by decide)
  have hmap : ((X ^ 2 - 1 : ℝ[X]).map (algebraMap ℝ ℂ)) =
      (X - C 1) * (X - C (-1)) := by
    simp [Polynomial.map_sub, Polynomial.map_pow]; ring
  have hroots : ((X ^ 2 - 1 : ℝ[X]).map (algebraMap ℝ ℂ)).roots = {1, -1} := by
    rw [hmap, Polynomial.roots_mul]
    · rw [Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C]; rfl
    · exact mul_ne_zero (Polynomial.X_sub_C_ne_zero _) (Polynomial.X_sub_C_ne_zero _)
  have hneg1not0 : (-1 : ℂ) ∉ sector 2 0 := by
    rintro ⟨t, ht, φ, ⟨hφ0, hφ1⟩, h1⟩
    have hφ0' : 0 < φ := by simpa using hφ0
    have hφ1' : φ < π := by
      have : 2 * π * ((0 : ℕ) + 1) / (2 : ℕ) = π := by push_cast; ring
      linarith
    have him := congr_arg Complex.im h1
    simp [Complex.exp_mul_I, Complex.sin_ofReal_re] at him
    have hsin : 0 < Real.sin φ := Real.sin_pos_of_pos_of_lt_pi hφ0' hφ1'
    rcases him with rfl | h0 <;> linarith
  rw [hroots, Multiset.insert_eq_cons, Multiset.countP_cons_of_neg _ one_notMem_sector_two_zero,
    show ({-1} : Multiset ℂ) = (-1 : ℂ) ::ₘ 0 from rfl,
    Multiset.countP_cons_of_neg _ hneg1not0, Multiset.countP_zero] at h0
  norm_num at h0

theorem isInterlaceCert_two_X_neg_one : IsInterlaceCert 2 X (-1) := by
  refine ⟨neg_one_mem_unityRoots_two, ?_⟩
  rw [il_two_X]
  simp

theorem not_isInterlaceCert_two_X_one : ¬ IsInterlaceCert 2 X 1 := by
  intro h
  have h2 := h.2
  rw [il_two_X] at h2
  simp at h2
  have := congr_arg Complex.re h2
  norm_num at this

theorem circleRooted_pencil_two_C_mul_X_iff (c α : ℝ) (hα : 0 < α) :
    CircleRooted (pencil 2 (C c * X) α) ↔ |c| / 2 ≤ α := by
  constructor
  · intro hcr
    by_contra hlt
    push Not at hlt
    have hdisc : 0 < c ^ 2 - 4 * α ^ 2 := by
      have h1 : |c| > 2 * α := by linarith
      have h2 : |c| ^ 2 > (2 * α) ^ 2 := by nlinarith [abs_nonneg c]
      rw [sq_abs] at h2
      linarith
    set d : ℝ := Real.sqrt (c ^ 2 - 4 * α ^ 2)
    have hd_pos : 0 < d := Real.sqrt_pos.mpr hdisc
    have hd_sq : d ^ 2 = c ^ 2 - 4 * α ^ 2 := Real.sq_sqrt hdisc.le
    set r : ℝ := if 0 ≤ c then (-c - d) / (2 * α) else (-c + d) / (2 * α)
    have hr_root : aeval (r : ℂ) (pencil 2 (C c * X) α) = 0 := by
      have hreal : α * r ^ 2 + c * r + α = 0 := by
        dsimp only [r]
        split_ifs <;> field_simp <;> nlinarith [hd_sq]
      simp only [pencil, map_add, map_mul, map_pow, aeval_C, aeval_X, map_one,
        Complex.coe_algebraMap]
      exact_mod_cast (show α * (r ^ 2 + 1) + c * r = 0 by linarith)
    have hr_norm : ‖(r : ℂ)‖ = 1 := hcr (r : ℂ) hr_root
    rw [Complex.norm_real, Real.norm_eq_abs] at hr_norm
    have hr_gt : 1 < |r| := by
      dsimp only [r]
      split_ifs with hc
      · rw [abs_of_neg (div_neg_of_neg_of_pos (by linarith) (by linarith))]
        rw [show -((-c - d) / (2 * α)) = (c + d) / (2 * α) by ring]
        rw [lt_div_iff₀ (by linarith)]
        have : 2 * α < c := by rw [abs_of_nonneg hc] at hlt; linarith
        linarith
      · push Not at hc
        rw [abs_of_pos (div_pos (by linarith) (by linarith))]
        rw [lt_div_iff₀ (by linarith)]
        have : 2 * α < -c := by rw [abs_of_neg hc] at hlt; linarith
        linarith
    linarith
  · intro hle z hz
    simp only [pencil, map_add, map_mul, map_pow, aeval_C, aeval_X, map_one,
      Complex.coe_algebraMap] at hz
    have hαc : (α : ℂ) ≠ 0 := by exact_mod_cast hα.ne'
    have hz_ne : z ≠ 0 := by
      intro h0; subst h0; simp at hz; exact hα.ne' hz
    have hquad : z ^ 2 + ((c / α : ℝ) : ℂ) * z + 1 = 0 := by
      have : (α : ℂ) * (z ^ 2 + ((c / α : ℝ) : ℂ) * z + 1) = 0 := by
        push_cast; field_simp; linear_combination hz
      exact (mul_eq_zero.mp this).resolve_left hαc
    have hsum : z + z⁻¹ = -((c / α : ℝ) : ℂ) := by
      have := congr_arg (· * z⁻¹) hquad
      simp only [zero_mul] at this
      have h1 : (z ^ 2 + ((c / α : ℝ) : ℂ) * z + 1) * z⁻¹ =
          z + ((c / α : ℝ) : ℂ) + z⁻¹ := by
        field_simp
      rw [h1] at this
      linear_combination this
    have him : (z + z⁻¹).im = 0 := by rw [hsum]; simp
    have hre : |(z + z⁻¹).re| ≤ 2 := by
      rw [hsum, Complex.neg_re, Complex.ofReal_re, abs_neg, abs_div, abs_of_pos hα]
      rw [div_le_iff₀ hα]
      linarith
    have hinv_im : z⁻¹.im = -z.im / Complex.normSq z := by
      simp [Complex.inv_im]
    have hns : Complex.normSq z = ‖z‖ ^ 2 := by rw [Complex.normSq_eq_norm_sq]
    have hns_pos : 0 < Complex.normSq z := Complex.normSq_pos.mpr hz_ne
    by_cases hzim : z.im = 0
    · have hreal : z = (z.re : ℂ) := Complex.ext rfl (by simp [hzim])
      have hre_eq : z.re + (z.re)⁻¹ = -(c / α) := by
        have := congr_arg Complex.re hsum
        rw [hreal] at this
        simpa using this
      have hre_ne : z.re ≠ 0 := by
        intro h0; apply hz_ne; rw [hreal, h0]; simp
      have hsq_le : (z.re + (z.re)⁻¹) ^ 2 ≤ 4 := by
        have h1 : |z.re + (z.re)⁻¹| ≤ 2 := by
          rw [hre_eq, abs_neg, abs_div, abs_of_pos hα, div_le_iff₀ hα]; linarith
        nlinarith [sq_abs (z.re + (z.re)⁻¹), abs_nonneg (z.re + (z.re)⁻¹)]
      have hsq_ge : 4 ≤ (z.re + (z.re)⁻¹) ^ 2 := by
        have : (z.re - (z.re)⁻¹) ^ 2 ≥ 0 := sq_nonneg _
        have hid : (z.re + (z.re)⁻¹) ^ 2 - (z.re - (z.re)⁻¹) ^ 2 = 4 := by
          field_simp; ring
        linarith
      have hdiff0 : (z.re - (z.re)⁻¹) ^ 2 = 0 := by
        have hid : (z.re + (z.re)⁻¹) ^ 2 - (z.re - (z.re)⁻¹) ^ 2 = 4 := by
          field_simp; ring
        linarith
      have hreq : z.re = (z.re)⁻¹ := sub_eq_zero.mp (sq_eq_zero_iff.mp hdiff0)
      have hre2 : z.re ^ 2 = 1 := by
        have := congr_arg (· * z.re) hreq
        field_simp at this
        linarith
      rw [hreal, Complex.norm_real, Real.norm_eq_abs]
      nlinarith [sq_abs z.re, abs_nonneg z.re]
    · simp only [Complex.add_im, hinv_im] at him
      have hmul : z.im * (1 - (Complex.normSq z)⁻¹) = 0 := by
        field_simp at him ⊢; linarith
      have h1 : 1 - (Complex.normSq z)⁻¹ = 0 := (mul_eq_zero.mp hmul).resolve_left hzim
      have hns1 : Complex.normSq z = 1 := by
        have : (Complex.normSq z)⁻¹ = 1 := by linarith
        exact inv_eq_one.mp this
      rw [hns] at hns1
      nlinarith [norm_nonneg z]

theorem cn_two_C_mul_X (c : ℝ) (hc : c ≠ 0) : cn 2 (C c * X) = |c| / 2 := by
  have hpos : 0 < |c| / 2 := div_pos (abs_pos.mpr hc) two_pos
  have hset : {β : ℝ | 0 < β ∧ ∀ α : ℝ, β ≤ α → CircleRooted (pencil 2 (C c * X) α)} =
      Set.Ici (|c| / 2) := by
    ext β
    simp only [Set.mem_ofPred_eq, Set.mem_Ici]
    constructor
    · rintro ⟨hβ, hall⟩
      exact (circleRooted_pencil_two_C_mul_X_iff c β hβ).mp (hall β le_rfl)
    · intro hβ
      exact ⟨lt_of_lt_of_le hpos hβ, fun α hα =>
        (circleRooted_pencil_two_C_mul_X_iff c α (lt_of_lt_of_le (lt_of_lt_of_le hpos hβ) hα)).mpr
          (le_trans hβ hα)⟩
  rw [cn, hset, csInf_Ici]

theorem cn_two_X : cn 2 X = 1 / 2 := by
  have h := cn_two_C_mul_X 1 one_ne_zero
  simpa [one_div] using h

theorem cn_two_X_ne_one : cn 2 X ≠ 1 := by
  rw [cn_two_X]; norm_num

theorem be_two_X : be 2 X = 0 := by
  rw [be, il_two_X, cn_two_X]; norm_num

theorem be_two_X_ne_one : be 2 X ≠ 1 := by
  rw [be_two_X]; norm_num

theorem beSet_two_eq : beSet 2 = {0} := by
  ext b
  simp only [beSet, Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨p, hp, hp0, rfl⟩
    have hpeq := Tspace_two_eq_C_mul_X p hp
    have hc : p.coeff 1 ≠ 0 := by
      intro h0; apply hp0; rw [hpeq, h0]; simp
    rw [hpeq, be, il_two_C_mul_X, cn_two_C_mul_X _ hc]
    have hpos : |p.coeff 1| / 2 ≠ 0 := (div_pos (abs_pos.mpr hc) two_pos).ne'
    rw [div_self hpos, sub_self]
  · rintro rfl
    exact ⟨X, X_mem_Tspace_two, Polynomial.X_ne_zero, be_two_X⟩

theorem zero_mem_beSet_two : (0 : ℝ) ∈ beSet 2 := by
  rw [beSet_two_eq]; rfl

theorem one_notMem_beSet_two : (1 : ℝ) ∉ beSet 2 := by
  rw [beSet_two_eq]; norm_num

theorem BE_two_eq_zero : BE 2 = 0 := by
  rw [BE, beSet_two_eq, csSup_singleton]

/-- Planted mutant: `BE(2) ≠ 1`. -/
theorem BE_two_ne_one : BE 2 ≠ 1 := by
  rw [BE_two_eq_zero]; norm_num

/-- Boundary case: `X = tgcd 2 1` IS exact at `n = 2`. -/
theorem X_mem_exactSet_two : (X : ℝ[X]) ∈ exactSet 2 :=
  ⟨X_mem_Tspace_two, by rw [cn_two_X, il_two_X]⟩

theorem one_notMem_exactSet_two : (1 : ℝ[X]) ∉ exactSet 2 :=
  fun h => not_mem_Tspace_nontrim h.1

theorem one_mem_circleSet_two_X : (1 : ℝ) ∈ circleSet 2 X := by
  have h := (circleRooted_pencil_two_C_mul_X_iff 1 1 one_pos).mpr (by norm_num)
  simpa [circleSet] using h

theorem zero_notMem_circleSet_two_X : (0 : ℝ) ∉ circleSet 2 X := by
  intro h
  have h0 : aeval (0 : ℂ) (pencil 2 X 0) = 0 := by simp [pencil]
  have hn := h 0 h0
  norm_num at hn

theorem numComponents_empty : numComponents (∅ : Set ℝ) = 0 := by
  simp [numComponents]

theorem numComponents_univ_ne_two : numComponents (Set.univ : Set ℝ) ≠ 2 := by
  have h1 : numComponents (Set.univ : Set ℝ) = 1 := by
    unfold numComponents
    have himg : connectedComponentIn (Set.univ : Set ℝ) '' Set.univ = {Set.univ} := by
      ext s
      simp only [Set.mem_image, Set.mem_univ, true_and, Set.mem_singleton_iff]
      constructor
      · rintro ⟨x, rfl⟩
        rw [connectedComponentIn_univ, PreconnectedSpace.connectedComponent_eq_univ]
      · rintro rfl
        exact ⟨0, by rw [connectedComponentIn_univ, PreconnectedSpace.connectedComponent_eq_univ]⟩
    rw [himg, Set.encard_singleton]
  rw [h1]
  decide

theorem sinePoly_two : sinePoly 2 = X := by
  unfold sinePoly
  have hIoo : Finset.Ioo 0 2 = {1} := by decide
  rw [hIoo, Finset.sum_singleton]
  simp [Real.sin_pi_div_two]

theorem sinePoly_two_ne_zero : sinePoly 2 ≠ 0 := by
  rw [sinePoly_two]; exact Polynomial.X_ne_zero

theorem X_mem_coprimeSet_two : (X : ℝ[X]) ∈ coprimeSet 2 := by
  refine ⟨X_mem_Tspace_two, Polynomial.X_ne_zero, ?_⟩
  simp only [show 2 % 2 = 0 by decide, pow_zero, EuclideanDomain.div_one]
  have hu : IsUnit (gcd (X : ℝ[X]) (X ^ 2 + 1)) := by
    have h1 : (-X) * (X : ℝ[X]) + 1 * (X ^ 2 + 1) = 1 := by ring
    have hd : gcd (X : ℝ[X]) (X ^ 2 + 1) ∣ (-X) * (X : ℝ[X]) + 1 * (X ^ 2 + 1) :=
      dvd_add (dvd_mul_of_dvd_right (gcd_dvd_left (X : ℝ[X]) (X ^ 2 + 1)) (-X))
        (dvd_mul_of_dvd_right (gcd_dvd_right (X : ℝ[X]) (X ^ 2 + 1)) 1)
    rw [h1] at hd
    exact isUnit_of_dvd_one hd
  exact (normalize_gcd (X : ℝ[X]) (X ^ 2 + 1)).symm.trans (normalize_eq_one.mpr hu)

theorem zero_notMem_coprimeSet_two : (0 : ℝ[X]) ∉ coprimeSet 2 :=
  fun h => h.2.1 rfl

theorem isRatPoly_X : IsRatPoly (X : ℝ[X]) := by
  intro j
  by_cases hj : j = 1
  · subst hj; exact ⟨1, by simp⟩
  · exact ⟨0, by simp [coeff_X, Ne.symm hj]⟩

theorem not_isRatPoly_sqrt2_X : ¬ IsRatPoly (C (Real.sqrt 2) * X) := by
  intro h
  rcases h 1 with ⟨q, hq⟩
  simp at hq
  exact irrational_sqrt_two ⟨q, hq.symm⟩

/-! ## Part II definitions: FOIC, hyperplanes, cube, `Φ`, independence complexes -/

theorem X_mem_Istar_two : (X : ℝ[X]) ∈ Istar 2 :=
  ⟨X_mem_Tspace_two, by rw [il_two_X]; norm_num⟩

theorem four_X_notMem_Istar_two : (C 4 * X : ℝ[X]) ∉ Istar 2 := by
  intro h
  have h2 := h.2
  rw [il_two_C_mul_X] at h2
  norm_num at h2

theorem preimage_Istar_two :
    ofCoeffs 2 ⁻¹' Istar 2 = {c : Fin 1 → ℝ | |c 0| ≤ 1} := by
  ext c
  simp only [Set.mem_preimage, Istar, Set.mem_ofPred_eq, ofCoeffs_two_apply, il_two_C_mul_X]
  constructor
  · intro h
    have h2 := h.2
    rw [abs_mul, abs_of_pos two_pos] at h2
    linarith
  · intro hc
    refine ⟨?_, ?_⟩
    · refine ⟨fun j hj => ?_, fun j hj1 hj2 => ?_⟩
      · rcases hj with rfl | hj
        · simp
        · cases j with
          | zero => simp
          | succ k => simp [coeff_C, show k ≠ 0 by omega]
      · have : j = 1 := by omega
        subst this; rfl
    · rw [abs_mul, abs_of_pos two_pos]; linarith

theorem two_X_mem_IstarBdry_two : (C 2 * X : ℝ[X]) ∈ IstarBdry 2 := by
  refine ⟨fun _ => 1, ?_, ofCoeffs_two_one⟩
  rw [preimage_Istar_two]
  have hsub : {c : Fin 1 → ℝ | |c 0| ≤ 1} = (fun c : Fin 1 → ℝ => c 0) ⁻¹' Set.Icc (-1) 1 := by
    ext c; simp [abs_le]
  rw [hsub]
  let hhomeo : (Fin 1 → ℝ) ≃ₜ ℝ := Homeomorph.funUnique (Fin 1) ℝ
  have heq : (fun c : Fin 1 → ℝ => c 0) = ⇑hhomeo := funext fun _ => rfl
  rw [heq, ← hhomeo.preimage_frontier, frontier_Icc (by norm_num : (-1 : ℝ) ≤ 1)]
  simp [hhomeo]

theorem zero_notMem_IstarBdry_two : (0 : ℝ[X]) ∉ IstarBdry 2 := by
  rintro ⟨c, hc, hce⟩
  rw [ofCoeffs_two_apply] at hce
  have hc0 : c 0 = 0 := by
    have := congr_arg (fun q : ℝ[X] => q.coeff 1) hce
    simp at this
    linarith
  rw [preimage_Istar_two] at hc
  have hsub : {c : Fin 1 → ℝ | |c 0| ≤ 1} = (fun c : Fin 1 → ℝ => c 0) ⁻¹' Set.Icc (-1) 1 := by
    ext x; simp [abs_le]
  rw [hsub] at hc
  let hhomeo : (Fin 1 → ℝ) ≃ₜ ℝ := Homeomorph.funUnique (Fin 1) ℝ
  have heq : (fun c : Fin 1 → ℝ => c 0) = ⇑hhomeo := funext fun _ => rfl
  rw [heq, ← hhomeo.preimage_frontier, frontier_Icc (by norm_num : (-1 : ℝ) ≤ 1)] at hc
  simp [hhomeo, hc0] at hc

theorem X_mem_certCone_two_one : (X : ℝ[X]) ∈ certCone 2 1 :=
  ⟨X_mem_Tspace_two, by rw [interlaceFun_two_one_X, il_two_X]⟩

theorem X_notMem_certCone_two_zero : (X : ℝ[X]) ∉ certCone 2 0 := by
  intro h
  have h2 := h.2
  rw [interlaceFun_two_zero_X, il_two_X] at h2
  norm_num at h2

theorem X_mem_certConeHalf_two : (X : ℝ[X]) ∈ certConeHalf 2 :=
  ⟨even_two, X_mem_certCone_two_one⟩

theorem zero_notMem_certConeHalf_three : (0 : ℝ[X]) ∉ certConeHalf 3 := by
  intro h
  have h1 : Even 3 := h.1
  revert h1; decide

theorem zero_mem_foicFace_two : (0 : ℝ[X]) ∈ foicFace 2 {0, 1} := by
  refine ⟨zero_mem_Tspace 2, fun r _ => ⟨zero_mem_Tspace 2, ?_⟩⟩
  have h0 : il 2 0 = 0 := by
    have := il_two_C_mul_X 0; simpa using this
  simp [interlaceFun, h0]

theorem X_notMem_foicFace_two : (X : ℝ[X]) ∉ foicFace 2 {0, 1} := by
  intro h
  exact X_notMem_certCone_two_zero (h.2 0 (by simp))

theorem isFoicFace_certCone_two_zero : IsFoicFace 2 (certCone 2 0) := by
  refine ⟨{0}, Finset.singleton_nonempty 0, by decide, ?_⟩
  ext p
  simp [foicFace, certCone]

theorem not_isFoicFace_empty : ¬ IsFoicFace 2 ∅ := by
  rintro ⟨A, -, -, hA⟩
  have h0 : (0 : ℝ[X]) ∈ foicFace 2 A := by
    refine ⟨zero_mem_Tspace 2, fun r _ => ⟨zero_mem_Tspace 2, ?_⟩⟩
    have hil : il 2 0 = 0 := by have := il_two_C_mul_X 0; simpa using this
    simp [interlaceFun, hil]
  rw [← hA] at h0
  exact h0

theorem hasRatExact_certCone_two_one : HasRatExact 2 (certCone 2 1) :=
  ⟨X, X_mem_certCone_two_one, Polynomial.X_ne_zero, isRatPoly_X, X_mem_exactSet_two⟩

theorem not_hasRatExact_singleton_zero : ¬ HasRatExact 2 {0} := by
  rintro ⟨p, hp, hp0, -, -⟩
  exact hp0 hp

theorem isMinRatExactFace_certCone_two_one : IsMinRatExactFace 2 (certCone 2 1) := by
  refine ⟨⟨{1}, Finset.singleton_nonempty 1, by decide, by ext p; simp [foicFace, certCone]⟩,
    hasRatExact_certCone_two_one, ?_⟩
  rintro F' ⟨A, hAne, hAsub, rfl⟩ hFsub ⟨p, hpF, hp0, -, -⟩
  have hA1 : A = {1} := by
    have h0not : (0 : ℕ) ∉ A := by
      intro h0
      have hpeq := Tspace_two_eq_C_mul_X p hpF.1
      have hc : p.coeff 1 ≠ 0 := by intro h; apply hp0; rw [hpeq, h]; simp
      have hmem0 := hpF.2 0 h0
      have hmem1 : p ∈ certCone 2 1 := hFsub hpF
      have e0 := hmem0.2; have e1 := hmem1.2
      rw [hpeq] at e0 e1
      rw [(interlaceFun_two_C_mul_X _).1, il_two_C_mul_X] at e0
      rw [(interlaceFun_two_C_mul_X _).2, il_two_C_mul_X] at e1
      exact hc (by linarith)
    have hsub1 : A ⊆ {1} := by
      intro x hx
      have hx2 : x < 2 := Finset.mem_range.mp (hAsub hx)
      have hx0 : x ≠ 0 := fun h => h0not (h ▸ hx)
      simp; omega
    exact Finset.Subset.antisymm hsub1 (by
      rcases hAne with ⟨x, hx⟩
      have := Finset.mem_singleton.mp (hsub1 hx)
      subst this; exact Finset.singleton_subset_iff.mpr hx)
  rw [hA1]
  ext q; simp [foicFace, certCone]

theorem not_isMinRatExactFace_empty : ¬ IsMinRatExactFace 2 ∅ :=
  fun h => not_isFoicFace_empty h.1

theorem zero_mem_hyperplaneH_four_one : (0 : ℝ[X]) ∈ hyperplaneH 4 1 := by
  refine ⟨fun _ => 0, ?_, by simp⟩
  simp [ofCoeffs]

theorem X3_add_X_notMem_hyperplaneH_four_one : (X ^ 3 + X : ℝ[X]) ∉ hyperplaneH 4 1 := by
  rintro ⟨c, hc, hsum⟩
  have hc0 : c 0 = 1 := by
    have h1 := congr_arg (fun q : ℝ[X] => q.coeff 1) hc
    simp [ofCoeffs, Fin.sum_univ_two, sigmaBasis, coeff_X_pow] at h1
    linarith
  change ∑ x : Fin 2, c x * ((4 : ℝ) - 2 * ((x.1 : ℝ) + 1)) *
    Real.sin (2 * π * (1 : ℕ) * ((x.1 : ℝ) + 1) / (4 : ℕ)) = 0 at hsum
  rw [Fin.sum_univ_two] at hsum
  simp only [Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat] at hsum
  have hs0 : Real.sin (2 * π * 1 * (0 + 1) / 4) = 1 := by
    rw [show 2 * π * 1 * (0 + 1) / 4 = π / 2 by ring, Real.sin_pi_div_two]
  have h10 : ((4 : ℝ) - 2 * (1 + 1)) = 0 := by norm_num
  rw [hs0, h10, hc0] at hsum
  norm_num at hsum

theorem zero_mem_cubeB_two : (fun _ : Fin 1 => (0 : ℝ)) ∈ cubeB 2 := by
  intro i
  fin_cases i
  simp [cosNode_two_one, cosNode_two_zero]

theorem two_notMem_cubeB_two : (fun _ : Fin 1 => (2 : ℝ)) ∉ cubeB 2 := by
  intro h
  have h0 := (h 0).2
  simp [cosNode_two_zero] at h0

theorem Phi_two_zero : Phi 2 (fun _ => 0) = 0 := by
  simp [Phi]

theorem Phi_two_one_ne_zero : Phi 2 (fun _ => 1) ≠ 0 := by
  intro h
  have h1 := congr_arg (fun q : ℝ[X] => q.coeff 1) h
  simp [Phi] at h1

theorem one_mem_faceFm_two : (fun _ : Fin 1 => (1 : ℝ)) ∈ faceFm 2 := by
  refine ⟨fun i => ?_, ⟨0, by decide, rfl⟩⟩
  fin_cases i
  simp [cosNode_two_one, cosNode_two_zero]

theorem zero_notMem_faceFm_two : (fun _ : Fin 1 => (0 : ℝ)) ∉ faceFm 2 := by
  rintro ⟨-, i, -, hi⟩
  norm_num at hi

theorem neg_one_mem_faceF0_two : (fun _ : Fin 1 => (-1 : ℝ)) ∈ faceF0 2 := by
  refine ⟨fun i => ?_, ⟨0, rfl, rfl⟩⟩
  fin_cases i
  simp [cosNode_two_one, cosNode_two_zero]

theorem one_notMem_faceF0_two : (fun _ : Fin 1 => (1 : ℝ)) ∉ faceF0 2 := by
  rintro ⟨-, i, -, hi⟩
  norm_num at hi

theorem zero_mem_ridgeR_four_one : (fun _ : Fin 2 => (0 : ℝ)) ∈ ridgeR 4 1 := by
  have hv0 : cosNode 4 0 = 1 := by simp [cosNode]
  have hv1 : cosNode 4 1 = 0 := by
    simp only [cosNode, Nat.cast_one, Nat.cast_ofNat]
    rw [show 2 * π * 1 / 4 = π / 2 by ring, Real.cos_pi_div_two]
  have hv2 : cosNode 4 2 = -1 := by
    simp only [cosNode, Nat.cast_ofNat]
    rw [show 2 * π * 2 / 4 = π by ring, Real.cos_pi]
  refine ⟨fun i => ?_, fun i _ => by simp [hv1]⟩
  fin_cases i
  · simp [hv2, hv1]
  · simp [hv1, hv0]

theorem one_notMem_ridgeR_four_one : (fun _ : Fin 2 => (1 : ℝ)) ∉ ridgeR 4 1 := by
  rintro ⟨-, h⟩
  have h0 := h 0 (Or.inl rfl)
  rw [show 4 / 2 - 1 = 1 by decide] at h0
  simp only [cosNode, Nat.cast_one, Nat.cast_ofNat] at h0
  rw [show 2 * π * 1 / 4 = π / 2 by ring, Real.cos_pi_div_two] at h0
  norm_num at h0

theorem one_mem_exactPunct_two : (fun _ : Fin 1 => (1 : ℝ)) ∈ exactPunct 2 := by
  simp only [exactPunct, Set.mem_preimage, Set.mem_sdiff, Set.mem_singleton_iff,
    ofCoeffs_two_one]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · refine ⟨fun j hj => ?_, fun j hj1 hj2 => ?_⟩
    · rcases hj with rfl | hj
      · simp
      · cases j with
        | zero => simp
        | succ k => simp [coeff_C, show k ≠ 0 by omega]
    · have : j = 1 := by omega
      subst this; rfl
  · rw [cn_two_C_mul_X 2 (by norm_num), il_two_C_mul_X 2]
  · intro h
    have := congr_arg (fun q : ℝ[X] => q.coeff 1) h
    simp at this

theorem zero_notMem_exactPunct_two : (0 : Fin 1 → ℝ) ∉ exactPunct 2 := by
  intro h
  have hne : ofCoeffs 2 (0 : Fin 1 → ℝ) ≠ 0 := h.2
  apply hne
  simp [ofCoeffs]

theorem one_mem_exactConePunct_two_one : (fun _ : Fin 1 => (1 : ℝ)) ∈ exactConePunct 2 1 := by
  refine ⟨⟨one_mem_exactPunct_two.1, ?_⟩, one_mem_exactPunct_two.2⟩
  have hT : ofCoeffs 2 (fun _ => 1) ∈ Tspace 2 := one_mem_exactPunct_two.1.1
  rw [ofCoeffs_two_one] at hT ⊢
  refine ⟨hT, ?_⟩
  rw [(interlaceFun_two_C_mul_X 2).2, il_two_C_mul_X 2]
  norm_num

theorem one_notMem_exactConePunct_two_zero : (fun _ : Fin 1 => (1 : ℝ)) ∉ exactConePunct 2 0 := by
  intro h
  have h2 := h.1.2.2
  rw [ofCoeffs_two_one, (interlaceFun_two_C_mul_X 2).1, il_two_C_mul_X 2] at h2
  norm_num at h2

theorem one_mem_realization_fin1 :
    (fun _ : Fin 1 => (1 : ℝ)) ∈ realization (Fin 1) (fun s => s.Nonempty) := by
  refine ⟨fun _ => zero_le_one, by simp, ⟨0, by simp⟩⟩

theorem zero_notMem_realization_fin1 :
    (fun _ : Fin 1 => (0 : ℝ)) ∉ realization (Fin 1) (fun s => s.Nonempty) := by
  intro h
  have h1 := h.2.1
  simp at h1

theorem indComplex_path2_singleton : indComplex (SimpleGraph.pathGraph 2) {0} := by
  refine ⟨Finset.singleton_nonempty 0, ?_⟩
  intro x hx y hy hxy
  simp only [Finset.coe_singleton, Set.mem_singleton_iff] at hx hy
  exact absurd (hx.trans hy.symm) hxy

theorem not_indComplex_path2_pair : ¬ indComplex (SimpleGraph.pathGraph 2) {0, 1} := by
  intro h
  have hadj : (SimpleGraph.pathGraph 2).Adj 0 1 := by
    rw [SimpleGraph.pathGraph_adj]; decide
  exact h.2 (by simp) (by simp) (by decide) hadj

theorem one_mem_indPath_one : (fun _ : Fin 1 => (1 : ℝ)) ∈ indPath 1 := by
  refine ⟨fun _ => zero_le_one, by simp, ⟨0, by simp⟩, ?_⟩
  intro x _ y _ hxy
  exact absurd (Subsingleton.elim x y) hxy

theorem half_notMem_indPath_two : (fun _ : Fin 2 => (1 / 2 : ℝ)) ∉ indPath 2 := by
  intro h
  have hflt : (Finset.univ.filter fun w : Fin 2 => (1 / 2 : ℝ) ≠ 0) = {0, 1} := by
    ext w; fin_cases w <;> simp
  have hind := h.2.2
  rw [hflt] at hind
  exact not_indComplex_path2_pair hind

theorem inl_mem_indPathJoin_one_one :
    Sum.elim (fun _ : Fin 1 => (1 : ℝ)) (fun _ : Fin 1 => (0 : ℝ)) ∈ indPathJoin 1 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro (i | i) <;> simp
  · simp
  · exact ⟨Sum.inl 0, by simp⟩
  · intro x hx y hy hxy
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hx hy
    rcases x with x | x <;> rcases y with y | y
    · exact absurd (congr_arg Sum.inl (Subsingleton.elim x y)) hxy
    · simp at hy
    · simp at hx
    · simp at hx

theorem zero_notMem_indPathJoin_one_one :
    (fun _ : Fin 1 ⊕ Fin 1 => (0 : ℝ)) ∉ indPathJoin 1 1 := by
  intro h
  have h1 := h.2.1
  simp at h1

theorem single_mem_sphereS_zero :
    EuclideanSpace.single (0 : Fin 1) (1 : ℝ) ∈ sphereS 0 := by
  simp [sphereS]

theorem zero_notMem_sphereS_zero : (0 : EuclideanSpace ℝ (Fin 1)) ∉ sphereS 0 := by
  simp [sphereS]

theorem zero_mem_wedgeS_one : (0 : EuclideanSpace ℝ (Fin 2)) ∈ wedgeS 1 := by
  left
  simp

theorem three_notMem_wedgeS_one :
    EuclideanSpace.single (0 : Fin 2) (3 : ℝ) ∉ wedgeS 1 := by
  intro h
  rcases h with h | h <;>
    simp only [Metric.mem_sphere, dist_eq_norm] at h
  · have heq : EuclideanSpace.single (0 : Fin 2) (3 : ℝ) -
        EuclideanSpace.single (0 : Fin 2) (1 : ℝ) =
        EuclideanSpace.single (0 : Fin 2) (2 : ℝ) := by
      ext i; fin_cases i <;> (simp; try norm_num)
    rw [heq] at h
    simp at h
  · have heq : EuclideanSpace.single (0 : Fin 2) (3 : ℝ) -
        -EuclideanSpace.single (0 : Fin 2) (1 : ℝ) =
        EuclideanSpace.single (0 : Fin 2) (4 : ℝ) := by
      ext i; fin_cases i <;> (simp; try norm_num)
    rw [heq] at h
    simp at h

theorem numN_six : numN 6 = 4 := by
  simp [numN, show Even 6 by decide]

/-- Planted mutant: `N(6) ≠ 3`. -/
theorem numN_six_ne_three : numN 6 ≠ 3 := by
  rw [numN_six]; decide

theorem numL_six_one : numL 6 1 = 1 := by
  simp [numL, show Even 6 by decide]

/-- Planted mutant: parity-swapped `L(6, 1) ≠ 0`. -/
theorem numL_six_one_ne_zero : numL 6 1 ≠ 0 := by
  rw [numL_six_one]; decide

theorem wedgeCase_ten_one : WedgeCase 10 1 := by
  simp [WedgeCase, numL, show Even 10 by decide]

/-- `(n, j) = (4, 1)` has `d = 0`, NOT a wedge case. -/
theorem not_wedgeCase_four_one : ¬ WedgeCase 4 1 := by
  simp [WedgeCase, numL, show Even 4 by decide]

/-- Planted mutant: `j ≡ 2 (mod 3)` is not a wedge case. -/
theorem not_wedgeCase_ten_two : ¬ WedgeCase 10 2 := by
  simp [WedgeCase, numL, show Even 10 by decide]

theorem wedgeDim_ten_one : wedgeDim 10 1 = 1 := by
  simp [wedgeDim, numL, show Even 10 by decide]

theorem wedgeDim_ten_one_ne_zero : wedgeDim 10 1 ≠ 0 := by
  rw [wedgeDim_ten_one]; decide

/-- Planted mutant: `(9, 4)` and `(7, 1)` belong to `badPairs`. -/
theorem nine_four_mem_badPairs : (9, 4) ∈ badPairs := by decide

/-- Planted mutant: `(8, 1)` does not belong to `badPairs`. -/
theorem eight_one_notMem_badPairs : (8, 1) ∉ badPairs := by decide

theorem poly6_isolated_point :
    poly6 1 2 1 = X ^ 5 + C 2 * X ^ 4 + X ^ 3 + C 2 * X ^ 2 + X := by
  simp [poly6]; ring

/-- Planted mutant: perturbed point `(1, 1, 2)` differs from `(1, 2, 1)`. -/
theorem poly6_perturbed_ne :
    poly6 1 1 2 ≠ X ^ 5 + C 2 * X ^ 4 + X ^ 3 + C 2 * X ^ 2 + X := by
  intro h
  have h4 := congr_arg (fun q : ℝ[X] => q.coeff 4) h
  simp [poly6, coeff_X_pow, coeff_X] at h4

theorem one_two_mem_triangle6 : ((1 : ℝ), (2 : ℝ)) ∈ triangle6 := by
  simp [triangle6]; norm_num

theorem three_two_notMem_triangle6 : ((3 : ℝ), (2 : ℝ)) ∉ triangle6 := by
  simp [triangle6]; norm_num

theorem origin_mem_tripod6 : ((0 : ℝ), (0 : ℝ)) ∈ tripod6 := by
  right
  exact right_mem_segment ℝ ((-1 : ℝ), (2 : ℝ)) ((0 : ℝ), (0 : ℝ))

theorem isolated_notMem_tripod6 : ((1 : ℝ), (2 : ℝ)) ∉ tripod6 := by
  rintro ((⟨a, b, ha, hb, hab, heq⟩ | ⟨a, b, ha, hb, hab, heq⟩) | ⟨a, b, ha, hb, hab, heq⟩)
  · have h1 := congr_arg Prod.fst heq
    have h2 := congr_arg Prod.snd heq
    simp at h1 h2; linarith
  · have h1 := congr_arg Prod.fst heq
    have h2 := congr_arg Prod.snd heq
    simp at h1 h2; linarith
  · have h1 := congr_arg Prod.fst heq
    have h2 := congr_arg Prod.snd heq
    simp at h1 h2; linarith

theorem orderSet_six_three : orderSet 6 3 = {2} := by decide

theorem one_notMem_orderSet_six_three : 1 ∉ orderSet 6 3 := by decide

theorem takenSlots_six_three : takenSlots 6 3 = {0, 1} := by decide

theorem two_notMem_takenSlots_six_three : 2 ∉ takenSlots 6 3 := by decide

theorem isFamilyPoint_four_four : IsFamilyPoint 4 4 (fun _ : Fin 2 => (0 : ℝ)) := by
  have hv1 : cosNode 4 1 = 0 := by
    simp only [cosNode, Nat.cast_one, Nat.cast_ofNat]
    rw [show 2 * π * 1 / 4 = π / 2 by ring, Real.cos_pi_div_two]
  have hord : orderSet 4 4 = {1} := by decide
  have hslots : takenSlots 4 4 = {0, 1} := by decide
  refine ⟨fun r hr i _ => ?_, fun i hi => ?_⟩
  · rw [hord, Finset.mem_singleton] at hr
    subst hr; exact hv1.symm
  · rw [hslots] at hi
    fin_cases i <;> simp at hi

theorem not_isFamilyPoint_four_four : ¬ IsFamilyPoint 4 4 (fun _ : Fin 2 => (1 : ℝ)) := by
  intro h
  have h1 := h.1 1 (by decide) 0 (Or.inl (by decide))
  simp only [cosNode, Nat.cast_one, Nat.cast_ofNat] at h1
  rw [show 2 * π * 1 / 4 = π / 2 by ring, Real.cos_pi_div_two] at h1
  norm_num at h1

theorem poly8_coeff_four : poly8.coeff 4 = 5 := by
  simp [poly8, coeff_X_pow, coeff_X]

/-- Planted mutant: `poly8.coeff 4 ≠ 4`. -/
theorem poly8_coeff_four_ne_four : poly8.coeff 4 ≠ 4 := by
  rw [poly8_coeff_four]; norm_num

/-! ## Part III definitions: `gcdPoly`, `trimPoly`, `tgcd`, `jordan`, `cotSum`, `pencilTrig`,
`deltaR`, `deltaFour`, `cFour` -/

theorem gcdPoly_four_coeff_two : (gcdPoly 4 1).coeff 2 = 2 := by
  simp [gcdPoly, Finset.sum_range_succ, coeff_X_pow, coeff_X]

theorem gcdPoly_four_coeff_one_ne_two : (gcdPoly 4 1).coeff 1 ≠ 2 := by
  simp [gcdPoly, Finset.sum_range_succ, coeff_X_pow, coeff_X]

theorem trimPoly_two_quad : trimPoly 2 (X ^ 2 + X + 1) = X := by
  unfold trimPoly
  have hIoo : Finset.Ioo 0 2 = {1} := by decide
  rw [hIoo, Finset.sum_singleton]
  simp [coeff_X_pow, coeff_X, coeff_one]

theorem trimPoly_two_quad_ne : trimPoly 2 (X ^ 2 + X + 1) ≠ X ^ 2 + X + 1 := by
  rw [trimPoly_two_quad]
  intro h
  have h0 := congr_arg (fun q : ℝ[X] => q.coeff 0) h
  simp [coeff_X_pow] at h0

theorem tgcd_four_one : tgcd 4 1 = X + C 2 * X ^ 2 + X ^ 3 := by
  unfold tgcd trimPoly gcdPoly
  have hIoo : Finset.Ioo 0 4 = {1, 2, 3} := by decide
  rw [hIoo, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_one,
    coeff_add, coeff_C_mul, coeff_X_pow, coeff_X]
  norm_num
  ring

theorem tgcd_four_one_ne : tgcd 4 1 ≠ X + X ^ 2 + X ^ 3 := by
  rw [tgcd_four_one]
  intro h
  have h2 := congr_arg (fun q : ℝ[X] => q.coeff 2) h
  simp [coeff_X_pow, coeff_X] at h2

theorem jordan_one_one : jordan 1 1 = 1 := by
  simp [jordan]

theorem jordan_one_two : jordan 1 2 = 1 := by
  unfold jordan
  have hp : (2 : ℕ).primeFactors = {2} := Nat.Prime.primeFactors Nat.prime_two
  rw [hp, Finset.prod_singleton]
  norm_num

theorem jordan_one_six : jordan 1 6 = 2 := by
  unfold jordan
  have hp : (6 : ℕ).primeFactors = {2, 3} := by
    rw [show (6 : ℕ) = 2 * 3 by norm_num, Nat.primeFactors_mul (by norm_num) (by norm_num),
      Nat.Prime.primeFactors Nat.prime_two, Nat.Prime.primeFactors Nat.prime_three]
    rfl
  rw [hp, Finset.prod_pair (by decide : (2 : ℕ) ≠ 3)]
  norm_num

theorem jordan_one_six_ne_three : jordan 1 6 ≠ 3 := by
  rw [jordan_one_six]; norm_num

theorem cotSum_four_one_eq (θ : ℝ) :
    cotSum 4 1 θ = Real.cot (θ / 2) + Real.cot θ := by
  unfold cotSum
  have hd : (4 : ℕ).properDivisors = {1, 2} := by decide
  rw [hd, Finset.sum_pair (by decide : (1 : ℕ) ≠ 2), jordan_one_one, jordan_one_two]
  push_cast
  ring_nf

theorem cotSum_four_one_pi_div_two : cotSum 4 1 (π / 2) = 1 := by
  rw [cotSum_four_one_eq, Real.cot_eq_cos_div_sin, Real.cot_eq_cos_div_sin]
  rw [show π / 2 / 2 = π / 4 by ring, Real.cos_pi_div_four, Real.sin_pi_div_four,
    Real.cos_pi_div_two, Real.sin_pi_div_two]
  have hne : Real.sqrt 2 / 2 ≠ 0 := by positivity
  rw [div_self hne, zero_div, add_zero]

theorem cotSum_four_one_pi_div_two_ne_zero : cotSum 4 1 (π / 2) ≠ 0 := by
  rw [cotSum_four_one_pi_div_two]; norm_num

theorem il_four_tgcd_four_one : il 4 (tgcd 4 1) = 1 := by
  unfold il
  rw [tgcd_four_one]
  have h0 : interlaceFun 4 0 (X + C 2 * X ^ 2 + X ^ 3) = -2 := by
    simp [interlaceFun]; norm_num
  have h1 : interlaceFun 4 1 (X + C 2 * X ^ 2 + X ^ 3) = 1 := by
    simp [interlaceFun, theta_four_eq, Complex.I_sq]
  have h2 : interlaceFun 4 2 (X + C 2 * X ^ 2 + X ^ 3) = 0 := by
    simp [interlaceFun, theta_four_eq, Complex.I_sq]; ring_nf; norm_num
  refine le_antisymm ?_ ?_
  · refine Finset.sup'_le _ _ fun r hr => ?_
    have hr' : r < 3 := Finset.mem_range.mp hr
    interval_cases r
    · rw [h0]; norm_num
    · rw [h1]
    · rw [h2]; norm_num
  · exact le_trans (by rw [h1])
      (Finset.le_sup' (fun r => interlaceFun 4 r (X + C 2 * X ^ 2 + X ^ 3))
        (by decide : 1 ∈ Finset.range (4 / 2 + 1)))

theorem pencilTrig_four_one_one (θ : ℝ) :
    pencilTrig 4 1 1 θ = 4 * Real.cos θ ^ 2 + 2 * Real.cos θ := by
  unfold pencilTrig
  rw [tgcd_four_one]
  simp only [pencil, map_add, map_mul, map_pow, aeval_C, aeval_X, map_one,
    Complex.coe_algebraMap, Nat.cast_ofNat]
  have hpow : ∀ k : ℕ, (Complex.exp ((θ : ℂ) * Complex.I)) ^ k =
      Complex.exp (((k : ℝ) * θ : ℝ) * Complex.I) := by
    intro k
    rw [← Complex.exp_nat_mul]
    congr 1; push_cast; ring
  have hmul : ∀ a b : ℝ, Complex.exp ((a : ℂ) * Complex.I) * Complex.exp ((b : ℂ) * Complex.I) =
      Complex.exp (((a + b : ℝ) : ℂ) * Complex.I) := by
    intro a b
    rw [← Complex.exp_add]
    congr 1; push_cast; ring
  have he4 : -((4 : ℂ) * (θ : ℂ) / 2) * Complex.I = ((-2 * θ : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [he4, hpow 4, hpow 3, hpow 2]
  simp only [Nat.cast_ofNat, Complex.ofReal_ofNat]
  have hexpand :
      Complex.exp (((-2 * θ : ℝ) : ℂ) * Complex.I) *
        (1 * (Complex.exp (((4 : ℝ) * θ : ℝ) * Complex.I) + 1) +
          (Complex.exp ((θ : ℂ) * Complex.I) +
            2 * Complex.exp (((2 : ℝ) * θ : ℝ) * Complex.I) +
            Complex.exp (((3 : ℝ) * θ : ℝ) * Complex.I))) =
      Complex.exp (((2 * θ : ℝ) : ℂ) * Complex.I) +
        Complex.exp (((-2 * θ : ℝ) : ℂ) * Complex.I) +
        Complex.exp (((-θ : ℝ) : ℂ) * Complex.I) +
        2 +
        Complex.exp (((θ : ℝ) : ℂ) * Complex.I) := by
    have h1 := hmul (-2 * θ) (4 * θ)
    have h2 := hmul (-2 * θ) θ
    have h3 := hmul (-2 * θ) (2 * θ)
    have h4 := hmul (-2 * θ) (3 * θ)
    have h20 : (-2 * θ + 2 * θ : ℝ) = 0 := by ring
    have h24 : (-2 * θ + 4 * θ : ℝ) = 2 * θ := by ring
    have h21 : (-2 * θ + θ : ℝ) = -θ := by ring
    have h23 : (-2 * θ + 3 * θ : ℝ) = θ := by ring
    rw [h24] at h1; rw [h21] at h2; rw [h20] at h3; rw [h23] at h4
    simp only [Complex.ofReal_zero, zero_mul, Complex.exp_zero] at h3
    calc
      _ = Complex.exp (((-2 * θ : ℝ) : ℂ) * Complex.I) *
            Complex.exp (((4 * θ : ℝ) : ℂ) * Complex.I) +
          Complex.exp (((-2 * θ : ℝ) : ℂ) * Complex.I) +
          Complex.exp (((-2 * θ : ℝ) : ℂ) * Complex.I) *
            Complex.exp (((θ : ℝ) : ℂ) * Complex.I) +
          2 * (Complex.exp (((-2 * θ : ℝ) : ℂ) * Complex.I) *
            Complex.exp (((2 * θ : ℝ) : ℂ) * Complex.I)) +
          Complex.exp (((-2 * θ : ℝ) : ℂ) * Complex.I) *
            Complex.exp (((3 * θ : ℝ) : ℂ) * Complex.I) := by push_cast; ring
      _ = _ := by rw [h1, h2, h3, h4]; ring
  rw [hexpand]
  simp only [Complex.add_re, Complex.exp_ofReal_mul_I_re, neg_mul, Real.cos_neg, Real.cos_two_mul,
    Complex.re_ofNat]
  ring

theorem pencilTrig_four_one_zero : pencilTrig 4 1 1 0 = 6 := by
  rw [pencilTrig_four_one_one, Real.cos_zero]; norm_num

theorem pencilTrig_four_one_zero_ne : pencilTrig 4 1 1 0 ≠ 0 := by
  rw [pencilTrig_four_one_zero]; norm_num

theorem three_le_deltaR_four_one_zero : ((3 : ℝ) : EReal) ≤ deltaR 4 1 0 := by
  unfold deltaR
  have h0 : (0 : ℝ) ∈ Set.Ioo (-(π / 2)) (π / 2) :=
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  refine le_trans ?_ (le_iSup₂ (f := fun u (_ : u ∈ Set.Ioo (-(π / 2)) (π / 2)) =>
    (((1 / 2) * ((-1 : ℝ) ^ (0 : ℕ) *
      pencilTrig 4 1 (il 4 (tgcd 4 1)) ((2 * π * (0 : ℕ) + 2 * u) / 4) /
      Real.cos u) : ℝ) : EReal)) 0 h0)
  rw [il_four_tgcd_four_one]
  have hz : (2 * π * (0 : ℕ) + 2 * (0 : ℝ)) / 4 = 0 := by simp
  rw [hz, pencilTrig_four_one_zero, Real.cos_zero]
  norm_num

theorem deltaR_four_one_zero_ne_zero : deltaR 4 1 0 ≠ 0 := by
  intro h
  have h3 := three_le_deltaR_four_one_zero
  rw [h] at h3
  have : (3 : ℝ) ≤ 0 := by exact_mod_cast h3
  norm_num at this

theorem one_le_deltaR_four_one_two : ((1 : ℝ) : EReal) ≤ deltaR 4 1 2 := by
  unfold deltaR
  have h0 : (0 : ℝ) ∈ Set.Ioo (-(π / 2)) (π / 2) :=
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  refine le_trans ?_ (le_iSup₂ (f := fun u (_ : u ∈ Set.Ioo (-(π / 2)) (π / 2)) =>
    (((1 / 2) * ((-1 : ℝ) ^ (2 : ℕ) *
      pencilTrig 4 1 (il 4 (tgcd 4 1)) ((2 * π * (2 : ℕ) + 2 * u) / 4) /
      Real.cos u) : ℝ) : EReal)) 0 h0)
  rw [il_four_tgcd_four_one]
  have hp : (2 * π * (2 : ℕ) + 2 * (0 : ℝ)) / 4 = π := by push_cast; ring
  rw [hp, pencilTrig_four_one_one, Real.cos_pi, Real.cos_zero]
  norm_num

theorem deltaR_four_one_one_le_one : deltaR 4 1 1 ≤ ((1 : ℝ) : EReal) := by
  unfold deltaR
  refine iSup₂_le fun u hu => ?_
  rw [il_four_tgcd_four_one, pencilTrig_four_one_one]
  have hcos_pos : 0 < Real.cos u := Real.cos_pos_of_mem_Ioo hu
  have harg : (2 * π * (1 : ℕ) + 2 * u) / (4 : ℕ) = π / 2 + u / 2 := by push_cast; ring
  rw [harg, Real.cos_add, Real.cos_pi_div_two, Real.sin_pi_div_two]
  have hcos_u : Real.cos u = 1 - 2 * Real.sin (u / 2) ^ 2 := by
    have := Real.cos_two_mul' (u / 2)
    have h2 : 2 * (u / 2) = u := by ring
    rw [h2] at this
    have hsc := Real.sin_sq_add_cos_sq (u / 2)
    linarith
  have hle : (1 / 2) * ((-1 : ℝ) ^ (1 : ℕ) *
      (4 * (0 * Real.cos (u / 2) - 1 * Real.sin (u / 2)) ^ 2 +
        2 * (0 * Real.cos (u / 2) - 1 * Real.sin (u / 2))) / Real.cos u) ≤ 1 := by
    rw [mul_div_assoc', div_le_iff₀ hcos_pos]
    have hsin : Real.sin (u / 2) ≤ 1 := Real.sin_le_one _
    rw [hcos_u]
    nlinarith
  exact_mod_cast hle

theorem deltaR_four_one_one_eq_three : deltaR 4 1 1 = deltaR 4 1 3 := by
  unfold deltaR
  rw [il_four_tgcd_four_one]
  refine le_antisymm ?_ ?_
  · refine iSup₂_le fun u hu => ?_
    have hneg : -u ∈ Set.Ioo (-(π / 2)) (π / 2) := ⟨by linarith [hu.2], by linarith [hu.1]⟩
    refine le_trans ?_ (le_iSup₂ (f := fun v (_ : v ∈ Set.Ioo (-(π / 2)) (π / 2)) =>
      (((1 / 2) * ((-1 : ℝ) ^ (3 : ℕ) *
        pencilTrig 4 1 1 ((2 * π * (3 : ℕ) + 2 * v) / 4) / Real.cos v) : ℝ) : EReal)) (-u) hneg)
    rw [pencilTrig_four_one_one, pencilTrig_four_one_one, Real.cos_neg]
    have hcos_eq : Real.cos ((2 * π * (1 : ℕ) + 2 * u) / (4 : ℕ)) =
        Real.cos ((2 * π * (3 : ℕ) + 2 * -u) / (4 : ℕ)) := by
      have h1 : (2 * π * (3 : ℕ) + 2 * -u) / (4 : ℕ) =
          2 * π - (2 * π * (1 : ℕ) + 2 * u) / (4 : ℕ) := by push_cast; ring
      rw [h1, Real.cos_two_pi_sub]
    rw [hcos_eq]
    norm_num
  · refine iSup₂_le fun u hu => ?_
    have hneg : -u ∈ Set.Ioo (-(π / 2)) (π / 2) := ⟨by linarith [hu.2], by linarith [hu.1]⟩
    refine le_trans ?_ (le_iSup₂ (f := fun v (_ : v ∈ Set.Ioo (-(π / 2)) (π / 2)) =>
      (((1 / 2) * ((-1 : ℝ) ^ (1 : ℕ) *
        pencilTrig 4 1 1 ((2 * π * (1 : ℕ) + 2 * v) / 4) / Real.cos v) : ℝ) : EReal)) (-u) hneg)
    rw [pencilTrig_four_one_one, pencilTrig_four_one_one, Real.cos_neg]
    have hcos_eq : Real.cos ((2 * π * (3 : ℕ) + 2 * u) / (4 : ℕ)) =
        Real.cos ((2 * π * (1 : ℕ) + 2 * -u) / (4 : ℕ)) := by
      have h1 : (2 * π * (1 : ℕ) + 2 * -u) / (4 : ℕ) =
          2 * π - (2 * π * (3 : ℕ) + 2 * u) / (4 : ℕ) := by push_cast; ring
      rw [h1, Real.cos_two_pi_sub]
    rw [hcos_eq]
    norm_num

theorem deltaFour_bounds : 0 ≤ deltaFour ∧ deltaFour ≤ 1 / 2 := by
  set f : ℝ → ℝ := fun u => Real.tan u * (8 / (3 * π + u) - Real.cot ((π - u) / 4) -
    Real.tan (u / 2))
  have hpi3 : (3 : ℝ) < π := Real.pi_gt_three
  have hpi2 : π < 3.15 := Real.pi_lt_d2
  have htan_pi8 : (1 / 3 : ℝ) < Real.tan (π / 8) := by
    have hs : 0 < Real.sin (π / 8) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    have hc : 0 < Real.cos (π / 8) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
    have h2 : Real.tan (π / 4) = 2 * Real.tan (π / 8) / (1 - Real.tan (π / 8) ^ 2) := by
      rw [show π / 4 = 2 * (π / 8) by ring, Real.tan_eq_sin_div_cos, Real.sin_two_mul,
        Real.cos_two_mul, Real.tan_eq_sin_div_cos]
      have hcs : Real.sin (π / 8) ^ 2 + Real.cos (π / 8) ^ 2 = 1 := Real.sin_sq_add_cos_sq _
      have hden : 2 * Real.cos (π / 8) ^ 2 - 1 ≠ 0 := by
        have : Real.cos (2 * (π / 8)) = 2 * Real.cos (π / 8) ^ 2 - 1 := Real.cos_two_mul _
        rw [← this, show 2 * (π / 8) = π / 4 by ring, Real.cos_pi_div_four]
        positivity
      have hden2 : Real.cos (π / 8) ^ 2 - Real.sin (π / 8) ^ 2 ≠ 0 :=
        fun h0 => hden (by linarith)
      field_simp [hc.ne', hden, hden2]
      nlinarith
    rw [Real.tan_pi_div_four] at h2
    have ht_pos : 0 < Real.tan (π / 8) := by
      rw [Real.tan_eq_sin_div_cos]; exact div_pos hs hc
    have hlt1 : Real.tan (π / 8) < 1 := by
      rw [Real.tan_eq_sin_div_cos, div_lt_one hc]
      have hsub : 0 < Real.sin (π / 4) := by rw [Real.sin_pi_div_four]; positivity
      have hcos_lt : Real.sin (π / 8) < Real.cos (π / 8) := by
        rw [← Real.sin_pi_div_two_sub]
        exact Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
      exact hcos_lt
    have hden_pos : 0 < 1 - Real.tan (π / 8) ^ 2 := by nlinarith
    have hquad : Real.tan (π / 8) ^ 2 + 2 * Real.tan (π / 8) - 1 = 0 := by
      have := (eq_div_iff hden_pos.ne').mp h2
      linarith
    nlinarith
  have hle1 : ∀ u ∈ Set.Ioc (-(π / 2)) 0, f u ≤ 1 := by
    intro u hu
    have hcot_le : Real.cot ((π - u) / 4) ≤ 1 := by
      have hα1 : π / 4 ≤ (π - u) / 4 := by linarith [hu.2]
      have hα2 : (π - u) / 4 < π / 2 := by linarith [hu.1]
      have hsin_pos : 0 < Real.sin ((π - u) / 4) :=
        Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
      rw [Real.cot_eq_cos_div_sin, div_le_one hsin_pos, ← Real.sin_pi_div_two_sub]
      exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
    have h8_pos : 0 < 8 / (3 * π + u) := div_pos (by norm_num) (by linarith [hu.1])
    have htan_half_le : Real.tan (u / 2) ≤ 0 := by
      have hneg : 0 ≤ Real.tan (-(u / 2)) :=
        Real.tan_nonneg_of_nonneg_of_le_pi_div_two (by linarith [hu.2]) (by linarith [hu.1])
      rw [Real.tan_neg] at hneg
      linarith
    by_cases hsplit : u ≤ -(π / 4)
    · have h8_gt : (4 / 5 : ℝ) < 8 / (3 * π + u) := by
        rw [div_lt_div_iff₀ (by norm_num) (by linarith [hu.1])]
        linarith [hu.2]
      have htan_half_gt : (1 / 3 : ℝ) < -Real.tan (u / 2) := by
        rw [← Real.tan_neg]
        have hmono : Real.tan (π / 8) ≤ Real.tan (-(u / 2)) :=
          Real.strictMonoOn_tan.monotoneOn
            ⟨by linarith, by linarith⟩ ⟨by linarith [hu.2], by linarith [hu.1]⟩ (by linarith)
        linarith
      have hbr_pos : 0 < 8 / (3 * π + u) - Real.cot ((π - u) / 4) - Real.tan (u / 2) := by
        linarith
      have htan_neg : Real.tan u < 0 :=
        Real.tan_neg_of_neg_of_pi_div_two_lt (by linarith) hu.1
      have : f u < 0 := mul_neg_of_neg_of_pos htan_neg hbr_pos
      linarith
    · push Not at hsplit
      have htan_ge : -1 ≤ Real.tan u := by
        have hmono : Real.tan (-(π / 4)) ≤ Real.tan u :=
          Real.strictMonoOn_tan.monotoneOn
            ⟨by linarith, by linarith⟩ ⟨hu.1, by linarith [hu.2]⟩ hsplit.le
        rw [Real.tan_neg, Real.tan_pi_div_four] at hmono
        exact hmono
      have htan_le : Real.tan u ≤ 0 := by
        have hneg : 0 ≤ Real.tan (-u) :=
          Real.tan_nonneg_of_nonneg_of_le_pi_div_two (by linarith [hu.2]) (by linarith [hu.1])
        rw [Real.tan_neg] at hneg
        linarith
      have hbr_ge : -1 ≤ 8 / (3 * π + u) - Real.cot ((π - u) / 4) - Real.tan (u / 2) := by
        linarith
      dsimp only [f]
      nlinarith
  have hbdd : BddAbove (f '' Set.Ioc (-(π / 2)) 0) :=
    ⟨1, by rintro y ⟨u, hu, rfl⟩; exact hle1 u hu⟩
  have h0mem : (0 : ℝ) ∈ f '' Set.Ioc (-(π / 2)) 0 :=
    ⟨0, ⟨by linarith, le_rfl⟩, by simp [f]⟩
  have hne : (f '' Set.Ioc (-(π / 2)) 0).Nonempty := ⟨0, h0mem⟩
  have hs0 : 0 ≤ sSup (f '' Set.Ioc (-(π / 2)) 0) := le_csSup hbdd h0mem
  have hs1 : sSup (f '' Set.Ioc (-(π / 2)) 0) ≤ 1 :=
    csSup_le hne (by rintro y ⟨u, hu, rfl⟩; exact hle1 u hu)
  constructor
  · change 0 ≤ (1 / 2) * sSup (f '' Set.Ioc (-(π / 2)) 0)
    linarith
  · change (1 / 2) * sSup (f '' Set.Ioc (-(π / 2)) 0) ≤ 1 / 2
    linarith

theorem deltaFour_nonneg : 0 ≤ deltaFour := deltaFour_bounds.1

theorem deltaFour_ne_one : deltaFour ≠ 1 := by
  linarith [deltaFour_bounds.2]

theorem cFour_nonneg : 0 ≤ cFour := by
  rw [cFour]
  exact div_nonneg deltaFour_bounds.1 (by linarith [deltaFour_bounds.2])

theorem cFour_ne_neg_one : cFour ≠ -1 := by
  linarith [cFour_nonneg]

/-! ## Hypothesis-satisfiability witnesses (`∃ <binders>, True`) for all 47 bounded-binder Spec theorems -/

theorem def_Tspace_trim_palindromic_nonvacuous :
    ∃ (n : ℕ) (_ : 2 ≤ n) (_ : ℝ[X]), True :=
  ⟨2, le_rfl, 0, trivial⟩

theorem def_Tspace_sigma_basis_nonvacuous :
    ∃ (n : ℕ) (_ : 2 ≤ n), True :=
  ⟨2, le_rfl, trivial⟩

theorem def_roots_nodes_nonvacuous :
    ∃ (n : ℕ) (_ : 2 ≤ n), True :=
  ⟨2, le_rfl, trivial⟩

theorem def_pencil_degree_nonvacuous :
    ∃ (n : ℕ) (_ : 2 ≤ n) (p : ℝ[X]) (_ : p ∈ Tspace n) (α : ℝ) (_ : α ≠ 0), True :=
  ⟨2, le_rfl, 0, zero_mem_Tspace 2, 1, one_ne_zero, trivial⟩

theorem def_il_unity_nonvacuous :
    ∃ (n : ℕ) (_ : 2 ≤ n) (p : ℝ[X]) (_ : p ∈ Tspace n), True :=
  ⟨2, le_rfl, 0, zero_mem_Tspace 2, trivial⟩

theorem def_il_interlace_formula_nonvacuous :
    ∃ (n : ℕ) (_ : 2 ≤ n) (p : ℝ[X]) (_ : p ∈ Tspace n) (_ : p ≠ 0), True :=
  ⟨2, le_rfl, X, X_mem_Tspace_two, Polynomial.X_ne_zero, trivial⟩

theorem def_cn_il_be_nonvacuous :
    ∃ (n : ℕ) (_ : 2 ≤ n), True :=
  ⟨2, le_rfl, trivial⟩

theorem def_indPath_homotopy_type_nonvacuous :
    ∃ (_ : ℕ), True :=
  ⟨0, trivial⟩

theorem def_tgcd_nonvacuous :
    ∃ (n : ℕ) (_ : ℕ) (_ : 2 ≤ n), True :=
  ⟨2, 1, le_rfl, trivial⟩

theorem def_pencilTrig_delta_nonvacuous :
    ∃ (n k : ℕ) (_ : 3 ≤ n) (_ : 1 ≤ k), True :=
  ⟨3, 1, le_rfl, le_rfl, trivial⟩

theorem thm_I_1_value_nonvacuous :
    ∃ (n : ℕ) (_ : 3 ≤ n), True :=
  ⟨3, le_rfl, trivial⟩

theorem thm_I_1_attained_nonvacuous :
    ∃ (n : ℕ) (_ : 3 ≤ n), True :=
  ⟨3, le_rfl, trivial⟩

theorem thm_I_1_maximizers_nonvacuous :
    ∃ (n : ℕ) (_ : 3 ≤ n) (p : ℝ[X]) (_ : p ∈ Tspace n) (_ : p ≠ 0), True := by
  refine ⟨3, le_rfl, X ^ 2 + X, X2_add_X_mem_Tspace_three, ?_, trivial⟩
  intro h
  have h1 := congr_arg (fun q : ℝ[X] => q.coeff 1) h
  simp [coeff_X_pow] at h1

theorem cor_I_2_nonvacuous :
    ∃ (n : ℕ) (_ : 4 ≤ n), True :=
  ⟨4, le_rfl, trivial⟩

theorem cor_I_3_nonvacuous :
    ∃ (n : ℕ) (_ : 2 ≤ n), True :=
  ⟨2, le_rfl, trivial⟩

theorem thm_I_2_upper_nonvacuous :
    ∃ (n : ℕ) (_ : 2 ≤ n) (p : ℝ[X]) (_ : p ∈ Tspace n) (_ : p ≠ 0), True :=
  ⟨2, le_rfl, X, X_mem_Tspace_two, Polynomial.X_ne_zero, trivial⟩

theorem thm_I_2_sharp_nonvacuous :
    ∃ (n : ℕ) (_ : 2 ≤ n), True :=
  ⟨2, le_rfl, trivial⟩

theorem thm_I_2_small_nonvacuous :
    ∃ (n : ℕ) (_ : n = 2 ∨ n = 3) (p : ℝ[X]) (_ : p ∈ Tspace n) (_ : p ≠ 0), True :=
  ⟨2, Or.inl rfl, X, X_mem_Tspace_two, Polynomial.X_ne_zero, trivial⟩

theorem thm_II_1_nonvacuous :
    ∃ (n : ℕ) (_ : 2 ≤ n), True :=
  ⟨2, le_rfl, trivial⟩

theorem thm_II_2_a_nonvacuous :
    ∃ (n : ℕ) (_ : 2 ≤ n) (p : ℝ[X]) (_ : p ∈ Tspace n) (_ : p ≠ 0), True :=
  ⟨2, le_rfl, X, X_mem_Tspace_two, Polynomial.X_ne_zero, trivial⟩

theorem thm_II_2_a_cones_nonvacuous :
    ∃ (n : ℕ) (_ : 2 ≤ n) (j : ℕ) (_ : j ≤ n / 2), True :=
  ⟨2, le_rfl, 0, Nat.zero_le _, trivial⟩

theorem thm_II_2_b_nonvacuous :
    ∃ (n : ℕ) (_ : 2 ≤ n), True :=
  ⟨2, le_rfl, trivial⟩

theorem thm_II_3_a_nonvacuous :
    ∃ (n : ℕ) (_ : 2 ≤ n), True :=
  ⟨2, le_rfl, trivial⟩

theorem thm_II_3_a_connected_nonvacuous :
    ∃ (n : ℕ) (_ : 2 ≤ n), True :=
  ⟨2, le_rfl, trivial⟩

theorem thm_II_3_b_boundary_cones_nonvacuous :
    ∃ (n : ℕ) (_ : 2 ≤ n), True :=
  ⟨2, le_rfl, trivial⟩

theorem thm_II_3_b_odd_last_nonvacuous :
    ∃ (n : ℕ) (_ : 2 ≤ n) (_ : Odd n), True :=
  ⟨3, by decide, ⟨1, rfl⟩, trivial⟩

theorem thm_II_3_b_middle_nonvacuous :
    ∃ (n : ℕ) (_ : 2 ≤ n) (j : ℕ) (_ : 1 ≤ j) (_ : j < n / 2), True :=
  ⟨4, by decide, 1, le_rfl, by decide, trivial⟩

theorem thm_II_3_b_types_nonvacuous :
    ∃ (n : ℕ) (_ : 2 ≤ n) (j : ℕ) (_ : j ≤ n / 2), True :=
  ⟨2, le_rfl, 0, Nat.zero_le _, trivial⟩

theorem thm_II_4_a_nonvacuous :
    ∃ (q : ℕ) (_ : q.Prime) (_ : Odd q), True :=
  ⟨3, Nat.prime_three, ⟨1, rfl⟩, trivial⟩

theorem thm_II_4_b_exist_nonvacuous :
    ∃ (n : ℕ) (_ : 2 ≤ n), True :=
  ⟨2, le_rfl, trivial⟩

theorem thm_II_4_b_order_nonvacuous :
    ∃ (n : ℕ) (_ : 2 ≤ n) (d : ℕ) (_ : d ∣ n) (_ : 3 ≤ d), True :=
  ⟨3, by decide, 3, dvd_refl 3, le_rfl, trivial⟩

theorem thm_II_4_b_four_nonvacuous :
    ∃ (c : ℚ) (_ : 0 < c), True :=
  ⟨1, one_pos, trivial⟩

theorem thm_II_4_b_family_nonvacuous :
    ∃ (n : ℕ) (_ : 6 ≤ n) (_ : ¬ n.Prime) (d : ℕ)
      (_ : (Odd d ∧ d.Prime ∧ d ∣ n) ∨ (d = 4 ∧ 4 ∣ n ∧ 8 ≤ n)), True :=
  ⟨6, le_rfl, by decide, 3, Or.inl ⟨⟨1, rfl⟩, Nat.prime_three, by decide⟩, trivial⟩

theorem thm_II_4_b_single_ray_nonvacuous :
    ∃ (a : ℕ) (_ : 2 ≤ a), True :=
  ⟨2, le_rfl, trivial⟩

theorem thm_II_4_c_nonvacuous :
    ∃ (n : ℕ) (_ : 2 ≤ n), True :=
  ⟨2, le_rfl, trivial⟩

theorem thm_II_4_c_five_seven_nonvacuous :
    ∃ (n : ℕ) (_ : n = 5 ∨ n = 7), True :=
  ⟨5, Or.inl rfl, trivial⟩

theorem cor_II_4_1_nonvacuous :
    ∃ (n k : ℕ) (_ : 3 ≤ n) (_ : 1 ≤ k), True :=
  ⟨3, 1, le_rfl, le_rfl, trivial⟩

theorem cor_II_4_1_edges_nonvacuous :
    ∃ (_ : ℕ), True :=
  ⟨1, trivial⟩

theorem thm_III_1_a_nonvacuous :
    ∃ (n k : ℕ) (_ : 3 ≤ n) (_ : 1 ≤ k), True :=
  ⟨3, 1, le_rfl, le_rfl, trivial⟩

theorem thm_III_1_b_nonvacuous :
    ∃ (n k : ℕ) (_ : 3 ≤ n) (_ : 1 ≤ k), True :=
  ⟨3, 1, le_rfl, le_rfl, trivial⟩

/-- Theorem III.1(c) hypothesis-satisfiability witness at `n = 4, k = 1, r = 1`. -/
theorem thm_III_1_c_nonvacuous :
    ∃ (n k : ℕ) (_ : 3 ≤ n) (_ : 1 ≤ k) (r : ℕ) (_ : r < n)
      (_ : deltaR n k r = ⨅ r' : Fin n, deltaR n k r') (_ : Nat.Coprime r n)
      (_ : 0 < cotSum n k ((2 * π * r - π) / n))
      (_ : cotSum n k ((2 * π * r + π) / n) < 0), True := by
  refine ⟨4, 1, by decide, le_rfl, 1, by decide, ?_, Nat.coprime_one_left 4, ?_, ?_, trivial⟩
  · refine le_antisymm (le_iInf fun r' => ?_)
      (iInf_le (fun r' : Fin 4 => deltaR 4 1 r') ⟨1, by decide⟩)
    fin_cases r'
    · exact le_trans deltaR_four_one_one_le_one
        (le_trans (EReal.coe_le_coe_iff.mpr (by norm_num : (1 : ℝ) ≤ 3))
          three_le_deltaR_four_one_zero)
    · exact le_rfl
    · exact le_trans deltaR_four_one_one_le_one one_le_deltaR_four_one_two
    · exact deltaR_four_one_one_eq_three.le
  · rw [show (2 * π * (1 : ℕ) - π) / (4 : ℕ) = π / 4 by push_cast; ring, cotSum_four_one_eq]
    rw [show π / 4 / 2 = π / 8 by ring, Real.cot_eq_cos_div_sin, Real.cot_eq_cos_div_sin]
    have h1 : 0 < Real.cos (π / 8) / Real.sin (π / 8) :=
      div_pos (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩)
        (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]))
    have h2 : 0 < Real.cos (π / 4) / Real.sin (π / 4) := by
      rw [Real.cos_pi_div_four, Real.sin_pi_div_four]
      have hne : Real.sqrt 2 / 2 ≠ 0 := by positivity
      rw [div_self hne]; exact one_pos
    linarith
  · rw [show (2 * π * (1 : ℕ) + π) / (4 : ℕ) = 3 * π / 4 by push_cast; ring, cotSum_four_one_eq]
    rw [show 3 * π / 4 / 2 = 3 * π / 8 by ring, Real.cot_eq_cos_div_sin, Real.cot_eq_cos_div_sin]
    have hcot34 : Real.cos (3 * π / 4) / Real.sin (3 * π / 4) = -1 := by
      rw [show 3 * π / 4 = π - π / 4 by ring, Real.cos_pi_sub, Real.sin_pi_sub,
        Real.cos_pi_div_four, Real.sin_pi_div_four]
      have hne : Real.sqrt 2 / 2 ≠ 0 := by positivity
      rw [neg_div, div_self hne]
    have hsin38 : 0 < Real.sin (3 * π / 8) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
    have hcot38 : Real.cos (3 * π / 8) / Real.sin (3 * π / 8) < 1 := by
      rw [div_lt_one hsin38, ← Real.sin_pi_div_two_sub]
      exact Real.sin_lt_sin_of_lt_of_le_pi_div_two
        (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
    linarith

theorem thm_III_2_i_nonvacuous :
    ∃ (p : ℕ) (_ : p.Prime) (_ : 17 ≤ p), True :=
  ⟨17, by norm_num, le_rfl, trivial⟩

theorem thm_III_2_ii_nonvacuous :
    ∃ (p : ℕ) (_ : p ∈ ({3, 5, 7, 11, 13} : Finset ℕ)), True :=
  ⟨3, by decide, trivial⟩

theorem thm_III_2_i_ii_nonvacuous :
    ∃ (p : ℕ) (_ : p.Prime) (_ : 3 ≤ p), True :=
  ⟨3, Nat.prime_three, le_rfl, trivial⟩

theorem thm_III_2_iv_nonvacuous :
    ∃ (p : ℕ) (_ : p.Prime) (_ : 3 ≤ p) (_ : p ≤ 31), True :=
  ⟨3, Nat.prime_three, le_rfl, by decide, trivial⟩

theorem thm_III_3_nonvacuous :
    ∃ (k m : ℕ) (_ : 2 ≤ k) (_ : 2 ≤ m), True :=
  ⟨2, 2, le_rfl, le_rfl, trivial⟩

theorem thm_III_3_limsup_nonvacuous :
    ∃ (k : ℕ) (_ : 1 ≤ k), True :=
  ⟨1, le_rfl, trivial⟩

end MandelRobinsBoundingErrorAndExactness
