/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import MandelRobinsBoundingErrorAndExactness.Core.BasicDefs

set_option autoImplicit false

/-! Cosine reduction (Lemma I.1). This module develops `liftEven`, `tNode0` and `Dn`.
`Core.CircleAndCube` continues with `cosPoly`, root-tuple compactness, `thm_II_1`, `def_cn_il_be`
and `def_il_interlace_formula`. -/

@[expose] public noncomputable section

namespace MandelRobinsBoundingErrorAndExactness

open Polynomial Real Filter Topology

/-! ## Section 1: The palindromic cosine lift `liftEven` and unit-circle evaluations -/

/-- For a real polynomial `Q` of degree `≤ m`, `liftEven m Q` is the palindromic polynomial
of degree `≤ 2m` satisfying `(liftEven m Q)(e^{iθ}) = e^{i m θ} Q(cos θ)`. -/
def liftEven (m : ℕ) (Q : ℝ[X]) : ℝ[X] :=
  ∑ k ∈ Finset.range (m + 1), C (Q.coeff k / (2 : ℝ) ^ k) * (X ^ (m - k) * (X ^ 2 + 1) ^ k)

lemma liftEven_add (m : ℕ) (P Q : ℝ[X]) :
    liftEven m (P + Q) = liftEven m P + liftEven m Q := by
  unfold liftEven
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [coeff_add, add_div, map_add, add_mul]

lemma liftEven_sub (m : ℕ) (P Q : ℝ[X]) :
    liftEven m (P - Q) = liftEven m P - liftEven m Q := by
  unfold liftEven
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [coeff_sub, sub_div, map_sub, sub_mul]

lemma liftEven_C_mul (m : ℕ) (a : ℝ) (Q : ℝ[X]) :
    liftEven m (C a * Q) = C a * liftEven m Q := by
  unfold liftEven
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [coeff_C_mul, mul_div_assoc, map_mul, mul_assoc]

lemma liftEven_zero (m : ℕ) : liftEven m 0 = 0 := by
  unfold liftEven; simp

lemma exp_sq_add_one (θ : ℝ) :
    Complex.exp (↑θ * Complex.I) ^ 2 + 1 =
      2 * Complex.exp (↑θ * Complex.I) * (Real.cos θ : ℂ) := by
  have h1 : Complex.exp (↑θ * Complex.I) ^ 2 = Complex.exp (↑(2 * θ) * Complex.I) := by
    rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have h2 : Complex.exp (↑θ * Complex.I) * Complex.exp (↑(-θ) * Complex.I) = 1 := by
    rw [← Complex.exp_add]
    have : (↑θ * Complex.I + ↑(-θ) * Complex.I : ℂ) = 0 := by push_cast; ring
    rw [this, Complex.exp_zero]
  have hcos : (2 * (Real.cos θ : ℂ)) =
      Complex.exp (↑θ * Complex.I) + Complex.exp (↑(-θ) * Complex.I) := by
    apply Complex.ext
    · rw [Complex.add_re, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_re,
          Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, Complex.ofReal_re,
          Complex.ofReal_im, Real.cos_neg]; ring
    · rw [Complex.add_im, Complex.exp_ofReal_mul_I_im, Complex.exp_ofReal_mul_I_im,
          Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat, Complex.ofReal_re,
          Complex.ofReal_im, Real.sin_neg]; ring
  calc Complex.exp (↑θ * Complex.I) ^ 2 + 1
      = Complex.exp (↑θ * Complex.I) * (Complex.exp (↑θ * Complex.I) +
          Complex.exp (↑(-θ) * Complex.I)) := by
        rw [mul_add, ← sq, h2]
    _ = Complex.exp (↑θ * Complex.I) * (2 * (Real.cos θ : ℂ)) := by rw [← hcos]
    _ = 2 * Complex.exp (↑θ * Complex.I) * (Real.cos θ : ℂ) := by ring

lemma exp_quad_factor (u θ : ℝ) :
    aeval (Complex.exp (↑θ * Complex.I)) (X ^ 2 - C (2 * u) * X + 1 : ℝ[X]) =
      2 * Complex.exp (↑θ * Complex.I) * ((Real.cos θ - u : ℝ) : ℂ) := by
  simp only [map_add, map_sub, map_mul, map_pow, aeval_X, aeval_C, map_one]
  have h := exp_sq_add_one θ
  have h2 : (algebraMap ℝ ℂ) 2 = (2 : ℂ) := by simp
  have hu : (algebraMap ℝ ℂ) u = (u : ℂ) := rfl
  rw [h2, hu, Complex.ofReal_sub]
  linear_combination h

lemma exp_add_one_factor (θ : ℝ) :
    aeval (Complex.exp (↑θ * Complex.I)) (X + 1 : ℝ[X]) =
      2 * (Real.cos (θ / 2) : ℂ) * Complex.exp (↑(θ / 2) * Complex.I) := by
  simp only [map_add, aeval_X, map_one]
  have hsq : Complex.exp (↑(θ / 2) * Complex.I) ^ 2 = Complex.exp (↑θ * Complex.I) := by
    rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  rw [← hsq, exp_sq_add_one (θ / 2)]
  ring

/-- Unit-circle evaluation of `liftEven m Q` for any `Q` of degree `≤ m`. -/
lemma aeval_exp_liftEven {m : ℕ} {Q : ℝ[X]} (hdeg : Q.natDegree ≤ m) (θ : ℝ) :
    aeval (Complex.exp (↑θ * Complex.I)) (liftEven m Q) =
      Complex.exp (↑(m * θ) * Complex.I) * ((Q.eval (Real.cos θ) : ℝ) : ℂ) := by
  unfold liftEven
  rw [map_sum]
  have hterm : ∀ k ∈ Finset.range (m + 1),
      aeval (Complex.exp (↑θ * Complex.I))
        (C (Q.coeff k / (2 : ℝ) ^ k) * (X ^ (m - k) * (X ^ 2 + 1) ^ k)) =
      Complex.exp (↑(m * θ) * Complex.I) * ((Q.coeff k * Real.cos θ ^ k : ℝ) : ℂ) := by
    intro k hk
    rw [Finset.mem_range] at hk
    simp only [map_mul, map_pow, map_add, aeval_C, aeval_X, map_one]
    rw [exp_sq_add_one θ]
    have hpow : Complex.exp (↑θ * Complex.I) ^ (m - k) *
        (2 * Complex.exp (↑θ * Complex.I) * (Real.cos θ : ℂ)) ^ k =
        (2 : ℂ) ^ k * Complex.exp (↑(m * θ) * Complex.I) * (Real.cos θ : ℂ) ^ k := by
      have hexp : Complex.exp (↑θ * Complex.I) ^ (m - k) * Complex.exp (↑θ * Complex.I) ^ k =
          Complex.exp (↑(m * θ) * Complex.I) := by
        rw [← pow_add, show m - k + k = m by omega, ← Complex.exp_nat_mul]
        congr 1; push_cast; ring
      rw [mul_pow, mul_pow]
      linear_combination (2 : ℂ) ^ k * (Real.cos θ : ℂ) ^ k * hexp
    rw [hpow]
    change (↑(Q.coeff k / (2 : ℝ) ^ k) : ℂ) * _ = _
    have h2 : ((2 : ℂ) ^ k) ≠ 0 := pow_ne_zero k two_ne_zero
    push_cast
    field_simp
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  congr 1
  rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hdeg)]
  push_cast
  rfl

/-- Two polynomials in `ℝ[X]` that agree at `e^{iθ}` for all `θ ∈ ℝ` are equal. -/
lemma eq_of_aeval_exp_eq {f g : ℝ[X]}
    (h : ∀ θ : ℝ, aeval (Complex.exp (↑θ * Complex.I)) f =
      aeval (Complex.exp (↑θ * Complex.I)) g) : f = g := by
  by_contra hne
  set d : ℝ[X] := f - g
  have hd0 : d ≠ 0 := sub_ne_zero.mpr hne
  set dc : ℂ[X] := d.map (algebraMap ℝ ℂ)
  have hdc0 : dc ≠ 0 := by
    intro hz; exact hd0 ((Polynomial.map_eq_zero_iff (algebraMap ℝ ℂ).injective).mp hz)
  set N : ℕ := dc.natDegree + 1
  have hN : 0 < N := Nat.succ_pos _
  have hsub : (Finset.range N).image (fun r => theta N ^ r) ⊆ dc.roots.toFinset := by
    intro z hz
    rw [Finset.mem_image] at hz
    rcases hz with ⟨r, _, rfl⟩
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hdc0, Polynomial.IsRoot]
    have heval : dc.eval (theta N ^ r) = aeval (theta N ^ r) d := by
      dsimp only [dc]; rw [Polynomial.eval_map, Polynomial.aeval_def]
    rw [heval, theta_pow_eq]
    simp only [d, map_sub, h, sub_self]
  have hcard1 : ((Finset.range N).image (fun r => theta N ^ r)).card = N := by
    rw [Finset.card_image_of_injOn (theta_pow_injOn hN), Finset.card_range]
  have hcard2 : dc.roots.toFinset.card ≤ dc.natDegree :=
    le_trans (Multiset.toFinset_card_le _) (Polynomial.card_roots' dc)
  have hle := Finset.card_le_card hsub
  omega

/-- Product of quadratic factors `∏ (x^2 - 2 u_i x + 1)` equals `liftEven m (2^m ∏ (x - u_i))`. -/
lemma prod_quad_eq_liftEven {m : ℕ} (u : Fin m → ℝ) :
    ∏ i : Fin m, (X ^ 2 - C (2 * u i) * X + 1 : ℝ[X]) =
      liftEven m (C ((2 : ℝ) ^ m) * ∏ i : Fin m, (X - C (u i))) := by
  have hdeg : (C ((2 : ℝ) ^ m) * ∏ i : Fin m, (X - C (u i) : ℝ[X])).natDegree ≤ m := by
    calc (C ((2 : ℝ) ^ m) * ∏ i : Fin m, (X - C (u i) : ℝ[X])).natDegree
        ≤ (∏ i : Fin m, (X - C (u i) : ℝ[X])).natDegree := natDegree_C_mul_le _ _
      _ ≤ ∑ i : Fin m, (X - C (u i) : ℝ[X]).natDegree := natDegree_prod_le _ _
      _ = ∑ _i : Fin m, 1 := Finset.sum_congr rfl fun _ _ => natDegree_X_sub_C _
      _ = m := by simp
  apply eq_of_aeval_exp_eq
  intro θ
  rw [map_prod, aeval_exp_liftEven hdeg θ]
  simp_rw [exp_quad_factor]
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin]
  rw [eval_mul, eval_C, eval_prod]
  simp only [eval_sub, eval_X, eval_C]
  rw [← Complex.exp_nat_mul]
  push_cast
  have harg : (m : ℂ) * ((θ : ℂ) * Complex.I) = ((m : ℂ) * (θ : ℂ)) * Complex.I := by ring
  rw [harg]
  ring

/-! ## Section 2: `liftEven` maps degree `< m` into `Tspace (2m)` (and `(X+1)*liftEven` into `Tspace (2m+1)`) -/

private lemma coeff_X_pow_mul_Xsq_add_one_pow_symm (m k j : ℕ) (hk : k ≤ m) (hj : j ≤ 2 * m) :
    (X ^ (m - k) * (X ^ 2 + 1 : ℝ[X]) ^ k).coeff j =
      (X ^ (m - k) * (X ^ 2 + 1 : ℝ[X]) ^ k).coeff (2 * m - j) := by
  induction k generalizing m j with
  | zero =>
    simp only [Nat.sub_zero, pow_zero, mul_one, coeff_X_pow]
    by_cases h : j = m
    · subst h; simp [show 2 * j - j = j by omega]
    · simp [h, show 2 * m - j ≠ m by omega]
  | succ k ih =>
    have hm1 : 1 ≤ m := by omega
    have hsplit : (X ^ (m - (k + 1)) * (X ^ 2 + 1 : ℝ[X]) ^ (k + 1)) =
        (X ^ ((m - 1) - k) * (X ^ 2 + 1 : ℝ[X]) ^ k) * (X ^ 2 + 1) := by
      have : m - (k + 1) = (m - 1) - k := by omega
      rw [this, pow_succ]; ring
    rw [hsplit]
    set g : ℝ[X] := X ^ ((m - 1) - k) * (X ^ 2 + 1) ^ k
    have hg_deg : g.natDegree ≤ 2 * (m - 1) := by
      have h1 : ((X ^ 2 + 1 : ℝ[X]) ^ k).natDegree ≤ 2 * k := by
        calc ((X ^ 2 + 1 : ℝ[X]) ^ k).natDegree
            ≤ k * (X ^ 2 + 1 : ℝ[X]).natDegree := natDegree_pow_le
          _ = k * 2 := by
            have : (1 : ℝ[X]).natDegree < (X ^ 2 : ℝ[X]).natDegree := by
              rw [natDegree_one, natDegree_X_pow]; omega
            rw [natDegree_add_eq_left_of_natDegree_lt this, natDegree_X_pow]
          _ = 2 * k := by ring
      calc g.natDegree
          ≤ (X ^ ((m - 1) - k) : ℝ[X]).natDegree + ((X ^ 2 + 1 : ℝ[X]) ^ k).natDegree :=
            natDegree_mul_le
        _ ≤ ((m - 1) - k) + 2 * k := by rw [natDegree_X_pow]; omega
        _ ≤ 2 * (m - 1) := by omega
    have hg_coeff : ∀ r, (g * (X ^ 2 + 1 : ℝ[X])).coeff r =
        (if 2 ≤ r then g.coeff (r - 2) else 0) + g.coeff r := by
      intro r
      rw [mul_add, mul_one, coeff_add, coeff_mul_X_pow']
    rw [hg_coeff j, hg_coeff (2 * m - j)]
    have hsym : ∀ r, r ≤ 2 * (m - 1) → g.coeff r = g.coeff (2 * (m - 1) - r) :=
      fun r hr => ih (m - 1) r (by omega) hr
    have hzero : ∀ r, 2 * (m - 1) < r → g.coeff r = 0 :=
      fun r hr => coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hg_deg hr)
    by_cases hj2 : 2 ≤ j <;> by_cases hjtop : j ≤ 2 * (m - 1)
    · have h1 : 2 ≤ 2 * m - j := by omega
      have h2 : 2 * m - j - 2 = 2 * (m - 1) - j := by omega
      have h3 : 2 * (m - 1) - (j - 2) = 2 * m - j := by omega
      rw [ite_eq_left_iff.mpr (fun h => absurd hj2 h),
          ite_eq_left_iff.mpr (fun h => absurd h1 h),
          h2, hsym j hjtop, hsym (j - 2) (by omega), h3, add_comm]
    · have h1 : ¬ 2 ≤ 2 * m - j := by omega
      have h2 : 2 * (m - 1) < j := by omega
      have h3 : 2 * (m - 1) - (j - 2) = 2 * m - j := by omega
      rw [ite_eq_left_iff.mpr (fun h => absurd hj2 h),
          ite_eq_right_iff.mpr (fun h => absurd h h1),
          hzero j h2, zero_add, add_zero, hsym (j - 2) (by omega), h3]
    · have h1 : 2 ≤ 2 * m - j := by omega
      have h2 : 2 * m - j - 2 = 2 * (m - 1) - j := by omega
      have h3 : 2 * (m - 1) < 2 * m - j := by omega
      rw [ite_eq_right_iff.mpr (fun h => absurd h hj2),
          ite_eq_left_iff.mpr (fun h => absurd h1 h),
          h2, hzero (2 * m - j) h3, zero_add, add_zero, hsym j (by omega)]
    · have hjm : 2 * m - j = j := by omega
      rw [hjm]

private lemma liftEven_term_mem_Tspace_even {m k : ℕ} (hk : k < m) :
    (X ^ (m - k) * (X ^ 2 + 1 : ℝ[X]) ^ k) ∈ Tspace (2 * m) := by
  have hdeg : (X ^ (m - k) * (X ^ 2 + 1 : ℝ[X]) ^ k).natDegree < 2 * m := by
    have h1 : ((X ^ 2 + 1 : ℝ[X]) ^ k).natDegree ≤ 2 * k := by
      calc ((X ^ 2 + 1 : ℝ[X]) ^ k).natDegree
          ≤ k * (X ^ 2 + 1 : ℝ[X]).natDegree := natDegree_pow_le
        _ = k * 2 := by
          have : (1 : ℝ[X]).natDegree < (X ^ 2 : ℝ[X]).natDegree := by
            rw [natDegree_one, natDegree_X_pow]; omega
          rw [natDegree_add_eq_left_of_natDegree_lt this, natDegree_X_pow]
        _ = 2 * k := by ring
    calc (X ^ (m - k) * (X ^ 2 + 1 : ℝ[X]) ^ k).natDegree
        ≤ (X ^ (m - k) : ℝ[X]).natDegree + ((X ^ 2 + 1 : ℝ[X]) ^ k).natDegree := natDegree_mul_le
      _ ≤ (m - k) + 2 * k := by rw [natDegree_X_pow]; omega
      _ < 2 * m := by omega
  refine ⟨fun j hj => ?_, fun j _ hj2 =>
    coeff_X_pow_mul_Xsq_add_one_pow_symm m k j (le_of_lt hk) (le_of_lt hj2)⟩
  rcases hj with rfl | hj
  · rw [coeff_zero_eq_eval_zero, eval_mul, eval_pow, eval_X, zero_pow (by omega), zero_mul]
  · exact coeff_eq_zero_of_natDegree_lt (lt_of_lt_of_le hdeg hj)

private lemma mul_X_add_one_mem_Tspace_odd {m : ℕ} {f : ℝ[X]} (hf : f ∈ Tspace (2 * m)) :
    (X + 1) * f ∈ Tspace (2 * m + 1) := by
  have hcoeff : ∀ j, ((X + 1) * f).coeff j = (if 1 ≤ j then f.coeff (j - 1) else 0) + f.coeff j := by
    intro j
    cases j with
    | zero => simp [add_mul]
    | succ j => simp [add_mul, Polynomial.coeff_X_mul]
  refine ⟨fun j hj => ?_, fun j hj1 hj2 => ?_⟩
  · rw [hcoeff]
    rcases hj with rfl | hj
    · simp [Tspace_coeff_zero hf]
    · have h1 : 2 * m ≤ j - 1 := by omega
      have h2 : 2 * m ≤ j := by omega
      simp [Tspace_coeff_eq_zero_of_ge hf h1, Tspace_coeff_eq_zero_of_ge hf h2]
  · rw [hcoeff j, hcoeff (2 * m + 1 - j)]
    have h1 : 1 ≤ 2 * m + 1 - j := by omega
    rw [ite_eq_left_iff.mpr (fun h => absurd hj1 h),
        ite_eq_left_iff.mpr (fun h => absurd h1 h)]
    have hs1 := Tspace_symm_le hf (show j - 1 ≤ 2 * m by omega)
    have hs2 := Tspace_symm_le hf (show j ≤ 2 * m by omega)
    have he1 : 2 * m - (j - 1) = 2 * m + 1 - j := by omega
    have he2 : 2 * m - j = 2 * m + 1 - j - 1 := by omega
    rw [hs1, hs2, he1, he2, add_comm]

/-- For `Q` of degree `< n / 2`, `(X + 1)^{n % 2} * liftEven (n / 2) Q ∈ Tspace n`. -/
lemma liftTspace_mem {n : ℕ} (_hn : 2 ≤ n) {Q : ℝ[X]} (hdeg : Q.natDegree < n / 2) :
    (X + 1) ^ (n % 2) * liftEven (n / 2) Q ∈ Tspace n := by
  set m : ℕ := n / 2
  have heven : liftEven m Q ∈ Tspace (2 * m) := by
    unfold liftEven
    apply Tspace_sum
    intro k hk
    rw [Finset.mem_range] at hk
    by_cases hlt : k < m
    · exact Tspace_C_mul _ (liftEven_term_mem_Tspace_even hlt)
    · have hk_eq : k = m := by omega
      have hq0 : Q.coeff k = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
      rw [hq0, zero_div, map_zero, zero_mul]
      exact zero_mem_Tspace_core _
  rcases Nat.even_or_odd n with ⟨r, hr⟩ | ⟨r, hr⟩
  · have hmod : n % 2 = 0 := by omega
    have h2m : 2 * m = n := by omega
    rw [hmod, pow_zero, one_mul, ← h2m]
    exact heven
  · have hmod : n % 2 = 1 := by omega
    have h2m : 2 * m + 1 = n := by omega
    rw [hmod, pow_one, ← h2m]
    exact mul_X_add_one_mem_Tspace_odd heven

/-! ## Section 3: Explicit `tNode0`, `Dn`, and factorization of `X^n + 1` -/

/-- The `m = ⌊n/2⌋` roots `t_1 < ⋯ < t_m` of `D_n(u)`, 0-indexed as `i : Fin (n/2)`. -/
def tNode0 (n : ℕ) (i : Fin (n / 2)) : ℝ :=
  Real.cos ((2 * (n / 2 - 1 - i.1 : ℕ) + 1 : ℕ) * π / n)

/-- The denominator polynomial `D_n(u) = 2^m ∏_{i=0}^{m-1} (u - t_i)`. -/
def Dn (n : ℕ) : ℝ[X] :=
  C ((2 : ℝ) ^ (n / 2)) * ∏ i : Fin (n / 2), (X - C (tNode0 n i))

lemma tNode0_strictMono {n : ℕ} (hn : 2 ≤ n) : StrictMono (tNode0 n) := by
  intro i j hij
  unfold tNode0
  have hn_pos : (0 : ℝ) < n := by positivity
  have hi := i.2
  have hj := j.2
  apply Real.strictAntiOn_cos
  · constructor
    · positivity
    · rw [div_le_iff₀ hn_pos]
      have : ((2 * (n / 2 - 1 - j.1) + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast (by omega : 2 * (n / 2 - 1 - j.1) + 1 ≤ n)
      nlinarith [Real.pi_pos]
  · constructor
    · positivity
    · rw [div_le_iff₀ hn_pos]
      have : ((2 * (n / 2 - 1 - i.1) + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast (by omega : 2 * (n / 2 - 1 - i.1) + 1 ≤ n)
      nlinarith [Real.pi_pos]
  · apply div_lt_div_of_pos_right _ hn_pos
    have : ((2 * (n / 2 - 1 - j.1) + 1 : ℕ) : ℝ) < ((2 * (n / 2 - 1 - i.1) + 1 : ℕ) : ℝ) := by
      exact_mod_cast (show 2 * (n / 2 - 1 - j.1) + 1 < 2 * (n / 2 - 1 - i.1) + 1 by omega)
    nlinarith [Real.pi_pos]

lemma tNode0_mem_Ioo {n : ℕ} (hn : 2 ≤ n) (i : Fin (n / 2)) :
    tNode0 n i ∈ Set.Ioo (-1 : ℝ) 1 := by
  unfold tNode0
  have hn_pos : (0 : ℝ) < n := by positivity
  have hi := i.2
  have hpos : 0 < ((2 * (n / 2 - 1 - i.1) + 1 : ℕ) : ℝ) * π / n := by positivity
  have hlt : ((2 * (n / 2 - 1 - i.1) + 1 : ℕ) : ℝ) * π / n < π := by
    rw [div_lt_iff₀ hn_pos]
    have : ((2 * (n / 2 - 1 - i.1) + 1 : ℕ) : ℝ) < n := by
      exact_mod_cast (show 2 * (n / 2 - 1 - i.1) + 1 < n by omega)
    nlinarith [Real.pi_pos]
  constructor
  · rw [← Real.cos_pi]
    exact Real.strictAntiOn_cos ⟨le_of_lt hpos, le_of_lt hlt⟩ ⟨le_of_lt Real.pi_pos, le_rfl⟩ hlt
  · rw [← Real.cos_zero]
    exact Real.strictAntiOn_cos ⟨le_rfl, le_of_lt Real.pi_pos⟩ ⟨le_of_lt hpos, le_of_lt hlt⟩ hpos

lemma quad_monic (u : ℝ) : (X ^ 2 - C (2 * u) * X + 1 : ℝ[X]).Monic := by
  have h1 : (X ^ 2 - C (2 * u) * X + 1 : ℝ[X]) = X ^ 2 + (-C (2 * u) * X + 1) := by ring
  rw [h1]
  apply Polynomial.monic_X_pow_add
  have hdeg1 : (-C (2 * u) * X : ℝ[X]).degree ≤ 1 := by
    rw [neg_mul, degree_neg]; exact degree_C_mul_X_le (2 * u)
  have hdeg2 : (1 : ℝ[X]).degree ≤ 1 := by simp
  exact lt_of_le_of_lt (degree_add_le _ _)
    (max_lt (lt_of_le_of_lt hdeg1 (by decide)) (lt_of_le_of_lt hdeg2 (by decide)))

lemma quad_natDegree (u : ℝ) : (X ^ 2 - C (2 * u) * X + 1 : ℝ[X]).natDegree = 2 := by
  have h1 : (X ^ 2 - C (2 * u) * X + 1 : ℝ[X]) = X ^ 2 + (1 - C (2 * u) * X) := by ring
  rw [h1, natDegree_add_eq_left_of_natDegree_lt]
  · exact natDegree_X_pow 2
  · rw [natDegree_X_pow]
    have hd1 : (1 : ℝ[X]).natDegree ≤ 1 := by simp
    have hd2 : (C (2 * u) * X : ℝ[X]).natDegree ≤ 1 := le_trans (natDegree_C_mul_le _ _) (by simp)
    exact lt_of_le_of_lt (natDegree_sub_le _ _) (by omega)

lemma X_pow_add_one_eq_prod {n : ℕ} (hn : 2 ≤ n) :
    (X ^ n + 1 : ℝ[X]) = (X + 1) ^ (n % 2) * ∏ i : Fin (n / 2), (X ^ 2 - C (2 * tNode0 n i) * X + 1) := by
  set lhs : ℝ[X] := X ^ n + 1
  set rhs : ℝ[X] := (X + 1) ^ (n % 2) * ∏ i : Fin (n / 2), (X ^ 2 - C (2 * tNode0 n i) * X + 1)
  have hlhs_monic : lhs.Monic := by
    apply Polynomial.monic_X_pow_add_C; omega
  have hX1_monic : (X + 1 : ℝ[X]).Monic := by
    simpa [map_one] using Polynomial.monic_X_add_C (1 : ℝ)
  have hprod_monic : (∏ i : Fin (n / 2), (X ^ 2 - C (2 * tNode0 n i) * X + 1 : ℝ[X])).Monic :=
    Polynomial.monic_prod_of_monic _ _ (fun i _ => quad_monic (tNode0 n i))
  have hrhs_monic : rhs.Monic := (hX1_monic.pow _).mul hprod_monic
  have hlhs_deg : lhs.natDegree = n := by
    have h1 : (1 : ℝ[X]).natDegree < (X ^ n : ℝ[X]).natDegree := by
      rw [natDegree_one, natDegree_X_pow]; omega
    rw [natDegree_add_eq_left_of_natDegree_lt h1, natDegree_X_pow]
  have hrhs_deg : rhs.natDegree = n := by
    have hX1_deg : (X + 1 : ℝ[X]).natDegree = 1 := by
      simp
    dsimp only [rhs]
    rw [Polynomial.Monic.natDegree_mul (hX1_monic.pow _) hprod_monic,
        Polynomial.Monic.natDegree_pow hX1_monic, hX1_deg, mul_one,
        Polynomial.natDegree_prod_of_monic _ _ (fun i _ => quad_monic (tNode0 n i))]
    simp_rw [quad_natDegree]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    omega
  by_contra hne
  set diff : ℝ[X] := lhs - rhs
  have hdiff0 : diff ≠ 0 := sub_ne_zero.mpr hne
  have hdiff_deg : diff.natDegree < n := by
    have hcoeff_n : diff.coeff n = 0 := by
      simp only [diff, coeff_sub]
      have h1 : lhs.coeff n = 1 := by rw [← hlhs_deg]; exact hlhs_monic.leadingCoeff
      have h2 : rhs.coeff n = 1 := by rw [← hrhs_deg]; exact hrhs_monic.leadingCoeff
      linarith
    have hle : diff.natDegree ≤ n :=
      le_trans (natDegree_sub_le _ _) (max_le (le_of_eq hlhs_deg) (le_of_eq hrhs_deg))
    by_contra hge
    have heq : diff.natDegree = n := by omega
    have hlc : diff.coeff diff.natDegree ≠ 0 := leadingCoeff_ne_zero.mpr hdiff0
    rw [heq] at hlc
    exact hlc hcoeff_n
  set dc : ℂ[X] := diff.map (algebraMap ℝ ℂ)
  have hdc0 : dc ≠ 0 := by
    intro hz; exact hdiff0 ((Polynomial.map_eq_zero_iff (algebraMap ℝ ℂ).injective).mp hz)
  let ζ : ℕ → ℂ := fun j => Complex.exp (↑((2 * j + 1 : ℕ) * π / n) * Complex.I)
  have hζ_inj : Set.InjOn ζ (Finset.range n : Set ℕ) := by
    intro a ha b hb hab
    simp only [Finset.coe_range, Set.mem_Iio] at ha hb
    dsimp only [ζ] at hab
    rw [Complex.exp_eq_exp_iff_exists_int] at hab
    rcases hab with ⟨k, hk⟩
    have him := congr_arg Complex.im hk
    simp only [Complex.add_im, Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero, zero_mul, sub_zero,
      Complex.intCast_re, Complex.intCast_im, Complex.re_ofNat, Complex.im_ofNat] at him
    have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hpi : (π : ℝ) ≠ 0 := Real.pi_ne_zero
    have hdiff_r : ((2 * a + 1 : ℕ) : ℝ) - ((2 * b + 1 : ℕ) : ℝ) = (k : ℝ) * (2 * (n : ℝ)) := by
      have h1 : (((2 * a + 1 : ℕ) : ℝ) - ((2 * b + 1 : ℕ) : ℝ)) / (n : ℝ) = (k : ℝ) * 2 := by
        have : π * ((((2 * a + 1 : ℕ) : ℝ) - ((2 * b + 1 : ℕ) : ℝ)) / (n : ℝ)) =
            π * ((k : ℝ) * 2) := by linear_combination him
        exact mul_left_cancel₀ hpi this
      have := (div_eq_iff hn').mp h1
      linarith
    have hdiff_z : (a : ℤ) - (b : ℤ) = k * (n : ℤ) := by
      have : (2 * (a : ℤ) + 1) - (2 * (b : ℤ) + 1) = k * (2 * (n : ℤ)) := by
        exact_mod_cast hdiff_r
      linarith
    have ha_z : (a : ℤ) < (n : ℤ) := by exact_mod_cast ha
    have hb_z : (b : ℤ) < (n : ℤ) := by exact_mod_cast hb
    have hk0 : k = 0 := by nlinarith
    rw [hk0, zero_mul] at hdiff_z
    omega
  have hζ_root : ∀ j ∈ Finset.range n, aeval (ζ j) diff = 0 := by
    intro j hj
    rw [Finset.mem_range] at hj
    simp only [diff, map_sub]
    have hlhs_val : aeval (ζ j) lhs = 0 := by
      simp only [lhs, map_add, map_pow, aeval_X, map_one, ζ, ← Complex.exp_nat_mul]
      have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have harg : (n : ℂ) * (↑((2 * j + 1 : ℕ) * π / n) * Complex.I) =
          (2 * (j : ℂ)) * (π : ℂ) * Complex.I + (π : ℂ) * Complex.I := by
        push_cast; field_simp
      rw [harg, Complex.exp_add, Complex.exp_pi_mul_I]
      have h1 : Complex.exp ((2 * (j : ℂ)) * (π : ℂ) * Complex.I) = 1 := by
        rw [show (2 * (j : ℂ)) * (π : ℂ) * Complex.I = (j : ℕ) * (2 * (π : ℂ) * Complex.I) by ring,
            Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow]
      rw [h1]; ring
    have hrhs_val : aeval (ζ j) rhs = 0 := by
      dsimp only [rhs]
      rw [map_mul, map_pow, map_prod]
      by_cases hj_mid : 2 * j + 1 = n
      · have hmod : n % 2 = 1 := by omega
        rw [hmod, pow_one, map_add, aeval_X, map_one]
        have harg : (↑((2 * j + 1 : ℕ) * π / n) : ℂ) * Complex.I = (π : ℂ) * Complex.I := by
          rw [hj_mid]
          have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          rw [show ((n : ℝ) * π / (n : ℝ)) = π by field_simp]
        rw [show ζ j = -1 by dsimp only [ζ]; rw [harg]; exact Complex.exp_pi_mul_I]
        ring
      · have h_exists : ∃ i : Fin (n / 2), Real.cos ((2 * j + 1 : ℕ) * π / n) = tNode0 n i := by
          by_cases hlt : j < n / 2
          · refine ⟨⟨n / 2 - 1 - j, by omega⟩, ?_⟩
            unfold tNode0
            have heq : 2 * (n / 2 - 1 - (n / 2 - 1 - j)) + 1 = 2 * j + 1 := by omega
            rw [heq]
          · refine ⟨⟨j - (n - n / 2), by omega⟩, ?_⟩
            unfold tNode0
            have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
            have hsum : ((2 * j + 1 : ℕ) : ℝ) * π / (n : ℝ) +
                ((2 * (n / 2 - 1 - (j - (n - n / 2))) + 1 : ℕ) : ℝ) * π / (n : ℝ) = 2 * π := by
              have hnat : (2 * j + 1) + (2 * (n / 2 - 1 - (j - (n - n / 2))) + 1) = 2 * n := by omega
              have hcast : ((2 * j + 1 : ℕ) : ℝ) +
                  ((2 * (n / 2 - 1 - (j - (n - n / 2))) + 1 : ℕ) : ℝ) = 2 * (n : ℝ) := by
                exact_mod_cast hnat
              field_simp; linarith
            rw [show ((2 * j + 1 : ℕ) : ℝ) * π / (n : ℝ) =
                2 * π - ((2 * (n / 2 - 1 - (j - (n - n / 2))) + 1 : ℕ) : ℝ) * π / (n : ℝ) by linarith,
                Real.cos_two_pi_sub]
        rcases h_exists with ⟨i, hi⟩
        have hfac0 : aeval (ζ j) (X ^ 2 - C (2 * tNode0 n i) * X + 1 : ℝ[X]) = 0 := by
          dsimp only [ζ]
          rw [exp_quad_factor, hi, sub_self, Complex.ofReal_zero, mul_zero]
        have hprod0 : ∏ k : Fin (n / 2), aeval (ζ j) (X ^ 2 - C (2 * tNode0 n k) * X + 1 : ℝ[X]) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ i) hfac0
        rw [hprod0, mul_zero]
    rw [hlhs_val, hrhs_val, sub_self]
  have hsub : (Finset.range n).image ζ ⊆ dc.roots.toFinset := by
    intro z hz
    rw [Finset.mem_image] at hz
    rcases hz with ⟨j, hj, rfl⟩
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hdc0, Polynomial.IsRoot]
    have heval : dc.eval (ζ j) = aeval (ζ j) diff := by
      dsimp only [dc]; rw [Polynomial.eval_map, Polynomial.aeval_def]
    rw [heval]
    exact hζ_root j hj
  have hcard1 : ((Finset.range n).image ζ).card = n := by
    rw [Finset.card_image_of_injOn hζ_inj, Finset.card_range]
  have hcard2 : dc.roots.toFinset.card ≤ dc.natDegree :=
    le_trans (Multiset.toFinset_card_le _) (Polynomial.card_roots' dc)
  have hdc_deg : dc.natDegree = diff.natDegree :=
    Polynomial.natDegree_map_eq_of_injective (algebraMap ℝ ℂ).injective diff
  have hle := Finset.card_le_card hsub
  omega

lemma X_pow_add_one_eq_liftEven_Dn {n : ℕ} (hn : 2 ≤ n) :
    (X ^ n + 1 : ℝ[X]) = (X + 1) ^ (n % 2) * liftEven (n / 2) (Dn n) := by
  rw [X_pow_add_one_eq_prod hn, prod_quad_eq_liftEven]; rfl

end MandelRobinsBoundingErrorAndExactness
