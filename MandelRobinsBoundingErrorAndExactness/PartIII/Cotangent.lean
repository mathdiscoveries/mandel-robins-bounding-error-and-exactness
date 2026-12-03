/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import MandelRobinsBoundingErrorAndExactness.Defs

set_option autoImplicit false

/-!
# Part III: Cotangent Identity, Sector Bounds, and Non-Exactness for `tgcd_n^(k)`

Proves `def_tgcd`, `def_pencilTrig_delta`, `thm_III_1_a`, `thm_III_1_b`, `thm_III_1_c`,
`cor_II_4_1`, and `cor_II_4_1_edges`, together with reusable helpers for Theorems III.2–III.4.
-/

@[expose] public noncomputable section

namespace MandelRobinsBoundingErrorAndExactness

open Polynomial Real Filter Topology

/-! ## Jordan's totient and `tgcd` basics -/

lemma jordan_one_eq_totient (m : ℕ) : jordan 1 m = (m.totient : ℝ) := by
  unfold jordan
  have h := Nat.totient_eq_mul_prod_factors m
  have h' : ((m.totient : ℚ) : ℝ) = ((m : ℚ) * ∏ p ∈ m.primeFactors, (1 - (p : ℚ)⁻¹) : ℚ) := by
    exact_mod_cast h
  simpa [pow_one] using h'.symm

lemma jordan_zero (k : ℕ) (hk : 1 ≤ k) : jordan k 0 = 0 := by
  unfold jordan
  rw [Nat.cast_zero, zero_pow (by omega), zero_mul]

lemma jordan_one_arg (k : ℕ) : jordan k 1 = 1 := by
  simp [jordan]

lemma jordan_pos {k m : ℕ} (hm : 0 < m) (hk : 1 ≤ k) : 0 < jordan k m := by
  unfold jordan
  apply mul_pos
  · positivity
  · apply Finset.prod_pos
    intro q hq
    have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq
    have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hqp.two_le
    have hqk : (1 : ℝ) < (q : ℝ) ^ k := one_lt_pow₀ (by linarith) (by omega)
    have hinv : ((q : ℝ) ^ k)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hqk
    linarith

lemma jordan_mul_of_coprime {k a b : ℕ} (hcop : Nat.Coprime a b) :
    jordan k (a * b) = jordan k a * jordan k b := by
  unfold jordan
  rw [Nat.cast_mul, mul_pow, hcop.primeFactors_mul]
  rw [Finset.prod_union hcop.disjoint_primeFactors]
  ring

lemma jordan_prime_pow {k p e : ℕ} (hp : p.Prime) (he : 1 ≤ e) :
    jordan k (p ^ e) = (p : ℝ) ^ (k * e) - (p : ℝ) ^ (k * (e - 1)) := by
  unfold jordan
  rw [Nat.primeFactors_pow p (by omega), hp.primeFactors, Finset.prod_singleton]
  rw [Nat.cast_pow, ← pow_mul, mul_comm e k, mul_sub, mul_one]
  congr 1
  have hp0 : ((p : ℝ) ^ k) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr hp.ne_zero)
  have hke : k * e = k * (e - 1) + k := by
    have : e = (e - 1) + 1 := by omega
    conv_lhs => rw [this]
    ring
  rw [hke, pow_add, mul_assoc, mul_inv_cancel₀ hp0, mul_one]

lemma sum_divisors_jordan_prime_pow (k p e : ℕ) (hp : p.Prime) :
    ∑ d ∈ (p ^ e).divisors, jordan k d = ((p ^ e : ℕ) : ℝ) ^ k := by
  rw [Nat.divisors_prime_pow hp, Finset.sum_map]
  induction e with
  | zero => simp [jordan]
  | succ e ih =>
    rw [Finset.sum_range_succ, ih]
    simp only [Function.Embedding.coeFn_mk]
    rw [jordan_prime_pow hp (Nat.succ_pos e)]
    simp only [Nat.succ_sub_one, Nat.cast_pow, ← pow_mul, mul_comm _ k]
    rw [Nat.succ_eq_add_one]
    ring

lemma sum_divisors_jordan (k : ℕ) : ∀ m : ℕ, 0 < m →
    ∑ d ∈ m.divisors, jordan k d = (m : ℝ) ^ k := by
  intro m hm
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases hm1 : m = 1
    · subst hm1; simp [jordan]
    · have hp : m.minFac.Prime := Nat.minFac_prime hm1
      set p := m.minFac
      set e := m.factorization p
      have he : 1 ≤ e := by
        have hdvd : p ∣ m := Nat.minFac_dvd m
        exact Nat.Prime.factorization_pos_of_dvd hp hm.ne' hdvd
      have hpe_dvd : p ^ e ∣ m := Nat.ordProj_dvd m p
      set b := m / p ^ e
      have hm_eq : m = p ^ e * b := (Nat.mul_div_cancel' hpe_dvd).symm
      have hb_pos : 0 < b := Nat.div_pos (Nat.le_of_dvd hm hpe_dvd) (pow_pos hp.pos e)
      have hcop : Nat.Coprime (p ^ e) b := by
        refine Nat.Coprime.pow_left e ?_
        rw [hp.coprime_iff_not_dvd]
        exact Nat.not_dvd_ordCompl hp hm.ne'
      have hb_lt : b < m := by
        have hpe1 : 1 < p ^ e := one_lt_pow₀ hp.one_lt (by omega)
        calc b = 1 * b := (one_mul b).symm
          _ < p ^ e * b := Nat.mul_lt_mul_of_pos_right hpe1 hb_pos
          _ = m := hm_eq.symm
      rw [hm_eq]
      have hsum :
          ∑ d ∈ (p ^ e * b).divisors, jordan k d =
            (∑ x ∈ (p ^ e).divisors, jordan k x) * (∑ y ∈ b.divisors, jordan k y) := by
        rw [Finset.sum_mul]
        simp_rw [Finset.mul_sum]
        rw [← Finset.sum_product']
        symm
        refine Finset.sum_bij (fun xy _ => xy.1 * xy.2) ?_ ?_ ?_ ?_
        · intro xy hxy
          simp only [Finset.mem_product, Nat.mem_divisors] at hxy ⊢
          exact ⟨mul_dvd_mul hxy.1.1 hxy.2.1, mul_ne_zero hxy.1.2 hxy.2.2⟩
        · intro xy₁ hxy₁ xy₂ hxy₂ heq
          simp only [Finset.mem_product, Nat.mem_divisors] at hxy₁ hxy₂
          have hc1 : Nat.Coprime xy₁.1 xy₂.2 :=
            hcop.coprime_dvd_left hxy₁.1.1 |>.coprime_dvd_right hxy₂.2.1
          have hc2 : Nat.Coprime xy₂.1 xy₁.2 :=
            hcop.coprime_dvd_left hxy₂.1.1 |>.coprime_dvd_right hxy₁.2.1
          have hd1 : xy₁.1 ∣ xy₂.1 := hc1.dvd_of_dvd_mul_right ⟨xy₁.2, heq.symm⟩
          have hd2 : xy₂.1 ∣ xy₁.1 := hc2.dvd_of_dvd_mul_right ⟨xy₂.2, heq⟩
          have hx : xy₁.1 = xy₂.1 := Nat.dvd_antisymm hd1 hd2
          have hx0 : 0 < xy₁.1 := Nat.pos_of_dvd_of_pos hxy₁.1.1 (pow_pos hp.pos e)
          have hy : xy₁.2 = xy₂.2 := Nat.eq_of_mul_eq_mul_left hx0 (by rwa [← hx] at heq)
          exact Prod.ext hx hy
        · intro d hd
          simp only [Nat.mem_divisors] at hd
          have hd1 : Nat.gcd d (p ^ e) ∣ p ^ e := Nat.gcd_dvd_right _ _
          have hd2 : Nat.gcd d b ∣ b := Nat.gcd_dvd_right _ _
          refine ⟨(Nat.gcd d (p ^ e), Nat.gcd d b), ?_, ?_⟩
          · simp only [Finset.mem_product, Nat.mem_divisors]
            exact ⟨⟨hd1, (pow_pos hp.pos e).ne'⟩, ⟨hd2, hb_pos.ne'⟩⟩
          · dsimp only
            rw [← hcop.gcd_mul d, Nat.gcd_eq_left hd.1]
        · intro xy hxy
          simp only [Finset.mem_product, Nat.mem_divisors] at hxy
          have hxy_cop : Nat.Coprime xy.1 xy.2 :=
            hcop.coprime_dvd_left hxy.1.1 |>.coprime_dvd_right hxy.2.1
          exact (jordan_mul_of_coprime hxy_cop).symm
      rw [hsum, sum_divisors_jordan_prime_pow k p e hp, ih b hb_lt hb_pos]
      rw [Nat.cast_mul, mul_pow]

lemma sum_properDivisors_jordan (k n : ℕ) (hn : 0 < n) :
    ∑ d ∈ n.properDivisors, jordan k d = (n : ℝ) ^ k - jordan k n := by
  have h := sum_divisors_jordan k n hn
  rw [← Nat.cons_self_properDivisors hn.ne', Finset.sum_cons] at h
  linarith

lemma tgcd_eq_sum (n k : ℕ) :
    tgcd n k = ∑ j ∈ Finset.Ioo 0 n, C ((Nat.gcd n j : ℝ) ^ k) * X ^ j := by
  unfold tgcd trimPoly gcdPoly
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjle : j ≤ n := le_of_lt (Finset.mem_Ioo.mp hj).2
  congr 1
  rw [finsetSum_coeff]
  simp only [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq (Finset.range (n + 1)) j]
  simp [Nat.lt_succ_of_le hjle]

lemma tgcd_coeff (n k j : ℕ) :
    (tgcd n k).coeff j = if 0 < j ∧ j < n then (Nat.gcd n j : ℝ) ^ k else 0 := by
  rw [tgcd_eq_sum, finsetSum_coeff]
  simp only [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq (Finset.Ioo 0 n) j]
  simp [Finset.mem_Ioo]

lemma tgcd_mem_Tspace (n k : ℕ) : tgcd n k ∈ Tspace n := by
  refine ⟨fun j hj => ?_, fun j hj1 hjn => ?_⟩
  · rw [tgcd_coeff]
    rw [ite_eq_right_iff.mpr (by omega)]
  · rw [tgcd_coeff, tgcd_coeff, ite_eq_left_iff.mpr (by intro h; exfalso; exact h ⟨hj1, hjn⟩),
      ite_eq_left_iff.mpr (by intro h; exfalso; exact h ⟨by omega, by omega⟩)]
    have hgcd : Nat.gcd n (n - j) = Nat.gcd n j := by
      have h1 : n = (n - j) + j := (Nat.sub_add_cancel (le_of_lt hjn)).symm
      calc Nat.gcd n (n - j) = Nat.gcd ((n - j) + j) (n - j) := by rw [← h1]
        _ = Nat.gcd (j + (n - j)) (n - j) := by rw [add_comm]
        _ = Nat.gcd j (n - j) := Nat.gcd_add_self_left (n - j) j
        _ = Nat.gcd j ((n - j) + j) := (Nat.gcd_add_self_right j (n - j)).symm
        _ = Nat.gcd n j := by rw [← h1, Nat.gcd_comm]
    rw [hgcd]

/-- Definition 15: `tgcd_n^(k) = ∑_{j=1}^{n-1} gcd(n, j)^k x^j ∈ T(n) ∩ ℤ[x]`, and
`J_1 = φ`. -/
theorem def_tgcd (n k : ℕ) (hn : 2 ≤ n) :
    tgcd n k = ∑ j ∈ Finset.Ioo 0 n, C ((Nat.gcd n j : ℝ) ^ k) * X ^ j ∧ tgcd n k ∈ Tspace n ∧
      (∀ j : ℕ, ∃ z : ℤ, (tgcd n k).coeff j = z) ∧ ∀ m : ℕ, jordan 1 m = (m.totient : ℝ) := by
  have _ := hn
  refine ⟨tgcd_eq_sum n k, tgcd_mem_Tspace n k, fun j => ?_, jordan_one_eq_totient⟩
  rw [tgcd_coeff]
  split_ifs
  · exact ⟨((Nat.gcd n j : ℤ) ^ k), by push_cast; rfl⟩
  · exact ⟨0, by simp⟩

/-! ## Palindromic symmetry and `pencilTrig` real-valuedness -/

lemma aeval_Tspace_palindromic_im_zero {n : ℕ} {p : ℝ[X]} (hp : p ∈ Tspace n) (α θ : ℝ) :
    (Complex.exp (-((n : ℂ) * (θ : ℂ) / 2) * Complex.I) *
      aeval (Complex.exp ((θ : ℂ) * Complex.I)) (pencil n p α)).im = 0 := by
  -- Show the expression equals its own complex conjugate
  rw [← Complex.conj_eq_iff_im]
  set z : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
  set w : ℂ := Complex.exp (-((n : ℂ) * (θ : ℂ) / 2) * Complex.I)
  have hconj_z : starRingEnd ℂ z = z⁻¹ := by
    simp only [z, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I,
      ← Complex.exp_neg]
    congr 1; ring
  have hconj_w : starRingEnd ℂ w = w⁻¹ := by
    simp only [w, ← Complex.exp_conj, map_mul, map_neg, map_div₀, map_natCast,
      Complex.conj_ofReal, Complex.conj_I, map_ofNat, ← Complex.exp_neg]
    congr 1; ring
  have hwn : w⁻¹ = w * z ^ n := by
    simp only [w, z, ← Complex.exp_nat_mul, ← Complex.exp_neg, ← Complex.exp_add]
    congr 1; ring
  have hmap : starRingEnd ℂ (aeval z (pencil n p α)) = aeval (z⁻¹) (pencil n p α) := by
    rw [← hconj_z, Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range, map_sum]
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [map_mul, map_pow, Algebra.algebraMap_eq_smul_one, Complex.real_smul,
      mul_one, Complex.conj_ofReal]
  rw [map_mul, hconj_w, hwn, hmap, mul_assoc]
  congr 1
  -- Show z ^ n * aeval z⁻¹ (pencil n p α) = aeval z (pencil n p α)
  have hz0 : z ≠ 0 := Complex.exp_ne_zero _
  unfold pencil
  simp only [map_add, map_mul, map_pow, map_one, aeval_C, aeval_X]
  rw [mul_add]
  congr 1
  · simp only [Algebra.algebraMap_eq_smul_one, Complex.real_smul, mul_one]
    rw [inv_pow]
    field_simp [pow_ne_zero n hz0]
    ring
  · -- For p ∈ Tspace n, z^n * aeval z⁻¹ p = aeval z p
    have hp_sum : p = ∑ j ∈ Finset.Ioo 0 n, C (p.coeff j) * X ^ j := by
      ext j
      rw [finsetSum_coeff]
      simp only [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
      rw [Finset.sum_ite_eq (Finset.Ioo 0 n) j]
      by_cases hj : j ∈ Finset.Ioo 0 n
      · simp [hj]
      · simp only [hj, ↓reduceIte]
        exact hp.1 j (by simp only [Finset.mem_Ioo] at hj; omega)
    conv_lhs => rw [hp_sum]
    conv_rhs => rw [hp_sum]
    simp only [map_sum, map_mul, map_pow, aeval_C, aeval_X, Finset.mul_sum]
    -- Reindex j ↦ n - j on Finset.Ioo 0 n
    refine Finset.sum_bij (fun j _ => n - j) ?_ ?_ ?_ ?_
    · intro j hj; simp only [Finset.mem_Ioo] at hj ⊢; omega
    · intro j₁ hj₁ j₂ hj₂ h; simp only [Finset.mem_Ioo] at hj₁ hj₂; omega
    · intro j hj
      refine ⟨n - j, ?_, by simp only [Finset.mem_Ioo] at hj; omega⟩
      simp only [Finset.mem_Ioo] at hj ⊢; omega
    · intro j hj
      simp only [Finset.mem_Ioo] at hj
      rw [hp.2 j hj.1 hj.2]
      have hpow : z ^ n * (z⁻¹) ^ j = z ^ (n - j) := by
        rw [inv_pow, mul_inv_eq_iff_eq_mul₀ (pow_ne_zero j hz0), ← pow_add,
          Nat.sub_add_cancel (le_of_lt hj.2)]
      rw [mul_left_comm, hpow]

lemma pencilTrig_eq_complex (n k : ℕ) (α θ : ℝ) :
    ((pencilTrig n k α θ : ℝ) : ℂ) =
      Complex.exp (-((n : ℂ) * (θ : ℂ) / 2) * Complex.I) *
        aeval (Complex.exp ((θ : ℂ) * Complex.I)) (pencil n (tgcd n k) α) := by
  unfold pencilTrig
  apply Complex.ext
  · simp
  · rw [Complex.ofReal_im, aeval_Tspace_palindromic_im_zero (tgcd_mem_Tspace n k) α θ]

lemma pencilTrig_add_two_pi (n k : ℕ) (α θ : ℝ) :
    pencilTrig n k α (θ + 2 * π) = (-1 : ℝ) ^ n * pencilTrig n k α θ := by
  have h := pencilTrig_eq_complex n k α (θ + 2 * π)
  have h0 := pencilTrig_eq_complex n k α θ
  have hexp1 : Complex.exp (((θ + 2 * π : ℝ) : ℂ) * Complex.I) =
      Complex.exp ((θ : ℂ) * Complex.I) := by
    push_cast
    rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  have hexp2 : Complex.exp (-((n : ℂ) * ((θ + 2 * π : ℝ) : ℂ) / 2) * Complex.I) =
      ((-1 : ℂ) ^ n) * Complex.exp (-((n : ℂ) * (θ : ℂ) / 2) * Complex.I) := by
    push_cast
    have : -((n : ℂ) * ((θ : ℂ) + 2 * ↑π) / 2) * Complex.I =
        (-(n : ℂ) * (↑π * Complex.I)) + (-((n : ℂ) * (θ : ℂ) / 2) * Complex.I) := by ring
    rw [this, Complex.exp_add]
    congr 1
    have h1 : -(n : ℂ) * (↑π * Complex.I) = (n : ℂ) * (-(↑π * Complex.I)) := by ring
    rw [h1, Complex.exp_nat_mul, Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one]
  rw [hexp1, hexp2, mul_assoc, ← h0] at h
  have h' : ((pencilTrig n k α (θ + 2 * π) : ℝ) : ℂ) =
      ((((-1 : ℝ) ^ n * pencilTrig n k α θ : ℝ)) : ℂ) := by
    simpa using h
  exact Complex.ofReal_injective h'

lemma pencilTrig_sub_pencilTrig (n k : ℕ) (α β θ : ℝ) :
    pencilTrig n k α θ - pencilTrig n k β θ = 2 * (α - β) * Real.cos (n * θ / 2) := by
  have hα := pencilTrig_eq_complex n k α θ
  have hβ := pencilTrig_eq_complex n k β θ
  have hdiff : ((pencilTrig n k α θ - pencilTrig n k β θ : ℝ) : ℂ) =
      ((2 * (α - β) * Real.cos (n * θ / 2) : ℝ) : ℂ) := by
    push_cast
    rw [hα, hβ, ← mul_sub]
    unfold pencil
    simp only [map_add, map_mul, map_pow, map_one, aeval_C, aeval_X,
      Algebra.algebraMap_eq_smul_one, Complex.real_smul, mul_one]
    have htrig : Complex.exp (-((n : ℂ) * (θ : ℂ) / 2) * Complex.I) *
        (Complex.exp ((θ : ℂ) * Complex.I) ^ n + 1) =
        2 * Complex.cos ((n : ℂ) * (θ : ℂ) / 2) := by
      rw [← Complex.exp_nat_mul, mul_add, mul_one, ← Complex.exp_add, Complex.cos]
      have h1 : -((n : ℂ) * ↑θ / 2) * Complex.I + ↑n * (↑θ * Complex.I) =
          (↑n * ↑θ / 2) * Complex.I := by ring
      have h2 : -((n : ℂ) * ↑θ / 2) * Complex.I = -((↑n * ↑θ / 2) * Complex.I) := by ring
      rw [h1, h2]
      ring
    calc Complex.exp (-((n : ℂ) * ↑θ / 2) * Complex.I) *
          (↑α * (Complex.exp (↑θ * Complex.I) ^ n + 1) + aeval (Complex.exp (↑θ * Complex.I)) (tgcd n k) -
          (↑β * (Complex.exp (↑θ * Complex.I) ^ n + 1) + aeval (Complex.exp (↑θ * Complex.I)) (tgcd n k)))
        = (↑α - ↑β) * (Complex.exp (-((n : ℂ) * ↑θ / 2) * Complex.I) *
            (Complex.exp (↑θ * Complex.I) ^ n + 1)) := by ring
      _ = (↑α - ↑β) * (2 * Complex.cos ((n : ℂ) * ↑θ / 2)) := by rw [htrig]
      _ = 2 * (↑α - ↑β) * Complex.cos ((n : ℂ) * ↑θ / 2) := by ring
  exact Complex.ofReal_injective hdiff

lemma pencilTrig_continuous (n k : ℕ) (α : ℝ) : Continuous (pencilTrig n k α) := by
  unfold pencilTrig
  refine Complex.continuous_re.comp (Continuous.mul ?_ ?_)
  · fun_prop
  · have : (fun θ : ℝ => aeval (Complex.exp ((θ : ℂ) * Complex.I)) (pencil n (tgcd n k) α)) =
        fun θ : ℝ => ((pencil n (tgcd n k) α).map (algebraMap ℝ ℂ)).eval
          (Complex.exp ((θ : ℂ) * Complex.I)) := by
      ext θ; rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
    rw [this]
    exact ((pencil n (tgcd n k) α).map (algebraMap ℝ ℂ)).continuous.comp (by fun_prop)

/-! ## Theorem III.1(a): Cotangent identity and root-of-unity evaluation -/

lemma tgcd_eq_jordan_double_sum (n k : ℕ) (hn : 1 ≤ n) :
    tgcd n k = ∑ d ∈ n.properDivisors, C (jordan k d) *
      ∑ j ∈ Finset.Ioo 0 (n / d), X ^ (d * j) := by
  rw [tgcd_eq_sum]
  -- Expand gcd(n, j)^k = ∑_{d ∣ gcd(n, j)} J_k(d)
  have h1 : ∑ j ∈ Finset.Ioo 0 n, C ((Nat.gcd n j : ℝ) ^ k) * X ^ j =
      ∑ j ∈ Finset.Ioo 0 n, ∑ d ∈ n.properDivisors,
        if d ∣ j then C (jordan k d) * X ^ j else 0 := by
    refine Finset.sum_congr rfl fun j hj => ?_
    simp only [Finset.mem_Ioo] at hj
    have hgcd_pos : 0 < Nat.gcd n j := Nat.gcd_pos_of_pos_left j (by omega)
    rw [← sum_divisors_jordan k (Nat.gcd n j) hgcd_pos, map_sum, Finset.sum_mul]
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun d _ => rfl
    ext d
    simp only [Nat.mem_divisors, Finset.mem_filter, Nat.mem_properDivisors, Nat.dvd_gcd_iff]
    constructor
    · rintro ⟨⟨hdn, hdj⟩, _⟩
      refine ⟨⟨hdn, ?_⟩, hdj⟩
      exact lt_of_le_of_lt (Nat.le_of_dvd hj.1 hdj) hj.2
    · rintro ⟨⟨hdn, _⟩, hdj⟩
      exact ⟨⟨hdn, hdj⟩, hgcd_pos.ne'⟩
  rw [h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [Finset.mul_sum, ← Finset.sum_filter]
  have hd_dvd : d ∣ n := (Nat.mem_properDivisors.mp hd).1
  have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd_dvd (by omega)
  refine Finset.sum_bij (fun j _ => j / d) ?_ ?_ ?_ ?_
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_Ioo] at hj ⊢
    refine ⟨Nat.div_pos (Nat.le_of_dvd hj.1.1 hj.2) hd_pos, ?_⟩
    exact (Nat.div_lt_iff_lt_mul hd_pos).mpr (by rw [Nat.div_mul_cancel hd_dvd]; exact hj.1.2)
  · intro j₁ hj₁ j₂ hj₂ heq
    simp only [Finset.mem_filter] at hj₁ hj₂
    rw [← Nat.mul_div_cancel' hj₁.2, ← Nat.mul_div_cancel' hj₂.2, heq]
  · intro q hq
    simp only [Finset.mem_Ioo] at hq
    refine ⟨d * q, ?_, Nat.mul_div_cancel_left q hd_pos⟩
    simp only [Finset.mem_filter, Finset.mem_Ioo]
    refine ⟨⟨Nat.mul_pos hd_pos hq.1, ?_⟩, dvd_mul_right d q⟩
    calc d * q < d * (n / d) := Nat.mul_lt_mul_of_pos_left hq.2 hd_pos
      _ = n := Nat.mul_div_cancel' hd_dvd
  · intro j hj
    simp only [Finset.mem_filter] at hj
    rw [Nat.mul_div_cancel' hj.2]

/-- Complex geometric sum identity:
`e^{-inθ/2} ∑_{j=1}^{m-1} e^{i d j θ} = sin(nθ/2) cot(dθ/2) - cos(nθ/2)` for `d * m = n`
and `sin(dθ/2) ≠ 0`. -/
lemma geom_sum_cot_identity {n d : ℕ} {θ : ℝ} (hn : 1 ≤ n) (hd : d ∣ n)
    (hsin : Real.sin (d * θ / 2) ≠ 0) :
    Complex.exp (-((n : ℂ) * (θ : ℂ) / 2) * Complex.I) *
        ∑ j ∈ Finset.Ioo 0 (n / d), Complex.exp ((θ : ℂ) * Complex.I) ^ (d * j) =
      ((Real.sin (n * θ / 2) * Real.cot (d * θ / 2) - Real.cos (n * θ / 2) : ℝ) : ℂ) := by
  set m := n / d
  have hdm : d * m = n := Nat.mul_div_cancel' hd
  have hm_pos : 0 < m :=
    Nat.div_pos (Nat.le_of_dvd (Nat.lt_of_succ_le hn) hd)
      (Nat.pos_of_dvd_of_pos hd (Nat.lt_of_succ_le hn))
  have hdmC : (d : ℂ) * (m : ℂ) = (n : ℂ) := by exact_mod_cast hdm
  set w : ℂ := Complex.exp ((d : ℂ) * (θ : ℂ) * Complex.I)
  set a : ℂ := Complex.exp ((d : ℂ) * (θ : ℂ) / 2 * Complex.I)
  set b : ℂ := Complex.exp ((n : ℂ) * (θ : ℂ) / 2 * Complex.I)
  have ha0 : a ≠ 0 := Complex.exp_ne_zero _
  have hb0 : b ≠ 0 := Complex.exp_ne_zero _
  have ha2 : a ^ 2 = w := by
    simp only [a, w, sq, ← Complex.exp_add]; congr 1; ring
  have hsin_d : ((Real.sin (d * θ / 2) : ℝ) : ℂ) = (a⁻¹ - a) * Complex.I / 2 := by
    rw [Complex.ofReal_sin, Complex.sin]; push_cast
    simp only [a, ← Complex.exp_neg]
    congr 2; congr 1; ring
  have hcos_d : ((Real.cos (d * θ / 2) : ℝ) : ℂ) = (a + a⁻¹) / 2 := by
    rw [Complex.ofReal_cos, Complex.cos]; push_cast
    simp only [a, ← Complex.exp_neg]
    congr 2; congr 1; ring
  have hsin_n : ((Real.sin (n * θ / 2) : ℝ) : ℂ) = (b⁻¹ - b) * Complex.I / 2 := by
    rw [Complex.ofReal_sin, Complex.sin]; push_cast
    simp only [b, ← Complex.exp_neg]
    congr 2; congr 1; ring
  have hcos_n : ((Real.cos (n * θ / 2) : ℝ) : ℂ) = (b + b⁻¹) / 2 := by
    rw [Complex.ofReal_cos, Complex.cos]; push_cast
    simp only [b, ← Complex.exp_neg]
    congr 2; congr 1; ring
  have ha_ne : a⁻¹ - a ≠ 0 := by
    intro h0
    have : ((Real.sin (d * θ / 2) : ℝ) : ℂ) = 0 := by rw [hsin_d, h0, zero_mul, zero_div]
    exact hsin (Complex.ofReal_eq_zero.mp this)
  have hw_ne : w ≠ 1 := by
    intro hw
    apply ha_ne
    have h1 : a * a = 1 := by rw [← sq, ha2, hw]
    have h2 : a⁻¹ = a := inv_eq_of_mul_eq_one_right h1
    rw [h2, sub_self]
  have hsum_eq : ∑ j ∈ Finset.Ioo 0 m, Complex.exp ((θ : ℂ) * Complex.I) ^ (d * j) =
      (w ^ m - w) / (w - 1) := by
    have hrew : ∀ j : ℕ, Complex.exp ((θ : ℂ) * Complex.I) ^ (d * j) = w ^ j := by
      intro j
      rw [pow_mul, ← Complex.exp_nat_mul]
      simp only [w, mul_assoc]
    simp_rw [hrew]
    have hIoo : Finset.Ioo 0 m = (Finset.range m).erase 0 := by
      ext x; simp [Finset.mem_Ioo, Finset.mem_range]; omega
    rw [hIoo, Finset.sum_erase_eq_sub (Finset.mem_range.mpr hm_pos),
      geom_sum_eq hw_ne, pow_zero]
    field_simp [sub_ne_zero.mpr hw_ne]
    ring
  rw [hsum_eq]
  have hwm : w ^ m = b ^ 2 := by
    simp only [w, b, sq, ← Complex.exp_nat_mul, ← Complex.exp_add]
    congr 1
    calc (m : ℂ) * ((d : ℂ) * ↑θ * Complex.I)
        = ((d : ℂ) * (m : ℂ)) * (↑θ * Complex.I) := by ring
      _ = (n : ℂ) * (↑θ * Complex.I) := by rw [hdmC]
      _ = (n : ℂ) * ↑θ / 2 * Complex.I + (n : ℂ) * ↑θ / 2 * Complex.I := by ring
  have hbn : Complex.exp (-((n : ℂ) * (θ : ℂ) / 2) * Complex.I) = b⁻¹ := by
    simp only [b, ← Complex.exp_neg]; congr 1; ring
  have hw_sub : w - 1 = -a * (a⁻¹ - a) := by
    rw [← ha2]; field_simp [ha0]; ring
  rw [hbn, hwm, hw_sub, ← ha2, Real.cot_eq_cos_div_sin,
    Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_div,
    hsin_n, hcos_n, hsin_d, hcos_d]
  have hI0 : (Complex.I : ℂ) ≠ 0 := Complex.I_ne_zero
  have h1a2 : 1 - a ^ 2 ≠ 0 := by rw [ha2]; exact sub_ne_zero.mpr hw_ne.symm
  field_simp [ha0, hb0, ha_ne, hI0, h1a2]
  ring

lemma cotangent_identity_off_grid (n k : ℕ) (hn : 1 ≤ n) (α θ : ℝ)
    (hθ : ∀ z : ℤ, θ ≠ 2 * π * z / n) :
    pencilTrig n k α θ =
      2 * (α - ((n : ℝ) ^ k - jordan k n) / 2) * Real.cos (n * θ / 2) +
        Real.sin (n * θ / 2) * cotSum n k θ := by
  have hC := pencilTrig_eq_complex n k α θ
  have htgcd : Complex.exp (-((n : ℂ) * (θ : ℂ) / 2) * Complex.I) *
      aeval (Complex.exp ((θ : ℂ) * Complex.I)) (tgcd n k) =
      ((Real.sin (n * θ / 2) * cotSum n k θ -
        ((n : ℝ) ^ k - jordan k n) * Real.cos (n * θ / 2) : ℝ) : ℂ) := by
    rw [tgcd_eq_jordan_double_sum n k hn]
    simp only [map_sum, map_mul, map_pow, aeval_C, aeval_X,
      Algebra.algebraMap_eq_smul_one, Complex.real_smul, mul_one]
    rw [Finset.mul_sum]
    have hterm : ∀ d ∈ n.properDivisors,
        Complex.exp (-((n : ℂ) * (θ : ℂ) / 2) * Complex.I) *
          ((jordan k d : ℂ) * ∑ j ∈ Finset.Ioo 0 (n / d),
            Complex.exp ((θ : ℂ) * Complex.I) ^ (d * j)) =
          ((jordan k d * (Real.sin (n * θ / 2) * Real.cot (d * θ / 2) -
            Real.cos (n * θ / 2)) : ℝ) : ℂ) := by
      intro d hd
      have hd_dvd : d ∣ n := (Nat.mem_properDivisors.mp hd).1
      have hsin : Real.sin (d * θ / 2) ≠ 0 := by
        intro h0
        rw [Real.sin_eq_zero_iff] at h0
        rcases h0 with ⟨z, hz⟩
        have hm : d * (n / d) = n := Nat.mul_div_cancel' hd_dvd
        have hn0 : (n : ℝ) ≠ 0 := by positivity
        apply hθ ((n / d : ℕ) * z)
        have h1 : (n : ℝ) * θ / 2 = ((n / d : ℕ) : ℝ) * ((d : ℝ) * θ / 2) := by
          have : (n : ℝ) = (d : ℝ) * (n / d : ℕ) := by exact_mod_cast hm.symm
          rw [this]; ring
        rw [← hz] at h1
        have h2 : (n : ℝ) * θ = 2 * π * (((n / d : ℕ) * z : ℤ) : ℝ) := by
          have hdouble : (n : ℝ) * θ = 2 * ((n : ℝ) * θ / 2) := by ring
          rw [hdouble, h1, Int.cast_mul, Int.cast_natCast]; ring
        exact (eq_div_iff hn0).mpr (by rw [mul_comm, h2])
      rw [mul_left_comm, geom_sum_cot_identity hn hd_dvd hsin]
      push_cast; ring
    rw [Finset.sum_congr rfl hterm, ← Complex.ofReal_sum]
    congr 1
    unfold cotSum
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← mul_assoc]
    congr 1
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun d _ => by ring
    · rw [← Finset.sum_mul, sum_properDivisors_jordan k n (by omega)]
  have hα : Complex.exp (-((n : ℂ) * (θ : ℂ) / 2) * Complex.I) *
      aeval (Complex.exp ((θ : ℂ) * Complex.I)) (C α * (X ^ n + 1)) =
      ((2 * α * Real.cos (n * θ / 2) : ℝ) : ℂ) := by
    simp only [map_add, map_mul, map_pow, map_one, aeval_C, aeval_X,
      Algebra.algebraMap_eq_smul_one, Complex.real_smul, mul_one]
    rw [mul_left_comm]
    have htrig : Complex.exp (-((n : ℂ) * (θ : ℂ) / 2) * Complex.I) *
        (Complex.exp ((θ : ℂ) * Complex.I) ^ n + 1) =
        2 * Complex.cos ((n : ℂ) * (θ : ℂ) / 2) := by
      rw [← Complex.exp_nat_mul, mul_add, mul_one, ← Complex.exp_add, Complex.cos]
      have h1 : -((n : ℂ) * ↑θ / 2) * Complex.I + ↑n * (↑θ * Complex.I) =
          (↑n * ↑θ / 2) * Complex.I := by ring
      have h2 : -((n : ℂ) * ↑θ / 2) * Complex.I = -((↑n * ↑θ / 2) * Complex.I) := by ring
      rw [h1, h2]; ring
    rw [htrig, Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_cos]
    push_cast; ring
  have hfull : ((pencilTrig n k α θ : ℝ) : ℂ) =
      ((2 * (α - ((n : ℝ) ^ k - jordan k n) / 2) * Real.cos (n * θ / 2) +
        Real.sin (n * θ / 2) * cotSum n k θ : ℝ) : ℂ) := by
    rw [hC]
    unfold pencil
    rw [map_add, mul_add, hα, htgcd]
    push_cast; ring
  exact Complex.ofReal_injective hfull

/-- Direct algebraic evaluation of `pencilTrig` on the grid `θ_r = 2πr/n`, `r ∈ ℤ`. -/
lemma pencilTrig_on_grid (n k : ℕ) (hn : 1 ≤ n) (α : ℝ) (r : ℤ) :
    (-1 : ℝ) ^ r * pencilTrig n k α (2 * π * r / n) =
      2 * (α - ((n : ℝ) ^ k - jordan k n) / 2) +
        ∑ c ∈ (Int.gcd r n).divisors.filter (fun c => 1 < c), (c : ℝ) * jordan k (n / c) := by
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have hnC0 : (n : ℂ) ≠ 0 := by exact_mod_cast hn0
  set θ : ℝ := 2 * π * r / n
  set z : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
  have hphase : ((-1 : ℂ) ^ r) * Complex.exp (-((n : ℂ) * (θ : ℂ) / 2) * Complex.I) = 1 := by
    have harg : -((n : ℂ) * (θ : ℂ) / 2) * Complex.I = (r : ℂ) * (-(↑π * Complex.I)) := by
      simp only [θ]; push_cast; field_simp [hnC0]
    rw [harg, Complex.exp_int_mul, Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one]
    rw [← mul_zpow, neg_mul_neg, one_mul, one_zpow]
  have hzn : z ^ n = 1 := by
    simp only [z, θ, ← Complex.exp_nat_mul]
    have : (n : ℂ) * ((2 * ↑π * (r : ℂ) / (n : ℂ)) * Complex.I) =
        (r : ℂ) * (2 * ↑π * Complex.I) := by field_simp [hnC0]
    push_cast
    rw [this, Complex.exp_int_mul, Complex.exp_two_pi_mul_I, one_zpow]
  have hLHS : (((-1 : ℝ) ^ r * pencilTrig n k α θ : ℝ) : ℂ) = aeval z (pencil n (tgcd n k) α) := by
    push_cast
    rw [pencilTrig_eq_complex, ← mul_assoc, hphase, one_mul]
  -- Compute aeval z (tgcd n k) via the Jordan double sum
  have htgcd : aeval z (tgcd n k) =
      ((-((n : ℝ) ^ k - jordan k n) +
        ∑ c ∈ (Int.gcd r n).divisors.filter (fun c => 1 < c), (c : ℝ) * jordan k (n / c) : ℝ) : ℂ) := by
    rw [tgcd_eq_jordan_double_sum n k hn]
    simp only [map_sum, map_mul, map_pow, aeval_C, aeval_X,
      Algebra.algebraMap_eq_smul_one, Complex.real_smul, mul_one]
    have hgeom : ∀ d ∈ n.properDivisors,
        ∑ j ∈ Finset.Ioo 0 (n / d), z ^ (d * j) =
          if ((n / d : ℕ) : ℤ) ∣ r then ((n / d : ℕ) : ℂ) - 1 else -1 := by
      intro d hd
      have hd_dvd : d ∣ n := (Nat.mem_properDivisors.mp hd).1
      set c := n / d
      have hdc : d * c = n := Nat.mul_div_cancel' hd_dvd
      have hc1 : 1 < c := by
        have hdlt : d < n := (Nat.mem_properDivisors.mp hd).2
        have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hd_dvd (by omega)
        exact (Nat.lt_div_iff_mul_lt' hd_dvd 1).mpr (by omega)
      have hc0 : (c : ℂ) ≠ 0 := by exact_mod_cast (by omega : c ≠ 0)
      have hrew : ∀ j : ℕ, z ^ (d * j) = (z ^ d) ^ j := fun j => pow_mul z d j
      simp_rw [hrew]
      have hIoo : Finset.Ioo 0 c = (Finset.range c).erase 0 := by
        ext x; simp [Finset.mem_Ioo, Finset.mem_range]; omega
      rw [hIoo, Finset.sum_erase_eq_sub (Finset.mem_range.mpr (by omega)), pow_zero]
      have hzd : z ^ d = Complex.exp (2 * ↑π * Complex.I * ((r : ℂ) / (c : ℂ))) := by
        simp only [z, θ, ← Complex.exp_nat_mul]
        push_cast
        congr 1
        have hdcC : (d : ℂ) * (c : ℂ) = (n : ℂ) := by exact_mod_cast hdc
        field_simp [hnC0, hc0]
        rw [← hdcC]; ring
      split_ifs with hcr
      · rcases hcr with ⟨q, hq⟩
        have hzd1 : z ^ d = 1 := by
          rw [hzd, hq]
          push_cast
          rw [mul_div_cancel_left₀ _ hc0, mul_comm (2 * ↑π * Complex.I),
            Complex.exp_int_mul, Complex.exp_two_pi_mul_I, one_zpow]
        simp [hzd1]
      · have hzd_ne : z ^ d ≠ 1 := by
          intro h1
          rw [hzd, Complex.exp_eq_one_iff] at h1
          rcases h1 with ⟨q, hq⟩
          apply hcr
          refine ⟨q, ?_⟩
          have h2piI : (2 * ↑π * Complex.I : ℂ) ≠ 0 := by
            simp [Real.pi_ne_zero, Complex.I_ne_zero]
          have hq' : (r : ℂ) / (c : ℂ) = (q : ℂ) := by
            apply mul_left_cancel₀ h2piI
            linear_combination hq
          have hrC : (r : ℂ) = (c : ℂ) * (q : ℂ) := by
            rwa [div_eq_iff hc0, mul_comm] at hq'
          exact_mod_cast hrC
        have hzdc : (z ^ d) ^ c = 1 := by rw [← pow_mul, hdc, hzn]
        rw [geom_sum_eq hzd_ne, hzdc, sub_self, zero_div, zero_sub]
    rw [Finset.sum_congr rfl fun d hd => by rw [hgeom d hd]]
    have hsplit : ∀ d ∈ n.properDivisors,
        (jordan k d : ℂ) * (if ((n / d : ℕ) : ℤ) ∣ r then ((n / d : ℕ) : ℂ) - 1 else -1) =
          -(jordan k d : ℂ) +
            if ((n / d : ℕ) : ℤ) ∣ r then ((n / d : ℕ) : ℂ) * (jordan k d : ℂ) else 0 := by
      intro d _
      split_ifs <;> ring
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, Finset.sum_neg_distrib]
    rw [Complex.ofReal_add, Complex.ofReal_neg, Complex.ofReal_sum]
    congr 1
    · rw [← Complex.ofReal_sum, sum_properDivisors_jordan k n (by omega)]
    · rw [← Finset.sum_filter]
      refine Finset.sum_bij (fun d _ => n / d) ?_ ?_ ?_ ?_
      · intro d hd
        simp only [Finset.mem_filter, Nat.mem_properDivisors, Nat.mem_divisors] at hd ⊢
        have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd.1.1 (by omega)
        have hc1 : 1 < n / d := (Nat.lt_div_iff_mul_lt' hd.1.1 1).mpr (by omega)
        have hcn : n / d ∣ n := Nat.div_dvd_of_dvd hd.1.1
        have hcgcd : n / d ∣ Int.gcd r n :=
          Int.dvd_gcd hd.2 (Int.natCast_dvd_natCast.mpr hcn)
        have hgcd0 : Int.gcd r n ≠ 0 := by
          intro h0
          have : n = 0 := by
            have := Int.gcd_dvd_right r n
            rw [h0] at this
            exact Int.natCast_eq_zero.mp (zero_dvd_iff.mp this)
          omega
        exact ⟨⟨hcgcd, hgcd0⟩, hc1⟩
      · intro d₁ hd₁ d₂ hd₂ heq
        simp only [Finset.mem_filter, Nat.mem_properDivisors] at hd₁ hd₂
        have h1 := Nat.mul_div_cancel' hd₁.1.1
        have h2 := Nat.mul_div_cancel' hd₂.1.1
        have hc_pos : 0 < n / d₁ := Nat.div_pos (le_of_lt hd₁.1.2)
          (Nat.pos_of_dvd_of_pos hd₁.1.1 (by omega))
        rw [heq] at h1
        exact Nat.eq_of_mul_eq_mul_right (heq ▸ hc_pos) (h1.trans h2.symm)
      · intro c hc
        simp only [Finset.mem_filter, Nat.mem_divisors] at hc
        have hcn : c ∣ n := dvd_trans hc.1.1 (Int.gcd_dvd_right r n |> Int.natCast_dvd_natCast.mp)
        have hcr : (c : ℤ) ∣ r := dvd_trans (Int.natCast_dvd_natCast.mpr hc.1.1) (Int.gcd_dvd_left r n)
        refine ⟨n / c, ?_, Nat.div_div_self hcn (by omega)⟩
        simp only [Finset.mem_filter, Nat.mem_properDivisors]
        refine ⟨⟨Nat.div_dvd_of_dvd hcn, Nat.div_lt_self (by omega) hc.2⟩, ?_⟩
        rwa [Nat.div_div_self hcn (by omega)]
      · intro d hd
        simp only [Finset.mem_filter, Nat.mem_properDivisors] at hd
        rw [Nat.div_div_self hd.1.1 (by omega), Complex.ofReal_mul, Complex.ofReal_natCast]
  have hRHS : aeval z (pencil n (tgcd n k) α) =
      ((2 * (α - ((n : ℝ) ^ k - jordan k n) / 2) +
        ∑ c ∈ (Int.gcd r n).divisors.filter (fun c => 1 < c), (c : ℝ) * jordan k (n / c) : ℝ) : ℂ) := by
    unfold pencil
    simp only [map_add, map_mul, map_pow, map_one, aeval_C, aeval_X,
      Algebra.algebraMap_eq_smul_one, Complex.real_smul, mul_one, hzn, htgcd]
    push_cast; ring
  exact Complex.ofReal_injective (hLHS.trans hRHS)

lemma interlaceFun_tgcd (n k r : ℕ) (hn : 1 ≤ n) :
    interlaceFun n r (tgcd n k) =
      ((n : ℝ) ^ k - jordan k n) / 2 -
        (1 / 2) * ∑ c ∈ (Nat.gcd r n).divisors.filter (fun c => 1 < c), (c : ℝ) * jordan k (n / c) := by
  have hgrid := pencilTrig_on_grid n k hn 0 (r : ℤ)
  have hgcd : Int.gcd (r : ℤ) n = Nat.gcd r n := rfl
  rw [hgcd] at hgrid
  have hre : (aeval (theta n ^ r) (tgcd n k)).re =
      (-1 : ℝ) ^ (r : ℤ) * pencilTrig n k 0 (2 * π * (r : ℤ) / n) := by
    have hθ : theta n ^ r = Complex.exp (((2 * π * (r : ℝ) / n : ℝ) : ℂ) * Complex.I) := by
      simp only [theta, ← Complex.exp_nat_mul]
      push_cast; congr 1; ring
    have hphase : ((-1 : ℂ) ^ (r : ℤ)) *
        Complex.exp (-((n : ℂ) * ((2 * π * (r : ℝ) / n : ℝ) : ℂ) / 2) * Complex.I) = 1 := by
      have hnC0 : (n : ℂ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
      have harg : -((n : ℂ) * ((2 * π * (r : ℝ) / n : ℝ) : ℂ) / 2) * Complex.I =
          ((r : ℤ) : ℂ) * (-(↑π * Complex.I)) := by
        push_cast; field_simp [hnC0]
      rw [harg, Complex.exp_int_mul, Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one]
      rw [← mul_zpow, neg_mul_neg, one_mul, one_zpow]
    have hC : (((-1 : ℝ) ^ (r : ℤ) * pencilTrig n k 0 (2 * π * (r : ℝ) / n) : ℝ) : ℂ) =
        aeval (theta n ^ r) (tgcd n k) := by
      push_cast
      rw [pencilTrig_eq_complex, ← mul_assoc, hphase, one_mul, ← hθ]
      simp [pencil]
    have hre' := congrArg Complex.re hC
    simp only [Complex.ofReal_re] at hre'
    simpa using hre'.symm
  unfold interlaceFun
  rw [hre, hgrid]
  ring

lemma il_tgcd (n k : ℕ) (hn : 3 ≤ n) (hk : 1 ≤ k) :
    il n (tgcd n k) = ((n : ℝ) ^ k - jordan k n) / 2 := by
  unfold il
  apply le_antisymm
  · refine Finset.sup'_le _ _ fun r _ => ?_
    rw [interlaceFun_tgcd n k r (by omega)]
    have hsum_nonneg : 0 ≤ ∑ c ∈ (Nat.gcd r n).divisors.filter (fun c => 1 < c),
        (c : ℝ) * jordan k (n / c) := by
      refine Finset.sum_nonneg fun c hc => ?_
      simp only [Finset.mem_filter, Nat.mem_divisors] at hc
      have hcn : c ∣ n := dvd_trans hc.1.1 (Nat.gcd_dvd_right r n)
      have hdiv_pos : 0 < n / c := Nat.div_pos (Nat.le_of_dvd (by omega) hcn) (by omega)
      exact mul_nonneg (Nat.cast_nonneg c) (le_of_lt (jordan_pos hdiv_pos hk))
    linarith
  · have h1mem : 1 ∈ Finset.range (n / 2 + 1) := by
      simp only [Finset.mem_range]; omega
    calc ((n : ℝ) ^ k - jordan k n) / 2
        = interlaceFun n 1 (tgcd n k) := by
          rw [interlaceFun_tgcd n k 1 (by omega)]
          have : (Nat.gcd 1 n).divisors.filter (fun c => 1 < c) = ∅ := by
            simp [Finset.eq_empty_iff_forall_notMem]
          rw [this, Finset.sum_empty]; ring
      _ ≤ _ := Finset.le_sup' (fun r => interlaceFun n r (tgcd n k)) h1mem

lemma theta_pow_isPrimitiveRoot_iff (n r : ℕ) (hn : 1 ≤ n) :
    IsPrimitiveRoot (theta n ^ r) n ↔ Nat.Coprime r n := by
  have hprim : IsPrimitiveRoot (theta n) n := by
    unfold theta; exact Complex.isPrimitiveRoot_exp n (by omega)
  rw [hprim.pow_iff_coprime (by omega) r]

/-- Theorem III.1(a): the cotangent identity off the grid, the values on the grid, the
interlace number `il(tgcd_n^(k)) = (n^k - J_k(n))/2`, and the interlace certificates of
`tgcd_n^(k)` are exactly the primitive `n`-th roots of unity. -/
theorem thm_III_1_a (n k : ℕ) (hn : 3 ≤ n) (hk : 1 ≤ k) :
    (∀ α θ : ℝ, (∀ z : ℤ, θ ≠ 2 * π * z / n) →
      pencilTrig n k α θ = 2 * (α - il n (tgcd n k)) * Real.cos (n * θ / 2) +
        Real.sin (n * θ / 2) * cotSum n k θ) ∧
    (∀ α : ℝ, ∀ r : ℤ, (-1 : ℝ) ^ r * pencilTrig n k α (2 * π * r / n) =
      2 * (α - il n (tgcd n k)) +
        ∑ c ∈ (Int.gcd r n).divisors.filter (fun c => 1 < c), (c : ℝ) * jordan k (n / c)) ∧
    il n (tgcd n k) = ((n : ℝ) ^ k - jordan k n) / 2 ∧
    ∀ ω : ℂ, IsInterlaceCert n (tgcd n k) ω ↔ IsPrimitiveRoot ω n := by
  have hil := il_tgcd n k hn hk
  refine ⟨fun α θ hθ => ?_, fun α r => ?_, hil, fun ω => ?_⟩
  · rw [hil]; exact cotangent_identity_off_grid n k (by omega) α θ hθ
  · rw [hil]; exact pencilTrig_on_grid n k (by omega) α r
  · -- IsInterlaceCert ↔ IsPrimitiveRoot
    constructor
    · rintro ⟨⟨r, hr, rfl⟩, heval⟩
      rw [theta_pow_isPrimitiveRoot_iff n r (by omega)]
      have hre : interlaceFun n r (tgcd n k) = il n (tgcd n k) := by
        unfold interlaceFun
        have := congrArg Complex.re heval
        simpa using this
      rw [interlaceFun_tgcd n k r (by omega), hil] at hre
      have hsum0 : ∑ c ∈ (Nat.gcd r n).divisors.filter (fun c => 1 < c),
          (c : ℝ) * jordan k (n / c) = 0 := by linarith
      by_contra hncop
      have hgcd_gt : 1 < Nat.gcd r n := by
        have hpos : 0 < Nat.gcd r n := Nat.gcd_pos_of_pos_right r (by omega)
        unfold Nat.Coprime at hncop; omega
      have hmem : Nat.gcd r n ∈ (Nat.gcd r n).divisors.filter (fun c => 1 < c) :=
        Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨dvd_rfl, (Nat.gcd_pos_of_pos_right r (by omega)).ne'⟩, hgcd_gt⟩
      have hpos_sum : 0 < ∑ c ∈ (Nat.gcd r n).divisors.filter (fun c => 1 < c),
          (c : ℝ) * jordan k (n / c) := by
        refine Finset.sum_pos' (fun c hc => ?_) ⟨Nat.gcd r n, hmem, ?_⟩
        · simp only [Finset.mem_filter, Nat.mem_divisors] at hc
          have hcn : c ∣ n := dvd_trans hc.1.1 (Nat.gcd_dvd_right r n)
          have hdpos : 0 < n / c := Nat.div_pos (Nat.le_of_dvd (by omega) hcn) (by omega)
          exact mul_nonneg (Nat.cast_nonneg c) (le_of_lt (jordan_pos hdpos hk))
        · have hcn : Nat.gcd r n ∣ n := Nat.gcd_dvd_right r n
          have hdpos : 0 < n / Nat.gcd r n := Nat.div_pos (Nat.le_of_dvd (by omega) hcn) (by omega)
          exact mul_pos (by exact_mod_cast (by omega : 0 < Nat.gcd r n)) (jordan_pos hdpos hk)
      linarith
    · intro hω
      have : NeZero n := ⟨by omega⟩
      have hprim : IsPrimitiveRoot (theta n) n := by
        unfold theta; exact Complex.isPrimitiveRoot_exp n (by omega)
      obtain ⟨r, hr, rfl⟩ := hprim.eq_pow_of_pow_eq_one hω.pow_eq_one
      have hcop : Nat.Coprime r n := (theta_pow_isPrimitiveRoot_iff n r (by omega)).mp hω
      refine ⟨⟨r, hr, rfl⟩, ?_⟩
      have hθ : theta n ^ r = Complex.exp (((2 * π * (r : ℝ) / n : ℝ) : ℂ) * Complex.I) := by
        simp only [theta, ← Complex.exp_nat_mul]
        push_cast; congr 1; ring
      have hphase : ((-1 : ℂ) ^ (r : ℤ)) *
          Complex.exp (-((n : ℂ) * ((2 * π * (r : ℝ) / n : ℝ) : ℂ) / 2) * Complex.I) = 1 := by
        have hnC0 : (n : ℂ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
        have harg : -((n : ℂ) * ((2 * π * (r : ℝ) / n : ℝ) : ℂ) / 2) * Complex.I =
            ((r : ℤ) : ℂ) * (-(↑π * Complex.I)) := by
          push_cast; field_simp [hnC0]
        rw [harg, Complex.exp_int_mul, Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one]
        rw [← mul_zpow, neg_mul_neg, one_mul, one_zpow]
      have hC : aeval (theta n ^ r) (tgcd n k) =
          (((-1 : ℝ) ^ (r : ℤ) * pencilTrig n k 0 (2 * π * (r : ℝ) / n) : ℝ) : ℂ) := by
        symm
        push_cast
        rw [pencilTrig_eq_complex, ← mul_assoc, hphase, one_mul, ← hθ]
        simp [pencil]
      have hgrid := pencilTrig_on_grid n k (by omega) 0 (r : ℤ)
      have hargR : 2 * π * ((r : ℤ) : ℝ) / (n : ℝ) = 2 * π * (r : ℝ) / (n : ℝ) := by push_cast; rfl
      rw [hargR] at hgrid
      rw [hC, hgrid]
      have hgcd : Int.gcd (r : ℤ) n = 1 := hcop
      rw [hgcd]
      have hempty : (1 : ℕ).divisors.filter (fun c => 1 < c) = ∅ := by
        simp [Finset.eq_empty_iff_forall_notMem]
      rw [hempty, Finset.sum_empty, hil]
      push_cast; ring

/-! ## Helper lemmas on `deltaR` and `def_pencilTrig_delta` -/

lemma deltaR_nonneg (n k r : ℕ) (hn : 3 ≤ n) (hk : 1 ≤ k) :
    0 ≤ deltaR n k r := by
  unfold deltaR
  have h0mem : (0 : ℝ) ∈ Set.Ioo (-(π / 2)) (π / 2) := ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  refine le_trans ?_ (le_iSup₂ (f := fun u (_ : u ∈ Set.Ioo (-(π / 2)) (π / 2)) =>
    (((1 / 2) * ((-1 : ℝ) ^ r * pencilTrig n k (il n (tgcd n k)) ((2 * π * r + 2 * u) / n) /
      Real.cos u) : ℝ) : EReal)) 0 h0mem)
  have hgrid := (thm_III_1_a n k hn hk).2.1 (il n (tgcd n k)) (r : ℤ)
  have harg : (2 * π * (r : ℝ) + 2 * (0 : ℝ)) / (n : ℝ) = 2 * π * ((r : ℤ) : ℝ) / (n : ℝ) := by
    push_cast; ring
  have hval : 0 ≤ (1 / 2) * ((-1 : ℝ) ^ r *
      pencilTrig n k (il n (tgcd n k)) ((2 * π * (r : ℝ) + 2 * (0 : ℝ)) / (n : ℝ)) / Real.cos 0) := by
    rw [harg, Real.cos_zero, div_one, ← zpow_natCast (-1 : ℝ) r, hgrid, sub_self, mul_zero, zero_add]
    refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun c hc => ?_)
    simp only [Finset.mem_filter, Nat.mem_divisors] at hc
    have hcn : c ∣ n := dvd_trans hc.1.1 (Int.natCast_dvd_natCast.mp (Int.gcd_dvd_right (r : ℤ) n))
    have hdpos : 0 < n / c := Nat.div_pos (Nat.le_of_dvd (by omega) hcn) (by omega)
    exact mul_nonneg (Nat.cast_nonneg c) (le_of_lt (jordan_pos hdpos hk))
  exact_mod_cast hval

/-- Definition 16: `P_α(θ)` is real, and `δ_r ∈ [0, +∞]`. -/
theorem def_pencilTrig_delta (n k : ℕ) (hn : 3 ≤ n) (hk : 1 ≤ k) :
    (∀ α θ : ℝ, (Complex.exp (-((n : ℂ) * (θ : ℂ) / 2) * Complex.I) *
      aeval (Complex.exp ((θ : ℂ) * Complex.I)) (pencil n (tgcd n k) α)).im = 0) ∧
      ∀ r : ℕ, r < n → 0 ≤ deltaR n k r :=
  ⟨fun α θ => aeval_Tspace_palindromic_im_zero (tgcd_mem_Tspace n k) α θ,
   fun r _ => deltaR_nonneg n k r hn hk⟩

lemma deltaR_noncoprime_ge (n k r : ℕ) (hn : 3 ≤ n) (hk : 1 ≤ k) :
    ((((1 / 2) * ∑ c ∈ (Nat.gcd r n).divisors.filter (fun c => 1 < c),
        (c : ℝ) * jordan k (n / c) : ℝ)) : EReal) ≤ deltaR n k r := by
  unfold deltaR
  have h0mem : (0 : ℝ) ∈ Set.Ioo (-(π / 2)) (π / 2) := ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  refine le_trans ?_ (le_iSup₂ (f := fun u (_ : u ∈ Set.Ioo (-(π / 2)) (π / 2)) =>
    (((1 / 2) * ((-1 : ℝ) ^ r * pencilTrig n k (il n (tgcd n k)) ((2 * π * r + 2 * u) / n) /
      Real.cos u) : ℝ) : EReal)) 0 h0mem)
  have hgrid := (thm_III_1_a n k hn hk).2.1 (il n (tgcd n k)) (r : ℤ)
  have harg : (2 * π * (r : ℝ) + 2 * (0 : ℝ)) / (n : ℝ) = 2 * π * ((r : ℤ) : ℝ) / (n : ℝ) := by
    push_cast; ring
  have hval : (1 / 2) * ∑ c ∈ (Nat.gcd r n).divisors.filter (fun c => 1 < c),
        (c : ℝ) * jordan k (n / c) ≤
      (1 / 2) * ((-1 : ℝ) ^ r *
        pencilTrig n k (il n (tgcd n k)) ((2 * π * (r : ℝ) + 2 * (0 : ℝ)) / (n : ℝ)) / Real.cos 0) := by
    rw [harg, Real.cos_zero, div_one, ← zpow_natCast (-1 : ℝ) r, hgrid, sub_self, mul_zero, zero_add]
    exact le_rfl
  exact_mod_cast hval

lemma cotSum_no_pole_of_coprime {n r : ℕ} (hn : 1 ≤ n) (hcop : Nat.Coprime r n)
    {d : ℕ} (hd : d ∈ n.properDivisors) {u : ℝ} (hu : u ∈ Set.Icc (-(π / 2)) (π / 2)) :
    Real.sin (d * ((2 * π * r + 2 * u) / n) / 2) ≠ 0 := by
  intro hsin
  rw [Real.sin_eq_zero_iff] at hsin
  rcases hsin with ⟨m, hm⟩
  have hd_dvd : d ∣ n := (Nat.mem_properDivisors.mp hd).1
  have hd_lt : d < n := (Nat.mem_properDivisors.mp hd).2
  have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd_dvd (by omega)
  set c := n / d
  have hdc : d * c = n := Nat.mul_div_cancel' hd_dvd
  have hc2 : 2 ≤ c := by
    have : 1 < c := (Nat.lt_div_iff_mul_lt' hd_dvd 1).mpr (by omega)
    omega
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have hdcR : (d : ℝ) * (c : ℝ) = (n : ℝ) := by exact_mod_cast hdc
  have hpi : 0 < π := Real.pi_pos
  have heq : (r : ℝ) + u / π = (c : ℝ) * (m : ℝ) := by
    have hc0 : (c : ℝ) ≠ 0 := by positivity
    have h1 : (d : ℝ) * ((2 * π * r + 2 * u) / (n : ℝ)) / 2 = (π * r + u) / (c : ℝ) := by
      field_simp [hn0, hc0]
      rw [← hdcR]; ring
    rw [h1] at hm
    have h2 : π * r + u = (m : ℝ) * π * (c : ℝ) := by
      rw [eq_div_iff hc0] at hm; linarith
    field_simp [hpi.ne']
    linarith
  have hu1 : -(1 / 2 : ℝ) ≤ u / π := by
    rw [le_div_iff₀ hpi]; linarith [hu.1]
  have hu2 : u / π ≤ 1 / 2 := by
    rw [div_le_iff₀ hpi]; linarith [hu.2]
  have hcm_eq : (c : ℤ) * m = (r : ℤ) := by
    have h1 : ((r : ℤ) : ℝ) - 1 / 2 ≤ (((c : ℤ) * m : ℤ) : ℝ) := by push_cast; linarith
    have h2 : (((c : ℤ) * m : ℤ) : ℝ) ≤ ((r : ℤ) : ℝ) + 1 / 2 := by push_cast; linarith
    have h1' : (r : ℤ) - 1 < (c : ℤ) * m := by
      have : (((r : ℤ) - 1 : ℤ) : ℝ) < (((c : ℤ) * m : ℤ) : ℝ) := by push_cast; linarith
      exact_mod_cast this
    have h2' : (c : ℤ) * m < (r : ℤ) + 1 := by
      have : (((c : ℤ) * m : ℤ) : ℝ) < (((r : ℤ) + 1 : ℤ) : ℝ) := by push_cast; linarith
      exact_mod_cast this
    omega
  have hcr : c ∣ r := by
    have : (c : ℤ) ∣ (r : ℤ) := ⟨m, hcm_eq.symm⟩
    exact Int.natCast_dvd_natCast.mp this
  have hcn : c ∣ n := Nat.div_dvd_of_dvd hd_dvd
  have hc1 : c ∣ 1 := hcop ▸ Nat.dvd_gcd hcr hcn
  have : c ≤ 1 := Nat.le_of_dvd one_pos hc1
  omega

lemma deltaR_integrand_coprime (n k r : ℕ) (hn : 3 ≤ n) (hk : 1 ≤ k) (hcop : Nat.Coprime r n)
    {u : ℝ} (hu : u ∈ Set.Ioo (-(π / 2)) (π / 2)) :
    (1 / 2) * ((-1 : ℝ) ^ r * pencilTrig n k (il n (tgcd n k)) ((2 * π * r + 2 * u) / n) /
      Real.cos u) =
      (1 / 2) * (Real.tan u * cotSum n k ((2 * π * r + 2 * u) / n)) := by
  by_cases hu0 : u = 0
  · subst hu0
    simp only [Real.tan_zero, zero_mul, mul_zero, add_zero, Real.cos_zero, div_one]
    have hgrid := (thm_III_1_a n k hn hk).2.1 (il n (tgcd n k)) (r : ℤ)
    rw [← zpow_natCast (-1 : ℝ) r]
    have harg : 2 * π * (r : ℝ) / (n : ℝ) = 2 * π * ((r : ℤ) : ℝ) / (n : ℝ) := by push_cast; rfl
    rw [harg, hgrid, sub_self, mul_zero, zero_add]
    have hgcd : Int.gcd (r : ℤ) n = 1 := hcop
    rw [hgcd]
    have hempty : (1 : ℕ).divisors.filter (fun c => 1 < c) = ∅ := by
      simp [Finset.eq_empty_iff_forall_notMem]
    rw [hempty, Finset.sum_empty, mul_zero]
  · have hnotgrid : ∀ z : ℤ, (2 * π * r + 2 * u) / n ≠ 2 * π * z / n := by
      intro z hz
      have hn0 : (n : ℝ) ≠ 0 := by positivity
      have h1 : 2 * π * r + 2 * u = 2 * π * z := by
        rwa [div_left_inj' hn0] at hz
      have hpi : 0 < π := Real.pi_pos
      have hu_eq : u / π = (z : ℝ) - (r : ℝ) := by
        field_simp [hpi.ne']; linarith
      have hlt1 : -(1 / 2 : ℝ) < u / π := by rw [lt_div_iff₀ hpi]; linarith [hu.1]
      have hlt2 : u / π < 1 / 2 := by rw [div_lt_iff₀ hpi]; linarith [hu.2]
      have hz_eq : z = (r : ℤ) := by
        have h1' : (((r : ℤ) - 1 : ℤ) : ℝ) < (z : ℝ) := by push_cast; linarith
        have h2' : (z : ℝ) < (((r : ℤ) + 1 : ℤ) : ℝ) := by push_cast; linarith
        have h1'' : (r : ℤ) - 1 < z := by exact_mod_cast h1'
        have h2'' : z < (r : ℤ) + 1 := by exact_mod_cast h2'
        omega
      rw [hz_eq] at h1
      have h1' : 2 * π * (r : ℝ) + 2 * u = 2 * π * (r : ℝ) := by simpa using h1
      exact hu0 (by linarith)
    rw [(thm_III_1_a n k hn hk).1 (il n (tgcd n k)) _ hnotgrid, sub_self, mul_zero, zero_mul, zero_add]
    have hn0 : (n : ℝ) ≠ 0 := by positivity
    have harg : (n : ℝ) * ((2 * π * r + 2 * u) / (n : ℝ)) / 2 = u + r * π := by
      field_simp [hn0]; ring
    rw [harg, Real.sin_add_nat_mul_pi]
    have hpow : (-1 : ℝ) ^ r * (-1 : ℝ) ^ r = 1 := by rw [← mul_pow]; norm_num
    rw [Real.tan_eq_sin_div_cos]
    have hcos_ne : Real.cos u ≠ 0 := (Real.cos_pos_of_mem_Ioo hu).ne'
    have h2 : (-1 : ℝ) ^ r * ((-1 : ℝ) ^ r * Real.sin u * cotSum n k ((2 * π * r + 2 * u) / n)) =
        Real.sin u * cotSum n k ((2 * π * r + 2 * u) / n) := by
      calc (-1 : ℝ) ^ r * ((-1 : ℝ) ^ r * Real.sin u * cotSum n k ((2 * π * r + 2 * u) / n))
          = ((-1 : ℝ) ^ r * (-1 : ℝ) ^ r) * (Real.sin u * cotSum n k ((2 * π * r + 2 * u) / n)) := by ring
        _ = Real.sin u * cotSum n k ((2 * π * r + 2 * u) / n) := by rw [hpow, one_mul]
    rw [h2]
    ring

lemma deltaR_eq_coprime (n k r : ℕ) (hn : 3 ≤ n) (hk : 1 ≤ k) (hcop : Nat.Coprime r n) :
    deltaR n k r =
      ⨆ u ∈ Set.Ioo (-(π / 2)) (π / 2),
        (((1 / 2) * (Real.tan u * cotSum n k ((2 * π * r + 2 * u) / n)) : ℝ) : EReal) := by
  unfold deltaR
  refine iSup_congr fun u => iSup_congr fun hu => ?_
  rw [deltaR_integrand_coprime n k r hn hk hcop hu]

lemma deltaR_ge_of_coprime_point (n k r : ℕ) (hn : 3 ≤ n) (hk : 1 ≤ k) (hcop : Nat.Coprime r n)
    {u : ℝ} (hu : u ∈ Set.Ioo (-(π / 2)) (π / 2)) :
    (((1 / 2) * (Real.tan u * cotSum n k ((2 * π * r + 2 * u) / n)) : ℝ) : EReal) ≤
      deltaR n k r := by
  rw [deltaR_eq_coprime n k r hn hk hcop]
  exact le_iSup₂ (f := fun u (_ : u ∈ Set.Ioo (-(π / 2)) (π / 2)) =>
    (((1 / 2) * (Real.tan u * cotSum n k ((2 * π * r + 2 * u) / n)) : ℝ) : EReal)) u hu

lemma cotSum_two_pi_sub (n k : ℕ) (θ : ℝ) :
    cotSum n k (2 * π - θ) = -cotSum n k θ := by
  unfold cotSum
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun d _ => ?_
  have harg : d * (2 * π - θ) / 2 = -(d * θ / 2) + (d : ℕ) * π := by ring
  rw [harg, Real.cot_eq_cos_div_sin, Real.cos_add_nat_mul_pi, Real.sin_add_nat_mul_pi]
  have hpow : ((-1 : ℝ) ^ d) ≠ 0 := by positivity
  rw [Real.cos_neg, Real.sin_neg, mul_div_mul_left _ _ hpow, Real.cot_eq_cos_div_sin]
  ring

lemma deltaR_symm (n k r : ℕ) (hn : 3 ≤ n) (hk : 1 ≤ k) (_hr1 : 1 ≤ r) (hrn : r < n)
    (hcop : Nat.Coprime r n) :
    deltaR n k (n - r) = deltaR n k r := by
  have hcop' : Nat.Coprime (n - r) n := by
    rw [Nat.coprime_comm] at hcop ⊢
    exact (Nat.coprime_self_sub_right (le_of_lt hrn)).mpr hcop
  rw [deltaR_eq_coprime n k (n - r) hn hk hcop', deltaR_eq_coprime n k r hn hk hcop]
  apply le_antisymm
  · refine iSup₂_le fun u hu => ?_
    have hneg : -u ∈ Set.Ioo (-(π / 2)) (π / 2) := ⟨by linarith [hu.2], by linarith [hu.1]⟩
    refine le_trans ?_ (le_iSup₂ (f := fun v (_ : v ∈ Set.Ioo (-(π / 2)) (π / 2)) =>
      (((1 / 2) * (Real.tan v * cotSum n k ((2 * π * r + 2 * v) / n)) : ℝ) : EReal)) (-u) hneg)
    have harg : (2 * π * ((n - r : ℕ) : ℝ) + 2 * u) / (n : ℝ) =
        2 * π - (2 * π * (r : ℝ) + 2 * (-u)) / (n : ℝ) := by
      have hn0 : (n : ℝ) ≠ 0 := by positivity
      rw [Nat.cast_sub (le_of_lt hrn)]
      field_simp [hn0]; ring
    rw [harg, cotSum_two_pi_sub, Real.tan_neg]
    ring_nf; exact le_rfl
  · refine iSup₂_le fun u hu => ?_
    have hneg : -u ∈ Set.Ioo (-(π / 2)) (π / 2) := ⟨by linarith [hu.2], by linarith [hu.1]⟩
    refine le_trans ?_ (le_iSup₂ (f := fun v (_ : v ∈ Set.Ioo (-(π / 2)) (π / 2)) =>
      (((1 / 2) * (Real.tan v * cotSum n k ((2 * π * ((n - r : ℕ) : ℝ) + 2 * v) / n)) : ℝ) : EReal))
      (-u) hneg)
    have harg : (2 * π * ((n - r : ℕ) : ℝ) + 2 * (-u)) / (n : ℝ) =
        2 * π - (2 * π * (r : ℝ) + 2 * u) / (n : ℝ) := by
      have hn0 : (n : ℝ) ≠ 0 := by positivity
      rw [Nat.cast_sub (le_of_lt hrn)]
      field_simp [hn0]; ring
    rw [harg, cotSum_two_pi_sub, Real.tan_neg]
    ring_nf; exact le_rfl

/-! ## Theorem III.1(b): Vieta lower bound and IVT sector upper bound -/

lemma pencil_tgcd_natDegree (n k : ℕ) (hn : 2 ≤ n) {α : ℝ} (hα : α ≠ 0) :
    (pencil n (tgcd n k) α).natDegree = n := by
  have hlt : (tgcd n k).natDegree < n := by
    by_cases h0 : tgcd n k = 0
    · rw [h0, natDegree_zero]; omega
    · refine natDegree_lt_iff_degree_lt h0 |>.mpr ?_
      rw [degree_lt_iff_coeff_zero]
      intro m hm
      rw [tgcd_coeff]; split_ifs <;> [omega; rfl]
  have h1 : (C α * (X ^ n + 1 : ℝ[X])).natDegree = n := by
    rw [natDegree_C_mul hα, natDegree_add_eq_left_of_natDegree_lt]
    · exact natDegree_X_pow n
    · rw [natDegree_one, natDegree_X_pow]; omega
  unfold pencil
  rw [natDegree_add_eq_left_of_natDegree_lt (by rw [h1]; exact hlt), h1]

lemma pencil_tgcd_coeff_n (n k : ℕ) (hn : 2 ≤ n) (α : ℝ) :
    (pencil n (tgcd n k) α).coeff n = α := by
  unfold pencil
  rw [coeff_add, coeff_C_mul, coeff_add, coeff_X_pow_self, coeff_one, tgcd_coeff]
  split_ifs <;> [omega; omega; omega; ring]

lemma pencil_tgcd_coeff_pred (n k : ℕ) (hn : 2 ≤ n) (α : ℝ) :
    (pencil n (tgcd n k) α).coeff (n - 1) = 1 := by
  unfold pencil
  rw [coeff_add, coeff_C_mul, coeff_add, coeff_X_pow, coeff_one, tgcd_coeff]
  have hgcd : Nat.gcd n (n - 1) = 1 := by
    have : n = (n - 1) + 1 := by omega
    conv_lhs => rw [this]
    simp
  split_ifs <;> try omega
  simp [hgcd]

/-- Vieta lower bound: any `α > 0` with `CircleRooted (pencil n (tgcd n k) α)` satisfies `1/n ≤ α`. -/
lemma vieta_lower_bound (n k : ℕ) (hn : 3 ≤ n) {α : ℝ} (hα : 0 < α)
    (hcr : CircleRooted (pencil n (tgcd n k) α)) :
    (1 / n : ℝ) ≤ α := by
  set p := pencil n (tgcd n k) α
  set f : ℂ[X] := p.map (algebraMap ℝ ℂ)
  have hf_deg : f.natDegree = n := by
    rw [Polynomial.natDegree_map_eq_of_injective (algebraMap ℝ ℂ).injective]
    exact pencil_tgcd_natDegree n k (by omega) hα.ne'
  have hf_lc : f.leadingCoeff = (α : ℂ) := by
    rw [Polynomial.leadingCoeff, hf_deg, Polynomial.coeff_map, pencil_tgcd_coeff_n n k (by omega) α]
    rfl
  have hsplits : f.Splits := IsAlgClosed.splits f
  have hcard : f.roots.card = f.natDegree :=
    (Polynomial.Splits.natDegree_eq_card_roots hsplits).symm
  have hcoeff_pred : f.coeff (n - 1) = (1 : ℂ) := by
    rw [Polynomial.coeff_map, pencil_tgcd_coeff_pred n k (by omega) α]
    simp
  have hvieta : f.coeff (n - 1) = f.leadingCoeff * (-f.roots.sum) := by
    have hv := Polynomial.coeff_eq_esymm_roots_of_card hcard (k := n - 1) (by omega)
    have hsub : f.natDegree - (n - 1) = 1 := by omega
    have hes : f.roots.esymm 1 = f.roots.sum := by
      simp [Multiset.esymm, Multiset.powersetCard_one]
    rw [hsub, pow_one, hes] at hv
    simpa [mul_assoc] using hv
  rw [hcoeff_pred, hf_lc] at hvieta
  have hnorm1 : (1 : ℝ) = α * ‖f.roots.sum‖ := by
    have := congrArg norm hvieta
    simp only [norm_one, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hα] at this
    exact this
  have hmultiset_norm : ∀ s : Multiset ℂ, ‖s.sum‖ ≤ (s.map norm).sum := by
    intro s
    induction s using Multiset.induction_on with
    | empty => simp
    | cons a s ih =>
      simp only [Multiset.sum_cons, Multiset.map_cons]
      exact le_trans (norm_add_le a s.sum) (add_le_add le_rfl ih)
  have hsum_le : ‖f.roots.sum‖ ≤ n := by
    calc ‖f.roots.sum‖
        ≤ (f.roots.map norm).sum := hmultiset_norm f.roots
      _ = (f.roots.map (fun _ => (1 : ℝ))).sum := by
          congr 1
          refine Multiset.map_congr rfl fun z hz => ?_
          have hroot : f.IsRoot z := Polynomial.isRoot_of_mem_roots hz
          apply hcr z
          rwa [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
      _ = (f.roots.card : ℝ) := by simp
      _ = (n : ℝ) := by rw [hcard, hf_deg]
  have hnpos : (0 : ℝ) < n := by positivity
  rw [div_le_iff₀ hnpos]
  nlinarith

/-- Sector IVT criterion: if `α > 0` and for every `r : Fin n`, `il - α < δ_r`,
then `pencil n (tgcd n k) α` is circle-rooted. -/
lemma circleRooted_of_lt_iInf_deltaR (n k : ℕ) (hn : 3 ≤ n) (_hk : 1 ≤ k) {α : ℝ} (hα : 0 < α)
    (hδ : ∀ r : Fin n, (((il n (tgcd n k) - α : ℝ) : EReal)) < deltaR n k r) :
    CircleRooted (pencil n (tgcd n k) α) := by
  have hchoose : ∀ r : Fin n, ∃ u ∈ Set.Ioo (-(π / 2)) (π / 2),
      il n (tgcd n k) - α <
        (1 / 2) * ((-1 : ℝ) ^ (r : ℕ) *
          pencilTrig n k (il n (tgcd n k)) ((2 * π * r + 2 * u) / n) / Real.cos u) := by
    intro r
    have hr := hδ r
    unfold deltaR at hr
    rw [lt_iSup_iff] at hr
    rcases hr with ⟨u, hu⟩
    rw [lt_iSup_iff] at hu
    rcases hu with ⟨hu_mem, hlt⟩
    exact ⟨u, hu_mem, by exact_mod_cast hlt⟩
  choose u hu_mem hu_lt using hchoose
  -- Define θ_j for j = 0, ..., n (with θ_n = θ_0 + 2π)
  let θ : ℕ → ℝ := fun j =>
    if h : j < n then (2 * π * j + 2 * u ⟨j, h⟩) / n
    else (2 * π * 0 + 2 * u ⟨0, by omega⟩) / n + 2 * π
  have hθ_sign : ∀ j : ℕ, j ≤ n → 0 < (-1 : ℝ) ^ j * pencilTrig n k α (θ j) := by
    intro j hj
    by_cases hjn : j < n
    · simp only [θ, hjn, ↓reduceDIte]
      have hsub := pencilTrig_sub_pencilTrig n k α (il n (tgcd n k))
        ((2 * π * j + 2 * u ⟨j, hjn⟩) / n)
      have hn0 : (n : ℝ) ≠ 0 := by positivity
      have harg : (n : ℝ) * ((2 * π * j + 2 * u ⟨j, hjn⟩) / (n : ℝ)) / 2 =
          u ⟨j, hjn⟩ + j * π := by field_simp [hn0]; ring
      rw [harg, Real.cos_add_nat_mul_pi] at hsub
      have hcos : 0 < Real.cos (u ⟨j, hjn⟩) := Real.cos_pos_of_mem_Ioo (hu_mem ⟨j, hjn⟩)
      have hlt := hu_lt ⟨j, hjn⟩
      have hpow : (-1 : ℝ) ^ j * (-1 : ℝ) ^ j = 1 := by rw [← mul_pow]; norm_num
      have h1 : 2 * (il n (tgcd n k) - α) * Real.cos (u ⟨j, hjn⟩) <
          (-1 : ℝ) ^ j * pencilTrig n k (il n (tgcd n k))
            ((2 * π * j + 2 * u ⟨j, hjn⟩) / n) := by
        have := (lt_div_iff₀ hcos).mp (by linarith : 2 * (il n (tgcd n k) - α) <
          (-1 : ℝ) ^ j * pencilTrig n k (il n (tgcd n k))
            ((2 * π * j + 2 * u ⟨j, hjn⟩) / n) / Real.cos (u ⟨j, hjn⟩))
        linarith
      have h2 : (-1 : ℝ) ^ j * pencilTrig n k α ((2 * π * j + 2 * u ⟨j, hjn⟩) / n) =
          (-1 : ℝ) ^ j * pencilTrig n k (il n (tgcd n k)) ((2 * π * j + 2 * u ⟨j, hjn⟩) / n) -
            2 * (il n (tgcd n k) - α) * Real.cos (u ⟨j, hjn⟩) := by
        linear_combination (-1 : ℝ) ^ j * hsub +
          2 * (α - il n (tgcd n k)) * Real.cos (u ⟨j, hjn⟩) * hpow
      linarith
    · have hjeq : j = n := by omega
      rw [hjeq]
      simp only [θ, lt_irrefl, ↓reduceDIte]
      rw [pencilTrig_add_two_pi, ← mul_assoc, ← mul_pow]
      norm_num
      have h0 := hu_lt ⟨0, by omega⟩
      have hsub := pencilTrig_sub_pencilTrig n k α (il n (tgcd n k))
        ((2 * π * (0 : ℕ) + 2 * u ⟨0, by omega⟩) / n)
      have hn0 : (n : ℝ) ≠ 0 := by positivity
      have harg : (n : ℝ) * ((2 * π * (0 : ℕ) + 2 * u ⟨0, by omega⟩) / (n : ℝ)) / 2 =
          u ⟨0, by omega⟩ := by field_simp [hn0]; ring
      rw [harg] at hsub
      have hcos : 0 < Real.cos (u ⟨0, by omega⟩) := Real.cos_pos_of_mem_Ioo (hu_mem ⟨0, by omega⟩)
      simp only [Nat.cast_zero, pow_zero, one_mul, mul_zero, zero_add] at h0 hsub ⊢
      have hmul0 : 2 * (il n (tgcd n k) - α) * Real.cos (u ⟨0, by omega⟩) <
          pencilTrig n k (il n (tgcd n k)) (2 * u ⟨0, by omega⟩ / n) :=
        (lt_div_iff₀ hcos).mp (by linarith)
      linarith
  have hθ_lt : ∀ j : ℕ, j < n → θ j < θ (j + 1) := by
    intro j hj
    have hnpos : (0 : ℝ) < n := by positivity
    by_cases hj1 : j + 1 < n
    · simp only [θ, hj, hj1, ↓reduceDIte]
      rw [div_lt_div_iff_of_pos_right hnpos]
      have h1 := (hu_mem ⟨j, hj⟩).2
      have h2 := (hu_mem ⟨j + 1, hj1⟩).1
      push_cast; linarith
    · have hjeq : j + 1 = n := by omega
      simp only [θ, hj, hjeq, lt_irrefl, ↓reduceDIte]
      have h1 := (hu_mem ⟨j, hj⟩).2
      have h2 := (hu_mem ⟨0, by omega⟩).1
      have hjn' : (j : ℝ) + 1 = (n : ℝ) := by exact_mod_cast hjeq
      have hrew : (2 * π * 0 + 2 * u ⟨0, by omega⟩) / (n : ℝ) + 2 * π =
          (2 * π * (n : ℝ) + 2 * u ⟨0, by omega⟩) / (n : ℝ) := by
        field_simp [hnpos.ne']; ring
      rw [hrew, div_lt_div_iff_of_pos_right hnpos]
      have hdiff : 2 * π * (n : ℝ) = 2 * π * (j : ℝ) + 2 * π := by
        rw [← hjn']; ring
      linarith
  -- By IVT, find a root φ j ∈ Ioo (θ j) (θ (j + 1)) for each j : Fin n
  have hroots : ∀ j : Fin n, ∃ φ ∈ Set.Ioo (θ j) (θ (j + 1)),
      pencilTrig n k α φ = 0 := by
    intro j
    have hlt := hθ_lt j.1 j.2
    have hs1 := hθ_sign j.1 (le_of_lt j.2)
    have hs2 := hθ_sign (j.1 + 1) (Nat.succ_le_of_lt j.2)
    have hcont : ContinuousOn (pencilTrig n k α) (Set.Icc (θ j) (θ (j + 1))) :=
      (pencilTrig_continuous n k α).continuousOn
    rcases Nat.even_or_odd j.1 with ⟨m, hm⟩ | ⟨m, hm⟩
    · have hp1 : (-1 : ℝ) ^ j.1 = 1 := by rw [hm, ← two_mul, pow_mul]; norm_num
      have hp2 : (-1 : ℝ) ^ (j.1 + 1) = -1 := by rw [pow_succ, hp1]; norm_num
      rw [hp1, one_mul] at hs1
      rw [hp2, neg_one_mul, neg_pos] at hs2
      have h0mem : (0 : ℝ) ∈ Set.Ioo (pencilTrig n k α (θ (j.1 + 1))) (pencilTrig n k α (θ j.1)) :=
        ⟨hs2, hs1⟩
      obtain ⟨φ, hφ_mem, hφ_eq⟩ := intermediate_value_Ioo' (le_of_lt hlt) hcont h0mem
      exact ⟨φ, hφ_mem, hφ_eq⟩
    · have hp1 : (-1 : ℝ) ^ j.1 = -1 := by rw [hm, pow_add, pow_mul]; norm_num
      have hp2 : (-1 : ℝ) ^ (j.1 + 1) = 1 := by rw [pow_succ, hp1]; norm_num
      rw [hp1, neg_one_mul, neg_pos] at hs1
      rw [hp2, one_mul] at hs2
      have h0mem : (0 : ℝ) ∈ Set.Ioo (pencilTrig n k α (θ j.1)) (pencilTrig n k α (θ (j.1 + 1))) :=
        ⟨hs1, hs2⟩
      obtain ⟨φ, hφ_mem, hφ_eq⟩ := intermediate_value_Ioo (le_of_lt hlt) hcont h0mem
      exact ⟨φ, hφ_mem, hφ_eq⟩
  choose φ hφ_mem hφ_zero using hroots
  -- θ is strictly monotone on [0, n]
  have hθ_mono : ∀ a b : ℕ, a ≤ b → b ≤ n → θ a ≤ θ b := by
    intro a b hab hbn
    induction b with
    | zero =>
      have ha0 : a = 0 := by omega
      rw [ha0]
    | succ b ih =>
      by_cases h : a = b + 1
      · rw [h]
      · exact le_trans (ih (by omega) (by omega)) (le_of_lt (hθ_lt b (by omega)))
  -- The n points z j = exp (i φ j) are pairwise distinct roots of f on S^1
  let z : Fin n → ℂ := fun j => Complex.exp ((φ j : ℂ) * Complex.I)
  have hz_inj : Function.Injective z := by
    intro i j hij
    by_contra hne
    have hlt_or : i.1 < j.1 ∨ j.1 < i.1 := lt_or_gt_of_ne (fun h => hne (Fin.ext h))
    have hcontra : ∀ a b : Fin n, a.1 < b.1 → z a = z b → False := by
      intro a b hab hzab
      have hφ_lt : φ a < φ b :=
        lt_of_lt_of_le (hφ_mem a).2 (le_trans (hθ_mono (a.1 + 1) b.1 hab (le_of_lt b.2))
          (le_of_lt (hφ_mem b).1))
      have hφ_diff_lt : φ b - φ a < 2 * π := by
        have h1 : θ 0 < φ a :=
          lt_of_le_of_lt (hθ_mono 0 a.1 (Nat.zero_le _) (le_of_lt a.2)) (hφ_mem a).1
        have h2 : φ b < θ n :=
          lt_of_lt_of_le (hφ_mem b).2 (hθ_mono (b.1 + 1) n b.2 le_rfl)
        have hθn : θ n = θ 0 + 2 * π := by
          have h0n : 0 < n := by omega
          simp only [θ, lt_irrefl, h0n, ↓reduceDIte, Nat.cast_zero]
        linarith
      have hexp : Complex.exp (((φ b - φ a : ℝ) : ℂ) * Complex.I) = 1 := by
        push_cast; rw [sub_mul, Complex.exp_sub, div_eq_one_iff_eq (Complex.exp_ne_zero _)]
        exact hzab.symm
      rw [Complex.exp_eq_one_iff] at hexp
      rcases hexp with ⟨m, hm⟩
      have hI0 : (Complex.I : ℂ) ≠ 0 := Complex.I_ne_zero
      have hmR : φ b - φ a = (m : ℝ) * (2 * π) := by
        have hC : ((φ b - φ a : ℝ) : ℂ) = (((m : ℝ) * (2 * π) : ℝ) : ℂ) := by
          apply mul_right_cancel₀ hI0
          push_cast at hm ⊢
          rw [mul_assoc]; exact hm
        exact Complex.ofReal_injective hC
      have hpi : 0 < π := Real.pi_pos
      have hm_gt : (0 : ℤ) < m := by
        have : (0 : ℝ) < (m : ℝ) := by nlinarith
        exact_mod_cast this
      have hm_lt : m < (1 : ℤ) := by
        have : (m : ℝ) < (1 : ℝ) := by nlinarith
        exact_mod_cast this
      omega
    rcases hlt_or with h1 | h2
    · exact hcontra i j h1 hij
    · exact hcontra j i h2 hij.symm
  set f : ℂ[X] := (pencil n (tgcd n k) α).map (algebraMap ℝ ℂ)
  have hf_deg : f.natDegree = n := by
    rw [Polynomial.natDegree_map_eq_of_injective (algebraMap ℝ ℂ).injective]
    exact pencil_tgcd_natDegree n k (by omega) hα.ne'
  have hf_ne : f ≠ 0 := by
    intro h0; rw [h0, natDegree_zero] at hf_deg; omega
  have hz_root : ∀ j : Fin n, z j ∈ f.roots := by
    intro j
    rw [Polynomial.mem_roots hf_ne, Polynomial.IsRoot.def]
    have hC := pencilTrig_eq_complex n k α (φ j)
    rw [hφ_zero j, Complex.ofReal_zero] at hC
    have hmul0 : aeval (z j) (pencil n (tgcd n k) α) = 0 := by
      exact (mul_eq_zero.mp hC.symm).resolve_left (Complex.exp_ne_zero _)
    rwa [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map] at hmul0
  set S : Finset ℂ := Finset.univ.image z
  have hS_card : S.card = n := by
    rw [Finset.card_image_of_injective _ hz_inj, Finset.card_fin]
  have hS_le : S.val ≤ f.roots := by
    rw [Multiset.le_iff_count]
    intro w
    by_cases hw : w ∈ S
    · have h1 : Multiset.count w S.val = 1 := by
        rw [Multiset.nodup_iff_count_le_one.mp S.nodup |> fun hle =>
          le_antisymm (hle w) (Multiset.one_le_count_iff_mem.mpr hw)]
      rw [h1]
      rcases Finset.mem_image.mp hw with ⟨j, _, rfl⟩
      exact Multiset.one_le_count_iff_mem.mpr (hz_root j)
    · have h0 : Multiset.count w S.val = 0 := Multiset.count_eq_zero.mpr hw
      rw [h0]; exact Nat.zero_le _
  have hroots_eq : S.val = f.roots := by
    apply Multiset.eq_of_le_of_card_le hS_le
    calc f.roots.card ≤ f.natDegree := Polynomial.card_roots' f
      _ = n := hf_deg
      _ = S.val.card := hS_card.symm
  -- Every complex root of pencil n (tgcd n k) α lies in S, hence has norm 1
  intro w hw
  have hw_mem : w ∈ f.roots := by
    rw [Polynomial.mem_roots hf_ne, Polynomial.IsRoot.def]
    rwa [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map] at hw
  have hw_S : w ∈ S := by
    change w ∈ S.val
    rwa [hroots_eq]
  rcases Finset.mem_image.mp hw_S with ⟨j, _, rfl⟩
  exact Complex.norm_exp_ofReal_mul_I (φ j)

lemma cn_set_nonempty (n k : ℕ) (hn : 3 ≤ n) (hk : 1 ≤ k) :
    {β : ℝ | 0 < β ∧ ∀ α : ℝ, β ≤ α → CircleRooted (pencil n (tgcd n k) α)}.Nonempty := by
  have hil_pos : 0 < il n (tgcd n k) := by
    rw [il_tgcd n k hn hk]
    have hsum := sum_properDivisors_jordan k n (by omega)
    have h1mem : 1 ∈ n.properDivisors := Nat.mem_properDivisors.mpr ⟨one_dvd n, by omega⟩
    have hpos : 0 < ∑ d ∈ n.properDivisors, jordan k d :=
      Finset.sum_pos' (fun d hd => le_of_lt (jordan_pos (Nat.pos_of_dvd_of_pos
        (Nat.mem_properDivisors.mp hd).1 (by omega)) hk)) ⟨1, h1mem, jordan_pos one_pos hk⟩
    linarith
  refine ⟨il n (tgcd n k) + 1, by linarith, fun α hα => ?_⟩
  refine circleRooted_of_lt_iInf_deltaR n k hn hk (by linarith) fun r => ?_
  have hneg : (((il n (tgcd n k) - α : ℝ) : EReal)) < (0 : EReal) := by
    exact_mod_cast (by linarith : il n (tgcd n k) - α < 0)
  exact lt_of_lt_of_le hneg (deltaR_nonneg n k r hn hk)

/-- Theorem III.1(b): `1/n ≤ cn(tgcd_n^(k)) ≤ il_n^(k) - min_{0 ≤ r ≤ n-1} δ_r`, and
`min_r δ_r < ∞`. -/
theorem thm_III_1_b (n k : ℕ) (hn : 3 ≤ n) (hk : 1 ≤ k) :
    (1 / n : ℝ) ≤ cn n (tgcd n k) ∧
      ((cn n (tgcd n k) : ℝ) : EReal) ≤
        ((il n (tgcd n k) : ℝ) : EReal) - (⨅ r : Fin n, deltaR n k r) ∧
      (⨅ r : Fin n, deltaR n k r) < ⊤ := by
  set S := {β : ℝ | 0 < β ∧ ∀ α : ℝ, β ≤ α → CircleRooted (pencil n (tgcd n k) α)}
  have hSne : S.Nonempty := cn_set_nonempty n k hn hk
  have hvieta : (1 / n : ℝ) ≤ cn n (tgcd n k) := by
    unfold cn
    refine le_csInf hSne fun β hβ => vieta_lower_bound n k hn hβ.1 (hβ.2 β le_rfl)
  set δmin : EReal := ⨅ r : Fin n, deltaR n k r
  have hδmin_nonneg : (0 : EReal) ≤ δmin := le_iInf fun r => deltaR_nonneg n k r hn hk
  have hδmin_lt_top : δmin < ⊤ := by
    by_contra htop
    have heq : δmin = ⊤ := top_le_iff.mp (le_of_not_gt htop)
    have hα : (0 : ℝ) < 1 / (2 * (n : ℝ)) := by positivity
    have hcr : CircleRooted (pencil n (tgcd n k) (1 / (2 * (n : ℝ)))) := by
      refine circleRooted_of_lt_iInf_deltaR n k hn hk hα fun r => ?_
      have h1 : δmin ≤ deltaR n k r := iInf_le _ r
      rw [heq] at h1
      rw [top_le_iff.mp h1]
      exact EReal.coe_lt_top _
    have hv := vieta_lower_bound n k hn hα hcr
    have hnpos : (0 : ℝ) < n := by positivity
    have : (1 / (n : ℝ)) - 1 / (2 * (n : ℝ)) = 1 / (2 * (n : ℝ)) := by field_simp [hnpos.ne']; ring
    linarith
  have hδmin_coe : ((δmin.toReal : ℝ) : EReal) = δmin :=
    EReal.coe_toReal hδmin_lt_top.ne (ne_of_gt (lt_of_lt_of_le (EReal.bot_lt_coe 0) hδmin_nonneg))
  have hαc_ge : (1 / n : ℝ) ≤ il n (tgcd n k) - δmin.toReal := by
    by_contra hlt
    push Not at hlt
    set α := (max 0 (il n (tgcd n k) - δmin.toReal) + 1 / (n : ℝ)) / 2
    have hα_pos : 0 < α := by
      have h1 : (0 : ℝ) < 1 / n := by positivity
      have h2 : 0 ≤ max 0 (il n (tgcd n k) - δmin.toReal) := le_max_left _ _
      simp only [α]; linarith
    have hα_lt : α < 1 / (n : ℝ) := by
      have h1 : max 0 (il n (tgcd n k) - δmin.toReal) < 1 / (n : ℝ) :=
        max_lt (by positivity) hlt
      simp only [α]; linarith
    have hα_gt : il n (tgcd n k) - δmin.toReal < α := by
      have h1 : il n (tgcd n k) - δmin.toReal ≤ max 0 (il n (tgcd n k) - δmin.toReal) := le_max_right _ _
      simp only [α]; linarith
    have hcr : CircleRooted (pencil n (tgcd n k) α) := by
      refine circleRooted_of_lt_iInf_deltaR n k hn hk hα_pos fun r => ?_
      have hlt_min : (((il n (tgcd n k) - α : ℝ) : EReal)) < δmin := by
        rw [← hδmin_coe]
        exact_mod_cast (by linarith : il n (tgcd n k) - α < δmin.toReal)
      exact lt_of_lt_of_le hlt_min (iInf_le _ r)
    have hv := vieta_lower_bound n k hn hα_pos hcr
    linarith
  have hcn_le : cn n (tgcd n k) ≤ il n (tgcd n k) - δmin.toReal := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have hnpos : (0 : ℝ) < 1 / (n : ℝ) := by positivity
    have hmem : il n (tgcd n k) - δmin.toReal + ε ∈ S := by
      refine ⟨by linarith, fun α hα => ?_⟩
      have hα_pos : 0 < α := by linarith
      refine circleRooted_of_lt_iInf_deltaR n k hn hk hα_pos fun r => ?_
      have hlt_min : (((il n (tgcd n k) - α : ℝ) : EReal)) < δmin := by
        rw [← hδmin_coe]
        exact_mod_cast (by linarith : il n (tgcd n k) - α < δmin.toReal)
      exact lt_of_lt_of_le hlt_min (iInf_le _ r)
    exact csInf_le ⟨1 / n, fun β hβ => vieta_lower_bound n k hn hβ.1 (hβ.2 β le_rfl)⟩ hmem
  refine ⟨hvieta, ?_, hδmin_lt_top⟩
  rw [← hδmin_coe, ← EReal.coe_sub]
  exact_mod_cast hcn_le

/-! ## Theorem III.1(c) and single-sector lower bound Remark (i) -/

lemma cotSum_sector_continuousOn (n k r : ℕ) (hn : 1 ≤ n) (hcop : Nat.Coprime r n) :
    ContinuousOn (fun u : ℝ => cotSum n k ((2 * π * r + 2 * u) / n))
      (Set.Icc (-(π / 2)) (π / 2)) := by
  unfold cotSum
  refine continuousOn_finsetSum _ fun d hd => ?_
  refine ContinuousOn.mul continuousOn_const ?_
  have hsin : ∀ u ∈ Set.Icc (-(π / 2)) (π / 2),
      Real.sin (d * ((2 * π * r + 2 * u) / n) / 2) ≠ 0 :=
    fun u hu => cotSum_no_pole_of_coprime hn hcop hd hu
  have hrew : (fun u : ℝ => Real.cot (d * ((2 * π * r + 2 * u) / n) / 2)) =
      fun u => Real.cos (d * ((2 * π * r + 2 * u) / n) / 2) /
        Real.sin (d * ((2 * π * r + 2 * u) / n) / 2) := by
    ext u; exact Real.cot_eq_cos_div_sin _
  rw [hrew]
  exact ContinuousOn.div (by fun_prop) (by fun_prop) hsin

lemma cotSum_sector_strictAntiOn (n k r : ℕ) (hn : 3 ≤ n) (hk : 1 ≤ k) (hcop : Nat.Coprime r n) :
    StrictAntiOn (fun u : ℝ => cotSum n k ((2 * π * r + 2 * u) / n))
      (Set.Icc (-(π / 2)) (π / 2)) := by
  unfold cotSum
  have h1mem : 1 ∈ n.properDivisors := Nat.mem_properDivisors.mpr ⟨one_dvd n, by omega⟩
  have hterm : ∀ d ∈ n.properDivisors,
      StrictAntiOn (fun u : ℝ => jordan k d * Real.cot (d * ((2 * π * r + 2 * u) / n) / 2))
        (Set.Icc (-(π / 2)) (π / 2)) := by
    intro d hd
    have hd_dvd : d ∣ n := (Nat.mem_properDivisors.mp hd).1
    have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd_dvd (by omega)
    have hJ : 0 < jordan k d := jordan_pos hd_pos hk
    have hcot_anti : StrictAntiOn (fun u : ℝ => Real.cot (d * ((2 * π * r + 2 * u) / n) / 2))
        (Set.Icc (-(π / 2)) (π / 2)) := by
      have hderiv : ∀ u ∈ Set.Icc (-(π / 2)) (π / 2),
          HasDerivAt (fun x : ℝ => Real.cot (d * ((2 * π * r + 2 * x) / n) / 2))
            (-(d / (n : ℝ)) / (Real.sin (d * ((2 * π * r + 2 * u) / n) / 2)) ^ 2) u := by
        intro u hu
        have hsin := cotSum_no_pole_of_coprime (by omega) hcop hd hu
        have hlin : HasDerivAt (fun x : ℝ => (d : ℝ) * ((2 * π * r + 2 * x) / (n : ℝ)) / 2)
            ((d : ℝ) / (n : ℝ)) u := by
          have hrew : (fun x : ℝ => (d : ℝ) * ((2 * π * r + 2 * x) / (n : ℝ)) / 2) =
              fun x => (d : ℝ) * (2 * π * r / (n : ℝ)) / 2 + ((d : ℝ) / (n : ℝ)) * x := by
            ext x; ring
          rw [hrew]
          have h1 := ((hasDerivAt_id' u).const_mul ((d : ℝ) / (n : ℝ))).const_add
            ((d : ℝ) * (2 * π * r / (n : ℝ)) / 2)
          convert h1 using 1; ring
        set y : ℝ := (d : ℝ) * ((2 * π * r + 2 * u) / (n : ℝ)) / 2
        have hcot : HasDerivAt Real.cot (-(1 / Real.sin y ^ 2)) y := by
          have hrew : Real.cot = fun z => Real.cos z / Real.sin z := by
            ext z; exact Real.cot_eq_cos_div_sin z
          rw [hrew]
          refine ((Real.hasDerivAt_cos y).div (Real.hasDerivAt_sin y) hsin).congr_deriv ?_
          have hsc := Real.sin_sq_add_cos_sq y
          field_simp [hsin]
          nlinarith [hsc]
        have hcomp : HasDerivAt (Real.cot ∘ fun x : ℝ => (d : ℝ) * ((2 * π * r + 2 * x) / (n : ℝ)) / 2)
            (-(1 / Real.sin y ^ 2) * ((d : ℝ) / (n : ℝ))) u :=
          HasDerivAt.comp u hcot hlin
        exact hcomp.congr_deriv (by ring)
      apply strictAntiOn_of_deriv_neg (convex_Icc _ _)
      · intro u hu
        exact (hderiv u hu).continuousAt.continuousWithinAt
      · intro u hu
        rw [interior_Icc] at hu
        have hu' : u ∈ Set.Icc (-(π / 2)) (π / 2) := Set.Ioo_subset_Icc_self hu
        rw [(hderiv u hu').deriv]
        have hsin := cotSum_no_pole_of_coprime (by omega) hcop hd hu'
        have hsq : 0 < Real.sin (d * ((2 * π * r + 2 * u) / n) / 2) ^ 2 := sq_pos_of_ne_zero hsin
        have hdn : 0 < (d : ℝ) / (n : ℝ) := by positivity
        exact div_neg_of_neg_of_pos (neg_lt_zero.mpr hdn) hsq
    exact fun a ha b hb hab => mul_lt_mul_of_pos_left (hcot_anti ha hb hab) hJ
  intro a ha b hb hab
  exact Finset.sum_lt_sum (fun d hd => le_of_lt (hterm d hd ha hb hab))
    ⟨1, h1mem, hterm 1 h1mem ha hb hab⟩

/-- Interior attainment of `deltaR n k r` when `gcd(r, n) = 1` and `H_r(-π/2) > 0 > H_r(π/2)`. -/
lemma deltaR_attained_interior (n k r : ℕ) (hn : 3 ≤ n) (hk : 1 ≤ k) (hcop : Nat.Coprime r n)
    (hpos : 0 < cotSum n k ((2 * π * r - π) / n))
    (hneg : cotSum n k ((2 * π * r + π) / n) < 0) :
    (∃ u ∈ Set.Ioo (-(π / 2)) (π / 2),
      (((1 / 2) * ((-1 : ℝ) ^ r * pencilTrig n k (il n (tgcd n k)) ((2 * π * r + 2 * u) / n) /
        Real.cos u) : ℝ) : EReal) = deltaR n k r) ∧
    deltaR n k r ≠ ⊤ ∧ deltaR n k r ≠ ⊥ := by
  set H : ℝ → ℝ := fun u => cotSum n k ((2 * π * r + 2 * u) / n)
  have hH_cont : ContinuousOn H (Set.Icc (-(π / 2)) (π / 2)) :=
    cotSum_sector_continuousOn n k r (by omega) hcop
  have hH_neg : 0 < H (-(π / 2)) := by
    simp only [H]
    convert hpos using 2; ring
  have hH_pos : H (π / 2) < 0 := by
    simp only [H]
    convert hneg using 2; ring
  -- Find η ∈ (0, π/4) such that H > 0 on [-π/2, -π/2 + η] and H < 0 on [π/2 - η, π/2]
  have h1 : ∀ᶠ u in 𝓝[Set.Icc (-(π / 2)) (π / 2)] (-(π / 2)), 0 < H u :=
    hH_cont (-(π / 2)) ⟨le_rfl, by linarith [Real.pi_pos]⟩ |>.eventually (Ioi_mem_nhds hH_neg)
  have h2 : ∀ᶠ u in 𝓝[Set.Icc (-(π / 2)) (π / 2)] (π / 2), H u < 0 :=
    hH_cont (π / 2) ⟨by linarith [Real.pi_pos], le_rfl⟩ |>.eventually (Iio_mem_nhds hH_pos)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at h1 h2
  rcases h1 with ⟨δ₁, hδ₁, h1⟩
  rcases h2 with ⟨δ₂, hδ₂, h2⟩
  set η := min (min (δ₁ / 2) (δ₂ / 2)) (π / 4)
  have hη_pos : 0 < η := lt_min (lt_min (by linarith) (by linarith)) (by linarith [Real.pi_pos])
  have hη_le1 : η < δ₁ := lt_of_le_of_lt (le_trans (min_le_left _ _) (min_le_left _ _)) (by linarith)
  have hη_le2 : η < δ₂ := lt_of_le_of_lt (le_trans (min_le_left _ _) (min_le_right _ _)) (by linarith)
  have hη_lepi : η ≤ π / 4 := min_le_right _ _
  set K : Set ℝ := Set.Icc (-(π / 2) + η) (π / 2 - η)
  have hK_sub : K ⊆ Set.Ioo (-(π / 2)) (π / 2) := fun u hu => ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have hK_ne : K.Nonempty := ⟨0, by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  set f : ℝ → ℝ := fun u => (1 / 2) * (Real.tan u * H u)
  have hf_cont : ContinuousOn f K := by
    refine ContinuousOn.mul continuousOn_const (ContinuousOn.mul ?_
      (hH_cont.mono (Set.Subset.trans hK_sub Set.Ioo_subset_Icc_self)))
    intro u hu
    exact (Real.continuousAt_tan.mpr (by
      have h := hK_sub hu
      intro hcos
      exact (Real.cos_pos_of_mem_Ioo h).ne' hcos)).continuousWithinAt
  obtain ⟨u₀, hu₀K, hu₀_max⟩ := isCompact_Icc.exists_isMaxOn hK_ne hf_cont
  have hu₀_Ioo : u₀ ∈ Set.Ioo (-(π / 2)) (π / 2) := hK_sub hu₀K
  have hfu₀_nonneg : 0 ≤ f u₀ := by
    have h0K : (0 : ℝ) ∈ K := ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    have hle : f 0 ≤ f u₀ := hu₀_max h0K
    simp only [f, Real.tan_zero, zero_mul, mul_zero] at hle
    exact hle
  have hmax_all : ∀ u ∈ Set.Ioo (-(π / 2)) (π / 2), f u ≤ f u₀ := by
    intro u hu
    by_cases huK : u ∈ K
    · exact hu₀_max huK
    · have hlt_or : u < -(π / 2) + η ∨ π / 2 - η < u := by
        simp only [K, Set.mem_Icc, not_and_or, not_le] at huK; exact huK
      rcases hlt_or with hleft | hright
      · have hHu : 0 < H u := h1 (by
          rw [Real.dist_eq, abs_lt]
          constructor <;> linarith [hu.1]) ⟨le_of_lt hu.1, le_of_lt hu.2⟩
        have htan : Real.tan u < 0 := by
          rw [Real.tan_eq_sin_div_cos]
          exact div_neg_of_neg_of_pos
            (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_pos]) (by linarith [hu.1, Real.pi_pos]))
            (Real.cos_pos_of_mem_Ioo hu)
        have hfu : f u < 0 := by
          simp only [f]; nlinarith
        linarith
      · have hHu : H u < 0 := h2 (by
          rw [Real.dist_eq, abs_lt]
          constructor <;> linarith [hu.2]) ⟨le_of_lt hu.1, le_of_lt hu.2⟩
        have htan : 0 < Real.tan u := by
          rw [Real.tan_eq_sin_div_cos]
          exact div_pos
            (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_pos]) (by linarith [hu.2, Real.pi_pos]))
            (Real.cos_pos_of_mem_Ioo hu)
        have hfu : f u < 0 := by
          simp only [f]; nlinarith
        linarith
  have hδ_eq : deltaR n k r = (f u₀ : EReal) := by
    rw [deltaR_eq_coprime n k r hn hk hcop]
    apply le_antisymm
    · refine iSup₂_le fun u hu => ?_
      exact_mod_cast hmax_all u hu
    · exact le_iSup₂ (f := fun u (_ : u ∈ Set.Ioo (-(π / 2)) (π / 2)) => (f u : EReal)) u₀ hu₀_Ioo
  refine ⟨⟨u₀, hu₀_Ioo, ?_⟩, ?_, ?_⟩
  · rw [deltaR_integrand_coprime n k r hn hk hcop hu₀_Ioo, hδ_eq]
  · rw [hδ_eq]; exact EReal.coe_ne_top _
  · rw [hδ_eq]; exact EReal.coe_ne_bot _

/-- Core lower bound (Theorem III.1(c) + Remark (i)):
For ANY single coprime sector `r < n` with `H_r(-π/2) > 0 > H_r(π/2)`, if
`α_c = il - δ_r > 0`, then `p_{α_c}` has a root on `S^1` of even multiplicity `≥ 2`,
`p_α` is not circle-rooted on `(α_c - ε, α_c)` for some `ε > 0`, and `α_c ≤ cn(tgcd_n^(k))`. -/
lemma single_sector_lower_bound (n k r : ℕ) (hn : 3 ≤ n) (hk : 1 ≤ k) (_hr : r < n)
    (hcop : Nat.Coprime r n)
    (hpos : 0 < cotSum n k ((2 * π * r - π) / n))
    (hneg : cotSum n k ((2 * π * r + π) / n) < 0)
    (hαc_pos : 0 < il n (tgcd n k) - (deltaR n k r).toReal) :
    let αc := il n (tgcd n k) - (deltaR n k r).toReal
    (∃ z : ℂ, ‖z‖ = 1 ∧ 2 ≤ rootMultiplicity z ((pencil n (tgcd n k) αc).map (algebraMap ℝ ℂ)) ∧
      Even (rootMultiplicity z ((pencil n (tgcd n k) αc).map (algebraMap ℝ ℂ)))) ∧
    (∃ ε : ℝ, 0 < ε ∧ ∀ α ∈ Set.Ioo (αc - ε) αc, ¬ CircleRooted (pencil n (tgcd n k) α)) ∧
    αc ≤ cn n (tgcd n k) := by
  intro αc
  obtain ⟨⟨u₀, hu₀_mem, hu₀_eq⟩, hne_top, hne_bot⟩ :=
    deltaR_attained_interior n k r hn hk hcop hpos hneg
  set δr := (deltaR n k r).toReal
  have hδr_coe : (δr : EReal) = deltaR n k r := EReal.coe_toReal hne_top hne_bot
  set θ₀ : ℝ := (2 * π * r + 2 * u₀) / n
  set z₀ : ℂ := Complex.exp ((θ₀ : ℂ) * Complex.I)
  have hδr_val : (1 / 2) * ((-1 : ℝ) ^ r * pencilTrig n k (il n (tgcd n k)) θ₀ / Real.cos u₀) = δr := by
    have : (((1 / 2) * ((-1 : ℝ) ^ r * pencilTrig n k (il n (tgcd n k)) θ₀ / Real.cos u₀) : ℝ) : EReal) =
        (δr : EReal) := hu₀_eq.trans hδr_coe.symm
    exact_mod_cast this
  -- On the entire sector J_r = ((2πr - π)/n, (2πr + π)/n), (-1)^r * P_{αc}(θ) ≤ 0, with equality at θ₀
  have hP_le : ∀ u ∈ Set.Ioo (-(π / 2)) (π / 2),
      (-1 : ℝ) ^ r * pencilTrig n k αc ((2 * π * r + 2 * u) / n) ≤ 0 := by
    intro u hu
    have hle_sup : (((1 / 2) * ((-1 : ℝ) ^ r * pencilTrig n k (il n (tgcd n k))
        ((2 * π * r + 2 * u) / n) / Real.cos u) : ℝ) : EReal) ≤ (δr : EReal) := by
      rw [hδr_coe]
      exact le_iSup₂ (f := fun v (_ : v ∈ Set.Ioo (-(π / 2)) (π / 2)) =>
        (((1 / 2) * ((-1 : ℝ) ^ r * pencilTrig n k (il n (tgcd n k))
          ((2 * π * r + 2 * v) / n) / Real.cos v) : ℝ) : EReal)) u hu
    have hleR : (1 / 2) * ((-1 : ℝ) ^ r * pencilTrig n k (il n (tgcd n k))
        ((2 * π * r + 2 * u) / n) / Real.cos u) ≤ δr := by exact_mod_cast hle_sup
    have hcos : 0 < Real.cos u := Real.cos_pos_of_mem_Ioo hu
    have hsub := pencilTrig_sub_pencilTrig n k αc (il n (tgcd n k)) ((2 * π * r + 2 * u) / n)
    have hn0 : (n : ℝ) ≠ 0 := by positivity
    have harg : (n : ℝ) * ((2 * π * r + 2 * u) / (n : ℝ)) / 2 = u + r * π := by
      field_simp [hn0]; ring
    rw [harg, Real.cos_add_nat_mul_pi] at hsub
    have hpow : (-1 : ℝ) ^ r * (-1 : ℝ) ^ r = 1 := by rw [← mul_pow]; norm_num
    have hmul : (-1 : ℝ) ^ r * pencilTrig n k (il n (tgcd n k)) ((2 * π * r + 2 * u) / n) ≤
        2 * δr * Real.cos u := by
      have := (div_le_iff₀ hcos).mp (by linarith : (-1 : ℝ) ^ r * pencilTrig n k (il n (tgcd n k))
        ((2 * π * r + 2 * u) / n) / Real.cos u ≤ 2 * δr)
      linarith
    have hrel : (-1 : ℝ) ^ r * pencilTrig n k αc ((2 * π * r + 2 * u) / n) =
        (-1 : ℝ) ^ r * pencilTrig n k (il n (tgcd n k)) ((2 * π * r + 2 * u) / n) -
          2 * δr * Real.cos u := by
      have hαdef : αc - il n (tgcd n k) = -δr := by simp [αc, δr]
      rw [hαdef] at hsub
      linear_combination (-1 : ℝ) ^ r * hsub - 2 * δr * Real.cos u * hpow
    linarith
  have hP_zero : pencilTrig n k αc θ₀ = 0 := by
    have hcos : 0 < Real.cos u₀ := Real.cos_pos_of_mem_Ioo hu₀_mem
    have hsub := pencilTrig_sub_pencilTrig n k αc (il n (tgcd n k)) θ₀
    have hn0 : (n : ℝ) ≠ 0 := by positivity
    have harg : (n : ℝ) * θ₀ / 2 = u₀ + r * π := by
      simp only [θ₀]; field_simp [hn0]; ring
    rw [harg, Real.cos_add_nat_mul_pi] at hsub
    have hpow : (-1 : ℝ) ^ r * (-1 : ℝ) ^ r = 1 := by rw [← mul_pow]; norm_num
    have hmul : (-1 : ℝ) ^ r * pencilTrig n k (il n (tgcd n k)) θ₀ = 2 * δr * Real.cos u₀ := by
      have := (div_eq_iff hcos.ne').mp (by linarith : (-1 : ℝ) ^ r * pencilTrig n k (il n (tgcd n k)) θ₀ /
        Real.cos u₀ = 2 * δr)
      linarith
    have h1 : (-1 : ℝ) ^ r * pencilTrig n k αc θ₀ = 0 := by
      have hαdef : αc - il n (tgcd n k) = -δr := by simp [αc, δr]
      rw [hαdef] at hsub
      linear_combination (-1 : ℝ) ^ r * hsub - 2 * δr * Real.cos u₀ * hpow + hmul
    exact (mul_eq_zero.mp h1).resolve_left (by positivity)
  -- Part 1: z₀ is a root on S^1 of even multiplicity ≥ 2
  set f : ℂ[X] := (pencil n (tgcd n k) αc).map (algebraMap ℝ ℂ)
  have hf_deg : f.natDegree = n := by
    rw [Polynomial.natDegree_map_eq_of_injective (algebraMap ℝ ℂ).injective]
    exact pencil_tgcd_natDegree n k (by omega) hαc_pos.ne'
  have hf_ne : f ≠ 0 := by intro h0; rw [h0, natDegree_zero] at hf_deg; omega
  have hz₀_root : f.IsRoot z₀ := by
    rw [Polynomial.IsRoot.def]
    have hC := pencilTrig_eq_complex n k αc θ₀
    rw [hP_zero, Complex.ofReal_zero] at hC
    have h0 := (mul_eq_zero.mp hC.symm).resolve_left (Complex.exp_ne_zero _)
    rwa [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map] at h0
  set m := f.rootMultiplicity z₀
  have hm_pos : 1 ≤ m := by
    have := (Polynomial.rootMultiplicity_pos hf_ne).mpr hz₀_root
    omega
  have hm_even : Even m := by
    obtain ⟨g, hfg, hgz₀⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd f hf_ne z₀
    have hgz₀_ne : g.eval z₀ ≠ 0 := by
      intro h0
      exact hgz₀ (Polynomial.dvd_iff_isRoot.mpr h0)
    -- Define h(θ) = i^m * exp(i * m * (θ + θ₀)/2) * exp(-i * n * θ / 2) * g.eval (exp(i θ))
    let h : ℝ → ℂ := fun θ =>
      Complex.I ^ m * Complex.exp ((m : ℂ) * ((θ : ℂ) + (θ₀ : ℂ)) / 2 * Complex.I) *
        Complex.exp (-((n : ℂ) * (θ : ℂ) / 2) * Complex.I) *
        g.eval (Complex.exp ((θ : ℂ) * Complex.I))
    have hfact : ∀ θ : ℝ, ((pencilTrig n k αc θ : ℝ) : ℂ) =
        (((2 * Real.sin ((θ - θ₀) / 2)) ^ m : ℝ) : ℂ) * h θ := by
      intro θ
      rw [pencilTrig_eq_complex, Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
      change Complex.exp (-((n : ℂ) * ↑θ / 2) * Complex.I) * f.eval (Complex.exp (↑θ * Complex.I)) = _
      rw [hfg, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub,
        Polynomial.eval_X, Polynomial.eval_C]
      have hdiff : Complex.exp ((θ : ℂ) * Complex.I) - z₀ =
          ((2 * Real.sin ((θ - θ₀) / 2) : ℝ) : ℂ) * Complex.I *
            Complex.exp (((θ : ℂ) + (θ₀ : ℂ)) / 2 * Complex.I) := by
        simp only [z₀]
        rw [Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_sin, Complex.sin]
        push_cast
        have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
        have h1 : (2 * ((Complex.exp (-((↑θ - ↑θ₀) / 2) * Complex.I) -
            Complex.exp ((↑θ - ↑θ₀) / 2 * Complex.I)) * Complex.I / 2)) * Complex.I =
            Complex.exp ((↑θ - ↑θ₀) / 2 * Complex.I) -
            Complex.exp (-((↑θ - ↑θ₀) / 2) * Complex.I) := by
          linear_combination (Complex.exp (-((↑θ - ↑θ₀) / 2) * Complex.I) -
            Complex.exp ((↑θ - ↑θ₀) / 2 * Complex.I)) * hI2
        rw [h1, sub_mul, ← Complex.exp_add, ← Complex.exp_add]
        congr 1 <;> congr 1 <;> ring
      rw [hdiff, mul_pow, mul_pow, ← Complex.exp_nat_mul]
      push_cast
      simp only [h]
      have harg : (m : ℂ) * (((θ : ℂ) + (θ₀ : ℂ)) / 2 * Complex.I) =
          (m : ℂ) * ((θ : ℂ) + (θ₀ : ℂ)) / 2 * Complex.I := by ring
      rw [harg]
      ring
    have hh_cont : Continuous h := by
      refine Continuous.mul (Continuous.mul (Continuous.mul continuous_const ?_) ?_) ?_
      · fun_prop
      · fun_prop
      · exact g.continuous.comp (by fun_prop)
    have hh_ne : h θ₀ ≠ 0 := by
      simp only [h]
      refine mul_ne_zero (mul_ne_zero (mul_ne_zero ?_ (Complex.exp_ne_zero _)) (Complex.exp_ne_zero _)) hgz₀_ne
      exact pow_ne_zero m Complex.I_ne_zero
    -- For θ near θ₀ with θ ≠ θ₀, h(θ).im = 0, hence by continuity h(θ₀).im = 0
    have hh_im_zero : (h θ₀).im = 0 := by
      have hlim : Tendsto (fun t : ℕ => (h (θ₀ + 1 / (t + 1 : ℝ))).im) atTop (𝓝 (h θ₀).im) := by
        refine (Complex.continuous_im.comp hh_cont).continuousAt.tendsto.comp ?_
        have h0 : Tendsto (fun t : ℕ => (1 : ℝ) / (t + 1 : ℝ)) atTop (𝓝 0) :=
          tendsto_one_div_add_atTop_nhds_zero_nat
        simpa using h0.const_add θ₀
      have hev : ∀ᶠ t : ℕ in atTop, (h (θ₀ + 1 / (t + 1 : ℝ))).im = 0 := by
        filter_upwards [Filter.eventually_ge_atTop 1] with t ht
        have hsin_ne : Real.sin ((θ₀ + 1 / (t + 1 : ℝ) - θ₀) / 2) ≠ 0 := by
          have hpos' : 0 < (θ₀ + 1 / (t + 1 : ℝ) - θ₀) / 2 := by
            have : (0 : ℝ) < 1 / ((t : ℝ) + 1) := by positivity
            linarith
          have hlt' : (θ₀ + 1 / (t + 1 : ℝ) - θ₀) / 2 < π := by
            have h1 : (1 : ℝ) / (t + 1 : ℝ) ≤ 1 / 2 := by
              rw [div_le_div_iff₀ (by positivity) (by norm_num)]
              have : (1 : ℝ) ≤ t := by exact_mod_cast ht
              linarith
            linarith [Real.pi_gt_three]
          exact (Real.sin_pos_of_pos_of_lt_pi hpos' hlt').ne'
        have hpow_ne : (2 * Real.sin ((θ₀ + 1 / (t + 1 : ℝ) - θ₀) / 2)) ^ m ≠ 0 :=
          pow_ne_zero m (mul_ne_zero two_ne_zero hsin_ne)
        have hf' := congrArg Complex.im (hfact (θ₀ + 1 / (t + 1 : ℝ)))
        simp only [Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, zero_mul, add_zero] at hf'
        exact (mul_eq_zero.mp hf'.symm).resolve_left hpow_ne
      exact tendsto_nhds_unique hlim (tendsto_const_nhds.congr' (hev.mono fun t ht => ht.symm))
    have hh_re_ne : (h θ₀).re ≠ 0 := by
      intro hre0
      exact hh_ne (Complex.ext hre0 hh_im_zero)
    -- If m were odd, (-1)^r * P_{αc}(θ) would take strictly positive values on one side of θ₀
    by_contra hnot_even
    have hm_odd : Odd m := Nat.not_even_iff_odd.mp hnot_even
    have hre_cont : Continuous (fun θ : ℝ => (h θ).re) := Complex.continuous_re.comp hh_cont
    have hη_exists : ∃ η > 0, η < π / 2 ∧
        (∀ δ : ℝ, |δ| < η → u₀ + δ ∈ Set.Ioo (-(π / 2)) (π / 2) ∧
          0 < (h (θ₀ + 2 * δ / n)).re * (h θ₀).re) := by
      have hnbhd : ∀ᶠ δ : ℝ in 𝓝 0, 0 < (h (θ₀ + 2 * δ / n)).re * (h θ₀).re := by
        have hcont0 : Continuous (fun δ : ℝ => (h (θ₀ + 2 * δ / n)).re * (h θ₀).re) :=
          (hre_cont.comp (by fun_prop)).mul continuous_const
        exact hcont0.continuousAt.eventually (Ioi_mem_nhds (by
          simp only [mul_zero, zero_div, add_zero]; exact mul_self_pos.mpr hh_re_ne))
      rw [Metric.eventually_nhds_iff] at hnbhd
      rcases hnbhd with ⟨δ₁, hδ₁, hnb⟩
      set η := min (min δ₁ (π / 2)) (min (u₀ - (-(π / 2))) (π / 2 - u₀))
      have hη_pos : 0 < η := lt_min (lt_min hδ₁ (by linarith [Real.pi_pos]))
        (lt_min (by linarith [hu₀_mem.1]) (by linarith [hu₀_mem.2]))
      refine ⟨η / 2, by linarith, by linarith [min_le_right δ₁ (π / 2), min_le_left (min δ₁ (π / 2)) (min (u₀ - -(π / 2)) (π / 2 - u₀))], fun δ hδ => ?_⟩
      have hη1 : η ≤ δ₁ := le_trans (min_le_left _ _) (min_le_left _ _)
      have hη2 : η ≤ u₀ - (-(π / 2)) := le_trans (min_le_right _ _) (min_le_left _ _)
      have hη3 : η ≤ π / 2 - u₀ := le_trans (min_le_right _ _) (min_le_right _ _)
      have habs := abs_lt.mp hδ
      refine ⟨⟨by linarith, by linarith⟩, hnb ?_⟩
      rw [Real.dist_eq, sub_zero]; linarith
    rcases hη_exists with ⟨η, hη_pos, hη_pi, hη⟩
    -- Pick δ = ± η/2 so that (-1)^r * (2 * sin(δ/n))^m * (h(θ₀ + 2δ/n)).re > 0
    have hsign_val : ∀ δ : ℝ, |δ| < η →
        (-1 : ℝ) ^ r * pencilTrig n k αc (θ₀ + 2 * δ / n) ≤ 0 := by
      intro δ hδ
      have harg : θ₀ + 2 * δ / n = (2 * π * r + 2 * (u₀ + δ)) / n := by
        simp only [θ₀]; ring
      rw [harg]
      exact hP_le (u₀ + δ) (hη δ hδ).1
    have hP_re : ∀ δ : ℝ,
        pencilTrig n k αc (θ₀ + 2 * δ / n) =
          (2 * Real.sin (δ / n)) ^ m * (h (θ₀ + 2 * δ / n)).re := by
      intro δ
      have := congrArg Complex.re (hfact (θ₀ + 2 * δ / n))
      simp only [Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im, zero_mul, sub_zero] at this
      have hsub : (θ₀ + 2 * δ / n - θ₀) / 2 = δ / n := by ring
      rwa [hsub] at this
    -- Compare δ = η/2 and δ = -η/2
    have h1 := hsign_val (η / 2) (by rw [abs_of_pos (by linarith)]; linarith)
    have h2 := hsign_val (-(η / 2)) (by rw [abs_neg, abs_of_pos (by linarith)]; linarith)
    rw [hP_re (η / 2)] at h1
    rw [hP_re (-(η / 2))] at h2
    have hsin_pos : 0 < Real.sin ((η / 2) / n) := by
      refine Real.sin_pos_of_pos_of_lt_pi (by positivity) ?_
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
      calc (η / 2) / n ≤ η / 2 := div_le_self (by linarith) hn1
        _ < π := by linarith [Real.pi_pos]
    have hpow_pos : 0 < (2 * Real.sin ((η / 2) / n)) ^ m := pow_pos (by linarith) m
    have hpow_neg : (2 * Real.sin (-(η / 2) / n)) ^ m < 0 := by
      have : -(η / 2) / (n : ℝ) = -((η / 2) / (n : ℝ)) := by ring
      rw [this, Real.sin_neg, mul_neg, hm_odd.neg_pow]
      linarith
    have hs1 := (hη (η / 2) (by rw [abs_of_pos (by linarith)]; linarith)).2
    have hs2 := (hη (-(η / 2)) (by rw [abs_neg, abs_of_pos (by linarith)]; linarith)).2
    -- h(θ₀ + ...) has the same nonzero sign at +η/2 and -η/2, contradicting h1 and h2
    have hprod_le1 : (-1 : ℝ) ^ r * (h (θ₀ + 2 * (η / 2) / n)).re ≤ 0 := by
      nlinarith
    have hprod_ge2 : 0 ≤ (-1 : ℝ) ^ r * (h (θ₀ + 2 * -(η / 2) / n)).re := by
      nlinarith
    have hprod_nonpos : ((-1 : ℝ) ^ r * (h (θ₀ + 2 * (η / 2) / n)).re) *
        ((-1 : ℝ) ^ r * (h (θ₀ + 2 * -(η / 2) / n)).re) ≤ 0 := by nlinarith
    have hprod_pos : 0 < (h (θ₀ + 2 * (η / 2) / n)).re * (h (θ₀ + 2 * -(η / 2) / n)).re := by
      have hsq : 0 < (h θ₀).re * (h θ₀).re := mul_self_pos.mpr hh_re_ne
      nlinarith [mul_pos hs1 hs2]
    have hpow2 : (-1 : ℝ) ^ r * (-1 : ℝ) ^ r = 1 := by rw [← mul_pow]; norm_num
    nlinarith
  have hm_ge2 : 2 ≤ m := by
    rcases hm_even with ⟨t, ht⟩
    omega
  -- Part 2: ∃ ε > 0, ∀ α ∈ Ioo (αc - ε) αc, ¬ CircleRooted (pencil n (tgcd n k) α)
  -- via compactness of the closed arc K = S^1 \ {e^{iθ} : θ ∈ J_r}!
  have hnot_cr : ∃ ε : ℝ, 0 < ε ∧ ∀ α ∈ Set.Ioo (αc - ε) αc, ¬ CircleRooted (pencil n (tgcd n k) α) := by
    by_contra hall
    push Not at hall
    have hseq : ∀ j : ℕ, ∃ α ∈ Set.Ioo (αc - min (αc / 2) (1 / (j + 1 : ℝ))) αc,
        CircleRooted (pencil n (tgcd n k) α) := by
      intro j
      exact hall (min (αc / 2) (1 / (j + 1 : ℝ))) (lt_min (by linarith) (by positivity))
    choose α hα_mem hα_cr using hseq
    have hα_pos : ∀ j : ℕ, 0 < α j := fun j => by
      have := (hα_mem j).1
      have : min (αc / 2) (1 / (j + 1 : ℝ)) ≤ αc / 2 := min_le_left _ _
      linarith
    have hα_lt : ∀ j : ℕ, α j < αc := fun j => (hα_mem j).2
    have hα_tendsto : Tendsto α atTop (𝓝 αc) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (g := fun j : ℕ => αc - 1 / (j + 1 : ℝ))
        (h := fun _ => αc) ?_ tendsto_const_nhds ?_ ?_
      · have h0 : Tendsto (fun j : ℕ => (1 : ℝ) / ((j : ℝ) + 1)) atTop (𝓝 0) :=
          tendsto_one_div_add_atTop_nhds_zero_nat
        simpa [sub_zero] using tendsto_const_nhds.sub h0
      · exact Eventually.of_forall fun j => by
          have := (hα_mem j).1
          have : min (αc / 2) (1 / (j + 1 : ℝ)) ≤ 1 / (j + 1 : ℝ) := min_le_right _ _
          linarith
      · exact Eventually.of_forall fun j => le_of_lt (hα_lt j)
    -- Closed complement arc K in S^1
    set K : Set ℂ := (fun φ : ℝ => Complex.exp ((φ : ℂ) * Complex.I)) ''
      Set.Icc ((2 * π * r + π) / n) ((2 * π * r - π) / n + 2 * π)
    have hK_compact : IsCompact K := isCompact_Icc.image (by fun_prop)
    -- z₀ ∉ K
    have hz₀_not_K : z₀ ∉ K := by
      rintro ⟨φ, hφ, hφz⟩
      have hlt1 : θ₀ < φ := by
        have hnpos : (0 : ℝ) < n := by positivity
        have : θ₀ < (2 * π * r + π) / n := by
          simp only [θ₀]; rw [div_lt_div_iff_of_pos_right hnpos]; linarith [hu₀_mem.2]
        linarith [hφ.1]
      have hlt2 : φ - θ₀ < 2 * π := by
        have hnpos : (0 : ℝ) < n := by positivity
        have : (2 * π * r - π) / n < θ₀ := by
          simp only [θ₀]; rw [div_lt_div_iff_of_pos_right hnpos]; linarith [hu₀_mem.1]
        linarith [hφ.2]
      have hexp : Complex.exp (((φ - θ₀ : ℝ) : ℂ) * Complex.I) = 1 := by
        push_cast; rw [sub_mul, Complex.exp_sub, div_eq_one_iff_eq (Complex.exp_ne_zero _)]
        exact hφz
      rw [Complex.exp_eq_one_iff] at hexp
      rcases hexp with ⟨q, hq⟩
      have hqR : φ - θ₀ = (q : ℝ) * (2 * π) := by
        have hC : ((φ - θ₀ : ℝ) : ℂ) = (((q : ℝ) * (2 * π) : ℝ) : ℂ) := by
          apply mul_right_cancel₀ Complex.I_ne_zero
          push_cast at hq ⊢
          rw [mul_assoc]; exact hq
        exact Complex.ofReal_injective hC
      have hpi : 0 < π := Real.pi_pos
      have hq1 : (0 : ℤ) < q := by
        have : (0 : ℝ) < (q : ℝ) := by nlinarith
        exact_mod_cast this
      have hq2 : q < (1 : ℤ) := by
        have : (q : ℝ) < (1 : ℝ) := by nlinarith
        exact_mod_cast this
      omega
    -- Every root of p_{α j} lies in K
    have hroots_in_K : ∀ j : ℕ, ∀ w : ℂ, aeval w (pencil n (tgcd n k) (α j)) = 0 → w ∈ K := by
      intro j w hw
      have hw_norm : ‖w‖ = 1 := hα_cr j w hw
      -- Write w = exp (i φ) for some φ ∈ [(2πr - π)/n, (2πr - π)/n + 2π)
      set a := (2 * π * r - π) / n
      have hexists_φ : ∃ φ ∈ Set.Ico a (a + 2 * π), Complex.exp ((φ : ℂ) * Complex.I) = w := by
        have hw0 : w ≠ 0 := by intro h0; rw [h0, norm_zero] at hw_norm; norm_num at hw_norm
        set ψ := Complex.arg w
        have hψ : Complex.exp ((ψ : ℂ) * Complex.I) = w := by
          have := Complex.norm_mul_exp_arg_mul_I w
          rw [hw_norm, Complex.ofReal_one, one_mul] at this
          exact this
        set q : ℤ := ⌊(ψ - a) / (2 * π)⌋
        refine ⟨ψ - q * (2 * π), ?_, ?_⟩
        · have hpi : 0 < 2 * π := by linarith [Real.pi_pos]
          have h1 : (q : ℝ) ≤ (ψ - a) / (2 * π) := Int.floor_le _
          have h2 : (ψ - a) / (2 * π) < (q : ℝ) + 1 := Int.lt_floor_add_one _
          constructor
          · have := (le_div_iff₀ hpi).mp h1; linarith
          · have := (div_lt_iff₀ hpi).mp h2; linarith
        · push_cast
          rw [sub_mul, Complex.exp_sub, mul_assoc, Complex.exp_int_mul,
            Complex.exp_two_pi_mul_I, one_zpow, div_one, hψ]
      rcases hexists_φ with ⟨φ, hφ_Ico, hφ_eq⟩
      -- Show w ∈ K: either φ = a (use φ + 2π) or φ ≥ (2πr + π)/n (use φ)
      by_cases hgt_lo : a < φ
      · have hge_hi : (2 * π * r + π) / n ≤ φ := by
          by_contra hlt_hi
          push Not at hlt_hi
          set u := (n * φ - 2 * π * r) / 2
          have hu_mem : u ∈ Set.Ioo (-(π / 2)) (π / 2) := by
            have hnpos : (0 : ℝ) < n := by positivity
            have h1 : 2 * π * r - π < n * φ := by
              have := (div_lt_iff₀ hnpos).mp hgt_lo; linarith
            have h2 : n * φ < 2 * π * r + π := by
              have := (lt_div_iff₀ hnpos).mp hlt_hi; linarith
            exact ⟨by simp only [u]; linarith, by simp only [u]; linarith⟩
          have hφ_u : φ = (2 * π * r + 2 * u) / n := by
            have hn0 : (n : ℝ) ≠ 0 := by positivity
            simp only [u]; field_simp [hn0]; ring
          have hPα_neg : (-1 : ℝ) ^ r * pencilTrig n k (α j) φ < 0 := by
            have hle := hP_le u hu_mem
            rw [← hφ_u] at hle
            have hsub := pencilTrig_sub_pencilTrig n k (α j) αc φ
            have hn0 : (n : ℝ) ≠ 0 := by positivity
            have harg : (n : ℝ) * φ / 2 = u + r * π := by
              rw [hφ_u]; field_simp [hn0]; ring
            rw [harg, Real.cos_add_nat_mul_pi] at hsub
            have hcos : 0 < Real.cos u := Real.cos_pos_of_mem_Ioo hu_mem
            have hpow : (-1 : ℝ) ^ r * (-1 : ℝ) ^ r = 1 := by rw [← mul_pow]; norm_num
            have hrel : (-1 : ℝ) ^ r * pencilTrig n k (α j) φ =
                (-1 : ℝ) ^ r * pencilTrig n k αc φ + 2 * (α j - αc) * Real.cos u := by
              linear_combination (-1 : ℝ) ^ r * hsub + 2 * (α j - αc) * Real.cos u * hpow
            have hαj_lt := hα_lt j
            nlinarith
          have hPα_zero : pencilTrig n k (α j) φ = 0 := by
            have hC := pencilTrig_eq_complex n k (α j) φ
            rw [hφ_eq, hw, mul_zero] at hC
            exact Complex.ofReal_eq_zero.mp hC
          rw [hPα_zero, mul_zero] at hPα_neg
          exact lt_irrefl 0 hPα_neg
        exact ⟨φ, ⟨hge_hi, le_of_lt hφ_Ico.2⟩, hφ_eq⟩
      · have hφ_eq_a : φ = a := le_antisymm (not_lt.mp hgt_lo) hφ_Ico.1
        refine ⟨a + 2 * π, ⟨?_, le_rfl⟩, ?_⟩
        · have hnpos : (0 : ℝ) < n := by positivity
          have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast (by omega : 2 ≤ n)
          have hdiff : (a + 2 * π) - (2 * π * r + π) / n = 2 * π * (1 - 1 / (n : ℝ)) := by
            simp only [a]; field_simp [hnpos.ne']; ring
          have h1 : (1 : ℝ) / (n : ℝ) ≤ 1 := div_le_one_of_le₀ (by linarith) (le_of_lt hnpos)
          have hpi : 0 < π := Real.pi_pos
          nlinarith
        · push_cast
          rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one, ← hφ_eq_a, hφ_eq]
    -- For each j, list the n roots of p_{α j} as a tuple w j : Fin n → ℂ in K^n
    have htuple : ∀ j : ℕ, ∃ w : Fin n → ℂ, (∀ i : Fin n, w i ∈ K) ∧
        aeval z₀ (pencil n (tgcd n k) (α j)) = (α j : ℂ) * ∏ i : Fin n, (z₀ - w i) := by
      intro j
      set fj : ℂ[X] := (pencil n (tgcd n k) (α j)).map (algebraMap ℝ ℂ)
      have hfj_deg : fj.natDegree = n := by
        rw [Polynomial.natDegree_map_eq_of_injective (algebraMap ℝ ℂ).injective]
        exact pencil_tgcd_natDegree n k (by omega) (hα_pos j).ne'
      have hfj_lc : fj.leadingCoeff = (α j : ℂ) := by
        rw [Polynomial.leadingCoeff, hfj_deg, Polynomial.coeff_map,
          pencil_tgcd_coeff_n n k (by omega) (α j)]
        rfl
      have hfj_ne : fj ≠ 0 := by intro h0; rw [h0, natDegree_zero] at hfj_deg; omega
      have hsplits : fj.Splits := IsAlgClosed.splits fj
      have hcard_deg : fj.roots.card = fj.natDegree :=
        (Polynomial.Splits.natDegree_eq_card_roots hsplits).symm
      have hcard : fj.roots.card = n := hcard_deg.trans hfj_deg
      have hprod : C fj.leadingCoeff * (fj.roots.map fun a => X - C a).prod = fj :=
        Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C hcard_deg
      -- Convert Multiset fj.roots of cardinality n into a list / Fin n → ℂ
      obtain ⟨l, hl⟩ := Quotient.exists_rep fj.roots
      have hl_coe : (l : Multiset ℂ) = fj.roots := hl
      have hl_len : l.length = n := by
        have : Multiset.card (l : Multiset ℂ) = n := by rw [hl_coe]; exact hcard
        simpa using this
      let w : Fin n → ℂ := fun i => l.get ⟨i.1, by omega⟩
      refine ⟨w, fun i => ?_, ?_⟩
      · have hmem : w i ∈ fj.roots := by
          rw [← hl_coe]
          exact Multiset.mem_coe.mpr (List.get_mem l ⟨i.1, by omega⟩)
        have hroot : fj.IsRoot (w i) := Polynomial.isRoot_of_mem_roots hmem
        apply hroots_in_K j (w i)
        rwa [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
      · rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
        change fj.eval z₀ = _
        rw [← hprod, hfj_lc, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_multiset_prod]
        congr 1
        rw [← hl_coe, Multiset.map_map, Multiset.map_coe, Multiset.prod_coe]
        rw [← Fin.prod_ofFn]
        congr 1
        refine List.ext_get (by simp [hl_len]) fun i hi₁ hi₂ => ?_
        simp [w, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    choose w hw_K hw_eval using htuple
    have hKn_compact : IsCompact (Set.univ.pi (fun _ : Fin n => K)) :=
      isCompact_univ_pi fun _ => hK_compact
    obtain ⟨wLim, hwLim_mem, φ, hφ_mono, hw_tendsto⟩ :=
      hKn_compact.tendsto_subseq (fun j => fun i _ => hw_K j i)
    -- Pass to the limit along φ in hw_eval
    have hLHS_tendsto : Tendsto (fun j : ℕ => aeval z₀ (pencil n (tgcd n k) (α (φ j))))
        atTop (𝓝 (aeval z₀ (pencil n (tgcd n k) αc))) := by
      have hαφ : Tendsto (fun j : ℕ => α (φ j)) atTop (𝓝 αc) :=
        hα_tendsto.comp hφ_mono.tendsto_atTop
      have hrew : ∀ β : ℝ, aeval z₀ (pencil n (tgcd n k) β) =
          (β : ℂ) * (z₀ ^ n + 1) + aeval z₀ (tgcd n k) := by
        intro β; unfold pencil
        simp [Algebra.algebraMap_eq_smul_one, Complex.real_smul]
      simp_rw [hrew]
      exact ((Complex.continuous_ofReal.continuousAt.tendsto.comp hαφ).mul tendsto_const_nhds).add
        tendsto_const_nhds
    have hRHS_tendsto : Tendsto (fun j : ℕ => (α (φ j) : ℂ) * ∏ i : Fin n, (z₀ - w (φ j) i))
        atTop (𝓝 ((αc : ℂ) * ∏ i : Fin n, (z₀ - wLim i))) := by
      have hαφ : Tendsto (fun j : ℕ => (α (φ j) : ℂ)) atTop (𝓝 (αc : ℂ)) :=
        Complex.continuous_ofReal.continuousAt.tendsto.comp (hα_tendsto.comp hφ_mono.tendsto_atTop)
      refine hαφ.mul (tendsto_finsetProd Finset.univ fun i _ => ?_)
      exact tendsto_const_nhds.sub ((continuous_apply i).continuousAt.tendsto.comp hw_tendsto)
    have hEq : aeval z₀ (pencil n (tgcd n k) αc) = (αc : ℂ) * ∏ i : Fin n, (z₀ - wLim i) :=
      tendsto_nhds_unique hLHS_tendsto (hRHS_tendsto.congr fun j => (hw_eval (φ j)).symm)
    have hz₀_eval0 : aeval z₀ (pencil n (tgcd n k) αc) = 0 := by
      rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
      exact hz₀_root
    rw [hz₀_eval0] at hEq
    have hαcC : (αc : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hαc_pos.ne'
    have hprod0 : ∏ i : Fin n, (z₀ - wLim i) = 0 :=
      (mul_eq_zero.mp hEq.symm).resolve_left hαcC
    rcases Finset.prod_eq_zero_iff.mp hprod0 with ⟨i, _, hi⟩
    have hz₀_eq : z₀ = wLim i := sub_eq_zero.mp hi
    exact hz₀_not_K (hz₀_eq ▸ hwLim_mem i (Set.mem_univ i))
  -- Part 3: αc ≤ cn n (tgcd n k)
  have hcn_ge : αc ≤ cn n (tgcd n k) := by
    rcases hnot_cr with ⟨ε, hε, hε_not⟩
    unfold cn
    refine le_csInf (cn_set_nonempty n k hn hk) fun β hβ => ?_
    by_contra hlt
    push Not at hlt
    set α := (max β (αc - ε) + αc) / 2
    have hα_gt1 : β ≤ α := by
      have h1 : β ≤ max β (αc - ε) := le_max_left _ _
      have h2 : max β (αc - ε) < αc := max_lt hlt (by linarith)
      simp only [α]; linarith
    have hα_mem : α ∈ Set.Ioo (αc - ε) αc := by
      have h1 : αc - ε ≤ max β (αc - ε) := le_max_right _ _
      have h2 : max β (αc - ε) < αc := max_lt hlt (by linarith)
      exact ⟨by simp only [α]; linarith, by simp only [α]; linarith⟩
    exact hε_not α hα_mem (hβ.2 α hα_gt1)
  refine ⟨⟨z₀, Complex.norm_exp_ofReal_mul_I θ₀, hm_ge2, hm_even⟩, hnot_cr, hcn_ge⟩

/-- Remark (i) on Theorem III.1(c): for ANY coprime sector `r < n` with `H_r(-π/2) > 0 > H_r(π/2)`,
we have `il_n^(k) - δ_r ≤ cn(tgcd_n^(k))`, without assuming `r` minimizes `δ_r`. -/
lemma cn_ge_il_sub_deltaR (n k r : ℕ) (hn : 3 ≤ n) (hk : 1 ≤ k) (hr : r < n)
    (hcop : Nat.Coprime r n)
    (hpos : 0 < cotSum n k ((2 * π * r - π) / n))
    (hneg : cotSum n k ((2 * π * r + π) / n) < 0) :
    il n (tgcd n k) - (deltaR n k r).toReal ≤ cn n (tgcd n k) := by
  by_cases hα : 0 < il n (tgcd n k) - (deltaR n k r).toReal
  · exact (single_sector_lower_bound n k r hn hk hr hcop hpos hneg hα).2.2
  · have hvieta := (thm_III_1_b n k hn hk).1
    have hnpos : (0 : ℝ) < 1 / n := by positivity
    linarith

/-- Theorem III.1(c): if `δ_{r*} = min_r δ_r`, `gcd(r*, n) = 1` and
`H((2πr* - π)/n) > 0 > H((2πr* + π)/n)`, then the supremum defining `2δ_{r*}` is attained at
an interior point of `(-π/2, π/2)`; `α_c = il_n^(k) - δ_{r*} ≥ 1/n`; `p_{α_c}` has a root on
`𝕋` of even multiplicity at least `2`; `p_α` is not circle-rooted on some `(α_c - ε, α_c)`;
hence `cn(tgcd_n^(k)) = il_n^(k) - δ_{r*}`. -/
theorem thm_III_1_c (n k : ℕ) (hn : 3 ≤ n) (hk : 1 ≤ k) (r : ℕ) (hr : r < n)
    (hmin : deltaR n k r = ⨅ r' : Fin n, deltaR n k r') (hcop : Nat.Coprime r n)
    (hpos : 0 < cotSum n k ((2 * π * r - π) / n)) (hneg : cotSum n k ((2 * π * r + π) / n) < 0) :
    (∃ u ∈ Set.Ioo (-(π / 2)) (π / 2),
      (((1 / 2) * ((-1 : ℝ) ^ r * pencilTrig n k (il n (tgcd n k)) ((2 * π * r + 2 * u) / n) /
        Real.cos u) : ℝ) : EReal) = deltaR n k r) ∧
    deltaR n k r ≠ ⊤ ∧ deltaR n k r ≠ ⊥ ∧
    ∃ αc : ℝ, αc = il n (tgcd n k) - (deltaR n k r).toReal ∧ (1 / n : ℝ) ≤ αc ∧
      (∃ z : ℂ, ‖z‖ = 1 ∧ 2 ≤ rootMultiplicity z ((pencil n (tgcd n k) αc).map (algebraMap ℝ ℂ)) ∧
        Even (rootMultiplicity z ((pencil n (tgcd n k) αc).map (algebraMap ℝ ℂ)))) ∧
      (∃ ε : ℝ, 0 < ε ∧ ∀ α ∈ Set.Ioo (αc - ε) αc, ¬ CircleRooted (pencil n (tgcd n k) α)) ∧
      cn n (tgcd n k) = αc := by
  obtain ⟨hatt, hne_top, hne_bot⟩ := deltaR_attained_interior n k r hn hk hcop hpos hneg
  obtain ⟨hvieta, hcn_le_ereal, _⟩ := thm_III_1_b n k hn hk
  rw [← hmin, ← EReal.coe_toReal hne_top hne_bot, ← EReal.coe_sub] at hcn_le_ereal
  have hcn_le : cn n (tgcd n k) ≤ il n (tgcd n k) - (deltaR n k r).toReal := by
    exact_mod_cast hcn_le_ereal
  set αc := il n (tgcd n k) - (deltaR n k r).toReal
  have hαc_ge : (1 / n : ℝ) ≤ αc := le_trans hvieta hcn_le
  have hαc_pos : 0 < αc := lt_of_lt_of_le (by positivity) hαc_ge
  obtain ⟨hmult, hnot_cr, hcn_ge⟩ :=
    single_sector_lower_bound n k r hn hk hr hcop hpos hneg hαc_pos
  exact ⟨hatt, hne_top, hne_bot, αc, rfl, hαc_ge, hmult, hnot_cr, le_antisymm hcn_le hcn_ge⟩

/-! ## Corollary II.4.1 and edge cases (via Remark III.1.1) -/

lemma jordan_isRat (k n : ℕ) : ∃ q : ℚ, jordan k n = (q : ℝ) := by
  refine ⟨(n : ℚ) ^ k * ∏ p ∈ n.primeFactors, (1 - ((p : ℚ) ^ k)⁻¹), ?_⟩
  unfold jordan
  push_cast
  rfl

lemma cotSum_two_pi_div_pos (n k : ℕ) (hn : 3 ≤ n) (hk : 1 ≤ k) :
    0 < cotSum n k (2 * π / n) := by
  unfold cotSum
  have h1mem : 1 ∈ n.properDivisors := Nat.mem_properDivisors.mpr ⟨one_dvd n, by omega⟩
  have hnpos : (0 : ℝ) < n := by positivity
  refine Finset.sum_pos' (fun d hd => ?_) ⟨1, h1mem, ?_⟩
  · have hd_dvd : d ∣ n := (Nat.mem_properDivisors.mp hd).1
    have hd_lt : d < n := (Nat.mem_properDivisors.mp hd).2
    have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd_dvd (by omega)
    have h2d : 2 * d ≤ n := by
      rcases hd_dvd with ⟨c, hc⟩
      have hc2 : 2 ≤ c := by nlinarith
      nlinarith
    have harg : (d : ℝ) * (2 * π / (n : ℝ)) / 2 = (d : ℝ) * π / (n : ℝ) := by ring
    rw [harg]
    refine mul_nonneg (le_of_lt (jordan_pos hd_pos hk)) ?_
    rw [Real.cot_eq_cos_div_sin]
    have hpos_arg : 0 < (d : ℝ) * π / (n : ℝ) := by positivity
    have hle_half : (d : ℝ) * π / (n : ℝ) ≤ π / 2 := by
      rw [div_le_div_iff₀ hnpos (by norm_num)]
      have h2dR : (2 : ℝ) * d ≤ n := by exact_mod_cast h2d
      nlinarith [Real.pi_pos]
    exact div_nonneg (Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hle_half⟩)
      (le_of_lt (Real.sin_pos_of_pos_of_lt_pi hpos_arg (by linarith [Real.pi_pos])))
  · have harg : ((1 : ℕ) : ℝ) * (2 * π / (n : ℝ)) / 2 = π / (n : ℝ) := by simp; ring
    rw [harg, jordan_one_arg, one_mul, Real.cot_eq_cos_div_sin]
    have hpos_arg : 0 < π / (n : ℝ) := by positivity
    have hlt_half : π / (n : ℝ) < π / 2 := by
      rw [div_lt_div_iff₀ hnpos (by norm_num)]
      have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
      nlinarith [Real.pi_pos]
    exact div_pos (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hlt_half⟩)
      (Real.sin_pos_of_pos_of_lt_pi hpos_arg (by linarith [Real.pi_pos]))

lemma cotSum_ne_zero_of_coprime (n k r : ℕ) (hn : 3 ≤ n) (hk : 1 ≤ k) (hcop : Nat.Coprime r n) :
    cotSum n k (2 * π * r / n) ≠ 0 := by
  intro hH0
  set α := il n (tgcd n k)
  set p := pencil n (tgcd n k) α
  -- Construct rational polynomial q : ℚ[X] with q.map (algebraMap ℚ ℝ) = p
  obtain ⟨qJ, hqJ⟩ := jordan_isRat k n
  set αQ : ℚ := ((n : ℚ) ^ k - qJ) / 2
  have hαQ : (αQ : ℝ) = α := by
    simp only [α, αQ, il_tgcd n k hn hk]
    push_cast; rw [hqJ]
  set q : ℚ[X] := C αQ * (X ^ n + 1) + ∑ j ∈ Finset.Ioo 0 n, C ((Nat.gcd n j : ℚ) ^ k) * X ^ j
  have hq_map : q.map (algebraMap ℚ ℝ) = p := by
    simp only [q, p, pencil, tgcd_eq_sum]
    simp [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_sum,
      Polynomial.map_C, Polynomial.map_X, Polynomial.map_one, hαQ]
  -- Derivative characterization at any θ_s = 2πs/n with Nat.Coprime s n:
  -- aeval (theta n ^ s) (derivative p) = 0 ↔ cotSum n k (2πs/n) = 0
  have hderiv_iff : ∀ s : ℕ, Nat.Coprime s n →
      (aeval (theta n ^ s) (Polynomial.derivative p) = 0 ↔ cotSum n k (2 * π * s / n) = 0) := by
    intro s hs
    set θs : ℝ := 2 * π * s / n
    set zs : ℂ := Complex.exp ((θs : ℂ) * Complex.I)
    have hzs : zs = theta n ^ s := by
      simp only [zs, θs, theta, ← Complex.exp_nat_mul]
      push_cast; congr 1; ring
    have hP_zero : pencilTrig n k α θs = 0 := by
      have hgrid := (thm_III_1_a n k hn hk).2.1 α (s : ℤ)
      have harg : 2 * π * ((s : ℤ) : ℝ) / (n : ℝ) = θs := by push_cast; rfl
      rw [harg, sub_self, mul_zero, zero_add] at hgrid
      have hgcd : Int.gcd (s : ℤ) n = 1 := hs
      rw [hgcd] at hgrid
      have hempty : (1 : ℕ).divisors.filter (fun c => 1 < c) = ∅ := by
        simp [Finset.eq_empty_iff_forall_notMem]
      rw [hempty, Finset.sum_empty] at hgrid
      exact (mul_eq_zero.mp hgrid).resolve_left (by positivity)
    have hzs_root : aeval zs p = 0 := by
      have hC := pencilTrig_eq_complex n k α θs
      rw [hP_zero, Complex.ofReal_zero] at hC
      exact (mul_eq_zero.mp hC.symm).resolve_left (Complex.exp_ne_zero _)
    -- Compute HasDerivAt of pencilTrig n k α at θs in TWO ways!
    -- Way 1: from P_α(θ) = sin(nθ/2) * cotSum n k θ near θs
    have hderiv1 : HasDerivAt (pencilTrig n k α) ((n / 2 : ℝ) * (-1 : ℝ) ^ s * cotSum n k θs) θs := by
      rw [hasDerivAt_iff_tendsto_slope_zero]
      have hsin_deriv : HasDerivAt (fun θ : ℝ => Real.sin (n * θ / 2))
          ((n / 2 : ℝ) * (-1 : ℝ) ^ s) θs := by
        have hlin : HasDerivAt (fun θ : ℝ => (n : ℝ) * θ / 2) ((n : ℝ) / 2) θs := by
          have hrew : (fun θ : ℝ => (n : ℝ) * θ / 2) = fun θ => ((n : ℝ) / 2) * θ := by
            ext θ; ring
          rw [hrew]
          simpa using (hasDerivAt_id' θs).const_mul ((n : ℝ) / 2)
        have hcomp := (Real.hasDerivAt_sin ((n : ℝ) * θs / 2)).comp θs hlin
        have hn0 : (n : ℝ) ≠ 0 := by positivity
        have harg : (n : ℝ) * θs / 2 = 0 + s * π := by
          simp only [θs]; field_simp [hn0]; ring
        rw [harg, Real.cos_add_nat_mul_pi, Real.cos_zero, mul_one] at hcomp
        exact hcomp.congr_deriv (by ring)
      have hsin_slope : Tendsto (fun t : ℝ => t⁻¹ * Real.sin (n * (θs + t) / 2)) (𝓝[≠] 0)
          (𝓝 ((n / 2 : ℝ) * (-1 : ℝ) ^ s)) := by
        have h := hasDerivAt_iff_tendsto_slope_zero.mp hsin_deriv
        have hsin0 : Real.sin (n * θs / 2) = 0 := by
          have hn0 : (n : ℝ) ≠ 0 := by positivity
          have harg : (n : ℝ) * θs / 2 = 0 + s * π := by
            simp only [θs]; field_simp [hn0]; ring
          rw [harg, Real.sin_add_nat_mul_pi, Real.sin_zero, mul_zero]
        simpa [hsin0] using h
      have hcot_cont : ContinuousAt (cotSum n k) θs := by
        have hsec := cotSum_sector_continuousOn n k s (by omega) hs
        have h0_in : (0 : ℝ) ∈ interior (Set.Icc (-(π / 2)) (π / 2)) := by
          rw [interior_Icc]; exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
        have hcont0 : ContinuousAt (fun u : ℝ => cotSum n k ((2 * π * s + 2 * u) / n)) 0 :=
          hsec.continuousAt (mem_interior_iff_mem_nhds.mp h0_in)
        let lin : ℝ → ℝ := fun θ => (n * θ - 2 * π * s) / 2
        have hlin : ContinuousAt lin θs := by fun_prop
        have hval0 : lin θs = 0 := by
          have hn0 : (n : ℝ) ≠ 0 := by positivity
          simp only [lin, θs]; field_simp [hn0]; ring
        have hcont0' : ContinuousAt (fun u : ℝ => cotSum n k ((2 * π * s + 2 * u) / n)) (lin θs) := by
          rwa [hval0]
        have hcomp : ContinuousAt ((fun u : ℝ => cotSum n k ((2 * π * s + 2 * u) / n)) ∘ lin) θs :=
          hcont0'.comp hlin
        refine hcomp.congr (Eventually.of_forall fun θ => ?_)
        have hn0 : (n : ℝ) ≠ 0 := by positivity
        have : (2 * π * s + 2 * lin θ) / n = θ := by
          simp only [lin]; field_simp [hn0]; ring
        simp only [Function.comp_apply, this]
      have hcot_lim : Tendsto (fun t : ℝ => cotSum n k (θs + t)) (𝓝[≠] 0) (𝓝 (cotSum n k θs)) := by
        refine (hcot_cont.tendsto.comp ?_).mono_left nhdsWithin_le_nhds
        have hadd : Tendsto (fun t : ℝ => θs + t) (𝓝 0) (𝓝 (θs + 0)) :=
          tendsto_const_nhds.add tendsto_id
        simpa [add_zero] using hadd
      have hmul := hsin_slope.mul hcot_lim
      refine hmul.congr' ?_
      have hnbhd : ∀ᶠ t : ℝ in 𝓝[≠] 0, t ≠ 0 ∧ |t| < π / n := by
        refine eventually_nhdsWithin_iff.mpr ?_
        have hlt : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), |t| < π / n := by
          have : Continuous (fun t : ℝ => |t|) := continuous_abs
          exact this.continuousAt.eventually (Iio_mem_nhds (by
            simp only [abs_zero]; positivity))
        exact hlt.mono fun t ht hne => ⟨hne, ht⟩
      filter_upwards [hnbhd] with t ⟨ht0, htabs⟩
      have hnotgrid : ∀ z : ℤ, θs + t ≠ 2 * π * z / n := by
        intro z hz
        have hn0 : (n : ℝ) ≠ 0 := by positivity
        have h1 : t = 2 * π * ((z : ℝ) - s) / n := by
          simp only [θs] at hz
          have := sub_eq_of_eq_add' hz.symm
          linarith [show 2 * π * (z : ℝ) / n - 2 * π * s / n = 2 * π * ((z : ℝ) - s) / n by ring]
        have hlt : |((z : ℝ) - s)| < 1 / 2 := by
          have hpi : 0 < π := Real.pi_pos
          rw [h1, abs_div, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
            abs_of_pos hpi, abs_of_pos (by positivity : (0 : ℝ) < n)] at htabs
          rw [div_lt_div_iff_of_pos_right (by positivity : (0 : ℝ) < n)] at htabs
          nlinarith
        have hzs_eq : z = (s : ℤ) := by
          have h := abs_lt.mp hlt
          have h1' : (((s : ℤ) - 1 : ℤ) : ℝ) < (z : ℝ) := by push_cast; linarith
          have h2' : (z : ℝ) < (((s : ℤ) + 1 : ℤ) : ℝ) := by push_cast; linarith
          have h1'' : (s : ℤ) - 1 < z := by exact_mod_cast h1'
          have h2'' : z < (s : ℤ) + 1 := by exact_mod_cast h2'
          omega
        rw [hzs_eq] at h1
        have h1' : t = 0 := by
          have : ((((s : ℤ) : ℝ) - (s : ℝ))) = 0 := by push_cast; ring
          rw [this, mul_zero, zero_div] at h1
          exact h1
        exact ht0 h1'
      rw [(thm_III_1_a n k hn hk).1 α (θs + t) hnotgrid, sub_self, mul_zero, zero_mul, zero_add,
        hP_zero, sub_zero, smul_eq_mul, mul_assoc]
    -- Way 2: differentiate the complex expression e^{-inθ/2} * aeval (e^{iθ}) p at θs
    have hderiv2 : HasDerivAt (fun θ : ℝ => Complex.exp (-((n : ℂ) * (θ : ℂ) / 2) * Complex.I) *
          aeval (Complex.exp ((θ : ℂ) * Complex.I)) p)
        (Complex.exp (-((n : ℂ) * (θs : ℂ) / 2) * Complex.I) *
          (Complex.I * zs * aeval zs (Polynomial.derivative p))) θs := by
      have hexp1 : HasDerivAt (fun θ : ℝ => Complex.exp (-((n : ℂ) * (θ : ℂ) / 2) * Complex.I))
          (Complex.exp (-((n : ℂ) * (θs : ℂ) / 2) * Complex.I) * (-((n : ℂ) / 2) * Complex.I)) θs := by
        have hlin : HasDerivAt (fun θ : ℝ => -((n : ℂ) * (θ : ℂ) / 2) * Complex.I)
            (-((n : ℂ) / 2) * Complex.I) θs := by
          have h1 : HasDerivAt (fun θ : ℝ => (θ : ℂ)) 1 θs := Complex.ofRealCLM.hasDerivAt
          convert h1.const_mul (-((n : ℂ) / 2) * Complex.I) using 1
          · ext θ; ring
          · ring
        exact hlin.cexp
      have hexp2 : HasDerivAt (fun θ : ℝ => Complex.exp ((θ : ℂ) * Complex.I)) (Complex.I * zs) θs := by
        have hlin : HasDerivAt (fun θ : ℝ => (θ : ℂ) * Complex.I) Complex.I θs := by
          have h1 : HasDerivAt (fun θ : ℝ => (θ : ℂ)) 1 θs := Complex.ofRealCLM.hasDerivAt
          simpa using h1.mul_const Complex.I
        simpa [zs, mul_comm] using hlin.cexp
      have hpoly : HasDerivAt (fun w : ℂ => (p.map (algebraMap ℝ ℂ)).eval w)
          ((Polynomial.derivative (p.map (algebraMap ℝ ℂ))).eval zs) zs :=
        (p.map (algebraMap ℝ ℂ)).hasDerivAt zs
      have hpoly_comp : HasDerivAt (fun θ : ℝ => aeval (Complex.exp ((θ : ℂ) * Complex.I)) p)
          (Complex.I * zs * aeval zs (Polynomial.derivative p)) θs := by
        have hrew : (fun θ : ℝ => aeval (Complex.exp ((θ : ℂ) * Complex.I)) p) =
            (fun w : ℂ => (p.map (algebraMap ℝ ℂ)).eval w) ∘
              (fun θ : ℝ => Complex.exp ((θ : ℂ) * Complex.I)) := by
          ext θ; rw [Function.comp_apply, Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
        rw [hrew]
        have hc := hpoly.comp θs hexp2
        rw [Polynomial.derivative_map] at hc
        convert hc using 1
        rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, mul_comm]
      have hmul := hexp1.mul hpoly_comp
      convert hmul using 1
      change _ = _ * _ * aeval zs p + _
      rw [hzs_root, mul_zero, zero_add]
    have hderiv1C : HasDerivAt (fun θ : ℝ => Complex.exp (-((n : ℂ) * (θ : ℂ) / 2) * Complex.I) *
          aeval (Complex.exp ((θ : ℂ) * Complex.I)) p)
        (((n / 2 : ℝ) * (-1 : ℝ) ^ s * cotSum n k θs : ℝ) : ℂ) θs := by
      have hrew : (fun θ : ℝ => Complex.exp (-((n : ℂ) * (θ : ℂ) / 2) * Complex.I) *
          aeval (Complex.exp ((θ : ℂ) * Complex.I)) p) =
          fun θ => ((pencilTrig n k α θ : ℝ) : ℂ) := by
        ext θ; exact (pencilTrig_eq_complex n k α θ).symm
      rw [hrew]
      exact hderiv1.ofReal_comp
    have heq := hderiv2.unique hderiv1C
    rw [← hzs]
    constructor
    · intro h0
      rw [h0, mul_zero, mul_zero] at heq
      have hR : (n / 2 : ℝ) * (-1 : ℝ) ^ s * cotSum n k θs = 0 :=
        Complex.ofReal_eq_zero.mp heq.symm
      have hfac : (n / 2 : ℝ) * (-1 : ℝ) ^ s ≠ 0 := by
        refine mul_ne_zero (by positivity) (by positivity)
      exact (mul_eq_zero.mp hR).resolve_left hfac
    · intro h0
      rw [h0, mul_zero, Complex.ofReal_zero] at heq
      have h1 : Complex.I * zs * aeval zs (Polynomial.derivative p) = 0 :=
        (mul_eq_zero.mp heq).resolve_left (Complex.exp_ne_zero _)
      exact (mul_eq_zero.mp h1).resolve_left (mul_ne_zero Complex.I_ne_zero (Complex.exp_ne_zero _))
  -- Now use cyclotomic irreducibility over ℚ:
  -- aeval (theta n ^ r) (derivative q) = 0 ⇒ cyclotomic n ℚ ∣ derivative q ⇒ aeval (theta n ^ 1) (derivative q) = 0
  have hr_deriv0 : aeval (theta n ^ r) (Polynomial.derivative p) = 0 :=
    (hderiv_iff r hcop).mpr hH0
  have hr_qderiv0 : aeval (theta n ^ r) (Polynomial.derivative q) = 0 := by
    have hmap : (Polynomial.derivative q).map (algebraMap ℚ ℝ) = Polynomial.derivative p := by
      rw [← hq_map, Polynomial.derivative_map]
    rw [← hmap] at hr_deriv0
    simpa [Polynomial.aeval_map_algebraMap] using hr_deriv0
  have hprim_r : IsPrimitiveRoot (theta n ^ r) n :=
    (theta_pow_isPrimitiveRoot_iff n r (by omega)).mpr hcop
  have hprim_1 : IsPrimitiveRoot (theta n ^ 1) n :=
    (theta_pow_isPrimitiveRoot_iff n 1 (by omega)).mpr (Nat.coprime_one_left n)
  have hdvd : Polynomial.cyclotomic n ℚ ∣ Polynomial.derivative q := by
    rw [Polynomial.cyclotomic_eq_minpoly_rat hprim_r (by omega)]
    exact minpoly.dvd ℚ (theta n ^ r) hr_qderiv0
  have h1_qderiv0 : aeval (theta n ^ 1) (Polynomial.derivative q) = 0 := by
    rcases hdvd with ⟨g, hg⟩
    rw [hg, map_mul]
    have hcyc0 : aeval (theta n ^ 1) (Polynomial.cyclotomic n ℚ) = 0 := by
      rw [Polynomial.cyclotomic_eq_minpoly_rat hprim_1 (by omega)]
      exact minpoly.aeval ℚ (theta n ^ 1)
    rw [hcyc0, zero_mul]
  have h1_deriv0 : aeval (theta n ^ 1) (Polynomial.derivative p) = 0 := by
    have hmap : (Polynomial.derivative q).map (algebraMap ℚ ℝ) = Polynomial.derivative p := by
      rw [← hq_map, Polynomial.derivative_map]
    rw [← hmap]
    simpa [Polynomial.aeval_map_algebraMap] using h1_qderiv0
  have hH1_zero : cotSum n k (2 * π * (1 : ℕ) / n) = 0 :=
    (hderiv_iff 1 (Nat.coprime_one_left n)).mp h1_deriv0
  have hH1_pos := cotSum_two_pi_div_pos n k hn hk
  simp only [Nat.cast_one, mul_one] at hH1_zero
  linarith

/-- Corollary II.4.1: for `n ≥ 3` and `k ≥ 1`, `tgcd_n^(k)` is not exact:
`cn(tgcd_n^(k)) < il(tgcd_n^(k))`, equivalently `be(tgcd_n^(k)) > 0`. -/
theorem cor_II_4_1 (n k : ℕ) (hn : 3 ≤ n) (hk : 1 ≤ k) :
    cn n (tgcd n k) < il n (tgcd n k) ∧ 0 < be n (tgcd n k) ∧ tgcd n k ∉ exactSet n := by
  -- Show 0 < deltaR n k r for every r : Fin n
  have hδ_pos : ∀ r : Fin n, (0 : EReal) < deltaR n k r := by
    intro r
    by_cases hcop : Nat.Coprime r.1 n
    · have hHne := cotSum_ne_zero_of_coprime n k r.1 hn hk hcop
      have hcont := cotSum_sector_continuousOn n k r.1 (by omega) hcop
      have h0_in : (0 : ℝ) ∈ interior (Set.Icc (-(π / 2)) (π / 2)) := by
        rw [interior_Icc]; exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      have hcont0 : ContinuousAt (fun u : ℝ => cotSum n k ((2 * π * r.1 + 2 * u) / n)) 0 :=
        hcont.continuousAt (mem_interior_iff_mem_nhds.mp h0_in)
      have hval0 : cotSum n k ((2 * π * r.1 + 2 * 0) / n) = cotSum n k (2 * π * r.1 / n) := by
        congr 1; ring
      rcases lt_or_gt_of_ne hHne with hlt | hgt
      · have hnb : ∀ᶠ u : ℝ in 𝓝 0, cotSum n k ((2 * π * r.1 + 2 * u) / n) < 0 :=
          hcont0.eventually (Iio_mem_nhds (by dsimp only; rw [hval0]; exact hlt))
        rw [Metric.eventually_nhds_iff] at hnb
        rcases hnb with ⟨ε, hε, hε_lt⟩
        set u := -(min (ε / 2) (π / 4))
        have hu_neg : u < 0 := neg_lt_zero.mpr (lt_min (by linarith) (by linarith [Real.pi_pos]))
        have hu_mem : u ∈ Set.Ioo (-(π / 2)) (π / 2) := by
          have : min (ε / 2) (π / 4) ≤ π / 4 := min_le_right _ _
          exact ⟨by simp only [u]; linarith [Real.pi_pos], by simp only [u]; linarith [Real.pi_pos]⟩
        have hHu_neg : cotSum n k ((2 * π * r.1 + 2 * u) / n) < 0 := by
          refine hε_lt ?_
          rw [Real.dist_eq, sub_zero, abs_neg, abs_of_pos (lt_min (by linarith) (by linarith [Real.pi_pos]))]
          have : min (ε / 2) (π / 4) ≤ ε / 2 := min_le_left _ _
          linarith
        have htan_neg : Real.tan u < 0 := by
          rw [Real.tan_eq_sin_div_cos]
          exact div_neg_of_neg_of_pos
            (Real.sin_neg_of_neg_of_neg_pi_lt hu_neg (by linarith [hu_mem.1, Real.pi_pos]))
            (Real.cos_pos_of_mem_Ioo hu_mem)
        have hval_pos : (0 : ℝ) < (1 / 2) * (Real.tan u * cotSum n k ((2 * π * r.1 + 2 * u) / n)) := by
          nlinarith
        exact lt_of_lt_of_le (by exact_mod_cast hval_pos)
          (deltaR_ge_of_coprime_point n k r.1 hn hk hcop hu_mem)
      · have hnb : ∀ᶠ u : ℝ in 𝓝 0, 0 < cotSum n k ((2 * π * r.1 + 2 * u) / n) :=
          hcont0.eventually (Ioi_mem_nhds (by dsimp only; rw [hval0]; exact hgt))
        rw [Metric.eventually_nhds_iff] at hnb
        rcases hnb with ⟨ε, hε, hε_gt⟩
        set u := min (ε / 2) (π / 4)
        have hu_pos : 0 < u := lt_min (by linarith) (by linarith [Real.pi_pos])
        have hu_mem : u ∈ Set.Ioo (-(π / 2)) (π / 2) := by
          have : min (ε / 2) (π / 4) ≤ π / 4 := min_le_right _ _
          exact ⟨by simp only [u]; linarith [Real.pi_pos], by simp only [u]; linarith [Real.pi_pos]⟩
        have hHu_pos : 0 < cotSum n k ((2 * π * r.1 + 2 * u) / n) := by
          refine hε_gt ?_
          rw [Real.dist_eq, sub_zero, abs_of_pos hu_pos]
          have : min (ε / 2) (π / 4) ≤ ε / 2 := min_le_left _ _
          linarith
        have htan_pos : 0 < Real.tan u := by
          rw [Real.tan_eq_sin_div_cos]
          exact div_pos
            (Real.sin_pos_of_pos_of_lt_pi hu_pos (by linarith [hu_mem.2, Real.pi_pos]))
            (Real.cos_pos_of_mem_Ioo hu_mem)
        have hval_pos : (0 : ℝ) < (1 / 2) * (Real.tan u * cotSum n k ((2 * π * r.1 + 2 * u) / n)) := by
          nlinarith
        exact lt_of_lt_of_le (by exact_mod_cast hval_pos)
          (deltaR_ge_of_coprime_point n k r.1 hn hk hcop hu_mem)
    · have hgcd_gt : 1 < Nat.gcd r.1 n := by
        have hpos : 0 < Nat.gcd r.1 n := Nat.gcd_pos_of_pos_right r.1 (by omega)
        unfold Nat.Coprime at hcop; omega
      have hmem : Nat.gcd r.1 n ∈ (Nat.gcd r.1 n).divisors.filter (fun c => 1 < c) :=
        Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨dvd_rfl, (Nat.gcd_pos_of_pos_right r.1 (by omega)).ne'⟩, hgcd_gt⟩
      have hsum_pos : 0 < (1 / 2) * ∑ c ∈ (Nat.gcd r.1 n).divisors.filter (fun c => 1 < c),
          (c : ℝ) * jordan k (n / c) := by
        refine mul_pos (by norm_num) (Finset.sum_pos' (fun c hc => ?_) ⟨Nat.gcd r.1 n, hmem, ?_⟩)
        · simp only [Finset.mem_filter, Nat.mem_divisors] at hc
          have hcn : c ∣ n := dvd_trans hc.1.1 (Nat.gcd_dvd_right r.1 n)
          have hdpos : 0 < n / c := Nat.div_pos (Nat.le_of_dvd (by omega) hcn) (by omega)
          exact mul_nonneg (Nat.cast_nonneg c) (le_of_lt (jordan_pos hdpos hk))
        · have hcn : Nat.gcd r.1 n ∣ n := Nat.gcd_dvd_right r.1 n
          have hdpos : 0 < n / Nat.gcd r.1 n := Nat.div_pos (Nat.le_of_dvd (by omega) hcn) (by omega)
          exact mul_pos (by exact_mod_cast (by omega : 0 < Nat.gcd r.1 n)) (jordan_pos hdpos hk)
      exact lt_of_lt_of_le (by exact_mod_cast hsum_pos) (deltaR_noncoprime_ge n k r.1 hn hk)
  -- Since Fin n is finite and nonempty, 0 < ⨅ r : Fin n, deltaR n k r < ⊤
  have hne : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  obtain ⟨r₀, hr₀⟩ := exists_eq_ciInf_of_finite (f := fun r : Fin n => deltaR n k r)
  obtain ⟨hvieta, hcn_le, hlt_top⟩ := thm_III_1_b n k hn hk
  have hmin_pos : (0 : EReal) < ⨅ r : Fin n, deltaR n k r := by
    rw [← hr₀]; exact hδ_pos r₀
  have hmin_ne_bot : (⨅ r : Fin n, deltaR n k r) ≠ ⊥ :=
    ne_of_gt (lt_trans (EReal.bot_lt_coe 0) hmin_pos)
  have hmin_coe := EReal.coe_toReal hlt_top.ne hmin_ne_bot
  have hmin_toReal_pos : 0 < (⨅ r : Fin n, deltaR n k r).toReal := by
    rw [← hmin_coe] at hmin_pos
    exact_mod_cast hmin_pos
  rw [← hmin_coe, ← EReal.coe_sub] at hcn_le
  have hcn_leR : cn n (tgcd n k) ≤ il n (tgcd n k) - (⨅ r : Fin n, deltaR n k r).toReal := by
    exact_mod_cast hcn_le
  have hcn_lt : cn n (tgcd n k) < il n (tgcd n k) := by linarith
  have hcn_pos : 0 < cn n (tgcd n k) := lt_of_lt_of_le (by positivity) hvieta
  have hbe_pos : 0 < be n (tgcd n k) := by
    unfold be
    rw [sub_pos, one_lt_div hcn_pos]
    exact hcn_lt
  refine ⟨hcn_lt, hbe_pos, ?_⟩
  intro hmem
  exact hcn_lt.ne hmem.2

/-- Corollary II.4.1: at `n = 2`, `tgcd_2^(k)(x) = x` is exact; `tgcd_n^(0)` is the geometric
polynomial `∑_{j=1}^{n-1} x^j`. -/
theorem cor_II_4_1_edges (k : ℕ) :
    tgcd 2 k = X ∧ tgcd 2 k ∈ exactSet 2 ∧
      ∀ n : ℕ, tgcd n 0 = ∑ j ∈ Finset.Ioo 0 n, (X : ℝ[X]) ^ j := by
  have htgcd2 : tgcd 2 k = X := by
    rw [tgcd_eq_sum]
    have hIoo : Finset.Ioo 0 2 = {1} := by decide
    rw [hIoo, Finset.sum_singleton]
    simp
  refine ⟨htgcd2, ?_, fun n => ?_⟩
  · refine ⟨tgcd_mem_Tspace 2 k, ?_⟩
    rw [htgcd2]
    have hil2 : il 2 X = 1 / 2 := by
      unfold il
      have hrange : Finset.range (2 / 2 + 1) = {0, 1} := by decide
      have h0 : interlaceFun 2 0 X = -(1 / 2) := by
        simp [interlaceFun]
      have h1 : interlaceFun 2 1 X = 1 / 2 := by
        unfold interlaceFun theta
        simp only [pow_one, aeval_X, Nat.cast_ofNat]
        have harg : (2 : ℂ) * ↑π * Complex.I / (2 : ℂ) = ↑π * Complex.I := by ring
        rw [harg, Complex.exp_pi_mul_I]
        norm_num
      have hsup : (Finset.range (2 / 2 + 1)).sup' Finset.nonempty_range_add_one
          (fun r => interlaceFun 2 r X) = max (interlaceFun 2 0 X) (interlaceFun 2 1 X) := by
        simp [hrange]
      rw [hsup, h0, h1]
      norm_num
    rw [hil2]
    -- Show {β > 0 | ∀ α ≥ β, CircleRooted (pencil 2 X α)} = Set.Ici (1 / 2)
    have hcr_iff : ∀ α : ℝ, 0 < α → (CircleRooted (pencil 2 X α) ↔ 1 / 2 ≤ α) := by
      intro α hα
      constructor
      · intro hcr
        by_contra hlt
        push Not at hlt
        -- Real root z = (-1 - √(1 - 4α^2)) / (2α) < -1, so ‖z‖ > 1
        set d := Real.sqrt (1 - 4 * α ^ 2)
        have hd_pos : 0 < d := Real.sqrt_pos.mpr (by nlinarith)
        have hd_sq : d ^ 2 = 1 - 4 * α ^ 2 := Real.sq_sqrt (by nlinarith)
        set x : ℝ := (-1 - d) / (2 * α)
        have hx_root : aeval (x : ℂ) (pencil 2 X α) = 0 := by
          unfold pencil
          simp only [map_add, map_mul, map_pow, map_one, aeval_C, aeval_X,
            Algebra.algebraMap_eq_smul_one, Complex.real_smul, mul_one]
          have hR : α * (x ^ 2 + 1) + x = 0 := by
            simp only [x]
            field_simp [hα.ne']
            nlinarith [hd_sq]
          exact_mod_cast hR
        have hnorm := hcr (x : ℂ) hx_root
        simp only [Complex.norm_real, Real.norm_eq_abs] at hnorm
        have hx_lt : x < -1 := by
          simp only [x]
          rw [div_lt_iff₀ (by linarith)]
          linarith
        rw [abs_of_neg (by linarith)] at hnorm
        linarith
      · intro hα_ge z hz
        unfold pencil at hz
        simp only [map_add, map_mul, map_pow, map_one, aeval_C, aeval_X,
          Algebra.algebraMap_eq_smul_one, Complex.real_smul] at hz
        have hαC : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα.ne'
        -- (2α z + 1)^2 = 1 - 4α^2 ≤ 0, so 2α z + 1 is purely imaginary
        have hsq : (2 * (α : ℂ) * z + 1) ^ 2 = ((1 - 4 * α ^ 2 : ℝ) : ℂ) := by
          push_cast; linear_combination 4 * (α : ℂ) * hz
        have hre_sq : (2 * α * z.re + 1) ^ 2 - (2 * α * z.im) ^ 2 = 1 - 4 * α ^ 2 := by
          have := congrArg Complex.re hsq
          simp only [sq, Complex.mul_re, Complex.add_re, Complex.add_im, Complex.mul_im,
            Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im,
            Complex.re_ofNat, Complex.im_ofNat] at this
          linarith
        have him_sq : 2 * (2 * α * z.re + 1) * (2 * α * z.im) = 0 := by
          have := congrArg Complex.im hsq
          simp only [sq, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.mul_re,
            Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im,
            Complex.re_ofNat, Complex.im_ofNat] at this
          linarith
        have hre_zero : 2 * α * z.re + 1 = 0 := by
          rcases mul_eq_zero.mp him_sq with h1 | h2
          · exact (mul_eq_zero.mp h1).resolve_left two_ne_zero
          · rw [h2] at hre_sq
            nlinarith
        rw [hre_zero] at hre_sq
        have hnorm_sq : ‖z‖ ^ 2 = 1 := by
          rw [Complex.sq_norm, Complex.normSq_apply]
          have h1 : (2 * α * z.re) ^ 2 = 1 := by nlinarith
          have h2 : (2 * α * z.im) ^ 2 = 4 * α ^ 2 - 1 := by linarith
          have h4α : 4 * α ^ 2 ≠ 0 := by positivity
          have hsum : 4 * α ^ 2 * (z.re * z.re + z.im * z.im) = 4 * α ^ 2 := by nlinarith
          exact mul_left_cancel₀ h4α (by linarith)
        have hnn : 0 ≤ ‖z‖ := norm_nonneg z
        nlinarith
    have hset : {β : ℝ | 0 < β ∧ ∀ α : ℝ, β ≤ α → CircleRooted (pencil 2 X α)} = Set.Ici (1 / 2) := by
      ext β
      simp only [Set.mem_ofPred_eq, Set.mem_Ici]
      constructor
      · rintro ⟨hβ, hall⟩
        exact (hcr_iff β hβ).mp (hall β le_rfl)
      · intro hβ
        exact ⟨by linarith, fun α hα => (hcr_iff α (by linarith)).mpr (by linarith)⟩
    unfold cn
    rw [hset, csInf_Ici]
  · rw [tgcd_eq_sum]
    refine Finset.sum_congr rfl fun j _ => by simp

/-! ## Helper for converting `deltaR` bounds to `be` bounds -/

lemma be_gt_of_deltaR_ge (n k : ℕ) (hn : 3 ≤ n) (hk : 1 ≤ k) {c : ℝ}
    (_hc_pos : 0 < c) (hc_lt : c < 1)
    (hδ : ∀ r : Fin n, ((c * il n (tgcd n k) : ℝ) : EReal) ≤ deltaR n k r) :
    c / (1 - c) ≤ be n (tgcd n k) := by
  obtain ⟨hvieta, hcn_le, hlt_top⟩ := thm_III_1_b n k hn hk
  have hil_pos : 0 < il n (tgcd n k) := by
    have := (cor_II_4_1 n k hn hk).1
    have hcn_pos : 0 < cn n (tgcd n k) := lt_of_lt_of_le (by positivity) hvieta
    linarith
  have hmin_ge : ((c * il n (tgcd n k) : ℝ) : EReal) ≤ ⨅ r : Fin n, deltaR n k r :=
    le_iInf hδ
  have hmin_ne_bot : (⨅ r : Fin n, deltaR n k r) ≠ ⊥ :=
    ne_of_gt (lt_of_lt_of_le (EReal.bot_lt_coe _) hmin_ge)
  have hmin_coe := EReal.coe_toReal hlt_top.ne hmin_ne_bot
  rw [← hmin_coe] at hmin_ge hcn_le
  rw [← EReal.coe_sub] at hcn_le
  have hmin_geR : c * il n (tgcd n k) ≤ (⨅ r : Fin n, deltaR n k r).toReal := by
    exact_mod_cast hmin_ge
  have hcn_leR : cn n (tgcd n k) ≤ (1 - c) * il n (tgcd n k) := by
    have : cn n (tgcd n k) ≤ il n (tgcd n k) - (⨅ r : Fin n, deltaR n k r).toReal := by
      exact_mod_cast hcn_le
    linarith
  have hcn_pos : 0 < cn n (tgcd n k) := lt_of_lt_of_le (by positivity) hvieta
  unfold be
  have hdiv : 1 / (1 - c) ≤ il n (tgcd n k) / cn n (tgcd n k) := by
    rw [div_le_div_iff₀ (by linarith) hcn_pos]
    linarith
  have heq : 1 / (1 - c) - 1 = c / (1 - c) := by
    field_simp [(by linarith : 1 - c ≠ 0)]; ring
  linarith

end MandelRobinsBoundingErrorAndExactness

