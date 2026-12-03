/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import MandelRobinsBoundingErrorAndExactness.PartIII.Cotangent
public import MandelRobinsBoundingErrorAndExactness.PartIII.TrigToolkit

set_option autoImplicit false

/-!
# Part III: Analytic `n = 4p` Bounds (Theorem III.2(i) and Step 2 Non-`r = 3` Sector Bounds)

Proves `cotSum_four_mul_prime`, `il_four_mul_prime`, the unified 5-case analytic lower bounds
for all primes `p ≥ 5` (giving `δ_r > 0.00184 * (p + 1)` for all `r ∉ {3, 4p-3}` when `p ≥ 5`,
and `δ_r > 0.0042 * (p + 1)` when `p ≥ 17`), and `thm_III_2_i`.
-/

@[expose] public noncomputable section

namespace MandelRobinsBoundingErrorAndExactness

open Polynomial Real Filter Topology

/-! ## Elementary `cot` shift and symmetry identities -/

lemma cot_add_nat_mul_pi (x : ℝ) (k : ℕ) : Real.cot (x + k * π) = Real.cot x := by
  rw [Real.cot_eq_cos_div_sin, Real.cos_add_nat_mul_pi, Real.sin_add_nat_mul_pi]
  have hpow : ((-1 : ℝ) ^ k) ≠ 0 := by positivity
  rw [mul_div_mul_left _ _ hpow, Real.cot_eq_cos_div_sin]

lemma cot_add_int_mul_pi (x : ℝ) (k : ℤ) : Real.cot (x + k * π) = Real.cot x := by
  rw [Real.cot_eq_cos_div_sin, Real.cos_add_int_mul_pi, Real.sin_add_int_mul_pi]
  have hpow : ((-1 : ℝ) ^ k) ≠ 0 := by positivity
  rw [mul_div_mul_left _ _ hpow, Real.cot_eq_cos_div_sin]

lemma cot_neg (x : ℝ) : Real.cot (-x) = -Real.cot x := by
  rw [Real.cot_eq_cos_div_sin, Real.cos_neg, Real.sin_neg, div_neg, Real.cot_eq_cos_div_sin]

lemma cot_pi_sub (x : ℝ) : Real.cot (π - x) = -Real.cot x := by
  have h : π - x = -x + ((1 : ℕ) : ℝ) * π := by simp; ring
  rw [h, cot_add_nat_mul_pi, cot_neg]

lemma cot_two_pi_sub (x : ℝ) : Real.cot (2 * π - x) = -Real.cot x := by
  have h : 2 * π - x = -x + ((2 : ℕ) : ℝ) * π := by simp; ring
  rw [h, cot_add_nat_mul_pi, cot_neg]

lemma cot_pi_div_two_sub (x : ℝ) : Real.cot (π / 2 - x) = Real.tan x := by
  rw [Real.cot_eq_cos_div_sin, Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub,
    Real.tan_eq_sin_div_cos]

lemma cot_pi_div_two_add (x : ℝ) : Real.cot (π / 2 + x) = -Real.tan x := by
  rw [Real.cot_eq_cos_div_sin, add_comm (π / 2) x, Real.cos_add_pi_div_two,
    Real.sin_add_pi_div_two, neg_div, Real.tan_eq_sin_div_cos]

lemma cot_pi_div_four_add {x : ℝ} (hcos : Real.cos x ≠ 0) :
    Real.cot ((π + 4 * x) / 4) = (1 - Real.tan x) / (1 + Real.tan x) := by
  have harg : (π + 4 * x) / 4 = π / 4 + x := by ring
  rw [harg, Real.cot_eq_cos_div_sin, Real.cos_add, Real.sin_add,
    Real.cos_pi_div_four, Real.sin_pi_div_four, Real.tan_eq_sin_div_cos]
  have hsq : Real.sqrt 2 ≠ 0 := by positivity
  field_simp [hcos, hsq]

lemma cot_pi_div_four_sub {x : ℝ} (hcos : Real.cos x ≠ 0) :
    Real.cot ((π - 4 * x) / 4) = (1 + Real.tan x) / (1 - Real.tan x) := by
  have h := cot_pi_div_four_add (x := -x) (by rwa [Real.cos_neg])
  rw [Real.tan_neg] at h
  convert h using 2 <;> ring

/-! ## Divisors, `il`, and `cotSum` for `n = 4 * p` (`p` odd prime) -/

lemma properDivisors_four_mul_prime {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) :
    (4 * p).properDivisors = {1, 2, 4, p, 2 * p} := by
  ext d
  simp only [Nat.mem_properDivisors, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hdvd, hlt⟩
    have h4p : 4 * p = 2 ^ 2 * p := by ring
    rw [h4p] at hdvd
    have hcop : Nat.Coprime (2 ^ 2) p := by
      refine Nat.Coprime.pow_left 2 ?_
      exact (Nat.coprime_primes Nat.prime_two hp).mpr (by omega)
    have h2 : d.gcd (2 ^ 2) ∣ 2 ^ 2 := Nat.gcd_dvd_right _ _
    have hp_d : d.gcd p ∣ p := Nat.gcd_dvd_right _ _
    have hprod : d.gcd (2 ^ 2) * d.gcd p = d := by
      rw [← hcop.gcd_mul d, Nat.gcd_eq_left hdvd]
    have h2_cases : d.gcd (2 ^ 2) = 1 ∨ d.gcd (2 ^ 2) = 2 ∨ d.gcd (2 ^ 2) = 4 := by
      have hle : d.gcd (2 ^ 2) ≤ 4 := Nat.le_of_dvd (by norm_num) h2
      have hpos : 0 < d.gcd (2 ^ 2) := Nat.pos_of_dvd_of_pos h2 (by norm_num)
      interval_cases hval : d.gcd (2 ^ 2)
      · left; rfl
      · right; left; rfl
      · exfalso; norm_num at h2
      · right; right; rfl
    have hp_cases : d.gcd p = 1 ∨ d.gcd p = p := (Nat.dvd_prime hp).mp hp_d
    rcases h2_cases with h2e | h2e | h2e <;> rcases hp_cases with hpe | hpe <;>
      rw [h2e, hpe] at hprod <;> omega
  · rintro (rfl | rfl | rfl | rfl | rfl)
    · exact ⟨one_dvd _, by omega⟩
    · exact ⟨⟨2 * p, by ring⟩, by omega⟩
    · exact ⟨⟨p, by ring⟩, by omega⟩
    · exact ⟨⟨4, by ring⟩, by omega⟩
    · exact ⟨⟨2, by ring⟩, by omega⟩

lemma jordan_one_four_mul_prime {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) :
    jordan 1 (4 * p) = 2 * ((p : ℝ) - 1) := by
  rw [jordan_one_eq_totient]
  have hcop : Nat.Coprime 4 p := by
    have : 4 = 2 ^ 2 := by norm_num
    rw [this]
    exact ((Nat.coprime_primes Nat.prime_two hp).mpr (by omega)).pow_left 2
  rw [Nat.totient_mul hcop, Nat.totient_prime hp]
  have h4 : Nat.totient 4 = 2 := by decide
  rw [h4, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ p)]
  norm_num

lemma il_four_mul_prime {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) :
    il (4 * p) (tgcd (4 * p) 1) = (p : ℝ) + 1 := by
  rw [il_tgcd (4 * p) 1 (by omega) le_rfl, jordan_one_four_mul_prime hp hp3]
  push_cast; ring

lemma cotSum_four_mul_prime {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) (θ : ℝ) :
    cotSum (4 * p) 1 θ =
      ((p : ℝ) - 1) * (Real.cot (p * θ / 2) + Real.cot (p * θ)) +
        Real.cot (θ / 2) + Real.cot θ + 2 * Real.cot (2 * θ) := by
  unfold cotSum
  rw [properDivisors_four_mul_prime hp hp3]
  have hne12 : (1 : ℕ) ∉ ({2, 4, p, 2 * p} : Finset ℕ) := by simp; omega
  have hne24 : (2 : ℕ) ∉ ({4, p, 2 * p} : Finset ℕ) := by simp; omega
  have hne4p : (4 : ℕ) ∉ ({p, 2 * p} : Finset ℕ) := by
    simp; exact ⟨by intro h; subst h; norm_num at hp, by omega⟩
  have hnep : p ∉ ({2 * p} : Finset ℕ) := by simp; omega
  rw [Finset.sum_insert hne12, Finset.sum_insert hne24, Finset.sum_insert hne4p,
    Finset.sum_insert hnep, Finset.sum_singleton]
  have hj1 : jordan 1 1 = 1 := jordan_one_arg 1
  have hj2 : jordan 1 2 = 1 := by
    rw [jordan_one_eq_totient]; have h2 : Nat.totient 2 = 1 := by decide
    rw [h2]; norm_num
  have hj4 : jordan 1 4 = 2 := by
    rw [jordan_one_eq_totient]; have h4 : Nat.totient 4 = 2 := by decide
    rw [h4]; norm_num
  have hjp : jordan 1 p = (p : ℝ) - 1 := by
    rw [jordan_one_eq_totient, Nat.totient_prime hp, Nat.cast_sub (by omega : 1 ≤ p)]; norm_num
  have hj2p : jordan 1 (2 * p) = (p : ℝ) - 1 := by
    have hcop : Nat.Coprime 2 p := (Nat.coprime_primes Nat.prime_two hp).mpr (by omega)
    rw [jordan_one_eq_totient, Nat.totient_mul hcop, Nat.totient_prime hp]
    have h2 : Nat.totient 2 = 1 := by decide
    rw [h2, one_mul, Nat.cast_sub (by omega : 1 ≤ p)]; norm_num
  rw [hj1, hj2, hj4, hjp, hj2p]
  have h1θ : ((1 : ℕ) : ℝ) * θ / 2 = θ / 2 := by norm_num
  have h2θ : ((2 : ℕ) : ℝ) * θ / 2 = θ := by norm_num
  have h4θ : ((4 : ℕ) : ℝ) * θ / 2 = 2 * θ := by push_cast; ring
  have h2pθ : ((2 * p : ℕ) : ℝ) * θ / 2 = (p : ℝ) * θ := by push_cast; ring
  rw [h1θ, h2θ, h4θ, h2pθ]
  ring

/-- Simplified formula for `cotSum (4 * p) 1 ((π * r + u) / (2 * p))` when `r` is odd. -/
lemma cotSum_four_mul_prime_odd {p r : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) (hr : r % 2 = 1) (u : ℝ) :
    let θ := (π * r + u) / (2 * p)
    cotSum (4 * p) 1 θ =
      ((p : ℝ) - 1) * (Real.cot ((π * r + u) / 4) - Real.tan (u / 2)) +
        Real.cot (θ / 2) + Real.cot θ + 2 * Real.cot (2 * θ) := by
  intro θ
  rw [cotSum_four_mul_prime hp hp3 θ]
  have hp0 : (p : ℝ) ≠ 0 := by positivity
  have h1 : (p : ℝ) * θ / 2 = (π * r + u) / 4 := by
    simp only [θ]; field_simp [hp0]; ring
  have h2 : (p : ℝ) * θ = (π / 2 + u / 2) + ((r / 2 : ℕ) : ℝ) * π := by
    have hr_eq : r = 2 * (r / 2) + 1 := by omega
    have hrR : (r : ℝ) = 2 * ((r / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast hr_eq
    simp only [θ]; field_simp [hp0]; rw [hrR]; ring
  rw [h1, h2, cot_add_nat_mul_pi, cot_pi_div_two_add]
  ring

/-- Non-coprime sector lower bound for `n = 4 * p`: `δ_r ≥ p - 1`. -/
lemma deltaR_four_mul_prime_noncoprime {p r : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (hncop : ¬ Nat.Coprime r (4 * p)) :
    (((p : ℝ) - 1 : ℝ) : EReal) ≤ deltaR (4 * p) 1 r := by
  refine le_trans ?_ (deltaR_noncoprime_ge (4 * p) 1 r (by omega) le_rfl)
  suffices h : (p : ℝ) - 1 ≤ (1 / 2) *
      ∑ c ∈ (Nat.gcd r (4 * p)).divisors.filter (fun c => 1 < c), (c : ℝ) * jordan 1 (4 * p / c) by
    exact_mod_cast h
  have hgcd_gt : 1 < Nat.gcd r (4 * p) := by
    have hpos : 0 < Nat.gcd r (4 * p) := Nat.gcd_pos_of_pos_right r (by omega)
    unfold Nat.Coprime at hncop; omega
  have hdvd : Nat.gcd r (4 * p) ∣ 4 * p := Nat.gcd_dvd_right r (4 * p)
  have h2orp : 2 ∣ Nat.gcd r (4 * p) ∨ p ∣ Nat.gcd r (4 * p) := by
    set q := (Nat.gcd r (4 * p)).minFac
    have hq_prime : q.Prime := Nat.minFac_prime (by omega)
    have hq_dvd_gcd : q ∣ Nat.gcd r (4 * p) := Nat.minFac_dvd _
    have hq_dvd_4p : q ∣ 4 * p := dvd_trans hq_dvd_gcd hdvd
    rcases hq_prime.dvd_mul.mp hq_dvd_4p with hq4 | hqp
    · have hq2 : q = 2 := by
        have h4 : 4 = 2 ^ 2 := by norm_num
        rw [h4] at hq4
        exact (Nat.prime_dvd_prime_iff_eq hq_prime Nat.prime_two).mp (hq_prime.dvd_of_dvd_pow hq4)
      left; rw [hq2] at hq_dvd_gcd; exact hq_dvd_gcd
    · have hqp_eq : q = p := (Nat.prime_dvd_prime_iff_eq hq_prime hp).mp hqp
      right; rw [hqp_eq] at hq_dvd_gcd; exact hq_dvd_gcd
  have hnonneg : ∀ c ∈ (Nat.gcd r (4 * p)).divisors.filter (fun c => 1 < c),
      0 ≤ (c : ℝ) * jordan 1 (4 * p / c) := by
    intro c hc
    simp only [Finset.mem_filter, Nat.mem_divisors] at hc
    have hcn : c ∣ 4 * p := dvd_trans hc.1.1 hdvd
    have hdpos : 0 < 4 * p / c := Nat.div_pos (Nat.le_of_dvd (by omega) hcn) (by omega)
    exact mul_nonneg (Nat.cast_nonneg c) (le_of_lt (jordan_pos hdpos le_rfl))
  rcases h2orp with h2 | hp_d
  · have hmem : 2 ∈ (Nat.gcd r (4 * p)).divisors.filter (fun c => 1 < c) :=
      Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨h2, by omega⟩, by norm_num⟩
    have hle := Finset.single_le_sum hnonneg hmem
    have hdiv : 4 * p / 2 = 2 * p := by omega
    have hj2p : jordan 1 (2 * p) = (p : ℝ) - 1 := by
      have hcop : Nat.Coprime 2 p := (Nat.coprime_primes Nat.prime_two hp).mpr (by omega)
      rw [jordan_one_eq_totient, Nat.totient_mul hcop, Nat.totient_prime hp]
      have h2t : Nat.totient 2 = 1 := by decide
      rw [h2t, one_mul, Nat.cast_sub (by omega : 1 ≤ p)]; norm_num
    rw [hdiv, hj2p] at hle
    norm_num at hle ⊢
    linarith
  · have hmem : p ∈ (Nat.gcd r (4 * p)).divisors.filter (fun c => 1 < c) :=
      Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hp_d, by omega⟩, by omega⟩
    have hle := Finset.single_le_sum hnonneg hmem
    have hdiv : 4 * p / p = 4 := Nat.mul_div_cancel 4 (by omega)
    have hj4 : jordan 1 4 = 2 := by
      rw [jordan_one_eq_totient]; have h4 : Nat.totient 4 = 2 := by decide
      rw [h4]; norm_num
    rw [hdiv, hj4] at hle
    linarith

/-! ## Main term bounds at `u₀ = 0.05` -/

private lemma tan_00125_lt : Real.tan (125 / 10000 : ℝ) < 1251 / 100000 := by
  have h := tan_le_div_of_mem_Ioo (x := 125 / 10000) ⟨by norm_num, by norm_num⟩
  linarith [show (125 / 10000 : ℝ) / (1 - (125 / 10000 : ℝ) ^ 2 / 2) < 1251 / 100000 by norm_num]

private lemma tan_0025_lt : Real.tan (25 / 1000 : ℝ) < 2502 / 100000 := by
  have h := tan_le_div_of_mem_Ioo (x := 25 / 1000) ⟨by norm_num, by norm_num⟩
  linarith [show (25 / 1000 : ℝ) / (1 - (25 / 1000 : ℝ) ^ 2 / 2) < 2502 / 100000 by norm_num]

private lemma tan_005_gt : (5 / 100 : ℝ) < Real.tan (5 / 100 : ℝ) :=
  lt_tan_of_mem_Ioo ⟨by norm_num, by linarith [Real.pi_gt_three]⟩

private lemma Mplus_gt :
    (95 / 100 : ℝ) < Real.cot ((π + 5 / 100) / 4) - Real.tan ((5 / 100) / 2) := by
  have hcos : Real.cos (125 / 10000 : ℝ) ≠ 0 :=
    (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_gt_three]⟩).ne'
  have hcot := cot_pi_div_four_add (x := 125 / 10000) hcos
  have harg : (π + 4 * (125 / 10000 : ℝ)) / 4 = (π + 5 / 100) / 4 := by ring
  rw [harg] at hcot
  rw [hcot]
  have ht1 : Real.tan (125 / 10000 : ℝ) < 1251 / 100000 := tan_00125_lt
  have ht1_nn : 0 ≤ Real.tan (125 / 10000 : ℝ) :=
    le_of_lt (lt_trans (by norm_num) (lt_tan_of_mem_Ioo ⟨by norm_num, by linarith [Real.pi_gt_three]⟩))
  have ht2 : Real.tan ((5 / 100 : ℝ) / 2) < 2502 / 100000 := by
    convert tan_0025_lt using 2; norm_num
  have hdiv : (1 - 1251 / 100000 : ℝ) / (1 + 1251 / 100000) <
      (1 - Real.tan (125 / 10000)) / (1 + Real.tan (125 / 10000)) := by
    rw [div_lt_div_iff₀ (by norm_num) (by linarith)]
    nlinarith
  linarith [show (95 / 100 : ℝ) < (1 - 1251 / 100000) / (1 + 1251 / 100000) - 2502 / 100000 by norm_num]

private lemma Mminus_lt :
    Real.cot ((π - 5 / 100) / 4) + Real.tan ((5 / 100) / 2) < 1051 / 1000 := by
  have hcos : Real.cos (125 / 10000 : ℝ) ≠ 0 :=
    (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_gt_three]⟩).ne'
  have hcot := cot_pi_div_four_sub (x := 125 / 10000) hcos
  have harg : (π - 4 * (125 / 10000 : ℝ)) / 4 = (π - 5 / 100) / 4 := by ring
  rw [harg] at hcot
  rw [hcot]
  have ht1 : Real.tan (125 / 10000 : ℝ) < 1251 / 100000 := tan_00125_lt
  have ht1_nn : 0 ≤ Real.tan (125 / 10000 : ℝ) :=
    le_of_lt (lt_trans (by norm_num) (lt_tan_of_mem_Ioo ⟨by norm_num, by linarith [Real.pi_gt_three]⟩))
  have ht2 : Real.tan ((5 / 100 : ℝ) / 2) < 2502 / 100000 := by
    convert tan_0025_lt using 2; norm_num
  have hdiv : (1 + Real.tan (125 / 10000)) / (1 - Real.tan (125 / 10000)) <
      (1 + 1251 / 100000 : ℝ) / (1 - 1251 / 100000) := by
    rw [div_lt_div_iff₀ (by linarith) (by norm_num)]
    nlinarith
  linarith [show (1 + 1251 / 100000 : ℝ) / (1 - 1251 / 100000) + 2502 / 100000 < 1051 / 1000 by norm_num]

/-! ## Unified 5-case coprime sector bounds for all primes `p ≥ 5` -/

lemma coprime_four_mul_prime_cases {p r : ℕ} (hp3 : 3 ≤ p) (hcop : Nat.Coprime r (4 * p)) :
    r % 2 = 1 ∧ r ≠ p := by
  constructor
  · by_contra heven
    have h2r : 2 ∣ r := Nat.dvd_of_mod_eq_zero (by omega)
    have h2n : 2 ∣ 4 * p := ⟨2 * p, by ring⟩
    have h2g : 2 ∣ Nat.gcd r (4 * p) := Nat.dvd_gcd h2r h2n
    rw [hcop] at h2g; norm_num at h2g
  · intro hrp
    rw [hrp] at hcop
    have hpn : p ∣ 4 * p := ⟨4, by ring⟩
    have hpg : p ∣ Nat.gcd p (4 * p) := Nat.dvd_gcd dvd_rfl hpn
    rw [hcop] at hpg
    have := Nat.le_of_dvd one_pos hpg; omega

private lemma main_term_mod1_gen {p r : ℕ} (hp5 : 5 ≤ p) (hmod : r % 4 = 1) :
    ((p : ℝ) - 1) * (95 / 100) <
      ((p : ℝ) - 1) * (Real.cot ((π * r + 5 / 100) / 4) - Real.tan ((5 / 100) / 2)) := by
  have harg : (π * r + 5 / 100) / 4 = (π + 5 / 100) / 4 + ((r / 4 : ℕ) : ℝ) * π := by
    have hr : r = 4 * (r / 4) + 1 := by omega
    have hrR : (r : ℝ) = 4 * ((r / 4 : ℕ) : ℝ) + 1 := by exact_mod_cast hr
    rw [hrR]; ring
  rw [harg, cot_add_nat_mul_pi]
  have hp5R : (5 : ℝ) ≤ p := by exact_mod_cast hp5
  exact mul_lt_mul_of_pos_left Mplus_gt (by linarith)

private lemma main_term_mod3_gen {p r : ℕ} (hp5 : 5 ≤ p) (hmod : r % 4 = 3) :
    ((p : ℝ) - 1) * (Real.cot ((π * r + -(5 / 100)) / 4) - Real.tan (-(5 / 100) / 2)) <
      -((p : ℝ) - 1) * (95 / 100) := by
  have harg : (π * r + -(5 / 100)) / 4 = -((π + 5 / 100) / 4) + (((r / 4 + 1) : ℕ) : ℝ) * π := by
    have hr : r = 4 * (r / 4) + 3 := by omega
    have hrR : (r : ℝ) = 4 * ((r / 4 : ℕ) : ℝ) + 3 := by exact_mod_cast hr
    push_cast; rw [hrR]; ring
  rw [harg, cot_add_nat_mul_pi, cot_neg, neg_div, Real.tan_neg]
  have hp5R : (5 : ℝ) ≤ p := by exact_mod_cast hp5
  have hM := Mplus_gt
  nlinarith

/-- Case 1 (`r ≡ 3 mod 4`, `3 ≤ r < p`, `u = -0.05`): works for all primes `p ≥ 5`. -/
private lemma case1_bound_gen {p r : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hmod : r % 4 = 3) (hrp : r < p) :
    cotSum (4 * p) 1 ((π * r + -(5 / 100)) / (2 * p)) <
      -((p : ℝ) - 1) * (95 / 100) +
        (if r = 3 then (854 / 1000 : ℝ) * p else (365 / 1000 : ℝ) * p) := by
  have hmain := main_term_mod3_gen hp5 hmod
  rw [cotSum_four_mul_prime_odd hp (by omega) (by omega)]
  set θ : ℝ := (π * r + -(5 / 100)) / (2 * p)
  have hp_pos : (0 : ℝ) < p := by positivity
  have hr3 : (3 : ℝ) ≤ r := by exact_mod_cast (by omega : 3 ≤ r)
  have hpi_lo : (314 / 100 : ℝ) < π := by linarith [Real.pi_gt_d2]
  have hnum_pos : 0 < π * r - 5 / 100 := by nlinarith
  have hθ_pos : 0 < θ := by simp only [θ]; exact div_pos (by linarith) (by positivity)
  have h2θ_lt : 2 * θ < π := by
    simp only [θ]
    have hrp1 : (r : ℝ) + 1 ≤ p := by exact_mod_cast (by omega : r + 1 ≤ p)
    rw [show 2 * ((π * r + -(5 / 100)) / (2 * p)) = (π * r - 5 / 100) / p by field_simp [hp_pos.ne']; ring]
    rw [div_lt_iff₀ hp_pos]
    nlinarith
  have hc1 : Real.cot (θ / 2) < (θ / 2)⁻¹ := cot_lt_inv ⟨by linarith, by linarith⟩
  have hc2 : Real.cot θ < θ⁻¹ := cot_lt_inv ⟨hθ_pos, by linarith⟩
  have hc3 : Real.cot (2 * θ) < (2 * θ)⁻¹ := cot_lt_inv ⟨by linarith, h2θ_lt⟩
  have hsum_eq : (θ / 2)⁻¹ + θ⁻¹ + 2 * (2 * θ)⁻¹ = 8 * p / (π * r - 5 / 100) := by
    simp only [θ]; field_simp [hp_pos.ne', hnum_pos.ne']; ring
  have hS : Real.cot (θ / 2) + Real.cot θ + 2 * Real.cot (2 * θ) < 8 * p / (π * r - 5 / 100) := by
    linarith
  split_ifs with hr_eq3
  · have hbound : 8 / (π * r - 5 / 100) < (854 / 1000 : ℝ) := by
      rw [div_lt_iff₀ hnum_pos]; nlinarith
    have hmul : 8 * (p : ℝ) / (π * r - 5 / 100) < (854 / 1000 : ℝ) * p := by
      have := mul_lt_mul_of_pos_right hbound hp_pos
      simpa [mul_div_assoc', mul_comm] using this
    linarith
  · have hr7 : (7 : ℝ) ≤ r := by exact_mod_cast (by omega : 7 ≤ r)
    have hbound : 8 / (π * r - 5 / 100) < (365 / 1000 : ℝ) := by
      rw [div_lt_iff₀ hnum_pos]; nlinarith
    have hmul : 8 * (p : ℝ) / (π * r - 5 / 100) < (365 / 1000 : ℝ) * p := by
      have := mul_lt_mul_of_pos_right hbound hp_pos
      simpa [mul_div_assoc', mul_comm] using this
    linarith

/-- Case 2 (`r ≡ 3 mod 4`, `p < r < 2p`, `u = -0.05`): works for all primes `p ≥ 5`. -/
private lemma case2_bound_gen {p r : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hmod : r % 4 = 3) (hpr : p < r) (hr2p : r < 2 * p) :
    cotSum (4 * p) 1 ((π * r + -(5 / 100)) / (2 * p)) <
      -((p : ℝ) - 1) * (95 / 100) + 1 + (322 / 1000 : ℝ) * p := by
  have hmain := main_term_mod3_gen hp5 hmod
  rw [cotSum_four_mul_prime_odd hp (by omega) (by omega)]
  set θ : ℝ := (π * r + -(5 / 100)) / (2 * p)
  have hp_pos : (0 : ℝ) < p := by positivity
  have hp_odd : p % 2 = 1 := hp.odd_of_ne_two (by omega) |> Nat.odd_iff.mp
  set s := r - p
  have hs_ge2 : 2 ≤ s := by omega
  have hs_le : s + 3 ≤ p := by omega
  have hsR : (2 : ℝ) ≤ s := by exact_mod_cast hs_ge2
  have hsR_le : (s : ℝ) + 3 ≤ p := by exact_mod_cast hs_le
  have hr_eq : (r : ℝ) = (p : ℝ) + (s : ℝ) := by
    have : r = p + s := by omega
    exact_mod_cast this
  have hpi_lo : (314 / 100 : ℝ) < π := by linarith [Real.pi_gt_d2]
  have hθ_gt : π / 2 < θ := by
    simp only [θ, hr_eq]
    rw [div_lt_div_iff₀ (by norm_num) (by positivity)]
    nlinarith
  have hθ_lt : θ < π := by
    simp only [θ, hr_eq]
    rw [div_lt_iff₀ (by positivity)]
    nlinarith
  have hc1 : Real.cot (θ / 2) < 1 := by
    have h1 : Real.cot (θ / 2) < Real.cot (π / 4) :=
      strictAntiOn_cot_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ (by linarith)
    have hcot4 : Real.cot (π / 4) = 1 := by
      rw [Real.cot_eq_cos_div_sin, Real.cos_pi_div_four, Real.sin_pi_div_four,
        div_self (by positivity)]
    linarith
  have hc2 : Real.cot θ < 0 := by
    rw [Real.cot_eq_cos_div_sin]
    exact div_neg_of_neg_of_pos (Real.cos_neg_of_pi_div_two_lt_of_lt hθ_gt (by linarith))
      (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_pos]) hθ_lt)
  set y := (π * s - 5 / 100) / p
  have hnum_pos : 0 < π * s - 5 / 100 := by nlinarith
  have hy_pos : 0 < y := div_pos hnum_pos hp_pos
  have hy_lt : y < π := by simp only [y]; rw [div_lt_iff₀ hp_pos]; nlinarith
  have h2θ : 2 * θ = y + ((1 : ℕ) : ℝ) * π := by
    simp only [θ, y, hr_eq]; field_simp [hp_pos.ne']; ring
  have hc3 : 2 * Real.cot (2 * θ) < (322 / 1000 : ℝ) * p := by
    rw [h2θ, cot_add_nat_mul_pi]
    have hcot := cot_lt_inv ⟨hy_pos, hy_lt⟩
    have hinv : y⁻¹ = p / (π * s - 5 / 100) := by simp only [y]; rw [inv_div]
    rw [hinv] at hcot
    have hb0 : 2 / (π * s - 5 / 100) < (322 / 1000 : ℝ) := by
      rw [div_lt_iff₀ hnum_pos]; nlinarith
    have hb : 2 * ((p : ℝ) / (π * s - 5 / 100)) < (322 / 1000 : ℝ) * p := by
      have := mul_lt_mul_of_pos_right hb0 hp_pos
      simpa [mul_div_assoc', mul_comm] using this
    linarith
  linarith

/-- Case 3 (`r ≡ 1 mod 4`, `1 ≤ r < p`, `u = +0.05`): works for all primes `p ≥ 5`. -/
private lemma case3_bound_gen {p r : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hmod : r % 4 = 1) (hrp : r < p) :
    ((p : ℝ) - 1) * (95 / 100) - (322 / 1000 : ℝ) * p <
      cotSum (4 * p) 1 ((π * r + 5 / 100) / (2 * p)) := by
  have hmain := main_term_mod1_gen hp5 hmod
  rw [cotSum_four_mul_prime_odd hp (by omega) (by omega)]
  set θ : ℝ := (π * r + 5 / 100) / (2 * p)
  have hp_pos : (0 : ℝ) < p := by positivity
  have hp_odd : p % 2 = 1 := hp.odd_of_ne_two (by omega) |> Nat.odd_iff.mp
  have hr_le : r + 2 ≤ p := by omega
  have hr_leR : (r : ℝ) + 2 ≤ p := by exact_mod_cast hr_le
  have hpi_lo : (314 / 100 : ℝ) < π := by linarith [Real.pi_gt_d2]
  have hθ_pos : 0 < θ := by simp only [θ]; positivity
  have hθ_lt : θ < π / 2 := by
    simp only [θ]
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have hc1 : 0 < Real.cot (θ / 2) := by
    rw [Real.cot_eq_cos_div_sin]
    exact div_pos (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith⟩)
      (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos]))
  have hc2 : 0 < Real.cot θ := by
    rw [Real.cot_eq_cos_div_sin]
    exact div_pos (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hθ_lt⟩)
      (Real.sin_pos_of_pos_of_lt_pi hθ_pos (by linarith [Real.pi_pos]))
  have hc3 : -(322 / 1000 : ℝ) * p < 2 * Real.cot (2 * θ) := by
    by_cases hle : 2 * θ ≤ π / 2
    · have hnn : 0 ≤ Real.cot (2 * θ) := by
        rw [Real.cot_eq_cos_div_sin]
        exact div_nonneg (Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hle⟩)
          (le_of_lt (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])))
      nlinarith
    · push Not at hle
      set s := p - r
      have hs2 : 2 ≤ s := by omega
      have hsR : (2 : ℝ) ≤ s := by exact_mod_cast hs2
      have hr_eq : (r : ℝ) = (p : ℝ) - (s : ℝ) := by
        have : r + s = p := by omega
        have : (r : ℝ) + (s : ℝ) = (p : ℝ) := by exact_mod_cast this
        linarith
      set y := (π * s - 5 / 100) / p
      have hnum_pos : 0 < π * s - 5 / 100 := by nlinarith
      have hy_pos : 0 < y := div_pos hnum_pos hp_pos
      have h2θ_eq : 2 * θ = π - y := by
        simp only [θ, y, hr_eq]; field_simp [hp_pos.ne']; ring
      have hy_lt : y < π := by linarith
      rw [h2θ_eq, cot_pi_sub]
      have hcot := cot_lt_inv ⟨hy_pos, hy_lt⟩
      have hinv : y⁻¹ = p / (π * s - 5 / 100) := by simp only [y]; rw [inv_div]
      rw [hinv] at hcot
      have hb0 : 2 / (π * s - 5 / 100) < (322 / 1000 : ℝ) := by
        rw [div_lt_iff₀ hnum_pos]; nlinarith
      have hb : 2 * ((p : ℝ) / (π * s - 5 / 100)) < (322 / 1000 : ℝ) * p := by
        have := mul_lt_mul_of_pos_right hb0 hp_pos
        simpa [mul_div_assoc', mul_comm] using this
      linarith
  linarith

/-- Case 4 (`r ≡ 1 mod 4`, `p < r ≤ 2p - 3`, `u = +0.05`): works for all primes `p ≥ 5`. -/
private lemma case4_bound_gen {p r : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hmod : r % 4 = 1) (hpr : p < r) (hr_le : r ≤ 2 * p - 3) :
    ((p : ℝ) - 1) * (95 / 100) - (427 / 1000 : ℝ) * p <
      cotSum (4 * p) 1 ((π * r + 5 / 100) / (2 * p)) := by
  have hmain := main_term_mod1_gen hp5 hmod
  rw [cotSum_four_mul_prime_odd hp (by omega) (by omega)]
  set θ : ℝ := (π * r + 5 / 100) / (2 * p)
  have hp_pos : (0 : ℝ) < p := by positivity
  set t := 2 * p - r
  have ht3 : 3 ≤ t := by omega
  have ht_lt : t + 1 ≤ p := by omega
  have htR : (3 : ℝ) ≤ t := by exact_mod_cast ht3
  have htR_le : (t : ℝ) + 1 ≤ p := by exact_mod_cast ht_lt
  have hr_eq : (r : ℝ) = 2 * (p : ℝ) - (t : ℝ) := by
    have : r + t = 2 * p := by omega
    have : (r : ℝ) + (t : ℝ) = 2 * (p : ℝ) := by exact_mod_cast this
    linarith
  have hpi_lo : (314 / 100 : ℝ) < π := by linarith [Real.pi_gt_d2]
  have hnum_pos : 0 < π * t - 5 / 100 := by nlinarith
  set y1 := (π * t - 5 / 100) / (2 * p)
  set y2 := (π * t - 5 / 100) / p
  have hy1_pos : 0 < y1 := div_pos hnum_pos (by positivity)
  have hy2_pos : 0 < y2 := div_pos hnum_pos hp_pos
  have hy2_lt : y2 < π := by simp only [y2]; rw [div_lt_iff₀ hp_pos]; nlinarith
  have hθ_eq : θ = π - y1 := by
    simp only [θ, y1, hr_eq]; field_simp [hp_pos.ne']; ring
  have h2θ_eq : 2 * θ = 2 * π - y2 := by
    simp only [θ, y2, hr_eq]; field_simp [hp_pos.ne']; ring
  have hc1 : 0 < Real.cot (θ / 2) := by
    have hθ_pos : 0 < θ := by linarith
    have hθ_lt : θ < π := by linarith
    rw [Real.cot_eq_cos_div_sin]
    exact div_pos (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith⟩)
      (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos]))
  have hc2 : -(2 * p / (π * t - 5 / 100)) < Real.cot θ := by
    rw [hθ_eq, cot_pi_sub]
    have hcot := cot_lt_inv ⟨hy1_pos, by linarith⟩
    have hinv : y1⁻¹ = 2 * p / (π * t - 5 / 100) := by simp only [y1]; rw [inv_div]
    linarith
  have hc3 : -(2 * p / (π * t - 5 / 100)) < 2 * Real.cot (2 * θ) := by
    rw [h2θ_eq, cot_two_pi_sub]
    have hcot := cot_lt_inv ⟨hy2_pos, hy2_lt⟩
    have hinv : y2⁻¹ = p / (π * t - 5 / 100) := by simp only [y2]; rw [inv_div]
    rw [hinv] at hcot
    have h2eq : 2 * ((p : ℝ) / (π * t - 5 / 100)) = 2 * p / (π * t - 5 / 100) := by ring
    linarith
  have hb0 : 4 / (π * t - 5 / 100) < (427 / 1000 : ℝ) := by
    rw [div_lt_iff₀ hnum_pos]; nlinarith
  have hbound : 4 * (p : ℝ) / (π * t - 5 / 100) < (427 / 1000 : ℝ) * p := by
    have := mul_lt_mul_of_pos_right hb0 hp_pos
    simpa [mul_div_assoc', mul_comm] using this
  have h4eq : 2 * (p : ℝ) / (π * t - 5 / 100) + 2 * (p : ℝ) / (π * t - 5 / 100) =
      4 * (p : ℝ) / (π * t - 5 / 100) := by ring
  linarith

/-- Case 5 (`r = 2p - 1`, `u = -0.05`): works for all primes `p ≥ 5`. -/
private lemma case5_bound_gen {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    cotSum (4 * p) 1 ((π * (2 * p - 1 : ℕ) + -(5 / 100)) / (2 * p)) <
      -(177 / 1000 : ℝ) * p := by
  have hp_odd : p % 2 = 1 := hp.odd_of_ne_two (by omega) |> Nat.odd_iff.mp
  have hmod : (2 * p - 1) % 4 = 1 := by omega
  rw [cotSum_four_mul_prime_odd hp (by omega) (by omega)]
  have hp_pos : (0 : ℝ) < p := by positivity
  have hp5R : (5 : ℝ) ≤ p := by exact_mod_cast hp5
  have hpi_lo : (314 / 100 : ℝ) < π := by linarith [Real.pi_gt_d2]
  have hpi_hi : π < 315 / 100 := by linarith [Real.pi_lt_d2]
  have hmain : ((p : ℝ) - 1) * (Real.cot ((π * (2 * p - 1 : ℕ) + -(5 / 100)) / 4) -
      Real.tan (-(5 / 100) / 2)) < ((p : ℝ) - 1) * (1051 / 1000) := by
    have harg : (π * (2 * p - 1 : ℕ) + -(5 / 100)) / 4 =
        (π - 5 / 100) / 4 + (((2 * p - 1) / 4 : ℕ) : ℝ) * π := by
      have hr : 2 * p - 1 = 4 * ((2 * p - 1) / 4) + 1 := by omega
      have hrR : ((2 * p - 1 : ℕ) : ℝ) = 4 * (((2 * p - 1) / 4 : ℕ) : ℝ) + 1 := by exact_mod_cast hr
      rw [hrR]; ring
    rw [harg, cot_add_nat_mul_pi, neg_div, Real.tan_neg, sub_neg_eq_add]
    exact mul_lt_mul_of_pos_left Mminus_lt (by linarith)
  set θ : ℝ := (π * (2 * p - 1 : ℕ) + -(5 / 100)) / (2 * p)
  set x1 : ℝ := (π + 5 / 100) / (2 * p)
  set x2 : ℝ := (π + 5 / 100) / p
  have hx1_pos : 0 < x1 := by simp only [x1]; positivity
  have hx2_pos : 0 < x2 := by simp only [x2]; positivity
  have hx2_lt : x2 < π / 2 := by
    simp only [x2]; rw [div_lt_div_iff₀ hp_pos (by norm_num)]; nlinarith
  have hθ_eq : θ = π - x1 := by
    have hrR : ((2 * p - 1 : ℕ) : ℝ) = 2 * (p : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ 2 * p)]; push_cast; ring
    simp only [θ, x1, hrR]; field_simp [hp_pos.ne']; ring
  have h2θ_eq : 2 * θ = 2 * π - x2 := by
    simp only [x2, hθ_eq, x1]; ring
  have hc1 : Real.cot (θ / 2) < 160 / (100 * p) := by
    have hhalf : θ / 2 = π / 2 - x1 / 2 := by rw [hθ_eq]; ring
    rw [hhalf, cot_pi_div_two_sub]
    have hx1h_lt : x1 / 2 < 1 / 2 := by
      have h1 : x1 < 1 := by simp only [x1]; rw [div_lt_iff₀ (by positivity)]; nlinarith
      linarith
    have htan := tan_le_div_of_mem_Ioo (x := x1 / 2) ⟨by linarith, by linarith⟩
    have h1 : (x1 / 2) / (1 - (x1 / 2) ^ 2 / 2) ≤ x1 := by
      rw [div_le_iff₀ (by nlinarith)]; nlinarith
    have h2 : x1 < 160 / (100 * p) := by
      simp only [x1]; rw [div_lt_div_iff₀ (by positivity) (by positivity)]; nlinarith
    linarith
  have hcx1 : x1⁻¹ - π / 6 * x1 ≤ Real.cot x1 := cot_ge_inv_sub ⟨hx1_pos, by linarith⟩
  have hcx2 : x2⁻¹ - π / 6 * x2 ≤ Real.cot x2 := cot_ge_inv_sub ⟨hx2_pos, le_of_lt hx2_lt⟩
  have hinv_sum : x1⁻¹ + 2 * x2⁻¹ = 4 * p / (π + 5 / 100) := by
    simp only [x1, x2]; field_simp [hp_pos.ne', (by linarith : π + 5 / 100 ≠ 0)]; ring
  have herr_sum : π / 6 * x1 + 2 * (π / 6 * x2) = 5 * π * (π + 5 / 100) / (12 * p) := by
    simp only [x1, x2]; field_simp [hp_pos.ne']; ring
  have h4div : (125 / 100 : ℝ) * p < 4 * p / (π + 5 / 100) := by
    rw [lt_div_iff₀ (by linarith)]; nlinarith
  have herr_lt : 5 * π * (π + 5 / 100) / (12 * p) < 420 / (100 * p) := by
    have hnum : 5 * π * (π + 5 / 100) < 504 / 10 := by nlinarith
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hc23 : Real.cot θ + 2 * Real.cot (2 * θ) < -(125 / 100 : ℝ) * p + 420 / (100 * p) := by
    rw [h2θ_eq, hθ_eq, cot_pi_sub, cot_two_pi_sub]
    linarith
  have htail : (160 : ℝ) / (100 * (p : ℝ)) + 420 / (100 * (p : ℝ)) ≤ 116 / 100 := by
    have : (160 : ℝ) / (100 * (p : ℝ)) + 420 / (100 * (p : ℝ)) = 580 / (100 * (p : ℝ)) := by ring
    rw [this, div_le_iff₀ (by positivity)]
    nlinarith
  linarith

/-- For every prime `p ≥ 5` and every sector `r < 4p` with `r ≠ 3` and `r ≠ 4p - 3`,
`0.00184 * (p + 1) < δ_r`. (And for `p ≥ 17`, `0.0041 * (p + 1) < δ_r`!) -/
lemma deltaR_four_mul_prime_other_gt {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (r : Fin (4 * p))
    (hne3 : r.1 ≠ 3) (hne3' : r.1 ≠ 4 * p - 3) :
    (((184 / 100000 : ℝ) * il (4 * p) (tgcd (4 * p) 1) : ℝ) : EReal) < deltaR (4 * p) 1 r ∧
      (17 ≤ p → (((41 / 10000 : ℝ) * il (4 * p) (tgcd (4 * p) 1) : ℝ) : EReal) < deltaR (4 * p) 1 r) := by
  rw [il_four_mul_prime hp (by omega)]
  have hp5R : (5 : ℝ) ≤ p := by exact_mod_cast hp5
  by_cases hcop : Nat.Coprime r.1 (4 * p)
  swap
  · have hnc := deltaR_four_mul_prime_noncoprime hp (by omega) hcop
    refine ⟨lt_of_lt_of_le (by exact_mod_cast (by linarith : (184 / 100000 : ℝ) * ((p : ℝ) + 1) < p - 1)) hnc,
      fun h17 => ?_⟩
    have hp17 : (17 : ℝ) ≤ p := by exact_mod_cast h17
    exact lt_of_lt_of_le (by exact_mod_cast (by linarith : (41 / 10000 : ℝ) * ((p : ℝ) + 1) < p - 1)) hnc
  have hlower_half : ∀ s : ℕ, 1 ≤ s → s < 2 * p → Nat.Coprime s (4 * p) → s ≠ 3 →
      (((184 / 100000 : ℝ) * ((p : ℝ) + 1) : ℝ) : EReal) < deltaR (4 * p) 1 s ∧
        (17 ≤ p → (((41 / 10000 : ℝ) * ((p : ℝ) + 1) : ℝ) : EReal) < deltaR (4 * p) 1 s) := by
    intro s hs1 hs2p hscop hs_ne3
    obtain ⟨hs_odd, hs_ne_p⟩ := coprime_four_mul_prime_cases (by omega) hscop
    have hu_pos_mem : (5 / 100 : ℝ) ∈ Set.Ioo (-(π / 2)) (π / 2) :=
      ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩
    have hu_neg_mem : (-(5 / 100) : ℝ) ∈ Set.Ioo (-(π / 2)) (π / 2) :=
      ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩
    have htan : (5 / 100 : ℝ) < Real.tan (5 / 100) := tan_005_gt
    have harg_eq : ∀ k : ℕ, ∀ u : ℝ, (2 * π * k + 2 * u) / ((4 * p : ℕ) : ℝ) = (π * k + u) / (2 * p) := by
      intro k u; push_cast; ring
    have hmod_cases : s % 4 = 1 ∨ s % 4 = 3 := by omega
    rcases hmod_cases with hmod1 | hmod3
    · by_cases hsp : s < p
      · have hH := case3_bound_gen hp hp5 hmod1 hsp
        have hpt := deltaR_ge_of_coprime_point (4 * p) 1 s (by omega) le_rfl hscop hu_pos_mem
        rw [harg_eq] at hpt
        refine ⟨lt_of_lt_of_le (by exact_mod_cast (by nlinarith : (184 / 100000 : ℝ) * ((p : ℝ) + 1) <
            (1 / 2) * (Real.tan (5 / 100) * cotSum (4 * p) 1 ((π * s + 5 / 100) / (2 * p))))) hpt,
          fun h17 => ?_⟩
        have hp17 : (17 : ℝ) ≤ p := by exact_mod_cast h17
        exact lt_of_lt_of_le (by exact_mod_cast (by nlinarith : (41 / 10000 : ℝ) * ((p : ℝ) + 1) <
            (1 / 2) * (Real.tan (5 / 100) * cotSum (4 * p) 1 ((π * s + 5 / 100) / (2 * p))))) hpt
      · by_cases hs_end : s = 2 * p - 1
        · rw [hs_end]
          have hH := case5_bound_gen hp hp5
          have hpt := deltaR_ge_of_coprime_point (4 * p) 1 (2 * p - 1) (by omega) le_rfl
            (hs_end ▸ hscop) hu_neg_mem
          rw [harg_eq, Real.tan_neg] at hpt
          refine ⟨lt_of_lt_of_le (by exact_mod_cast (by nlinarith : (184 / 100000 : ℝ) * ((p : ℝ) + 1) <
              (1 / 2) * (-Real.tan (5 / 100) *
                cotSum (4 * p) 1 ((π * (2 * p - 1 : ℕ) + -(5 / 100)) / (2 * p))))) hpt,
            fun h17 => ?_⟩
          have hp17 : (17 : ℝ) ≤ p := by exact_mod_cast h17
          exact lt_of_lt_of_le (by exact_mod_cast (by nlinarith : (41 / 10000 : ℝ) * ((p : ℝ) + 1) <
              (1 / 2) * (-Real.tan (5 / 100) *
                cotSum (4 * p) 1 ((π * (2 * p - 1 : ℕ) + -(5 / 100)) / (2 * p))))) hpt
        · have hH := case4_bound_gen hp hp5 hmod1 (by omega) (by omega)
          have hpt := deltaR_ge_of_coprime_point (4 * p) 1 s (by omega) le_rfl hscop hu_pos_mem
          rw [harg_eq] at hpt
          refine ⟨lt_of_lt_of_le (by exact_mod_cast (by nlinarith : (184 / 100000 : ℝ) * ((p : ℝ) + 1) <
              (1 / 2) * (Real.tan (5 / 100) * cotSum (4 * p) 1 ((π * s + 5 / 100) / (2 * p))))) hpt,
            fun h17 => ?_⟩
          have hp17 : (17 : ℝ) ≤ p := by exact_mod_cast h17
          exact lt_of_lt_of_le (by exact_mod_cast (by nlinarith : (41 / 10000 : ℝ) * ((p : ℝ) + 1) <
              (1 / 2) * (Real.tan (5 / 100) * cotSum (4 * p) 1 ((π * s + 5 / 100) / (2 * p))))) hpt
    · by_cases hsp : s < p
      · have hH := case1_bound_gen hp hp5 hmod3 hsp
        rw [ite_eq_right_iff.mpr (fun h => absurd h hs_ne3)] at hH
        have hpt := deltaR_ge_of_coprime_point (4 * p) 1 s (by omega) le_rfl hscop hu_neg_mem
        rw [harg_eq, Real.tan_neg] at hpt
        refine ⟨lt_of_lt_of_le (by exact_mod_cast (by nlinarith : (184 / 100000 : ℝ) * ((p : ℝ) + 1) <
            (1 / 2) * (-Real.tan (5 / 100) * cotSum (4 * p) 1 ((π * s + -(5 / 100)) / (2 * p))))) hpt,
          fun h17 => ?_⟩
        have hp17 : (17 : ℝ) ≤ p := by exact_mod_cast h17
        exact lt_of_lt_of_le (by exact_mod_cast (by nlinarith : (41 / 10000 : ℝ) * ((p : ℝ) + 1) <
            (1 / 2) * (-Real.tan (5 / 100) * cotSum (4 * p) 1 ((π * s + -(5 / 100)) / (2 * p))))) hpt
      · have hH := case2_bound_gen hp hp5 hmod3 (by omega) hs2p
        have hpt := deltaR_ge_of_coprime_point (4 * p) 1 s (by omega) le_rfl hscop hu_neg_mem
        rw [harg_eq, Real.tan_neg] at hpt
        refine ⟨lt_of_lt_of_le (by exact_mod_cast (by nlinarith : (184 / 100000 : ℝ) * ((p : ℝ) + 1) <
            (1 / 2) * (-Real.tan (5 / 100) * cotSum (4 * p) 1 ((π * s + -(5 / 100)) / (2 * p))))) hpt,
          fun h17 => ?_⟩
        have hp17 : (17 : ℝ) ≤ p := by exact_mod_cast h17
        exact lt_of_lt_of_le (by exact_mod_cast (by nlinarith : (41 / 10000 : ℝ) * ((p : ℝ) + 1) <
            (1 / 2) * (-Real.tan (5 / 100) * cotSum (4 * p) 1 ((π * s + -(5 / 100)) / (2 * p))))) hpt
  have hr_ne0 : r.1 ≠ 0 := by
    intro h0; rw [h0] at hcop
    have : Nat.gcd 0 (4 * p) = 4 * p := Nat.gcd_zero_left _
    unfold Nat.Coprime at hcop; omega
  have hr_ne2p : r.1 ≠ 2 * p := by
    intro h2p; rw [h2p] at hcop
    have : 2 ∣ Nat.gcd (2 * p) (4 * p) := Nat.dvd_gcd ⟨p, by ring⟩ ⟨2 * p, by ring⟩
    rw [hcop] at this; norm_num at this
  by_cases hlt : r.1 < 2 * p
  · exact hlower_half r.1 (by omega) hlt hcop hne3
  · set s := 4 * p - r.1
    have hscop : Nat.Coprime s (4 * p) := by
      rw [Nat.coprime_comm] at hcop ⊢
      exact (Nat.coprime_self_sub_right (le_of_lt r.2)).mpr hcop
    have hsymm : deltaR (4 * p) 1 r.1 = deltaR (4 * p) 1 s :=
      (deltaR_symm (4 * p) 1 r.1 (by omega) le_rfl (by omega) r.2 hcop).symm
    rw [hsymm]
    exact hlower_half s (by omega) (by omega) hscop (by omega)

/-- Theorem III.2(i): for every prime `p ≥ 17`, `be(tgcd_{4p}) > 0.00094 > 1/1100`. -/
theorem thm_III_2_i (p : ℕ) (hp : p.Prime) (h17 : 17 ≤ p) :
    (94 / 100000 : ℝ) < be (4 * p) (tgcd (4 * p) 1) ∧ (1 / 1100 : ℝ) < 94 / 100000 := by
  refine ⟨?_, by norm_num⟩
  have hbe := be_gt_of_deltaR_ge (4 * p) 1 (by omega) le_rfl
    (c := 94 / 100000) (by norm_num) (by norm_num) (fun r => by
      by_cases h3 : r.1 = 3 ∨ r.1 = 4 * p - 3
      · rw [il_four_mul_prime hp (by omega)]
        have hp17 : (17 : ℝ) ≤ p := by exact_mod_cast h17
        have hcop3 : Nat.Coprime 3 (4 * p) := by
          have h1 : Nat.Coprime 3 4 := by decide
          have h2 : Nat.Coprime 3 p := (Nat.coprime_primes Nat.prime_three hp).mpr (by omega)
          exact h1.mul_right h2
        have hsym : deltaR (4 * p) 1 r.1 = deltaR (4 * p) 1 3 := by
          rcases h3 with hr3 | hr3'
          · rw [hr3]
          · rw [hr3']
            exact deltaR_symm (4 * p) 1 3 (by omega) le_rfl (by omega) (by omega) hcop3
        rw [hsym]
        have hu_neg_mem : (-(5 / 100) : ℝ) ∈ Set.Ioo (-(π / 2)) (π / 2) :=
          ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩
        have hH := case1_bound_gen hp (by omega) (r := 3) (by decide) (by omega)
        rw [ite_eq_left_iff.mpr (fun h => absurd rfl h)] at hH
        have hpt := deltaR_ge_of_coprime_point (4 * p) 1 3 (by omega) le_rfl hcop3 hu_neg_mem
        have harg : (2 * π * (3 : ℕ) + 2 * -(5 / 100 : ℝ)) / ((4 * p : ℕ) : ℝ) =
            (π * (3 : ℕ) + -(5 / 100 : ℝ)) / (2 * (p : ℝ)) := by push_cast; ring
        rw [harg, Real.tan_neg] at hpt
        have htan := tan_005_gt
        have hval : (94 / 100000 : ℝ) * ((p : ℝ) + 1) ≤
            (1 / 2) * (-Real.tan (5 / 100) *
              cotSum (4 * p) 1 ((π * (3 : ℕ) + -(5 / 100)) / (2 * p))) := by
          nlinarith
        exact le_trans (by exact_mod_cast hval) hpt
      · push Not at h3
        have hgt := (deltaR_four_mul_prime_other_gt hp (by omega) r h3.1 h3.2).1
        have hil_pos : 0 < il (4 * p) (tgcd (4 * p) 1) := by
          rw [il_four_mul_prime hp (by omega)]; positivity
        exact le_trans (by exact_mod_cast (by linarith :
          (94 / 100000 : ℝ) * il (4 * p) (tgcd (4 * p) 1) ≤
            (184 / 100000 : ℝ) * il (4 * p) (tgcd (4 * p) 1))) (le_of_lt hgt))
  have hstrict : (94 / 100000 : ℝ) < (94 / 100000 : ℝ) / (1 - 94 / 100000) := by norm_num
  linarith

end MandelRobinsBoundingErrorAndExactness
