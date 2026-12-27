/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import MandelRobinsBoundingErrorAndExactness.PartIII.ThmIII2

set_option autoImplicit false

/-!
# Part III: Theorems III.3, III.4, and Problem 8 Negative Answer

- `thm_III_3`: for every `k ≥ 2` and `m ≥ 2`, `be(tgcd_{2^m}^(k)) > 0.015 · 4^{-k} > 0`.
- `thm_III_3_limsup`: `lim sup_{n → ∞} be(tgcd_n^(k)) > 0` for every `k ≥ 1`.
- `thm_III_4`: along primes `p → ∞` with `n = 2p`,
  `be(tgcd_{2p}) = 2π²/(9p⁴) + O(p^{-5}) = 32π²/(9n⁴) + O(n^{-5})`.
- `problem8_negative`: exactness fails for all `n ≥ 3, k ≥ 1` (holds at `n = 2`), and
  `be(tgcd_n^(k)) = O(1/n)` fails for every `k ≥ 1`.
-/

@[expose] public noncomputable section

namespace MandelRobinsBoundingErrorAndExactness

open Polynomial Real Filter Topology

/-! ## Section 1: Theorem III.3 (`n = 2^m`, `k ≥ 2`) -/

private lemma sum_properDivisors_two_pow {α : Type*} [AddCommMonoid α] (m : ℕ) (f : ℕ → α) :
    ∑ d ∈ (2 ^ m).properDivisors, f d = ∑ s ∈ Finset.Icc 1 m, f (2 ^ (m - s)) := by
  have hdiv : (2 ^ m).properDivisors = (Finset.range m).image (fun j => 2 ^ j) := by
    ext d
    simp only [Nat.mem_properDivisors, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨hd, hlt⟩
      rw [Nat.dvd_prime_pow Nat.prime_two] at hd
      rcases hd with ⟨j, _, rfl⟩
      have hjlt : j < m := by
        by_contra h
        push Not at h
        have : 2 ^ m ≤ 2 ^ j := Nat.pow_le_pow_right (by omega) h
        omega
      exact ⟨j, hjlt, rfl⟩
    · rintro ⟨j, hj, rfl⟩
      exact ⟨Nat.pow_dvd_pow 2 (le_of_lt hj), Nat.pow_lt_pow_right (by omega) hj⟩
  rw [hdiv, Finset.sum_image (fun a _ b _ h => Nat.pow_right_injective (by omega : 2 ≤ 2) h)]
  refine Finset.sum_bij (fun j _ => m - j) (fun j hj => ?_) (fun a ha b hb h => ?_)
    (fun s hs => ?_) (fun j hj => ?_)
  · simp only [Finset.mem_range] at hj
    simp only [Finset.mem_Icc]; omega
  · simp only [Finset.mem_range] at ha hb; omega
  · simp only [Finset.mem_Icc] at hs
    exact ⟨m - s, Finset.mem_range.mpr (by omega), by omega⟩
  · simp only [Finset.mem_range] at hj
    rw [Nat.sub_sub_self (le_of_lt hj)]

private lemma il_two_pow (m k : ℕ) (hm : 2 ≤ m) (hk : 1 ≤ k) :
    il (2 ^ m) (tgcd (2 ^ m) k) = (2 : ℝ) ^ (k * (m - 1)) / 2 := by
  have h2m : 3 ≤ 2 ^ m := by
    have : 2 ^ 2 ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) hm
    omega
  rw [il_tgcd (2 ^ m) k h2m hk, jordan_prime_pow (k := k) Nat.prime_two (by omega)]
  push_cast
  have hpow : ((2 : ℝ) ^ m) ^ k = (2 : ℝ) ^ (k * m) := by rw [← pow_mul, mul_comm]
  rw [hpow]; ring

private lemma jordan_two_pow_cast {k a : ℕ} (ha : 1 ≤ a) :
    jordan k (2 ^ a) = (2 : ℝ) ^ (k * a) * (1 - ((2 : ℝ) ^ k)⁻¹) := by
  rw [jordan_prime_pow (k := k) Nat.prime_two ha]
  push_cast
  have hka : k * a = k * (a - 1) + k := by
    have : a = (a - 1) + 1 := by omega
    conv_lhs => rw [this]
    ring
  have h2 : (2 : ℝ) ^ (k * (a - 1)) = (2 : ℝ) ^ (k * a) * ((2 : ℝ) ^ k)⁻¹ := by
    rw [hka, pow_add, mul_assoc, mul_inv_cancel₀ (by positivity), mul_one]
  rw [h2]; ring

private lemma cot_abs_le_inv_of_dist {x δ : ℝ} (hδ0 : 0 < δ) (hδpi : δ < π / 2)
    (hx1 : δ ≤ x) (hx2 : x ≤ π - δ) : |Real.cot x| < δ⁻¹ := by
  have hle : Real.cot x ≤ Real.cot δ := by
    rcases eq_or_lt_of_le hx1 with rfl | hlt
    · exact le_rfl
    · exact le_of_lt (strictAntiOn_cot_Ioo ⟨hδ0, by linarith⟩ ⟨by linarith, by linarith⟩ hlt)
  have hge : -Real.cot δ ≤ Real.cot x := by
    have h1 : Real.cot (π - δ) = -Real.cot δ := cot_pi_sub δ
    rw [← h1]
    rcases eq_or_lt_of_le hx2 with rfl | hlt
    · exact le_rfl
    · exact le_of_lt (strictAntiOn_cot_Ioo ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ hlt)
  have hinv : Real.cot δ < δ⁻¹ := cot_lt_inv ⟨hδ0, by linarith⟩
  rw [abs_lt]
  exact ⟨by linarith, by linarith⟩

private lemma geom_half_sum (n : ℕ) :
    ∑ j ∈ Finset.range n, ((1 / 2 : ℝ)) ^ j = 2 - 2 * ((1 / 2 : ℝ)) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, pow_succ]
    ring

private lemma geom_half_Icc (m : ℕ) (hm : 4 ≤ m) :
    ∑ s ∈ Finset.Icc 4 (m - 1), ((1 / 2 : ℝ)) ^ (s - 4) =
      2 - 2 * ((1 / 2 : ℝ)) ^ (m - 4) := by
  have hbij : ∑ s ∈ Finset.Icc 4 (m - 1), ((1 / 2 : ℝ)) ^ (s - 4) =
      ∑ j ∈ Finset.range (m - 4), ((1 / 2 : ℝ)) ^ j := by
    refine Finset.sum_bij (fun s _ => s - 4) (fun s hs => ?_) (fun a ha b hb h => ?_)
      (fun j hj => ?_) (fun _ _ => rfl)
    · simp only [Finset.mem_Icc] at hs
      simp only [Finset.mem_range]; omega
    · simp only [Finset.mem_Icc] at ha hb; omega
    · simp only [Finset.mem_range] at hj
      exact ⟨j + 4, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
  rw [hbij, geom_half_sum]

private lemma thm_III_3_odd_sector {k m r : ℕ} (hk : 2 ≤ k) (hm : 2 ≤ m)
    (hr_odd : r % 2 = 1) (hr_lt : r < 2 ^ (m - 1)) :
    (((15 / 1000 : ℝ) * ((4 : ℝ) ^ k)⁻¹ * il (2 ^ m) (tgcd (2 ^ m) k) : ℝ) : EReal) ≤
      deltaR (2 ^ m) k r := by
  have h2m_ge3 : 3 ≤ 2 ^ m := by
    have : 2 ^ 2 ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) hm
    omega
  have hcop : Nat.Coprime r (2 ^ m) := by
    refine Nat.Coprime.pow_right m ?_
    rw [Nat.coprime_comm]
    exact Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)
  set I : ℝ := (2 : ℝ) ^ (k * (m - 1)) / 2
  have hI_pos : 0 < I := by positivity
  have hil : il (2 ^ m) (tgcd (2 ^ m) k) = I := il_two_pow m k (by omega) (by omega)
  set inv2k : ℝ := ((2 : ℝ) ^ k)⁻¹
  have hinv2k_pos : 0 < inv2k := by positivity
  have hinv2k_le : inv2k ≤ 1 / 4 := by
    have h4 : (4 : ℝ) ≤ (2 : ℝ) ^ k := by
      have : (2 : ℕ) ^ 2 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk
      exact_mod_cast this
    simpa [inv2k] using inv_anti₀ (by norm_num : (0 : ℝ) < 4) h4
  set A2 : ℝ := 2 * inv2k * (1 - inv2k)
  have hA2_pos : 0 < A2 := by nlinarith only [hinv2k_pos, hinv2k_le]
  set u0 : ℝ := ((2 : ℝ) ^ (k + 2))⁻¹
  have hu0_pos : 0 < u0 := by positivity
  have hu0_eq : u0 = inv2k / 4 := by
    simp only [u0, inv2k, pow_add, mul_inv]; norm_num; ring
  have hu0_le : u0 ≤ 1 / 16 := by linarith only [hu0_eq, hinv2k_le]
  set σ : ℝ := if r % 4 = 1 then 1 else -1
  have hσ_sq : σ * σ = 1 := by simp only [σ]; split_ifs <;> norm_num
  have hσ_abs : |σ| = 1 := by simp only [σ]; split_ifs <;> norm_num
  set u : ℝ := σ * u0
  have hu_abs : |u| = u0 := by
    simp only [u, abs_mul, hσ_abs, one_mul, abs_of_pos hu0_pos]
  have hu_mem : u ∈ Set.Ioo (-(π / 2)) (π / 2) := by
    have h1 := abs_le.mp (le_of_eq hu_abs)
    exact ⟨by linarith only [h1.1, hu0_le, Real.pi_gt_three],
      by linarith only [h1.2, hu0_le, Real.pi_gt_three]⟩
  have hpt := deltaR_ge_of_coprime_point (2 ^ m) k r h2m_ge3 (by omega) hcop hu_mem
  have htan_u : Real.tan u = σ * Real.tan u0 := by
    simp only [u, σ]; split_ifs <;> simp [Real.tan_neg]
  -- Normalize cotSum / I into ∑ s ∈ Icc 1 m, c s * cot((π r + u) / 2^s)
  set c : ℕ → ℝ := fun s => jordan k (2 ^ (m - s)) / I
  have hH_norm : cotSum (2 ^ m) k ((2 * π * (r : ℝ) + 2 * u) / ((2 ^ m : ℕ) : ℝ)) / I =
      ∑ s ∈ Finset.Icc 1 m, c s * Real.cot ((π * (r : ℝ) + u) / (2 : ℝ) ^ s) := by
    unfold cotSum
    rw [Finset.sum_div, sum_properDivisors_two_pow m]
    refine Finset.sum_congr rfl fun s hs => ?_
    simp only [Finset.mem_Icc] at hs
    have harg : ((2 ^ (m - s) : ℕ) : ℝ) * ((2 * π * (r : ℝ) + 2 * u) / ((2 ^ m : ℕ) : ℝ)) / 2 =
        (π * (r : ℝ) + u) / (2 : ℝ) ^ s := by
      push_cast
      have hpow : (2 : ℝ) ^ m = (2 : ℝ) ^ (m - s) * (2 : ℝ) ^ s := by
        rw [← pow_add, Nat.sub_add_cancel hs.2]
      rw [hpow]
      have h1 : (2 : ℝ) ^ (m - s) ≠ 0 := by positivity
      have h2 : (2 : ℝ) ^ s ≠ 0 := by positivity
      field_simp [h1, h2]
    rw [harg, mul_div_right_comm]
  -- Exact formulas for c s
  have hc_lt : ∀ s : ℕ, 1 ≤ s → s ≤ m - 1 → c s = inv2k ^ (s - 1) * (2 * (1 - inv2k)) := by
    intro s hs1 hsm
    simp only [c, I]
    rw [jordan_two_pow_cast (by omega : 1 ≤ m - s)]
    have hpow : (2 : ℝ) ^ (k * (m - s)) / (2 : ℝ) ^ (k * (m - 1)) = inv2k ^ (s - 1) := by
      have hkm : k * (m - 1) = k * (m - s) + k * (s - 1) := by
        have : m - 1 = (m - s) + (s - 1) := by omega
        rw [this, mul_add]
      rw [hkm, pow_add, div_mul_eq_div_div, div_self (by positivity), one_div, pow_mul, inv_pow]
    calc (2 : ℝ) ^ (k * (m - s)) * (1 - inv2k) / ((2 : ℝ) ^ (k * (m - 1)) / 2)
        = ((2 : ℝ) ^ (k * (m - s)) / (2 : ℝ) ^ (k * (m - 1))) * (2 * (1 - inv2k)) := by ring
      _ = inv2k ^ (s - 1) * (2 * (1 - inv2k)) := by rw [hpow]
  have hc_ge2 : ∀ s : ℕ, 2 ≤ s → s ≤ m - 1 → c s = inv2k ^ (s - 2) * A2 := by
    intro s hs2 hsm
    rw [hc_lt s (by omega) hsm]
    have hs1 : s - 1 = (s - 2) + 1 := by omega
    rw [hs1, pow_succ]
    simp only [A2]; ring
  have hc_m : c m = inv2k ^ (m - 2) / (1 - inv2k) * A2 := by
    simp only [c, I, Nat.sub_self, pow_zero, jordan_one_arg]
    have hpow : ((2 : ℝ) ^ (k * (m - 1)))⁻¹ = inv2k ^ (m - 1) := by
      rw [pow_mul, inv_pow]
    have hm1 : m - 1 = (m - 2) + 1 := by omega
    have h1m : 1 - inv2k ≠ 0 := by linarith only [hinv2k_le]
    calc (1 : ℝ) / ((2 : ℝ) ^ (k * (m - 1)) / 2)
        = 2 * ((2 : ℝ) ^ (k * (m - 1)))⁻¹ := by ring
      _ = 2 * inv2k ^ ((m - 2) + 1) := by rw [hpow, hm1]
      _ = inv2k ^ (m - 2) / (1 - inv2k) * A2 := by
          rw [pow_succ]; simp only [A2]; field_simp [h1m]
  have hc_nn : ∀ s : ℕ, 0 ≤ c s := fun s =>
    div_nonneg (le_of_lt (jordan_pos (by positivity) (by omega))) (le_of_lt hI_pos)
  -- Step 1: s = 1 term
  have hs1_bound : -(126 / 1000 : ℝ) * A2 ≤ σ * (c 1 * Real.cot ((π * (r : ℝ) + u) / (2 : ℝ) ^ 1)) := by
    have hc1 : c 1 = (2 : ℝ) ^ k * A2 := by
      rw [hc_lt 1 le_rfl (by omega), Nat.sub_self, pow_zero, one_mul]
      simp only [A2, inv2k]
      have hne : (2 : ℝ) ^ k ≠ 0 := by positivity
      field_simp [hne]
    have hq : r = 2 * (r / 2) + 1 := by omega
    have hcot1 : Real.cot ((π * (r : ℝ) + u) / (2 : ℝ) ^ 1) = -Real.tan (u / 2) := by
      have harg : (π * (r : ℝ) + u) / (2 : ℝ) ^ 1 = (π / 2 + u / 2) + ((r / 2 : ℕ) : ℝ) * π := by
        conv_lhs => rw [hq]
        push_cast; ring
      rw [harg, cot_add_nat_mul_pi, cot_pi_div_two_add]
    have htan_half : Real.tan (u / 2) = σ * Real.tan (u0 / 2) := by
      simp only [u, σ]; split_ifs <;> simp [neg_div, Real.tan_neg]
    have hprod : σ * (c 1 * Real.cot ((π * (r : ℝ) + u) / (2 : ℝ) ^ 1)) = -c 1 * Real.tan (u0 / 2) := by
      rw [hcot1, htan_half]
      calc σ * (c 1 * -(σ * Real.tan (u0 / 2))) = -(σ * σ) * (c 1 * Real.tan (u0 / 2)) := by ring
        _ = -c 1 * Real.tan (u0 / 2) := by rw [hσ_sq]; ring
    rw [hprod, hc1]
    have htan_le : Real.tan (u0 / 2) ≤ (u0 / 2) / (1 - (u0 / 2) ^ 2 / 2) :=
      tan_le_div_of_mem_Ioo ⟨by positivity, by linarith only [hu0_le]⟩
    have hden : 1 - (1 / 32 : ℝ) ^ 2 / 2 ≤ 1 - (u0 / 2) ^ 2 / 2 := by nlinarith only [hu0_pos, hu0_le]
    have htan_le2 : Real.tan (u0 / 2) ≤ (u0 / 2) / (1 - (1 / 32 : ℝ) ^ 2 / 2) :=
      le_trans htan_le (div_le_div_of_nonneg_left (by positivity) (by norm_num) hden)
    have hmul : (2 : ℝ) ^ k * (u0 / 2) = 1 / 8 := by
      rw [hu0_eq]; simp only [inv2k]
      have hne : (2 : ℝ) ^ k ≠ 0 := by positivity
      field_simp [hne]; norm_num
    have h2k_tan : (2 : ℝ) ^ k * Real.tan (u0 / 2) ≤ 126 / 1000 := by
      have h1 : (2 : ℝ) ^ k * Real.tan (u0 / 2) ≤ ((2 : ℝ) ^ k * (u0 / 2)) / (1 - (1 / 32 : ℝ) ^ 2 / 2) := by
        rw [mul_div_assoc]
        exact mul_le_mul_of_nonneg_left htan_le2 (by positivity)
      rw [hmul] at h1
      linarith only [h1]
    nlinarith only [hA2_pos, h2k_tan]
  -- Step 2: s = 2 term
  have hs2_bound : (969 / 1000 : ℝ) * A2 ≤ σ * (c 2 * Real.cot ((π * (r : ℝ) + u) / (2 : ℝ) ^ 2)) := by
    have hc2_ge : A2 ≤ c 2 := by
      by_cases hm2 : m = 2
      · subst hm2; rw [hc_m, Nat.sub_self, pow_zero]
        have h1 : 1 ≤ (1 : ℝ) / (1 - inv2k) := by
          rw [le_div_iff₀ (by linarith only [hinv2k_le])]; linarith only [hinv2k_pos]
        nlinarith only [hA2_pos, h1]
      · rw [hc_ge2 2 le_rfl (by omega), Nat.sub_self, pow_zero, one_mul]
    have hcot2 : σ * Real.cot ((π * (r : ℝ) + u) / (2 : ℝ) ^ 2) = Real.cot ((π + u0) / 4) := by
      have hmod : r % 4 = 1 ∨ r % 4 = 3 := by omega
      rcases hmod with h1 | h3
      · have hσ1 : σ = 1 := by simp only [σ, h1, ite_true]
        have hq : r = 4 * (r / 4) + 1 := by omega
        have harg : (π * (r : ℝ) + u) / (2 : ℝ) ^ 2 = (π + u0) / 4 + ((r / 4 : ℕ) : ℝ) * π := by
          rw [show u = u0 by simp only [u, hσ1, one_mul]]
          conv_lhs => rw [hq]
          push_cast; ring
        rw [hσ1, one_mul, harg, cot_add_nat_mul_pi]
      · have hσ1 : σ = -1 := by simp only [σ, show ¬ (r % 4 = 1) by omega, ite_false]
        have hq : r = 4 * (r / 4) + 3 := by omega
        have harg : (π * (r : ℝ) + u) / (2 : ℝ) ^ 2 = -((π + u0) / 4) + (((r / 4 + 1) : ℕ) : ℝ) * π := by
          rw [show u = -u0 by simp only [u, hσ1]; ring]
          conv_lhs => rw [hq]
          push_cast; ring
        rw [hσ1, harg, cot_add_nat_mul_pi, cot_neg]; ring
    have hcot_ge : (969 / 1000 : ℝ) ≤ Real.cot ((π + u0) / 4) :=
      cot_ge_of_bounds (by linarith only [Real.pi_pos, hu0_pos]) (t := 80105 / 100000)
        (by linarith only [hu0_le, Real.pi_lt_d6]) (by linarith only [Real.pi_gt_d6])
        (by unfold sinHi; norm_num) (by unfold sinHi cosLo; norm_num) (by norm_num)
    have heq : σ * (c 2 * Real.cot ((π * (r : ℝ) + u) / (2 : ℝ) ^ 2)) =
        c 2 * (σ * Real.cot ((π * (r : ℝ) + u) / (2 : ℝ) ^ 2)) := by ring
    rw [heq, hcot2]
    nlinarith only [hA2_pos, hc2_ge, hcot_ge]
  -- Combine into (8 / 100) * A2 ≤ σ * (H / I) by splitting m = 2, m = 3, m ≥ 4
  have hH_ge : (8 / 100 : ℝ) * A2 ≤
      σ * (cotSum (2 ^ m) k ((2 * π * (r : ℝ) + 2 * u) / ((2 ^ m : ℕ) : ℝ)) / I) := by
    rw [hH_norm, Finset.mul_sum]
    by_cases hm2 : m = 2
    · subst hm2
      have hIcc2 : Finset.Icc 1 2 = {1, 2} := by decide
      rw [hIcc2, Finset.sum_pair (by decide)]
      linarith only [hs1_bound, hs2_bound, hA2_pos]
    · have hm3 : 3 ≤ m := by omega
      have hcot3_ge : -(425 / 1000 : ℝ) ≤ σ * Real.cot ((π * (r : ℝ) + u) / (2 : ℝ) ^ 3) := by
        have hmod8 : r % 8 = 1 ∨ r % 8 = 3 ∨ r % 8 = 5 ∨ r % 8 = 7 := by omega
        rcases hmod8 with h1 | h3 | h5 | h7
        · have hσ1 : σ = 1 := by simp only [σ, show r % 4 = 1 by omega, ite_true]
          have hq : r = 8 * (r / 8) + 1 := by omega
          have harg : (π * (r : ℝ) + u) / (2 : ℝ) ^ 3 = (π + u0) / 8 + ((r / 8 : ℕ) : ℝ) * π := by
            rw [show u = u0 by simp only [u, hσ1, one_mul]]
            conv_lhs => rw [hq]
            push_cast; ring
          rw [hσ1, one_mul, harg, cot_add_nat_mul_pi]
          have hpos : 0 < Real.cot ((π + u0) / 8) := by
            rw [Real.cot_eq_cos_div_sin]
            exact div_pos (Real.cos_pos_of_mem_Ioo ⟨by linarith only [Real.pi_pos, hu0_pos],
              by linarith only [Real.pi_gt_three, hu0_le]⟩)
              (Real.sin_pos_of_pos_of_lt_pi (by linarith only [Real.pi_pos, hu0_pos])
                (by linarith only [Real.pi_gt_three, hu0_le]))
          linarith only [hpos]
        · have hσ1 : σ = -1 := by simp only [σ, show ¬ (r % 4 = 1) by omega, ite_false]
          have hq : r = 8 * (r / 8) + 3 := by omega
          have harg : (π * (r : ℝ) + u) / (2 : ℝ) ^ 3 = (3 * π - u0) / 8 + ((r / 8 : ℕ) : ℝ) * π := by
            rw [show u = -u0 by simp only [u, hσ1]; ring]
            conv_lhs => rw [hq]
            push_cast; ring
          rw [hσ1, harg, cot_add_nat_mul_pi]
          have hcot_le : Real.cot ((3 * π - u0) / 8) ≤ 425 / 1000 :=
            cot_le_of_bounds (t := 117 / 100) (by norm_num)
              (by linarith only [hu0_le, Real.pi_gt_d6]) (by linarith only [hu0_pos, Real.pi_pos])
              (by unfold sinLo; norm_num) (by unfold cosHi sinLo; norm_num) (by norm_num)
          linarith only [hcot_le]
        · have hσ1 : σ = 1 := by simp only [σ, show r % 4 = 1 by omega, ite_true]
          have hq : r = 8 * (r / 8) + 5 := by omega
          have harg : (π * (r : ℝ) + u) / (2 : ℝ) ^ 3 = -((3 * π - u0) / 8) + (((r / 8 + 1) : ℕ) : ℝ) * π := by
            rw [show u = u0 by simp only [u, hσ1, one_mul]]
            conv_lhs => rw [hq]
            push_cast; ring
          rw [hσ1, one_mul, harg, cot_add_nat_mul_pi, cot_neg]
          have hcot_le : Real.cot ((3 * π - u0) / 8) ≤ 425 / 1000 :=
            cot_le_of_bounds (t := 117 / 100) (by norm_num)
              (by linarith only [hu0_le, Real.pi_gt_d6]) (by linarith only [hu0_pos, Real.pi_pos])
              (by unfold sinLo; norm_num) (by unfold cosHi sinLo; norm_num) (by norm_num)
          linarith only [hcot_le]
        · have hσ1 : σ = -1 := by simp only [σ, show ¬ (r % 4 = 1) by omega, ite_false]
          have hq : r = 8 * (r / 8) + 7 := by omega
          have harg : (π * (r : ℝ) + u) / (2 : ℝ) ^ 3 = -((π + u0) / 8) + (((r / 8 + 1) : ℕ) : ℝ) * π := by
            rw [show u = -u0 by simp only [u, hσ1]; ring]
            conv_lhs => rw [hq]
            push_cast; ring
          rw [hσ1, harg, cot_add_nat_mul_pi, cot_neg]
          have hpos : 0 < Real.cot ((π + u0) / 8) := by
            rw [Real.cot_eq_cos_div_sin]
            exact div_pos (Real.cos_pos_of_mem_Ioo ⟨by linarith only [Real.pi_pos, hu0_pos],
              by linarith only [Real.pi_gt_three, hu0_le]⟩)
              (Real.sin_pos_of_pos_of_lt_pi (by linarith only [Real.pi_pos, hu0_pos])
                (by linarith only [Real.pi_gt_three, hu0_le]))
          linarith only [hpos]
      by_cases hm3eq : m = 3
      · subst hm3eq
        have hIcc3 : Finset.Icc 1 3 = {1, 2, 3} := by decide
        rw [hIcc3, Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
        have hc3_le : c 3 ≤ (1 / 3 : ℝ) * A2 := by
          rw [hc_m]; norm_num
          have hfrac : inv2k / (1 - inv2k) ≤ 1 / 3 := by
            rw [div_le_iff₀ (by linarith only [hinv2k_le])]; linarith only [hinv2k_le]
          nlinarith only [hA2_pos, hfrac]
        have hs3 : -(425 / 3000 : ℝ) * A2 ≤ σ * (c 3 * Real.cot ((π * (r : ℝ) + u) / (2 : ℝ) ^ 3)) := by
          have heq : σ * (c 3 * Real.cot ((π * (r : ℝ) + u) / (2 : ℝ) ^ 3)) =
              c 3 * (σ * Real.cot ((π * (r : ℝ) + u) / (2 : ℝ) ^ 3)) := by ring
          rw [heq]; nlinarith only [hc_nn 3, hc3_le, hcot3_ge]
        linarith only [hs1_bound, hs2_bound, hs3, hA2_pos]
      · have hm4 : 4 ≤ m := by omega
        have hc3_le : c 3 ≤ (1 / 4 : ℝ) * A2 := by
          rw [hc_ge2 3 (by omega) (by omega)]; norm_num
          nlinarith only [hA2_pos, hinv2k_le]
        have hs3 : -(425 / 4000 : ℝ) * A2 ≤ σ * (c 3 * Real.cot ((π * (r : ℝ) + u) / (2 : ℝ) ^ 3)) := by
          have heq : σ * (c 3 * Real.cot ((π * (r : ℝ) + u) / (2 : ℝ) ^ 3)) =
              c 3 * (σ * Real.cot ((π * (r : ℝ) + u) / (2 : ℝ) ^ 3)) := by ring
          rw [heq]; nlinarith only [hc_nn 3, hc3_le, hcot3_ge]
        have hsplit : ∑ s ∈ Finset.Icc 1 m, σ * (c s * Real.cot ((π * (r : ℝ) + u) / (2 : ℝ) ^ s)) =
            σ * (c 1 * Real.cot ((π * (r : ℝ) + u) / (2 : ℝ) ^ 1)) +
            σ * (c 2 * Real.cot ((π * (r : ℝ) + u) / (2 : ℝ) ^ 2)) +
            σ * (c 3 * Real.cot ((π * (r : ℝ) + u) / (2 : ℝ) ^ 3)) +
            (∑ s ∈ Finset.Icc 4 (m - 1), σ * (c s * Real.cot ((π * (r : ℝ) + u) / (2 : ℝ) ^ s))) +
            σ * (c m * Real.cot ((π * (r : ℝ) + u) / (2 : ℝ) ^ m)) := by
          have h1 : Finset.Icc 1 m = insert m (Finset.Icc 1 (m - 1)) := by
            ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          have h2 : Finset.Icc 1 (m - 1) = insert 1 (insert 2 (insert 3 (Finset.Icc 4 (m - 1)))) := by
            ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          rw [h1, Finset.sum_insert (by simp; omega), h2,
            Finset.sum_insert (by simp), Finset.sum_insert (by simp),
            Finset.sum_insert (by simp)]
          ring
        rw [hsplit]
        have hcot_tail : ∀ s : ℕ, 4 ≤ s →
            |Real.cot ((π * (r : ℝ) + u) / (2 : ℝ) ^ s)| ≤ (2 : ℝ) ^ s / ((98 / 100 : ℝ) * π) := by
          intro s hs4
          set N : ℕ := 2 ^ s
          have hN_pos : 0 < N := by positivity
          have hN_ge : 16 ≤ N := by
            have : 2 ^ 4 ≤ 2 ^ s := Nat.pow_le_pow_right (by omega) hs4
            omega
          set a : ℕ := r % N
          have ha_lt : a < N := Nat.mod_lt r hN_pos
          have ha_odd : a % 2 = 1 := by
            have h2dvd : 2 ∣ N := dvd_pow_self 2 (by omega)
            have : (r % N) % 2 = r % 2 := Nat.mod_mod_of_dvd r h2dvd
            omega
          have ha_ge1 : 1 ≤ a := by omega
          have hq : r = N * (r / N) + a := (Nat.div_add_mod r N).symm
          have harg : (π * (r : ℝ) + u) / (2 : ℝ) ^ s =
              (π * (a : ℝ) + u) / (2 : ℝ) ^ s + ((r / N : ℕ) : ℝ) * π := by
            conv_lhs => rw [hq]
            have hNR : (N : ℝ) = (2 : ℝ) ^ s := by simp [N]
            push_cast; rw [hNR]
            have hne : (2 : ℝ) ^ s ≠ 0 := by positivity
            field_simp [hne]; ring
          rw [harg, cot_add_nat_mul_pi]
          set δ : ℝ := (98 / 100 : ℝ) * π / (2 : ℝ) ^ s
          have hδ0 : 0 < δ := by positivity
          have h2s_ge : (16 : ℝ) ≤ (2 : ℝ) ^ s := by exact_mod_cast hN_ge
          have hδpi : δ < π / 2 := by
            simp only [δ]; rw [div_lt_iff₀ (by positivity)]
            nlinarith only [h2s_ge, Real.pi_pos]
          have hu_bd := abs_le.mp (le_of_eq hu_abs)
          have ha1R : (1 : ℝ) ≤ a := by exact_mod_cast ha_ge1
          have haNR : (a : ℝ) ≤ (2 : ℝ) ^ s - 1 := by
            have : (a : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast (by omega : a + 1 ≤ N)
            have hNR : (N : ℝ) = (2 : ℝ) ^ s := by simp [N]
            linarith only [this, hNR]
          have hx1 : δ ≤ (π * (a : ℝ) + u) / (2 : ℝ) ^ s := by
            simp only [δ]
            refine div_le_div_of_nonneg_right ?_ (by positivity)
            have hpa : π ≤ π * (a : ℝ) := by nlinarith only [ha1R, Real.pi_pos]
            linarith only [hpa, hu_bd.1, hu0_le, Real.pi_gt_d2]
          have hx2 : (π * (a : ℝ) + u) / (2 : ℝ) ^ s ≤ π - δ := by
            simp only [δ]
            rw [show π - (98 / 100 : ℝ) * π / (2 : ℝ) ^ s =
              (π * (2 : ℝ) ^ s - (98 / 100 : ℝ) * π) / (2 : ℝ) ^ s by
              field_simp [(by positivity : (2 : ℝ) ^ s ≠ 0)]]
            refine div_le_div_of_nonneg_right ?_ (by positivity)
            have hpa : π * (a : ℝ) ≤ π * (2 : ℝ) ^ s - π := by nlinarith only [haNR, Real.pi_pos]
            linarith only [hpa, hu_bd.2, hu0_le, Real.pi_gt_d2]
          have hlt := cot_abs_le_inv_of_dist hδ0 hδpi hx1 hx2
          have hinv : δ⁻¹ = (2 : ℝ) ^ s / ((98 / 100 : ℝ) * π) := by
            simp only [δ, inv_div]
          linarith only [hlt, hinv]
        have hmid_bound : -((2 - 2 * ((1 / 2 : ℝ)) ^ (m - 4)) * A2 / ((98 / 100 : ℝ) * π)) ≤
            ∑ s ∈ Finset.Icc 4 (m - 1), σ * (c s * Real.cot ((π * (r : ℝ) + u) / (2 : ℝ) ^ s)) := by
          have hsum_le : ∑ s ∈ Finset.Icc 4 (m - 1),
              (-(((1 / 2 : ℝ)) ^ (s - 4) * A2 / ((98 / 100 : ℝ) * π))) ≤
              ∑ s ∈ Finset.Icc 4 (m - 1),
                σ * (c s * Real.cot ((π * (r : ℝ) + u) / (2 : ℝ) ^ s)) := by
            refine Finset.sum_le_sum fun s hs => ?_
            simp only [Finset.mem_Icc] at hs
            have hcs : c s ≤ ((1 / 4 : ℝ)) ^ (s - 2) * A2 := by
              rw [hc_ge2 s (by omega) hs.2]
              exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (le_of_lt hinv2k_pos) hinv2k_le _)
                (le_of_lt hA2_pos)
            have hpow_eq : ((1 / 4 : ℝ)) ^ (s - 2) * (2 : ℝ) ^ s = ((1 / 2 : ℝ)) ^ (s - 4) := by
              have h4 : (1 / 4 : ℝ) = ((1 / 2 : ℝ)) ^ 2 := by norm_num
              have hs_eq : s = 4 + (s - 4) := by omega
              have hs2_eq : 2 * (s - 2) = 4 + 2 * (s - 4) := by omega
              have hmul : ((1 / 2 : ℝ)) ^ (2 * (s - 4)) * (2 : ℝ) ^ (s - 4) = ((1 / 2 : ℝ)) ^ (s - 4) := by
                rw [show 2 * (s - 4) = (s - 4) + (s - 4) by ring, pow_add, mul_assoc, ← mul_pow]
                norm_num
              calc ((1 / 4 : ℝ)) ^ (s - 2) * (2 : ℝ) ^ s
                  = ((1 / 2 : ℝ)) ^ (2 * (s - 2)) * (2 : ℝ) ^ (4 + (s - 4)) := by
                    rw [h4, ← pow_mul]; conv_lhs => rhs; rw [hs_eq]
                _ = ((1 / 2 : ℝ)) ^ (4 + 2 * (s - 4)) * (2 : ℝ) ^ (4 + (s - 4)) := by rw [hs2_eq]
                _ = (((1 / 2 : ℝ)) ^ 4 * (2 : ℝ) ^ 4) * (((1 / 2 : ℝ)) ^ (2 * (s - 4)) * (2 : ℝ) ^ (s - 4)) := by
                    rw [pow_add, pow_add]; ring
                _ = ((1 / 2 : ℝ)) ^ (s - 4) := by rw [hmul]; norm_num
            have habs : |σ * (c s * Real.cot ((π * (r : ℝ) + u) / (2 : ℝ) ^ s))| ≤
                ((1 / 2 : ℝ)) ^ (s - 4) * A2 / ((98 / 100 : ℝ) * π) := by
              rw [abs_mul, hσ_abs, one_mul, abs_mul, abs_of_nonneg (hc_nn s)]
              calc c s * |Real.cot ((π * (r : ℝ) + u) / (2 : ℝ) ^ s)|
                  ≤ (((1 / 4 : ℝ)) ^ (s - 2) * A2) * ((2 : ℝ) ^ s / ((98 / 100 : ℝ) * π)) :=
                    mul_le_mul hcs (hcot_tail s hs.1) (abs_nonneg _) (by positivity)
                _ = (((1 / 4 : ℝ)) ^ (s - 2) * (2 : ℝ) ^ s) * A2 / ((98 / 100 : ℝ) * π) := by ring
                _ = ((1 / 2 : ℝ)) ^ (s - 4) * A2 / ((98 / 100 : ℝ) * π) := by rw [hpow_eq]
            exact (abs_le.mp habs).1
          have hsum_eq : ∑ s ∈ Finset.Icc 4 (m - 1),
              (-(((1 / 2 : ℝ)) ^ (s - 4) * A2 / ((98 / 100 : ℝ) * π))) =
              -((2 - 2 * ((1 / 2 : ℝ)) ^ (m - 4)) * A2 / ((98 / 100 : ℝ) * π)) := by
            rw [Finset.sum_neg_distrib, ← Finset.sum_div, ← Finset.sum_mul, geom_half_Icc m hm4]
          rwa [hsum_eq] at hsum_le
        have hlast_bound : -((4 / 3 : ℝ) * ((1 / 2 : ℝ)) ^ (m - 4) * A2 / ((98 / 100 : ℝ) * π)) ≤
            σ * (c m * Real.cot ((π * (r : ℝ) + u) / (2 : ℝ) ^ m)) := by
          have hcm_le : c m ≤ (4 / 3 : ℝ) * ((1 / 4 : ℝ)) ^ (m - 2) * A2 := by
            rw [hc_m]
            have h1 : (1 - inv2k)⁻¹ ≤ 4 / 3 := by
              rw [inv_le_comm₀ (by linarith only [hinv2k_le]) (by norm_num)]; linarith only [hinv2k_le]
            have h2 : inv2k ^ (m - 2) ≤ ((1 / 4 : ℝ)) ^ (m - 2) :=
              pow_le_pow_left₀ (le_of_lt hinv2k_pos) hinv2k_le _
            have h3 : inv2k ^ (m - 2) / (1 - inv2k) ≤ (4 / 3 : ℝ) * ((1 / 4 : ℝ)) ^ (m - 2) := by
              rw [div_eq_mul_inv]
              nlinarith only [h1, h2, hinv2k_pos, pow_nonneg (le_of_lt hinv2k_pos) (m - 2)]
            nlinarith only [hA2_pos, h3]
          have hpow_eq : ((1 / 4 : ℝ)) ^ (m - 2) * (2 : ℝ) ^ m = ((1 / 2 : ℝ)) ^ (m - 4) := by
            have h4 : (1 / 4 : ℝ) = ((1 / 2 : ℝ)) ^ 2 := by norm_num
            have hm_eq : m = 4 + (m - 4) := by omega
            have hm2_eq : 2 * (m - 2) = 4 + 2 * (m - 4) := by omega
            have hmul : ((1 / 2 : ℝ)) ^ (2 * (m - 4)) * (2 : ℝ) ^ (m - 4) = ((1 / 2 : ℝ)) ^ (m - 4) := by
              rw [show 2 * (m - 4) = (m - 4) + (m - 4) by ring, pow_add, mul_assoc, ← mul_pow]
              norm_num
            calc ((1 / 4 : ℝ)) ^ (m - 2) * (2 : ℝ) ^ m
                = ((1 / 2 : ℝ)) ^ (2 * (m - 2)) * (2 : ℝ) ^ (4 + (m - 4)) := by
                  rw [h4, ← pow_mul]; conv_lhs => rhs; rw [hm_eq]
              _ = ((1 / 2 : ℝ)) ^ (4 + 2 * (m - 4)) * (2 : ℝ) ^ (4 + (m - 4)) := by rw [hm2_eq]
              _ = (((1 / 2 : ℝ)) ^ 4 * (2 : ℝ) ^ 4) * (((1 / 2 : ℝ)) ^ (2 * (m - 4)) * (2 : ℝ) ^ (m - 4)) := by
                  rw [pow_add, pow_add]; ring
              _ = ((1 / 2 : ℝ)) ^ (m - 4) := by rw [hmul]; norm_num
          have habs : |σ * (c m * Real.cot ((π * (r : ℝ) + u) / (2 : ℝ) ^ m))| ≤
              (4 / 3 : ℝ) * ((1 / 2 : ℝ)) ^ (m - 4) * A2 / ((98 / 100 : ℝ) * π) := by
            rw [abs_mul, hσ_abs, one_mul, abs_mul, abs_of_nonneg (hc_nn m)]
            calc c m * |Real.cot ((π * (r : ℝ) + u) / (2 : ℝ) ^ m)|
                ≤ ((4 / 3 : ℝ) * ((1 / 4 : ℝ)) ^ (m - 2) * A2) * ((2 : ℝ) ^ m / ((98 / 100 : ℝ) * π)) :=
                  mul_le_mul hcm_le (hcot_tail m hm4) (abs_nonneg _) (by positivity)
              _ = (4 / 3 : ℝ) * (((1 / 4 : ℝ)) ^ (m - 2) * (2 : ℝ) ^ m) * A2 / ((98 / 100 : ℝ) * π) := by ring
              _ = (4 / 3 : ℝ) * ((1 / 2 : ℝ)) ^ (m - 4) * A2 / ((98 / 100 : ℝ) * π) := by rw [hpow_eq]
          exact (abs_le.mp habs).1
        have htail_tot : -(650 / 1000 : ℝ) * A2 ≤
            -((2 - 2 * ((1 / 2 : ℝ)) ^ (m - 4)) * A2 / ((98 / 100 : ℝ) * π)) +
            -((4 / 3 : ℝ) * ((1 / 2 : ℝ)) ^ (m - 4) * A2 / ((98 / 100 : ℝ) * π)) := by
          have hpow_nn : 0 ≤ ((1 / 2 : ℝ)) ^ (m - 4) := by positivity
          have hnum : (2 - 2 * ((1 / 2 : ℝ)) ^ (m - 4)) * A2 +
              (4 / 3 : ℝ) * ((1 / 2 : ℝ)) ^ (m - 4) * A2 ≤ 2 * A2 := by
            nlinarith only [hA2_pos, hpow_nn]
          have hdiv1 : ((2 - 2 * ((1 / 2 : ℝ)) ^ (m - 4)) * A2 +
              (4 / 3 : ℝ) * ((1 / 2 : ℝ)) ^ (m - 4) * A2) / ((98 / 100 : ℝ) * π) ≤
              2 * A2 / ((98 / 100 : ℝ) * π) :=
            div_le_div_of_nonneg_right hnum (by positivity)
          have hdiv2 : 2 * A2 / ((98 / 100 : ℝ) * π) ≤ (650 / 1000 : ℝ) * A2 := by
            rw [div_le_iff₀ (by positivity)]
            nlinarith only [hA2_pos, Real.pi_gt_d2]
          have hcomb : -((2 - 2 * ((1 / 2 : ℝ)) ^ (m - 4)) * A2 / ((98 / 100 : ℝ) * π)) +
              -((4 / 3 : ℝ) * ((1 / 2 : ℝ)) ^ (m - 4) * A2 / ((98 / 100 : ℝ) * π)) =
              -(((2 - 2 * ((1 / 2 : ℝ)) ^ (m - 4)) * A2 +
                (4 / 3 : ℝ) * ((1 / 2 : ℝ)) ^ (m - 4) * A2) / ((98 / 100 : ℝ) * π)) := by ring
          linarith only [hcomb, hdiv1, hdiv2]
        linarith only [hs1_bound, hs2_bound, hs3, hmid_bound, hlast_bound, htail_tot, hA2_pos]
  -- Finish: (1/2) * tan u * H ≥ (15/1000) * 4^{-k} * I
  have htan_gt : u0 < Real.tan u0 := lt_tan_of_mem_Ioo ⟨hu0_pos, by linarith only [hu0_le, Real.pi_gt_three]⟩
  have hA2_ge : (3 / 2 : ℝ) * inv2k ≤ A2 := by
    simp only [A2]; nlinarith only [hinv2k_pos, hinv2k_le]
  have h4k : inv2k * inv2k = ((4 : ℝ) ^ k)⁻¹ := by
    simp only [inv2k, ← mul_inv, ← mul_pow]; norm_num
  have hval : (15 / 1000 : ℝ) * ((4 : ℝ) ^ k)⁻¹ * I ≤
      (1 / 2) * (Real.tan u * cotSum (2 ^ m) k ((2 * π * (r : ℝ) + 2 * u) / ((2 ^ m : ℕ) : ℝ))) := by
    have hprod : Real.tan u * cotSum (2 ^ m) k ((2 * π * (r : ℝ) + 2 * u) / ((2 ^ m : ℕ) : ℝ)) =
        Real.tan u0 * (σ * (cotSum (2 ^ m) k ((2 * π * (r : ℝ) + 2 * u) / ((2 ^ m : ℕ) : ℝ)) / I)) * I := by
      rw [htan_u]; field_simp [hI_pos.ne']
    rw [hprod]
    have hstep1 : u0 * ((8 / 100 : ℝ) * A2) ≤
        Real.tan u0 * (σ * (cotSum (2 ^ m) k ((2 * π * (r : ℝ) + 2 * u) / ((2 ^ m : ℕ) : ℝ)) / I)) :=
      mul_le_mul (le_of_lt htan_gt) hH_ge (by positivity) (by linarith only [htan_gt, hu0_pos])
    have hstep2 : (30 / 1000 : ℝ) * ((4 : ℝ) ^ k)⁻¹ ≤ u0 * ((8 / 100 : ℝ) * A2) := by
      rw [hu0_eq, ← h4k]
      nlinarith only [hinv2k_pos, hA2_ge]
    nlinarith only [hI_pos, hstep1, hstep2]
  rw [hil]
  exact le_trans (EReal.coe_le_coe_iff.mpr hval) hpt

/-- Theorem III.3: for every `k ≥ 2` and `m ≥ 2`, `be(tgcd_{2^m}^(k)) > 0.015 · 4^{-k} > 0`. -/
theorem thm_III_3 (k m : ℕ) (hk : 2 ≤ k) (hm : 2 ≤ m) :
    (15 / 1000 : ℝ) * ((4 : ℝ) ^ k)⁻¹ < be (2 ^ m) (tgcd (2 ^ m) k) ∧
      (0 : ℝ) < 15 / 1000 * ((4 : ℝ) ^ k)⁻¹ := by
  have h2m_ge3 : 3 ≤ 2 ^ m := by
    have : 2 ^ 2 ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) hm
    omega
  set c : ℝ := (15 / 1000 : ℝ) * ((4 : ℝ) ^ k)⁻¹
  have hc_pos : 0 < c := by positivity
  have hc_lt1 : c < 1 := by
    have h1 : (1 : ℝ) ≤ (4 : ℝ) ^ k := one_le_pow₀ (by norm_num)
    have hinv : ((4 : ℝ) ^ k)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h1
    simp only [c]; linarith only [hinv]
  have hbe := be_gt_of_deltaR_ge (2 ^ m) k h2m_ge3 (by omega) hc_pos hc_lt1 (fun r => by
    by_cases hodd : r.1 % 2 = 1
    · by_cases hlt : r.1 < 2 ^ (m - 1)
      · exact thm_III_3_odd_sector hk hm hodd hlt
      · set r' := 2 ^ m - r.1
        have h2m_eq : 2 ^ m = 2 * 2 ^ (m - 1) := by
          have : m = (m - 1) + 1 := by omega
          conv_lhs => rw [this]
          rw [pow_succ]; ring
        have h2m1_even : 2 ^ (m - 1) % 2 = 0 := by
          have : 2 ∣ 2 ^ (m - 1) := dvd_pow_self 2 (by omega)
          exact Nat.mod_eq_zero_of_dvd this
        have hr_gt : 2 ^ (m - 1) < r.1 := by omega
        have hr'_odd : r' % 2 = 1 := by omega
        have hr'_lt : r' < 2 ^ (m - 1) := by have := r.2; omega
        have hcop' : Nat.Coprime r' (2 ^ m) := by
          refine Nat.Coprime.pow_right m ?_
          rw [Nat.coprime_comm]
          exact Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)
        have hsym := deltaR_symm (2 ^ m) k r' h2m_ge3 (by omega) (by omega) (by omega) hcop'
        have hr_eq : 2 ^ m - r' = r.1 := by have := r.2; omega
        rw [hr_eq] at hsym
        rw [hsym]
        exact thm_III_3_odd_sector hk hm hr'_odd hr'_lt
    · -- Even r: non-coprime, c = 2 divides gcd(r, 2^m)
      have h2dvd : 2 ∣ Nat.gcd r.1 (2 ^ m) :=
        Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero (by omega)) (dvd_pow_self 2 (by omega))
      have hgcd_pos : 0 < Nat.gcd r.1 (2 ^ m) := Nat.gcd_pos_of_pos_right r.1 (by positivity)
      have hmem : 2 ∈ (Nat.gcd r.1 (2 ^ m)).divisors.filter (fun d => 1 < d) := by
        simp only [Finset.mem_filter, Nat.mem_divisors]
        exact ⟨⟨h2dvd, hgcd_pos.ne'⟩, by omega⟩
      have hsum_ge : (2 : ℝ) * jordan k (2 ^ m / 2) ≤
          ∑ d ∈ (Nat.gcd r.1 (2 ^ m)).divisors.filter (fun d => 1 < d),
            (d : ℝ) * jordan k (2 ^ m / d) := by
        have hnonneg : ∀ d ∈ (Nat.gcd r.1 (2 ^ m)).divisors.filter (fun d => 1 < d),
            0 ≤ (d : ℝ) * jordan k (2 ^ m / d) := fun d hd => by
          simp only [Finset.mem_filter, Nat.mem_divisors] at hd
          have hd_dvd : d ∣ 2 ^ m := dvd_trans hd.1.1 (Nat.gcd_dvd_right _ _)
          have hq_pos : 0 < 2 ^ m / d := Nat.div_pos (Nat.le_of_dvd (by positivity) hd_dvd) (by omega)
          exact mul_nonneg (Nat.cast_nonneg d) (le_of_lt (jordan_pos hq_pos (by omega)))
        have h := Finset.single_le_sum hnonneg hmem
        simpa only [Nat.cast_ofNat] using h
      have hdiv2 : 2 ^ m / 2 = 2 ^ (m - 1) := by
        have : m = (m - 1) + 1 := by omega
        conv_lhs => rw [this]
        rw [pow_succ, Nat.mul_div_cancel _ (by omega)]
      rw [hdiv2] at hsum_ge
      have hval : c * il (2 ^ m) (tgcd (2 ^ m) k) ≤
          (1 / 2) * ∑ d ∈ (Nat.gcd r.1 (2 ^ m)).divisors.filter (fun d => 1 < d),
            (d : ℝ) * jordan k (2 ^ m / d) := by
        rw [il_two_pow m k (by omega) (by omega)]
        rw [jordan_two_pow_cast (by omega : 1 ≤ m - 1)] at hsum_ge
        have hinv2k : ((2 : ℝ) ^ k)⁻¹ ≤ 1 / 4 := by
          have h4 : (4 : ℕ) ≤ 2 ^ k := by
            have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) hk; omega
          have h4R : (4 : ℝ) ≤ (2 : ℝ) ^ k := by exact_mod_cast h4
          simpa using inv_anti₀ (by norm_num : (0 : ℝ) < 4) h4R
        have hpow_pos : 0 < (2 : ℝ) ^ (k * (m - 1)) := by positivity
        nlinarith only [hsum_ge, hc_lt1, hinv2k, hpow_pos]
      exact le_trans (EReal.coe_le_coe_iff.mpr hval) (deltaR_noncoprime_ge (2 ^ m) k r.1 h2m_ge3 (by omega)))
  have hstrict : c < c / (1 - c) := by
    rw [lt_div_iff₀ (by linarith only [hc_lt1])]; nlinarith only [hc_pos, hc_lt1]
  exact ⟨by linarith only [hbe, hstrict], hc_pos⟩

/-- Theorem III.3 with Theorem III.2: `lim sup_{n → ∞} be(tgcd_n^(k)) > 0` for every `k ≥ 1`. -/
theorem thm_III_3_limsup (k : ℕ) (hk : 1 ≤ k) :
    ∃ c : ℝ, 0 < c ∧ ∃ᶠ n in atTop, c < be n (tgcd n k) := by
  by_cases hk1 : k = 1
  · subst hk1
    obtain ⟨hfreq, hc_pos, _, _⟩ := thm_III_2_limsup
    refine ⟨cFour / 2, by positivity, ?_⟩
    have h := hfreq (cFour / 2) (by positivity)
    exact h.mono fun n hn => by linarith only [hn]
  · have hk2 : 2 ≤ k := by omega
    refine ⟨(15 / 1000 : ℝ) * ((4 : ℝ) ^ k)⁻¹, by positivity, ?_⟩
    rw [Filter.frequently_atTop]
    intro N
    refine ⟨2 ^ (N + 2), ?_, (thm_III_3 k (N + 2) hk2 (by omega)).1⟩
    have h1 : N + 2 < 2 ^ (N + 2) := Nat.lt_two_pow_self
    omega

/-! ## Section 2: Theorem III.4 (`n = 2p`, `k = 1`, `be(tgcd_{2p}) = 2π²/(9p⁴) + O(p^{-5})`) -/

private lemma properDivisors_two_mul_prime {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    (2 * p).properDivisors = {1, 2, p} := by
  ext d
  simp only [Nat.mem_properDivisors, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hd, hlt⟩
    rw [Nat.dvd_mul] at hd
    rcases hd with ⟨a, b, ha, hb, rfl⟩
    rw [Nat.dvd_prime Nat.prime_two] at ha
    rw [Nat.dvd_prime hp] at hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp_all
  · rintro (hd | hd | hd)
    · rw [hd]; exact ⟨one_dvd _, by omega⟩
    · rw [hd]; exact ⟨dvd_mul_right 2 p, by omega⟩
    · rw [hd]; exact ⟨dvd_mul_left p 2, by omega⟩

private lemma jordan_one_two_mul_prime {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    jordan 1 (2 * p) = (p : ℝ) - 1 := by
  have hcop : Nat.Coprime 2 p := (hp.coprime_iff_not_dvd.mpr (fun h => by
    have := Nat.le_of_dvd (by omega) h; omega)).symm
  rw [jordan_one_eq_totient, Nat.totient_mul hcop, Nat.totient_prime Nat.prime_two,
    Nat.totient_prime hp]
  norm_num
  rw [Nat.cast_sub (by omega : 1 ≤ p)]; push_cast; ring

private lemma il_two_mul_prime {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    il (2 * p) (tgcd (2 * p) 1) = ((p : ℝ) + 1) / 2 := by
  rw [il_tgcd (2 * p) 1 (by omega) le_rfl, jordan_one_two_mul_prime hp hp5]
  push_cast; ring

private def phi (θ : ℝ) : ℝ := Real.cot (θ / 2) + Real.cot θ

private lemma cotSum_two_mul_prime_odd {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) {r : ℕ}
    (hr : r % 2 = 1) (u : ℝ) :
    cotSum (2 * p) 1 ((2 * π * (r : ℝ) + 2 * u) / ((2 * p : ℕ) : ℝ)) =
      phi ((π * (r : ℝ) + u) / (p : ℝ)) - ((p : ℝ) - 1) * Real.tan (u / 2) := by
  have hp0 : (p : ℝ) ≠ 0 := by positivity
  unfold cotSum phi
  rw [properDivisors_two_mul_prime hp hp5]
  rw [Finset.sum_insert (by simp; omega), Finset.sum_pair (by omega)]
  have hj1 : jordan 1 1 = 1 := jordan_one_arg 1
  have hj2 : jordan 1 2 = 1 := by
    rw [jordan_one_eq_totient, Nat.totient_prime Nat.prime_two]; norm_num
  have hjp : jordan 1 p = (p : ℝ) - 1 := by
    rw [jordan_one_eq_totient, Nat.totient_prime hp, Nat.cast_sub (by omega : 1 ≤ p)]; push_cast; ring
  rw [hj1, hj2, hjp]
  push_cast
  have harg1 : 1 * ((2 * π * (r : ℝ) + 2 * u) / (2 * (p : ℝ))) / 2 =
      ((π * (r : ℝ) + u) / (p : ℝ)) / 2 := by field_simp [hp0]
  have harg2 : 2 * ((2 * π * (r : ℝ) + 2 * u) / (2 * (p : ℝ))) / 2 =
      (π * (r : ℝ) + u) / (p : ℝ) := by field_simp [hp0]
  have hargp : (p : ℝ) * ((2 * π * (r : ℝ) + 2 * u) / (2 * (p : ℝ))) / 2 =
      (π / 2 + u / 2) + ((r / 2 : ℕ) : ℝ) * π := by
    have hq : r = 2 * (r / 2) + 1 := by omega
    conv_lhs => rw [hq]
    push_cast; field_simp [hp0]; ring
  rw [harg1, harg2, hargp, cot_add_nat_mul_pi, cot_pi_div_two_add]
  ring

private lemma phi_two_pi_div_three : phi (2 * π / 3) = 0 := by
  unfold phi
  rw [show 2 * π / 3 / 2 = π / 3 by ring,
    show 2 * π / 3 = π - π / 3 by ring, cot_pi_sub]
  ring

private lemma phi_strictAntiOn : StrictAntiOn phi (Set.Ioo 0 π) := by
  intro a ha b hb hab
  unfold phi
  have h1 := strictAntiOn_cot_Ioo ⟨by linarith only [ha.1], by linarith only [ha.2, Real.pi_pos]⟩
    ⟨by linarith only [hb.1], by linarith only [hb.2, Real.pi_pos]⟩ (by linarith only [hab] : a / 2 < b / 2)
  have h2 := strictAntiOn_cot_Ioo ha hb hab
  linarith only [h1, h2]

private lemma phi_hasDerivAt {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 π) :
    HasDerivAt phi (-(1 / (2 * Real.sin (θ / 2) ^ 2) + 1 / Real.sin θ ^ 2)) θ := by
  have hcot_d : ∀ y : ℝ, Real.sin y ≠ 0 → HasDerivAt Real.cot (-(1 / Real.sin y ^ 2)) y := by
    intro y hy
    have hcr : Real.cot = fun z => Real.cos z / Real.sin z := by ext z; exact Real.cot_eq_cos_div_sin z
    rw [hcr]
    refine ((Real.hasDerivAt_cos y).div (Real.hasDerivAt_sin y) hy).congr_deriv ?_
    have hsc := Real.sin_sq_add_cos_sq y
    field_simp [hy]; linarith only [hsc]
  have hs1 : Real.sin (θ / 2) ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi (by linarith only [hθ.1]) (by linarith only [hθ.2, Real.pi_pos])).ne'
  have hs2 : Real.sin θ ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2).ne'
  have hd1 : HasDerivAt (fun x : ℝ => Real.cot (x / 2)) (-(1 / (2 * Real.sin (θ / 2) ^ 2))) θ := by
    have hl : HasDerivAt (fun x : ℝ => x / 2) (1 / 2) θ := by
      simpa using (hasDerivAt_id' θ).div_const 2
    have hc : HasDerivAt (Real.cot ∘ fun x : ℝ => x / 2)
        (-(1 / Real.sin (θ / 2) ^ 2) * (1 / 2)) θ := HasDerivAt.comp θ (hcot_d _ hs1) hl
    exact hc.congr_deriv (by ring)
  have hd2 := hcot_d θ hs2
  exact (hd1.add hd2).congr_deriv (by ring)

private lemma phi_deriv_hasDerivAt {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 π) :
    HasDerivAt (fun x : ℝ => -(1 / (2 * Real.sin (x / 2) ^ 2) + 1 / Real.sin x ^ 2))
      (Real.cos (θ / 2) / (2 * Real.sin (θ / 2) ^ 3) + 2 * Real.cos θ / Real.sin θ ^ 3) θ := by
  have hs1 : Real.sin (θ / 2) ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi (by linarith only [hθ.1]) (by linarith only [hθ.2, Real.pi_pos])).ne'
  have hs2 : Real.sin θ ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2).ne'
  have h1 : HasDerivAt (fun x : ℝ => 1 / (2 * Real.sin (x / 2) ^ 2))
      (-(Real.cos (θ / 2) / (2 * Real.sin (θ / 2) ^ 3))) θ := by
    have hsin : HasDerivAt (fun x : ℝ => Real.sin (x / 2)) (Real.cos (θ / 2) * (1 / 2)) θ := by
      have hl : HasDerivAt (fun x : ℝ => x / 2) (1 / 2) θ := by
        simpa using (hasDerivAt_id' θ).div_const 2
      exact HasDerivAt.comp θ (Real.hasDerivAt_sin (θ / 2)) hl
    have hden : HasDerivAt (fun x : ℝ => 2 * Real.sin (x / 2) ^ 2)
        (2 * (2 * Real.sin (θ / 2) ^ 1 * (Real.cos (θ / 2) * (1 / 2)))) θ :=
      (hsin.pow 2).const_mul 2
    have hinv := (hasDerivAt_const θ (1 : ℝ)).div hden (by positivity : 2 * Real.sin (θ / 2) ^ 2 ≠ 0)
    exact hinv.congr_deriv (by field_simp [hs1]; ring)
  have h2 : HasDerivAt (fun x : ℝ => 1 / Real.sin x ^ 2)
      (-(2 * Real.cos θ / Real.sin θ ^ 3)) θ := by
    have hden : HasDerivAt (fun x : ℝ => Real.sin x ^ 2) (2 * Real.sin θ ^ 1 * Real.cos θ) θ :=
      (Real.hasDerivAt_sin θ).pow 2
    have hinv := (hasDerivAt_const θ (1 : ℝ)).div hden (by positivity : Real.sin θ ^ 2 ≠ 0)
    exact hinv.congr_deriv (by field_simp [hs2]; ring)
  exact (h1.add h2).neg.congr_deriv (by ring)

private lemma sin_ge_half_on_nbhd {θ : ℝ} (hθ : θ ∈ Set.Icc (2 * π / 3 - 1 / 2) (2 * π / 3 + 1 / 2)) :
    (1 / 2 : ℝ) ≤ Real.sin (θ / 2) ∧ (1 / 2 : ℝ) ≤ Real.sin θ ∧ θ ∈ Set.Ioo 0 π := by
  have hIoo : θ ∈ Set.Ioo 0 π :=
    ⟨by linarith only [hθ.1, Real.pi_gt_three], by linarith only [hθ.2, Real.pi_gt_three]⟩
  have hs1 : (1 / 2 : ℝ) ≤ Real.sin (θ / 2) := by
    rw [← Real.sin_pi_div_six]
    exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith only [Real.pi_pos])
      (by linarith only [hθ.2, Real.pi_gt_three]) (by linarith only [hθ.1, Real.pi_gt_three])
  have hs2 : (1 / 2 : ℝ) ≤ Real.sin θ := by
    rw [← Real.sin_pi_sub θ, ← Real.sin_pi_div_six]
    by_cases hpi2 : π / 2 ≤ θ
    · exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith only [Real.pi_pos])
        (by linarith only [hpi2]) (by linarith only [hθ.2, Real.pi_gt_three])
    · push Not at hpi2
      rw [Real.sin_pi_sub]
      exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith only [Real.pi_pos])
        (le_of_lt hpi2) (by linarith only [hθ.1, Real.pi_gt_three])
  exact ⟨hs1, hs2, hIoo⟩

private lemma phi_lipschitz {θ₁ θ₂ : ℝ}
    (h1 : θ₁ ∈ Set.Icc (2 * π / 3 - 1 / 2) (2 * π / 3 + 1 / 2))
    (h2 : θ₂ ∈ Set.Icc (2 * π / 3 - 1 / 2) (2 * π / 3 + 1 / 2)) :
    |phi θ₁ - phi θ₂| ≤ 6 * |θ₁ - θ₂| := by
  let g : ℝ → ℝ := fun θ => -(1 / (2 * Real.sin (θ / 2) ^ 2) + 1 / Real.sin θ ^ 2)
  have hderiv : ∀ θ ∈ Set.Icc (2 * π / 3 - 1 / 2) (2 * π / 3 + 1 / 2),
      HasDerivWithinAt phi (g θ) (Set.Icc (2 * π / 3 - 1 / 2) (2 * π / 3 + 1 / 2)) θ :=
    fun θ hθ => (phi_hasDerivAt (sin_ge_half_on_nbhd hθ).2.2).hasDerivWithinAt
  have hbd : ∀ θ ∈ Set.Icc (2 * π / 3 - 1 / 2) (2 * π / 3 + 1 / 2), ‖g θ‖ ≤ 6 := by
    intro θ hθ
    obtain ⟨hs1, hs2, _⟩ := sin_ge_half_on_nbhd hθ
    simp only [g, Real.norm_eq_abs, abs_neg]
    have hsq1 : (1 / 4 : ℝ) ≤ Real.sin (θ / 2) ^ 2 := by nlinarith only [hs1]
    have hsq2 : (1 / 4 : ℝ) ≤ Real.sin θ ^ 2 := by nlinarith only [hs2]
    have hinv1 : 1 / (2 * Real.sin (θ / 2) ^ 2) ≤ 2 := by
      rw [div_le_iff₀ (by positivity)]; linarith only [hsq1]
    have hinv2 : 1 / Real.sin θ ^ 2 ≤ 4 := by
      rw [div_le_iff₀ (by positivity)]; linarith only [hsq2]
    rw [abs_of_nonneg (by positivity)]
    linarith only [hinv1, hinv2]
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hbd (convex_Icc _ _) h2 h1
  simpa only [Real.norm_eq_abs] using h

private lemma phi_taylor {h : ℝ} (hh : |h| ≤ 1 / 2) :
    |phi (2 * π / 3 + h) + 2 * h| ≤ 20 * h ^ 2 := by
  let g : ℝ → ℝ := fun x => -(1 / (2 * Real.sin (x / 2) ^ 2) + 1 / Real.sin x ^ 2)
  let g' : ℝ → ℝ := fun x => Real.cos (x / 2) / (2 * Real.sin (x / 2) ^ 3) + 2 * Real.cos x / Real.sin x ^ 3
  have hg0 : g (2 * π / 3) = -2 := by
    have hs1 : Real.sin (2 * π / 3 / 2) = Real.sqrt 3 / 2 := by
      rw [show 2 * π / 3 / 2 = π / 3 by ring, Real.sin_pi_div_three]
    have hs2 : Real.sin (2 * π / 3) = Real.sqrt 3 / 2 := by
      rw [show 2 * π / 3 = π - π / 3 by ring, Real.sin_pi_sub, Real.sin_pi_div_three]
    simp only [g, hs1, hs2, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    norm_num
  have hg_lip : ∀ θ ∈ Set.Icc (2 * π / 3 - 1 / 2) (2 * π / 3 + 1 / 2),
      |g θ + 2| ≤ 20 * |θ - 2 * π / 3| := by
    intro θ hθ
    have hderiv : ∀ x ∈ Set.Icc (2 * π / 3 - 1 / 2) (2 * π / 3 + 1 / 2),
        HasDerivWithinAt g (g' x) (Set.Icc (2 * π / 3 - 1 / 2) (2 * π / 3 + 1 / 2)) x :=
      fun x hx => (phi_deriv_hasDerivAt (sin_ge_half_on_nbhd hx).2.2).hasDerivWithinAt
    have hbd : ∀ x ∈ Set.Icc (2 * π / 3 - 1 / 2) (2 * π / 3 + 1 / 2), ‖g' x‖ ≤ 20 := by
      intro x hx
      obtain ⟨hs1, hs2, _⟩ := sin_ge_half_on_nbhd hx
      simp only [g', Real.norm_eq_abs]
      have hs1p : 0 < Real.sin (x / 2) := by linarith only [hs1]
      have hs2p : 0 < Real.sin x := by linarith only [hs2]
      have hsq1 : (1 / 4 : ℝ) ≤ Real.sin (x / 2) ^ 2 := by nlinarith only [hs1]
      have hsq2 : (1 / 4 : ℝ) ≤ Real.sin x ^ 2 := by nlinarith only [hs2]
      have hcb1 : (1 / 8 : ℝ) ≤ Real.sin (x / 2) ^ 3 := by nlinarith only [hs1, hsq1]
      have hcb2 : (1 / 8 : ℝ) ≤ Real.sin x ^ 3 := by nlinarith only [hs2, hsq2]
      have hc1 : |Real.cos (x / 2)| ≤ 1 := Real.abs_cos_le_one (x / 2)
      have hc2 : |Real.cos x| ≤ 1 := Real.abs_cos_le_one x
      have ht1 : |Real.cos (x / 2) / (2 * Real.sin (x / 2) ^ 3)| ≤ 4 := by
        rw [abs_div, abs_of_pos (a := 2 * Real.sin (x / 2) ^ 3) (by positivity), div_le_iff₀ (by positivity)]
        nlinarith only [hc1, hcb1]
      have ht2 : |2 * Real.cos x / Real.sin x ^ 3| ≤ 16 := by
        rw [abs_div, abs_mul, abs_of_pos (a := (2 : ℝ)) (by norm_num),
          abs_of_pos (a := Real.sin x ^ 3) (by positivity), div_le_iff₀ (by positivity)]
        nlinarith only [hc2, hcb2]
      exact le_trans (abs_add_le _ _) (by linarith only [ht1, ht2])
    have h0mem : 2 * π / 3 ∈ Set.Icc (2 * π / 3 - 1 / 2) (2 * π / 3 + 1 / 2) :=
      ⟨by linarith, by linarith⟩
    have hm := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hbd (convex_Icc _ _) h0mem hθ
    rw [hg0, sub_neg_eq_add] at hm
    simpa only [Real.norm_eq_abs] using hm
  let ψ : ℝ → ℝ := fun t => phi (2 * π / 3 + t) + 2 * t
  let ψ' : ℝ → ℝ := fun t => g (2 * π / 3 + t) + 2
  have hψ0 : ψ 0 = 0 := by simp only [ψ, add_zero, mul_zero, phi_two_pi_div_three]
  have hderivψ : ∀ t ∈ Set.Icc (-|h|) |h|, HasDerivWithinAt ψ (ψ' t) (Set.Icc (-|h|) |h|) t := by
    intro t ht
    have ht_nbhd : 2 * π / 3 + t ∈ Set.Icc (2 * π / 3 - 1 / 2) (2 * π / 3 + 1 / 2) :=
      ⟨by linarith only [ht.1, hh], by linarith only [ht.2, hh]⟩
    obtain ⟨_, _, hIoo⟩ := sin_ge_half_on_nbhd ht_nbhd
    have hl : HasDerivAt (fun x : ℝ => 2 * π / 3 + x) 1 t := by
      simpa using (hasDerivAt_id' t).const_add (2 * π / 3)
    have hc : HasDerivAt (phi ∘ fun x : ℝ => 2 * π / 3 + x) (g (2 * π / 3 + t) * 1) t :=
      HasDerivAt.comp t (phi_hasDerivAt hIoo) hl
    have h2t : HasDerivAt (fun x : ℝ => 2 * x) 2 t := by
      simpa using (hasDerivAt_id' t).const_mul (2 : ℝ)
    exact ((hc.add h2t).congr_deriv (by simp only [ψ']; ring)).hasDerivWithinAt
  have hbdψ : ∀ t ∈ Set.Icc (-|h|) |h|, ‖ψ' t‖ ≤ 20 * |h| := by
    intro t ht
    have ht_nbhd : 2 * π / 3 + t ∈ Set.Icc (2 * π / 3 - 1 / 2) (2 * π / 3 + 1 / 2) :=
      ⟨by linarith only [ht.1, hh], by linarith only [ht.2, hh]⟩
    simp only [ψ', Real.norm_eq_abs]
    have h1 := hg_lip (2 * π / 3 + t) ht_nbhd
    rw [add_sub_cancel_left] at h1
    have htabs : |t| ≤ |h| := abs_le.mpr ht
    nlinarith only [h1, htabs]
  have hm := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hderivψ hbdψ (convex_Icc _ _)
    ⟨neg_nonpos.mpr (abs_nonneg h), abs_nonneg h⟩ ⟨neg_abs_le h, le_abs_self h⟩
  rw [hψ0, sub_zero, sub_zero] at hm
  simp only [Real.norm_eq_abs, ψ] at hm
  have hsq : |h| * |h| = h ^ 2 := by rw [← abs_mul, abs_mul_self, sq]
  linarith only [hm, hsq]

private lemma tan_sub_self_abs_le {x : ℝ} (hx : |x| ≤ 1 / 2) : |Real.tan x - x| ≤ |x| ^ 3 := by
  have hnonneg : ∀ t : ℝ, 0 ≤ t → t ≤ 1 / 2 → |Real.tan t - t| ≤ t ^ 3 := by
    intro t ht0 ht1
    rcases eq_or_lt_of_le ht0 with rfl | htpos
    · simp
    · have hlt := lt_tan_of_mem_Ioo ⟨htpos, by linarith only [ht1, Real.pi_gt_three]⟩
      have hle := tan_le_div_of_mem_Ioo ⟨htpos, by linarith only [ht1]⟩
      rw [abs_of_nonneg (by linarith only [hlt])]
      have hdiff : t / (1 - t ^ 2 / 2) - t ≤ t ^ 3 := by
        have hden : (0 : ℝ) < 1 - t ^ 2 / 2 := by nlinarith only [htpos, ht1]
        rw [sub_le_iff_le_add, div_le_iff₀ hden]
        have h1 : t ^ 2 ≤ 1 := by nlinarith only [htpos, ht1]
        have h2 : (t + t ^ 3) * (1 - t ^ 2 / 2) - t = t ^ 3 * (1 - t ^ 2) / 2 := by ring
        have h3 : 0 ≤ t ^ 3 := pow_nonneg (le_of_lt htpos) 3
        nlinarith only [h1, h2, h3]
      linarith only [hle, hdiff]
  by_cases h0 : 0 ≤ x
  · rw [abs_of_nonneg h0] at hx ⊢
    exact hnonneg x h0 hx
  · push Not at h0
    have hx' : 0 ≤ -x := by linarith only [h0]
    have h1 := hnonneg (-x) hx' (by rwa [← abs_of_neg h0])
    rw [Real.tan_neg, show -Real.tan x - -x = -(Real.tan x - x) by ring, abs_neg] at h1
    rwa [abs_of_neg h0]

/-- Helper: properties of the minimizing sector index `rp(p) = (2p ± 1)/3` for prime `p ≥ 1000`. -/
private def rpIdx (p : ℕ) : ℕ := if p % 3 = 1 then (2 * p + 1) / 3 else (2 * p - 1) / 3

private def rpSign (p : ℕ) : ℝ := if p % 3 = 1 then 1 else -1

private lemma rpIdx_props {p : ℕ} (hp : p.Prime) (hp1000 : 1000 ≤ p) :
    rpIdx p % 2 = 1 ∧ 1 < rpIdx p ∧ rpIdx p < p ∧ Nat.Coprime (rpIdx p) (2 * p) ∧
      π * (rpIdx p : ℝ) / (p : ℝ) = 2 * π / 3 + rpSign p * π / (3 * (p : ℝ)) ∧
      rpSign p * rpSign p = 1 ∧ |rpSign p| = 1 := by
  have hp_pos : (0 : ℝ) < p := by positivity
  have hp_mod2 : p % 2 = 1 := by
    have h2 : ¬ 2 ∣ p := fun h => by
      have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h; omega
    omega
  have hp_mod3 : p % 3 = 1 ∨ p % 3 = 2 := by
    have h3 : ¬ 3 ∣ p := fun h => by
      have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp h; omega
    omega
  have h3rp : 3 * rpIdx p = if p % 3 = 1 then 2 * p + 1 else 2 * p - 1 := by
    unfold rpIdx
    rcases hp_mod3 with h1 | h2
    · simp only [h1, ite_true]; omega
    · simp only [show ¬ (p % 3 = 1) by omega, ite_false]; omega
  have hrp_odd : rpIdx p % 2 = 1 := by
    rcases hp_mod3 with h1 | h2
    · simp only [h1, ite_true] at h3rp; omega
    · simp only [show ¬ (p % 3 = 1) by omega, ite_false] at h3rp; omega
  have hrp_gt1 : 1 < rpIdx p := by
    rcases hp_mod3 with h1 | h2
    · simp only [h1, ite_true] at h3rp; omega
    · simp only [show ¬ (p % 3 = 1) by omega, ite_false] at h3rp; omega
  have hrp_ltp : rpIdx p < p := by
    rcases hp_mod3 with h1 | h2
    · simp only [h1, ite_true] at h3rp; omega
    · simp only [show ¬ (p % 3 = 1) by omega, ite_false] at h3rp; omega
  have hcop : Nat.Coprime (rpIdx p) (2 * p) := by
    refine Nat.Coprime.mul_right ?_ ?_
    · rw [Nat.coprime_comm]; exact Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)
    · rw [Nat.coprime_comm]
      exact hp.coprime_iff_not_dvd.mpr (fun h => by have := Nat.le_of_dvd (by omega) h; omega)
  have hangle : π * (rpIdx p : ℝ) / (p : ℝ) = 2 * π / 3 + rpSign p * π / (3 * (p : ℝ)) := by
    have h3rpR : 3 * (rpIdx p : ℝ) = 2 * (p : ℝ) + rpSign p := by
      rcases hp_mod3 with h1 | h2
      · simp only [rpSign, h1, ite_true] at h3rp ⊢
        exact_mod_cast h3rp
      · simp only [rpSign, show ¬ (p % 3 = 1) by omega, ite_false] at h3rp ⊢
        have : 3 * rpIdx p + 1 = 2 * p := by omega
        have hcast : ((3 * rpIdx p + 1 : ℕ) : ℝ) = ((2 * p : ℕ) : ℝ) := by exact_mod_cast this
        push_cast at hcast; linarith only [hcast]
    field_simp [hp_pos.ne']; linarith only [h3rpR]
  have hsq : rpSign p * rpSign p = 1 := by unfold rpSign; split_ifs <;> norm_num
  have habs : |rpSign p| = 1 := by unfold rpSign; split_ifs <;> norm_num
  exact ⟨hrp_odd, hrp_gt1, hrp_ltp, hcop, hangle, hsq, habs⟩

/-- Step 1 of Theorem III.4: endpoint signs and asymptotic evaluation of `δ_{r_p}`. -/
private lemma deltaR_rp_asymptotic {p : ℕ} (hp : p.Prime) (hp1000 : 1000 ≤ p) :
    0 < cotSum (2 * p) 1 ((2 * π * (rpIdx p : ℕ) - π) / ((2 * p : ℕ) : ℝ)) ∧
    cotSum (2 * p) 1 ((2 * π * (rpIdx p : ℕ) + π) / ((2 * p : ℕ) : ℝ)) < 0 ∧
    |(deltaR (2 * p) 1 (rpIdx p)).toReal - π ^ 2 / (9 * (p : ℝ) ^ 3)| ≤ 600 / (p : ℝ) ^ 4 := by
  have hpR : (1000 : ℝ) ≤ p := by exact_mod_cast hp1000
  have hp_pos : (0 : ℝ) < p := by positivity
  have hp2 : (1000000 : ℝ) ≤ (p : ℝ) ^ 2 := by nlinarith only [hpR]
  have hp3 : (1000000000 : ℝ) ≤ (p : ℝ) ^ 3 := by nlinarith only [hpR, hp2]
  have hpi2 : π ^ 2 ≤ 10 := by nlinarith only [Real.pi_lt_d2, Real.pi_pos]
  have hpi3 : π ^ 3 ≤ 32 := by nlinarith only [hpi2, Real.pi_lt_d2, Real.pi_pos]
  obtain ⟨hrp_odd, hrp_gt1, hrp_ltp, hcop_rp, hrp_angle, hσ_sq, hσ_abs⟩ := rpIdx_props hp hp1000
  set rp := rpIdx p
  set σ := rpSign p
  set Hrp : ℝ → ℝ := fun u => cotSum (2 * p) 1 ((2 * π * (rp : ℝ) + 2 * u) / ((2 * p : ℕ) : ℝ))
  have hHrp_eq : ∀ u : ℝ, Hrp u = phi (2 * π / 3 + σ * π / (3 * (p : ℝ)) + u / (p : ℝ)) -
      ((p : ℝ) - 1) * Real.tan (u / 2) := by
    intro u
    simp only [Hrp]
    rw [cotSum_two_mul_prime_odd hp (by omega) hrp_odd u, add_div, hrp_angle]
  have hHrp_anti : StrictAntiOn Hrp (Set.Icc (-(π / 2)) (π / 2)) :=
    cotSum_sector_strictAntiOn (2 * p) 1 rp (by omega) le_rfl hcop_rp
  set H0 : ℝ := phi (2 * π / 3 + σ * π / (3 * (p : ℝ)))
  have hε_abs : |σ * π / (3 * (p : ℝ))| ≤ 1 / 4 := by
    rw [abs_div, abs_mul, hσ_abs, one_mul, abs_of_pos Real.pi_pos, abs_of_pos (by positivity)]
    rw [div_le_iff₀ (by positivity)]; nlinarith only [hpR, Real.pi_lt_four]
  have hH0_tay : |H0 + 2 * (σ * π / (3 * (p : ℝ)))| ≤ 25 / (p : ℝ) ^ 2 := by
    have ht := phi_taylor (le_trans hε_abs (by norm_num))
    have hsq : (σ * π / (3 * (p : ℝ))) ^ 2 = π ^ 2 / (9 * (p : ℝ) ^ 2) := by
      have : (σ * π / (3 * (p : ℝ))) ^ 2 = (σ * σ) * π ^ 2 / (9 * (p : ℝ) ^ 2) := by ring
      rw [this, hσ_sq, one_mul]
    rw [hsq] at ht
    have h20 : 20 * (π ^ 2 / (9 * (p : ℝ) ^ 2)) ≤ 25 / (p : ℝ) ^ 2 := by
      rw [show 20 * (π ^ 2 / (9 * (p : ℝ) ^ 2)) = (20 * π ^ 2 / 9) / (p : ℝ) ^ 2 by ring]
      exact div_le_div_of_nonneg_right (by linarith only [hpi2]) (by positivity)
    exact le_trans ht h20
  have hH0_abs : |H0| ≤ 3 / (p : ℝ) := by
    have h2 : |2 * (σ * π / (3 * (p : ℝ)))| = 2 * π / (3 * (p : ℝ)) := by
      rw [abs_mul, abs_div, abs_mul, hσ_abs, one_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
        abs_of_pos Real.pi_pos, abs_of_pos (by positivity)]; ring
    have h3 : |H0| ≤ 2 * π / (3 * (p : ℝ)) + 25 / (p : ℝ) ^ 2 := by
      have htri := abs_sub_abs_le_abs_sub H0 (-(2 * (σ * π / (3 * (p : ℝ)))))
      rw [sub_neg_eq_add, abs_neg, h2] at htri
      linarith only [htri, hH0_tay]
    have h4 : 2 * π / (3 * (p : ℝ)) + 25 / (p : ℝ) ^ 2 ≤ 3 / (p : ℝ) := by
      rw [show 2 * π / (3 * (p : ℝ)) + 25 / (p : ℝ) ^ 2 = (2 * π / 3 + 25 / (p : ℝ)) / (p : ℝ) by
        field_simp [hp_pos.ne']]
      refine div_le_div_of_nonneg_right ?_ (le_of_lt hp_pos)
      have h25 : 25 / (p : ℝ) ≤ 1 / 4 := by rw [div_le_iff₀ hp_pos]; linarith only [hpR]
      linarith only [Real.pi_lt_d2, h25]
    exact le_trans h3 h4
  set U : ℝ := 3 * π / (p : ℝ) ^ 2
  have hU_pos : 0 < U := by positivity
  have hU_le : U ≤ 1 / 100 := by
    simp only [U]; rw [div_le_iff₀ (by positivity)]; nlinarith only [hp2, Real.pi_lt_d2]
  have hHrp_approx : ∀ u : ℝ, |u| ≤ U →
      |Hrp u - (H0 - ((p : ℝ) - 1) / 2 * u)| ≤ 70 / (p : ℝ) ^ 3 := by
    intro u hu
    rw [hHrp_eq u]
    have h1 : 2 * π / 3 + σ * π / (3 * (p : ℝ)) ∈ Set.Icc (2 * π / 3 - 1 / 2) (2 * π / 3 + 1 / 2) := by
      have := abs_le.mp hε_abs; exact ⟨by linarith only [this.1], by linarith only [this.2]⟩
    have hu_div_p : |u / (p : ℝ)| ≤ 3 * π / (p : ℝ) ^ 3 := by
      rw [abs_div, abs_of_pos hp_pos]
      calc |u| / (p : ℝ) ≤ U / (p : ℝ) := div_le_div_of_nonneg_right hu (le_of_lt hp_pos)
        _ = 3 * π / (p : ℝ) ^ 3 := by simp only [U]; ring
    have h2 : 2 * π / 3 + σ * π / (3 * (p : ℝ)) + u / (p : ℝ) ∈
        Set.Icc (2 * π / 3 - 1 / 2) (2 * π / 3 + 1 / 2) := by
      have hu' : |u / (p : ℝ)| ≤ 1 / 4 := by
        refine le_trans hu_div_p ?_
        rw [div_le_iff₀ (by positivity)]; nlinarith only [hp3, Real.pi_lt_four]
      have ha1 := abs_le.mp hε_abs; have ha2 := abs_le.mp hu'
      exact ⟨by linarith only [ha1.1, ha2.1], by linarith only [ha1.2, ha2.2]⟩
    have hphi_diff : |phi (2 * π / 3 + σ * π / (3 * (p : ℝ)) + u / (p : ℝ)) - H0| ≤
        60 / (p : ℝ) ^ 3 := by
      have hl := phi_lipschitz h2 h1
      rw [add_sub_cancel_left] at hl
      have h6 : 6 * (3 * π / (p : ℝ) ^ 3) ≤ 60 / (p : ℝ) ^ 3 := by
        rw [show 6 * (3 * π / (p : ℝ) ^ 3) = (18 * π) / (p : ℝ) ^ 3 by ring]
        exact div_le_div_of_nonneg_right (by linarith only [Real.pi_lt_d2]) (by positivity)
      exact le_trans hl (le_trans (mul_le_mul_of_nonneg_left hu_div_p (by norm_num)) h6)
    have htan_diff : |((p : ℝ) - 1) * Real.tan (u / 2) - ((p : ℝ) - 1) / 2 * u| ≤
        10 / (p : ℝ) ^ 3 := by
      have heq : ((p : ℝ) - 1) * Real.tan (u / 2) - ((p : ℝ) - 1) / 2 * u =
          ((p : ℝ) - 1) * (Real.tan (u / 2) - u / 2) := by ring
      rw [heq, abs_mul, abs_of_pos (by linarith only [hpR])]
      have hu2 : |u / 2| ≤ 1 / 2 := by
        rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        linarith only [hu, hU_le]
      have ht := tan_sub_self_abs_le hu2
      have hcube : |u / 2| ^ 3 ≤ (3 * π / (2 * (p : ℝ) ^ 2)) ^ 3 := by
        refine pow_le_pow_left₀ (abs_nonneg _) ?_ 3
        rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        have hhalf : 3 * π / (2 * (p : ℝ) ^ 2) = U / 2 := by simp only [U]; ring
        linarith only [hu, hhalf]
      have hbd : ((p : ℝ) - 1) * (3 * π / (2 * (p : ℝ) ^ 2)) ^ 3 ≤ 10 / (p : ℝ) ^ 3 := by
        have h1 : (3 * π / (2 * (p : ℝ) ^ 2)) ^ 3 = (27 * π ^ 3 / 8) / (p : ℝ) ^ 6 := by ring
        rw [h1]
        have h2 : 27 * π ^ 3 / 8 ≤ 110 := by linarith only [hpi3]
        have h3 : ((p : ℝ) - 1) * ((27 * π ^ 3 / 8) / (p : ℝ) ^ 6) ≤ (p : ℝ) * (110 / (p : ℝ) ^ 6) :=
          mul_le_mul (by linarith) (div_le_div_of_nonneg_right h2 (by positivity))
            (by positivity) (le_of_lt hp_pos)
        have h4 : (p : ℝ) * (110 / (p : ℝ) ^ 6) ≤ 10 / (p : ℝ) ^ 3 := by
          rw [show (p : ℝ) * (110 / (p : ℝ) ^ 6) = 110 / (p : ℝ) ^ 5 by field_simp [hp_pos.ne']]
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          have : (p : ℝ) ^ 5 = (p : ℝ) ^ 3 * (p : ℝ) ^ 2 := by ring
          nlinarith only [this, hp2, show (0 : ℝ) < (p : ℝ) ^ 3 by positivity]
        exact le_trans h3 h4
      exact le_trans (mul_le_mul_of_nonneg_left (le_trans ht hcube) (by linarith only [hpR])) hbd
    have htri : phi (2 * π / 3 + σ * π / (3 * (p : ℝ)) + u / (p : ℝ)) - ((p : ℝ) - 1) * Real.tan (u / 2) -
        (H0 - ((p : ℝ) - 1) / 2 * u) =
        (phi (2 * π / 3 + σ * π / (3 * (p : ℝ)) + u / (p : ℝ)) - H0) +
        (-(((p : ℝ) - 1) * Real.tan (u / 2) - ((p : ℝ) - 1) / 2 * u)) := by ring
    rw [htri]
    have hadd := abs_add_le (phi (2 * π / 3 + σ * π / (3 * (p : ℝ)) + u / (p : ℝ)) - H0)
      (-(((p : ℝ) - 1) * Real.tan (u / 2) - ((p : ℝ) - 1) / 2 * u))
    rw [abs_neg] at hadd
    have hsum70 : 60 / (p : ℝ) ^ 3 + 10 / (p : ℝ) ^ 3 = 70 / (p : ℝ) ^ 3 := by ring
    linarith only [hadd, hphi_diff, htan_diff, hsum70]
  have hmain_gap : (2 * π / (3 * (p : ℝ))) + 25 / (p : ℝ) ^ 2 + 70 / (p : ℝ) ^ 3 <
      ((p : ℝ) - 1) / 2 * U := by
    simp only [U]
    rw [show ((p : ℝ) - 1) / 2 * (3 * π / (p : ℝ) ^ 2) =
      (3 * π / 2) / (p : ℝ) - (3 * π / 2) / (p : ℝ) ^ 2 by field_simp [hp_pos.ne']]
    have h70 : 70 / (p : ℝ) ^ 3 ≤ 1 / (p : ℝ) ^ 2 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have : (p : ℝ) ^ 3 = (p : ℝ) ^ 2 * (p : ℝ) := by ring
      nlinarith only [this, hpR, show (0 : ℝ) < (p : ℝ) ^ 2 by positivity]
    have h3pi : (3 * π / 2) / (p : ℝ) ^ 2 ≤ 6 / (p : ℝ) ^ 2 :=
      div_le_div_of_nonneg_right (by linarith only [Real.pi_lt_four]) (by positivity)
    have h2 : 35 / (p : ℝ) ^ 2 < (5 * π / 6) / (p : ℝ) := by
      rw [div_lt_div_iff₀ (by positivity) hp_pos]
      nlinarith only [hpR, Real.pi_gt_three, show (0 : ℝ) < (p : ℝ) by positivity]
    have hsub : (3 * π / 2) / (p : ℝ) - 2 * π / (3 * (p : ℝ)) = (5 * π / 6) / (p : ℝ) := by ring
    have hsum35 : 25 / (p : ℝ) ^ 2 + 1 / (p : ℝ) ^ 2 + 6 / (p : ℝ) ^ 2 ≤ 35 / (p : ℝ) ^ 2 := by
      rw [show 25 / (p : ℝ) ^ 2 + 1 / (p : ℝ) ^ 2 + 6 / (p : ℝ) ^ 2 = 32 / (p : ℝ) ^ 2 by ring]
      exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
    linarith only [h70, h3pi, h2, hsub, hsum35]
  have hσ_bd : -(2 * π / (3 * (p : ℝ))) ≤ -(2 * (σ * π / (3 * (p : ℝ)))) ∧
      -(2 * (σ * π / (3 * (p : ℝ)))) ≤ 2 * π / (3 * (p : ℝ)) := by
    have hpos : (0 : ℝ) < 2 * π / (3 * (p : ℝ)) := by positivity
    simp only [σ, rpSign]; split_ifs
    · have h1 : -(2 * (1 * π / (3 * (p : ℝ)))) = -(2 * π / (3 * (p : ℝ))) := by ring
      rw [h1]; exact ⟨le_rfl, by linarith only [hpos]⟩
    · have h1 : -(2 * (-1 * π / (3 * (p : ℝ)))) = 2 * π / (3 * (p : ℝ)) := by ring
      rw [h1]; exact ⟨by linarith only [hpos], le_rfl⟩
  have hH_negU : 0 < Hrp (-U) := by
    have ha := abs_le.mp (hHrp_approx (-U) (by rw [abs_neg, abs_of_pos hU_pos]))
    have h1 := abs_le.mp hH0_tay
    linarith only [ha.1, h1.1, hσ_bd.1, hmain_gap]
  have hH_posU : Hrp U < 0 := by
    have ha := abs_le.mp (hHrp_approx U (by rw [abs_of_pos hU_pos]))
    have h1 := abs_le.mp hH0_tay
    linarith only [ha.2, h1.2, hσ_bd.2, hmain_gap]
  have hpos_end : 0 < cotSum (2 * p) 1 ((2 * π * (rp : ℕ) - π) / ((2 * p : ℕ) : ℝ)) := by
    have h1 := hHrp_anti (a := -(π / 2)) (b := -U)
      ⟨le_rfl, by linarith only [Real.pi_pos]⟩
      ⟨by linarith only [hU_le, Real.pi_gt_three], by linarith only [hU_pos, Real.pi_pos]⟩
      (by linarith only [hU_le, Real.pi_gt_three])
    have heq : Hrp (-(π / 2)) = cotSum (2 * p) 1 ((2 * π * (rp : ℕ) - π) / ((2 * p : ℕ) : ℝ)) := by
      simp only [Hrp]; congr 1; ring
    linarith only [h1, hH_negU, heq]
  have hneg_end : cotSum (2 * p) 1 ((2 * π * (rp : ℕ) + π) / ((2 * p : ℕ) : ℝ)) < 0 := by
    have h1 := hHrp_anti (a := U) (b := π / 2)
      ⟨by linarith only [hU_pos, Real.pi_pos], by linarith only [hU_le, Real.pi_gt_three]⟩
      ⟨by linarith only [Real.pi_pos], le_rfl⟩
      (by linarith only [hU_le, Real.pi_gt_three])
    have heq : Hrp (π / 2) = cotSum (2 * p) 1 ((2 * π * (rp : ℕ) + π) / ((2 * p : ℕ) : ℝ)) := by
      simp only [Hrp]; congr 1; ring
    linarith only [h1, hH_posU, heq]
  have hprod_approx : ∀ u : ℝ, |u| ≤ U →
      |(1 / 2 : ℝ) * (Real.tan u * Hrp u) - (1 / 2 : ℝ) * (u * (H0 - ((p : ℝ) - 1) / 2 * u))| ≤
        500 / (p : ℝ) ^ 4 := by
    intro u hu
    have hH_ap := hHrp_approx u hu
    have htan_ap := tan_sub_self_abs_le (le_trans hu (by linarith only [hU_le]))
    have hu_10 : |u| ≤ 10 / (p : ℝ) ^ 2 :=
      le_trans hu (div_le_div_of_nonneg_right (by linarith only [Real.pi_lt_d2]) (by positivity))
    have hH_bd : |Hrp u| ≤ 10 / (p : ℝ) := by
      have hlin : |((p : ℝ) - 1) / 2 * u| ≤ 5 / (p : ℝ) := by
        rw [abs_mul, abs_of_pos (a := ((p : ℝ) - 1) / 2) (by linarith only [hpR])]
        calc ((p : ℝ) - 1) / 2 * |u| ≤ ((p : ℝ) / 2) * (10 / (p : ℝ) ^ 2) :=
              mul_le_mul (by linarith) hu_10 (abs_nonneg _) (by positivity)
          _ = 5 / (p : ℝ) := by field_simp [hp_pos.ne']; ring
      have hquad_bd : |H0 - ((p : ℝ) - 1) / 2 * u| ≤ 9 / (p : ℝ) := by
        rw [sub_eq_add_neg]
        have hadd := abs_add_le H0 (-(((p : ℝ) - 1) / 2 * u))
        rw [abs_neg] at hadd
        have hsum9 : 3 / (p : ℝ) + 5 / (p : ℝ) ≤ 9 / (p : ℝ) := by
          rw [show 3 / (p : ℝ) + 5 / (p : ℝ) = 8 / (p : ℝ) by ring]
          exact div_le_div_of_nonneg_right (by norm_num) (le_of_lt hp_pos)
        linarith only [hadd, hH0_abs, hlin, hsum9]
      have h70 : 70 / (p : ℝ) ^ 3 ≤ 1 / (p : ℝ) := by
        rw [div_le_div_iff₀ (by positivity) hp_pos]
        have : (p : ℝ) ^ 3 = (p : ℝ) ^ 2 * (p : ℝ) := by ring
        nlinarith only [this, hp2, hp_pos]
      have htri := abs_sub_abs_le_abs_sub (Hrp u) (H0 - ((p : ℝ) - 1) / 2 * u)
      have hsum10 : 9 / (p : ℝ) + 1 / (p : ℝ) = 10 / (p : ℝ) := by ring
      linarith only [htri, hH_ap, hquad_bd, h70, hsum10]
    have hsplit : (1 / 2 : ℝ) * (Real.tan u * Hrp u) - (1 / 2 : ℝ) * (u * (H0 - ((p : ℝ) - 1) / 2 * u)) =
        (1 / 2 : ℝ) * ((Real.tan u - u) * Hrp u + u * (Hrp u - (H0 - ((p : ℝ) - 1) / 2 * u))) := by ring
    rw [hsplit, abs_mul, abs_of_pos (a := (1 / 2 : ℝ)) (by norm_num)]
    have ht1 : |(Real.tan u - u) * Hrp u| ≤ 100 / (p : ℝ) ^ 4 := by
      rw [abs_mul]
      have hcu : |u| ^ 3 ≤ 1000 / (p : ℝ) ^ 6 := by
        calc |u| ^ 3 ≤ (10 / (p : ℝ) ^ 2) ^ 3 := pow_le_pow_left₀ (abs_nonneg _) hu_10 3
          _ = 1000 / (p : ℝ) ^ 6 := by ring
      have h1 : |Real.tan u - u| * |Hrp u| ≤ 10000 / (p : ℝ) ^ 7 := by
        calc |Real.tan u - u| * |Hrp u|
            ≤ (1000 / (p : ℝ) ^ 6) * (10 / (p : ℝ)) :=
              mul_le_mul (le_trans htan_ap hcu) hH_bd (abs_nonneg _) (by positivity)
          _ = 10000 / (p : ℝ) ^ 7 := by ring
      have h2 : 10000 / (p : ℝ) ^ 7 ≤ 100 / (p : ℝ) ^ 4 := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have : (p : ℝ) ^ 7 = (p : ℝ) ^ 4 * (p : ℝ) ^ 3 := by ring
        nlinarith only [this, hp3, show (0 : ℝ) < (p : ℝ) ^ 4 by positivity]
      exact le_trans h1 h2
    have ht2 : |u * (Hrp u - (H0 - ((p : ℝ) - 1) / 2 * u))| ≤ 700 / (p : ℝ) ^ 4 := by
      rw [abs_mul]
      have h1 : |u| * |Hrp u - (H0 - ((p : ℝ) - 1) / 2 * u)| ≤ 700 / (p : ℝ) ^ 5 := by
        calc |u| * |Hrp u - (H0 - ((p : ℝ) - 1) / 2 * u)|
            ≤ (10 / (p : ℝ) ^ 2) * (70 / (p : ℝ) ^ 3) :=
              mul_le_mul hu_10 hH_ap (abs_nonneg _) (by positivity)
          _ = 700 / (p : ℝ) ^ 5 := by ring
      have h2 : 700 / (p : ℝ) ^ 5 ≤ 700 / (p : ℝ) ^ 4 := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have : (p : ℝ) ^ 5 = (p : ℝ) ^ 4 * (p : ℝ) := by ring
        nlinarith only [this, hpR, show (0 : ℝ) < (p : ℝ) ^ 4 by positivity]
      exact le_trans h1 h2
    have hadd := abs_add_le ((Real.tan u - u) * Hrp u) (u * (Hrp u - (H0 - ((p : ℝ) - 1) / 2 * u)))
    have hsum500 : (1 / 2 : ℝ) * (100 / (p : ℝ) ^ 4 + 700 / (p : ℝ) ^ 4) ≤ 500 / (p : ℝ) ^ 4 := by
      rw [show (1 / 2 : ℝ) * (100 / (p : ℝ) ^ 4 + 700 / (p : ℝ) ^ 4) = 400 / (p : ℝ) ^ 4 by ring]
      exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
    linarith only [hadd, ht1, ht2, hsum500]
  have hmain_approx : |H0 ^ 2 / (4 * ((p : ℝ) - 1)) - π ^ 2 / (9 * (p : ℝ) ^ 3)| ≤ 100 / (p : ℝ) ^ 4 := by
    have hpm1 : 0 < (p : ℝ) - 1 := by linarith only [hpR]
    have hH0sq : |H0 ^ 2 - 4 * π ^ 2 / (9 * (p : ℝ) ^ 2)| ≤ 160 / (p : ℝ) ^ 3 := by
      have hfac : H0 ^ 2 - 4 * π ^ 2 / (9 * (p : ℝ) ^ 2) =
          (H0 + 2 * (σ * π / (3 * (p : ℝ)))) * (H0 - 2 * (σ * π / (3 * (p : ℝ)))) := by
        have : (2 * (σ * π / (3 * (p : ℝ)))) ^ 2 = (σ * σ) * 4 * π ^ 2 / (9 * (p : ℝ) ^ 2) := by ring
        rw [← sq_sub_sq, this, hσ_sq, one_mul]
      rw [hfac, abs_mul]
      have h2nd : |H0 - 2 * (σ * π / (3 * (p : ℝ)))| ≤ 6 / (p : ℝ) := by
        have h2 : |2 * (σ * π / (3 * (p : ℝ)))| ≤ 3 / (p : ℝ) := by
          rw [abs_mul, abs_div, abs_mul, hσ_abs, one_mul, abs_of_pos (a := (2 : ℝ)) (by norm_num),
            abs_of_pos (a := π) Real.pi_pos, abs_of_pos (a := 3 * (p : ℝ)) (by positivity)]
          rw [show 2 * (π / (3 * (p : ℝ))) = (2 * π / 3) / (p : ℝ) by ring]
          exact div_le_div_of_nonneg_right (by linarith only [Real.pi_lt_d2]) (le_of_lt hp_pos)
        rw [sub_eq_add_neg]
        have hadd := abs_add_le H0 (-(2 * (σ * π / (3 * (p : ℝ)))))
        rw [abs_neg] at hadd
        have hsum6 : 3 / (p : ℝ) + 3 / (p : ℝ) = 6 / (p : ℝ) := by ring
        linarith only [hadd, hH0_abs, h2, hsum6]
      calc |H0 + 2 * (σ * π / (3 * (p : ℝ)))| * |H0 - 2 * (σ * π / (3 * (p : ℝ)))|
          ≤ (25 / (p : ℝ) ^ 2) * (6 / (p : ℝ)) := mul_le_mul hH0_tay h2nd (abs_nonneg _) (by positivity)
        _ = 150 / (p : ℝ) ^ 3 := by ring
        _ ≤ 160 / (p : ℝ) ^ 3 := div_le_div_of_nonneg_right (by norm_num) (by positivity)
    have hsplit : H0 ^ 2 / (4 * ((p : ℝ) - 1)) - π ^ 2 / (9 * (p : ℝ) ^ 3) =
        (H0 ^ 2 - 4 * π ^ 2 / (9 * (p : ℝ) ^ 2)) / (4 * ((p : ℝ) - 1)) +
        (π ^ 2 / (9 * (p : ℝ) ^ 3)) / ((p : ℝ) - 1) := by
      field_simp [hp_pos.ne', hpm1.ne']; ring
    rw [hsplit]
    have ht1 : |(H0 ^ 2 - 4 * π ^ 2 / (9 * (p : ℝ) ^ 2)) / (4 * ((p : ℝ) - 1))| ≤ 50 / (p : ℝ) ^ 4 := by
      rw [abs_div, abs_of_pos (a := 4 * ((p : ℝ) - 1)) (by positivity)]
      have h1 : |H0 ^ 2 - 4 * π ^ 2 / (9 * (p : ℝ) ^ 2)| / (4 * ((p : ℝ) - 1)) ≤
          (160 / (p : ℝ) ^ 3) / (4 * ((p : ℝ) - 1)) :=
        div_le_div_of_nonneg_right hH0sq (by positivity)
      have h2 : (160 / (p : ℝ) ^ 3) / (4 * ((p : ℝ) - 1)) ≤ 50 / (p : ℝ) ^ 4 := by
        rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
        have : (p : ℝ) ^ 4 = (p : ℝ) ^ 3 * (p : ℝ) := by ring
        nlinarith only [this, hpR, show (0 : ℝ) < (p : ℝ) ^ 3 by positivity]
      exact le_trans h1 h2
    have ht2 : |(π ^ 2 / (9 * (p : ℝ) ^ 3)) / ((p : ℝ) - 1)| ≤ 50 / (p : ℝ) ^ 4 := by
      rw [abs_of_pos (by positivity), div_div, div_le_div_iff₀ (by positivity) (by positivity)]
      have hpow : (p : ℝ) ^ 4 = (p : ℝ) ^ 3 * (p : ℝ) := by ring
      have hcoef : π ^ 2 * (p : ℝ) ≤ 450 * ((p : ℝ) - 1) := by nlinarith only [hpR, hpi2]
      have hlhs : π ^ 2 * (p : ℝ) ^ 4 = (π ^ 2 * (p : ℝ)) * (p : ℝ) ^ 3 := by rw [hpow]; ring
      have hrhs : 50 * (9 * (p : ℝ) ^ 3 * ((p : ℝ) - 1)) = (450 * ((p : ℝ) - 1)) * (p : ℝ) ^ 3 := by ring
      nlinarith only [hlhs, hrhs, hcoef, show (0 : ℝ) < (p : ℝ) ^ 3 by positivity]
    have hsum100 : 50 / (p : ℝ) ^ 4 + 50 / (p : ℝ) ^ 4 = 100 / (p : ℝ) ^ 4 := by ring
    exact le_trans (abs_add_le _ _) (by linarith only [ht1, ht2, hsum100])
  obtain ⟨_, hne_top, hne_bot⟩ := deltaR_attained_interior (2 * p) 1 rp (by omega) le_rfl hcop_rp hpos_end hneg_end
  have hδ_le : (deltaR (2 * p) 1 rp).toReal ≤ H0 ^ 2 / (4 * ((p : ℝ) - 1)) + 500 / (p : ℝ) ^ 4 := by
    have hE : deltaR (2 * p) 1 rp ≤ ((H0 ^ 2 / (4 * ((p : ℝ) - 1)) + 500 / (p : ℝ) ^ 4 : ℝ) : EReal) := by
      rw [deltaR_eq_coprime (2 * p) 1 rp (by omega) le_rfl hcop_rp]
      refine iSup₂_le fun u hu => ?_
      rw [EReal.coe_le_coe_iff]
      have hpm1 : 0 < (p : ℝ) - 1 := by linarith only [hpR]
      have hrew : (1 / 2 : ℝ) * (Real.tan u * cotSum (2 * p) 1 ((2 * π * (rp : ℕ) + 2 * u) / ((2 * p : ℕ) : ℝ))) =
          (1 / 2 : ℝ) * (Real.tan u * Hrp u) := rfl
      rw [hrew]
      have hrhs_nn : 0 ≤ H0 ^ 2 / (4 * ((p : ℝ) - 1)) + 500 / (p : ℝ) ^ 4 := by positivity
      by_cases habs : |u| ≤ U
      · have hap := abs_le.mp (hprod_approx u habs)
        have hquad : u * (H0 - ((p : ℝ) - 1) / 2 * u) ≤ H0 ^ 2 / (2 * ((p : ℝ) - 1)) := by
          rw [le_div_iff₀ (by linarith only [hpR])]
          nlinarith only [sq_nonneg (((p : ℝ) - 1) * u - H0)]
        have hhalf : (1 / 2 : ℝ) * (H0 ^ 2 / (2 * ((p : ℝ) - 1))) = H0 ^ 2 / (4 * ((p : ℝ) - 1)) := by
          rw [one_div, inv_mul_eq_div, div_div]; congr 1; ring
        linarith only [hap.2, hquad, hhalf]
      · push Not at habs
        rcases lt_or_gt_of_ne (by intro h; rw [h, abs_zero] at habs; linarith only [habs, hU_pos] : u ≠ 0) with hneg | hpos
        · have hu_lt : u < -U := by rw [abs_of_neg hneg] at habs; linarith only [habs]
          have hHu : 0 < Hrp u := lt_trans hH_negU (hHrp_anti (a := u) (b := -U)
            ⟨le_of_lt hu.1, le_of_lt hu.2⟩
            ⟨by linarith only [hU_le, Real.pi_gt_three], by linarith only [hU_pos, Real.pi_pos]⟩ hu_lt)
          have htan_neg : Real.tan u < 0 := by
            rw [Real.tan_eq_sin_div_cos]
            exact div_neg_of_neg_of_pos
              (Real.sin_neg_of_neg_of_neg_pi_lt hneg (by linarith only [hu.1, Real.pi_pos]))
              (Real.cos_pos_of_mem_Ioo hu)
          have hle0 : (1 / 2 : ℝ) * (Real.tan u * Hrp u) ≤ 0 := by nlinarith only [hHu, htan_neg]
          exact le_trans hle0 hrhs_nn
        · have hu_gt : U < u := by rw [abs_of_pos hpos] at habs; exact habs
          have hHu : Hrp u < 0 := lt_trans (hHrp_anti (a := U) (b := u)
            ⟨by linarith only [hU_pos, Real.pi_pos], by linarith only [hU_le, Real.pi_gt_three]⟩
            ⟨le_of_lt hu.1, le_of_lt hu.2⟩ hu_gt) hH_posU
          have htan_pos : 0 < Real.tan u := by
            rw [Real.tan_eq_sin_div_cos]
            exact div_pos (Real.sin_pos_of_pos_of_lt_pi hpos (by linarith only [hu.2, Real.pi_pos]))
              (Real.cos_pos_of_mem_Ioo hu)
          have hle0 : (1 / 2 : ℝ) * (Real.tan u * Hrp u) ≤ 0 := by nlinarith only [hHu, htan_pos]
          exact le_trans hle0 hrhs_nn
    rw [← EReal.coe_toReal hne_top hne_bot] at hE
    exact_mod_cast hE
  have hδ_ge : H0 ^ 2 / (4 * ((p : ℝ) - 1)) - 500 / (p : ℝ) ^ 4 ≤ (deltaR (2 * p) 1 rp).toReal := by
    have hpm1 : 0 < (p : ℝ) - 1 := by linarith only [hpR]
    set uStar : ℝ := H0 / ((p : ℝ) - 1)
    have huStar_abs : |uStar| ≤ U := by
      simp only [uStar, U, abs_div, abs_of_pos hpm1]
      calc |H0| / ((p : ℝ) - 1) ≤ (3 / (p : ℝ)) / ((p : ℝ) - 1) :=
            div_le_div_of_nonneg_right hH0_abs (le_of_lt hpm1)
        _ ≤ 3 * π / (p : ℝ) ^ 2 := by
            rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
            have hcoef : 3 * (p : ℝ) ≤ 3 * π * ((p : ℝ) - 1) := by nlinarith only [hpR, Real.pi_gt_three]
            have hlhs : 3 * (p : ℝ) ^ 2 = (3 * (p : ℝ)) * (p : ℝ) := by ring
            have hrhs : 3 * π * ((p : ℝ) * ((p : ℝ) - 1)) = (3 * π * ((p : ℝ) - 1)) * (p : ℝ) := by ring
            nlinarith only [hlhs, hrhs, hcoef, hp_pos]
    have huStar_mem : uStar ∈ Set.Ioo (-(π / 2)) (π / 2) := by
      have := abs_le.mp (le_trans huStar_abs hU_le)
      exact ⟨by linarith only [this.1, Real.pi_gt_three], by linarith only [this.2, Real.pi_gt_three]⟩
    have hpt := deltaR_ge_of_coprime_point (2 * p) 1 rp (by omega) le_rfl hcop_rp huStar_mem
    have hap := abs_le.mp (hprod_approx uStar huStar_abs)
    have hquad_eq : (1 / 2 : ℝ) * (uStar * (H0 - ((p : ℝ) - 1) / 2 * uStar)) =
        H0 ^ 2 / (4 * ((p : ℝ) - 1)) := by
      simp only [uStar]; field_simp [(by linarith only [hpR] : (p : ℝ) - 1 ≠ 0)]; ring
    have hval : H0 ^ 2 / (4 * ((p : ℝ) - 1)) - 500 / (p : ℝ) ^ 4 ≤
        (1 / 2 : ℝ) * (Real.tan uStar * Hrp uStar) := by
      linarith only [hap.1, hquad_eq]
    have hE := le_trans (EReal.coe_le_coe_iff.mpr hval) hpt
    rw [← EReal.coe_toReal hne_top hne_bot] at hE
    exact_mod_cast hE
  have hδ_asymp : |(deltaR (2 * p) 1 rp).toReal - π ^ 2 / (9 * (p : ℝ) ^ 3)| ≤ 600 / (p : ℝ) ^ 4 := by
    have h1 : |(deltaR (2 * p) 1 rp).toReal - H0 ^ 2 / (4 * ((p : ℝ) - 1))| ≤ 500 / (p : ℝ) ^ 4 :=
      abs_le.mpr ⟨by linarith only [hδ_ge], by linarith only [hδ_le]⟩
    have htri := abs_add_le ((deltaR (2 * p) 1 rp).toReal - H0 ^ 2 / (4 * ((p : ℝ) - 1)))
      (H0 ^ 2 / (4 * ((p : ℝ) - 1)) - π ^ 2 / (9 * (p : ℝ) ^ 3))
    rw [sub_add_sub_cancel] at htri
    have hsum600 : 500 / (p : ℝ) ^ 4 + 100 / (p : ℝ) ^ 4 = 600 / (p : ℝ) ^ 4 := by ring
    linarith only [htri, h1, hmain_approx, hsum600]
  exact ⟨hpos_end, hneg_end, hδ_asymp⟩

/-- Step 2 of Theorem III.4: every odd coprime sector `r < p` with `r ≠ rpIdx p` satisfies
`2π²/p³ ≤ deltaR (2*p) 1 r`. -/
private lemma deltaR_two_mul_prime_odd_other_ge {p r : ℕ} (hp : p.Prime) (hp1000 : 1000 ≤ p)
    (hr_odd : r % 2 = 1) (hr_ltp : r < p) (hr_ne : r ≠ rpIdx p) :
    ((2 * π ^ 2 / (p : ℝ) ^ 3 : ℝ) : EReal) ≤ deltaR (2 * p) 1 r := by
  have hpR : (1000 : ℝ) ≤ p := by exact_mod_cast hp1000
  have hp_pos : (0 : ℝ) < p := by positivity
  have hp2 : (1000000 : ℝ) ≤ (p : ℝ) ^ 2 := by nlinarith only [hpR]
  have hp3 : (1000000000 : ℝ) ≤ (p : ℝ) ^ 3 := by nlinarith only [hpR, hp2]
  have hpi2 : π ^ 2 ≤ 10 := by nlinarith only [Real.pi_lt_d2, Real.pi_pos]
  have hpi3 : π ^ 3 ≤ 32 := by nlinarith only [hpi2, Real.pi_lt_d2, Real.pi_pos]
  obtain ⟨hrp_odd, _, _, _, hrp_angle, _, _⟩ := rpIdx_props hp hp1000
  set rp := rpIdx p
  set σ := rpSign p
  have hcop_r : Nat.Coprime r (2 * p) := by
    refine Nat.Coprime.mul_right ?_ ?_
    · rw [Nat.coprime_comm]; exact Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)
    · rw [Nat.coprime_comm]
      exact hp.coprime_iff_not_dvd.mpr (fun h => by have := Nat.le_of_dvd (by omega) h; omega)
  set u1 : ℝ := 2 * π / (p : ℝ) ^ 2
  have hu1_pos : 0 < u1 := by positivity
  have hu1_lt : u1 < 1 / 100 := by
    simp only [u1]; rw [div_lt_iff₀ (by positivity)]; nlinarith only [hp2, Real.pi_lt_d2]
  have hu1_mem : u1 ∈ Set.Ioo (-(π / 2)) (π / 2) :=
    ⟨by linarith only [hu1_pos, Real.pi_pos], by linarith only [hu1_lt, Real.pi_gt_three]⟩
  have htan_u1_gt : u1 < Real.tan u1 :=
    lt_tan_of_mem_Ioo ⟨hu1_pos, by linarith only [hu1_lt, Real.pi_gt_three]⟩
  have htan_half_le : ((p : ℝ) - 1) * Real.tan (u1 / 2) ≤ π / (p : ℝ) + 1 / (p : ℝ) ^ 2 := by
    have ht := tan_sub_self_abs_le (x := u1 / 2) (by
      rw [abs_of_pos (by positivity)]; linarith only [hu1_lt])
    have ht_le : Real.tan (u1 / 2) ≤ u1 / 2 + (u1 / 2) ^ 3 := by
      have := (abs_le.mp ht).2; rw [abs_of_pos (by positivity)] at this; linarith only [this]
    have h1 : ((p : ℝ) - 1) * (u1 / 2) ≤ π / (p : ℝ) := by
      simp only [u1]
      rw [show ((p : ℝ) - 1) * (2 * π / (p : ℝ) ^ 2 / 2) = π / (p : ℝ) - π / (p : ℝ) ^ 2 by
        field_simp [hp_pos.ne']]
      linarith only [show (0 : ℝ) < π / (p : ℝ) ^ 2 by positivity]
    have h2 : ((p : ℝ) - 1) * (u1 / 2) ^ 3 ≤ 1 / (p : ℝ) ^ 2 := by
      simp only [u1]
      rw [show ((p : ℝ) - 1) * (2 * π / (p : ℝ) ^ 2 / 2) ^ 3 =
        (((p : ℝ) - 1) * π ^ 3) / (p : ℝ) ^ 6 by ring]
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have h32 : ((p : ℝ) - 1) * π ^ 3 ≤ 32 * (p : ℝ) := by nlinarith only [hpR, hpi3]
      have hp4 : (p : ℝ) ^ 6 = (p : ℝ) ^ 3 * (p : ℝ) * (p : ℝ) ^ 2 := by ring
      have hstep : 32 * (p : ℝ) * (p : ℝ) ^ 2 ≤ (p : ℝ) ^ 6 := by
        rw [hp4]; nlinarith only [hp3, hp_pos, show (0 : ℝ) < (p : ℝ) ^ 2 by positivity]
      nlinarith only [h32, hstep, show (0 : ℝ) < (p : ℝ) ^ 2 by positivity]
    nlinarith only [ht_le, h1, h2, hpR]
  set h0 : ℝ := 5 * π / (3 * (p : ℝ)) - 2 * π / (p : ℝ) ^ 3
  have hh0_pos : 0 < h0 := by
    simp only [h0]; rw [sub_pos, div_lt_div_iff₀ (by positivity) (by positivity)]
    have hlhs : 2 * π * (3 * (p : ℝ)) = 6 * (π * (p : ℝ)) := by ring
    have hrhs : 5 * π * (p : ℝ) ^ 3 = (5 * (p : ℝ) ^ 2) * (π * (p : ℝ)) := by ring
    have hpp : 0 < π * (p : ℝ) := by positivity
    nlinarith only [hlhs, hrhs, hp2, hpp]
  have hh0_le : h0 ≤ 2 * π / (p : ℝ) := by
    simp only [h0]
    have h1 : 5 * π / (3 * (p : ℝ)) ≤ 2 * π / (p : ℝ) := by
      rw [div_le_div_iff₀ (by positivity) hp_pos]; nlinarith only [hp_pos, Real.pi_pos]
    linarith only [h1, show (0 : ℝ) < 2 * π / (p : ℝ) ^ 3 by positivity]
  have hh0_half : h0 ≤ 1 / 2 :=
    le_trans hh0_le (by rw [div_le_iff₀ hp_pos]; linarith only [hpR, Real.pi_lt_four])
  have hgap : 4 * π / (p : ℝ) ^ 3 + 80 * π ^ 2 / (p : ℝ) ^ 2 + 1 / (p : ℝ) ^ 2 ≤
      π / (3 * (p : ℝ)) := by
    have h1 : 4 * π / (p : ℝ) ^ 3 ≤ 1 / (p : ℝ) ^ 2 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have : (p : ℝ) ^ 3 = (p : ℝ) ^ 2 * (p : ℝ) := by ring
      nlinarith only [this, hpR, Real.pi_lt_four, show (0 : ℝ) < (p : ℝ) ^ 2 by positivity]
    have h2 : 80 * π ^ 2 / (p : ℝ) ^ 2 ≤ 800 / (p : ℝ) ^ 2 :=
      div_le_div_of_nonneg_right (by linarith only [hpi2]) (by positivity)
    have h3 : 802 / (p : ℝ) ^ 2 ≤ π / (3 * (p : ℝ)) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have : (p : ℝ) ^ 2 = (p : ℝ) * (p : ℝ) := by ring
      nlinarith only [this, hpR, Real.pi_gt_three, hp_pos]
    have hadd : 1 / (p : ℝ) ^ 2 + 800 / (p : ℝ) ^ 2 + 1 / (p : ℝ) ^ 2 = 802 / (p : ℝ) ^ 2 := by ring
    linarith only [h1, h2, h3, hadd]
  have hsq_h0 : 20 * h0 ^ 2 ≤ 80 * π ^ 2 / (p : ℝ) ^ 2 := by
    have h1 : h0 ^ 2 ≤ (2 * π / (p : ℝ)) ^ 2 := pow_le_pow_left₀ (le_of_lt hh0_pos) hh0_le 2
    have h2 : 20 * (2 * π / (p : ℝ)) ^ 2 = 80 * π ^ 2 / (p : ℝ) ^ 2 := by ring
    linarith only [h1, h2]
  have hphi_neg : 2 * π / (p : ℝ) + π / (p : ℝ) + 1 / (p : ℝ) ^ 2 ≤ phi (2 * π / 3 - h0) := by
    have ht := abs_le.mp (phi_taylor (h := -h0) (by rw [abs_neg, abs_of_pos hh0_pos]; exact hh0_half))
    rw [show 2 * π / 3 + -h0 = 2 * π / 3 - h0 by ring, neg_sq] at ht
    have hlin : 2 * h0 = 10 * π / (3 * (p : ℝ)) - 4 * π / (p : ℝ) ^ 3 := by simp only [h0]; ring
    have h3eq : 10 * π / (3 * (p : ℝ)) - π / (3 * (p : ℝ)) = 2 * π / (p : ℝ) + π / (p : ℝ) := by ring
    linarith only [ht.1, hsq_h0, hgap, hlin, h3eq]
  have hphi_pos : phi (2 * π / 3 + h0) ≤ -(2 * π / (p : ℝ) + π / (p : ℝ) + 1 / (p : ℝ) ^ 2) := by
    have ht := abs_le.mp (phi_taylor (h := h0) (by rw [abs_of_pos hh0_pos]; exact hh0_half))
    have hlin : 2 * h0 = 10 * π / (3 * (p : ℝ)) - 4 * π / (p : ℝ) ^ 3 := by simp only [h0]; ring
    have h3eq : 10 * π / (3 * (p : ℝ)) - π / (3 * (p : ℝ)) = 2 * π / (p : ℝ) + π / (p : ℝ) := by ring
    linarith only [ht.2, hsq_h0, hgap, hlin, h3eq]
  have hσ_bd : -(π / (3 * (p : ℝ))) ≤ σ * π / (3 * (p : ℝ)) ∧
      σ * π / (3 * (p : ℝ)) ≤ π / (3 * (p : ℝ)) := by
    have hpos : (0 : ℝ) < π / (3 * (p : ℝ)) := by positivity
    simp only [σ, rpSign]; split_ifs
    · have h1 : 1 * π / (3 * (p : ℝ)) = π / (3 * (p : ℝ)) := by ring
      rw [h1]; exact ⟨by linarith only [hpos], le_rfl⟩
    · have h1 : -1 * π / (3 * (p : ℝ)) = -(π / (3 * (p : ℝ))) := by ring
      rw [h1]; exact ⟨le_rfl, by linarith only [hpos]⟩
  have hr_split : r + 2 ≤ rp ∨ rp + 2 ≤ r := by omega
  rcases hr_split with hlt | hgt
  · have hpt := deltaR_ge_of_coprime_point (2 * p) 1 r (by omega) le_rfl hcop_r hu1_mem
    have hangle_le : (π * (r : ℝ) + u1) / (p : ℝ) ≤ 2 * π / 3 - h0 := by
      have hrR : (r : ℝ) + 2 ≤ (rp : ℝ) := by exact_mod_cast hlt
      have h1 : π * (r : ℝ) / (p : ℝ) ≤ π * (rp : ℝ) / (p : ℝ) - 2 * π / (p : ℝ) := by
        rw [show π * (rp : ℝ) / (p : ℝ) - 2 * π / (p : ℝ) = (π * ((rp : ℝ) - 2)) / (p : ℝ) by ring]
        exact div_le_div_of_nonneg_right (by nlinarith only [hrR, Real.pi_pos]) (le_of_lt hp_pos)
      rw [hrp_angle] at h1
      have h2 : u1 / (p : ℝ) = 2 * π / (p : ℝ) ^ 3 := by simp only [u1]; ring
      have h3 : π / (3 * (p : ℝ)) - 2 * π / (p : ℝ) = -(5 * π / (3 * (p : ℝ))) := by ring
      rw [add_div, h2]
      simp only [h0]
      linarith only [h1, hσ_bd.2, h3]
    have hangle_pos : 0 < (π * (r : ℝ) + u1) / (p : ℝ) := by positivity
    have hphi_ge : phi (2 * π / 3 - h0) ≤ phi ((π * (r : ℝ) + u1) / (p : ℝ)) := by
      rcases eq_or_lt_of_le hangle_le with heq | hlt'
      · rw [heq]
      · exact le_of_lt (phi_strictAntiOn ⟨hangle_pos, by linarith only [hangle_le, hh0_pos, Real.pi_pos]⟩
          ⟨by linarith only [hh0_half, Real.pi_gt_three], by linarith only [hh0_pos, Real.pi_pos]⟩ hlt')
    have hHr_ge : 2 * π / (p : ℝ) ≤
        cotSum (2 * p) 1 ((2 * π * (r : ℝ) + 2 * u1) / ((2 * p : ℕ) : ℝ)) := by
      rw [cotSum_two_mul_prime_odd hp (by omega) hr_odd u1]
      linarith only [hphi_ge, hphi_neg, htan_half_le]
    have hval : 2 * π ^ 2 / (p : ℝ) ^ 3 ≤
        (1 / 2 : ℝ) * (Real.tan u1 *
          cotSum (2 * p) 1 ((2 * π * (r : ℝ) + 2 * u1) / ((2 * p : ℕ) : ℝ))) := by
      have hmul : u1 * (2 * π / (p : ℝ)) ≤
          Real.tan u1 * cotSum (2 * p) 1 ((2 * π * (r : ℝ) + 2 * u1) / ((2 * p : ℕ) : ℝ)) :=
        mul_le_mul (le_of_lt htan_u1_gt) hHr_ge (by positivity) (by linarith only [htan_u1_gt, hu1_pos])
      have heq : (1 / 2 : ℝ) * (u1 * (2 * π / (p : ℝ))) = 2 * π ^ 2 / (p : ℝ) ^ 3 := by
        simp only [u1]; ring
      linarith only [hmul, heq]
    exact le_trans (EReal.coe_le_coe_iff.mpr hval) hpt
  · have hneg_mem : (-u1) ∈ Set.Ioo (-(π / 2)) (π / 2) :=
      ⟨by linarith only [hu1_lt, Real.pi_gt_three], by linarith only [hu1_pos, Real.pi_pos]⟩
    have hpt := deltaR_ge_of_coprime_point (2 * p) 1 r (by omega) le_rfl hcop_r hneg_mem
    have hangle_ge : 2 * π / 3 + h0 ≤ (π * (r : ℝ) + (-u1)) / (p : ℝ) := by
      have hrR : (rp : ℝ) + 2 ≤ (r : ℝ) := by exact_mod_cast hgt
      have h1 : π * (rp : ℝ) / (p : ℝ) + 2 * π / (p : ℝ) ≤ π * (r : ℝ) / (p : ℝ) := by
        rw [show π * (rp : ℝ) / (p : ℝ) + 2 * π / (p : ℝ) = (π * ((rp : ℝ) + 2)) / (p : ℝ) by ring]
        exact div_le_div_of_nonneg_right (by nlinarith only [hrR, Real.pi_pos]) (le_of_lt hp_pos)
      rw [hrp_angle] at h1
      have h2 : (-u1) / (p : ℝ) = -(2 * π / (p : ℝ) ^ 3) := by simp only [u1]; ring
      have h3 : -(π / (3 * (p : ℝ))) + 2 * π / (p : ℝ) = 5 * π / (3 * (p : ℝ)) := by ring
      rw [add_div, h2]
      simp only [h0]
      linarith only [h1, hσ_bd.1, h3]
    have hangle_lt : (π * (r : ℝ) + (-u1)) / (p : ℝ) < π := by
      have hrR : (r : ℝ) ≤ (p : ℝ) - 1 := by
        have : r + 1 ≤ p := by omega
        have : (r : ℝ) + 1 ≤ (p : ℝ) := by exact_mod_cast this
        linarith only [this]
      rw [div_lt_iff₀ hp_pos]
      nlinarith only [hrR, hu1_pos, Real.pi_pos]
    have hphi_le : phi ((π * (r : ℝ) + (-u1)) / (p : ℝ)) ≤ phi (2 * π / 3 + h0) := by
      rcases eq_or_lt_of_le hangle_ge with heq | hlt'
      · rw [← heq]
      · exact le_of_lt (phi_strictAntiOn
          ⟨by linarith only [hh0_pos, Real.pi_pos], by linarith only [hh0_half, Real.pi_gt_three]⟩
          ⟨by linarith only [hangle_ge, hh0_pos, Real.pi_pos], hangle_lt⟩ hlt')
    have hHr_le : cotSum (2 * p) 1 ((2 * π * (r : ℝ) + 2 * (-u1)) / ((2 * p : ℕ) : ℝ)) ≤
        -(2 * π / (p : ℝ)) := by
      rw [cotSum_two_mul_prime_odd hp (by omega) hr_odd (-u1), neg_div, Real.tan_neg]
      linarith only [hphi_le, hphi_pos, htan_half_le]
    have hval : 2 * π ^ 2 / (p : ℝ) ^ 3 ≤
        (1 / 2 : ℝ) * (Real.tan (-u1) *
          cotSum (2 * p) 1 ((2 * π * (r : ℝ) + 2 * (-u1)) / ((2 * p : ℕ) : ℝ))) := by
      rw [Real.tan_neg]
      have hmul : u1 * (2 * π / (p : ℝ)) ≤
          Real.tan u1 * (-cotSum (2 * p) 1 ((2 * π * (r : ℝ) + 2 * (-u1)) / ((2 * p : ℕ) : ℝ))) :=
        mul_le_mul (le_of_lt htan_u1_gt) (by linarith only [hHr_le]) (by positivity)
          (by linarith only [htan_u1_gt, hu1_pos])
      have heq : (1 / 2 : ℝ) * (u1 * (2 * π / (p : ℝ))) = 2 * π ^ 2 / (p : ℝ) ^ 3 := by
        simp only [u1]; ring
      have hneg_eq : Real.tan u1 * (-cotSum (2 * p) 1 ((2 * π * (r : ℝ) + 2 * (-u1)) / ((2 * p : ℕ) : ℝ))) =
          -Real.tan u1 * cotSum (2 * p) 1 ((2 * π * (r : ℝ) + 2 * (-u1)) / ((2 * p : ℕ) : ℝ)) := by ring
      linarith only [hmul, heq, hneg_eq]
    exact le_trans (EReal.coe_le_coe_iff.mpr hval) hpt

/-- Step 3 of Theorem III.4: combine Steps 1–2 with `thm_III_1_c` for `p ≥ 1000`. -/
private lemma be_two_mul_prime_asymptotic {p : ℕ} (hp : p.Prime) (hp1000 : 1000 ≤ p) :
    |be (2 * p) (tgcd (2 * p) 1) - 2 * π ^ 2 / (9 * (p : ℝ) ^ 4)| ≤ 3000 * ((p : ℝ) ^ 5)⁻¹ := by
  have hpR : (1000 : ℝ) ≤ p := by exact_mod_cast hp1000
  have hp_pos : (0 : ℝ) < p := by positivity
  have hpi2 : π ^ 2 ≤ 10 := by nlinarith only [Real.pi_lt_d2, Real.pi_pos]
  obtain ⟨_, _, hrp_ltp, hcop_rp, _, _, _⟩ := rpIdx_props hp hp1000
  obtain ⟨hpos_end, hneg_end, hδ_asymp⟩ := deltaR_rp_asymptotic hp hp1000
  set rp := rpIdx p
  obtain ⟨_, hne_top, hne_bot⟩ := deltaR_attained_interior (2 * p) 1 rp (by omega) le_rfl hcop_rp hpos_end hneg_end
  set δ : ℝ := (deltaR (2 * p) 1 rp).toReal
  have hδ_upper : δ < 2 * π ^ 2 / (p : ℝ) ^ 3 := by
    have h1 := (abs_le.mp hδ_asymp).2
    have h600 : 600 / (p : ℝ) ^ 4 < 17 * π ^ 2 / (9 * (p : ℝ) ^ 3) := by
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      have hpi2_lo : 9 < π ^ 2 := by nlinarith only [Real.pi_gt_three]
      have hlhs : 600 * (9 * (p : ℝ) ^ 3) = 5400 * (p : ℝ) ^ 3 := by ring
      have hrhs : 17 * π ^ 2 * (p : ℝ) ^ 4 = (17 * π ^ 2 * (p : ℝ)) * (p : ℝ) ^ 3 := by ring
      have hcoef : 5400 < 17 * π ^ 2 * (p : ℝ) := by nlinarith only [hpR, hpi2_lo]
      nlinarith only [hlhs, hrhs, hcoef, show (0 : ℝ) < (p : ℝ) ^ 3 by positivity]
    have hadd : π ^ 2 / (9 * (p : ℝ) ^ 3) + 17 * π ^ 2 / (9 * (p : ℝ) ^ 3) = 2 * π ^ 2 / (p : ℝ) ^ 3 := by ring
    linarith only [h1, h600, hadd]
  have hmin : ∀ r : Fin (2 * p), deltaR (2 * p) 1 rp ≤ deltaR (2 * p) 1 r.1 := by
    intro r
    by_cases hcop : Nat.Coprime r.1 (2 * p)
    · have hr_odd : r.1 % 2 = 1 := by
        have h2 : ¬ 2 ∣ r.1 := fun h => by
          have : 2 ∣ Nat.gcd r.1 (2 * p) := Nat.dvd_gcd h (dvd_mul_right 2 p)
          rw [hcop.gcd_eq_one] at this; omega
        omega
      have hr_nep : r.1 ≠ p := by
        intro heq
        have : p ∣ Nat.gcd r.1 (2 * p) := Nat.dvd_gcd (by rw [heq]) (dvd_mul_left p 2)
        rw [hcop.gcd_eq_one] at this
        have := Nat.le_of_dvd one_pos this; omega
      by_cases hltp : r.1 < p
      · by_cases heq : r.1 = rp
        · rw [heq]
        · rw [← EReal.coe_toReal hne_top hne_bot]
          exact le_trans (EReal.coe_le_coe_iff.mpr (le_of_lt hδ_upper))
            (deltaR_two_mul_prime_odd_other_ge hp hp1000 hr_odd hltp heq)
      · set r' := 2 * p - r.1
        have hr'_odd : r' % 2 = 1 := by have := r.2; omega
        have hr'_ltp : r' < p := by have := r.2; omega
        have hcop' : Nat.Coprime r' (2 * p) := by
          rw [Nat.coprime_comm] at hcop ⊢
          exact (Nat.coprime_self_sub_right (le_of_lt r.2)).mpr hcop
        have hsym := deltaR_symm (2 * p) 1 r' (by omega) le_rfl (by have := r.2; omega)
          (by have := r.2; omega) hcop'
        have hr_eq : 2 * p - r' = r.1 := by have := r.2; omega
        rw [hr_eq] at hsym; rw [hsym]
        by_cases heq : r' = rp
        · rw [heq]
        · rw [← EReal.coe_toReal hne_top hne_bot]
          exact le_trans (EReal.coe_le_coe_iff.mpr (le_of_lt hδ_upper))
            (deltaR_two_mul_prime_odd_other_ge hp hp1000 hr'_odd hr'_ltp heq)
    · have hgcd_pos : 0 < Nat.gcd r.1 (2 * p) := Nat.gcd_pos_of_pos_right r.1 (by omega)
      have hgcd_gt1 : 1 < Nat.gcd r.1 (2 * p) := by
        have : Nat.gcd r.1 (2 * p) ≠ 1 := hcop
        omega
      have hval_ge : (p : ℝ) / 2 ≤
          (1 / 2) * ∑ c ∈ (Nat.gcd r.1 (2 * p)).divisors.filter (fun c => 1 < c),
            (c : ℝ) * jordan 1 (2 * p / c) := by
        have hdiv : 2 ∣ Nat.gcd r.1 (2 * p) ∨ p ∣ Nat.gcd r.1 (2 * p) := by
          have hd : Nat.gcd r.1 (2 * p) ∣ 2 * p := Nat.gcd_dvd_right r.1 (2 * p)
          rw [Nat.dvd_mul] at hd
          rcases hd with ⟨a, b, ha, hb, hab⟩
          rw [Nat.dvd_prime Nat.prime_two] at ha
          rw [Nat.dvd_prime hp] at hb
          rcases ha with ha | ha <;> rcases hb with hb | hb
          · rw [ha, hb] at hab; omega
          · right; rw [← hab, ha, hb]; exact dvd_mul_left p 1
          · left; rw [← hab, ha, hb]
          · left; rw [← hab, ha, hb]; exact dvd_mul_right 2 p
        have hnonneg : ∀ c ∈ (Nat.gcd r.1 (2 * p)).divisors.filter (fun c => 1 < c),
            0 ≤ (c : ℝ) * jordan 1 (2 * p / c) := fun c hc => by
          simp only [Finset.mem_filter, Nat.mem_divisors] at hc
          have hcd : c ∣ 2 * p := dvd_trans hc.1.1 (Nat.gcd_dvd_right _ _)
          have hq : 0 < 2 * p / c := Nat.div_pos (Nat.le_of_dvd (by omega) hcd) (by omega)
          exact mul_nonneg (Nat.cast_nonneg c) (le_of_lt (jordan_pos hq le_rfl))
        rcases hdiv with h2d | hpd
        · have hmem : 2 ∈ (Nat.gcd r.1 (2 * p)).divisors.filter (fun c => 1 < c) := by
            simp only [Finset.mem_filter, Nat.mem_divisors]
            exact ⟨⟨h2d, hgcd_pos.ne'⟩, by omega⟩
          have hle := Finset.single_le_sum hnonneg hmem
          have hdiv2 : 2 * p / 2 = p := Nat.mul_div_right p (by omega)
          rw [hdiv2, jordan_one_eq_totient, Nat.totient_prime hp, Nat.cast_sub (by omega : 1 ≤ p)] at hle
          push_cast at hle; linarith only [hle, hpR]
        · have hmem : p ∈ (Nat.gcd r.1 (2 * p)).divisors.filter (fun c => 1 < c) := by
            simp only [Finset.mem_filter, Nat.mem_divisors]
            exact ⟨⟨hpd, hgcd_pos.ne'⟩, by omega⟩
          have hle := Finset.single_le_sum hnonneg hmem
          have hdivp : 2 * p / p = 2 := Nat.mul_div_left 2 (by omega)
          have hj2 : jordan 1 2 = 1 := by
            rw [jordan_one_eq_totient, Nat.totient_prime Nat.prime_two]; norm_num
          rw [hdivp, hj2] at hle
          linarith only [hle]
      have hlt_half : δ ≤ (p : ℝ) / 2 := by
        have h1 : 2 * π ^ 2 / (p : ℝ) ^ 3 ≤ (p : ℝ) / 2 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]
          have : (p : ℝ) * (p : ℝ) ^ 3 = (p : ℝ) ^ 2 * (p : ℝ) ^ 2 := by ring
          have hp2 : (1000000 : ℝ) ≤ (p : ℝ) ^ 2 := by nlinarith only [hpR]
          nlinarith only [this, hp2, hpi2]
        linarith only [hδ_upper, h1]
      rw [← EReal.coe_toReal hne_top hne_bot]
      exact le_trans (EReal.coe_le_coe_iff.mpr hlt_half)
        (le_trans (EReal.coe_le_coe_iff.mpr hval_ge) (deltaR_noncoprime_ge (2 * p) 1 r.1 (by omega) le_rfl))
  have hmin_eq : ⨅ r : Fin (2 * p), deltaR (2 * p) 1 r.1 = deltaR (2 * p) 1 rp :=
    le_antisymm (iInf_le (fun r : Fin (2 * p) => deltaR (2 * p) 1 r.1) ⟨rp, by omega⟩) (le_iInf hmin)
  obtain ⟨_, _, _, αc, hαc_eq, _, _, _, hcn_eq0⟩ :=
    thm_III_1_c (2 * p) 1 (by omega) le_rfl rp (by omega) hmin_eq.symm hcop_rp hpos_end hneg_end
  have hcn_eq : cn (2 * p) (tgcd (2 * p) 1) = ((p : ℝ) + 1) / 2 - δ := by
    rw [hcn_eq0, hαc_eq, il_two_mul_prime hp (by omega)]
  have hδ_pos : 0 ≤ δ := by
    have hnn := deltaR_nonneg (2 * p) 1 rp (by omega) le_rfl
    rw [← EReal.coe_toReal hne_top hne_bot] at hnn
    exact_mod_cast hnn
  have hδ_le1 : δ ≤ 1 / (p : ℝ) ^ 2 := by
    have h1 : 2 * π ^ 2 / (p : ℝ) ^ 3 ≤ 1 / (p : ℝ) ^ 2 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have : (p : ℝ) ^ 3 = (p : ℝ) ^ 2 * (p : ℝ) := by ring
      nlinarith only [this, hpR, hpi2, show (0 : ℝ) < (p : ℝ) ^ 2 by positivity]
    linarith only [hδ_upper, h1]
  have hδ_half : δ ≤ 1 / 2 :=
    le_trans hδ_le1 (by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith only [hpR])
  set D : ℝ := ((p : ℝ) + 1) / 2 - δ
  have hD_ge : (p : ℝ) / 2 ≤ D := by simp only [D]; linarith only [hδ_half]
  have hD_pos : 0 < D := by linarith only [hD_ge, hp_pos]
  have hD_eq : D = (p : ℝ) / 2 + (1 / 2 - δ) := by simp only [D]; ring
  have hbe_eq : be (2 * p) (tgcd (2 * p) 1) = δ / D := by
    unfold be
    rw [il_two_mul_prime hp (by omega), hcn_eq]
    have h1 : ((p : ℝ) + 1) / 2 = D + δ := by simp only [D]; ring
    rw [h1, add_div, div_self hD_pos.ne']; ring
  rw [hbe_eq]
  have hdiff_eq : δ / D - 2 * π ^ 2 / (9 * (p : ℝ) ^ 4) =
      (δ - π ^ 2 / (9 * (p : ℝ) ^ 3)) / D +
      (-((π ^ 2 / (9 * (p : ℝ) ^ 3)) * (1 / 2 - δ) / ((p : ℝ) / 2 * D))) := by
    have h2eq : 2 * π ^ 2 / (9 * (p : ℝ) ^ 4) = (π ^ 2 / (9 * (p : ℝ) ^ 3)) / ((p : ℝ) / 2) := by
      field_simp [hp_pos.ne']
    rw [h2eq]
    have h1 : δ / D - (π ^ 2 / (9 * (p : ℝ) ^ 3)) / ((p : ℝ) / 2) =
        (δ - π ^ 2 / (9 * (p : ℝ) ^ 3)) / D +
        (π ^ 2 / (9 * (p : ℝ) ^ 3)) * (1 / D - 1 / ((p : ℝ) / 2)) := by ring
    have h2 : 1 / D - 1 / ((p : ℝ) / 2) = -(1 / 2 - δ) / ((p : ℝ) / 2 * D) := by
      field_simp [hD_pos.ne', hp_pos.ne']
      linarith only [hD_eq]
    rw [h1, h2]; ring
  rw [hdiff_eq]
  have ht1 : |(δ - π ^ 2 / (9 * (p : ℝ) ^ 3)) / D| ≤ 1200 * ((p : ℝ) ^ 5)⁻¹ := by
    rw [abs_div, abs_of_pos hD_pos]
    calc |δ - π ^ 2 / (9 * (p : ℝ) ^ 3)| / D
        ≤ (600 / (p : ℝ) ^ 4) / ((p : ℝ) / 2) :=
          div_le_div₀ (by positivity) hδ_asymp (by positivity) hD_ge
      _ = 1200 * ((p : ℝ) ^ 5)⁻¹ := by field_simp [hp_pos.ne']; ring
  have ht2 : |(π ^ 2 / (9 * (p : ℝ) ^ 3)) * (1 / 2 - δ) / ((p : ℝ) / 2 * D)| ≤ 10 * ((p : ℝ) ^ 5)⁻¹ := by
    have h12 : 0 ≤ 1 / 2 - δ := by linarith only [hδ_half]
    rw [abs_of_nonneg (by positivity)]
    have hden_ge : (p : ℝ) ^ 2 / 4 ≤ (p : ℝ) / 2 * D := by nlinarith only [hp_pos, hD_ge]
    have hnum_le : (π ^ 2 / (9 * (p : ℝ) ^ 3)) * (1 / 2 - δ) ≤ 1 / (p : ℝ) ^ 3 := by
      have h1 : π ^ 2 / (9 * (p : ℝ) ^ 3) ≤ 10 / (9 * (p : ℝ) ^ 3) :=
        div_le_div_of_nonneg_right hpi2 (by positivity)
      have h2 : 1 / 2 - δ ≤ 1 / 2 := by linarith only [hδ_pos]
      have h3 : (π ^ 2 / (9 * (p : ℝ) ^ 3)) * (1 / 2 - δ) ≤ (10 / (9 * (p : ℝ) ^ 3)) * (1 / 2) :=
        mul_le_mul h1 h2 h12 (by positivity)
      have h4 : (10 / (9 * (p : ℝ) ^ 3)) * (1 / 2) ≤ 1 / (p : ℝ) ^ 3 := by
        rw [show (10 / (9 * (p : ℝ) ^ 3)) * (1 / 2) = (5 / 9) / (p : ℝ) ^ 3 by ring]
        exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
      exact le_trans h3 h4
    calc (π ^ 2 / (9 * (p : ℝ) ^ 3)) * (1 / 2 - δ) / ((p : ℝ) / 2 * D)
        ≤ (1 / (p : ℝ) ^ 3) / ((p : ℝ) ^ 2 / 4) :=
          div_le_div₀ (by positivity) hnum_le (by positivity) hden_ge
      _ = 4 * ((p : ℝ) ^ 5)⁻¹ := by field_simp [hp_pos.ne']
      _ ≤ 10 * ((p : ℝ) ^ 5)⁻¹ := by
          have : 0 ≤ ((p : ℝ) ^ 5)⁻¹ := by positivity
          linarith only [this]
  have hadd := abs_add_le ((δ - π ^ 2 / (9 * (p : ℝ) ^ 3)) / D)
    (-((π ^ 2 / (9 * (p : ℝ) ^ 3)) * (1 / 2 - δ) / ((p : ℝ) / 2 * D)))
  rw [abs_neg] at hadd
  have hinv_nn : 0 ≤ ((p : ℝ) ^ 5)⁻¹ := by positivity
  linarith only [hadd, ht1, ht2, hinv_nn]

/-- Theorem III.4: as `p → ∞` through primes, with `n = 2p`,
`be(tgcd_{2p}) = 2π²/(9p⁴) + O(p^{-5}) = 32π²/(9n⁴) + O(n^{-5})`. -/
theorem thm_III_4 :
    Asymptotics.IsBigO (atTop ⊓ 𝓟 {p : ℕ | p.Prime})
        (fun p : ℕ => be (2 * p) (tgcd (2 * p) 1) - 2 * π ^ 2 / (9 * (p : ℝ) ^ 4))
        (fun p : ℕ => ((p : ℝ) ^ 5)⁻¹) ∧
      Asymptotics.IsBigO (atTop ⊓ 𝓟 {p : ℕ | p.Prime})
        (fun p : ℕ => be (2 * p) (tgcd (2 * p) 1) - 32 * π ^ 2 / (9 * ((2 * p : ℕ) : ℝ) ^ 4))
        (fun p : ℕ => (((2 * p : ℕ) : ℝ) ^ 5)⁻¹) := by
  have h1 : Asymptotics.IsBigO (atTop ⊓ 𝓟 {p : ℕ | p.Prime})
      (fun p : ℕ => be (2 * p) (tgcd (2 * p) 1) - 2 * π ^ 2 / (9 * (p : ℝ) ^ 4))
      (fun p : ℕ => ((p : ℝ) ^ 5)⁻¹) := by
    rw [Asymptotics.isBigO_iff]
    refine ⟨3000, ?_⟩
    rw [Filter.eventually_inf_principal]
    filter_upwards [Filter.eventually_ge_atTop 1000] with p hp1000 hp
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (a := ((p : ℝ) ^ 5)⁻¹) (by positivity)]
    exact be_two_mul_prime_asymptotic hp hp1000
  have h2 : Asymptotics.IsBigO (atTop ⊓ 𝓟 {p : ℕ | p.Prime})
      (fun p : ℕ => be (2 * p) (tgcd (2 * p) 1) - 32 * π ^ 2 / (9 * ((2 * p : ℕ) : ℝ) ^ 4))
      (fun p : ℕ => (((2 * p : ℕ) : ℝ) ^ 5)⁻¹) := by
    rw [Asymptotics.isBigO_iff]
    refine ⟨96000, ?_⟩
    rw [Filter.eventually_inf_principal]
    filter_upwards [Filter.eventually_ge_atTop 1000] with p hp1000 hp
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (a := (((2 * p : ℕ) : ℝ) ^ 5)⁻¹) (by positivity)]
    have heq1 : 32 * π ^ 2 / (9 * ((2 * p : ℕ) : ℝ) ^ 4) = 2 * π ^ 2 / (9 * (p : ℝ) ^ 4) := by
      push_cast; ring
    have heq2 : 96000 * (((2 * p : ℕ) : ℝ) ^ 5)⁻¹ = 3000 * ((p : ℝ) ^ 5)⁻¹ := by
      push_cast
      have hp0 : (p : ℝ) ≠ 0 := by positivity
      field_simp [hp0]; norm_num
    rw [heq1, heq2]
    exact be_two_mul_prime_asymptotic hp hp1000
  exact ⟨h1, h2⟩

/-- Part III on Problem 8: the trimmed gcd polynomials are never exact for `n ≥ 3`, `k ≥ 1` (but are
exact at `n = 2`), and `be(tgcd_n^(k)) = O(1/n)` fails for every `k ≥ 1`. -/
theorem problem8_negative :
    (∀ n k : ℕ, 3 ≤ n → 1 ≤ k → tgcd n k ∉ exactSet n) ∧ (∀ k : ℕ, tgcd 2 k ∈ exactSet 2) ∧
      ∀ k : ℕ, 1 ≤ k →
        ¬ Asymptotics.IsBigO atTop (fun n : ℕ => be n (tgcd n k)) (fun n : ℕ => (1 : ℝ) / n) := by
  refine ⟨fun n k hn hk => (cor_II_4_1 n k hn hk).2.2, fun k => (cor_II_4_1_edges k).2.1, ?_⟩
  intro k hk hO
  obtain ⟨c, hc_pos, hfreq⟩ := thm_III_3_limsup k hk
  rw [Asymptotics.isBigO_iff] at hO
  obtain ⟨C, hC⟩ := hO
  rw [Filter.eventually_atTop] at hC
  obtain ⟨N, hN⟩ := hC
  rw [Filter.frequently_atTop] at hfreq
  obtain ⟨n, hn_ge, hn_gt⟩ := hfreq (max N (Nat.ceil (max C 1 / c) + 1))
  have h1 := hN n (le_trans (le_max_left _ _) hn_ge)
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at h1
  have hn_pos : (0 : ℝ) < n := by
    have : 1 ≤ n := le_trans (by omega) (le_trans (le_max_right _ _) hn_ge)
    exact_mod_cast this
  have hbe_pos : 0 < be n (tgcd n k) := lt_trans hc_pos hn_gt
  rw [abs_of_pos hbe_pos, abs_of_pos (by positivity : (0 : ℝ) < 1 / n)] at h1
  have hceil : max C 1 / c < (n : ℝ) := by
    have hlt : Nat.ceil (max C 1 / c) < n :=
      Nat.lt_of_succ_le (le_trans (le_max_right _ _) hn_ge)
    exact lt_of_le_of_lt (Nat.le_ceil _) (by exact_mod_cast hlt)
  have hCn : C * (1 / (n : ℝ)) < c := by
    have hC_le : C ≤ max C 1 := le_max_left _ _
    have hmul : max C 1 < (n : ℝ) * c := (div_lt_iff₀ hc_pos).mp hceil
    rw [mul_one_div, div_lt_iff₀ hn_pos]
    linarith only [hC_le, hmul]
  linarith only [h1, hCn, hn_gt]

end MandelRobinsBoundingErrorAndExactness
