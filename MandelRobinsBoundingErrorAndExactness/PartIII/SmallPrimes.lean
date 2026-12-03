/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import MandelRobinsBoundingErrorAndExactness.PartIII.ThmIII2Analytic

set_option autoImplicit false

/-!
# Part III: Small-Prime Certificates for Theorem III.2(ii), (ii) failure at 17/19, and (iv)

Uses `deltaR_four_mul_prime_other_gt` (which analytically clears every sector `r ∉ {3, 4p-3}`
for all primes `p ≥ 5`) together with certified Taylor point evaluations for the 11 remaining
sectors (`p = 3: r = 1, 5`; `p ∈ {5, 7, 11, 13, 17, 19, 23, 29, 31}: r = 3`) and a one-line
quadratic derivative upper bound on `δ_3` at `p = 17, 19` via Remark (i) (`cn_ge_il_sub_deltaR`).
-/

@[expose] public noncomputable section

namespace MandelRobinsBoundingErrorAndExactness

open Polynomial Real Filter Topology

/-! ## Generic certified `r = 3` lower bound for `p ≥ 7` -/

private lemma cert_r3_ge_p7 {p : ℕ} (hp : p.Prime) (hp7 : 7 ≤ p)
    {t c a0 a1 a2 a3 Ltan Utan2 Lcot0 U1 U2 U3 : ℝ}
    (ht0 : 0 < t) (ht1 : t < 1 / 2)
    (ha0 : (π + t) / 4 ≤ a0) (ha0_pi : a0 < π / 2)
    (ha1_pos : 0 < a1) (ha1 : a1 ≤ (3 * π - t) / (4 * p))
    (ha2_pos : 0 < a2) (ha2 : a2 ≤ (3 * π - t) / (2 * p))
    (ha3_pos : 0 < a3) (ha3 : a3 ≤ (3 * π - t) / p)
    (hLtan_cos : 0 < cosHi t) (hLtan : Ltan * cosHi t ≤ sinLo t) (hLtan_nn : 0 ≤ Ltan)
    (hUtan2_cos : 0 < cosLo (t / 2)) (hUtan2 : sinHi (t / 2) ≤ Utan2 * cosLo (t / 2))
    (hLcot0_sin : 0 < sinHi a0) (hLcot0 : Lcot0 * sinHi a0 ≤ cosLo a0) (hLcot0_nn : 0 ≤ Lcot0)
    (hU1_sin : 0 < sinLo a1) (hU1 : cosHi a1 ≤ U1 * sinLo a1) (hU1_nn : 0 ≤ U1)
    (hU2_sin : 0 < sinLo a2) (hU2 : cosHi a2 ≤ U2 * sinLo a2) (hU2_nn : 0 ≤ U2)
    (hU3_sin : 0 < sinLo a3) (hU3 : cosHi a3 ≤ U3 * sinLo a3) (hU3_nn : 0 ≤ U3)
    (hfinal : c * ((p : ℝ) + 1) ≤ (1 / 2) * Ltan * (((p : ℝ) - 1) * (Lcot0 - Utan2) - U1 - U2 - 2 * U3)) :
    ((c * il (4 * p) (tgcd (4 * p) 1) : ℝ) : EReal) ≤ deltaR (4 * p) 1 3 := by
  have hp_pos : (0 : ℝ) < p := by positivity
  have hp7R : (7 : ℝ) ≤ p := by exact_mod_cast hp7
  have hcop3 : Nat.Coprime 3 (4 * p) :=
    (by decide : Nat.Coprime 3 4).mul_right ((Nat.coprime_primes Nat.prime_three hp).mpr (by omega))
  have hu_mem : (-t) ∈ Set.Ioo (-(π / 2)) (π / 2) :=
    ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩
  have hpt := deltaR_ge_of_coprime_point (4 * p) 1 3 (by omega) le_rfl hcop3 hu_mem
  have harg : (2 * π * (3 : ℕ) + 2 * (-t)) / ((4 * p : ℕ) : ℝ) = (π * (3 : ℕ) + (-t)) / (2 * p) := by
    push_cast; ring
  rw [harg, Real.tan_neg] at hpt
  rw [il_four_mul_prime hp (by omega)]
  -- Bound tan t ≥ Ltan
  have htan_ge : Ltan ≤ Real.tan t :=
    tan_ge_of_bounds (le_of_lt ht0) le_rfl (by linarith [Real.pi_gt_three]) hLtan_cos hLtan
  -- Bound cotSum (4*p) 1 ((3*π - t)/(2*p))
  have hcot_eq := cotSum_four_mul_prime_odd hp (by omega) (r := 3) (by decide) (-t)
  have h3arg : (π * (3 : ℕ) + (-t)) / 4 = -((π + t) / 4) + ((1 : ℕ) : ℝ) * π := by
    push_cast; ring
  have hmain_cot : Real.cot ((π * (3 : ℕ) + (-t)) / 4) = -Real.cot ((π + t) / 4) := by
    rw [h3arg, cot_add_nat_mul_pi, cot_neg]
  have hcot0_ge : Lcot0 ≤ Real.cot ((π + t) / 4) :=
    cot_ge_of_bounds (by linarith [Real.pi_pos]) ha0 ha0_pi hLcot0_sin hLcot0 hLcot0_nn
  have htan2_le : Real.tan (t / 2) ≤ Utan2 :=
    tan_le_of_bounds (by linarith) le_rfl (by linarith [Real.pi_gt_three]) hUtan2_cos hUtan2
  have hth_eq : (π * (3 : ℕ) + (-t)) / (2 * p) = (3 * π - t) / (2 * p) := by push_cast; ring
  have hth1_lt : (3 * π - t) / (4 * p) < π := by
    rw [div_lt_iff₀ (by positivity)]; nlinarith only [hp7R, ht0, Real.pi_pos]
  have hth2_lt : (3 * π - t) / (2 * p) < π := by
    rw [div_lt_iff₀ (by positivity)]; nlinarith only [hp7R, ht0, Real.pi_pos]
  have hth3_lt : (3 * π - t) / p < π := by
    rw [div_lt_iff₀ hp_pos]; nlinarith only [hp7R, ht0, Real.pi_pos]
  have hc1_le : Real.cot (((π * (3 : ℕ) + (-t)) / (2 * p)) / 2) ≤ U1 := by
    rw [show ((π * (3 : ℕ) + (-t)) / (2 * p)) / 2 = (3 * π - t) / (4 * p) by push_cast; ring]
    exact cot_le_of_bounds ha1_pos ha1 hth1_lt hU1_sin hU1 hU1_nn
  have hc2_le : Real.cot ((π * (3 : ℕ) + (-t)) / (2 * p)) ≤ U2 := by
    rw [hth_eq]
    exact cot_le_of_bounds ha2_pos ha2 hth2_lt hU2_sin hU2 hU2_nn
  have hc3_le : Real.cot (2 * ((π * (3 : ℕ) + (-t)) / (2 * p))) ≤ U3 := by
    rw [show 2 * ((π * (3 : ℕ) + (-t)) / (2 * p)) = (3 * π - t) / p by push_cast; field_simp [hp_pos.ne']; ring]
    exact cot_le_of_bounds ha3_pos ha3 hth3_lt hU3_sin hU3 hU3_nn
  have hH_le : cotSum (4 * p) 1 ((π * (3 : ℕ) + (-t)) / (2 * p)) ≤
      -(((p : ℝ) - 1) * (Lcot0 - Utan2) - U1 - U2 - 2 * U3) := by
    rw [hcot_eq, hmain_cot, neg_div, Real.tan_neg]
    nlinarith only [hp7R, hcot0_ge, htan2_le, hc1_le, hc2_le, hc3_le]
  have hval : c * ((p : ℝ) + 1) ≤
      (1 / 2) * (-Real.tan t * cotSum (4 * p) 1 ((π * (3 : ℕ) + (-t)) / (2 * p))) ∨ c ≤ 0 := by
    by_cases hc : c ≤ 0
    · exact Or.inr hc
    · left
      push Not at hc
      have hpos_br : 0 ≤ ((p : ℝ) - 1) * (Lcot0 - Utan2) - U1 - U2 - 2 * U3 := by
        by_contra hneg
        push Not at hneg
        have h1 : (1 / 2 : ℝ) * Ltan * (((p : ℝ) - 1) * (Lcot0 - Utan2) - U1 - U2 - 2 * U3) ≤ 0 := by
          nlinarith only [hLtan_nn, hneg]
        have h2 : 0 < c * ((p : ℝ) + 1) := by positivity
        linarith only [hfinal, h1, h2]
      have hneg_H : ((p : ℝ) - 1) * (Lcot0 - Utan2) - U1 - U2 - 2 * U3 ≤
          -cotSum (4 * p) 1 ((π * (3 : ℕ) + (-t)) / (2 * p)) := by linarith only [hH_le]
      have hmul_eq : Real.tan t * (-cotSum (4 * p) 1 ((π * (3 : ℕ) + (-t)) / (2 * p))) =
          -Real.tan t * cotSum (4 * p) 1 ((π * (3 : ℕ) + (-t)) / (2 * p)) := by ring
      have hmul : Ltan * (((p : ℝ) - 1) * (Lcot0 - Utan2) - U1 - U2 - 2 * U3) ≤
          Real.tan t * (-cotSum (4 * p) 1 ((π * (3 : ℕ) + (-t)) / (2 * p))) :=
        mul_le_mul htan_ge hneg_H hpos_br (le_trans hLtan_nn htan_ge)
      linarith only [hfinal, hmul, hmul_eq]
  rcases hval with hval | hc
  · exact le_trans (EReal.coe_le_coe_iff.mpr hval) hpt
  · have hle0 : c * ((p : ℝ) + 1) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hc (by positivity)
    exact le_trans (EReal.coe_le_coe_iff.mpr hle0) (deltaR_nonneg (4 * p) 1 3 (by omega) le_rfl)

/-- Combine `r = 3` certificate with `deltaR_four_mul_prime_other_gt` to prove `be > c` for any prime `p ≥ 5`. -/
private lemma be_gt_of_r3_cert {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) {c : ℝ}
    (hc_pos : 0 < c) (hc_le : c ≤ 184 / 100000)
    (hr3 : ((c * il (4 * p) (tgcd (4 * p) 1) : ℝ) : EReal) ≤ deltaR (4 * p) 1 3) :
    c < be (4 * p) (tgcd (4 * p) 1) := by
  have hcop3 : Nat.Coprime 3 (4 * p) :=
    (by decide : Nat.Coprime 3 4).mul_right ((Nat.coprime_primes Nat.prime_three hp).mpr (by omega))
  have hbe := be_gt_of_deltaR_ge (4 * p) 1 (by omega) le_rfl hc_pos (by linarith) (fun r => by
    by_cases h3 : r.1 = 3 ∨ r.1 = 4 * p - 3
    · rcases h3 with h3a | h3b
      · rwa [h3a]
      · rw [h3b, deltaR_symm (4 * p) 1 3 (by omega) le_rfl (by omega) (by omega) hcop3]
        exact hr3
    · push Not at h3
      have hgt := (deltaR_four_mul_prime_other_gt hp hp5 r h3.1 h3.2).1
      have hil_pos : 0 < il (4 * p) (tgcd (4 * p) 1) := by
        rw [il_four_mul_prime hp (by omega)]; positivity
      exact le_trans (by exact_mod_cast (by nlinarith :
        c * il (4 * p) (tgcd (4 * p) 1) ≤ (184 / 100000 : ℝ) * il (4 * p) (tgcd (4 * p) 1)))
        (le_of_lt hgt))
  have hstrict : c < c / (1 - c) := by
    rw [lt_div_iff₀ (by linarith)]; nlinarith
  linarith

/-! ## Individual small-prime certificates -/

private lemma be_p3 : (184 / 100000 : ℝ) < be (4 * 3) (tgcd (4 * 3) 1) := by
  have hp : Nat.Prime 3 := by decide
  have hbe := be_gt_of_deltaR_ge (4 * 3) 1 (by norm_num) le_rfl
    (c := 184 / 100000) (by norm_num) (by norm_num) (fun r => by
      rw [il_four_mul_prime hp le_rfl]
      by_cases hcop : Nat.Coprime r.1 (4 * 3)
      swap
      · have hnc := deltaR_four_mul_prime_noncoprime hp le_rfl hcop
        exact le_trans (by exact_mod_cast (by norm_num : (184 / 100000 : ℝ) * ((3 : ℝ) + 1) ≤ (3 : ℝ) - 1)) hnc
      -- Coprime r < 12 are r ∈ {1, 5, 7, 11}; by symmetry reduce to r ∈ {1, 5}
      have hcases : r.1 = 1 ∨ r.1 = 5 ∨ r.1 = 7 ∨ r.1 = 11 := by
        have hr := r.2
        interval_cases h : r.1 <;> simp_all [Nat.Coprime]
      have hr1 : (((184 / 100000 : ℝ) * ((3 : ℝ) + 1) : ℝ) : EReal) ≤ deltaR (4 * 3) 1 1 := by
        have hu_mem : (1 / 10 : ℝ) ∈ Set.Ioo (-(π / 2)) (π / 2) :=
          ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩
        have hpt := deltaR_ge_of_coprime_point (4 * 3) 1 1 (by norm_num) le_rfl (by decide) hu_mem
        have harg : (2 * π * (1 : ℕ) + 2 * (1 / 10 : ℝ)) / ((4 * 3 : ℕ) : ℝ) =
            (π * (1 : ℕ) + 1 / 10) / (2 * (3 : ℕ)) := by push_cast; ring
        rw [harg] at hpt
        have hcot_eq := cotSum_four_mul_prime_odd hp le_rfl (r := 1) (by decide) (1 / 10)
        set θ : ℝ := (π * (1 : ℕ) + 1 / 10) / (2 * (3 : ℕ))
        have hθ_pos : 0 < θ := by simp only [θ]; positivity
        have h2θ_lt : 2 * θ < π / 2 := by
          simp only [θ]; linarith [Real.pi_gt_d6, Real.pi_lt_d6]
        have hc1 : 0 < Real.cot (θ / 2) := by
          rw [Real.cot_eq_cos_div_sin]
          exact div_pos (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith⟩)
            (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos]))
        have hc2 : 0 < Real.cot θ := by
          rw [Real.cot_eq_cos_div_sin]
          exact div_pos (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith⟩)
            (Real.sin_pos_of_pos_of_lt_pi hθ_pos (by linarith [Real.pi_pos]))
        have hc3 : 0 < Real.cot (2 * θ) := by
          rw [Real.cot_eq_cos_div_sin]
          exact div_pos (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], h2θ_lt⟩)
            (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos]))
        have hcot0 : (1189 / 1250 : ℝ) ≤ Real.cot ((π * (1 : ℕ) + 1 / 10) / 4) :=
          cot_ge_of_bounds (by linarith [Real.pi_pos]) (t := 1013 / 1250)
            (by push_cast; linarith [Real.pi_lt_d6]) (by linarith [Real.pi_gt_d6])
            (by unfold sinHi; norm_num) (by unfold sinHi cosLo; norm_num) (by norm_num)
        have htan2 : Real.tan ((1 / 10 : ℝ) / 2) ≤ 501 / 10000 :=
          tan_le_of_bounds (by norm_num) le_rfl (by linarith [Real.pi_gt_three])
            (by unfold cosLo; norm_num) (by unfold sinHi cosLo; norm_num)
        have htan : (1 / 10 : ℝ) < Real.tan (1 / 10) :=
          lt_tan_of_mem_Ioo ⟨by norm_num, by linarith [Real.pi_gt_three]⟩
        have hval : (184 / 100000 : ℝ) * ((3 : ℝ) + 1) ≤
            (1 / 2) * (Real.tan (1 / 10) * cotSum (4 * 3) 1 ((π * (1 : ℕ) + 1 / 10) / (2 * (3 : ℕ)))) := by
          rw [hcot_eq]; push_cast; nlinarith
        exact le_trans (EReal.coe_le_coe_iff.mpr hval) hpt
      have hr5 : (((184 / 100000 : ℝ) * ((3 : ℝ) + 1) : ℝ) : EReal) ≤ deltaR (4 * 3) 1 5 := by
        have hu_mem : (-(8 / 100) : ℝ) ∈ Set.Ioo (-(π / 2)) (π / 2) :=
          ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩
        have hpt := deltaR_ge_of_coprime_point (4 * 3) 1 5 (by norm_num) le_rfl (by decide) hu_mem
        have harg : (2 * π * (5 : ℕ) + 2 * -(8 / 100 : ℝ)) / ((4 * 3 : ℕ) : ℝ) =
            (π * (5 : ℕ) + -(8 / 100)) / (2 * (3 : ℕ)) := by push_cast; ring
        rw [harg, Real.tan_neg] at hpt
        have hcot_eq := cotSum_four_mul_prime_odd hp le_rfl (r := 5) (by decide) (-(8 / 100))
        have h5arg : (π * (5 : ℕ) + -(8 / 100 : ℝ)) / 4 = (π - 8 / 100) / 4 + ((1 : ℕ) : ℝ) * π := by
          push_cast; ring
        have hcot0 : Real.cot ((π * (5 : ℕ) + -(8 / 100 : ℝ)) / 4) ≤ 10411 / 10000 := by
          rw [h5arg, cot_add_nat_mul_pi]
          exact cot_le_of_bounds (t := 7653 / 10000) (by norm_num)
            (by linarith [Real.pi_gt_d6]) (by linarith [Real.pi_gt_d6])
            (by unfold sinLo; norm_num) (by unfold cosHi sinLo; norm_num) (by norm_num)
        have htan2 : Real.tan ((8 / 100 : ℝ) / 2) ≤ 401 / 10000 :=
          tan_le_of_bounds (by norm_num) le_rfl (by linarith [Real.pi_gt_three])
            (by unfold cosLo; norm_num) (by unfold sinHi cosLo; norm_num)
        set x1 : ℝ := (π + 8 / 100) / 6
        have hθ_eq : (π * (5 : ℕ) + -(8 / 100 : ℝ)) / (2 * (3 : ℕ)) = π - x1 := by
          simp only [x1]; push_cast; ring
        have hc1 : Real.cot (((π * (5 : ℕ) + -(8 / 100 : ℝ)) / (2 * (3 : ℕ))) / 2) ≤ 172 / 625 := by
          rw [hθ_eq, show (π - x1) / 2 = π / 2 - x1 / 2 by ring, cot_pi_div_two_sub]
          exact tan_le_of_bounds (by simp only [x1]; positivity) (t := 537 / 2000)
            (by simp only [x1]; linarith [Real.pi_lt_d6]) (by linarith [Real.pi_gt_d6])
            (by unfold cosLo; norm_num) (by unfold sinHi cosLo; norm_num)
        have hc2 : (4199 / 2500 : ℝ) ≤ Real.cot x1 :=
          cot_ge_of_bounds (by simp only [x1]; positivity) (t := 537 / 1000)
            (by simp only [x1]; linarith [Real.pi_lt_d6]) (by linarith [Real.pi_gt_d6])
            (by unfold sinHi; norm_num) (by unfold sinHi cosLo; norm_num) (by norm_num)
        have hc3 : (2711 / 5000 : ℝ) ≤ Real.cot (2 * x1) :=
          cot_ge_of_bounds (by simp only [x1]; positivity) (t := 10739 / 10000)
            (by simp only [x1]; linarith [Real.pi_lt_d6]) (by linarith [Real.pi_gt_d6])
            (by unfold sinHi; norm_num) (by unfold sinHi cosLo; norm_num) (by norm_num)
        have htan : (801 / 10000 : ℝ) ≤ Real.tan (8 / 100) :=
          tan_ge_of_bounds (by norm_num) le_rfl (by linarith [Real.pi_gt_three])
            (by unfold cosHi; norm_num) (by unfold cosHi sinLo; norm_num)
        have hH_le : cotSum (4 * 3) 1 ((π * (5 : ℕ) + -(8 / 100)) / (2 * (3 : ℕ))) ≤
            2 * (10411 / 10000 + 401 / 10000) + 172 / 625 - 4199 / 2500 - 2 * (2711 / 5000) := by
          rw [hcot_eq, neg_div, Real.tan_neg]
          rw [show Real.cot ((π * (5 : ℕ) + -(8 / 100 : ℝ)) / (2 * (3 : ℕ))) = -Real.cot x1 by
            rw [hθ_eq, cot_pi_sub]]
          rw [show Real.cot (2 * ((π * (5 : ℕ) + -(8 / 100 : ℝ)) / (2 * (3 : ℕ)))) = -Real.cot (2 * x1) by
            rw [hθ_eq, show 2 * (π - x1) = 2 * π - 2 * x1 by ring, cot_two_pi_sub]]
          push_cast; linarith
        have hval : (184 / 100000 : ℝ) * ((3 : ℝ) + 1) ≤
            (1 / 2) * (-Real.tan (8 / 100) *
              cotSum (4 * 3) 1 ((π * (5 : ℕ) + -(8 / 100)) / (2 * (3 : ℕ)))) := by
          nlinarith
        exact le_trans (by exact_mod_cast hval) hpt
      rcases hcases with h1 | h5 | h7 | h11
      · rwa [h1]
      · rwa [h5]
      · rw [h7, show (7 : ℕ) = 4 * 3 - 5 by decide,
          deltaR_symm (4 * 3) 1 5 (by norm_num) le_rfl (by norm_num) (by norm_num) (by decide)]
        exact hr5
      · rw [h11, show (11 : ℕ) = 4 * 3 - 1 by decide,
          deltaR_symm (4 * 3) 1 1 (by norm_num) le_rfl (by norm_num) (by norm_num) (by decide)]
        exact hr1)
  have hstrict : (184 / 100000 : ℝ) < (184 / 100000 : ℝ) / (1 - 184 / 100000) := by norm_num
  linarith

private lemma be_p5 : (184 / 100000 : ℝ) < be (4 * 5) (tgcd (4 * 5) 1) := by
  have hp : Nat.Prime 5 := by decide
  refine be_gt_of_r3_cert hp le_rfl (by norm_num) le_rfl ?_
  rw [il_four_mul_prime hp (by norm_num)]
  have hu_mem : (-(1 / 10) : ℝ) ∈ Set.Ioo (-(π / 2)) (π / 2) :=
    ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩
  have hpt := deltaR_ge_of_coprime_point (4 * 5) 1 3 (by norm_num) le_rfl (by decide) hu_mem
  have harg : (2 * π * (3 : ℕ) + 2 * -(1 / 10 : ℝ)) / ((4 * 5 : ℕ) : ℝ) =
      (π * (3 : ℕ) + -(1 / 10)) / (2 * (5 : ℕ)) := by push_cast; ring
  rw [harg, Real.tan_neg] at hpt
  have hcot_eq := cotSum_four_mul_prime_odd hp (by norm_num) (r := 3) (by decide) (-(1 / 10))
  have h3arg : (π * (3 : ℕ) + -(1 / 10 : ℝ)) / 4 = -((π + 1 / 10) / 4) + ((1 : ℕ) : ℝ) * π := by
    push_cast; ring
  have hcot0 : (1189 / 1250 : ℝ) ≤ Real.cot ((π + 1 / 10) / 4) :=
    cot_ge_of_bounds (by linarith [Real.pi_pos]) (t := 1013 / 1250)
      (by linarith [Real.pi_lt_d6]) (by linarith [Real.pi_gt_d6])
      (by unfold sinHi; norm_num) (by unfold sinHi cosLo; norm_num) (by norm_num)
  have htan2 : Real.tan ((1 / 10 : ℝ) / 2) ≤ 501 / 10000 :=
    tan_le_of_bounds (by norm_num) le_rfl (by linarith [Real.pi_gt_three])
      (by unfold cosLo; norm_num) (by unfold sinHi cosLo; norm_num)
  have hc1 : Real.cot (((π * (3 : ℕ) + -(1 / 10 : ℝ)) / (2 * (5 : ℕ))) / 2) ≤ 9937 / 5000 :=
    cot_le_of_bounds (t := 2331 / 5000) (by norm_num) (by push_cast; linarith [Real.pi_gt_d6])
      (by push_cast; linarith [Real.pi_gt_d6])
      (by unfold sinLo; norm_num) (by unfold cosHi sinLo; norm_num) (by norm_num)
  have hc2 : Real.cot ((π * (3 : ℕ) + -(1 / 10 : ℝ)) / (2 * (5 : ℕ))) ≤ 7421 / 10000 :=
    cot_le_of_bounds (t := 2331 / 2500) (by norm_num) (by push_cast; linarith [Real.pi_gt_d6])
      (by push_cast; linarith [Real.pi_gt_d6])
      (by unfold sinLo; norm_num) (by unfold cosHi sinLo; norm_num) (by norm_num)
  have hc3 : Real.cot (2 * ((π * (3 : ℕ) + -(1 / 10 : ℝ)) / (2 * (5 : ℕ)))) ≤ 0 := by
    rw [Real.cot_eq_cos_div_sin]
    refine div_nonpos_of_nonpos_of_nonneg
      (Real.cos_nonpos_of_pi_div_two_le_of_le (by push_cast; linarith [Real.pi_gt_d6])
        (by push_cast; linarith [Real.pi_gt_d6]))
      (le_of_lt (Real.sin_pos_of_pos_of_lt_pi (by push_cast; linarith [Real.pi_gt_d6])
        (by push_cast; linarith [Real.pi_gt_d6])))
  have htan : (1003 / 10000 : ℝ) ≤ Real.tan (1 / 10) :=
    tan_ge_of_bounds (by norm_num) le_rfl (by linarith [Real.pi_gt_three])
      (by unfold cosHi; norm_num) (by unfold cosHi sinLo; norm_num)
  have hH_le : cotSum (4 * 5) 1 ((π * (3 : ℕ) + -(1 / 10)) / (2 * (5 : ℕ))) ≤
      -((5 - 1 : ℝ) * (1189 / 1250 - 501 / 10000) - 9937 / 5000 - 7421 / 10000) := by
    rw [hcot_eq, h3arg, cot_add_nat_mul_pi, cot_neg, neg_div, Real.tan_neg]
    push_cast; linarith
  have hval : (184 / 100000 : ℝ) * ((5 : ℝ) + 1) ≤
      (1 / 2) * (-Real.tan (1 / 10) *
        cotSum (4 * 5) 1 ((π * (3 : ℕ) + -(1 / 10)) / (2 * (5 : ℕ)))) := by
    nlinarith
  exact le_trans (by exact_mod_cast hval) hpt

private lemma be_p7 : (184 / 100000 : ℝ) < be (4 * 7) (tgcd (4 * 7) 1) := by
  have hp : Nat.Prime 7 := by decide
  refine be_gt_of_r3_cert hp (by norm_num) (by norm_num) le_rfl ?_
  exact cert_r3_ge_p7 hp le_rfl (t := 1 / 10) (c := 184 / 100000)
    (a0 := 1013 / 1250) (a1 := 333 / 1000) (a2 := 333 / 500) (a3 := 13321 / 10000)
    (Ltan := 1003 / 10000) (Utan2 := 501 / 10000) (Lcot0 := 1189 / 1250)
    (U1 := 1807 / 625) (U2 := 12727 / 10000) (U3 := 1217 / 5000)
    (by norm_num) (by norm_num)
    (by linarith [Real.pi_lt_d6]) (by linarith [Real.pi_gt_d6])
    (by norm_num) (by push_cast; linarith [Real.pi_gt_d6])
    (by norm_num) (by push_cast; linarith [Real.pi_gt_d6])
    (by norm_num) (by push_cast; linarith [Real.pi_gt_d6])
    (by unfold cosHi; norm_num) (by unfold cosHi sinLo; norm_num) (by norm_num)
    (by unfold cosLo; norm_num) (by unfold sinHi cosLo; norm_num)
    (by unfold sinHi; norm_num) (by unfold sinHi cosLo; norm_num) (by norm_num)
    (by unfold sinLo; norm_num) (by unfold cosHi sinLo; norm_num) (by norm_num)
    (by unfold sinLo; norm_num) (by unfold cosHi sinLo; norm_num) (by norm_num)
    (by unfold sinLo; norm_num) (by unfold cosHi sinLo; norm_num) (by norm_num)
    (by norm_num)

private lemma be_p11 : (184 / 100000 : ℝ) < be (4 * 11) (tgcd (4 * 11) 1) := by
  have hp : Nat.Prime 11 := by decide
  refine be_gt_of_r3_cert hp (by norm_num) (by norm_num) le_rfl ?_
  exact cert_r3_ge_p7 hp (by norm_num) (t := 3 / 50) (c := 184 / 100000)
    (a0 := 2001 / 2500) (a1 := 133 / 625) (a2 := 266 / 625) (a3 := 8513 / 10000)
    (Ltan := 3 / 50) (Utan2 := 301 / 10000) (Lcot0 := 1213 / 1250)
    (U1 := 46281 / 10000) (U2 := 22061 / 10000) (U3 := 4381 / 5000)
    (by norm_num) (by norm_num)
    (by linarith [Real.pi_lt_d6]) (by linarith [Real.pi_gt_d6])
    (by norm_num) (by push_cast; linarith [Real.pi_gt_d6])
    (by norm_num) (by push_cast; linarith [Real.pi_gt_d6])
    (by norm_num) (by push_cast; linarith [Real.pi_gt_d6])
    (by unfold cosHi; norm_num) (by unfold cosHi sinLo; norm_num) (by norm_num)
    (by unfold cosLo; norm_num) (by unfold sinHi cosLo; norm_num)
    (by unfold sinHi; norm_num) (by unfold sinHi cosLo; norm_num) (by norm_num)
    (by unfold sinLo; norm_num) (by unfold cosHi sinLo; norm_num) (by norm_num)
    (by unfold sinLo; norm_num) (by unfold cosHi sinLo; norm_num) (by norm_num)
    (by unfold sinLo; norm_num) (by unfold cosHi sinLo; norm_num) (by norm_num)
    (by norm_num)

private lemma be_p13 : (184 / 100000 : ℝ) < be (4 * 13) (tgcd (4 * 13) 1) := by
  have hp : Nat.Prime 13 := by decide
  refine be_gt_of_r3_cert hp (by norm_num) (by norm_num) le_rfl ?_
  exact cert_r3_ge_p7 hp (by norm_num) (t := 31 / 500) (c := 184 / 100000)
    (a0 := 8009 / 10000) (a1 := 3601 / 20000) (a2 := 3601 / 10000) (a3 := 72021 / 100000)
    (Ltan := 6207 / 100000) (Utan2 := 3101 / 100000) (Lcot0 := 48473 / 50000)
    (U1 := 549387 / 100000) (U2 := 265593 / 100000) (U3 := 7123 / 6250)
    (by norm_num) (by norm_num)
    (by linarith [Real.pi_lt_d6]) (by linarith [Real.pi_gt_d6])
    (by norm_num) (by push_cast; linarith [Real.pi_gt_d6])
    (by norm_num) (by push_cast; linarith [Real.pi_gt_d6])
    (by norm_num) (by push_cast; linarith [Real.pi_gt_d6])
    (by unfold cosHi; norm_num) (by unfold cosHi sinLo; norm_num) (by norm_num)
    (by unfold cosLo; norm_num) (by unfold sinHi cosLo; norm_num)
    (by unfold sinHi; norm_num) (by unfold sinHi cosLo; norm_num) (by norm_num)
    (by unfold sinLo; norm_num) (by unfold cosHi sinLo; norm_num) (by norm_num)
    (by unfold sinLo; norm_num) (by unfold cosHi sinLo; norm_num) (by norm_num)
    (by unfold sinLo; norm_num) (by unfold cosHi sinLo; norm_num) (by norm_num)
    (by norm_num)

/-- Theorem III.2(ii): for each `p ∈ {3, 5, 7, 11, 13}`, `be(tgcd_{4p}) > 0.00184`. -/
theorem thm_III_2_ii (p : ℕ) (hp : p ∈ ({3, 5, 7, 11, 13} : Finset ℕ)) :
    (184 / 100000 : ℝ) < be (4 * p) (tgcd (4 * p) 1) := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · exact be_p3
  · exact be_p5
  · exact be_p7
  · exact be_p11
  · exact be_p13

private lemma be_p17_gt : (17 / 10000 : ℝ) < be (4 * 17) (tgcd (4 * 17) 1) := by
  have hp : Nat.Prime 17 := by decide
  refine be_gt_of_r3_cert hp (by norm_num) (by norm_num) (by norm_num) ?_
  exact cert_r3_ge_p7 hp (by norm_num) (t := 3 / 50) (c := 17 / 10000)
    (a0 := 2001 / 2500) (a1 := 1377 / 10000) (a2 := 1377 / 5000) (a3 := 1377 / 2500)
    (Ltan := 3 / 50) (Utan2 := 301 / 10000) (Lcot0 := 1213 / 1250)
    (U1 := 72163 / 10000) (U2 := 35389 / 10000) (U3 := 8141 / 5000)
    (by norm_num) (by norm_num)
    (by linarith [Real.pi_lt_d6]) (by linarith [Real.pi_gt_d6])
    (by norm_num) (by push_cast; linarith [Real.pi_gt_d6])
    (by norm_num) (by push_cast; linarith [Real.pi_gt_d6])
    (by norm_num) (by push_cast; linarith [Real.pi_gt_d6])
    (by unfold cosHi; norm_num) (by unfold cosHi sinLo; norm_num) (by norm_num)
    (by unfold cosLo; norm_num) (by unfold sinHi cosLo; norm_num)
    (by unfold sinHi; norm_num) (by unfold sinHi cosLo; norm_num) (by norm_num)
    (by unfold sinLo; norm_num) (by unfold cosHi sinLo; norm_num) (by norm_num)
    (by unfold sinLo; norm_num) (by unfold cosHi sinLo; norm_num) (by norm_num)
    (by unfold sinLo; norm_num) (by unfold cosHi sinLo; norm_num) (by norm_num)
    (by norm_num)

private lemma be_p19_gt : (17 / 10000 : ℝ) < be (4 * 19) (tgcd (4 * 19) 1) := by
  have hp : Nat.Prime 19 := by decide
  refine be_gt_of_r3_cert hp (by norm_num) (by norm_num) (by norm_num) ?_
  exact cert_r3_ge_p7 hp (by norm_num) (t := 3 / 50) (c := 17 / 10000)
    (a0 := 2001 / 2500) (a1 := 77 / 625) (a2 := 154 / 625) (a3 := 308 / 625)
    (Ltan := 3 / 50) (Utan2 := 301 / 10000) (Lcot0 := 1213 / 1250)
    (U1 := 40379 / 5000) (U2 := 497 / 125) (U3 := 18623 / 10000)
    (by norm_num) (by norm_num)
    (by linarith [Real.pi_lt_d6]) (by linarith [Real.pi_gt_d6])
    (by norm_num) (by push_cast; linarith [Real.pi_gt_d6])
    (by norm_num) (by push_cast; linarith [Real.pi_gt_d6])
    (by norm_num) (by push_cast; linarith [Real.pi_gt_d6])
    (by unfold cosHi; norm_num) (by unfold cosHi sinLo; norm_num) (by norm_num)
    (by unfold cosLo; norm_num) (by unfold sinHi cosLo; norm_num)
    (by unfold sinHi; norm_num) (by unfold sinHi cosLo; norm_num) (by norm_num)
    (by unfold sinLo; norm_num) (by unfold cosHi sinLo; norm_num) (by norm_num)
    (by unfold sinLo; norm_num) (by unfold cosHi sinLo; norm_num) (by norm_num)
    (by unfold sinLo; norm_num) (by unfold cosHi sinLo; norm_num) (by norm_num)
    (by norm_num)

private lemma be_p23_gt : (17 / 10000 : ℝ) < be (4 * 23) (tgcd (4 * 23) 1) := by
  have hp : Nat.Prime 23 := by decide
  refine be_gt_of_r3_cert hp (by norm_num) (by norm_num) (by norm_num) ?_
  exact cert_r3_ge_p7 hp (by norm_num) (t := 3 / 50) (c := 17 / 10000)
    (a0 := 2001 / 2500) (a1 := 1017 / 10000) (a2 := 407 / 2000) (a3 := 4071 / 10000)
    (Ltan := 3 / 50) (Utan2 := 301 / 10000) (Lcot0 := 1213 / 1250)
    (U1 := 9799 / 1000) (U2 := 2423 / 500) (U3 := 2899 / 1250)
    (by norm_num) (by norm_num)
    (by linarith [Real.pi_lt_d6]) (by linarith [Real.pi_gt_d6])
    (by norm_num) (by push_cast; linarith [Real.pi_gt_d6])
    (by norm_num) (by push_cast; linarith [Real.pi_gt_d6])
    (by norm_num) (by push_cast; linarith [Real.pi_gt_d6])
    (by unfold cosHi; norm_num) (by unfold cosHi sinLo; norm_num) (by norm_num)
    (by unfold cosLo; norm_num) (by unfold sinHi cosLo; norm_num)
    (by unfold sinHi; norm_num) (by unfold sinHi cosLo; norm_num) (by norm_num)
    (by unfold sinLo; norm_num) (by unfold cosHi sinLo; norm_num) (by norm_num)
    (by unfold sinLo; norm_num) (by unfold cosHi sinLo; norm_num) (by norm_num)
    (by unfold sinLo; norm_num) (by unfold cosHi sinLo; norm_num) (by norm_num)
    (by norm_num)

private lemma be_p29_gt : (17 / 10000 : ℝ) < be (4 * 29) (tgcd (4 * 29) 1) := by
  have hp : Nat.Prime 29 := by decide
  refine be_gt_of_r3_cert hp (by norm_num) (by norm_num) (by norm_num) ?_
  exact cert_r3_ge_p7 hp (by norm_num) (t := 3 / 50) (c := 17 / 10000)
    (a0 := 2001 / 2500) (a1 := 807 / 10000) (a2 := 807 / 5000) (a3 := 3229 / 10000)
    (Ltan := 3 / 50) (Utan2 := 301 / 10000) (Lcot0 := 1213 / 1250)
    (U1 := 123647 / 10000) (U2 := 61419 / 10000) (U3 := 14943 / 5000)
    (by norm_num) (by norm_num)
    (by linarith [Real.pi_lt_d6]) (by linarith [Real.pi_gt_d6])
    (by norm_num) (by push_cast; linarith [Real.pi_gt_d6])
    (by norm_num) (by push_cast; linarith [Real.pi_gt_d6])
    (by norm_num) (by push_cast; linarith [Real.pi_gt_d6])
    (by unfold cosHi; norm_num) (by unfold cosHi sinLo; norm_num) (by norm_num)
    (by unfold cosLo; norm_num) (by unfold sinHi cosLo; norm_num)
    (by unfold sinHi; norm_num) (by unfold sinHi cosLo; norm_num) (by norm_num)
    (by unfold sinLo; norm_num) (by unfold cosHi sinLo; norm_num) (by norm_num)
    (by unfold sinLo; norm_num) (by unfold cosHi sinLo; norm_num) (by norm_num)
    (by unfold sinLo; norm_num) (by unfold cosHi sinLo; norm_num) (by norm_num)
    (by norm_num)

private lemma be_p31_gt : (17 / 10000 : ℝ) < be (4 * 31) (tgcd (4 * 31) 1) := by
  have hp : Nat.Prime 31 := by decide
  refine be_gt_of_r3_cert hp (by norm_num) (by norm_num) (by norm_num) ?_
  exact cert_r3_ge_p7 hp (by norm_num) (t := 3 / 50) (c := 17 / 10000)
    (a0 := 2001 / 2500) (a1 := 151 / 2000) (a2 := 151 / 1000) (a3 := 151 / 500)
    (Ltan := 3 / 50) (Utan2 := 301 / 10000) (Lcot0 := 1213 / 1250)
    (U1 := 132199 / 10000) (U2 := 32861 / 5000) (U3 := 321 / 100)
    (by norm_num) (by norm_num)
    (by linarith [Real.pi_lt_d6]) (by linarith [Real.pi_gt_d6])
    (by norm_num) (by push_cast; linarith [Real.pi_gt_d6])
    (by norm_num) (by push_cast; linarith [Real.pi_gt_d6])
    (by norm_num) (by push_cast; linarith [Real.pi_gt_d6])
    (by unfold cosHi; norm_num) (by unfold cosHi sinLo; norm_num) (by norm_num)
    (by unfold cosLo; norm_num) (by unfold sinHi cosLo; norm_num)
    (by unfold sinHi; norm_num) (by unfold sinHi cosLo; norm_num) (by norm_num)
    (by unfold sinLo; norm_num) (by unfold cosHi sinLo; norm_num) (by norm_num)
    (by unfold sinLo; norm_num) (by unfold cosHi sinLo; norm_num) (by norm_num)
    (by unfold sinLo; norm_num) (by unfold cosHi sinLo; norm_num) (by norm_num)
    (by norm_num)

/-- Theorem III.2(iv): for every prime `3 ≤ p ≤ 31`, `be(tgcd_{4p}) > 0.0017`. -/
theorem thm_III_2_iv (p : ℕ) (hp : p.Prime) (h3 : 3 ≤ p) (h31 : p ≤ 31) :
    (17 / 10000 : ℝ) < be (4 * p) (tgcd (4 * p) 1) := by
  have hcases : p ∈ ({3, 5, 7, 11, 13} : Finset ℕ) ∨ p = 17 ∨ p = 19 ∨ p = 23 ∨ p = 29 ∨ p = 31 := by
    interval_cases p <;> first | exact absurd hp (by decide) | simp
  rcases hcases with hsmall | rfl | rfl | rfl | rfl | rfl
  · linarith [thm_III_2_ii p hsmall]
  · exact be_p17_gt
  · exact be_p19_gt
  · exact be_p23_gt
  · exact be_p29_gt
  · exact be_p31_gt

/-! ## Theorem III.2(ii) failure at `p = 17` and `p = 19` via Remark (i) (`cn_ge_il_sub_deltaR`) -/

private lemma H3_eq_explicit {p : ℕ} (hp : p.Prime) (hp17 : 17 ≤ p) (u : ℝ) :
    cotSum (4 * p) 1 ((2 * π * (3 : ℕ) + 2 * u) / ((4 * p : ℕ) : ℝ)) =
      ((p : ℝ) - 1) * (-Real.cot ((π - u) / 4) - Real.tan (u / 2)) +
        Real.cot ((3 * π + u) / (4 * p)) + Real.cot ((3 * π + u) / (2 * p)) +
        2 * Real.cot ((3 * π + u) / p) := by
  have hp_pos : (0 : ℝ) < p := by positivity
  have harg : (2 * π * (3 : ℕ) + 2 * u) / ((4 * p : ℕ) : ℝ) = (π * (3 : ℕ) + u) / (2 * p) := by
    push_cast; ring
  rw [harg, cotSum_four_mul_prime_odd hp (by omega) (r := 3) (by decide) u]
  have h3arg : (π * (3 : ℕ) + u) / 4 = -((π - u) / 4) + ((1 : ℕ) : ℝ) * π := by push_cast; ring
  rw [h3arg, cot_add_nat_mul_pi, cot_neg]
  have ha3 : 2 * ((π * (3 : ℕ) + u) / (2 * p)) = (3 * π + u) / p := by
    push_cast; field_simp [hp_pos.ne']
  have ha1 : ((π * (3 : ℕ) + u) / (2 * p)) / 2 = (3 * π + u) / (4 * p) := by push_cast; ring
  have ha2 : (π * (3 : ℕ) + u) / (2 * p) = (3 * π + u) / (2 * p) := by push_cast; ring
  rw [ha3, ha1, ha2]

private lemma H3_hasDerivAt {p : ℕ} (hp : p.Prime) (hp17 : 17 ≤ p) (C u : ℝ)
    (hu : u ∈ Set.Icc (-(14 / 100) : ℝ) 0) :
    HasDerivAt (fun x : ℝ => cotSum (4 * p) 1 ((2 * π * (3 : ℕ) + 2 * x) / ((4 * p : ℕ) : ℝ)) + C * x)
      (-(((p : ℝ) - 1) * (1 / (4 * Real.sin ((π - u) / 4) ^ 2) + 1 / (2 * Real.cos (u / 2) ^ 2)) +
        1 / (4 * p * Real.sin ((3 * π + u) / (4 * p)) ^ 2) +
        1 / (2 * p * Real.sin ((3 * π + u) / (2 * p)) ^ 2) +
        2 / (p * Real.sin ((3 * π + u) / p) ^ 2)) + C) u := by
  have hp_pos : (0 : ℝ) < p := by positivity
  have hp17R : (17 : ℝ) ≤ p := by exact_mod_cast hp17
  have hrew : (fun x : ℝ => cotSum (4 * p) 1 ((2 * π * (3 : ℕ) + 2 * x) / ((4 * p : ℕ) : ℝ)) + C * x) =
      fun x => ((p : ℝ) - 1) * (-Real.cot ((π - x) / 4) - Real.tan (x / 2)) +
        Real.cot ((3 * π + x) / (4 * p)) + Real.cot ((3 * π + x) / (2 * p)) +
        2 * Real.cot ((3 * π + x) / p) + C * x := by
    ext x; rw [H3_eq_explicit hp hp17 x]
  rw [hrew]
  have hcot_d : ∀ y : ℝ, Real.sin y ≠ 0 → HasDerivAt Real.cot (-(1 / Real.sin y ^ 2)) y := by
    intro y hy
    have hcr : Real.cot = fun z => Real.cos z / Real.sin z := by ext z; exact Real.cot_eq_cos_div_sin z
    rw [hcr]
    refine ((Real.hasDerivAt_cos y).div (Real.hasDerivAt_sin y) hy).congr_deriv ?_
    have hsc := Real.sin_sq_add_cos_sq y
    field_simp [hy]; linarith only [hsc]
  have hs0 : Real.sin ((π - u) / 4) ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi (by linarith only [hu.2, Real.pi_gt_three])
      (by linarith only [hu.1, Real.pi_gt_three])).ne'
  have hc0 : Real.cos (u / 2) ≠ 0 :=
    (Real.cos_pos_of_mem_Ioo ⟨by linarith only [hu.1, Real.pi_gt_three],
      by linarith only [hu.2, Real.pi_gt_three]⟩).ne'
  have hs1 : Real.sin ((3 * π + u) / (4 * p)) ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi (div_pos (by linarith only [hu.1, Real.pi_gt_three]) (by positivity))
      (by rw [div_lt_iff₀ (by positivity)]; nlinarith only [hp17R, hu.2, Real.pi_gt_three])).ne'
  have hs2 : Real.sin ((3 * π + u) / (2 * p)) ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi (div_pos (by linarith only [hu.1, Real.pi_gt_three]) (by positivity))
      (by rw [div_lt_iff₀ (by positivity)]; nlinarith only [hp17R, hu.2, Real.pi_gt_three])).ne'
  have hs3 : Real.sin ((3 * π + u) / p) ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi (div_pos (by linarith only [hu.1, Real.pi_gt_three]) hp_pos)
      (by rw [div_lt_iff₀ hp_pos]; nlinarith only [hp17R, hu.2, Real.pi_gt_three])).ne'
  have hd0 : HasDerivAt (fun x : ℝ => -Real.cot ((π - x) / 4))
      (-(1 / (4 * Real.sin ((π - u) / 4) ^ 2))) u := by
    have hl : HasDerivAt (fun x : ℝ => (π - x) / 4) (-(1 / 4)) u := by
      have := ((hasDerivAt_id' u).const_sub π).div_const 4
      exact this.congr_deriv (by ring)
    have hc : HasDerivAt (Real.cot ∘ fun x : ℝ => (π - x) / 4)
        (-(1 / Real.sin ((π - u) / 4) ^ 2) * -(1 / 4)) u := HasDerivAt.comp u (hcot_d _ hs0) hl
    exact hc.neg.congr_deriv (by ring)
  have hdt : HasDerivAt (fun x : ℝ => Real.tan (x / 2)) (1 / (2 * Real.cos (u / 2) ^ 2)) u := by
    have hl : HasDerivAt (fun x : ℝ => x / 2) (1 / 2) u := by
      simpa using (hasDerivAt_id' u).div_const 2
    have hc : HasDerivAt (Real.tan ∘ fun x : ℝ => x / 2)
        ((1 / Real.cos (u / 2) ^ 2) * (1 / 2)) u := HasDerivAt.comp u (Real.hasDerivAt_tan hc0) hl
    exact hc.congr_deriv (by ring)
  have hd1 : HasDerivAt (fun x : ℝ => Real.cot ((3 * π + x) / (4 * p)))
      (-(1 / (4 * p * Real.sin ((3 * π + u) / (4 * p)) ^ 2))) u := by
    have hl : HasDerivAt (fun x : ℝ => (3 * π + x) / (4 * p)) (1 / (4 * p)) u := by
      simpa using ((hasDerivAt_id' u).const_add (3 * π)).div_const (4 * (p : ℝ))
    have hc : HasDerivAt (Real.cot ∘ fun x : ℝ => (3 * π + x) / (4 * p))
        (-(1 / Real.sin ((3 * π + u) / (4 * p)) ^ 2) * (1 / (4 * p))) u :=
      HasDerivAt.comp u (hcot_d _ hs1) hl
    exact hc.congr_deriv (by ring)
  have hd2 : HasDerivAt (fun x : ℝ => Real.cot ((3 * π + x) / (2 * p)))
      (-(1 / (2 * p * Real.sin ((3 * π + u) / (2 * p)) ^ 2))) u := by
    have hl : HasDerivAt (fun x : ℝ => (3 * π + x) / (2 * p)) (1 / (2 * p)) u := by
      simpa using ((hasDerivAt_id' u).const_add (3 * π)).div_const (2 * (p : ℝ))
    have hc : HasDerivAt (Real.cot ∘ fun x : ℝ => (3 * π + x) / (2 * p))
        (-(1 / Real.sin ((3 * π + u) / (2 * p)) ^ 2) * (1 / (2 * p))) u :=
      HasDerivAt.comp u (hcot_d _ hs2) hl
    exact hc.congr_deriv (by ring)
  have hd3 : HasDerivAt (fun x : ℝ => 2 * Real.cot ((3 * π + x) / p))
      (-(2 / (p * Real.sin ((3 * π + u) / p) ^ 2))) u := by
    have hl : HasDerivAt (fun x : ℝ => (3 * π + x) / p) (1 / p) u := by
      simpa using ((hasDerivAt_id' u).const_add (3 * π)).div_const (p : ℝ)
    have hc : HasDerivAt (Real.cot ∘ fun x : ℝ => (3 * π + x) / p)
        (-(1 / Real.sin ((3 * π + u) / p) ^ 2) * (1 / p)) u :=
      HasDerivAt.comp u (hcot_d _ hs3) hl
    exact (hc.const_mul 2).congr_deriv (by ring)
  have hdC : HasDerivAt (fun x : ℝ => C * x) C u := by
    simpa using (hasDerivAt_id' u).const_mul C
  have hall := (((((hd0.sub hdt).const_mul ((p : ℝ) - 1)).add hd1).add hd2).add hd3).add hdC
  exact hall.congr_deriv (by ring)

/-- Generic 1-line quadratic upper bound on `δ_3` and `be(tgcd_{4p})` for `p ≥ 17`:
if `-H_3(0) ≤ A` and `-H_3'(u) ≥ C` on `[-0.14, 0]` with `0 < -A + 0.14 * C`, then
`δ_3 ≤ (101 / 800) * A^2 / C`, whence `be ≤ ...`. -/
private lemma be_le_of_r3_quad {p : ℕ} (hp : p.Prime) (hp17 : 17 ≤ p)
    {b0 b1 b2 b3 L1 L2 L3 A S0 S1 S2 S3 C : ℝ}
    (hb0 : (π + 14 / 100) / 4 ≤ b0) (hb0_pi : b0 < π / 2)
    (hb1 : 3 * π / (4 * p) ≤ b1) (hb1_pi : b1 < π / 2)
    (hb2 : 3 * π / (2 * p) ≤ b2) (hb2_pi : b2 < π / 2)
    (hb3 : 3 * π / p ≤ b3) (hb3_pi : b3 < π / 2)
    (hL1_sin : 0 < sinHi b1) (hL1 : L1 * sinHi b1 ≤ cosLo b1) (hL1_nn : 0 ≤ L1)
    (hL2_sin : 0 < sinHi b2) (hL2 : L2 * sinHi b2 ≤ cosLo b2) (hL2_nn : 0 ≤ L2)
    (hL3_sin : 0 < sinHi b3) (hL3 : L3 * sinHi b3 ≤ cosLo b3) (hL3_nn : 0 ≤ L3)
    (hA_def : ((p : ℝ) - 1) - L1 - L2 - 2 * L3 ≤ A) (hA_pos : 0 < A)
    (hS0 : sinHi b0 ≤ S0) (_hS0_pos : 0 < S0)
    (hS1 : sinHi b1 ≤ S1) (_hS1_pos : 0 < S1)
    (hS2 : sinHi b2 ≤ S2) (_hS2_pos : 0 < S2)
    (hS3 : sinHi b3 ≤ S3) (_hS3_pos : 0 < S3)
    (hC_le : C ≤ ((p : ℝ) - 1) * (1 / (4 * S0 ^ 2) + 1 / 2) +
      1 / (4 * p * S1 ^ 2) + 1 / (2 * p * S2 ^ 2) + 2 / (p * S3 ^ 2))
    (hC_pos : 0 < C) (hHneg14 : A < 14 / 100 * C)
    (hU_lt : (101 / 800 : ℝ) * A ^ 2 / C < (p : ℝ) + 1)
    (hbe_ok : ((101 / 800 : ℝ) * A ^ 2 / C) / (((p : ℝ) + 1) - (101 / 800 : ℝ) * A ^ 2 / C) ≤
      184 / 100000) :
    be (4 * p) (tgcd (4 * p) 1) ≤ 184 / 100000 := by
  have hp_pos : (0 : ℝ) < p := by positivity
  have hp17R : (17 : ℝ) ≤ p := by exact_mod_cast hp17
  have hcop3 : Nat.Coprime 3 (4 * p) :=
    (by decide : Nat.Coprime 3 4).mul_right ((Nat.coprime_primes Nat.prime_three hp).mpr (by omega))
  set H : ℝ → ℝ := fun u => cotSum (4 * p) 1 ((2 * π * (3 : ℕ) + 2 * u) / ((4 * p : ℕ) : ℝ))
  have hH_anti : StrictAntiOn H (Set.Icc (-(π / 2)) (π / 2)) :=
    cotSum_sector_strictAntiOn (4 * p) 1 3 (by omega) le_rfl hcop3
  have hH_eq : ∀ u : ℝ, H u = ((p : ℝ) - 1) * (-Real.cot ((π - u) / 4) - Real.tan (u / 2)) +
      Real.cot ((3 * π + u) / (4 * p)) + Real.cot ((3 * π + u) / (2 * p)) +
      2 * Real.cot ((3 * π + u) / p) := H3_eq_explicit hp hp17
  -- At u = 0: -H(0) ≤ A, and H(0) < 0
  have hH0_ge : -A ≤ H 0 := by
    rw [hH_eq 0, sub_zero, zero_div, Real.tan_zero, sub_zero, add_zero]
    have hcot4 : Real.cot (π / 4) = 1 := by
      rw [Real.cot_eq_cos_div_sin, Real.cos_pi_div_four, Real.sin_pi_div_four, div_self (by positivity)]
    have hc1 : L1 ≤ Real.cot (3 * π / (4 * p)) :=
      cot_ge_of_bounds (by positivity) hb1 hb1_pi hL1_sin hL1 hL1_nn
    have hc2 : L2 ≤ Real.cot (3 * π / (2 * p)) :=
      cot_ge_of_bounds (by positivity) hb2 hb2_pi hL2_sin hL2 hL2_nn
    have hc3 : L3 ≤ Real.cot (3 * π / p) :=
      cot_ge_of_bounds (by positivity) hb3 hb3_pi hL3_sin hL3 hL3_nn
    rw [hcot4]; linarith only [hA_def, hc1, hc2, hc3]
  have hH0_neg : H 0 < 0 := by
    rw [hH_eq 0, sub_zero, zero_div, Real.tan_zero, sub_zero, add_zero]
    have hcot4 : Real.cot (π / 4) = 1 := by
      rw [Real.cot_eq_cos_div_sin, Real.cos_pi_div_four, Real.sin_pi_div_four, div_self (by positivity)]
    have hc1 : Real.cot (3 * π / (4 * p)) < (3 * π / (4 * p))⁻¹ :=
      cot_lt_inv ⟨by positivity, by rw [div_lt_iff₀ (by positivity)]; nlinarith only [hp17R, Real.pi_pos]⟩
    have hc2 : Real.cot (3 * π / (2 * p)) < (3 * π / (2 * p))⁻¹ :=
      cot_lt_inv ⟨by positivity, by rw [div_lt_iff₀ (by positivity)]; nlinarith only [hp17R, Real.pi_pos]⟩
    have hc3 : Real.cot (3 * π / p) < (3 * π / p)⁻¹ :=
      cot_lt_inv ⟨by positivity, by rw [div_lt_iff₀ hp_pos]; nlinarith only [hp17R, Real.pi_pos]⟩
    have hsum : (3 * π / (4 * p))⁻¹ + (3 * π / (2 * p))⁻¹ + 2 * (3 * π / p)⁻¹ = 8 * p / (3 * π) := by
      field_simp [hp_pos.ne', Real.pi_ne_zero]; ring
    have h8lt : 8 * (p : ℝ) / (3 * π) < (p : ℝ) - 1 := by
      rw [div_lt_iff₀ (by positivity)]
      nlinarith only [hp17R, Real.pi_gt_d2]
    rw [hcot4]; linarith only [hc1, hc2, hc3, hsum, h8lt]
  -- Show u ↦ H u + C * u is antitone on [-0.14, 0] (i.e., deriv (H u + C * u) ≤ 0)
  have hH_anti_C : AntitoneOn (fun u : ℝ => H u + C * u) (Set.Icc (-(14 / 100)) 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
    · intro u hu; exact (H3_hasDerivAt hp hp17 C u hu).continuousAt.continuousWithinAt
    · intro u hu; exact (H3_hasDerivAt hp hp17 C u (interior_subset hu)).differentiableAt.differentiableWithinAt
    · intro u hu
      have hu' : u ∈ Set.Icc (-(14 / 100) : ℝ) 0 := interior_subset hu
      rw [(H3_hasDerivAt hp hp17 C u hu').deriv]
      have hsin_le : ∀ x b S : ℝ, 0 ≤ x → x ≤ b → b < π / 2 → sinHi b ≤ S → Real.sin x ≤ S := by
        intro x b S hx0 hxb hbpi hS
        have hmono : Real.sin x ≤ Real.sin b :=
          Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith only [hx0, Real.pi_pos]) (le_of_lt hbpi) hxb
        have htb : Real.sin b ≤ sinHi b := sin_le_taylor13 (le_trans hx0 hxb)
        linarith only [hmono, htb, hS]
      have hsin0_le : Real.sin ((π - u) / 4) ≤ S0 :=
        hsin_le _ b0 S0 (by linarith only [hu'.2, Real.pi_pos]) (by linarith only [hu'.1, hb0]) hb0_pi hS0
      have hsin1_le : Real.sin ((3 * π + u) / (4 * p)) ≤ S1 :=
        hsin_le _ b1 S1 (div_nonneg (by linarith only [hu'.1, Real.pi_gt_three]) (by positivity))
          (le_trans (div_le_div_of_nonneg_right (by linarith only [hu'.2]) (by positivity)) hb1) hb1_pi hS1
      have hsin2_le : Real.sin ((3 * π + u) / (2 * p)) ≤ S2 :=
        hsin_le _ b2 S2 (div_nonneg (by linarith only [hu'.1, Real.pi_gt_three]) (by positivity))
          (le_trans (div_le_div_of_nonneg_right (by linarith only [hu'.2]) (by positivity)) hb2) hb2_pi hS2
      have hsin3_le : Real.sin ((3 * π + u) / p) ≤ S3 :=
        hsin_le _ b3 S3 (div_nonneg (by linarith only [hu'.1, Real.pi_gt_three]) (by positivity))
          (le_trans (div_le_div_of_nonneg_right (by linarith only [hu'.2]) (by positivity)) hb3) hb3_pi hS3
      have hsin0_pos : 0 < Real.sin ((π - u) / 4) :=
        Real.sin_pos_of_pos_of_lt_pi (by linarith only [hu'.2, Real.pi_gt_three])
          (by linarith only [hu'.1, Real.pi_gt_three])
      have hsin1_pos : 0 < Real.sin ((3 * π + u) / (4 * p)) :=
        Real.sin_pos_of_pos_of_lt_pi (div_pos (by linarith only [hu'.1, Real.pi_gt_three]) (by positivity))
          (by rw [div_lt_iff₀ (by positivity)]; nlinarith only [hp17R, hu'.2, Real.pi_gt_three])
      have hsin2_pos : 0 < Real.sin ((3 * π + u) / (2 * p)) :=
        Real.sin_pos_of_pos_of_lt_pi (div_pos (by linarith only [hu'.1, Real.pi_gt_three]) (by positivity))
          (by rw [div_lt_iff₀ (by positivity)]; nlinarith only [hp17R, hu'.2, Real.pi_gt_three])
      have hsin3_pos : 0 < Real.sin ((3 * π + u) / p) :=
        Real.sin_pos_of_pos_of_lt_pi (div_pos (by linarith only [hu'.1, Real.pi_gt_three]) hp_pos)
          (by rw [div_lt_iff₀ hp_pos]; nlinarith only [hp17R, hu'.2, Real.pi_gt_three])
      have hcos_le1 : Real.cos (u / 2) ^ 2 ≤ 1 := Real.cos_sq_le_one (u / 2)
      have hcos_pos : 0 < Real.cos (u / 2) ^ 2 :=
        sq_pos_of_pos (Real.cos_pos_of_mem_Ioo ⟨by linarith only [hu'.1, Real.pi_gt_three],
          by linarith only [hu'.2, Real.pi_gt_three]⟩)
      have hsq0 : Real.sin ((π - u) / 4) ^ 2 ≤ S0 ^ 2 := by nlinarith only [hsin0_pos, hsin0_le]
      have hsq1 : Real.sin ((3 * π + u) / (4 * p)) ^ 2 ≤ S1 ^ 2 := by nlinarith only [hsin1_pos, hsin1_le]
      have hsq2 : Real.sin ((3 * π + u) / (2 * p)) ^ 2 ≤ S2 ^ 2 := by nlinarith only [hsin2_pos, hsin2_le]
      have hsq3 : Real.sin ((3 * π + u) / p) ^ 2 ≤ S3 ^ 2 := by nlinarith only [hsin3_pos, hsin3_le]
      have hd0_ge : 1 / (4 * S0 ^ 2) ≤ 1 / (4 * Real.sin ((π - u) / 4) ^ 2) :=
        one_div_le_one_div_of_le (by positivity) (by linarith only [hsq0])
      have hdt_ge : (1 / 2 : ℝ) ≤ 1 / (2 * Real.cos (u / 2) ^ 2) := by
        rw [div_le_div_iff₀ (by norm_num) (by positivity)]; linarith only [hcos_le1]
      have hd1_ge : 1 / (4 * p * S1 ^ 2) ≤ 1 / (4 * p * Real.sin ((3 * π + u) / (4 * p)) ^ 2) :=
        one_div_le_one_div_of_le (by positivity) (by nlinarith only [hp_pos, hsq1])
      have hd2_ge : 1 / (2 * p * S2 ^ 2) ≤ 1 / (2 * p * Real.sin ((3 * π + u) / (2 * p)) ^ 2) :=
        one_div_le_one_div_of_le (by positivity) (by nlinarith only [hp_pos, hsq2])
      have hd3_ge : 2 / (p * S3 ^ 2) ≤ 2 / (p * Real.sin ((3 * π + u) / p) ^ 2) :=
        div_le_div_of_nonneg_left (by norm_num) (by positivity) (by nlinarith only [hp_pos, hsq3])
      nlinarith only [hp17R, hC_le, hd0_ge, hdt_ge, hd1_ge, hd2_ge, hd3_ge]
  -- Deduce H(-0.14) > 0, hence H(-π/2) > 0 > H(π/2), and deltaR 3 ≤ (101/800) * A^2 / C!
  have hH_neg14 : 0 < H (-(14 / 100)) := by
    have h1 := hH_anti_C (a := -(14 / 100)) (b := 0) ⟨le_rfl, by norm_num⟩ ⟨by norm_num, le_rfl⟩ (by norm_num)
    dsimp only at h1
    linarith only [h1, hH0_ge, hHneg14]
  have hpos_end : 0 < cotSum (4 * p) 1 ((2 * π * (3 : ℕ) - π) / ((4 * p : ℕ) : ℝ)) := by
    have h1 := hH_anti (a := -(π / 2)) (b := -(14 / 100))
      ⟨le_rfl, by linarith only [Real.pi_pos]⟩
      ⟨by linarith only [Real.pi_gt_three], by linarith only [Real.pi_pos]⟩
      (by linarith only [Real.pi_gt_three])
    have heq : H (-(π / 2)) = cotSum (4 * p) 1 ((2 * π * (3 : ℕ) - π) / ((4 * p : ℕ) : ℝ)) := by
      simp only [H]; congr 1; ring
    linarith only [h1, hH_neg14, heq]
  have hneg_end : cotSum (4 * p) 1 ((2 * π * (3 : ℕ) + π) / ((4 * p : ℕ) : ℝ)) < 0 := by
    have h1 := hH_anti (a := 0) (b := π / 2)
      ⟨by linarith only [Real.pi_pos], by linarith only [Real.pi_pos]⟩
      ⟨by linarith only [Real.pi_pos], le_rfl⟩
      (by linarith only [Real.pi_pos])
    have heq : H (π / 2) = cotSum (4 * p) 1 ((2 * π * (3 : ℕ) + π) / ((4 * p : ℕ) : ℝ)) := by
      simp only [H]; congr 1; ring
    linarith only [h1, hH0_neg, heq]
  -- Upper bound deltaR (4*p) 1 3 ≤ (101/800) * A^2 / C
  have hδ_le : deltaR (4 * p) 1 3 ≤ (((101 / 800 : ℝ) * A ^ 2 / C : ℝ) : EReal) := by
    rw [deltaR_eq_coprime (4 * p) 1 3 (by omega) le_rfl hcop3]
    refine iSup₂_le fun u hu => ?_
    norm_cast
    change (1 / 2) * (Real.tan u * H u) ≤ (101 / 800 : ℝ) * A ^ 2 / C
    have hrhs_nn : 0 ≤ (101 / 800 : ℝ) * A ^ 2 / C := by positivity
    by_cases hu0 : 0 ≤ u
    · have htan_nn : 0 ≤ Real.tan u := by
        rw [Real.tan_eq_sin_div_cos]
        exact div_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hu0 (by linarith only [hu.2, Real.pi_pos]))
          (le_of_lt (Real.cos_pos_of_mem_Ioo hu))
      have hHu_le : H u ≤ 0 := by
        by_cases h0 : u = 0
        · rw [h0]; exact le_of_lt hH0_neg
        · exact le_of_lt (lt_trans (hH_anti (a := 0) (b := u)
            ⟨by linarith only [Real.pi_pos], by linarith only [Real.pi_pos]⟩
            ⟨le_of_lt hu.1, le_of_lt hu.2⟩ (lt_of_le_of_ne hu0 (Ne.symm h0))) hH0_neg)
      nlinarith only [hrhs_nn, htan_nn, hHu_le]
    · push Not at hu0
      by_cases hu14 : u ≤ -(14 / 100)
      · have hHu_nn : 0 ≤ H u := by
          by_cases heq : u = -(14 / 100)
          · rw [heq]; exact le_of_lt hH_neg14
          · exact le_of_lt (lt_trans hH_neg14 (hH_anti (a := u) (b := -(14 / 100))
              ⟨le_of_lt hu.1, le_of_lt hu.2⟩
              ⟨by linarith only [Real.pi_gt_three], by linarith only [Real.pi_pos]⟩
              (lt_of_le_of_ne hu14 heq)))
        have htan_neg : Real.tan u ≤ 0 := by
          rw [Real.tan_eq_sin_div_cos]
          exact div_nonpos_of_nonpos_of_nonneg
            (le_of_lt (Real.sin_neg_of_neg_of_neg_pi_lt hu0 (by linarith only [hu.1, Real.pi_pos])))
            (le_of_lt (Real.cos_pos_of_mem_Ioo hu))
        nlinarith only [hrhs_nn, htan_neg, hHu_nn]
      · push Not at hu14
        -- u ∈ (-0.14, 0): set t = -u ∈ (0, 0.14)
        set t := -u
        have ht_pos : 0 < t := by linarith only [hu0]
        have ht_lt : t < 14 / 100 := by linarith only [hu14]
        have htan_le : Real.tan t ≤ (101 / 100 : ℝ) * t := by
          have h1 := tan_le_div_of_mem_Ioo (x := t) ⟨ht_pos, by linarith only [ht_lt]⟩
          have h2 : t / (1 - t ^ 2 / 2) ≤ (101 / 100 : ℝ) * t := by
            rw [div_le_iff₀ (by nlinarith only [ht_pos, ht_lt])]; nlinarith only [ht_pos, ht_lt]
          linarith only [h1, h2]
        have hHu_ge : -A + C * t ≤ H u := by
          have h1 := hH_anti_C (a := u) (b := 0) ⟨le_of_lt hu14, le_of_lt hu0⟩ ⟨by norm_num, le_rfl⟩ (le_of_lt hu0)
          dsimp only at h1
          linarith only [h1, hH0_ge]
        by_cases hHpos : 0 ≤ H u
        · have htan_neg : Real.tan u ≤ 0 := by
            have : Real.tan u = -Real.tan t := by simp only [t, Real.tan_neg, neg_neg]
            rw [this]; linarith only [ht_pos, lt_tan_of_mem_Ioo ⟨ht_pos, by linarith only [ht_lt, Real.pi_gt_three]⟩]
          nlinarith only [hrhs_nn, htan_neg, hHpos]
        · push Not at hHpos
          have htan_u : -Real.tan u = Real.tan t := by simp only [t, Real.tan_neg]
          have hprod : Real.tan u * H u ≤ (101 / 100 : ℝ) * t * (A - C * t) := by
            have h1 : Real.tan u * H u = Real.tan t * (-H u) := by rw [← htan_u]; ring
            rw [h1]
            have h2 : 0 ≤ -H u := by linarith only [hHpos]
            have h3 : -H u ≤ A - C * t := by linarith only [hHu_ge]
            exact mul_le_mul htan_le h3 h2 (by positivity)
          have hquad : t * (A - C * t) ≤ A ^ 2 / (4 * C) := by
            rw [le_div_iff₀ (by positivity)]
            nlinarith only [sq_nonneg (2 * C * t - A)]
          have hfinal_step : (1 / 2) * ((101 / 100 : ℝ) * t * (A - C * t)) ≤ (101 / 800 : ℝ) * A ^ 2 / C := by
            have : (1 / 2) * ((101 / 100 : ℝ) * t * (A - C * t)) = (101 / 200 : ℝ) * (t * (A - C * t)) := by ring
            rw [this]
            calc (101 / 200 : ℝ) * (t * (A - C * t))
                ≤ (101 / 200 : ℝ) * (A ^ 2 / (4 * C)) := mul_le_mul_of_nonneg_left hquad (by norm_num)
              _ = (101 / 800 : ℝ) * A ^ 2 / C := by ring
          linarith only [hprod, hfinal_step]
  -- Apply cn_ge_il_sub_deltaR to conclude be ≤ 184/100000
  have hcn_ge := cn_ge_il_sub_deltaR (4 * p) 1 3 (by omega) le_rfl (by omega) hcop3 hpos_end hneg_end
  obtain ⟨_, hne_top, hne_bot⟩ := deltaR_attained_interior (4 * p) 1 3 (by omega) le_rfl hcop3 hpos_end hneg_end
  have hδ_toReal : (deltaR (4 * p) 1 3).toReal ≤ (101 / 800 : ℝ) * A ^ 2 / C := by
    rw [← EReal.coe_toReal hne_top hne_bot] at hδ_le
    exact_mod_cast hδ_le
  rw [il_four_mul_prime hp (by omega)] at hcn_ge
  set U := (101 / 800 : ℝ) * A ^ 2 / C
  have hcn_ge' : (p : ℝ) + 1 - U ≤ cn (4 * p) (tgcd (4 * p) 1) := by linarith only [hcn_ge, hδ_toReal]
  have hcn_pos : 0 < cn (4 * p) (tgcd (4 * p) 1) := by linarith only [hcn_ge', hU_lt]
  unfold be
  rw [il_four_mul_prime hp (by omega)]
  have hdiv : ((p : ℝ) + 1) / cn (4 * p) (tgcd (4 * p) 1) ≤ ((p : ℝ) + 1) / ((p : ℝ) + 1 - U) :=
    div_le_div_of_nonneg_left (by positivity) (by linarith only [hU_lt]) hcn_ge'
  have heq : ((p : ℝ) + 1) / ((p : ℝ) + 1 - U) - 1 = U / (((p : ℝ) + 1) - U) := by
    field_simp [(by linarith only [hU_lt] : (p : ℝ) + 1 - U ≠ 0)]; ring
  linarith only [hdiv, heq, hbe_ok]

/-- Theorem III.2(ii): the threshold `0.00184` is false at `p = 17` and `p = 19`. -/
theorem thm_III_2_ii_fails :
    be (4 * 17) (tgcd (4 * 17) 1) ≤ 184 / 100000 ∧
      be (4 * 19) (tgcd (4 * 19) 1) ≤ 184 / 100000 := by
  constructor
  · exact be_le_of_r3_quad (p := 17) (by decide) le_rfl
      (b0 := 2051 / 2500) (b1 := 693 / 5000) (b2 := 693 / 2500) (b3 := 693 / 1250)
      (L1 := 71687 / 10000) (L2 := 17573 / 5000) (L3 := 323 / 200) (A := 20867 / 10000)
      (S0 := 1463 / 2000) (S1 := 691 / 5000) (S2 := 2737 / 10000) (S3 := 1053 / 2000)
      (C := 853 / 50)
      (by linarith [Real.pi_lt_d6]) (by linarith [Real.pi_gt_d6])
      (by push_cast; linarith [Real.pi_lt_d6]) (by linarith [Real.pi_gt_d6])
      (by push_cast; linarith [Real.pi_lt_d6]) (by linarith [Real.pi_gt_d6])
      (by push_cast; linarith [Real.pi_lt_d6]) (by linarith [Real.pi_gt_d6])
      (by unfold sinHi; norm_num) (by unfold sinHi cosLo; norm_num) (by norm_num)
      (by unfold sinHi; norm_num) (by unfold sinHi cosLo; norm_num) (by norm_num)
      (by unfold sinHi; norm_num) (by unfold sinHi cosLo; norm_num) (by norm_num)
      (by norm_num) (by norm_num)
      (by unfold sinHi; norm_num) (by norm_num)
      (by unfold sinHi; norm_num) (by norm_num)
      (by unfold sinHi; norm_num) (by norm_num)
      (by unfold sinHi; norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact be_le_of_r3_quad (p := 19) (by decide) (by norm_num)
      (b0 := 2051 / 2500) (b1 := 1241 / 10000) (b2 := 2481 / 10000) (b3 := 4961 / 10000)
      (L1 := 40083 / 5000) (L2 := 1579 / 400) (L3 := 739 / 400) (A := 23409 / 10000)
      (S0 := 1463 / 2000) (S1 := 619 / 5000) (S2 := 307 / 1250) (S3 := 119 / 250)
      (C := 479 / 25)
      (by linarith [Real.pi_lt_d6]) (by linarith [Real.pi_gt_d6])
      (by push_cast; linarith [Real.pi_lt_d6]) (by linarith [Real.pi_gt_d6])
      (by push_cast; linarith [Real.pi_lt_d6]) (by linarith [Real.pi_gt_d6])
      (by push_cast; linarith [Real.pi_lt_d6]) (by linarith [Real.pi_gt_d6])
      (by unfold sinHi; norm_num) (by unfold sinHi cosLo; norm_num) (by norm_num)
      (by unfold sinHi; norm_num) (by unfold sinHi cosLo; norm_num) (by norm_num)
      (by unfold sinHi; norm_num) (by unfold sinHi cosLo; norm_num) (by norm_num)
      (by norm_num) (by norm_num)
      (by unfold sinHi; norm_num) (by norm_num)
      (by unfold sinHi; norm_num) (by norm_num)
      (by unfold sinHi; norm_num) (by norm_num)
      (by unfold sinHi; norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

end MandelRobinsBoundingErrorAndExactness
