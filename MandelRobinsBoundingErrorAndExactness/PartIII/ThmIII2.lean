/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import MandelRobinsBoundingErrorAndExactness.PartIII.ThmIII2Analytic
public import MandelRobinsBoundingErrorAndExactness.PartIII.SmallPrimes

set_option autoImplicit false

/-!
# Part III: Theorem III.2(i)+(ii), Exact Limit III.2(iii), and Limsup Consequence

Re-exports `thm_III_2_i`, `thm_III_2_ii`, `thm_III_2_ii_fails`, `thm_III_2_iv`, and proves
`thm_III_2_i_ii`, `thm_III_2_iii`, and `thm_III_2_limsup`.
-/

@[expose] public noncomputable section

namespace MandelRobinsBoundingErrorAndExactness

open Polynomial Real Filter Topology

/-- Theorem III.2, (i) with (ii): `be(tgcd_{4p}) > 0.00094` for every prime `p ≥ 3`. -/
theorem thm_III_2_i_ii (p : ℕ) (hp : p.Prime) (h3 : 3 ≤ p) :
    (94 / 100000 : ℝ) < be (4 * p) (tgcd (4 * p) 1) := by
  by_cases h17 : 17 ≤ p
  · exact (thm_III_2_i p hp h17).1
  · have hmem : p ∈ ({3, 5, 7, 11, 13} : Finset ℕ) := by
      interval_cases p <;> first | exact absurd hp (by decide) | simp
    linarith [thm_III_2_ii p hmem]

/-! ## Analysis of the limit function `g₃(u)` and `f₄(u) = tan(u) g₃(u)` -/

private def gThree (u : ℝ) : ℝ :=
  8 / (3 * π + u) - Real.cot ((π - u) / 4) - Real.tan (u / 2)

private def fFour (u : ℝ) : ℝ := Real.tan u * gThree u

private lemma gThree_hasDerivAt {u : ℝ} (hu : u ∈ Set.Icc (-(π / 2)) (π / 2)) :
    HasDerivAt gThree
      (-(8 / (3 * π + u) ^ 2 + 1 / (4 * Real.sin ((π - u) / 4) ^ 2) +
        1 / (2 * Real.cos (u / 2) ^ 2))) u := by
  have hden : 3 * π + u ≠ 0 := by linarith [hu.1, Real.pi_pos]
  have hsin : Real.sin ((π - u) / 4) ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi (by linarith [hu.2, Real.pi_pos])
      (by linarith [hu.1, Real.pi_pos])).ne'
  have hcos : Real.cos (u / 2) ≠ 0 :=
    (Real.cos_pos_of_mem_Ioo ⟨by linarith [hu.1, Real.pi_pos], by linarith [hu.2, Real.pi_pos]⟩).ne'
  have hd1 : HasDerivAt (fun x : ℝ => 8 / (3 * π + x)) (-(8 / (3 * π + u) ^ 2)) u := by
    have h1 := ((hasDerivAt_id' u).const_add (3 * π)).inv hden
    exact (h1.const_mul 8).congr_deriv (by ring)
  have hd2 : HasDerivAt (fun x : ℝ => Real.cot ((π - x) / 4))
      (1 / (4 * Real.sin ((π - u) / 4) ^ 2)) u := by
    have hcot : HasDerivAt Real.cot (-(1 / Real.sin ((π - u) / 4) ^ 2)) ((π - u) / 4) := by
      have hcr : Real.cot = fun z => Real.cos z / Real.sin z := by ext z; exact Real.cot_eq_cos_div_sin z
      rw [hcr]
      refine ((Real.hasDerivAt_cos _).div (Real.hasDerivAt_sin _) hsin).congr_deriv ?_
      have hsc := Real.sin_sq_add_cos_sq ((π - u) / 4)
      field_simp [hsin]; nlinarith [hsc]
    have hl : HasDerivAt (fun x : ℝ => (π - x) / 4) (-(1 / 4)) u := by
      have := ((hasDerivAt_id' u).const_sub π).div_const 4
      exact this.congr_deriv (by ring)
    have hc : HasDerivAt (Real.cot ∘ fun x : ℝ => (π - x) / 4)
        (-(1 / Real.sin ((π - u) / 4) ^ 2) * -(1 / 4)) u := HasDerivAt.comp u hcot hl
    exact hc.congr_deriv (by ring)
  have hd3 : HasDerivAt (fun x : ℝ => Real.tan (x / 2)) (1 / (2 * Real.cos (u / 2) ^ 2)) u := by
    have hl : HasDerivAt (fun x : ℝ => x / 2) (1 / 2) u := by
      simpa using (hasDerivAt_id' u).div_const 2
    have hc : HasDerivAt (Real.tan ∘ fun x : ℝ => x / 2)
        ((1 / Real.cos (u / 2) ^ 2) * (1 / 2)) u := HasDerivAt.comp u (Real.hasDerivAt_tan hcos) hl
    exact hc.congr_deriv (by ring)
  exact ((hd1.sub hd2).sub hd3).congr_deriv (by ring)

private lemma gThree_strictAntiOn : StrictAntiOn gThree (Set.Icc (-(π / 2)) (π / 2)) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc _ _)
  · intro u hu; exact (gThree_hasDerivAt hu).continuousAt.continuousWithinAt
  · intro u hu
    have hu' : u ∈ Set.Icc (-(π / 2)) (π / 2) := interior_subset hu
    rw [(gThree_hasDerivAt hu').deriv]
    have h1 : 0 < 8 / (3 * π + u) ^ 2 := by
      have : 0 < 3 * π + u := by linarith [hu'.1, Real.pi_pos]
      positivity
    have h2 : 0 ≤ 1 / (4 * Real.sin ((π - u) / 4) ^ 2) := by positivity
    have h3 : 0 ≤ 1 / (2 * Real.cos (u / 2) ^ 2) := by positivity
    linarith

private lemma gThree_zero_bounds : -(154 / 1000 : ℝ) < gThree 0 ∧ gThree 0 < -(150 / 1000 : ℝ) := by
  unfold gThree
  have hcot4 : Real.cot ((π - 0) / 4) = 1 := by
    rw [sub_zero, Real.cot_eq_cos_div_sin, Real.cos_pi_div_four, Real.sin_pi_div_four,
      div_self (by positivity)]
  rw [add_zero, zero_div, Real.tan_zero, hcot4, sub_zero]
  have hpi_lo : (314 / 100 : ℝ) < π := by linarith [Real.pi_gt_d2]
  have hpi_hi : π < 315 / 100 := by linarith [Real.pi_lt_d2]
  constructor
  · have : (846 / 1000 : ℝ) < 8 / (3 * π) := by rw [lt_div_iff₀ (by positivity)]; nlinarith
    linarith
  · have : 8 / (3 * π) < (850 / 1000 : ℝ) := by rw [div_lt_iff₀ (by positivity)]; nlinarith
    linarith

private lemma gThree_neg_03_gt : (15 / 100 : ℝ) < gThree (-(3 / 10)) := by
  unfold gThree
  have hpi_lo : (314 / 100 : ℝ) < π := by linarith [Real.pi_gt_d2]
  have hpi_hi : π < 315 / 100 := by linarith [Real.pi_lt_d2]
  have hcos : Real.cos (3 / 40 : ℝ) ≠ 0 :=
    (Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩).ne'
  have hcot_eq : Real.cot ((π - -(3 / 10 : ℝ)) / 4) = (1 - Real.tan (3 / 40)) / (1 + Real.tan (3 / 40)) := by
    have := cot_pi_div_four_add (x := 3 / 40) hcos
    convert this using 2; ring
  rw [hcot_eq, neg_div, Real.tan_neg, sub_neg_eq_add]
  have ht1 : (3 / 40 : ℝ) < Real.tan (3 / 40) := lt_tan_of_mem_Ioo ⟨by norm_num, by linarith⟩
  have ht2 : (3 / 20 : ℝ) < Real.tan (3 / 20) := lt_tan_of_mem_Ioo ⟨by norm_num, by linarith⟩
  have hdiv : (1 - Real.tan (3 / 40)) / (1 + Real.tan (3 / 40)) < (1 - 3 / 40 : ℝ) / (1 + 3 / 40) := by
    rw [div_lt_div_iff₀ (by linarith) (by norm_num)]; nlinarith
  have h8 : (8 / (3 * (315 / 100) - 3 / 10) : ℝ) < 8 / (3 * π + -(3 / 10)) := by
    rw [div_lt_div_iff₀ (by norm_num) (by linarith)]; nlinarith
  have hnum : (15 / 100 : ℝ) < 8 / (3 * (315 / 100) - 3 / 10) - (1 - 3 / 40) / (1 + 3 / 40) + 3 / 20 := by
    norm_num
  linarith

private lemma gThree_neg_016_pos : (0 : ℝ) < gThree (-(16 / 100)) := by
  unfold gThree
  have hpi_lo : (314 / 100 : ℝ) < π := by linarith [Real.pi_gt_d2]
  have hpi_hi : π < 315 / 100 := by linarith [Real.pi_lt_d2]
  have hcos : Real.cos (4 / 100 : ℝ) ≠ 0 :=
    (Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩).ne'
  have hcot_eq : Real.cot ((π - -(16 / 100 : ℝ)) / 4) = (1 - Real.tan (4 / 100)) / (1 + Real.tan (4 / 100)) := by
    have := cot_pi_div_four_add (x := 4 / 100) hcos
    convert this using 2; ring
  rw [hcot_eq, neg_div, Real.tan_neg, sub_neg_eq_add]
  have ht1 : (4 / 100 : ℝ) < Real.tan (4 / 100) := lt_tan_of_mem_Ioo ⟨by norm_num, by linarith⟩
  have ht2 : (8 / 100 : ℝ) < Real.tan (8 / 100) := lt_tan_of_mem_Ioo ⟨by norm_num, by linarith⟩
  have hdiv : (1 - Real.tan (4 / 100)) / (1 + Real.tan (4 / 100)) < (1 - 4 / 100 : ℝ) / (1 + 4 / 100) := by
    rw [div_lt_div_iff₀ (by linarith) (by norm_num)]; nlinarith
  have h8 : (8 / (3 * (315 / 100) - 16 / 100) : ℝ) < 8 / (3 * π + -(16 / 100)) := by
    rw [div_lt_div_iff₀ (by norm_num) (by linarith)]; nlinarith
  have hnum : (0 : ℝ) < 8 / (3 * (315 / 100) - 16 / 100) - (1 - 4 / 100) / (1 + 4 / 100) + 8 / 100 := by
    norm_num
  linarith

private lemma fFour_hasDerivAt {u : ℝ} (hu : u ∈ Set.Icc (-(16 / 100) : ℝ) 0) :
    HasDerivAt fFour
      (gThree u / Real.cos u ^ 2 - Real.tan u *
        (8 / (3 * π + u) ^ 2 + 1 / (4 * Real.sin ((π - u) / 4) ^ 2) +
          1 / (2 * Real.cos (u / 2) ^ 2))) u := by
  have huI : u ∈ Set.Icc (-(π / 2)) (π / 2) :=
    ⟨by linarith [hu.1, Real.pi_gt_three], by linarith [hu.2, Real.pi_pos]⟩
  have hcos : Real.cos u ≠ 0 :=
    (Real.cos_pos_of_mem_Ioo ⟨by linarith [hu.1, Real.pi_gt_three], by linarith [hu.2, Real.pi_pos]⟩).ne'
  have h1 := Real.hasDerivAt_tan hcos
  have h2 := gThree_hasDerivAt huI
  have hm := h1.mul h2
  exact hm.congr_deriv (by ring)

/-- Derivative of `fFour` is antitone on `[-0.16, 0]` (i.e. `fFour` is concave on `[-0.16, 0]`). -/
private lemma fFour_deriv_antitoneOn :
    AntitoneOn (fun u : ℝ => gThree u / Real.cos u ^ 2 - Real.tan u *
      (8 / (3 * π + u) ^ 2 + 1 / (4 * Real.sin ((π - u) / 4) ^ 2) +
        1 / (2 * Real.cos (u / 2) ^ 2))) (Set.Icc (-(16 / 100) : ℝ) 0) := by
  set g1 : ℝ → ℝ := fun u =>
    -(8 / (3 * π + u) ^ 2 + 1 / (4 * Real.sin ((π - u) / 4) ^ 2) + 1 / (2 * Real.cos (u / 2) ^ 2))
  set g2 : ℝ → ℝ := fun u =>
    16 / (3 * π + u) ^ 3 - Real.cos ((π - u) / 4) / (8 * Real.sin ((π - u) / 4) ^ 3) -
      Real.sin (u / 2) / (2 * Real.cos (u / 2) ^ 3)
  set f' : ℝ → ℝ := fun u => gThree u / Real.cos u ^ 2 + Real.tan u * g1 u
  have hrew_f' : (fun u : ℝ => gThree u / Real.cos u ^ 2 - Real.tan u *
      (8 / (3 * π + u) ^ 2 + 1 / (4 * Real.sin ((π - u) / 4) ^ 2) +
        1 / (2 * Real.cos (u / 2) ^ 2))) = f' := by
    ext u; simp only [f', g1]; ring
  rw [hrew_f']
  have hderiv : ∀ u ∈ Set.Icc (-(16 / 100) : ℝ) 0,
      HasDerivAt f' ((2 / Real.cos u ^ 2) * (Real.tan u * gThree u + g1 u) + Real.tan u * g2 u) u := by
    intro u hu
    have huI : u ∈ Set.Icc (-(π / 2)) (π / 2) :=
      ⟨by linarith [hu.1, Real.pi_gt_three], by linarith [hu.2, Real.pi_pos]⟩
    have hcos : Real.cos u ≠ 0 :=
      (Real.cos_pos_of_mem_Ioo ⟨by linarith [hu.1, Real.pi_gt_three], by linarith [hu.2, Real.pi_pos]⟩).ne'
    have hden : 3 * π + u ≠ 0 := by linarith [hu.1, Real.pi_gt_three]
    have hsin4 : Real.sin ((π - u) / 4) ≠ 0 :=
      (Real.sin_pos_of_pos_of_lt_pi (by linarith [hu.2, Real.pi_gt_three])
        (by linarith [hu.1, Real.pi_gt_three])).ne'
    have hcos2 : Real.cos (u / 2) ≠ 0 :=
      (Real.cos_pos_of_mem_Ioo ⟨by linarith [hu.1, Real.pi_gt_three], by linarith [hu.2, Real.pi_gt_three]⟩).ne'
    have hg0 : HasDerivAt gThree (g1 u) u := gThree_hasDerivAt huI
    have hcos_sq : HasDerivAt (fun x : ℝ => Real.cos x ^ 2) (-2 * Real.cos u * Real.sin u) u := by
      have := (Real.hasDerivAt_cos u).pow 2
      exact this.congr_deriv (by ring)
    have hterm1 : HasDerivAt (fun x : ℝ => gThree x / Real.cos x ^ 2)
        ((g1 u + 2 * Real.tan u * gThree u) / Real.cos u ^ 2) u := by
      have := hg0.div hcos_sq (pow_ne_zero 2 hcos)
      refine this.congr_deriv ?_
      rw [Real.tan_eq_sin_div_cos]
      field_simp [hcos]; ring
    have hg1_d : HasDerivAt g1 (g2 u) u := by
      have ha : HasDerivAt (fun x : ℝ => 8 / (3 * π + x) ^ 2) (-(16 / (3 * π + u) ^ 3)) u := by
        have h1 : HasDerivAt (fun x : ℝ => (3 * π + x) ^ 2) (2 * (3 * π + u)) u := by
          have := ((hasDerivAt_id' u).const_add (3 * π)).pow 2
          exact this.congr_deriv (by ring)
        exact ((h1.inv (pow_ne_zero 2 hden)).const_mul 8).congr_deriv (by field_simp [hden]; ring)
      have hb : HasDerivAt (fun x : ℝ => 1 / (4 * Real.sin ((π - x) / 4) ^ 2))
          (Real.cos ((π - u) / 4) / (8 * Real.sin ((π - u) / 4) ^ 3)) u := by
        have hl : HasDerivAt (fun x : ℝ => (π - x) / 4) (-(1 / 4)) u := by
          exact (((hasDerivAt_id' u).const_sub π).div_const 4).congr_deriv (by ring)
        have hs : HasDerivAt (Real.sin ∘ fun x : ℝ => (π - x) / 4)
            (Real.cos ((π - u) / 4) * -(1 / 4)) u :=
          HasDerivAt.comp u (Real.hasDerivAt_sin _) hl
        have hs2 : HasDerivAt (fun x : ℝ => 4 * Real.sin ((π - x) / 4) ^ 2)
            (-2 * Real.sin ((π - u) / 4) * Real.cos ((π - u) / 4)) u := by
          exact ((hs.pow 2).const_mul 4).congr_deriv (by norm_num; ring)
        have hne : 4 * Real.sin ((π - u) / 4) ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 hsin4)
        exact ((hasDerivAt_const u (1 : ℝ)).div hs2 hne).congr_deriv (by field_simp [hsin4]; ring)
      have hc : HasDerivAt (fun x : ℝ => 1 / (2 * Real.cos (x / 2) ^ 2))
          (Real.sin (u / 2) / (2 * Real.cos (u / 2) ^ 3)) u := by
        have hl : HasDerivAt (fun x : ℝ => x / 2) (1 / 2) u := by
          simpa using (hasDerivAt_id' u).div_const 2
        have hcs : HasDerivAt (Real.cos ∘ fun x : ℝ => x / 2) (-Real.sin (u / 2) * (1 / 2)) u :=
          HasDerivAt.comp u (Real.hasDerivAt_cos _) hl
        have hcs2 : HasDerivAt (fun x : ℝ => 2 * Real.cos (x / 2) ^ 2)
            (-2 * Real.cos (u / 2) * Real.sin (u / 2)) u := by
          exact ((hcs.pow 2).const_mul 2).congr_deriv (by norm_num; ring)
        have hne : 2 * Real.cos (u / 2) ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 hcos2)
        exact ((hasDerivAt_const u (1 : ℝ)).div hcs2 hne).congr_deriv (by field_simp [hcos2]; ring)
      have hall := ((ha.add hb).add hc).neg
      exact hall.congr_deriv (by simp only [g2]; ring)
    have hterm2 := (Real.hasDerivAt_tan hcos).mul hg1_d
    exact (hterm1.add hterm2).congr_deriv (by ring)
  apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
  · intro u hu; exact (hderiv u hu).continuousAt.continuousWithinAt
  · intro u hu; exact (hderiv u (interior_subset hu)).differentiableAt.differentiableWithinAt
  · intro u hu
    have hu' : u ∈ Set.Icc (-(16 / 100) : ℝ) 0 := interior_subset hu
    rw [(hderiv u hu').deriv]
    -- Show (2 / cos^2 u) * (tan u * g3 u + g1 u) + tan u * g2 u ≤ 0 on [-0.16, 0]
    have hpi_lo : (314 / 100 : ℝ) < π := by linarith [Real.pi_gt_d2]
    have hpi_hi : π < 315 / 100 := by linarith [Real.pi_lt_d2]
    -- 1. g1 u < -1 (since 1/(4 sin^2) > 0.25 and 1/(2 cos^2) ≥ 0.5 and ... in fact sin((π-u)/4) < 0.75 => 1/(4*0.75^2) > 0.44, + 0.5 + 0.08 > 1)
    have hsin4_pos : 0 < Real.sin ((π - u) / 4) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith [hu'.2]) (by linarith [hu'.1])
    have hsin4_le : Real.sin ((π - u) / 4) ≤ 8 / 10 := by
      have h1 : Real.sin ((π - u) / 4) ≤ Real.sin ((315 / 100 + 16 / 100) / 4) :=
        Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [hu'.2]) (by linarith) (by linarith [hu'.1])
      have h2 := sin_le_self_of_nonneg (x := (315 / 100 + 16 / 100 : ℝ) / 4) (by norm_num)
      have h3 := sin_le_taylor5 (x := (315 / 100 + 16 / 100 : ℝ) / 4) (by norm_num)
      linarith [show (315 / 100 + 16 / 100 : ℝ) / 4 - ((315 / 100 + 16 / 100) / 4) ^ 3 / 6 +
        ((315 / 100 + 16 / 100) / 4) ^ 5 / 120 ≤ 8 / 10 by norm_num]
    have hcos2_le1 : Real.cos (u / 2) ^ 2 ≤ 1 := Real.cos_sq_le_one _
    have hcos2_pos : 0 < Real.cos (u / 2) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [hu'.1], by linarith [hu'.2]⟩
    have hg1_lt : g1 u < -(95 / 100 : ℝ) := by
      simp only [g1]
      have h1 : (8 / 100 : ℝ) < 8 / (3 * π + u) ^ 2 := by
        rw [lt_div_iff₀ (by nlinarith only [hu'.1, hpi_lo])]; nlinarith only [hu'.1, hu'.2, hpi_lo, hpi_hi]
      have h2 : (39 / 100 : ℝ) < 1 / (4 * Real.sin ((π - u) / 4) ^ 2) := by
        rw [lt_div_iff₀ (by positivity)]; nlinarith
      have h3 : (1 / 2 : ℝ) ≤ 1 / (2 * Real.cos (u / 2) ^ 2) := by
        rw [div_le_div_iff₀ (by norm_num) (by positivity)]; linarith
      linarith
    -- 2. |tan u| ≤ 0.17 and |g3 u| ≤ 0.25, so tan u * g3 u ≤ 0.05
    have htan_nonpos : Real.tan u ≤ 0 := by
      have := strictMonoOn_tan_Ioo.monotoneOn ⟨by linarith [hu'.1], by linarith [hu'.2]⟩
        ⟨by linarith, by linarith⟩ hu'.2
      simpa [Real.tan_zero] using this
    have htan_ge : -(17 / 100 : ℝ) ≤ Real.tan u := by
      have h1 := strictMonoOn_tan_Ioo.monotoneOn ⟨by linarith, by linarith⟩
        ⟨by linarith [hu'.1], by linarith [hu'.2]⟩ hu'.1
      have h2 := tan_le_div_of_mem_Ioo (x := 16 / 100) ⟨by norm_num, by norm_num⟩
      rw [Real.tan_neg] at h1
      linarith [show (16 / 100 : ℝ) / (1 - (16 / 100 : ℝ) ^ 2 / 2) ≤ 17 / 100 by norm_num]
    have hg3_ge : -(16 / 100 : ℝ) ≤ gThree u := by
      have h1 := gThree_strictAntiOn.antitoneOn ⟨by linarith [hu'.1], by linarith [hu'.2]⟩
        ⟨by linarith, by linarith⟩ hu'.2
      linarith [gThree_zero_bounds.1]
    have hg3_le : gThree u ≤ 1 := by
      have h1 := gThree_strictAntiOn.antitoneOn ⟨by linarith, by linarith⟩
        ⟨by linarith [hu'.1], by linarith [hu'.2]⟩ hu'.1
      have hneg16 : gThree (-(16 / 100)) ≤ 1 := by
        unfold gThree
        have hcot_pos : 0 < Real.cot ((π - -(16 / 100 : ℝ)) / 4) := by
          rw [Real.cot_eq_cos_div_sin]
          exact div_pos (Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩)
            (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith))
        have htan_le : -Real.tan (-(16 / 100 : ℝ) / 2) ≤ 1 / 10 := by
          rw [neg_div, Real.tan_neg, neg_neg]
          have := tan_le_div_of_mem_Ioo (x := 8 / 100) ⟨by norm_num, by norm_num⟩
          linarith [show (8 / 100 : ℝ) / (1 - (8 / 100 : ℝ) ^ 2 / 2) ≤ 1 / 10 by norm_num]
        have h8 : 8 / (3 * π + -(16 / 100)) ≤ 9 / 10 := by
          rw [div_le_iff₀ (by linarith)]; linarith
        linarith
      linarith
    have htan_g3 : Real.tan u * gThree u ≤ 5 / 100 := by nlinarith
    -- 3. g2 u ≥ -1 (so since tan u ≤ 0 and -0.17 ≤ tan u, tan u * g2 u ≤ 0.17)
    have hg2_ge : -(1 : ℝ) ≤ g2 u := by
      simp only [g2]
      have h1 : 0 ≤ 16 / (3 * π + u) ^ 3 := by
        have : 0 < 3 * π + u := by linarith [hu'.1]
        positivity
      have hsin4_ge : (7 / 10 : ℝ) ≤ Real.sin ((π - u) / 4) := by
        have h1 : Real.sin (π / 4) ≤ Real.sin ((π - u) / 4) :=
          Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith [hu'.1]) (by linarith [hu'.2])
        rw [Real.sin_pi_div_four] at h1
        have hsq : (7 / 10 : ℝ) ≤ Real.sqrt 2 / 2 := by
          have : (49 / 100 : ℝ) ≤ 2 / 4 := by norm_num
          nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
        linarith
      have h2 : Real.cos ((π - u) / 4) / (8 * Real.sin ((π - u) / 4) ^ 3) ≤ 1 / 2 := by
        rw [div_le_iff₀ (by positivity)]
        have hc1 : Real.cos ((π - u) / 4) ≤ 1 := Real.cos_le_one _
        have hcube : (343 / 1000 : ℝ) ≤ Real.sin ((π - u) / 4) ^ 3 := by nlinarith
        linarith
      have h3 : Real.sin (u / 2) / (2 * Real.cos (u / 2) ^ 3) ≤ 0 := by
        refine div_nonpos_of_nonpos_of_nonneg ?_ (by positivity)
        have : Real.sin (u / 2) ≤ Real.sin 0 :=
          Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [hu'.1]) (by linarith) (by linarith [hu'.2])
        simpa using this
      linarith
    have hcos_pos : 0 < Real.cos u ^ 2 :=
      sq_pos_of_pos (Real.cos_pos_of_mem_Ioo ⟨by linarith [hu'.1], by linarith [hu'.2]⟩)
    have h2cos : (2 : ℝ) ≤ 2 / Real.cos u ^ 2 := by
      rw [le_div_iff₀ hcos_pos]; nlinarith [Real.cos_sq_le_one u]
    have hbr : Real.tan u * gThree u + g1 u ≤ -(9 / 10 : ℝ) := by linarith
    have hterm1_le : (2 / Real.cos u ^ 2) * (Real.tan u * gThree u + g1 u) ≤ -(18 / 10 : ℝ) := by
      nlinarith
    have hterm2_le : Real.tan u * g2 u ≤ 17 / 100 := by
      have : -(1 : ℝ) ≤ g2 u := hg2_ge
      nlinarith
    linarith

/-- Concavity tangent-line inequality: on `[-0.16, 0]`, `f₄(u) ≤ f₄(a) + f₄'(a) * (u - a)`. -/
private lemma fFour_le_tangent {a u : ℝ} (ha : a ∈ Set.Icc (-(16 / 100) : ℝ) 0)
    (hu : u ∈ Set.Icc (-(16 / 100) : ℝ) 0) :
    let fp := gThree a / Real.cos a ^ 2 - Real.tan a *
      (8 / (3 * π + a) ^ 2 + 1 / (4 * Real.sin ((π - a) / 4) ^ 2) + 1 / (2 * Real.cos (a / 2) ^ 2))
    fFour u ≤ fFour a + fp * (u - a) := by
  intro fp
  set h : ℝ → ℝ := fun x => fFour x - fFour a - fp * (x - a)
  have hh_deriv : ∀ x ∈ Set.Icc (-(16 / 100) : ℝ) 0,
      HasDerivAt h (gThree x / Real.cos x ^ 2 - Real.tan x *
        (8 / (3 * π + x) ^ 2 + 1 / (4 * Real.sin ((π - x) / 4) ^ 2) +
          1 / (2 * Real.cos (x / 2) ^ 2)) - fp) x := by
    intro x hx
    have h1 := fFour_hasDerivAt hx
    have h2 : HasDerivAt (fun y : ℝ => fp * (y - a)) fp x := by
      simpa using ((hasDerivAt_id' x).sub_const a).const_mul fp
    exact ((h1.sub_const (fFour a)).sub h2).congr_deriv (by ring)
  have hha : h a = 0 := by simp [h]
  rcases le_total a u with hau | hua
  · have hanti : AntitoneOn h (Set.Icc a 0) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
      · intro x hx
        exact (hh_deriv x ⟨le_trans ha.1 hx.1, hx.2⟩).continuousAt.continuousWithinAt
      · intro x hx
        have hx' : x ∈ Set.Icc (-(16 / 100) : ℝ) 0 := ⟨le_trans ha.1 (interior_subset hx).1, (interior_subset hx).2⟩
        exact (hh_deriv x hx').differentiableAt.differentiableWithinAt
      · intro x hx
        have hx' : x ∈ Set.Icc (-(16 / 100) : ℝ) 0 := ⟨le_trans ha.1 (interior_subset hx).1, (interior_subset hx).2⟩
        rw [(hh_deriv x hx').deriv]
        have := fFour_deriv_antitoneOn ha hx' (interior_subset hx).1
        linarith
    have hle := hanti ⟨le_rfl, ha.2⟩ ⟨hau, hu.2⟩ hau
    rw [hha] at hle; simp only [h] at hle; linarith
  · have hmono : MonotoneOn h (Set.Icc (-(16 / 100)) a) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      · intro x hx
        exact (hh_deriv x ⟨hx.1, le_trans hx.2 ha.2⟩).continuousAt.continuousWithinAt
      · intro x hx
        have hx' : x ∈ Set.Icc (-(16 / 100) : ℝ) 0 := ⟨(interior_subset hx).1, le_trans (interior_subset hx).2 ha.2⟩
        exact (hh_deriv x hx').differentiableAt.differentiableWithinAt
      · intro x hx
        have hx' : x ∈ Set.Icc (-(16 / 100) : ℝ) 0 := ⟨(interior_subset hx).1, le_trans (interior_subset hx).2 ha.2⟩
        rw [(hh_deriv x hx').deriv]
        have := fFour_deriv_antitoneOn hx' ha (interior_subset hx).2
        linarith
    have hle := hmono ⟨hu.1, hua⟩ ⟨ha.1, le_rfl⟩ hua
    rw [hha] at hle; simp only [h] at hle; linarith

/-- Attainment of `2 * deltaFour` on `Set.Ioc (-(π/2)) 0` (in fact on `Set.Icc (-0.16) 0`). -/
private lemma deltaFour_isGreatest :
    IsGreatest (fFour '' Set.Ioc (-(π / 2)) 0) (2 * deltaFour) ∧
      2 * deltaFour = sSup (fFour '' Set.Icc (-(16 / 100)) 0) := by
  have hcont : ContinuousOn fFour (Set.Icc (-(16 / 100)) 0) := by
    intro u hu; exact (fFour_hasDerivAt hu).continuousAt.continuousWithinAt
  have hne : (Set.Icc (-(16 / 100) : ℝ) 0).Nonempty := ⟨0, by norm_num, le_rfl⟩
  obtain ⟨u₀, hu₀_mem, hu₀_max⟩ := isCompact_Icc.exists_isMaxOn hne hcont
  have hu₀_Ioc : u₀ ∈ Set.Ioc (-(π / 2)) 0 := ⟨by linarith [hu₀_mem.1, Real.pi_gt_three], hu₀_mem.2⟩
  have hfu₀_nn : 0 ≤ fFour u₀ := by
    have h0 : fFour 0 ≤ fFour u₀ := hu₀_max ⟨by norm_num, le_rfl⟩
    simpa [fFour] using h0
  have hmax_all : ∀ u ∈ Set.Ioc (-(π / 2)) 0, fFour u ≤ fFour u₀ := by
    intro u hu
    by_cases hu16 : -(16 / 100 : ℝ) ≤ u
    · exact hu₀_max ⟨hu16, hu.2⟩
    · push Not at hu16
      have hg_pos : 0 < gThree u :=
        lt_trans gThree_neg_016_pos (gThree_strictAntiOn ⟨le_of_lt hu.1, by linarith [hu.2, Real.pi_pos]⟩
          ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_pos]⟩ hu16)
      have htan_neg : Real.tan u < 0 := by
        rw [Real.tan_eq_sin_div_cos]
        exact div_neg_of_neg_of_pos
          (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith) (by linarith [hu.1, Real.pi_pos]))
          (Real.cos_pos_of_mem_Ioo ⟨hu.1, by linarith [hu.2, Real.pi_pos]⟩)
      have : fFour u < 0 := by simp only [fFour]; nlinarith
      linarith
  have hIG : IsGreatest (fFour '' Set.Ioc (-(π / 2)) 0) (fFour u₀) :=
    ⟨⟨u₀, hu₀_Ioc, rfl⟩, by rintro y ⟨u, hu, rfl⟩; exact hmax_all u hu⟩
  have hIG_cc : IsGreatest (fFour '' Set.Icc (-(16 / 100)) 0) (fFour u₀) :=
    ⟨⟨u₀, hu₀_mem, rfl⟩, by rintro y ⟨u, hu, rfl⟩; exact hu₀_max hu⟩
  have h2d : 2 * deltaFour = fFour u₀ := by
    unfold deltaFour
    have hrew : (fun u : ℝ => Real.tan u * (8 / (3 * π + u) - Real.cot ((π - u) / 4) -
        Real.tan (u / 2))) = fFour := rfl
    rw [hrew, hIG.csSup_eq]; ring
  rw [h2d]
  exact ⟨hIG, hIG_cc.csSup_eq.symm⟩

/-- Certified 10-digit bracket on `deltaFour` via concavity at `a = -7018493 / 10^8`. -/
private lemma deltaFour_bracket :
    (264355614 / 100000000000 : ℝ) ≤ deltaFour ∧ deltaFour ≤ 264355640 / 100000000000 := by
  set t : ℝ := 7018493 / 100000000
  have ha_mem : (-t) ∈ Set.Icc (-(16 / 100) : ℝ) 0 := ⟨by simp only [t]; norm_num, by simp only [t]; norm_num⟩
  have ha_Ioc : (-t) ∈ Set.Ioc (-(π / 2)) 0 := ⟨by simp only [t]; linarith only [Real.pi_gt_three], by simp only [t]; norm_num⟩
  have hpi_lo : (314159265358979323846 / 100000000000000000000 : ℝ) < π := by
    have := Real.pi_gt_d20; norm_num at this ⊢; linarith only [this]
  have hpi_hi : π < 314159265358979323847 / 100000000000000000000 := by
    have := Real.pi_lt_d20; norm_num at this ⊢; linarith only [this]
  -- Degree-6/7/8/9 Taylor bounds at t, t/2, t/4
  have hcos_t_lo : (49876902433 / 50000000000 : ℝ) ≤ Real.cos t :=
    le_trans (by simp only [t]; norm_num) (cos_ge_taylor6 (by simp only [t]; norm_num))
  have hcos_t_hi : Real.cos t ≤ 99753804867 / 100000000000 :=
    le_trans (cos_le_taylor8 (by simp only [t]; norm_num)) (by simp only [t]; norm_num)
  have hsin_t_lo : (1753183081 / 25000000000 : ℝ) ≤ Real.sin t :=
    le_trans (by simp only [t]; norm_num) (sin_ge_taylor7 (by simp only [t]; norm_num))
  have hsin_t_hi : Real.sin t ≤ 280509293 / 4000000000 :=
    le_trans (sin_le_taylor9 (by simp only [t]; norm_num)) (by simp only [t]; norm_num)
  have hcos_t2_lo : (99938432263 / 100000000000 : ℝ) ≤ Real.cos (t / 2) :=
    le_trans (by simp only [t]; norm_num) (cos_ge_taylor6 (by simp only [t]; norm_num))
  have hcos_t2_hi : Real.cos (t / 2) ≤ 12492304033 / 12500000000 :=
    le_trans (cos_le_taylor8 (by simp only [t]; norm_num)) (by simp only [t]; norm_num)
  have hsin_t2_lo : (1754263141 / 50000000000 : ℝ) ≤ Real.sin (t / 2) :=
    le_trans (by simp only [t]; norm_num) (sin_ge_taylor7 (by simp only [t]; norm_num))
  have hsin_t2_hi : Real.sin (t / 2) ≤ 3508526283 / 100000000000 :=
    le_trans (sin_le_taylor9 (by simp only [t]; norm_num)) (by simp only [t]; norm_num)
  have hcos_t4_lo : (99984606881 / 100000000000 : ℝ) ≤ Real.cos (t / 4) :=
    le_trans (by simp only [t]; norm_num) (cos_ge_taylor6 (by simp only [t]; norm_num))
  have hcos_t4_hi : Real.cos (t / 4) ≤ 49992303441 / 50000000000 :=
    le_trans (cos_le_taylor8 (by simp only [t]; norm_num)) (by simp only [t]; norm_num)
  have hsin_t4_lo : (877266609 / 50000000000 : ℝ) ≤ Real.sin (t / 4) :=
    le_trans (by simp only [t]; norm_num) (sin_ge_taylor7 (by simp only [t]; norm_num))
  have hsin_t4_hi : Real.sin (t / 4) ≤ 1754533219 / 100000000000 :=
    le_trans (sin_le_taylor9 (by simp only [t]; norm_num)) (by simp only [t]; norm_num)
  -- Deduce tight tan bounds at t, t/2, t/4
  have htan_t_lo : (351501997 / 5000000000 : ℝ) ≤ Real.tan t := by
    rw [Real.tan_eq_sin_div_cos, le_div_iff₀ (by linarith only [hcos_t_lo])]
    nlinarith only [hsin_t_lo, hcos_t_hi]
  have htan_t_hi : Real.tan t ≤ 3515019971 / 50000000000 := by
    rw [Real.tan_eq_sin_div_cos, div_le_iff₀ (by linarith only [hcos_t_lo])]
    nlinarith only [hsin_t_hi, hcos_t_lo]
  have htan_t2_lo : (877671933 / 25000000000 : ℝ) ≤ Real.tan (t / 2) := by
    rw [Real.tan_eq_sin_div_cos, le_div_iff₀ (by linarith only [hcos_t2_lo])]
    nlinarith only [hsin_t2_lo, hcos_t2_hi]
  have htan_t2_hi : Real.tan (t / 2) ≤ 1755343867 / 50000000000 := by
    rw [Real.tan_eq_sin_div_cos, div_le_iff₀ (by linarith only [hcos_t2_lo])]
    nlinarith only [hsin_t2_hi, hcos_t2_lo]
  have htan_t4_lo : (219350417 / 12500000000 : ℝ) ≤ Real.tan (t / 4) := by
    rw [Real.tan_eq_sin_div_cos, le_div_iff₀ (by linarith only [hcos_t4_lo])]
    nlinarith only [hsin_t4_lo, hcos_t4_hi]
  have htan_t4_hi : Real.tan (t / 4) ≤ 877401669 / 50000000000 := by
    rw [Real.tan_eq_sin_div_cos, div_le_iff₀ (by linarith only [hcos_t4_lo])]
    nlinarith only [hsin_t4_hi, hcos_t4_lo]
  -- Express -gThree (-t) = (1 - tan(t/4))/(1 + tan(t/4)) - tan(t/2) - 8/(3*π - t)
  have hng3_eq : -gThree (-t) = (1 - Real.tan (t / 4)) / (1 + Real.tan (t / 4)) -
      Real.tan (t / 2) - 8 / (3 * π - t) := by
    unfold gThree
    have hcot : Real.cot ((π - -t) / 4) = (1 - Real.tan (t / 4)) / (1 + Real.tan (t / 4)) := by
      have h := cot_pi_div_four_add (x := t / 4) (by linarith only [hcos_t4_lo])
      convert h using 2; ring
    rw [hcot, neg_div, Real.tan_neg]; ring
  have hfrac_lo : (1 - (877401669 / 50000000000 : ℝ)) / (1 + 877401669 / 50000000000) ≤
      (1 - Real.tan (t / 4)) / (1 + Real.tan (t / 4)) := by
    rw [div_le_div_iff₀ (by norm_num) (by linarith only [htan_t4_lo])]; nlinarith only [htan_t4_hi]
  have hfrac_hi : (1 - Real.tan (t / 4)) / (1 + Real.tan (t / 4)) ≤
      (1 - (219350417 / 12500000000 : ℝ)) / (1 + 219350417 / 12500000000) := by
    rw [div_le_div_iff₀ (by linarith only [htan_t4_lo]) (by norm_num)]; nlinarith only [htan_t4_lo]
  have h8_lo : 8 / (3 * (314159265358979323847 / 100000000000000000000 : ℝ) - t) ≤ 8 / (3 * π - t) := by
    rw [div_le_div_iff₀ (by simp only [t]; norm_num) (by simp only [t]; linarith only [hpi_lo])]
    linarith only [hpi_hi]
  have h8_hi : 8 / (3 * π - t) ≤ 8 / (3 * (314159265358979323846 / 100000000000000000000 : ℝ) - t) := by
    rw [div_le_div_iff₀ (by simp only [t]; linarith only [hpi_lo]) (by simp only [t]; norm_num)]
    linarith only [hpi_lo]
  have hng3_lo : (1504148577 / 20000000000 : ℝ) ≤ -gThree (-t) := by
    rw [hng3_eq]
    have hnum : (1504148577 / 20000000000 : ℝ) ≤
        (1 - (877401669 / 50000000000 : ℝ)) / (1 + 877401669 / 50000000000) -
          1755343867 / 50000000000 -
          8 / (3 * (314159265358979323846 / 100000000000000000000 : ℝ) - t) := by
      simp only [t]; norm_num
    linarith only [hnum, hfrac_lo, htan_t2_hi, h8_hi]
  have hng3_hi : -gThree (-t) ≤ 1880185723 / 25000000000 := by
    rw [hng3_eq]
    have hnum : (1 - (219350417 / 12500000000 : ℝ)) / (1 + 219350417 / 12500000000) -
        877671933 / 25000000000 -
        8 / (3 * (314159265358979323847 / 100000000000000000000 : ℝ) - t) ≤
        1880185723 / 25000000000 := by
      simp only [t]; norm_num
    linarith only [hnum, hfrac_hi, htan_t2_lo, h8_lo]
  have hf_eq : fFour (-t) = Real.tan t * (-gThree (-t)) := by
    simp only [fFour, Real.tan_neg]; ring
  have hf_lo : (2 * (264355614 / 100000000000 : ℝ)) ≤ fFour (-t) := by
    rw [hf_eq]
    have hmul : (351501997 / 5000000000 : ℝ) * (1504148577 / 20000000000) ≤
        Real.tan t * (-gThree (-t)) := by nlinarith only [htan_t_lo, hng3_lo]
    have hnum : 2 * (264355614 / 100000000000 : ℝ) ≤
        (351501997 / 5000000000 : ℝ) * (1504148577 / 20000000000) := by norm_num
    linarith only [hmul, hnum]
  have hf_hi : fFour (-t) ≤ 5287112293 / 1000000000000 := by
    rw [hf_eq]
    have hmul : Real.tan t * (-gThree (-t)) ≤
        (3515019971 / 50000000000 : ℝ) * (1880185723 / 25000000000) := by
      nlinarith only [htan_t_lo, htan_t_hi, hng3_lo, hng3_hi]
    have hnum : (3515019971 / 50000000000 : ℝ) * (1880185723 / 25000000000) ≤
        5287112293 / 1000000000000 := by norm_num
    linarith only [hmul, hnum]
  -- Bound |f'(-t)| ≤ 3e-9 using sin((π + t)/4)^2 = (1 + sin(t/2))/2
  have hsin_sq_id : Real.sin ((π - -t) / 4) ^ 2 = (1 + Real.sin (t / 2)) / 2 := by
    have h1 := Real.sin_sq_eq_half_sub ((π + t) / 4)
    have h2 : 2 * ((π + t) / 4) = t / 2 + π / 2 := by ring
    rw [sub_neg_eq_add, h1, h2, Real.cos_add_pi_div_two]; ring
  set fp : ℝ := gThree (-t) / Real.cos (-t) ^ 2 - Real.tan (-t) *
    (8 / (3 * π + -t) ^ 2 + 1 / (4 * Real.sin ((π - -t) / 4) ^ 2) + 1 / (2 * Real.cos (-t / 2) ^ 2))
  have hfp_eq : fp = -((-gThree (-t)) / Real.cos t ^ 2) + Real.tan t *
      (8 / (3 * π - t) ^ 2 + 1 / (2 * (1 + Real.sin (t / 2))) + 1 / (2 * Real.cos (t / 2) ^ 2)) := by
    simp only [fp, Real.cos_neg, Real.tan_neg, neg_div, hsin_sq_id]
    ring
  have hfp_abs : |fp| ≤ 3 / 1000000000 := by
    rw [hfp_eq]
    have hA_lo : (1504148577 / 20000000000 : ℝ) / (99753804867 / 100000000000) ^ 2 ≤
        (-gThree (-t)) / Real.cos t ^ 2 := by
      have hsq : Real.cos t ^ 2 ≤ (99753804867 / 100000000000 : ℝ) ^ 2 := by
        nlinarith only [hcos_t_lo, hcos_t_hi]
      exact div_le_div₀ (by linarith only [hng3_lo]) hng3_lo (sq_pos_of_pos (by linarith only [hcos_t_lo])) hsq
    have hA_hi : (-gThree (-t)) / Real.cos t ^ 2 ≤
        (1880185723 / 25000000000 : ℝ) / (49876902433 / 50000000000) ^ 2 := by
      have hsq : (49876902433 / 50000000000 : ℝ) ^ 2 ≤ Real.cos t ^ 2 := by
        nlinarith only [hcos_t_lo]
      exact div_le_div₀ (by norm_num) hng3_hi (by norm_num) hsq
    have hB1_lo : 8 / (3 * (314159265358979323847 / 100000000000000000000 : ℝ) - t) ^ 2 ≤
        8 / (3 * π - t) ^ 2 := by
      have hsq : (3 * π - t) ^ 2 ≤ (3 * (314159265358979323847 / 100000000000000000000 : ℝ) - t) ^ 2 := by
        simp only [t]; nlinarith only [hpi_lo, hpi_hi]
      exact div_le_div_of_nonneg_left (by norm_num) (sq_pos_of_pos (by simp only [t]; linarith only [hpi_lo])) hsq
    have hB1_hi : 8 / (3 * π - t) ^ 2 ≤
        8 / (3 * (314159265358979323846 / 100000000000000000000 : ℝ) - t) ^ 2 := by
      have hsq : (3 * (314159265358979323846 / 100000000000000000000 : ℝ) - t) ^ 2 ≤ (3 * π - t) ^ 2 := by
        simp only [t]; nlinarith only [hpi_lo]
      exact div_le_div_of_nonneg_left (by norm_num) (by simp only [t]; norm_num) hsq
    have hB2_lo : 1 / (2 * (1 + (3508526283 / 100000000000 : ℝ))) ≤ 1 / (2 * (1 + Real.sin (t / 2))) :=
      div_le_div_of_nonneg_left (by norm_num) (by linarith only [hsin_t2_lo]) (by linarith only [hsin_t2_hi])
    have hB2_hi : 1 / (2 * (1 + Real.sin (t / 2))) ≤ 1 / (2 * (1 + (1754263141 / 50000000000 : ℝ))) :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith only [hsin_t2_lo])
    have hB3_lo : 1 / (2 * (12492304033 / 12500000000 : ℝ) ^ 2) ≤ 1 / (2 * Real.cos (t / 2) ^ 2) :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) (by nlinarith only [hcos_t2_lo, hcos_t2_hi])
    have hB3_hi : 1 / (2 * Real.cos (t / 2) ^ 2) ≤ 1 / (2 * (99938432263 / 100000000000 : ℝ) ^ 2) :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by nlinarith only [hcos_t2_lo])
    have hB_lo : (134386003 / 125000000 : ℝ) ≤
        8 / (3 * π - t) ^ 2 + 1 / (2 * (1 + Real.sin (t / 2))) + 1 / (2 * Real.cos (t / 2) ^ 2) := by
      have hnum : (134386003 / 125000000 : ℝ) ≤
          8 / (3 * (314159265358979323847 / 100000000000000000000 : ℝ) - t) ^ 2 +
            1 / (2 * (1 + 3508526283 / 100000000000)) +
            1 / (2 * (12492304033 / 12500000000) ^ 2) := by simp only [t]; norm_num
      linarith only [hnum, hB1_lo, hB2_lo, hB3_lo]
    have hB_hi : 8 / (3 * π - t) ^ 2 + 1 / (2 * (1 + Real.sin (t / 2))) + 1 / (2 * Real.cos (t / 2) ^ 2) ≤
        43003521 / 40000000 := by
      have hnum : 8 / (3 * (314159265358979323846 / 100000000000000000000 : ℝ) - t) ^ 2 +
          1 / (2 * (1 + 1754263141 / 50000000000)) +
          1 / (2 * (99938432263 / 100000000000) ^ 2) ≤ 43003521 / 40000000 := by
        simp only [t]; norm_num
      linarith only [hnum, hB1_hi, hB2_hi, hB3_hi]
    have hA_lo' : (755791149 / 10000000000 : ℝ) ≤ (-gThree (-t)) / Real.cos t ^ 2 :=
      le_trans (by norm_num) hA_lo
    have hA_hi' : (-gThree (-t)) / Real.cos t ^ 2 ≤ 755791151 / 10000000000 :=
      le_trans hA_hi (by norm_num)
    rw [abs_le]
    constructor
    · nlinarith only [hA_hi', htan_t_lo, hB_lo]
    · nlinarith only [hA_lo', htan_t_lo, htan_t_hi, hB_lo, hB_hi]
  obtain ⟨hIG, h2d_cc⟩ := deltaFour_isGreatest
  constructor
  · have hle : fFour (-t) ≤ 2 * deltaFour := hIG.2 ⟨-t, ha_Ioc, rfl⟩
    linarith only [hf_lo, hle]
  · rw [show deltaFour ≤ 264355640 / 100000000000 ↔ 2 * deltaFour ≤ 528711280 / 100000000000 by
      constructor <;> intro h <;> linarith only [h]]
    rw [h2d_cc]
    refine csSup_le ⟨fFour 0, 0, ⟨by norm_num, le_rfl⟩, rfl⟩ ?_
    rintro y ⟨u, hu, rfl⟩
    have htgt := fFour_le_tangent ha_mem hu
    dsimp only at htgt
    change fFour u ≤ fFour (-t) + fp * (u - -t) at htgt
    have hdist : |u - (-t)| ≤ 16 / 100 := by
      rw [abs_le]; constructor <;> simp only [t] <;> linarith only [hu.1, hu.2]
    have hprod : fp * (u - (-t)) ≤ (3 / 1000000000 : ℝ) * (16 / 100) := by
      calc fp * (u - (-t)) ≤ |fp * (u - (-t))| := le_abs_self _
        _ = |fp| * |u - (-t)| := abs_mul _ _
        _ ≤ (3 / 1000000000 : ℝ) * (16 / 100) := mul_le_mul hfp_abs hdist (abs_nonneg _) (by norm_num)
    have hnum : (5287112293 / 1000000000000 : ℝ) + (3 / 1000000000 : ℝ) * (16 / 100) ≤
        528711280 / 100000000000 := by norm_num
    exact le_trans htgt (le_trans (add_le_add hf_hi hprod) hnum)

/-! ## Uniform convergence `(1/p) H_3(p, u) → g₃(u)` and `be(tgcd_{4p}) → c₄` -/

/-- Explicit uniform error bound on `[-(π/2), π/2]` for every prime `p ≥ 17`:
`|(1/p) * H_3(p, u) - g₃(u)| ≤ 10 / p`. -/
private lemma H3_div_p_sub_gThree_le {p : ℕ} (hp : p.Prime) (h17 : 17 ≤ p)
    {u : ℝ} (hu : u ∈ Set.Icc (-(π / 2)) (π / 2)) :
    |(1 / (p : ℝ)) * cotSum (4 * p) 1 ((2 * π * (3 : ℕ) + 2 * u) / ((4 * p : ℕ) : ℝ)) - gThree u| ≤
      10 / (p : ℝ) := by
  have hp_pos : (0 : ℝ) < p := by positivity
  have hp17 : (17 : ℝ) ≤ p := by exact_mod_cast h17
  have hpi_lo : (314 / 100 : ℝ) < π := by linarith [Real.pi_gt_d2]
  have hpi_hi : π < 315 / 100 := by linarith [Real.pi_lt_d2]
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
  unfold gThree
  -- Split difference into main bracket error + 3 slow cot errors
  set x1 := (3 * π + u) / (4 * p)
  set x2 := (3 * π + u) / (2 * p)
  set x3 := (3 * π + u) / p
  have h3pi_pos : 0 < 3 * π + u := by linarith [hu.1]
  have h3pi_le : 3 * π + u ≤ 111 / 10 := by linarith [hu.2]
  have hx1_mem : x1 ∈ Set.Ioc 0 (π / 2) :=
    ⟨div_pos h3pi_pos (by positivity), by simp only [x1]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith⟩
  have hx2_mem : x2 ∈ Set.Ioc 0 (π / 2) :=
    ⟨div_pos h3pi_pos (by positivity), by simp only [x2]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith⟩
  have hx3_mem : x3 ∈ Set.Ioc 0 (π / 2) :=
    ⟨div_pos h3pi_pos hp_pos, by simp only [x3]; rw [div_le_div_iff₀ hp_pos (by norm_num)]; nlinarith⟩
  have herr_cot : ∀ x ∈ Set.Ioc 0 (π / 2), |Real.cot x - x⁻¹| ≤ π / 6 * x := by
    intro x hx
    have hlt := cot_lt_inv ⟨hx.1, by linarith [hx.2, Real.pi_pos]⟩
    have hge := cot_ge_inv_sub hx
    rw [abs_le]; constructor <;> linarith
  have he1 := herr_cot x1 hx1_mem
  have he2 := herr_cot x2 hx2_mem
  have he3 := herr_cot x3 hx3_mem
  have hinv_sum : (1 / (p : ℝ)) * (x1⁻¹ + x2⁻¹ + 2 * x3⁻¹) = 8 / (3 * π + u) := by
    simp only [x1, x2, x3]; field_simp [hp_pos.ne', h3pi_pos.ne']; ring
  have hsplit : (1 / (p : ℝ)) *
      (((p : ℝ) - 1) * (-Real.cot ((π - u) / 4) - Real.tan (u / 2)) +
        Real.cot x1 + Real.cot x2 + 2 * Real.cot x3) -
      (8 / (3 * π + u) - Real.cot ((π - u) / 4) - Real.tan (u / 2)) =
      (1 / (p : ℝ)) * (Real.cot ((π - u) / 4) + Real.tan (u / 2)) +
      (1 / (p : ℝ)) * ((Real.cot x1 - x1⁻¹) + (Real.cot x2 - x2⁻¹) + 2 * (Real.cot x3 - x3⁻¹)) := by
    rw [← hinv_sum]; field_simp [hp_pos.ne']; ring
  rw [hsplit]
  -- Bound |cot((π-u)/4)| ≤ cot(π/8) < 3 and |tan(u/2)| ≤ 1
  have hcot_abs : |Real.cot ((π - u) / 4)| ≤ 3 := by
    have hlo : (0 : ℝ) < Real.cot ((π - u) / 4) := by
      rw [Real.cot_eq_cos_div_sin]
      exact div_pos (Real.cos_pos_of_mem_Ioo ⟨by linarith [hu.2], by linarith [hu.1]⟩)
        (Real.sin_pos_of_pos_of_lt_pi (by linarith [hu.2]) (by linarith [hu.1]))
    have hhi : Real.cot ((π - u) / 4) < 3 := by
      have h1 := cot_lt_inv (x := (π - u) / 4) ⟨by linarith [hu.2], by linarith [hu.1]⟩
      have h2 : ((π - u) / 4)⁻¹ < 3 := by
        rw [inv_lt_comm₀ (by linarith [hu.2]) (by norm_num)]; linarith [hu.2]
      linarith
    rw [abs_of_pos hlo]; linarith
  have htan_abs : |Real.tan (u / 2)| ≤ 1 := by
    have h1 := strictMonoOn_tan_Ioo.monotoneOn ⟨by linarith, by linarith⟩
      ⟨by linarith [hu.1], by linarith [hu.2]⟩ (by linarith [hu.1] : -(π / 4) ≤ u / 2)
    have h2 := strictMonoOn_tan_Ioo.monotoneOn ⟨by linarith [hu.1], by linarith [hu.2]⟩
      ⟨by linarith, by linarith⟩ (by linarith [hu.2] : u / 2 ≤ π / 4)
    rw [Real.tan_neg, Real.tan_pi_div_four] at h1
    rw [Real.tan_pi_div_four] at h2
    exact abs_le.mpr ⟨h1, h2⟩
  have h1 : |(1 / (p : ℝ)) * (Real.cot ((π - u) / 4) + Real.tan (u / 2))| ≤ 4 / (p : ℝ) := by
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / p)]
    have : |Real.cot ((π - u) / 4) + Real.tan (u / 2)| ≤ 4 :=
      le_trans (abs_add_le _ _) (by linarith only [hcot_abs, htan_abs])
    rw [one_div_mul_eq_div]
    exact div_le_div_of_nonneg_right this (le_of_lt hp_pos)
  have h2 : |(1 / (p : ℝ)) * ((Real.cot x1 - x1⁻¹) + (Real.cot x2 - x2⁻¹) + 2 * (Real.cot x3 - x3⁻¹))| ≤
      6 / (p : ℝ) := by
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / p), one_div_mul_eq_div]
    have htri : |(Real.cot x1 - x1⁻¹) + (Real.cot x2 - x2⁻¹) + 2 * (Real.cot x3 - x3⁻¹)| ≤ 6 := by
      have htri' : |(Real.cot x1 - x1⁻¹) + (Real.cot x2 - x2⁻¹) + 2 * (Real.cot x3 - x3⁻¹)| ≤
          |Real.cot x1 - x1⁻¹| + |Real.cot x2 - x2⁻¹| + 2 * |Real.cot x3 - x3⁻¹| := by
        calc _ ≤ |(Real.cot x1 - x1⁻¹) + (Real.cot x2 - x2⁻¹)| + |2 * (Real.cot x3 - x3⁻¹)| := abs_add_le _ _
          _ ≤ |Real.cot x1 - x1⁻¹| + |Real.cot x2 - x2⁻¹| + 2 * |Real.cot x3 - x3⁻¹| := by
              rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
              linarith only [abs_add_le (Real.cot x1 - x1⁻¹) (Real.cot x2 - x2⁻¹)]
      have hsum_x : π / 6 * x1 + π / 6 * x2 + 2 * (π / 6 * x3) ≤ 6 := by
        have heq : x1 + x2 + 2 * x3 = 11 * (3 * π + u) / (4 * p) := by
          simp only [x1, x2, x3]; field_simp [hp_pos.ne']; ring
        have hle : x1 + x2 + 2 * x3 ≤ 11 := by
          rw [heq, div_le_iff₀ (by positivity)]; nlinarith only [h3pi_le, hp17]
        have hsum_eq : π / 6 * x1 + π / 6 * x2 + 2 * (π / 6 * x3) = (π / 6) * (x1 + x2 + 2 * x3) := by ring
        rw [hsum_eq]
        nlinarith only [hle, hpi_hi, hx1_mem.1, hx2_mem.1, hx3_mem.1]
      linarith only [htri', hsum_x, he1, he2, he3]
    exact div_le_div_of_nonneg_right htri (le_of_lt hp_pos)
  calc _ ≤ |(1 / (p : ℝ)) * (Real.cot ((π - u) / 4) + Real.tan (u / 2))| +
          |(1 / (p : ℝ)) * ((Real.cot x1 - x1⁻¹) + (Real.cot x2 - x2⁻¹) + 2 * (Real.cot x3 - x3⁻¹))| :=
        abs_add_le _ _
    _ ≤ 4 / (p : ℝ) + 6 / (p : ℝ) := add_le_add h1 h2
    _ = 10 / (p : ℝ) := by ring

/-- For all primes `p ≥ 70`, `H_3(p, -π/2) > 0 > H_3(p, π/2)`, `|(δ_3(4p)).toReal / p - δ_4| ≤ 5 / p`,
and for `p ≥ 5000`, `r = 3` is a global minimizer so `cn(tgcd_{4p}) = (p + 1) - (δ_3(4p)).toReal`. -/
private lemma deltaR3_approx_deltaFour {p : ℕ} (hp : p.Prime) (h70 : 70 ≤ p) :
    0 < cotSum (4 * p) 1 ((2 * π * (3 : ℕ) - π) / ((4 * p : ℕ) : ℝ)) ∧
    cotSum (4 * p) 1 ((2 * π * (3 : ℕ) + π) / ((4 * p : ℕ) : ℝ)) < 0 ∧
    |(deltaR (4 * p) 1 3).toReal / (p : ℝ) - deltaFour| ≤ 5 / (p : ℝ) := by
  have hp_pos : (0 : ℝ) < p := by positivity
  have hp70 : (70 : ℝ) ≤ p := by exact_mod_cast h70
  have hcop3 : Nat.Coprime 3 (4 * p) :=
    (by decide : Nat.Coprime 3 4).mul_right ((Nat.coprime_primes Nat.prime_three hp).mpr (by omega))
  set Hp : ℝ → ℝ := fun u => (1 / (p : ℝ)) * cotSum (4 * p) 1 ((2 * π * (3 : ℕ) + 2 * u) / ((4 * p : ℕ) : ℝ))
  have herr : ∀ u ∈ Set.Icc (-(π / 2)) (π / 2), |Hp u - gThree u| ≤ 10 / (p : ℝ) :=
    fun u hu => H3_div_p_sub_gThree_le hp (by omega) hu
  have h10p : 10 / (p : ℝ) < 15 / 100 := by rw [div_lt_iff₀ hp_pos]; nlinarith
  have hHp_pos_left : ∀ u ∈ Set.Icc (-(π / 2)) (-(3 / 10)), 0 < Hp u := by
    intro u hu
    have hg : (15 / 100 : ℝ) < gThree u := by
      have hle := gThree_strictAntiOn.antitoneOn ⟨hu.1, by linarith [hu.2, Real.pi_pos]⟩
        ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_pos]⟩ hu.2
      linarith [gThree_neg_03_gt]
    have he := (abs_le.mp (herr u ⟨hu.1, by linarith [hu.2, Real.pi_pos]⟩)).1
    linarith
  have hHp_neg_right : ∀ u ∈ Set.Icc (0 : ℝ) (π / 2), Hp u < 0 := by
    intro u hu
    have hg : gThree u < -(15 / 100 : ℝ) := by
      have hle := gThree_strictAntiOn.antitoneOn ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
        ⟨by linarith [hu.1, Real.pi_pos], hu.2⟩ hu.1
      linarith [gThree_zero_bounds.2]
    have he := (abs_le.mp (herr u ⟨by linarith [hu.1, Real.pi_pos], hu.2⟩)).2
    linarith
  have hpos_end : 0 < cotSum (4 * p) 1 ((2 * π * (3 : ℕ) - π) / ((4 * p : ℕ) : ℝ)) := by
    have h1 := hHp_pos_left (-(π / 2)) ⟨le_rfl, by linarith [Real.pi_gt_three]⟩
    have heq : (2 * π * (3 : ℕ) + 2 * (-(π / 2))) / ((4 * p : ℕ) : ℝ) =
        (2 * π * (3 : ℕ) - π) / ((4 * p : ℕ) : ℝ) := by ring
    simp only [Hp, heq, one_div] at h1
    exact (mul_pos_iff_of_pos_left (inv_pos.mpr hp_pos)).mp h1
  have hneg_end : cotSum (4 * p) 1 ((2 * π * (3 : ℕ) + π) / ((4 * p : ℕ) : ℝ)) < 0 := by
    have h1 := hHp_neg_right (π / 2) ⟨by linarith [Real.pi_pos], le_rfl⟩
    have heq : (2 * π * (3 : ℕ) + 2 * (π / 2)) / ((4 * p : ℕ) : ℝ) =
        (2 * π * (3 : ℕ) + π) / ((4 * p : ℕ) : ℝ) := by ring
    simp only [Hp, heq, one_div] at h1
    have hmul := mul_neg_of_pos_of_neg hp_pos h1
    rwa [← mul_assoc, mul_inv_cancel₀ hp_pos.ne', one_mul] at hmul
  obtain ⟨⟨u₁, hu₁_Ioo, hu₁_eq⟩, hne_top, hne_bot⟩ :=
    deltaR_attained_interior (4 * p) 1 3 (by omega) le_rfl hcop3 hpos_end hneg_end
  -- Show (deltaR 3).toReal / p is attained on [-0.3, 0], and deltaFour is also attained on [-0.3, 0]
  have hδp_eq : ∀ u ∈ Set.Ioo (-(π / 2)) (π / 2),
      (1 / 2) * (Real.tan u * Hp u) ≤ (deltaR (4 * p) 1 3).toReal / (p : ℝ) := by
    intro u hu
    have hle := deltaR_ge_of_coprime_point (4 * p) 1 3 (by omega) le_rfl hcop3 hu
    rw [← EReal.coe_toReal hne_top hne_bot] at hle
    have hleR : (1 / 2) * (Real.tan u * cotSum (4 * p) 1 ((2 * π * (3 : ℕ) + 2 * u) / ((4 * p : ℕ) : ℝ))) ≤
        (deltaR (4 * p) 1 3).toReal := by exact_mod_cast hle
    rw [le_div_iff₀ hp_pos]
    simp only [Hp]
    have : (1 / 2) * (Real.tan u * ((1 / (p : ℝ)) *
        cotSum (4 * p) 1 ((2 * π * (3 : ℕ) + 2 * u) / ((4 * p : ℕ) : ℝ)))) * p =
        (1 / 2) * (Real.tan u * cotSum (4 * p) 1 ((2 * π * (3 : ℕ) + 2 * u) / ((4 * p : ℕ) : ℝ))) := by
      field_simp [hp_pos.ne']
    linarith
  have hu₁_val : (deltaR (4 * p) 1 3).toReal / (p : ℝ) = (1 / 2) * (Real.tan u₁ * Hp u₁) := by
    rw [deltaR_integrand_coprime (4 * p) 1 3 (by omega) le_rfl hcop3 hu₁_Ioo,
      ← EReal.coe_toReal hne_top hne_bot] at hu₁_eq
    have hR : (1 / 2) * (Real.tan u₁ * cotSum (4 * p) 1 ((2 * π * (3 : ℕ) + 2 * u₁) / ((4 * p : ℕ) : ℝ))) =
        (deltaR (4 * p) 1 3).toReal := by exact_mod_cast hu₁_eq
    rw [← hR]; simp only [Hp]; field_simp [hp_pos.ne']
  have hu₁_in_K : u₁ ∈ Set.Icc (-(3 / 10) : ℝ) 0 := by
    have hnn : 0 ≤ (1 / 2) * (Real.tan u₁ * Hp u₁) := by
      rw [← hu₁_val]
      have := hδp_eq 0 ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      simpa [Real.tan_zero] using this
    constructor
    · by_contra hlt; push Not at hlt
      have hpos := hHp_pos_left u₁ ⟨le_of_lt hu₁_Ioo.1, le_of_lt hlt⟩
      have htan : Real.tan u₁ < 0 := by
        rw [Real.tan_eq_sin_div_cos]
        exact div_neg_of_neg_of_pos
          (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith) (by linarith [hu₁_Ioo.1, Real.pi_pos]))
          (Real.cos_pos_of_mem_Ioo hu₁_Ioo)
      nlinarith
    · by_contra hgt; push Not at hgt
      have hneg := hHp_neg_right u₁ ⟨le_of_lt hgt, le_of_lt hu₁_Ioo.2⟩
      have htan : 0 < Real.tan u₁ := by
        rw [Real.tan_eq_sin_div_cos]
        exact div_pos
          (Real.sin_pos_of_pos_of_lt_pi hgt (by linarith [hu₁_Ioo.2, Real.pi_pos]))
          (Real.cos_pos_of_mem_Ioo hu₁_Ioo)
      nlinarith
  -- Uniform bound on [-0.3, 0]: |tan u| ≤ 1, so |(1/2) tan u Hp u - (1/2) tan u gThree u| ≤ 5/p
  have htan_K : ∀ u ∈ Set.Icc (-(3 / 10) : ℝ) 0, |Real.tan u| ≤ 1 := by
    intro u hu
    have h1 := strictMonoOn_tan_Ioo.monotoneOn ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_pos]⟩
      ⟨by linarith [hu.1, Real.pi_gt_three], by linarith [hu.2, Real.pi_pos]⟩ (by linarith [hu.1, Real.pi_gt_three] : -(π / 4) ≤ u)
    have h2 := strictMonoOn_tan_Ioo.monotoneOn ⟨by linarith [hu.1, Real.pi_gt_three], by linarith [hu.2, Real.pi_pos]⟩
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ hu.2
    rw [Real.tan_neg, Real.tan_pi_div_four] at h1
    rw [Real.tan_zero] at h2
    exact abs_le.mpr ⟨h1, by linarith⟩
  have hdiff_K : ∀ u ∈ Set.Icc (-(3 / 10) : ℝ) 0,
      |(1 / 2) * (Real.tan u * Hp u) - (1 / 2) * fFour u| ≤ 5 / (p : ℝ) := by
    intro u hu
    have heq : (1 / 2) * (Real.tan u * Hp u) - (1 / 2) * fFour u =
        (1 / 2) * Real.tan u * (Hp u - gThree u) := by simp only [fFour]; ring
    rw [heq, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have h1 := htan_K u hu
    have h2 := herr u ⟨by linarith [hu.1, Real.pi_gt_three], by linarith [hu.2, Real.pi_pos]⟩
    calc (1 / 2) * |Real.tan u| * |Hp u - gThree u|
        ≤ (1 / 2) * 1 * (10 / (p : ℝ)) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left h1 (by norm_num)) h2 (abs_nonneg _) (by norm_num)
      _ = 5 / (p : ℝ) := by ring
  obtain ⟨hIG, _⟩ := deltaFour_isGreatest
  rcases hIG.1 with ⟨u₀, hu₀_Ioc, hu₀_eq⟩
  have hu₀_in_K : u₀ ∈ Set.Icc (-(3 / 10) : ℝ) 0 := by
    have hnn : 0 ≤ fFour u₀ := by
      have := hIG.2 ⟨0, ⟨by linarith [Real.pi_pos], le_rfl⟩, rfl⟩
      rw [← hu₀_eq] at this; simpa [fFour] using this
    refine ⟨?_, hu₀_Ioc.2⟩
    by_contra hlt; push Not at hlt
    have hg : 0 < gThree u₀ := by
      have := gThree_strictAntiOn.antitoneOn ⟨le_of_lt hu₀_Ioc.1, by linarith [hu₀_Ioc.2, Real.pi_pos]⟩
        ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_pos]⟩ (le_of_lt hlt)
      linarith [gThree_neg_03_gt]
    have htan : Real.tan u₀ < 0 := by
      rw [Real.tan_eq_sin_div_cos]
      exact div_neg_of_neg_of_pos
        (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith) (by linarith [hu₀_Ioc.1, Real.pi_pos]))
        (Real.cos_pos_of_mem_Ioo ⟨hu₀_Ioc.1, by linarith [hu₀_Ioc.2, Real.pi_pos]⟩)
    simp only [fFour] at hnn; nlinarith
  refine ⟨hpos_end, hneg_end, abs_le.mpr ⟨?_, ?_⟩⟩
  · -- deltaFour - 5/p ≤ (deltaR 3).toReal / p
    have h1 := hδp_eq u₀ ⟨by linarith [hu₀_in_K.1, Real.pi_gt_three], by linarith [hu₀_in_K.2, Real.pi_pos]⟩
    have h2 := (abs_le.mp (hdiff_K u₀ hu₀_in_K)).1
    linarith
  · -- (deltaR 3).toReal / p ≤ deltaFour + 5/p
    have h1 : fFour u₁ ≤ 2 * deltaFour :=
      hIG.2 ⟨u₁, ⟨hu₁_Ioo.1, hu₁_in_K.2⟩, rfl⟩
    have h2 := (abs_le.mp (hdiff_K u₁ hu₁_in_K)).2
    linarith

/-- Theorem III.2(iii): `δ_4` is a maximum, `be(tgcd_{4p}) → c_4 > 0` as `p → ∞` through
primes, `δ_4 < 0.0031`, and `c_4 ≈ 0.00265056`, `δ_4 ≈ 0.00264356` (to `8` decimal places). -/
theorem thm_III_2_iii :
    IsGreatest ((fun u : ℝ => Real.tan u * (8 / (3 * π + u) - Real.cot ((π - u) / 4) -
      Real.tan (u / 2))) '' Set.Ioc (-(π / 2)) 0) (2 * deltaFour) ∧
      Tendsto (fun p : ℕ => be (4 * p) (tgcd (4 * p) 1)) (atTop ⊓ 𝓟 {p : ℕ | p.Prime}) (𝓝 cFour) ∧
      0 < cFour ∧ deltaFour < 31 / 10000 ∧
      |cFour - 265056 / 100000000| ≤ 5 / 1000000000 ∧
      |deltaFour - 264356 / 100000000| ≤ 5 / 1000000000 := by
  obtain ⟨hd4_lo, hd4_hi⟩ := deltaFour_bracket
  have hd4_lt31 : deltaFour < 31 / 10000 := by linarith
  have hc4_lo : (265056305 / 100000000000 : ℝ) ≤ cFour := by
    unfold cFour
    rw [le_div_iff₀ (by linarith)]
    nlinarith
  have hc4_hi : cFour ≤ 265056332 / 100000000000 := by
    unfold cFour
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  have hc4_pos : 0 < cFour := by linarith
  have hc4_err : |cFour - 265056 / 100000000| ≤ 5 / 1000000000 := by
    rw [abs_le]; constructor <;> linarith
  have hd4_err : |deltaFour - 264356 / 100000000| ≤ 5 / 1000000000 := by
    rw [abs_le]; constructor <;> linarith
  -- Prove Tendsto (fun p => be (4*p) (tgcd (4*p) 1)) (atTop ⊓ 𝓟 {p | p.Prime}) (𝓝 cFour)
  have htend : Tendsto (fun p : ℕ => be (4 * p) (tgcd (4 * p) 1))
      (atTop ⊓ 𝓟 {p : ℕ | p.Prime}) (𝓝 cFour) := by
    -- First show (deltaR (4*p) 1 3).toReal / (p + 1) → deltaFour along atTop ⊓ 𝓟 {p | p.Prime}
    set F := atTop ⊓ 𝓟 {p : ℕ | p.Prime}
    have hev_p : ∀ N : ℕ, ∀ᶠ p : ℕ in F, N ≤ p ∧ p.Prime := by
      intro N
      exact Filter.eventually_inf_principal.mpr
        ((Filter.eventually_ge_atTop N).mono fun p hp hpr => ⟨hp, hpr⟩)
    have hratio_tend : Tendsto (fun p : ℕ => (deltaR (4 * p) 1 3).toReal / ((p : ℝ) + 1)) F (𝓝 deltaFour) := by
      have h1 : Tendsto (fun p : ℕ => (deltaR (4 * p) 1 3).toReal / (p : ℝ)) F (𝓝 deltaFour) := by
        rw [Metric.tendsto_nhds]
        intro ε hε
        obtain ⟨N, hN⟩ := exists_nat_gt (5 / ε)
        filter_upwards [hev_p (max 70 N)] with p ⟨hpN, hp⟩
        have h70 : 70 ≤ p := le_trans (le_max_left _ _) hpN
        have hNle : N ≤ p := le_trans (le_max_right _ _) hpN
        have happrox := (deltaR3_approx_deltaFour hp h70).2.2
        rw [Real.dist_eq]
        have hp_pos : (0 : ℝ) < p := by positivity
        have hlt : 5 / (p : ℝ) < ε := by
          rw [div_lt_iff₀ hp_pos]
          have : (N : ℝ) ≤ p := by exact_mod_cast hNle
          have : 5 < (N : ℝ) * ε := (div_lt_iff₀ hε).mp hN
          nlinarith
        linarith
      have h2 : Tendsto (fun p : ℕ => (p : ℝ) / ((p : ℝ) + 1)) F (𝓝 1) := by
        have h0 : Tendsto (fun p : ℕ => (1 : ℝ) / ((p : ℝ) + 1)) atTop (𝓝 0) :=
          tendsto_one_div_add_atTop_nhds_zero_nat
        have hsub : Tendsto (fun p : ℕ => 1 - (1 : ℝ) / ((p : ℝ) + 1)) atTop (𝓝 (1 - 0)) :=
          tendsto_const_nhds.sub h0
        have hrew : ∀ p : ℕ, 1 - (1 : ℝ) / ((p : ℝ) + 1) = (p : ℝ) / ((p : ℝ) + 1) := by
          intro p; field_simp [(by positivity : (p : ℝ) + 1 ≠ 0)]; ring
        simp_rw [hrew, sub_zero] at hsub
        exact hsub.mono_left inf_le_left
      have hmul := h1.mul h2
      rw [mul_one] at hmul
      refine hmul.congr' ?_
      filter_upwards [hev_p 1] with p ⟨hp1, _⟩
      have hp0 : (p : ℝ) ≠ 0 := by positivity
      field_simp [hp0]
    -- For primes p ≥ 5000, sector 3 minimizes deltaR, so be = x / (1 - x)
    -- with x = (δ₃).toReal / (p + 1).
    have hbe_ev : ∀ᶠ p : ℕ in F,
        be (4 * p) (tgcd (4 * p) 1) =
          ((deltaR (4 * p) 1 3).toReal / ((p : ℝ) + 1)) /
            (1 - (deltaR (4 * p) 1 3).toReal / ((p : ℝ) + 1)) := by
      filter_upwards [hev_p 5000] with p ⟨hp5000, hp⟩
      have hp_pos : (0 : ℝ) < p := by positivity
      have hp5000R : (5000 : ℝ) ≤ p := by exact_mod_cast hp5000
      obtain ⟨hpos_end, hneg_end, happrox⟩ := deltaR3_approx_deltaFour hp (by omega)
      have hcop3 : Nat.Coprime 3 (4 * p) :=
        (by decide : Nat.Coprime 3 4).mul_right ((Nat.coprime_primes Nat.prime_three hp).mpr (by omega))
      obtain ⟨_, hne_top, hne_bot⟩ :=
        deltaR_attained_interior (4 * p) 1 3 (by omega) le_rfl hcop3 hpos_end hneg_end
      have hδ3_lt : (deltaR (4 * p) 1 3).toReal < (41 / 10000 : ℝ) * ((p : ℝ) + 1) := by
        have h1 := (abs_le.mp happrox).2
        have h2 : (deltaR (4 * p) 1 3).toReal / (p : ℝ) ≤ deltaFour + 5 / (p : ℝ) := by linarith
        have h3 : (deltaR (4 * p) 1 3).toReal ≤ (deltaFour + 5 / (p : ℝ)) * p :=
          (div_le_iff₀ hp_pos).mp h2
        have h4 : (5 / (p : ℝ)) * p = 5 := div_mul_cancel₀ 5 hp_pos.ne'
        nlinarith
      have hmin : deltaR (4 * p) 1 3 = ⨅ r' : Fin (4 * p), deltaR (4 * p) 1 r' := by
        apply le_antisymm
        · refine le_iInf fun r' => ?_
          by_cases h3 : r'.1 = 3 ∨ r'.1 = 4 * p - 3
          · rcases h3 with hr3 | hr3'
            · rw [hr3]
            · rw [hr3', deltaR_symm (4 * p) 1 3 (by omega) le_rfl (by omega) (by omega) hcop3]
          · push Not at h3
            have hgt := (deltaR_four_mul_prime_other_gt hp (by omega) r' h3.1 h3.2).2 (by omega)
            rw [il_four_mul_prime hp (by omega)] at hgt
            rw [← EReal.coe_toReal hne_top hne_bot]
            exact le_of_lt (lt_trans (by exact_mod_cast hδ3_lt) hgt)
        · exact iInf_le (fun r' : Fin (4 * p) => deltaR (4 * p) 1 r') ⟨3, by omega⟩
      obtain ⟨_, _, _, αc, hαc_eq, hαc_ge, _, _, hcn_eq⟩ :=
        thm_III_1_c (4 * p) 1 (by omega) le_rfl 3 (by omega) hmin hcop3 hpos_end hneg_end
      unfold be
      rw [hcn_eq, hαc_eq, il_four_mul_prime hp (by omega)]
      have hden1 : ((p : ℝ) + 1) - (deltaR (4 * p) 1 3).toReal ≠ 0 := by linarith
      have hden2 : (1 : ℝ) - (deltaR (4 * p) 1 3).toReal / ((p : ℝ) + 1) ≠ 0 := by
        rw [sub_ne_zero]; intro h
        have : (deltaR (4 * p) 1 3).toReal = (p : ℝ) + 1 := by
          have := (div_eq_one_iff_eq (by positivity : ((p : ℝ) + 1) ≠ 0)).mp h.symm
          exact this
        linarith
      field_simp [hden1, hden2, (by positivity : ((p : ℝ) + 1) ≠ 0)]; ring
    have hcont_div : Tendsto (fun x : ℝ => x / (1 - x)) (𝓝 deltaFour) (𝓝 (deltaFour / (1 - deltaFour))) :=
      (continuousAt_id.div (continuousAt_const.sub continuousAt_id) (by dsimp; linarith)).tendsto
    exact (hcont_div.comp hratio_tend).congr' (hbe_ev.mono fun p hp => hp.symm)
  exact ⟨deltaFour_isGreatest.1, htend, hc4_pos, hd4_lt31, hc4_err, hd4_err⟩

/-- Theorem III.2, consequence: `lim sup_{n → ∞} be(tgcd_n) ≥ c_4 > 0`, so for `k = 1` neither
`be(tgcd_n) = O(1/n)` nor `be(tgcd_n) → 0`. -/
theorem thm_III_2_limsup :
    (∀ ε : ℝ, 0 < ε → ∃ᶠ n in atTop, cFour - ε < be n (tgcd n 1)) ∧ 0 < cFour ∧
      ¬ Asymptotics.IsBigO atTop (fun n : ℕ => be n (tgcd n 1)) (fun n : ℕ => (1 : ℝ) / n) ∧
      ¬ Tendsto (fun n : ℕ => be n (tgcd n 1)) atTop (𝓝 0) := by
  obtain ⟨_, htend, hc4_pos, _, _, _⟩ := thm_III_2_iii
  have hfreq : ∀ ε : ℝ, 0 < ε → ∃ᶠ n in atTop, cFour - ε < be n (tgcd n 1) := by
    intro ε hε
    have hev : ∀ᶠ p : ℕ in atTop ⊓ 𝓟 {p : ℕ | p.Prime}, cFour - ε < be (4 * p) (tgcd (4 * p) 1) :=
      htend.eventually (Ioi_mem_nhds (by linarith))
    rw [Filter.eventually_inf_principal, Filter.eventually_atTop] at hev
    rcases hev with ⟨N, hN⟩
    rw [Filter.frequently_atTop]
    intro M
    obtain ⟨p, hp_ge, hp_prime⟩ := Nat.exists_infinite_primes (max M N)
    refine ⟨4 * p, ?_, hN p (le_trans (le_max_right _ _) hp_ge) hp_prime⟩
    have : M ≤ p := le_trans (le_max_left _ _) hp_ge
    omega
  have hnot_tend : ¬ Tendsto (fun n : ℕ => be n (tgcd n 1)) atTop (𝓝 0) := by
    intro ht0
    have hev : ∀ᶠ n : ℕ in atTop, be n (tgcd n 1) < cFour / 2 :=
      ht0.eventually (Iio_mem_nhds (by linarith))
    have hfr := hfreq (cFour / 2) (by linarith)
    rcases (hfr.and_eventually hev).exists with ⟨n, h1, h2⟩
    linarith
  have hnot_bigO : ¬ Asymptotics.IsBigO atTop (fun n : ℕ => be n (tgcd n 1)) (fun n : ℕ => (1 : ℝ) / n) := by
    intro hO
    apply hnot_tend
    have h1n : Tendsto (fun n : ℕ => (1 : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
      tendsto_one_div_atTop_nhds_zero_nat
    exact hO.trans_tendsto h1n
  exact ⟨hfreq, hc4_pos, hnot_bigO, hnot_tend⟩

end MandelRobinsBoundingErrorAndExactness
