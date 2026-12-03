/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MandelRobinsBoundingErrorAndExactness.Defs
public import MandelRobinsBoundingErrorAndExactness.PartII.HomotopyUtils

import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Topology.ContinuousMap.StoneWeierstrass

/-!
# Elementary Brouwer Degree and Dimension Non-Equivalence for Spheres and Wedges

This module provides a pure-kernel, self-contained analytic Brouwer degree
`sphereDeg : C(sphereS d, sphereS d) → ℝ` (`1 ≤ d`) via Heinz's integral formula,
together with an elementary volume-counting null-homotopy theorem for maps
`sphereS m → sphereS n` (`m < n`, `1 ≤ n`), yielding:

* `not_homotopyEquiv_unit_sphereS` (`1 ≤ d`)
* `not_homotopyEquiv_unit_wedgeS` (`1 ≤ d`)
* `not_homotopyEquiv_sphereS_wedgeS` (`1 ≤ d'`, `1 ≤ d`)

which are used to prove the reverse (`→`) direction of the `WedgeCase`
classification in Theorem II.3(b).
-/

set_option autoImplicit false

open Set Filter Topology MeasureTheory Matrix
open scoped ContDiff BigOperators

namespace MandelRobinsBoundingErrorAndExactness

section ElementaryAnalysis

/-! ### 1. Euclidean norm squared, smooth cutoffs, and normalized bumps on `Fin m → ℝ` -/

private def sqNorm {m : ℕ} (x : Fin m → ℝ) : ℝ := ∑ i : Fin m, (x i) ^ 2

private lemma sqNorm_nonneg {m : ℕ} (x : Fin m → ℝ) : 0 ≤ sqNorm x :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

private lemma sqNorm_smul {m : ℕ} (c : ℝ) (x : Fin m → ℝ) :
    sqNorm (c • x) = c ^ 2 * sqNorm x := by
  simp only [sqNorm, Pi.smul_apply, smul_eq_mul, mul_pow, Finset.mul_sum]

private lemma sqNorm_zero {m : ℕ} : sqNorm (0 : Fin m → ℝ) = 0 := by
  simp [sqNorm]

private lemma sqNorm_euclid {m : ℕ} (u : EuclideanSpace ℝ (Fin m)) :
    sqNorm (fun i => u i) = ‖u‖ ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  simp [sqNorm]

private lemma contDiff_sqNorm {m : ℕ} : ContDiff ℝ ∞ (sqNorm (m := m)) := by
  unfold sqNorm
  exact ContDiff.sum fun i _ =>
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) i).contDiff).pow 2

private lemma differentiableAt_finset_prod {m : ℕ} {ι : Type*} {s : Finset ι}
    {f : ι → (Fin m → ℝ) → ℝ} {x : Fin m → ℝ}
    (hf : ∀ i ∈ s, DifferentiableAt ℝ (f i) x) :
    DifferentiableAt ℝ (fun y => ∏ i ∈ s, f i y) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma contDiff_finset_prod {m : ℕ} {ι : Type*} {n : WithTop ℕ∞} {s : Finset ι}
    {f : ι → (Fin m → ℝ) → ℝ}
    (hf : ∀ i ∈ s, ContDiff ℝ n (f i)) :
    ContDiff ℝ n (fun y => ∏ i ∈ s, f i y) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using contDiff_const
  | insert a s ha ih =>
    simp_rw [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma norm_le_sqNorm_of_mem_sphere {m : ℕ} {x : Fin m → ℝ} (hx : sqNorm x = 1) (i : Fin m) :
    |x i| ≤ 1 := by
  have h1 : (x i) ^ 2 ≤ 1 := by
    rw [← hx]
    exact Finset.single_le_sum (fun j _ => sq_nonneg (x j)) (Finset.mem_univ i)
  nlinarith [sq_abs (x i), abs_nonneg (x i)]

/-- Smooth 1D cutoff `radFactor : ℝ → ℝ`: `0` on `(-∞, 1/8]`, `1` on `[1/4, ∞)`,
taking values in `[0, 1]`. -/
private noncomputable def radBump : ContDiffBump (0 : ℝ) :=
  ⟨1 / 8, 1 / 4, by norm_num, by norm_num⟩

private noncomputable def radFactor (r : ℝ) : ℝ :=
  if r ≤ 1 / 16 then 0 else 1 - radBump r

private lemma radFactor_eq_zero_of_le {r : ℝ} (hr : r ≤ 1 / 8) : radFactor r = 0 := by
  unfold radFactor
  split_ifs with h
  · rfl
  · have hmem : r ∈ Metric.closedBall (0 : ℝ) radBump.rIn := by
      rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_le]
      change -(1 / 8 : ℝ) ≤ r ∧ r ≤ 1 / 8
      constructor <;> linarith
    rw [radBump.one_of_mem_closedBall hmem, sub_self]

private lemma radFactor_eq_one_of_ge {r : ℝ} (hr : 1 / 4 ≤ r) : radFactor r = 1 := by
  unfold radFactor
  have h1 : ¬ r ≤ 1 / 16 := by linarith
  rw [ite_eq_right h1]
  have hnotmem : r ∉ Function.support radBump := by
    rw [radBump.support_eq, Metric.mem_ball, dist_zero_right, Real.norm_eq_abs]
    change ¬ |r| < 1 / 4
    rw [abs_of_nonneg (by linarith)]
    linarith
  rw [Function.notMem_support.mp hnotmem, sub_zero]

private lemma radFactor_nonneg (r : ℝ) : 0 ≤ radFactor r := by
  unfold radFactor
  split_ifs
  · exact le_rfl
  · linarith [radBump.le_one (x := r)]

private lemma radFactor_le_one (r : ℝ) : radFactor r ≤ 1 := by
  unfold radFactor
  split_ifs
  · norm_num
  · linarith [radBump.nonneg (x := r)]

private lemma contDiff_radFactor : ContDiff ℝ ∞ radFactor := by
  rw [contDiff_iff_contDiffAt]
  intro r
  by_cases hr : r < 1 / 8
  · have hev : radFactor =ᶠ[𝓝 r] (fun _ => (0 : ℝ)) := by
      filter_upwards [Iio_mem_nhds hr] with y hy
      exact radFactor_eq_zero_of_le (le_of_lt hy)
    exact contDiffAt_const.congr_of_eventuallyEq hev
  · have hr' : (1 / 16 : ℝ) < r := by linarith
    have hev : radFactor =ᶠ[𝓝 r] (fun y => 1 - radBump y) := by
      filter_upwards [Ioi_mem_nhds hr'] with y hy
      unfold radFactor
      rw [ite_eq_right (not_le.mpr hy)]
    exact (contDiffAt_const.sub radBump.contDiff.contDiffAt).congr_of_eventuallyEq hev

/-- Smooth radial extension of a smooth map `f : ℝ^m → ℝ^m` sending `S^{m-1}` to `S^{m-1}`. -/
private noncomputable def radExt {m : ℕ} (f : (Fin m → ℝ) → (Fin m → ℝ)) (x : Fin m → ℝ) :
    Fin m → ℝ :=
  if sqNorm x ≤ 1 / 16 then 0
  else (radFactor (sqNorm x) * Real.sqrt (sqNorm x)) • f ((Real.sqrt (sqNorm x))⁻¹ • x)

private lemma radExt_eq_zero_of_sqNorm_le {m : ℕ} (f : (Fin m → ℝ) → (Fin m → ℝ))
    {x : Fin m → ℝ} (hx : sqNorm x ≤ 1 / 8) : radExt f x = 0 := by
  unfold radExt
  split_ifs
  · rfl
  · rw [radFactor_eq_zero_of_le hx, zero_mul, zero_smul]

private lemma radExt_eq_of_sqNorm_ge {m : ℕ} (f : (Fin m → ℝ) → (Fin m → ℝ))
    {x : Fin m → ℝ} (hx : 1 / 4 ≤ sqNorm x) :
    radExt f x = Real.sqrt (sqNorm x) • f ((Real.sqrt (sqNorm x))⁻¹ • x) := by
  unfold radExt
  rw [ite_eq_right (by linarith), radFactor_eq_one_of_ge hx, one_mul]

private lemma contDiff_radExt {m : ℕ} {f : (Fin m → ℝ) → (Fin m → ℝ)}
    (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (radExt f) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : sqNorm x < 1 / 8
  · have hopen : IsOpen {y : Fin m → ℝ | sqNorm y < 1 / 8} :=
      isOpen_lt contDiff_sqNorm.continuous continuous_const
    have hev : radExt f =ᶠ[𝓝 x] (fun _ => (0 : Fin m → ℝ)) := by
      filter_upwards [hopen.mem_nhds hx] with y hy
      exact radExt_eq_zero_of_sqNorm_le f (le_of_lt hy)
    exact contDiffAt_const.congr_of_eventuallyEq hev
  · have hx' : (1 / 16 : ℝ) < sqNorm x := by linarith
    have hopen : IsOpen {y : Fin m → ℝ | (1 / 16 : ℝ) < sqNorm y} :=
      isOpen_lt continuous_const contDiff_sqNorm.continuous
    have hev : radExt f =ᶠ[𝓝 x]
        (fun y => (radFactor (sqNorm y) * Real.sqrt (sqNorm y)) • f ((Real.sqrt (sqNorm y))⁻¹ • y)) := by
      filter_upwards [hopen.mem_nhds hx'] with y hy
      unfold radExt
      rw [ite_eq_right (not_le.mpr hy)]
    have hsq_pos : 0 < sqNorm x := by linarith
    have hsqrt_pos : Real.sqrt (sqNorm x) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hsq_pos)
    have hsqrt_cd : ContDiffAt ℝ ∞ (fun y => Real.sqrt (sqNorm y)) x :=
      (ContDiffAt.sqrt contDiff_sqNorm.contDiffAt (ne_of_gt hsq_pos))
    have hrf_cd : ContDiffAt ℝ ∞ (fun y => radFactor (sqNorm y)) x :=
      contDiff_radFactor.contDiffAt.comp x contDiff_sqNorm.contDiffAt
    have hinv_cd : ContDiffAt ℝ ∞ (fun y => (Real.sqrt (sqNorm y))⁻¹ • y) x :=
      (hsqrt_cd.inv hsqrt_pos).smul contDiffAt_id
    have hf_cd : ContDiffAt ℝ ∞ (fun y => f ((Real.sqrt (sqNorm y))⁻¹ • y)) x :=
      hf.contDiffAt.comp x hinv_cd
    exact ((hrf_cd.mul hsqrt_cd).smul hf_cd).congr_of_eventuallyEq hev

private lemma sqNorm_radExt {m : ℕ} {f : (Fin m → ℝ) → (Fin m → ℝ)}
    (hfS : ∀ u, sqNorm u = 1 → sqNorm (f u) = 1) (x : Fin m → ℝ) :
    sqNorm (radExt f x) = (radFactor (sqNorm x)) ^ 2 * sqNorm x := by
  unfold radExt
  split_ifs with h
  · rw [sqNorm_zero, radFactor_eq_zero_of_le (by linarith), zero_pow (by norm_num), zero_mul]
  · have hpos : 0 < sqNorm x := by linarith
    have hunit : sqNorm ((Real.sqrt (sqNorm x))⁻¹ • x) = 1 := by
      rw [sqNorm_smul, inv_pow, Real.sq_sqrt (le_of_lt hpos), inv_mul_cancel₀ (ne_of_gt hpos)]
    rw [sqNorm_smul, hfS _ hunit, mul_one, mul_pow, Real.sq_sqrt (le_of_lt hpos)]

private lemma sqNorm_radExt_le {m : ℕ} {f : (Fin m → ℝ) → (Fin m → ℝ)}
    (hfS : ∀ u, sqNorm u = 1 → sqNorm (f u) = 1) (x : Fin m → ℝ) :
    sqNorm (radExt f x) ≤ sqNorm x := by
  rw [sqNorm_radExt hfS]
  have h1 : (radFactor (sqNorm x)) ^ 2 ≤ 1 := by
    nlinarith [radFactor_nonneg (sqNorm x), radFactor_le_one (sqNorm x)]
  nlinarith [sqNorm_nonneg x]

private lemma sqNorm_radExt_eq_of_ge {m : ℕ} {f : (Fin m → ℝ) → (Fin m → ℝ)}
    (hfS : ∀ u, sqNorm u = 1 → sqNorm (f u) = 1) {x : Fin m → ℝ} (hx : 1 / 4 ≤ sqNorm x) :
    sqNorm (radExt f x) = sqNorm x := by
  rw [sqNorm_radExt hfS, radFactor_eq_one_of_ge hx, one_pow, one_mul]

private lemma radExt_comp_eq_of_ge {m : ℕ} {f g : (Fin m → ℝ) → (Fin m → ℝ)}
    (hgS : ∀ u, sqNorm u = 1 → sqNorm (g u) = 1) {x : Fin m → ℝ} (hx : 1 / 4 ≤ sqNorm x) :
    radExt f (radExt g x) = radExt (f ∘ g) x := by
  have hgx : sqNorm (radExt g x) = sqNorm x := sqNorm_radExt_eq_of_ge hgS hx
  have hpos : 0 < Real.sqrt (sqNorm x) := Real.sqrt_pos.mpr (by linarith)
  rw [radExt_eq_of_sqNorm_ge f (by linarith), hgx, radExt_eq_of_sqNorm_ge g hx,
    radExt_eq_of_sqNorm_ge (f ∘ g) hx, smul_smul, inv_mul_cancel₀ (ne_of_gt hpos), one_smul]
  rfl

private lemma radExt_id_eq_of_ge {m : ℕ} {x : Fin m → ℝ} (hx : 1 / 4 ≤ sqNorm x) :
    radExt id x = x := by
  have hpos : 0 < Real.sqrt (sqNorm x) := Real.sqrt_pos.mpr (by linarith)
  rw [radExt_eq_of_sqNorm_ge id hx, id_eq, smul_smul, mul_inv_cancel₀ (ne_of_gt hpos), one_smul]

/-- Smooth radial extension of a smooth homotopy `H : ℝ × ℝ^m → ℝ^m` keeping `S^{m-1}` in `S^{m-1}`. -/
private noncomputable def radExtHom {m : ℕ} (H : ℝ × (Fin m → ℝ) → (Fin m → ℝ))
    (p : ℝ × (Fin m → ℝ)) : Fin m → ℝ :=
  radExt (fun u => H (p.1, u)) p.2

private lemma contDiff_radExtHom {m : ℕ} {H : ℝ × (Fin m → ℝ) → (Fin m → ℝ)}
    (hH : ContDiff ℝ ∞ H) : ContDiff ℝ ∞ (radExtHom H) := by
  rw [contDiff_iff_contDiffAt]
  rintro ⟨t, x⟩
  by_cases hx : sqNorm x < 1 / 8
  · have hopen : IsOpen {p : ℝ × (Fin m → ℝ) | sqNorm p.2 < 1 / 8} :=
      isOpen_lt (contDiff_sqNorm.continuous.comp continuous_snd) continuous_const
    have hev : radExtHom H =ᶠ[𝓝 (t, x)] (fun _ => (0 : Fin m → ℝ)) := by
      filter_upwards [hopen.mem_nhds hx] with p hp
      exact radExt_eq_zero_of_sqNorm_le _ (le_of_lt hp)
    exact contDiffAt_const.congr_of_eventuallyEq hev
  · have hx' : (1 / 16 : ℝ) < sqNorm x := by linarith
    have hopen : IsOpen {p : ℝ × (Fin m → ℝ) | (1 / 16 : ℝ) < sqNorm p.2} :=
      isOpen_lt continuous_const (contDiff_sqNorm.continuous.comp continuous_snd)
    have hev : radExtHom H =ᶠ[𝓝 (t, x)]
        (fun p => (radFactor (sqNorm p.2) * Real.sqrt (sqNorm p.2)) •
          H (p.1, (Real.sqrt (sqNorm p.2))⁻¹ • p.2)) := by
      filter_upwards [hopen.mem_nhds hx'] with p hp
      unfold radExtHom radExt
      rw [ite_eq_right (not_le.mpr hp)]
    have hsq_pos : 0 < sqNorm x := by linarith
    have hsqrt_pos : Real.sqrt (sqNorm x) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hsq_pos)
    have hsq_cd : ContDiffAt ℝ ∞ (fun p : ℝ × (Fin m → ℝ) => sqNorm p.2) (t, x) :=
      contDiff_sqNorm.contDiffAt.comp (t, x) contDiffAt_snd
    have hsqrt_cd : ContDiffAt ℝ ∞ (fun p : ℝ × (Fin m → ℝ) => Real.sqrt (sqNorm p.2)) (t, x) :=
      hsq_cd.sqrt (ne_of_gt hsq_pos)
    have hrf_cd : ContDiffAt ℝ ∞ (fun p : ℝ × (Fin m → ℝ) => radFactor (sqNorm p.2)) (t, x) :=
      contDiff_radFactor.contDiffAt.comp (t, x) hsq_cd
    have harg_cd : ContDiffAt ℝ ∞
        (fun p : ℝ × (Fin m → ℝ) => (p.1, (Real.sqrt (sqNorm p.2))⁻¹ • p.2)) (t, x) :=
      contDiffAt_fst.prodMk ((hsqrt_cd.inv hsqrt_pos).smul contDiffAt_snd)
    have hH_cd : ContDiffAt ℝ ∞
        (fun p : ℝ × (Fin m → ℝ) => H (p.1, (Real.sqrt (sqNorm p.2))⁻¹ • p.2)) (t, x) :=
      hH.contDiffAt.comp (t, x) harg_cd
    exact ((hrf_cd.mul hsqrt_cd).smul hH_cd).congr_of_eventuallyEq hev

/-- Helper: positive integral of any `ContDiffBump c` on `ℝ`. -/
private lemma contDiffBump_integral_pos (b : ContDiffBump (0 : ℝ)) :
    0 < ∫ t : ℝ, b t := by
  have hint : Integrable (fun t : ℝ => b t) :=
    b.continuous.integrable_of_hasCompactSupport b.hasCompactSupport
  have hle : (2 * b.rIn : ℝ) ≤ ∫ t : ℝ, b t := by
    have hIcc : ∫ t in Set.Icc (-b.rIn) b.rIn, (1 : ℝ) ≤ ∫ t in Set.Icc (-b.rIn) b.rIn, b t := by
      refine setIntegral_mono_on (integrableOn_const (by simp)) hint.integrableOn
        measurableSet_Icc fun t ht => ?_
      have hmem : t ∈ Metric.closedBall (0 : ℝ) b.rIn := by
        rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_le]
        exact ht
      rw [b.one_of_mem_closedBall hmem]
    have hfull : ∫ t in Set.Icc (-b.rIn) b.rIn, b t ≤ ∫ t : ℝ, b t :=
      setIntegral_le_integral hint (Eventually.of_forall fun t => b.nonneg)
    have hconst : ∫ t in Set.Icc (-b.rIn) b.rIn, (1 : ℝ) = 2 * b.rIn := by
      rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real, Real.volume_Icc,
        ENNReal.toReal_ofReal (by linarith [b.rIn_pos])]
      ring
    linarith
  linarith [b.rIn_pos]

private lemma contDiffBump_integral_pos_any (c : ℝ) (b : ContDiffBump c) :
    0 < ∫ t : ℝ, b t := by
  have hint : Integrable (fun t : ℝ => b t) :=
    b.continuous.integrable_of_hasCompactSupport b.hasCompactSupport
  have hle : (2 * b.rIn : ℝ) ≤ ∫ t : ℝ, b t := by
    have hIcc : ∫ t in Set.Icc (c - b.rIn) (c + b.rIn), (1 : ℝ) ≤
        ∫ t in Set.Icc (c - b.rIn) (c + b.rIn), b t := by
      refine setIntegral_mono_on (integrableOn_const (by simp)) hint.integrableOn
        measurableSet_Icc fun t ht => ?_
      have hmem : t ∈ Metric.closedBall c b.rIn := by
        rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
        constructor <;> linarith [ht.1, ht.2]
      rw [b.one_of_mem_closedBall hmem]
    have hfull : ∫ t in Set.Icc (c - b.rIn) (c + b.rIn), b t ≤ ∫ t : ℝ, b t :=
      setIntegral_le_integral hint (Eventually.of_forall fun t => b.nonneg)
    have hconst : ∫ t in Set.Icc (c - b.rIn) (c + b.rIn), (1 : ℝ) = 2 * b.rIn := by
      rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real, Real.volume_Icc,
        ENNReal.toReal_ofReal (by linarith [b.rIn_pos])]
      ring
    linarith
  linarith [b.rIn_pos]

/-- Normalized 1D bump function supported in `(-3/4, 3/4)` with integral `1`. -/
private noncomputable def bump1D : ContDiffBump (0 : ℝ) :=
  ⟨1 / 4, 3 / 4, by norm_num, by norm_num⟩

private noncomputable def eta1D (t : ℝ) : ℝ :=
  (∫ s : ℝ, bump1D s)⁻¹ * bump1D t

private lemma contDiff_eta1D : ContDiff ℝ ∞ eta1D :=
  contDiff_const.mul bump1D.contDiff

private lemma eta1D_eq_zero_of_abs_gt {t : ℝ} (ht : 3 / 4 ≤ |t|) : eta1D t = 0 := by
  unfold eta1D
  have hnotmem : t ∉ Function.support bump1D := by
    rw [bump1D.support_eq, Metric.mem_ball, dist_zero_right, Real.norm_eq_abs]
    change ¬ |t| < 3 / 4
    linarith
  rw [Function.notMem_support.mp hnotmem, mul_zero]

private lemma integral_eta1D_univ : ∫ t : ℝ, eta1D t = 1 := by
  unfold eta1D
  rw [integral_const_mul, inv_mul_cancel₀ (ne_of_gt (contDiffBump_integral_pos bump1D))]

private lemma integral_eta1D_Icc : ∫ t in Set.Icc (-1 : ℝ) 1, eta1D t = 1 := by
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
  · exact integral_eta1D_univ
  · intro t ht
    apply eta1D_eq_zero_of_abs_gt
    rw [Set.mem_Icc, not_and_or, not_le, not_le] at ht
    rcases ht with h | h
    · rw [abs_of_neg (by linarith)]; linarith
    · rw [abs_of_pos (by linarith)]; linarith

private lemma intervalIntegral_eta1D : ∫ t in (-1 : ℝ)..1, eta1D t = 1 := by
  rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
    ← MeasureTheory.integral_Icc_eq_integral_Ioc, integral_eta1D_Icc]

/-- Normalized smooth bump function `annulusBump m` on `Fin m → ℝ` (`m ≥ 1`),
supported strictly inside `{y | (5/8)^2 < sqNorm y < (7/8)^2}` (hence inside `[-7/8, 7/8]^m`),
with `∫ y in Icc (-2) 2, annulusBump m y = 1`. -/
private noncomputable def bumpCenter : ContDiffBump (3 / 4 : ℝ) :=
  ⟨1 / 32, 1 / 16, by norm_num, by norm_num⟩

private noncomputable def bumpSmall (m : ℕ) : ContDiffBump (0 : ℝ) :=
  ⟨1 / (32 * ((m : ℝ) + 1)), 1 / (16 * ((m : ℝ) + 1)), by positivity, by
    have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith⟩

private noncomputable def annulusBumpFactor (m : ℕ) (i : Fin m) (t : ℝ) : ℝ :=
  if i.1 = 0 then (∫ s : ℝ, bumpCenter s)⁻¹ * bumpCenter t
  else (∫ s : ℝ, bumpSmall m s)⁻¹ * bumpSmall m t

private noncomputable def annulusBump (m : ℕ) (y : Fin m → ℝ) : ℝ :=
  ∏ i : Fin m, annulusBumpFactor m i (y i)

private lemma contDiff_annulusBump (m : ℕ) : ContDiff ℝ ∞ (annulusBump m) := by
  unfold annulusBump
  refine contDiff_finset_prod fun i _ => ?_
  unfold annulusBumpFactor
  split_ifs
  · exact contDiff_const.mul (bumpCenter.contDiff.comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) i).contDiff)
  · exact contDiff_const.mul ((bumpSmall m).contDiff.comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) i).contDiff)

private lemma annulusBump_support {m : ℕ} (hm : 1 ≤ m) {y : Fin m → ℝ} (hy : annulusBump m y ≠ 0) :
    (5 / 8 : ℝ) ^ 2 < sqNorm y ∧ sqNorm y < (7 / 8 : ℝ) ^ 2 ∧ ∀ i, |y i| ≤ 7 / 8 := by
  have hfac : ∀ i : Fin m, annulusBumpFactor m i (y i) ≠ 0 := by
    intro i hi
    exact hy (Finset.prod_eq_zero (Finset.mem_univ i) hi)
  have h0_mem : y ⟨0, by omega⟩ ∈ Metric.ball (3 / 4 : ℝ) (1 / 16) := by
    have h := hfac ⟨0, by omega⟩
    unfold annulusBumpFactor at h
    simp only [↓reduceIte, ne_eq, mul_eq_zero, not_or] at h
    have hs : y ⟨0, by omega⟩ ∈ Function.support bumpCenter := h.2
    rwa [bumpCenter.support_eq] at hs
  have h0_bounds : (11 / 16 : ℝ) < y ⟨0, by omega⟩ ∧ y ⟨0, by omega⟩ < 13 / 16 := by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at h0_mem
    constructor <;> linarith
  have hi_bounds : ∀ i : Fin m, i.1 ≠ 0 → |y i| < 1 / (16 * ((m : ℝ) + 1)) := by
    intro i hi
    have h := hfac i
    unfold annulusBumpFactor at h
    rw [ite_eq_right hi] at h
    have hs : y i ∈ Function.support (bumpSmall m) := (mul_ne_zero_iff.mp h).2
    rw [(bumpSmall m).support_eq, Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hs
    exact hs
  have hlow : (5 / 8 : ℝ) ^ 2 < sqNorm y := by
    have hle : (y ⟨0, by omega⟩) ^ 2 ≤ sqNorm y :=
      Finset.single_le_sum (fun j _ => sq_nonneg (y j)) (Finset.mem_univ _)
    nlinarith [h0_bounds.1]
  have hhigh : sqNorm y < (7 / 8 : ℝ) ^ 2 := by
    have hsplit : sqNorm y = (y ⟨0, by omega⟩) ^ 2 +
        ∑ i ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin m), (y i) ^ 2 := by
      unfold sqNorm
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ _)]
    have htail : ∑ i ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin m), (y i) ^ 2 ≤
        ((m : ℝ) + 1) * (1 / (16 * ((m : ℝ) + 1))) ^ 2 := by
      have hterm : ∀ i ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin m),
          (y i) ^ 2 ≤ (1 / (16 * ((m : ℝ) + 1))) ^ 2 := by
        intro i hi
        have hne : i.1 ≠ 0 := fun h => (Finset.mem_erase.mp hi).1 (Fin.ext h)
        have habs := hi_bounds i hne
        nlinarith [sq_abs (y i), abs_nonneg (y i)]
      calc ∑ i ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin m), (y i) ^ 2
          ≤ ∑ _i ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin m), (1 / (16 * ((m : ℝ) + 1))) ^ 2 :=
            Finset.sum_le_sum hterm
        _ = ((Finset.univ.erase (⟨0, by omega⟩ : Fin m)).card : ℝ) * (1 / (16 * ((m : ℝ) + 1))) ^ 2 := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ((m : ℝ) + 1) * (1 / (16 * ((m : ℝ) + 1))) ^ 2 := by
            have hc : ((Finset.univ.erase (⟨0, by omega⟩ : Fin m)).card : ℝ) ≤ (m : ℝ) + 1 := by
              have h1 : (Finset.univ.erase (⟨0, by omega⟩ : Fin m)).card ≤ m := by
                calc (Finset.univ.erase (⟨0, by omega⟩ : Fin m)).card
                    ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_le_card (Finset.erase_subset _ _)
                  _ = m := Fintype.card_fin m
              exact_mod_cast (by omega : (Finset.univ.erase (⟨0, by omega⟩ : Fin m)).card ≤ m + 1)
            gcongr
    have htail2 : ((m : ℝ) + 1) * (1 / (16 * ((m : ℝ) + 1))) ^ 2 ≤ 1 / 256 := by
      have hm1 : (1 : ℝ) ≤ (m : ℝ) + 1 := by
        have : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
        linarith
      have hsimp : ((m : ℝ) + 1) * (1 / (16 * ((m : ℝ) + 1))) ^ 2 = 1 / (256 * ((m : ℝ) + 1)) := by
        field_simp
        ring
      rw [hsimp]
      exact one_div_le_one_div_of_le (by norm_num) (by nlinarith)
    nlinarith [h0_bounds.1, h0_bounds.2, hsplit, htail, htail2]
  refine ⟨hlow, hhigh, fun i => ?_⟩
  by_cases hi : i.1 = 0
  · have : i = ⟨0, by omega⟩ := Fin.ext hi
    rw [this, abs_of_pos (by linarith)]
    linarith [h0_bounds.2]
  · have hlt := hi_bounds i hi
    have hm1 : (1 : ℝ) ≤ (m : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) m]
    have hle : 1 / (16 * ((m : ℝ) + 1)) ≤ 1 / 16 :=
      one_div_le_one_div_of_le (by norm_num) (by nlinarith)
    linarith

private lemma integral_annulusBump_univ (m : ℕ) :
    ∫ y : Fin m → ℝ, annulusBump m y = 1 := by
  unfold annulusBump
  rw [MeasureTheory.integral_fin_nat_prod_volume_eq_prod]
  refine Finset.prod_eq_one fun i _ => ?_
  unfold annulusBumpFactor
  split_ifs
  · rw [integral_const_mul, inv_mul_cancel₀ (ne_of_gt (contDiffBump_integral_pos_any _ bumpCenter))]
  · rw [integral_const_mul, inv_mul_cancel₀ (ne_of_gt (contDiffBump_integral_pos (bumpSmall m)))]

private lemma integral_annulusBump_box {m : ℕ} (hm : 1 ≤ m) {R : ℝ} (hR : 1 ≤ R) :
    ∫ y in Set.Icc (fun _ : Fin m => -R) (fun _ : Fin m => R), annulusBump m y = 1 := by
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
  · exact integral_annulusBump_univ m
  · intro y hy
    by_contra hne
    have hsupp := (annulusBump_support hm hne).2.2
    apply hy
    rw [Set.mem_Icc]
    exact ⟨fun i => by linarith [(abs_le.mp (hsupp i)).1],
      fun i => by linarith [(abs_le.mp (hsupp i)).2]⟩

/-! ### 2. Partial derivatives, Jacobian adjugate, and Piola identity -/

private noncomputable def pderiv {m : ℕ} (f : (Fin m → ℝ) → ℝ) (j : Fin m) (x : Fin m → ℝ) : ℝ :=
  fderiv ℝ f x (Pi.single j 1)

private lemma pderiv_eq_of_hasFDerivAt {m : ℕ} {f : (Fin m → ℝ) → ℝ} {L : (Fin m → ℝ) →L[ℝ] ℝ}
    {x : Fin m → ℝ} (hf : HasFDerivAt f L x) (j : Fin m) :
    pderiv f j x = L (Pi.single j 1) := by
  rw [pderiv, hf.fderiv]

private lemma linear_apply_eq_sum_pderiv {m : ℕ} {f : (Fin m → ℝ) → ℝ} {L : (Fin m → ℝ) →L[ℝ] ℝ}
    {x : Fin m → ℝ} (hf : HasFDerivAt f L x) (v : Fin m → ℝ) :
    L v = ∑ j : Fin m, v j * pderiv f j x := by
  have hv : v = ∑ j : Fin m, v j • Pi.single j (1 : ℝ) := by
    ext k
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hv]
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, smul_eq_mul, pderiv_eq_of_hasFDerivAt hf]

private lemma pderiv_const {m : ℕ} (c : ℝ) (j : Fin m) (x : Fin m → ℝ) :
    pderiv (fun _ => c) j x = 0 := by
  simp [pderiv]

private lemma pderiv_add {m : ℕ} {f g : (Fin m → ℝ) → ℝ} {x : Fin m → ℝ}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (j : Fin m) :
    pderiv (fun y => f y + g y) j x = pderiv f j x + pderiv g j x := by
  have h := (hf.hasFDerivAt.fun_add hg.hasFDerivAt).fderiv
  simp only [pderiv, h, _root_.add_apply]

private lemma pderiv_sub {m : ℕ} {f g : (Fin m → ℝ) → ℝ} {x : Fin m → ℝ}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (j : Fin m) :
    pderiv (fun y => f y - g y) j x = pderiv f j x - pderiv g j x := by
  have h := (hf.hasFDerivAt.fun_sub hg.hasFDerivAt).fderiv
  simp only [pderiv, h, _root_.sub_apply]

private lemma pderiv_mul {m : ℕ} {f g : (Fin m → ℝ) → ℝ} {x : Fin m → ℝ}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (j : Fin m) :
    pderiv (fun y => f y * g y) j x = pderiv f j x * g x + f x * pderiv g j x := by
  have h := (hf.hasFDerivAt.fun_mul hg.hasFDerivAt).fderiv
  simp only [pderiv, h, _root_.add_apply, _root_.smul_apply, smul_eq_mul]
  ring

private lemma pderiv_const_mul {m : ℕ} (c : ℝ) {f : (Fin m → ℝ) → ℝ} {x : Fin m → ℝ}
    (hf : DifferentiableAt ℝ f x) (j : Fin m) :
    pderiv (fun y => c * f y) j x = c * pderiv f j x := by
  rw [pderiv_mul (differentiableAt_const c) hf, pderiv_const, zero_mul, zero_add]

private lemma pderiv_finset_sum {m : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → (Fin m → ℝ) → ℝ) {x : Fin m → ℝ}
    (hf : ∀ i ∈ s, DifferentiableAt ℝ (f i) x) (j : Fin m) :
    pderiv (fun y => ∑ i ∈ s, f i y) j x = ∑ i ∈ s, pderiv (f i) j x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [pderiv_const]
  | insert a s ha ih =>
    have ha_diff : DifferentiableAt ℝ (f a) x := hf a (Finset.mem_insert_self a s)
    have hs_diff : DifferentiableAt ℝ (fun y => ∑ i ∈ s, f i y) x :=
      DifferentiableAt.fun_sum fun i hi => hf i (Finset.mem_insert_of_mem hi)
    simp_rw [Finset.sum_insert ha]
    rw [pderiv_add ha_diff hs_diff, ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

private lemma pderiv_finset_prod {m : ℕ} {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (f : ι → (Fin m → ℝ) → ℝ) {x : Fin m → ℝ}
    (hf : ∀ i ∈ s, DifferentiableAt ℝ (f i) x) (j : Fin m) :
    pderiv (fun y => ∏ i ∈ s, f i y) j x =
      ∑ i ∈ s, pderiv (f i) j x * ∏ k ∈ s.erase i, f k x := by
  induction s using Finset.induction_on with
  | empty => simp [pderiv_const]
  | insert a s ha ih =>
    have ha_diff : DifferentiableAt ℝ (f a) x := hf a (Finset.mem_insert_self a s)
    have hs_diff : DifferentiableAt ℝ (fun y => ∏ i ∈ s, f i y) x :=
      differentiableAt_finset_prod fun i hi => hf i (Finset.mem_insert_of_mem hi)
    simp_rw [Finset.prod_insert ha]
    rw [pderiv_mul ha_diff hs_diff, ih fun i hi => hf i (Finset.mem_insert_of_mem hi),
      Finset.sum_insert ha, Finset.erase_insert ha, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i hi => ?_
    have hne : a ≠ i := fun h => ha (h ▸ hi)
    rw [Finset.erase_insert_of_ne hne, Finset.prod_insert (by simp [ha])]
    ring

private lemma pderiv_comp {m : ℕ} {F : (Fin m → ℝ) → (Fin m → ℝ)} {ψ : (Fin m → ℝ) → ℝ}
    {x : Fin m → ℝ} (hψ : DifferentiableAt ℝ ψ (F x)) (hF : DifferentiableAt ℝ F x) (j : Fin m) :
    pderiv (fun y => ψ (F y)) j x =
      ∑ r : Fin m, pderiv ψ r (F x) * pderiv (fun y => F y r) j x := by
  have hcomp : HasFDerivAt (fun y => ψ (F y)) ((fderiv ℝ ψ (F x)).comp (fderiv ℝ F x)) x :=
    hψ.hasFDerivAt.comp x hF.hasFDerivAt
  rw [pderiv_eq_of_hasFDerivAt hcomp, ContinuousLinearMap.comp_apply,
    linear_apply_eq_sum_pderiv hψ.hasFDerivAt]
  refine Finset.sum_congr rfl fun r _ => ?_
  have hFr : HasFDerivAt (fun y => F y r) ((ContinuousLinearMap.proj r).comp (fderiv ℝ F x)) x :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) r).hasFDerivAt.comp x hF.hasFDerivAt
  rw [pderiv_eq_of_hasFDerivAt hFr]
  simp [mul_comm]

private lemma contDiff_pderiv {m : ℕ} {n : ℕ∞} {f : (Fin m → ℝ) → ℝ}
    (hf : ContDiff ℝ (n + 1) f) (j : Fin m) :
    ContDiff ℝ n (pderiv f j) := by
  have hfd : ContDiff ℝ n (fderiv ℝ f) := hf.fderiv_right (by simp)
  exact (ContinuousLinearMap.apply ℝ ℝ (Pi.single j (1 : ℝ))).contDiff.comp hfd

private lemma pderiv_comm {m : ℕ} {f : (Fin m → ℝ) → ℝ} (hf : ContDiff ℝ 2 f)
    (j k : Fin m) (x : Fin m → ℝ) :
    pderiv (pderiv f k) j x = pderiv (pderiv f j) k x := by
  have hfd : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num) x
  have h1 : HasFDerivAt (pderiv f k)
      ((ContinuousLinearMap.apply ℝ ℝ (Pi.single k (1 : ℝ))).comp (fderiv ℝ (fderiv ℝ f) x)) x := by
    unfold pderiv
    exact ((ContinuousLinearMap.apply ℝ ℝ (Pi.single k (1 : ℝ))).hasFDerivAt (x := fderiv ℝ f x)).comp
      x hfd.hasFDerivAt
  have h2 : HasFDerivAt (pderiv f j)
      ((ContinuousLinearMap.apply ℝ ℝ (Pi.single j (1 : ℝ))).comp (fderiv ℝ (fderiv ℝ f) x)) x := by
    unfold pderiv
    exact ((ContinuousLinearMap.apply ℝ ℝ (Pi.single j (1 : ℝ))).hasFDerivAt (x := fderiv ℝ f x)).comp
      x hfd.hasFDerivAt
  rw [pderiv_eq_of_hasFDerivAt h1, pderiv_eq_of_hasFDerivAt h2]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply]
  exact (hf.contDiffAt.isSymmSndFDerivAt (by simp)).eq (Pi.single j 1) (Pi.single k 1)

/-- Jacobian matrix of `F : ℝ^m → ℝ^m` at `x`: `(jacMat F x) i j = ∂_j F_i (x)`. -/
private noncomputable def jacMat {m : ℕ} (F : (Fin m → ℝ) → (Fin m → ℝ)) (x : Fin m → ℝ) :
    Matrix (Fin m) (Fin m) ℝ :=
  fun i j => pderiv (fun y => F y i) j x

private lemma jacMat_comp {m : ℕ} {F G : (Fin m → ℝ) → (Fin m → ℝ)} {x : Fin m → ℝ}
    (hF : DifferentiableAt ℝ F (G x)) (hG : DifferentiableAt ℝ G x) :
    jacMat (F ∘ G) x = jacMat F (G x) * jacMat G x := by
  ext i j
  simp only [jacMat, Matrix.mul_apply, Function.comp_apply]
  have hFi : DifferentiableAt ℝ (fun y => F y i) (G x) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) i).differentiableAt.comp (G x) hF
  exact pderiv_comp hFi hG j

private lemma jacMat_id {m : ℕ} (x : Fin m → ℝ) : jacMat (id : (Fin m → ℝ) → (Fin m → ℝ)) x = 1 := by
  ext i j
  have h := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) i).hasFDerivAt (x := x)
  change pderiv (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) i) j x = _
  rw [pderiv_eq_of_hasFDerivAt h]
  simp [Matrix.one_apply, Pi.single_apply]

private lemma adjugate_entry_perm {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) (j i : Fin m) :
    A.adjugate j i =
      ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin m) => σ j = i),
        (Equiv.Perm.sign σ : ℝ) * ∏ k ∈ Finset.univ.erase j, A (σ k) k := by
  rw [Matrix.adjugate_apply, Matrix.det_apply', Finset.sum_filter]
  refine Finset.sum_congr rfl fun σ _ => ?_
  by_cases h : σ j = i
  · rw [ite_eq_left h]
    congr 1
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
    have hself : A.updateRow i (Pi.single j 1) (σ j) j = 1 := by
      rw [h, Matrix.updateRow_self, Pi.single_eq_same]
    rw [hself, one_mul]
    refine Finset.prod_congr rfl fun k hk => ?_
    have hne : σ k ≠ i := fun heq => (Finset.mem_erase.mp hk).1 (σ.injective (heq.trans h.symm))
    rw [Matrix.updateRow_ne hne]
  · rw [ite_eq_right h]
    have hzero : ∏ k : Fin m, A.updateRow i (Pi.single j 1) (σ k) k = 0 := by
      refine Finset.prod_eq_zero (Finset.mem_univ (σ⁻¹ i)) ?_
      have hinv : σ (σ⁻¹ i) = i := σ.apply_symm_apply i
      have hne : σ⁻¹ i ≠ j := fun heq => h (by rw [← heq, hinv])
      rw [hinv, Matrix.updateRow_self, Pi.single_eq_of_ne hne]
    rw [hzero, mul_zero]

private lemma pderiv_det {d m : ℕ} (A : (Fin d → ℝ) → Matrix (Fin m) (Fin m) ℝ)
    {x : Fin d → ℝ} (hA : ∀ r c, DifferentiableAt ℝ (fun y => A y r c) x) (l : Fin d) :
    pderiv (fun y => (A y).det) l x =
      ∑ j : Fin m, ∑ i : Fin m, (A x).adjugate j i * pderiv (fun y => A y i j) l x := by
  have hdet : (fun y => (A y).det) =
      fun y => ∑ σ : Equiv.Perm (Fin m), (Equiv.Perm.sign σ : ℝ) * ∏ k : Fin m, A y (σ k) k := by
    ext y; exact Matrix.det_apply' (A y)
  rw [hdet, pderiv_finset_sum]
  · calc ∑ σ : Equiv.Perm (Fin m), pderiv (fun y => (Equiv.Perm.sign σ : ℝ) * ∏ k : Fin m, A y (σ k) k) l x
        = ∑ σ : Equiv.Perm (Fin m),
            (Equiv.Perm.sign σ : ℝ) *
              ∑ j : Fin m, pderiv (fun y => A y (σ j) j) l x *
                ∏ k ∈ Finset.univ.erase j, A x (σ k) k := by
          refine Finset.sum_congr rfl fun σ _ => ?_
          rw [pderiv_const_mul _ (differentiableAt_finset_prod fun k _ => hA (σ k) k),
            pderiv_finset_prod _ _ (fun k _ => hA (σ k) k)]
      _ = ∑ σ : Equiv.Perm (Fin m), ∑ j : Fin m,
            ((Equiv.Perm.sign σ : ℝ) * ∏ k ∈ Finset.univ.erase j, A x (σ k) k) *
              pderiv (fun y => A y (σ j) j) l x := by
          refine Finset.sum_congr rfl fun σ _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by ring
      _ = ∑ j : Fin m, ∑ σ : Equiv.Perm (Fin m),
            ((Equiv.Perm.sign σ : ℝ) * ∏ k ∈ Finset.univ.erase j, A x (σ k) k) *
              pderiv (fun y => A y (σ j) j) l x := Finset.sum_comm
      _ = ∑ j : Fin m, ∑ i : Fin m, (A x).adjugate j i * pderiv (fun y => A y i j) l x := by
          refine Finset.sum_congr rfl fun j _ => ?_
          simp_rw [adjugate_entry_perm, Finset.sum_mul, Finset.sum_filter]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun σ _ => ?_
          rw [Finset.sum_ite_eq Finset.univ (σ j)]
          simp
  · intro σ _
    exact (differentiableAt_const _).fun_mul (differentiableAt_finset_prod fun k _ => hA (σ k) k)

/-- **Piola identity**: for any `C^2` map `F : ℝ^m → ℝ^m`, the columns of `adj(DF)` are
divergence-free: `∑ j, ∂_j (adj(DF)_{j, i}) = 0`. -/
private lemma piola_identity {m : ℕ} {F : (Fin m → ℝ) → (Fin m → ℝ)}
    (hF : ContDiff ℝ 2 F) (i : Fin m) (x : Fin m → ℝ) :
    ∑ j : Fin m, pderiv (fun y => (jacMat F y).adjugate j i) j x = 0 := by
  have hF_coord : ∀ r : Fin m, ContDiff ℝ 2 (fun y => F y r) := fun r =>
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) r).contDiff.comp hF
  have hJ_diff : ∀ r c : Fin m, DifferentiableAt ℝ (fun y => jacMat F y r c) x := fun r c =>
    (contDiff_pderiv (n := 1) (hF_coord r) c).differentiable (by simp) x
  have hstep : ∀ j : Fin m,
      pderiv (fun y => (jacMat F y).adjugate j i) j x =
        ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin m) => σ j = i),
          ∑ k ∈ Finset.univ.erase j,
            (Equiv.Perm.sign σ : ℝ) *
              pderiv (pderiv (fun y => F y (σ k)) k) j x *
              ∏ l ∈ (Finset.univ.erase j).erase k, jacMat F x (σ l) l := by
    intro j
    have heq : (fun y => (jacMat F y).adjugate j i) =
        fun y => ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin m) => σ j = i),
          (Equiv.Perm.sign σ : ℝ) * ∏ k ∈ Finset.univ.erase j, jacMat F y (σ k) k := by
      ext y; exact adjugate_entry_perm (jacMat F y) j i
    rw [heq, pderiv_finset_sum]
    · refine Finset.sum_congr rfl fun σ _ => ?_
      rw [pderiv_const_mul _ (differentiableAt_finset_prod fun k _ => hJ_diff (σ k) k),
        pderiv_finset_prod _ _ (fun k _ => hJ_diff (σ k) k), Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => by dsimp only [jacMat]; ring
    · intro σ _
      exact (differentiableAt_const _).fun_mul (differentiableAt_finset_prod fun k _ => hJ_diff (σ k) k)
  simp_rw [hstep]
  -- Rewrite as a single sum over the finite set `S = {(j, k, σ) | σ j = i ∧ k ≠ j}`
  -- and apply the sign-reversing involution `(j, k, σ) ↦ (k, j, σ * swap j k)`.
  let T : Fin m × Fin m × Equiv.Perm (Fin m) → ℝ := fun p =>
    (Equiv.Perm.sign p.2.2 : ℝ) *
      pderiv (pderiv (fun y => F y (p.2.2 p.2.1)) p.2.1) p.1 x *
      ∏ l ∈ (Finset.univ.erase p.1).erase p.2.1, jacMat F x (p.2.2 l) l
  let S : Finset (Fin m × Fin m × Equiv.Perm (Fin m)) :=
    Finset.univ.filter fun p => p.2.2 p.1 = i ∧ p.2.1 ≠ p.1
  have hsum_eq :
      (∑ j : Fin m,
        ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin m) => σ j = i),
          ∑ k ∈ Finset.univ.erase j,
            (Equiv.Perm.sign σ : ℝ) *
              pderiv (pderiv (fun y => F y (σ k)) k) j x *
              ∏ l ∈ (Finset.univ.erase j).erase k, jacMat F x (σ l) l) =
      ∑ p ∈ S, T p := by
    rw [Finset.sum_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Fintype.sum_prod_type, Finset.sum_filter, Finset.sum_comm]
    refine Finset.sum_congr rfl fun σ _ => ?_
    by_cases hσ : σ j = i
    · rw [ite_eq_left hσ]
      have hfil : Finset.univ.filter (fun k : Fin m => σ j = i ∧ k ≠ j) = Finset.univ.erase j := by
        ext k; simp [hσ]
      rw [← Finset.sum_filter, hfil]
    · rw [ite_eq_right hσ]
      symm
      refine Finset.sum_eq_zero fun k _ => ?_
      rw [ite_eq_right (fun h => hσ h.1)]
  rw [hsum_eq]
  -- Apply the sign-reversing involution `ι (j, k, σ) = (k, j, σ * swap j k)` on `S`.
  let ι : Fin m × Fin m × Equiv.Perm (Fin m) → Fin m × Fin m × Equiv.Perm (Fin m) :=
    fun p => (p.2.1, p.1, p.2.2 * Equiv.swap p.1 p.2.1)
  have hι_mem : ∀ p ∈ S, ι p ∈ S := by
    intro ⟨j, k, σ⟩ hp
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    exact ⟨by simp [ι, Equiv.Perm.mul_apply, Equiv.swap_apply_right, hp.1], hp.2.symm⟩
  have hι_inv : ∀ p ∈ S, ι (ι p) = p := by
    intro ⟨j, k, σ⟩ _
    simp only [ι, Prod.mk.injEq, true_and]
    rw [Equiv.swap_comm, mul_assoc, Equiv.swap_mul_self, mul_one]
  have hι_neg : ∀ p ∈ S, T (ι p) = -T p := by
    intro ⟨j, k, σ⟩ hp
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    have hne : j ≠ k := hp.2.symm
    dsimp only [T, ι]
    have hsign : (Equiv.Perm.sign (σ * Equiv.swap j k) : ℝ) = -(Equiv.Perm.sign σ : ℝ) := by
      rw [map_mul, Equiv.Perm.sign_swap hne]
      simp
    have hval : (σ * Equiv.swap j k) j = σ k := by
      simp [Equiv.Perm.mul_apply, Equiv.swap_apply_left]
    have hcomm : pderiv (pderiv (fun y => F y (σ k)) j) k x =
        pderiv (pderiv (fun y => F y (σ k)) k) j x :=
      pderiv_comm (hF_coord (σ k)) k j x
    have herase : (Finset.univ.erase k).erase j = (Finset.univ.erase j).erase k :=
      Finset.erase_right_comm
    have hprod : ∏ l ∈ (Finset.univ.erase k).erase j, jacMat F x ((σ * Equiv.swap j k) l) l =
        ∏ l ∈ (Finset.univ.erase j).erase k, jacMat F x (σ l) l := by
      rw [herase]
      refine Finset.prod_congr rfl fun l hl => ?_
      have hlj : l ≠ j := (Finset.mem_erase.mp (Finset.mem_erase.mp hl).2).1
      have hlk : l ≠ k := (Finset.mem_erase.mp hl).1
      rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hlj hlk]
    rw [hsign, hval, hcomm, hprod]
    ring
  have h2 : ∑ p ∈ S, T p = ∑ p ∈ S, T (ι p) := by
    refine Finset.sum_bij (fun p _ => ι p) hι_mem ?_ ?_ (fun p hp => by rw [hι_inv p hp])
    · intro a ha b hb hab
      have := congrArg ι hab
      rwa [hι_inv a ha, hι_inv b hb] at this
    · intro b hb
      exact ⟨ι b, hι_mem b hb, hι_inv b hb⟩
  have hneg : ∑ p ∈ S, T (ι p) = -(∑ p ∈ S, T p) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl hι_neg
  linarith

/-- Div-pullback identity: for `C^2` `F : ℝ^m → ℝ^m` and `C^1` `W : ℝ^m → ℝ^m`,
`∑ j, ∂_j (∑ i, adj(DF)_{j, i} * W_i(F(x))) = (∑ i, ∂_i W_i(F(x))) * det(DF(x))`. -/
private lemma div_pullback_identity {m : ℕ} {F : (Fin m → ℝ) → (Fin m → ℝ)}
    {W : (Fin m → ℝ) → (Fin m → ℝ)} (hF : ContDiff ℝ 2 F)
    (hW : ∀ y, DifferentiableAt ℝ W y) (x : Fin m → ℝ) :
    ∑ j : Fin m, pderiv (fun y => ∑ i : Fin m, (jacMat F y).adjugate j i * W (F y) i) j x =
      (∑ i : Fin m, pderiv (fun z => W z i) i (F x)) * (jacMat F x).det := by
  have hF_coord : ∀ r : Fin m, ContDiff ℝ 2 (fun y => F y r) := fun r =>
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) r).contDiff.comp hF
  have hJ_diff : ∀ r c : Fin m, DifferentiableAt ℝ (fun y => jacMat F y r c) x := fun r c =>
    (contDiff_pderiv (n := 1) (hF_coord r) c).differentiable (by simp) x
  have hadj_diff : ∀ j i : Fin m, DifferentiableAt ℝ (fun y => (jacMat F y).adjugate j i) x := by
    intro j i
    have heq : (fun y => (jacMat F y).adjugate j i) =
        fun y => ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin m) => σ j = i),
          (Equiv.Perm.sign σ : ℝ) * ∏ k ∈ Finset.univ.erase j, jacMat F y (σ k) k := by
      ext y; exact adjugate_entry_perm (jacMat F y) j i
    rw [heq]
    exact DifferentiableAt.fun_sum fun σ _ =>
      (differentiableAt_const _).fun_mul (differentiableAt_finset_prod fun k _ => hJ_diff (σ k) k)
  have hWi_diff : ∀ i : Fin m, DifferentiableAt ℝ (fun z => W z i) (F x) := fun i =>
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) i).differentiableAt.comp (F x) (hW (F x))
  have hWF_diff : ∀ i : Fin m, DifferentiableAt ℝ (fun y => W (F y) i) x := fun i =>
    (hWi_diff i).comp x (hF.differentiable (by simp) x)
  have hterm : ∀ j : Fin m,
      pderiv (fun y => ∑ i : Fin m, (jacMat F y).adjugate j i * W (F y) i) j x =
        ∑ i : Fin m, pderiv (fun y => (jacMat F y).adjugate j i) j x * W (F x) i +
        ∑ i : Fin m, (jacMat F x).adjugate j i *
          ∑ r : Fin m, pderiv (fun z => W z i) r (F x) * jacMat F x r j := by
    intro j
    rw [pderiv_finset_sum _ (fun i y => (jacMat F y).adjugate j i * W (F y) i)
      (fun i _ => (hadj_diff j i).fun_mul (hWF_diff i)), ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [pderiv_mul (hadj_diff j i) (hWF_diff i),
      pderiv_comp (hWi_diff i) (hF.differentiable (by simp) x) j]
    rfl
  simp_rw [hterm, Finset.sum_add_distrib]
  have hpiola : ∑ j : Fin m, ∑ i : Fin m, pderiv (fun y => (jacMat F y).adjugate j i) j x * W (F x) i = 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [← Finset.sum_mul, piola_identity hF i x, zero_mul]
  rw [hpiola, zero_add]
  -- Swap sums and use `DF * adj(DF) = det(DF) • 1`
  calc ∑ j : Fin m, ∑ i : Fin m, (jacMat F x).adjugate j i *
          ∑ r : Fin m, pderiv (fun z => W z i) r (F x) * jacMat F x r j
      = ∑ i : Fin m, ∑ r : Fin m, pderiv (fun z => W z i) r (F x) *
          ∑ j : Fin m, jacMat F x r j * (jacMat F x).adjugate j i := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun r _ => ?_
        refine Finset.sum_congr rfl fun j _ => by ring
    _ = ∑ i : Fin m, ∑ r : Fin m, pderiv (fun z => W z i) r (F x) *
          ((jacMat F x).det * (1 : Matrix (Fin m) (Fin m) ℝ) r i) := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun r _ => ?_
        have hmul := congrFun (congrFun (Matrix.mul_adjugate (jacMat F x)) r) i
        simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul] at hmul
        rw [hmul]
    _ = (∑ i : Fin m, pderiv (fun z => W z i) i (F x)) * (jacMat F x).det := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp [Matrix.one_apply]

/-- Divergence theorem corollary: if `V : ℝ^{n+1} → ℝ^{n+1}` is `C^1` on `ℝ^{n+1}` and vanishes
on the boundary of `[-R, R]^{n+1}`, then `∫ x in Icc (-R) R, ∑ i, ∂_i V_i (x) = 0`. -/
private lemma integral_div_eq_zero_of_vanish_boundary {n : ℕ} {R : ℝ} (hR : 0 < R)
    {V : (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ)}
    {V' : (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ) →L[ℝ] (Fin (n + 1) → ℝ)}
    (hV : ∀ x, HasFDerivAt V (V' x) x) (hV'_cont : Continuous V')
    (hbd : ∀ (i : Fin (n + 1)) (y : Fin n → ℝ),
      (∀ k, |y k| ≤ R) → V (i.insertNth R y) i = 0 ∧ V (i.insertNth (-R) y) i = 0) :
    ∫ x in Set.Icc (fun _ : Fin (n + 1) => -R) (fun _ : Fin (n + 1) => R),
      ∑ i : Fin (n + 1), V' x (Pi.single i 1) i = 0 := by
  have hle : (fun _ : Fin (n + 1) => -R) ≤ (fun _ : Fin (n + 1) => R) := fun _ => by linarith
  have hVc : Continuous V := continuous_iff_continuousAt.mpr fun x => (hV x).continuousAt
  have hdiv_cont : Continuous (fun x => ∑ i : Fin (n + 1), V' x (Pi.single i 1) i) := by
    refine continuous_finsetSum _ fun i _ => ?_
    exact (continuous_apply i).comp
      (((ContinuousLinearMap.apply ℝ (Fin (n + 1) → ℝ)
        (Pi.single i (1 : ℝ) : Fin (n + 1) → ℝ)).continuous).comp hV'_cont)
  have hdiv := MeasureTheory.integral_divergence_of_hasFDerivAt_off_countable
    (fun _ : Fin (n + 1) => -R) (fun _ : Fin (n + 1) => R) hle V V' ∅ Set.countable_empty
    hVc.continuousOn (fun x _ => hV x) hdiv_cont.continuousOn.integrableOn_Icc
  rw [hdiv]
  refine Finset.sum_eq_zero fun i _ => ?_
  have hfront : ∫ x in Set.Icc ((fun _ : Fin (n + 1) => -R) ∘ Fin.succAbove i)
      ((fun _ : Fin (n + 1) => R) ∘ Fin.succAbove i), V (i.insertNth R x) i = 0 := by
    refine setIntegral_eq_zero_of_forall_eq_zero fun y hy => ?_
    exact (hbd i y fun k => abs_le.mpr ⟨hy.1 k, hy.2 k⟩).1
  have hback : ∫ x in Set.Icc ((fun _ : Fin (n + 1) => -R) ∘ Fin.succAbove i)
      ((fun _ : Fin (n + 1) => R) ∘ Fin.succAbove i), V (i.insertNth (-R) x) i = 0 := by
    refine setIntegral_eq_zero_of_forall_eq_zero fun y hy => ?_
    exact (hbd i y fun k => abs_le.mpr ⟨hy.1 k, hy.2 k⟩).2
  rw [hfront, hback, sub_self]

/-- Homotopy variation identity in `m + 1` dimensions (`t = coord 0`, `x = Fin.tail`):
for `C^2` `H : ℝ × ℝ^m → ℝ^m` and `C^1` `ψ : ℝ^m → ℝ`, the `(m+1)`-vector field
`V_0(t, x) = ψ(H(t, x)) * det(D_x H(t, x))`,
`V_{j+1}(t, x) = -ψ(H(t, x)) * ∑ i, adj(D_x H(t, x))_{j, i} * ∂_t H_i(t, x)`
is divergence-free on `ℝ^{m+1}`. -/
private lemma homotopy_div_zero {m : ℕ}
    {H : ℝ × (Fin m → ℝ) → (Fin m → ℝ)} (hH : ContDiff ℝ 2 H)
    {ψ : (Fin m → ℝ) → ℝ} (hψ : ContDiff ℝ 1 ψ)
    (z : Fin (m + 1) → ℝ) :
    let Hx : ℝ → (Fin m → ℝ) → (Fin m → ℝ) := fun t x => H (t, x)
    let dtH : (Fin (m + 1) → ℝ) → (Fin m → ℝ) := fun w i =>
      pderiv (fun u => H (u 0, Fin.tail u) i) 0 w
    let V : (Fin (m + 1) → ℝ) → (Fin (m + 1) → ℝ) := fun w =>
      Fin.cons
        (ψ (Hx (w 0) (Fin.tail w)) * (jacMat (Hx (w 0)) (Fin.tail w)).det)
        (fun j => -ψ (Hx (w 0) (Fin.tail w)) *
          ∑ i : Fin m, (jacMat (Hx (w 0)) (Fin.tail w)).adjugate j i * dtH w i)
    ∑ k : Fin (m + 1), pderiv (fun w => V w k) k z = 0 := by
  intro Hx dtH V
  -- Identify `Fin (m + 1) → ℝ` with `ℝ × (Fin m → ℝ)` via `split : w ↦ (w 0, Fin.tail w)`
  let splitL : (Fin (m + 1) → ℝ) →L[ℝ] ℝ × (Fin m → ℝ) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (m + 1) => ℝ) 0).prod
      (ContinuousLinearMap.pi fun j : Fin m =>
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (m + 1) => ℝ) j.succ)
  have hsplit : ∀ w, splitL w = (w 0, Fin.tail w) := fun w => rfl
  let G : (Fin (m + 1) → ℝ) → (Fin m → ℝ) := fun w => H (splitL w)
  have hG_cd : ContDiff ℝ 2 G := hH.comp splitL.contDiff
  have hGi_cd : ∀ i : Fin m, ContDiff ℝ 2 (fun w => G w i) := fun i =>
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) i).contDiff.comp hG_cd
  -- Connect spatial partial derivatives of `Hx (w 0)` with `pderiv G j.succ`
  have hjac_eq : ∀ (w : Fin (m + 1) → ℝ) (i j : Fin m),
      jacMat (Hx (w 0)) (Fin.tail w) i j = pderiv (fun u => G u i) j.succ w := by
    intro w i j
    let emb : (Fin m → ℝ) → (Fin (m + 1) → ℝ) := fun x => Fin.cons (w 0) x
    have hemb_deriv : HasFDerivAt emb
        (ContinuousLinearMap.pi fun k : Fin (m + 1) =>
          Fin.cases (0 : (Fin m → ℝ) →L[ℝ] ℝ)
            (fun r => ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) r) k)
        (Fin.tail w) := by
      rw [hasFDerivAt_pi]
      intro k
      refine Fin.cases ?_ ?_ k
      · exact hasFDerivAt_const (w 0) (Fin.tail w)
      · intro r
        exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) r).hasFDerivAt
    have hemb_val : emb (Fin.tail w) = w := by
      ext k; refine Fin.cases rfl (fun _ => rfl) k
    have hcomp : HasFDerivAt (fun x => G (emb x) i)
        ((fderiv ℝ (fun u => G u i) w).comp
          (ContinuousLinearMap.pi fun k : Fin (m + 1) =>
            Fin.cases (0 : (Fin m → ℝ) →L[ℝ] ℝ)
              (fun r => ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) r) k))
        (Fin.tail w) := by
      have hdiff : HasFDerivAt (fun u => G u i) (fderiv ℝ (fun u => G u i) w) (emb (Fin.tail w)) := by
        rw [hemb_val]
        exact ((hGi_cd i).differentiable (by simp) w).hasFDerivAt
      exact hdiff.comp (Fin.tail w) hemb_deriv
    have hfun_eq : (fun x => Hx (w 0) x i) = (fun x => G (emb x) i) := by
      ext x; simp [Hx, G, splitL, emb]
    rw [jacMat, hfun_eq, pderiv_eq_of_hasFDerivAt hcomp, ContinuousLinearMap.comp_apply]
    have hvec : (ContinuousLinearMap.pi fun k : Fin (m + 1) =>
        Fin.cases (0 : (Fin m → ℝ) →L[ℝ] ℝ)
          (fun r => ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) r) k)
        (Pi.single j (1 : ℝ)) = (Pi.single j.succ (1 : ℝ) : Fin (m + 1) → ℝ) := by
      ext k
      refine Fin.cases ?_ ?_ k
      · simp
      · intro r; simp [Pi.single_apply]
    rw [hvec]; rfl
  -- Also connect `pderiv (fun w => f (Fin.tail w)) j.succ` for `Piola` on fixed `w 0`
  let J : (Fin (m + 1) → ℝ) → Matrix (Fin m) (Fin m) ℝ := fun w i j =>
    pderiv (fun u => G u i) j.succ w
  have hJ_eq : ∀ w, jacMat (Hx (w 0)) (Fin.tail w) = J w := fun w => by
    ext i j; exact hjac_eq w i j
  have hJ_diff : ∀ (i j : Fin m), DifferentiableAt ℝ (fun w => J w i j) z := fun i j =>
    (contDiff_pderiv (n := 1) (hGi_cd i) j.succ).differentiable (by simp) z
  have hdtH_diff : ∀ i : Fin m, DifferentiableAt ℝ (fun w => dtH w i) z := fun i =>
    (contDiff_pderiv (n := 1) (hGi_cd i) 0).differentiable (by simp) z
  have hψG_diff : DifferentiableAt ℝ (fun w => ψ (G w)) z :=
    (hψ.differentiable (by simp) (G z)).comp z (hG_cd.differentiable (by simp) z)
  have hdet_diff : DifferentiableAt ℝ (fun w => (J w).det) z := by
    have heq : (fun w => (J w).det) =
        fun w => ∑ σ : Equiv.Perm (Fin m), (Equiv.Perm.sign σ : ℝ) * ∏ k : Fin m, J w (σ k) k := by
      ext w; exact Matrix.det_apply' (J w)
    rw [heq]
    exact DifferentiableAt.fun_sum fun σ _ =>
      (differentiableAt_const _).fun_mul (differentiableAt_finset_prod fun k _ => hJ_diff (σ k) k)
  have hadj_diff : ∀ j i : Fin m, DifferentiableAt ℝ (fun w => (J w).adjugate j i) z := by
    intro j i
    have heq : (fun w => (J w).adjugate j i) =
        fun w => ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin m) => σ j = i),
          (Equiv.Perm.sign σ : ℝ) * ∏ k ∈ Finset.univ.erase j, J w (σ k) k := by
      ext w; exact adjugate_entry_perm (J w) j i
    rw [heq]
    exact DifferentiableAt.fun_sum fun σ _ =>
      (differentiableAt_const _).fun_mul (differentiableAt_finset_prod fun k _ => hJ_diff (σ k) k)
  -- Rewrite the `(m+1)`-sum using `Fin.sum_univ_succ`
  rw [Fin.sum_univ_succ]
  have hV0 : (fun w => V w 0) = fun w => ψ (G w) * (J w).det := by
    ext w
    change ψ (H (w 0, Fin.tail w)) * (jacMat (Hx (w 0)) (Fin.tail w)).det = ψ (G w) * (J w).det
    rw [hJ_eq w]; rfl
  have hVs : ∀ j : Fin m, (fun w => V w j.succ) =
      fun w => - (ψ (G w) * ∑ i : Fin m, (J w).adjugate j i * dtH w i) := by
    intro j; ext w
    change -ψ (H (w 0, Fin.tail w)) * ∑ i : Fin m, (jacMat (Hx (w 0)) (Fin.tail w)).adjugate j i * dtH w i =
      -(ψ (G w) * ∑ i : Fin m, (J w).adjugate j i * dtH w i)
    rw [hJ_eq w]; change -(ψ (G w)) * _ = _; ring
  rw [hV0]
  simp_rw [hVs]
  -- Compute `∂_0 (ψ(G) * det J)`
  have hterm0 : pderiv (fun w => ψ (G w) * (J w).det) 0 z =
      pderiv (fun w => ψ (G w)) 0 z * (J z).det +
      ψ (G z) * ∑ j : Fin m, ∑ i : Fin m, (J z).adjugate j i * pderiv (fun w => J w i j) 0 z := by
    rw [pderiv_mul hψG_diff hdet_diff]
    congr 2
    exact pderiv_det J hJ_diff 0
  -- Compute `∑ j, ∂_{j+1} (ψ(G) * ∑ i, adj(J)_{j, i} * dtH_i)`
  have hterms : ∀ j : Fin m,
      pderiv (fun w => -(ψ (G w) * ∑ i : Fin m, (J w).adjugate j i * dtH w i)) j.succ z =
        -(pderiv (fun w => ψ (G w)) j.succ z * ∑ i : Fin m, (J z).adjugate j i * dtH z i +
          ψ (G z) * ∑ i : Fin m, pderiv (fun w => (J w).adjugate j i) j.succ z * dtH z i +
          ψ (G z) * ∑ i : Fin m, (J z).adjugate j i * pderiv (fun w => dtH w i) j.succ z) := by
    intro j
    have hsum_diff : DifferentiableAt ℝ (fun w => ∑ i : Fin m, (J w).adjugate j i * dtH w i) z :=
      DifferentiableAt.fun_sum fun i _ => (hadj_diff j i).fun_mul (hdtH_diff i)
    have hneg_eq : (fun w => -(ψ (G w) * ∑ i : Fin m, (J w).adjugate j i * dtH w i)) =
        fun w => (-1 : ℝ) * (ψ (G w) * ∑ i : Fin m, (J w).adjugate j i * dtH w i) := by
      ext w; ring
    rw [hneg_eq, pderiv_const_mul _ (hψG_diff.fun_mul hsum_diff), pderiv_mul hψG_diff hsum_diff,
      pderiv_finset_sum _ (fun i w => (J w).adjugate j i * dtH w i)
        (fun i _ => (hadj_diff j i).fun_mul (hdtH_diff i))]
    have hprod_sum :
        (∑ i : Fin m, pderiv (fun w => (J w).adjugate j i * dtH w i) j.succ z) =
        (∑ i : Fin m, pderiv (fun w => (J w).adjugate j i) j.succ z * dtH z i) +
        (∑ i : Fin m, (J z).adjugate j i * pderiv (fun w => dtH w i) j.succ z) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => pderiv_mul (hadj_diff j i) (hdtH_diff i) j.succ
    rw [hprod_sum]; ring
  simp_rw [hterms, Finset.sum_neg_distrib, Finset.sum_add_distrib]
  -- Check each of the three cancellations!
  -- (A) `∑ j, ∂_{j+1}(ψ ∘ G) * ∑ i, adj_{j, i} * dtH_i = ∂_0(ψ ∘ G) * det J`
  have hA : ∑ j : Fin m, pderiv (fun w => ψ (G w)) j.succ z *
      ∑ i : Fin m, (J z).adjugate j i * dtH z i = pderiv (fun w => ψ (G w)) 0 z * (J z).det := by
    have hpcomp : ∀ k : Fin (m + 1),
        pderiv (fun w => ψ (G w)) k z =
          ∑ r : Fin m, pderiv ψ r (G z) * pderiv (fun w => G w r) k z := by
      intro k
      have hcomp : HasFDerivAt (fun w => ψ (G w)) ((fderiv ℝ ψ (G z)).comp (fderiv ℝ G z)) z :=
        (hψ.differentiable (by simp) (G z)).hasFDerivAt.comp z (hG_cd.differentiable (by simp) z).hasFDerivAt
      rw [pderiv_eq_of_hasFDerivAt hcomp, ContinuousLinearMap.comp_apply,
        linear_apply_eq_sum_pderiv (hψ.differentiable (by simp) (G z)).hasFDerivAt]
      refine Finset.sum_congr rfl fun r _ => ?_
      have hGr : HasFDerivAt (fun w => G w r)
          ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) r).comp (fderiv ℝ G z)) z :=
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) r).hasFDerivAt.comp z
          (hG_cd.differentiable (by simp) z).hasFDerivAt
      rw [pderiv_eq_of_hasFDerivAt hGr]
      simp [mul_comm]
    simp_rw [hpcomp]
    calc ∑ j : Fin m, (∑ r : Fin m, pderiv ψ r (G z) * J z r j) *
            ∑ i : Fin m, (J z).adjugate j i * dtH z i
        = ∑ r : Fin m, ∑ i : Fin m, pderiv ψ r (G z) * dtH z i *
            ∑ j : Fin m, J z r j * (J z).adjugate j i := by
          simp_rw [Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => ?_
          refine Finset.sum_congr rfl fun j _ => by ring
      _ = ∑ r : Fin m, ∑ i : Fin m, pderiv ψ r (G z) * dtH z i *
            ((J z).det * (1 : Matrix (Fin m) (Fin m) ℝ) r i) := by
          refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun i _ => ?_
          have hmul := congrFun (congrFun (Matrix.mul_adjugate (J z)) r) i
          simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul] at hmul
          rw [hmul]
      _ = (∑ r : Fin m, pderiv ψ r (G z) * dtH z r) * (J z).det := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun r _ => ?_
          simp [Matrix.one_apply, mul_assoc]
      _ = (∑ r : Fin m, pderiv ψ r (G z) * pderiv (fun w => G w r) 0 z) * (J z).det := rfl
  -- (B) Piola identity on slice `z 0`: `∑ j, ∂_{j+1} (adj J_{j, i}) = 0`
  have hB : ∑ j : Fin m, ψ (G z) *
      ∑ i : Fin m, pderiv (fun w => (J w).adjugate j i) j.succ z * dtH z i = 0 := by
    rw [← Finset.mul_sum, Finset.sum_comm]
    refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun i _ => ?_)
    rw [← Finset.sum_mul]
    refine mul_eq_zero_of_left ?_ _
    -- Compare `pderiv (fun w => (J w).adjugate j i) j.succ z` with the spatial `pderiv` on `Hx (z 0)`!
    have hslice : ∀ j : Fin m,
        pderiv (fun w => (J w).adjugate j i) j.succ z =
          pderiv (fun x => (jacMat (Hx (z 0)) x).adjugate j i) j (Fin.tail z) := by
      intro j
      let emb : (Fin m → ℝ) → (Fin (m + 1) → ℝ) := fun x => Fin.cons (z 0) x
      have hemb_deriv : HasFDerivAt emb
          (ContinuousLinearMap.pi fun k : Fin (m + 1) =>
            Fin.cases (0 : (Fin m → ℝ) →L[ℝ] ℝ)
              (fun r => ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) r) k)
          (Fin.tail z) := by
        rw [hasFDerivAt_pi]
        intro k
        refine Fin.cases ?_ ?_ k
        · simpa [emb] using hasFDerivAt_const (z 0) (Fin.tail z)
        · intro r
          exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) r).hasFDerivAt
      have hemb_val : emb (Fin.tail z) = z := by
        ext k; refine Fin.cases rfl (fun _ => rfl) k
      have hfun_eq : (fun x => (jacMat (Hx (z 0)) x).adjugate j i) =
          (fun x => (J (emb x)).adjugate j i) := by
        ext x
        have hx0 : (emb x) 0 = z 0 := rfl
        have hxt : Fin.tail (emb x) = x := by ext r; rfl
        have := hJ_eq (emb x)
        rw [hx0, hxt] at this
        rw [this]
      rw [hfun_eq]
      have hcomp : HasFDerivAt (fun x => (J (emb x)).adjugate j i)
          ((fderiv ℝ (fun w => (J w).adjugate j i) z).comp
            (ContinuousLinearMap.pi fun k : Fin (m + 1) =>
              Fin.cases (0 : (Fin m → ℝ) →L[ℝ] ℝ)
                (fun r => ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) r) k))
          (Fin.tail z) := by
        have hd : HasFDerivAt (fun w => (J w).adjugate j i)
            (fderiv ℝ (fun w => (J w).adjugate j i) z) (emb (Fin.tail z)) := by
          rw [hemb_val]; exact (hadj_diff j i).hasFDerivAt
        exact hd.comp (Fin.tail z) hemb_deriv
      rw [pderiv_eq_of_hasFDerivAt hcomp, ContinuousLinearMap.comp_apply]
      have hvec : (ContinuousLinearMap.pi fun k : Fin (m + 1) =>
          Fin.cases (0 : (Fin m → ℝ) →L[ℝ] ℝ)
            (fun r => ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) r) k)
          (Pi.single j (1 : ℝ)) = (Pi.single j.succ (1 : ℝ) : Fin (m + 1) → ℝ) := by
        ext k
        refine Fin.cases ?_ ?_ k
        · simp
        · intro r; simp [Pi.single_apply]
      rw [hvec]; rfl
    simp_rw [hslice]
    have hHx_cd : ContDiff ℝ 2 (Hx (z 0)) := hH.comp (contDiff_const.prodMk contDiff_id)
    exact piola_identity hHx_cd i (Fin.tail z)
  -- (C) Schwarz symmetry: `∂_{j+1} (dtH i) = ∂_0 (J i j)`
  have hC : ∑ j : Fin m, ψ (G z) *
      ∑ i : Fin m, (J z).adjugate j i * pderiv (fun w => dtH w i) j.succ z =
      ψ (G z) * ∑ j : Fin m, ∑ i : Fin m, (J z).adjugate j i * pderiv (fun w => J w i j) 0 z := by
    rw [← Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    congr 1
    exact pderiv_comm (hGi_cd i) j.succ 0 z
  linarith [hterm0, hA, hB, hC]

/-! ### 3. Box Poincaré Lemma on `[-1, 1]^m` -/

/-- Helper: joint Fréchet differentiability of `(t, y) ↦ ∫ s in (-1)..t, h (s, y)`. -/
private lemma hasFDerivAt_intervalIntegral_varUpper {m : ℕ}
    {h : ℝ × (Fin m → ℝ) → ℝ}
    {h' : ℝ × (Fin m → ℝ) → (ℝ × (Fin m → ℝ)) →L[ℝ] ℝ}
    (hh : ∀ p, HasFDerivAt h (h' p) p) (hh'_cont : Continuous h')
    (t₀ : ℝ) (y₀ : Fin m → ℝ) :
    let L : (ℝ × (Fin m → ℝ)) →L[ℝ] ℝ :=
      (h (t₀, y₀) • ContinuousLinearMap.fst ℝ ℝ (Fin m → ℝ)) +
        (∫ s in (-1 : ℝ)..t₀,
          (h' (s, y₀)).comp (ContinuousLinearMap.inr ℝ ℝ (Fin m → ℝ))).comp
          (ContinuousLinearMap.snd ℝ ℝ (Fin m → ℝ))
    HasFDerivAt (fun p : ℝ × (Fin m → ℝ) => ∫ s in (-1 : ℝ)..p.1, h (s, p.2)) L (t₀, y₀) := by
  intro L
  have hh_cont : Continuous h := continuous_iff_continuousAt.mpr fun p => (hh p).continuousAt
  -- Step 1: Differentiability in `y` at fixed upper limit `t₀`
  have hpartY : HasFDerivAt (fun y : Fin m → ℝ => ∫ s in (-1 : ℝ)..t₀, h (s, y))
      (∫ s in (-1 : ℝ)..t₀, (h' (s, y₀)).comp (ContinuousLinearMap.inr ℝ ℝ (Fin m → ℝ))) y₀ := by
    let K : Set (ℝ × (Fin m → ℝ)) := Set.uIcc (-1 : ℝ) t₀ ×ˢ Metric.closedBall y₀ 1
    have hK_cpt : IsCompact K := isCompact_uIcc.prod (isCompact_closedBall y₀ 1)
    obtain ⟨C, hC⟩ := hK_cpt.exists_bound_of_continuousOn
      (f := fun p => (h' p).comp (ContinuousLinearMap.inr ℝ ℝ (Fin m → ℝ)))
      ((ContinuousLinearMap.compL ℝ (Fin m → ℝ) (ℝ × (Fin m → ℝ)) ℝ).flip
        (ContinuousLinearMap.inr ℝ ℝ (Fin m → ℝ)) |>.continuous.comp hh'_cont).continuousOn
    refine hasFDerivAt_integral_of_dominated_of_fderiv_le''
      (s := Metric.closedBall y₀ 1) (Metric.closedBall_mem_nhds y₀ zero_lt_one)
      (Eventually.of_forall fun y => (hh_cont.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable)
      ((hh_cont.comp (continuous_id.prodMk continuous_const)).intervalIntegrable _ _)
      (((ContinuousLinearMap.compL ℝ (Fin m → ℝ) (ℝ × (Fin m → ℝ)) ℝ).flip
        (ContinuousLinearMap.inr ℝ ℝ (Fin m → ℝ)) |>.continuous.comp
        (hh'_cont.comp (continuous_id.prodMk continuous_const))).aestronglyMeasurable)
      (ae_restrict_of_forall_mem measurableSet_uIoc fun s hs y hy => by
        exact hC (s, y) ⟨Set.uIoc_subset_uIcc hs, hy⟩)
      intervalIntegrable_const
      (ae_restrict_of_forall_mem measurableSet_uIoc fun s _ y _ =>
        (hh (s, y)).comp y ((hasFDerivAt_const s y).prodMk (hasFDerivAt_id y)))
  -- Step 2: Combine with variation in `t` via `hasFDerivAt_iff_isLittleO_nhds_zero`
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro c hc
  have hY_lo := (hasFDerivAt_iff_isLittleO_nhds_zero.mp hpartY)
  rw [Asymptotics.isLittleO_iff] at hY_lo
  have hY_ev := hY_lo (half_pos hc)
  rw [Metric.eventually_nhds_iff] at hY_ev
  obtain ⟨δ₁, hδ₁, hY_bound⟩ := hY_ev
  have hcont_at := Metric.continuousAt_iff.mp (hh_cont.continuousAt (x := (t₀, y₀))) (c / 2) (half_pos hc)
  obtain ⟨δ₂, hδ₂, hcont_bound⟩ := hcont_at
  rw [Metric.eventually_nhds_iff]
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun d hd => ?_⟩
  rw [dist_zero_right] at hd
  have hdt : ‖d.1‖ < min δ₁ δ₂ := lt_of_le_of_lt (norm_fst_le d) hd
  have hdy : ‖d.2‖ < min δ₁ δ₂ := lt_of_le_of_lt (norm_snd_le d) hd
  have hsplit_int :
      (∫ s in (-1 : ℝ)..(t₀ + d.1), h (s, y₀ + d.2)) =
        (∫ s in (-1 : ℝ)..t₀, h (s, y₀ + d.2)) + (∫ s in t₀..(t₀ + d.1), h (s, y₀ + d.2)) :=
    (intervalIntegral.integral_add_adjacent_intervals
      ((hh_cont.comp (continuous_id.prodMk continuous_const)).intervalIntegrable _ _)
      ((hh_cont.comp (continuous_id.prodMk continuous_const)).intervalIntegrable _ _)).symm
  have hconst_int : h (t₀, y₀) * d.1 = ∫ _s in t₀..(t₀ + d.1), h (t₀, y₀) := by
    rw [intervalIntegral.integral_const, smul_eq_mul]; ring
  have hL_val : L d = h (t₀, y₀) * d.1 +
      (∫ s in (-1 : ℝ)..t₀, (h' (s, y₀)).comp (ContinuousLinearMap.inr ℝ ℝ (Fin m → ℝ))) d.2 := by
    simp [L, smul_eq_mul]
  have hrew : (∫ s in (-1 : ℝ)..(t₀ + d.1), h (s, y₀ + d.2)) - (∫ s in (-1 : ℝ)..t₀, h (s, y₀)) - L d =
      (∫ s in t₀..(t₀ + d.1), (h (s, y₀ + d.2) - h (t₀, y₀))) +
      ((∫ s in (-1 : ℝ)..t₀, h (s, y₀ + d.2)) - (∫ s in (-1 : ℝ)..t₀, h (s, y₀)) -
        (∫ s in (-1 : ℝ)..t₀, (h' (s, y₀)).comp (ContinuousLinearMap.inr ℝ ℝ (Fin m → ℝ))) d.2) := by
    have hsub : ∫ s in t₀..(t₀ + d.1), (h (s, y₀ + d.2) - h (t₀, y₀)) =
        (∫ s in t₀..(t₀ + d.1), h (s, y₀ + d.2)) - (∫ _s in t₀..(t₀ + d.1), h (t₀, y₀)) :=
      intervalIntegral.integral_sub
        ((hh_cont.comp (continuous_id.prodMk continuous_const)).intervalIntegrable _ _)
        intervalIntegrable_const
    linarith [hsplit_int, hL_val, hconst_int, hsub]
  change ‖(∫ s in (-1 : ℝ)..(t₀ + d.1), h (s, y₀ + d.2)) - (∫ s in (-1 : ℝ)..t₀, h (s, y₀)) - L d‖ ≤ c * ‖d‖
  rw [hrew]
  have hB1 : ‖∫ s in t₀..(t₀ + d.1), (h (s, y₀ + d.2) - h (t₀, y₀))‖ ≤ (c / 2) * ‖d‖ := by
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const (C := c / 2)
      (a := t₀) (b := t₀ + d.1) (f := fun s => h (s, y₀ + d.2) - h (t₀, y₀)) fun s hs => by
        have hsd : dist (s, y₀ + d.2) (t₀, y₀) < δ₂ := by
          rw [Prod.dist_eq, max_lt_iff]
          constructor
          · rw [Real.dist_eq]
            have hu := Set.mem_uIcc.mp (Set.uIoc_subset_uIcc hs)
            have h1 : |d.1| < δ₂ := lt_of_lt_of_le hdt (min_le_right _ _)
            have h2 := abs_lt.mp h1
            rw [abs_lt]
            rcases hu with ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩ <;> constructor <;> linarith
          · rw [dist_eq_norm, add_sub_cancel_left]
            exact lt_of_lt_of_le hdy (min_le_right _ _)
        exact le_of_lt (by simpa [Real.dist_eq] using hcont_bound hsd)
    have hnorm_d1 : |t₀ + d.1 - t₀| = ‖d.1‖ := by simp [Real.norm_eq_abs]
    rw [hnorm_d1] at hle
    exact le_trans hle (mul_le_mul_of_nonneg_left (norm_fst_le d) (le_of_lt (half_pos hc)))
  have hB2 : ‖(∫ s in (-1 : ℝ)..t₀, h (s, y₀ + d.2)) - (∫ s in (-1 : ℝ)..t₀, h (s, y₀)) -
      (∫ s in (-1 : ℝ)..t₀, (h' (s, y₀)).comp (ContinuousLinearMap.inr ℝ ℝ (Fin m → ℝ))) d.2‖ ≤
      (c / 2) * ‖d‖ := by
    have h1 := hY_bound (by rw [dist_zero_right]; exact lt_of_lt_of_le hdy (min_le_left _ _))
    exact le_trans h1 (mul_le_mul_of_nonneg_left (norm_snd_le d) (le_of_lt (half_pos hc)))
  calc ‖(∫ s in t₀..(t₀ + d.1), (h (s, y₀ + d.2) - h (t₀, y₀))) +
          ((∫ s in (-1 : ℝ)..t₀, h (s, y₀ + d.2)) - (∫ s in (-1 : ℝ)..t₀, h (s, y₀)) -
            (∫ s in (-1 : ℝ)..t₀, (h' (s, y₀)).comp (ContinuousLinearMap.inr ℝ ℝ (Fin m → ℝ))) d.2)‖
      ≤ ‖∫ s in t₀..(t₀ + d.1), (h (s, y₀ + d.2) - h (t₀, y₀))‖ +
        ‖(∫ s in (-1 : ℝ)..t₀, h (s, y₀ + d.2)) - (∫ s in (-1 : ℝ)..t₀, h (s, y₀)) -
          (∫ s in (-1 : ℝ)..t₀, (h' (s, y₀)).comp (ContinuousLinearMap.inr ℝ ℝ (Fin m → ℝ))) d.2‖ :=
        norm_add_le _ _
    _ ≤ (c / 2) * ‖d‖ + (c / 2) * ‖d‖ := add_le_add hB1 hB2
    _ = c * ‖d‖ := by ring

/-- **Box Poincaré Lemma on `[-1, 1]^m`**: any `C^1` function `φ : ℝ^m → ℝ` vanishing outside
`[-7/8, 7/8]^m` with zero integral over `[-1, 1]^m` is the divergence of a `C^1` vector field
`W : ℝ^m → ℝ^m` also vanishing outside `[-7/8, 7/8]^m`. -/
private theorem box_poincare : ∀ (m : ℕ) (φ : (Fin m → ℝ) → ℝ)
    (φ' : (Fin m → ℝ) → (Fin m → ℝ) →L[ℝ] ℝ)
    (_hφ : ∀ x, HasFDerivAt φ (φ' x) x) (_hφ'_cont : Continuous φ')
    (_hsupp : ∀ x, (∃ i, 7 / 8 < |x i|) → φ x = 0)
    (_hint : ∫ x in Set.Icc (fun _ : Fin m => (-1 : ℝ)) (fun _ : Fin m => 1), φ x = 0),
    ∃ (W : (Fin m → ℝ) → (Fin m → ℝ))
      (W' : (Fin m → ℝ) → (Fin m → ℝ) →L[ℝ] (Fin m → ℝ)),
      (∀ x, HasFDerivAt W (W' x) x) ∧
      Continuous W' ∧
      (∀ x, (∃ i, 7 / 8 < |x i|) → W x = 0) ∧
      (∀ x, ∑ i : Fin m, W' x (Pi.single i 1) i = φ x) := by
  intro m
  induction m with
  | zero =>
    intro φ φ' _ _ _ hint
    have hφ0 : ∀ x : Fin 0 → ℝ, φ x = 0 := by
      intro x
      have hIcc : Set.Icc (fun _ : Fin 0 => (-1 : ℝ)) (fun _ : Fin 0 => 1) = Set.univ := by
        ext z; simp [Set.mem_Icc]
      rw [hIcc, Measure.restrict_univ] at hint
      have huniq : φ = fun _ => φ x := by ext z; congr 1; exact Subsingleton.elim _ _
      rw [huniq, integral_const] at hint
      have hvol : (volume (Set.univ : Set (Fin 0 → ℝ))).toReal = 1 := by
        have h1 : (volume (Set.univ : Set (Fin 0 → ℝ))) = 1 := by
          change (Measure.pi fun _ : Fin 0 => (volume : Measure ℝ)) Set.univ = 1
          rw [Measure.pi_univ]; simp
        rw [h1]; simp
      simp only [Measure.real, hvol, one_smul] at hint
      exact hint
    refine ⟨0, 0, fun x => hasFDerivAt_const 0 x, continuous_const, fun _ _ => rfl, fun x => ?_⟩
    simp [hφ0 x]
  | succ m ih =>
    intro φ φ' hφ hφ'_cont hsupp hint
    have hφ_cont : Continuous φ := continuous_iff_continuousAt.mpr fun x => (hφ x).continuousAt
    let consL : ℝ × (Fin m → ℝ) →L[ℝ] (Fin (m + 1) → ℝ) :=
      ContinuousLinearMap.pi fun k : Fin (m + 1) =>
        Fin.cases (ContinuousLinearMap.fst ℝ ℝ (Fin m → ℝ))
          (fun j => (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) j).comp
            (ContinuousLinearMap.snd ℝ ℝ (Fin m → ℝ))) k
    have hconsL : ∀ t y, consL (t, y) = Fin.cons t y := fun t y => by
      ext k; refine Fin.cases rfl (fun _ => rfl) k
    -- Define `g y := ∫ t in (-1)..1, φ (Fin.cons t y)`
    let g : (Fin m → ℝ) → ℝ := fun y => ∫ t in (-1 : ℝ)..1, φ (consL (t, y))
    let g' : (Fin m → ℝ) → (Fin m → ℝ) →L[ℝ] ℝ := fun y =>
      ∫ t in (-1 : ℝ)..1,
        (φ' (consL (t, y))).comp (consL.comp (ContinuousLinearMap.inr ℝ ℝ (Fin m → ℝ)))
    have hg_eq_cons : ∀ y, g y = ∫ t in (-1 : ℝ)..1, φ (Fin.cons t y) := fun y => by
      simp only [g, hconsL]
    have hg_deriv : ∀ y, HasFDerivAt g (g' y) y := by
      intro y
      let K : Set (Fin (m + 1) → ℝ) :=
        consL '' (Set.uIcc (-1 : ℝ) 1 ×ˢ Metric.closedBall y 1)
      have hK_cpt : IsCompact K :=
        (isCompact_uIcc.prod (isCompact_closedBall y 1)).image consL.continuous
      let postL : ((Fin (m + 1) → ℝ) →L[ℝ] ℝ) →L[ℝ] ((Fin m → ℝ) →L[ℝ] ℝ) :=
        (ContinuousLinearMap.compL ℝ (Fin m → ℝ) (Fin (m + 1) → ℝ) ℝ).flip
          (consL.comp (ContinuousLinearMap.inr ℝ ℝ (Fin m → ℝ)))
      obtain ⟨C, hC⟩ := hK_cpt.exists_bound_of_continuousOn (postL.continuous.comp hφ'_cont).continuousOn
      refine hasFDerivAt_integral_of_dominated_of_fderiv_le''
        (F := fun z t => φ (consL (t, z)))
        (F' := fun z t => (φ' (consL (t, z))).comp (consL.comp (ContinuousLinearMap.inr ℝ ℝ (Fin m → ℝ))))
        (s := Metric.closedBall y 1) (Metric.closedBall_mem_nhds y zero_lt_one)
        (Eventually.of_forall fun z =>
          (hφ_cont.comp (consL.continuous.comp (continuous_id.prodMk continuous_const))).aestronglyMeasurable)
        ((hφ_cont.comp (consL.continuous.comp (continuous_id.prodMk continuous_const))).intervalIntegrable _ _)
        ((postL.continuous.comp (hφ'_cont.comp
          (consL.continuous.comp (continuous_id.prodMk continuous_const)))).aestronglyMeasurable)
        (ae_restrict_of_forall_mem measurableSet_uIoc fun s hs z hz => by
          have hmem : consL (s, z) ∈ K := ⟨(s, z), ⟨Set.uIoc_subset_uIcc hs, hz⟩, rfl⟩
          exact hC (consL (s, z)) hmem)
        intervalIntegrable_const
        (ae_restrict_of_forall_mem measurableSet_uIoc fun s _ z _ => by
          have h1 : HasFDerivAt (fun w => consL (s, w))
              (consL.comp (ContinuousLinearMap.inr ℝ ℝ (Fin m → ℝ))) z :=
            consL.hasFDerivAt.comp z ((hasFDerivAt_const s z).prodMk (hasFDerivAt_id z))
          exact (hφ (consL (s, z))).comp z h1)
    have hg'_cont : Continuous g' := by
      let postL : ((Fin (m + 1) → ℝ) →L[ℝ] ℝ) →L[ℝ] ((Fin m → ℝ) →L[ℝ] ℝ) :=
        (ContinuousLinearMap.compL ℝ (Fin m → ℝ) (Fin (m + 1) → ℝ) ℝ).flip
          (consL.comp (ContinuousLinearMap.inr ℝ ℝ (Fin m → ℝ)))
      have hF_cont : Continuous (fun p : (Fin m → ℝ) × ℝ => postL (φ' (consL (p.2, p.1)))) :=
        postL.continuous.comp (hφ'_cont.comp (consL.continuous.comp (continuous_snd.prodMk continuous_fst)))
      exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hF_cont (-1) 1
    have hg_supp : ∀ y, (∃ j : Fin m, 7 / 8 < |y j|) → g y = 0 := by
      rintro y ⟨j, hj⟩
      rw [hg_eq_cons]
      calc ∫ t in (-1 : ℝ)..1, φ (Fin.cons t y) = ∫ _t in (-1 : ℝ)..1, (0 : ℝ) :=
            intervalIntegral.integral_congr fun t _ => hsupp (Fin.cons t y) ⟨j.succ, by simpa using hj⟩
        _ = 0 := intervalIntegral.integral_zero
    have hg_int : ∫ y in Set.Icc (fun _ : Fin m => (-1 : ℝ)) (fun _ : Fin m => 1), g y = 0 := by
      -- Fubini via `volume_preserving_piFinSuccAbove`
      have hφ_int : Integrable φ volume := by
        have hcs : HasCompactSupport φ := by
          refine HasCompactSupport.of_support_subset_isCompact
            (isCompact_Icc (a := fun _ : Fin (m + 1) => (-1 : ℝ)) (b := fun _ : Fin (m + 1) => 1)) ?_
          intro x hx
          rw [Set.mem_Icc]
          refine ⟨fun i => ?_, fun i => ?_⟩
          · by_contra h; push Not at h
            exact hx (hsupp x ⟨i, by rw [abs_of_neg (by linarith)]; linarith⟩)
          · by_contra h; push Not at h
            exact hx (hsupp x ⟨i, by rw [abs_of_pos (by linarith)]; linarith⟩)
        exact hφ_cont.integrable_of_hasCompactSupport hcs
      have hφ_full : ∫ x : Fin (m + 1) → ℝ, φ x = 0 := by
        rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Set.Icc (fun _ => -1) (fun _ => 1))]
        · exact hint
        · intro x hx
          rw [Set.mem_Icc, not_and_or] at hx
          rcases hx with h | h
          · simp only [Pi.le_def, not_forall, not_le] at h
            obtain ⟨i, hi⟩ := h
            exact hsupp x ⟨i, by rw [abs_of_neg (by linarith)]; linarith⟩
          · simp only [Pi.le_def, not_forall, not_le] at h
            obtain ⟨i, hi⟩ := h
            exact hsupp x ⟨i, by rw [abs_of_pos (by linarith)]; linarith⟩
      have hfub : ∫ x : Fin (m + 1) → ℝ, φ x =
          ∫ y : Fin m → ℝ, ∫ t : ℝ, φ (Fin.cons t y) := by
        have hmp := (MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0).symm
        rw [← hmp.integral_comp']
        have hcomp_eq : (fun p : ℝ × (Fin m → ℝ) =>
            φ ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0).symm p)) =
            (fun p : ℝ × (Fin m → ℝ) => φ (Fin.cons p.1 p.2)) := by
          ext ⟨t, y⟩
          congr 1; ext k
          refine Fin.cases ?_ ?_ k
          · simp [MeasurableEquiv.piFinSuccAbove_symm_apply]
          · intro j; simp [MeasurableEquiv.piFinSuccAbove_symm_apply]
        rw [hcomp_eq]
        have hint_prod : Integrable (fun p : ℝ × (Fin m → ℝ) => φ (Fin.cons p.1 p.2))
            (volume.prod volume) := by
          rw [← hcomp_eq]
          exact (hmp.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).mpr hφ_int
        exact MeasureTheory.integral_prod_symm _ hint_prod
      have hg_eq_full : ∀ y : Fin m → ℝ, g y = ∫ t : ℝ, φ (Fin.cons t y) := by
        intro y
        rw [hg_eq_cons]
        rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
          ← MeasureTheory.integral_Icc_eq_integral_Ioc,
          setIntegral_eq_integral_of_forall_compl_eq_zero]
        intro t ht
        rw [Set.mem_Icc, not_and_or, not_le, not_le] at ht
        rcases ht with h | h
        · exact hsupp (Fin.cons t y) ⟨0, by simp only [Fin.cons_zero]; rw [abs_of_neg (by linarith)]; linarith⟩
        · exact hsupp (Fin.cons t y) ⟨0, by simp only [Fin.cons_zero]; rw [abs_of_pos (by linarith)]; linarith⟩
      have hg_full : ∫ y : Fin m → ℝ, g y = 0 := by
        simp_rw [hg_eq_full]; rw [← hfub, hφ_full]
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
      · exact hg_full
      · intro y hy
        rw [Set.mem_Icc, not_and_or] at hy
        rcases hy with h | h
        · simp only [Pi.le_def, not_forall, not_le] at h
          obtain ⟨j, hj⟩ := h
          exact hg_supp y ⟨j, by rw [abs_of_neg (by linarith)]; linarith⟩
        · simp only [Pi.le_def, not_forall, not_le] at h
          obtain ⟨j, hj⟩ := h
          exact hg_supp y ⟨j, by rw [abs_of_pos (by linarith)]; linarith⟩
    -- Apply induction hypothesis to `g`
    obtain ⟨Wt, Wt', hWt, hWt'_cont, hWt_supp, hWt_div⟩ := ih g g' hg_deriv hg'_cont hg_supp hg_int
    -- Define `h (t, y) := φ (Fin.cons t y) - eta1D t * g y`
    let h : ℝ × (Fin m → ℝ) → ℝ := fun p => φ (Fin.cons p.1 p.2) - eta1D p.1 * g p.2
    let h' : ℝ × (Fin m → ℝ) → (ℝ × (Fin m → ℝ)) →L[ℝ] ℝ := fun p =>
      (φ' (consL p)).comp consL -
        (g p.2 • ((fderiv ℝ eta1D p.1).comp (ContinuousLinearMap.fst ℝ ℝ (Fin m → ℝ))) +
          eta1D p.1 • ((g' p.2).comp (ContinuousLinearMap.snd ℝ ℝ (Fin m → ℝ))))
    have hh_deriv : ∀ p, HasFDerivAt h (h' p) p := by
      intro p
      have h1 : HasFDerivAt (fun q : ℝ × (Fin m → ℝ) => φ (consL q)) ((φ' (consL p)).comp consL) p :=
        (hφ (consL p)).comp p consL.hasFDerivAt
      have h2 : HasFDerivAt (fun q : ℝ × (Fin m → ℝ) => eta1D q.1)
          ((fderiv ℝ eta1D p.1).comp (ContinuousLinearMap.fst ℝ ℝ (Fin m → ℝ))) p :=
        (contDiff_eta1D.differentiable (by simp) p.1).hasFDerivAt.comp p hasFDerivAt_fst
      have h3 : HasFDerivAt (fun q : ℝ × (Fin m → ℝ) => g q.2)
          ((g' p.2).comp (ContinuousLinearMap.snd ℝ ℝ (Fin m → ℝ))) p :=
        (hg_deriv p.2).comp p hasFDerivAt_snd
      have hprod := h2.fun_mul h3
      have hfun_eq : h = fun q => φ (consL q) - eta1D q.1 * g q.2 := by
        ext q; simp [h, hconsL]
      have hderiv_eq : (φ' (consL p)).comp consL -
          (eta1D p.1 • ((g' p.2).comp (ContinuousLinearMap.snd ℝ ℝ (Fin m → ℝ))) +
            g p.2 • ((fderiv ℝ eta1D p.1).comp (ContinuousLinearMap.fst ℝ ℝ (Fin m → ℝ)))) = h' p := by
        dsimp only [h']
        rw [add_comm (eta1D p.1 • _)]
      rw [hfun_eq, ← hderiv_eq]
      exact h1.fun_sub hprod
    have hh'_cont : Continuous h' := by
      have hc1 : Continuous (fun p : ℝ × (Fin m → ℝ) => (φ' (consL p)).comp consL) :=
        ((ContinuousLinearMap.compL ℝ (ℝ × (Fin m → ℝ)) (Fin (m + 1) → ℝ) ℝ).flip consL).continuous.comp
          (hφ'_cont.comp consL.continuous)
      have hg_cont : Continuous g := continuous_iff_continuousAt.mpr fun y => (hg_deriv y).continuousAt
      have hfd_eta : Continuous (fderiv ℝ eta1D) :=
        (contDiff_eta1D.fderiv_right (m := 1) (by simp)).continuous
      have hc2 : Continuous (fun p : ℝ × (Fin m → ℝ) =>
          g p.2 • ((fderiv ℝ eta1D p.1).comp (ContinuousLinearMap.fst ℝ ℝ (Fin m → ℝ)))) :=
        (hg_cont.comp continuous_snd).smul
          (((ContinuousLinearMap.compL ℝ (ℝ × (Fin m → ℝ)) ℝ ℝ).flip
            (ContinuousLinearMap.fst ℝ ℝ (Fin m → ℝ))).continuous.comp (hfd_eta.comp continuous_fst))
      have hc3 : Continuous (fun p : ℝ × (Fin m → ℝ) =>
          eta1D p.1 • ((g' p.2).comp (ContinuousLinearMap.snd ℝ ℝ (Fin m → ℝ)))) :=
        (contDiff_eta1D.continuous.comp continuous_fst).smul
          (((ContinuousLinearMap.compL ℝ (ℝ × (Fin m → ℝ)) (Fin m → ℝ) ℝ).flip
            (ContinuousLinearMap.snd ℝ ℝ (Fin m → ℝ))).continuous.comp (hg'_cont.comp continuous_snd))
      exact hc1.sub (hc2.add hc3)
    -- Define `W0 (t, y) := ∫ s in (-1)..t, h (s, y)`
    let splitL : (Fin (m + 1) → ℝ) →L[ℝ] ℝ × (Fin m → ℝ) :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (m + 1) => ℝ) 0).prod
        (ContinuousLinearMap.pi fun j : Fin m =>
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (m + 1) => ℝ) j.succ)
    let W0p : ℝ × (Fin m → ℝ) → ℝ := fun p => ∫ s in (-1 : ℝ)..p.1, h (s, p.2)
    let W0p' : ℝ × (Fin m → ℝ) → (ℝ × (Fin m → ℝ)) →L[ℝ] ℝ := fun p =>
      (h p • ContinuousLinearMap.fst ℝ ℝ (Fin m → ℝ)) +
        (∫ s in (-1 : ℝ)..p.1,
          (h' (s, p.2)).comp (ContinuousLinearMap.inr ℝ ℝ (Fin m → ℝ))).comp
          (ContinuousLinearMap.snd ℝ ℝ (Fin m → ℝ))
    have hW0p_deriv : ∀ p, HasFDerivAt W0p (W0p' p) p := fun ⟨t, y⟩ =>
      hasFDerivAt_intervalIntegral_varUpper hh_deriv hh'_cont t y
    have hW0p'_cont : Continuous W0p' := by
      have hh_cont : Continuous h := continuous_iff_continuousAt.mpr fun p => (hh_deriv p).continuousAt
      have hc1 : Continuous (fun p : ℝ × (Fin m → ℝ) =>
          h p • ContinuousLinearMap.fst ℝ ℝ (Fin m → ℝ)) :=
        hh_cont.smul continuous_const
      let Fint : (ℝ × (Fin m → ℝ)) → ℝ → (Fin m → ℝ) →L[ℝ] ℝ := fun p s =>
        (h' (s, p.2)).comp (ContinuousLinearMap.inr ℝ ℝ (Fin m → ℝ))
      have hFint_cont : Continuous (Function.uncurry Fint) :=
        ((ContinuousLinearMap.compL ℝ (Fin m → ℝ) (ℝ × (Fin m → ℝ)) ℝ).flip
          (ContinuousLinearMap.inr ℝ ℝ (Fin m → ℝ))).continuous.comp
          (hh'_cont.comp (continuous_snd.prodMk (continuous_snd.comp continuous_fst)))
      have hint_cont : Continuous (fun p : ℝ × (Fin m → ℝ) => ∫ s in (-1 : ℝ)..p.1, Fint p s) :=
        intervalIntegral.continuous_parametric_intervalIntegral_of_continuous hFint_cont continuous_fst
      have hc2 : Continuous (fun p : ℝ × (Fin m → ℝ) =>
          (∫ s in (-1 : ℝ)..p.1, Fint p s).comp (ContinuousLinearMap.snd ℝ ℝ (Fin m → ℝ))) :=
        ((ContinuousLinearMap.compL ℝ (ℝ × (Fin m → ℝ)) (Fin m → ℝ) ℝ).flip
          (ContinuousLinearMap.snd ℝ ℝ (Fin m → ℝ))).continuous.comp hint_cont
      exact hc1.add hc2
    -- Assemble `W : ℝ^{m+1} → ℝ^{m+1}` and `W'`
    let W : (Fin (m + 1) → ℝ) → (Fin (m + 1) → ℝ) := fun x =>
      Fin.cons (W0p (splitL x)) (fun j => eta1D (x 0) * Wt (Fin.tail x) j)
    let tailL : (Fin (m + 1) → ℝ) →L[ℝ] (Fin m → ℝ) :=
      ContinuousLinearMap.pi fun j : Fin m =>
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (m + 1) => ℝ) j.succ
    let W' : (Fin (m + 1) → ℝ) → (Fin (m + 1) → ℝ) →L[ℝ] (Fin (m + 1) → ℝ) := fun x =>
      ContinuousLinearMap.pi fun k : Fin (m + 1) =>
        Fin.cases
          ((W0p' (splitL x)).comp splitL)
          (fun j =>
            Wt (Fin.tail x) j • ((fderiv ℝ eta1D (x 0)).comp
              (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (m + 1) => ℝ) 0)) +
            eta1D (x 0) • (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) j).comp
              (Wt' (Fin.tail x))).comp tailL))
          k
    refine ⟨W, W', ?_, ?_, ?_, ?_⟩
    · -- HasFDerivAt W (W' x) x
      intro x
      rw [hasFDerivAt_pi]
      intro k
      refine Fin.cases ?_ ?_ k
      · exact (hW0p_deriv (splitL x)).comp x splitL.hasFDerivAt
      · intro j
        have h1_base : HasFDerivAt eta1D (fderiv ℝ eta1D (x 0)) (x 0) :=
          (contDiff_eta1D.differentiable (by simp) (x 0)).hasFDerivAt
        have h1_proj : HasFDerivAt (fun y : Fin (m + 1) → ℝ => y 0)
            (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (m + 1) => ℝ) 0) x :=
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (m + 1) => ℝ) 0).hasFDerivAt
        have h1_comp := HasFDerivAt.comp x h1_base h1_proj
        have h1 : HasFDerivAt (fun y : Fin (m + 1) → ℝ => eta1D (y 0))
            ((fderiv ℝ eta1D (x 0)).comp
              (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (m + 1) => ℝ) 0)) x :=
          h1_comp
        have h2 : HasFDerivAt (fun y : Fin (m + 1) → ℝ => Wt (Fin.tail y) j)
            (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) j).comp
              (Wt' (Fin.tail x))).comp tailL) x :=
          ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) j).hasFDerivAt.comp
            (Fin.tail x) (hWt (Fin.tail x))).comp x tailL.hasFDerivAt
        have hprod := h1.fun_mul h2
        rw [add_comm (eta1D (x 0) • _)] at hprod
        exact hprod
    · -- Continuous W'
      have hWt_cont : Continuous Wt := continuous_iff_continuousAt.mpr fun y => (hWt y).continuousAt
      have hfd_eta : Continuous (fderiv ℝ eta1D) :=
        (contDiff_eta1D.fderiv_right (m := 1) (by simp)).continuous
      refine continuous_clm_apply.mpr fun v => continuous_pi fun k => ?_
      refine Fin.cases ?_ ?_ k
      · change Continuous (fun x => (W0p' (splitL x)) (splitL v))
        exact ((ContinuousLinearMap.apply ℝ ℝ (splitL v)).continuous).comp
          (hW0p'_cont.comp splitL.continuous)
      · intro j
        change Continuous (fun x =>
          Wt (tailL x) j * (fderiv ℝ eta1D (x 0) (v 0)) +
          eta1D (x 0) * ((Wt' (tailL x)) (tailL v) j))
        refine Continuous.add ?_ ?_
        · exact ((continuous_apply j).comp (hWt_cont.comp tailL.continuous)).mul
            (((ContinuousLinearMap.apply ℝ ℝ (v 0)).continuous).comp
              (hfd_eta.comp (continuous_apply 0)))
        · exact (contDiff_eta1D.continuous.comp (continuous_apply 0)).mul
            ((continuous_apply j).comp
              (((ContinuousLinearMap.apply ℝ (Fin m → ℝ) (tailL v)).continuous).comp
                (hWt'_cont.comp tailL.continuous)))
    · -- Support of W
      rintro x ⟨i, hi⟩
      ext k
      refine Fin.cases ?_ ?_ k
      · -- Coordinate 0: `W0p (x 0, Fin.tail x) = 0`
        change ∫ s in (-1 : ℝ)..(x 0), (φ (Fin.cons s (Fin.tail x)) - eta1D s * g (Fin.tail x)) = 0
        refine Fin.cases ?_ ?_ i hi
        · intro h0
          rcases le_or_gt (x 0) 0 with hneg | hpos
          · have hx0 : x 0 < -(7 / 8 : ℝ) := by rw [abs_of_nonpos hneg] at h0; linarith
            calc ∫ s in (-1 : ℝ)..(x 0), (φ (Fin.cons s (Fin.tail x)) - eta1D s * g (Fin.tail x))
                = ∫ _s in (-1 : ℝ)..(x 0), (0 : ℝ) := by
                  refine intervalIntegral.integral_congr fun s hs => ?_
                  have hs_lt : s < -(7 / 8 : ℝ) := by
                    rcases Set.mem_uIcc.mp hs with ⟨_, hhi⟩ | ⟨_, hhi⟩ <;> linarith
                  have hφ0 : φ (Fin.cons s (Fin.tail x)) = 0 :=
                    hsupp _ ⟨0, by simp only [Fin.cons_zero]; rw [abs_of_neg (by linarith : s < 0)]; linarith⟩
                  have heta0 : eta1D s = 0 :=
                    eta1D_eq_zero_of_abs_gt (by rw [abs_of_neg (by linarith : s < 0)]; linarith)
                  rw [hφ0, heta0, zero_mul, sub_zero]
              _ = 0 := intervalIntegral.integral_zero
          · have hx0 : (7 / 8 : ℝ) < x 0 := by rw [abs_of_pos hpos] at h0; linarith
            have hc_phi : Continuous (fun s => φ (Fin.cons s (Fin.tail x))) := by
              have heq : (fun s => φ (Fin.cons s (Fin.tail x))) = fun s => φ (consL (s, Fin.tail x)) := by
                ext s; rw [hconsL]
              rw [heq]
              exact hφ_cont.comp (consL.continuous.comp (continuous_id.prodMk continuous_const))
            have hc_eta : Continuous (fun s => eta1D s * g (Fin.tail x)) :=
              contDiff_eta1D.continuous.mul continuous_const
            have hsplit_int :
                (∫ s in (-1 : ℝ)..(x 0), (φ (Fin.cons s (Fin.tail x)) - eta1D s * g (Fin.tail x))) =
                (∫ s in (-1 : ℝ)..1, (φ (Fin.cons s (Fin.tail x)) - eta1D s * g (Fin.tail x))) +
                (∫ s in (1 : ℝ)..(x 0), (φ (Fin.cons s (Fin.tail x)) - eta1D s * g (Fin.tail x))) :=
              (intervalIntegral.integral_add_adjacent_intervals
                ((hc_phi.sub hc_eta).intervalIntegrable _ _)
                ((hc_phi.sub hc_eta).intervalIntegrable _ _)).symm
            have htail0 : ∫ s in (1 : ℝ)..(x 0),
                (φ (Fin.cons s (Fin.tail x)) - eta1D s * g (Fin.tail x)) = 0 := by
              calc ∫ s in (1 : ℝ)..(x 0), (φ (Fin.cons s (Fin.tail x)) - eta1D s * g (Fin.tail x))
                  = ∫ _s in (1 : ℝ)..(x 0), (0 : ℝ) := by
                    refine intervalIntegral.integral_congr fun s hs => ?_
                    have hs_ge : (7 / 8 : ℝ) < s := by
                      rcases Set.mem_uIcc.mp hs with ⟨hlo, _⟩ | ⟨hlo, _⟩ <;> linarith
                    have hφ0 : φ (Fin.cons s (Fin.tail x)) = 0 :=
                      hsupp _ ⟨0, by simp [abs_of_pos (by linarith : 0 < s)]; linarith⟩
                    have heta0 : eta1D s = 0 :=
                      eta1D_eq_zero_of_abs_gt (by rw [abs_of_pos (by linarith : 0 < s)]; linarith)
                    rw [hφ0, heta0, zero_mul, sub_zero]
                _ = 0 := intervalIntegral.integral_zero
            have hmain0 : ∫ s in (-1 : ℝ)..1,
                (φ (Fin.cons s (Fin.tail x)) - eta1D s * g (Fin.tail x)) = 0 := by
              rw [intervalIntegral.integral_sub (hc_phi.intervalIntegrable _ _) (hc_eta.intervalIntegrable _ _),
                intervalIntegral.integral_mul_const, intervalIntegral_eta1D, one_mul, ← hg_eq_cons]
              exact sub_self _
            rw [hsplit_int, hmain0, htail0, add_zero]
        · intro j hj
          calc ∫ s in (-1 : ℝ)..(x 0), (φ (Fin.cons s (Fin.tail x)) - eta1D s * g (Fin.tail x))
              = ∫ _s in (-1 : ℝ)..(x 0), (0 : ℝ) := by
                refine intervalIntegral.integral_congr fun s _ => ?_
                have hφ0 : φ (Fin.cons s (Fin.tail x)) = 0 := hsupp _ ⟨j.succ, hj⟩
                have hg0 : g (Fin.tail x) = 0 := hg_supp (Fin.tail x) ⟨j, hj⟩
                rw [hφ0, hg0, mul_zero, sub_self]
            _ = 0 := intervalIntegral.integral_zero
      · -- Coordinate `j.succ`: `eta1D (x 0) * Wt (Fin.tail x) j = 0`
        intro j
        change eta1D (x 0) * Wt (Fin.tail x) j = 0
        refine Fin.cases ?_ ?_ i hi
        · intro h0
          rw [eta1D_eq_zero_of_abs_gt (by linarith), zero_mul]
        · intro r hr
          have hWt0 : Wt (Fin.tail x) j = 0 := congrFun (hWt_supp (Fin.tail x) ⟨r, hr⟩) j
          rw [hWt0, mul_zero]
    · -- Divergence equals `φ x`
      intro x
      rw [Fin.sum_univ_succ]
      have h0 : W' x (Pi.single 0 1) 0 = φ x - eta1D (x 0) * g (Fin.tail x) := by
        change (W0p' (splitL x)) (splitL (Pi.single 0 1)) = _
        have hsp : splitL (Pi.single (0 : Fin (m + 1)) (1 : ℝ)) = (1, 0) := by
          ext
          · simp [splitL]
          · simp [splitL]
        rw [hsp]
        dsimp only [W0p', h]
        simp only [_root_.add_apply, _root_.smul_apply, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', map_zero, add_zero, smul_eq_mul, mul_one]
        have hcx : Fin.cons (x 0) (Fin.tail x) = x := by
          ext k; refine Fin.cases rfl (fun _ => rfl) k
        change φ (Fin.cons (x 0) (Fin.tail x)) - eta1D (x 0) * g (Fin.tail x) = _
        rw [hcx]
      have hs : ∀ j : Fin m, W' x (Pi.single j.succ 1) j.succ =
          eta1D (x 0) * Wt' (Fin.tail x) (Pi.single j 1) j := by
        intro j
        change Wt (Fin.tail x) j * (fderiv ℝ eta1D (x 0) ((Pi.single j.succ (1 : ℝ) : Fin (m + 1) → ℝ) 0)) +
          eta1D (x 0) * ((Wt' (Fin.tail x)) (tailL (Pi.single j.succ (1 : ℝ))) j) = _
        have h0' : (Pi.single j.succ (1 : ℝ) : Fin (m + 1) → ℝ) 0 = 0 := by
          simp
        have ht' : tailL (Pi.single j.succ (1 : ℝ)) = Pi.single j (1 : ℝ) := by
          ext r; simp [tailL, Pi.single_apply]
        rw [h0', map_zero, mul_zero, zero_add, ht']
      rw [h0]
      simp_rw [hs, ← Finset.mul_sum, hWt_div]
      ring

/-! ### 4. Smooth Degree `smoothDeg`: Homotopy Invariance, Multiplicativity, Identity, Constant -/

private noncomputable def smoothDeg {m : ℕ} (f : (Fin m → ℝ) → (Fin m → ℝ)) : ℝ :=
  ∫ x in Set.Icc (fun _ : Fin m => (-2 : ℝ)) (fun _ : Fin m => 2),
    annulusBump m (radExt f x) * (jacMat (radExt f) x).det

private lemma smoothDeg_id {m : ℕ} (hm : 1 ≤ m) : smoothDeg (id : (Fin m → ℝ) → (Fin m → ℝ)) = 1 := by
  unfold smoothDeg
  have heq : ∀ x : Fin m → ℝ,
      annulusBump m (radExt id x) * (jacMat (radExt id) x).det = annulusBump m x := by
    intro x
    by_cases hx : 1 / 4 < sqNorm x
    · have hopen : IsOpen {y : Fin m → ℝ | (1 / 4 : ℝ) < sqNorm y} :=
        isOpen_lt continuous_const contDiff_sqNorm.continuous
      have hev : radExt id =ᶠ[𝓝 x] id := by
        filter_upwards [hopen.mem_nhds hx] with y hy
        exact radExt_id_eq_of_ge (le_of_lt hy)
      have hJ : jacMat (radExt id) x = 1 := by
        rw [← jacMat_id x]
        ext i j
        have hev_i : (fun y => radExt id y i) =ᶠ[𝓝 x] (fun y => id y i) :=
          hev.mono fun y hy => congrFun hy i
        simp only [jacMat, pderiv, hev_i.fderiv_eq]
      rw [radExt_id_eq_of_ge (le_of_lt hx), hJ, Matrix.det_one, mul_one]
    · have hle : sqNorm x ≤ 1 / 4 := not_lt.mp hx
      have h1 : annulusBump m x = 0 := by
        by_contra hne
        have := (annulusBump_support hm hne).1
        linarith
      have h2 : annulusBump m (radExt id x) = 0 := by
        by_contra hne
        have hlt := (annulusBump_support hm hne).1
        have hsq := sqNorm_radExt_le (f := id) (fun _ hu => hu) x
        linarith
      rw [h1, h2, zero_mul]
  simp_rw [heq]
  exact integral_annulusBump_box hm (by norm_num)

private lemma smoothDeg_const {m : ℕ} (hm : 2 ≤ m) (c : Fin m → ℝ) :
    smoothDeg (fun _ : Fin m → ℝ => c) = 0 := by
  unfold smoothDeg
  refine setIntegral_eq_zero_of_forall_eq_zero fun x _ => ?_
  have hdet0 : (jacMat (radExt (fun _ => c)) x).det = 0 := by
    -- Every row `i` of `jacMat` is `c i` times the SAME gradient vector `∇ φ(x)`!
    let φ : (Fin m → ℝ) → ℝ := fun y =>
      if sqNorm y ≤ 1 / 16 then 0 else radFactor (sqNorm y) * Real.sqrt (sqNorm y)
    have hrad : ∀ y i, radExt (fun _ => c) y i = c i * φ y := by
      intro y i
      unfold radExt φ
      split_ifs <;> simp [mul_comm]
    have hφ_cd : ContDiff ℝ ∞ φ := by
      rw [contDiff_iff_contDiffAt]
      intro y
      by_cases hy : sqNorm y < 1 / 8
      · have hopen : IsOpen {z : Fin m → ℝ | sqNorm z < 1 / 8} :=
          isOpen_lt contDiff_sqNorm.continuous continuous_const
        have hev : φ =ᶠ[𝓝 y] (fun _ => (0 : ℝ)) := by
          filter_upwards [hopen.mem_nhds hy] with z hz
          unfold φ; split_ifs
          · rfl
          · rw [radFactor_eq_zero_of_le (le_of_lt hz), zero_mul]
        exact contDiffAt_const.congr_of_eventuallyEq hev
      · have hy' : (1 / 16 : ℝ) < sqNorm y := by linarith
        have hopen : IsOpen {z : Fin m → ℝ | (1 / 16 : ℝ) < sqNorm z} :=
          isOpen_lt continuous_const contDiff_sqNorm.continuous
        have hev : φ =ᶠ[𝓝 y] (fun z => radFactor (sqNorm z) * Real.sqrt (sqNorm z)) := by
          filter_upwards [hopen.mem_nhds hy'] with z hz
          unfold φ; rw [ite_eq_right (not_le.mpr hz)]
        have hrf := contDiff_radFactor.contDiffAt.comp y contDiff_sqNorm.contDiffAt
        have hsq := ContDiffAt.sqrt contDiff_sqNorm.contDiffAt (by linarith)
        exact (hrf.mul hsq).congr_of_eventuallyEq hev
    have hφ_diff : DifferentiableAt ℝ φ x := hφ_cd.differentiable (by simp) x
    have hJ : ∀ i j, jacMat (radExt (fun _ => c)) x i j = c i * pderiv φ j x := by
      intro i j
      have hf : (fun y => radExt (fun _ => c) y i) = (fun y => c i * φ y) := by
        ext y; exact hrad y i
      rw [jacMat, hf, pderiv_const_mul _ hφ_diff]
    -- Rows `0` and `1` are linearly dependent (both scalar multiples of `pderiv φ · x`),
    -- so `∃ v ≠ 0, v ⬝ᵥ (jacMat) = 0`, hence `det = 0`.
    let i0 : Fin m := ⟨0, by omega⟩
    let i1 : Fin m := ⟨1, by omega⟩
    have hne : i0 ≠ i1 := by intro h; have := congrArg Fin.val h; simp [i0, i1] at this
    by_cases hc0 : c i0 = 0
    · refine Matrix.det_eq_zero_of_row_eq_zero i0 fun j => ?_
      rw [hJ, hc0, zero_mul]
    · have hupd : ((jacMat (radExt (fun _ => c)) x).updateRow i1
          ((jacMat (radExt (fun _ => c)) x) i1 + (-(c i1 / c i0)) • (jacMat (radExt (fun _ => c)) x) i0)).det =
          (jacMat (radExt (fun _ => c)) x).det :=
        Matrix.det_updateRow_add_smul_self _ hne.symm (-(c i1 / c i0))
      rw [← hupd]
      refine Matrix.det_eq_zero_of_row_eq_zero i1 fun j => ?_
      simp only [Matrix.updateRow_self, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hJ]
      field_simp [hc0]; ring
  rw [hdet0, mul_zero]

private lemma smoothDeg_homotopy {m : ℕ} (hm : 1 ≤ m)
    {f₀ f₁ : (Fin m → ℝ) → (Fin m → ℝ)}
    {H : ℝ × (Fin m → ℝ) → (Fin m → ℝ)}
    (hH : ContDiff ℝ ∞ H)
    (hHS : ∀ t u, sqNorm u = 1 → sqNorm (H (t, u)) = 1)
    (h0 : ∀ u, sqNorm u = 1 → H (0, u) = f₀ u)
    (h1 : ∀ u, sqNorm u = 1 → H (1, u) = f₁ u) :
    smoothDeg f₀ = smoothDeg f₁ := by
  -- Apply Divergence Theorem on `[0, 1] × [-2, 2]^m` to the divergence-free vector field of `radExtHom H`!
  let R : ℝ × (Fin m → ℝ) → (Fin m → ℝ) := radExtHom H
  have hR_cd : ContDiff ℝ ∞ R := contDiff_radExtHom hH
  have hR_cd2 : ContDiff ℝ 2 R := hR_cd.of_le (by simp)
  let Rx : ℝ → (Fin m → ℝ) → (Fin m → ℝ) := fun t x => R (t, x)
  let dtR : (Fin (m + 1) → ℝ) → (Fin m → ℝ) := fun w i =>
    pderiv (fun u => R (u 0, Fin.tail u) i) 0 w
  let V : (Fin (m + 1) → ℝ) → (Fin (m + 1) → ℝ) := fun w =>
    Fin.cons
      (annulusBump m (Rx (w 0) (Fin.tail w)) * (jacMat (Rx (w 0)) (Fin.tail w)).det)
      (fun j => -annulusBump m (Rx (w 0) (Fin.tail w)) *
        ∑ i : Fin m, (jacMat (Rx (w 0)) (Fin.tail w)).adjugate j i * dtR w i)
  -- Show `V` is `C^∞` (hence `C^1`)
  let splitL : (Fin (m + 1) → ℝ) →L[ℝ] ℝ × (Fin m → ℝ) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (m + 1) => ℝ) 0).prod
      (ContinuousLinearMap.pi fun j : Fin m =>
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (m + 1) => ℝ) j.succ)
  let G : (Fin (m + 1) → ℝ) → (Fin m → ℝ) := fun w => R (splitL w)
  have hG_cd : ContDiff ℝ ∞ G := hR_cd.comp splitL.contDiff
  have hGi_cd : ∀ i : Fin m, ContDiff ℝ ∞ (fun w => G w i) := fun i =>
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) i).contDiff.comp hG_cd
  have hjac_eq : ∀ (w : Fin (m + 1) → ℝ) (i j : Fin m),
      jacMat (Rx (w 0)) (Fin.tail w) i j = pderiv (fun u => G u i) j.succ w := by
    intro w i j
    let emb : (Fin m → ℝ) → (Fin (m + 1) → ℝ) := fun x => Fin.cons (w 0) x
    have hemb_deriv : HasFDerivAt emb
        (ContinuousLinearMap.pi fun k : Fin (m + 1) =>
          Fin.cases (0 : (Fin m → ℝ) →L[ℝ] ℝ)
            (fun r => ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) r) k)
        (Fin.tail w) := by
      rw [hasFDerivAt_pi]
      intro k
      refine Fin.cases ?_ ?_ k
      · exact hasFDerivAt_const (w 0) (Fin.tail w)
      · intro r
        exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) r).hasFDerivAt
    have hemb_val : emb (Fin.tail w) = w := by ext k; refine Fin.cases rfl (fun _ => rfl) k
    have hcomp : HasFDerivAt (fun x => G (emb x) i)
        ((fderiv ℝ (fun u => G u i) w).comp
          (ContinuousLinearMap.pi fun k : Fin (m + 1) =>
            Fin.cases (0 : (Fin m → ℝ) →L[ℝ] ℝ)
              (fun r => ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) r) k))
        (Fin.tail w) := by
      have hd : HasFDerivAt (fun u => G u i) (fderiv ℝ (fun u => G u i) w) (emb (Fin.tail w)) := by
        rw [hemb_val]; exact ((hGi_cd i).differentiable (by simp) w).hasFDerivAt
      exact hd.comp (Fin.tail w) hemb_deriv
    have hfun_eq : (fun x => Rx (w 0) x i) = (fun x => G (emb x) i) := by
      ext x; simp [Rx, G, splitL, emb]
    rw [jacMat, hfun_eq, pderiv_eq_of_hasFDerivAt hcomp, ContinuousLinearMap.comp_apply]
    have hvec : (ContinuousLinearMap.pi fun k : Fin (m + 1) =>
        Fin.cases (0 : (Fin m → ℝ) →L[ℝ] ℝ)
          (fun r => ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) r) k)
        (Pi.single j (1 : ℝ)) = (Pi.single j.succ (1 : ℝ) : Fin (m + 1) → ℝ) := by
      ext k; refine Fin.cases (by simp) (fun r => by simp [Pi.single_apply]) k
    rw [hvec]; rfl
  have hV_cd : ContDiff ℝ 1 V := by
    rw [contDiff_pi]
    intro k
    refine Fin.cases ?_ ?_ k
    · have h0eq : (fun w => V w 0) =
          fun w => annulusBump m (G w) *
            ∑ σ : Equiv.Perm (Fin m), (Equiv.Perm.sign σ : ℝ) *
              ∏ l : Fin m, pderiv (fun u => G u (σ l)) l.succ w := by
        ext w
        simp only [V, Fin.cons_zero]
        have hG' : Rx (w 0) (Fin.tail w) = G w := rfl
        rw [hG', Matrix.det_apply']
        congr 1
        refine Finset.sum_congr rfl fun σ _ => ?_
        congr 1
        refine Finset.prod_congr rfl fun l _ => hjac_eq w (σ l) l
      rw [h0eq]
      exact ((contDiff_annulusBump m).of_le (by simp) |>.comp (hG_cd.of_le (by simp))).mul
        (ContDiff.sum fun σ _ => contDiff_const.mul
          (contDiff_finset_prod fun l _ => contDiff_pderiv (n := 1) ((hGi_cd (σ l)).of_le (by simp)) l.succ))
    · intro j
      have hjeq : (fun w => V w j.succ) =
          fun w => -(annulusBump m (G w)) *
            ∑ i : Fin m,
              (∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin m) => σ j = i),
                (Equiv.Perm.sign σ : ℝ) *
                  ∏ l ∈ Finset.univ.erase j, pderiv (fun u => G u (σ l)) l.succ w) *
              pderiv (fun u => G u i) 0 w := by
        ext w
        simp only [V, Fin.cons_succ]
        have hG' : Rx (w 0) (Fin.tail w) = G w := rfl
        rw [hG']
        congr 1
        refine Finset.sum_congr rfl fun i _ => ?_
        congr 1
        rw [adjugate_entry_perm]
        refine Finset.sum_congr rfl fun σ _ => ?_
        congr 1
        refine Finset.prod_congr rfl fun l _ => hjac_eq w (σ l) l
      rw [hjeq]
      exact (((contDiff_annulusBump m).of_le (by simp) |>.comp (hG_cd.of_le (by simp))).neg).mul
        (ContDiff.sum fun i _ =>
          (ContDiff.sum fun σ _ => contDiff_const.mul
            (contDiff_finset_prod fun l _ => contDiff_pderiv (n := 1) ((hGi_cd (σ l)).of_le (by simp)) l.succ)).mul
          (contDiff_pderiv (n := 1) ((hGi_cd i).of_le (by simp)) 0))
  -- Apply `integral_divergence_of_hasFDerivAt_off_countable` on `a = Fin.cons 0 (-2)`, `b = Fin.cons 1 2`
  let a : Fin (m + 1) → ℝ := Fin.cons 0 (fun _ => -2)
  let b : Fin (m + 1) → ℝ := Fin.cons 1 (fun _ => 2)
  have hle : a ≤ b := fun k => by
    dsimp only [a, b]
    refine Fin.cases (by norm_num) (fun _ => by norm_num) k
  have hdiv_zero : ∀ w, ∑ k : Fin (m + 1), fderiv ℝ V w (Pi.single k 1) k = 0 := by
    intro w
    have heq : ∀ k : Fin (m + 1),
        fderiv ℝ V w (Pi.single k 1) k = pderiv (fun u => V u k) k w := by
      intro k
      have hk : HasFDerivAt (fun u => V u k)
          ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (m + 1) => ℝ) k).comp (fderiv ℝ V w)) w :=
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (m + 1) => ℝ) k).hasFDerivAt.comp
          w (hV_cd.differentiable (by simp) w).hasFDerivAt
      rw [pderiv_eq_of_hasFDerivAt hk]; rfl
    simp_rw [heq]
    exact homotopy_div_zero hR_cd2 ((contDiff_annulusBump m).of_le (by simp)) w
  have hdiv := MeasureTheory.integral_divergence_of_hasFDerivAt_off_countable a b hle V (fderiv ℝ V)
    ∅ Set.countable_empty hV_cd.continuous.continuousOn
    (fun w _ => (hV_cd.differentiable (by simp) w).hasFDerivAt)
    (by simp_rw [hdiv_zero]; exact integrableOn_zero)
  simp_rw [hdiv_zero, integral_zero] at hdiv
  rw [Fin.sum_univ_succ] at hdiv
  -- Spatial boundary faces `k = j.succ` vanish because `‖x‖_2 ≥ |x_j| = 2`, so `‖R(t, x)‖_2 = ‖x‖_2 ≥ 2 > 7/8`!
  have hspatial_zero : ∑ j : Fin m,
      ((∫ y in Set.Icc (a ∘ Fin.succAbove j.succ) (b ∘ Fin.succAbove j.succ),
          V (j.succ.insertNth (b j.succ) y) j.succ) -
        ∫ y in Set.Icc (a ∘ Fin.succAbove j.succ) (b ∘ Fin.succAbove j.succ),
          V (j.succ.insertNth (a j.succ) y) j.succ) = 0 := by
    refine Finset.sum_eq_zero fun j _ => ?_
    have hface : ∀ (val : ℝ) (hval : |val| = 2) (y : Fin m → ℝ),
        V (Fin.insertNth (α := fun _ => ℝ) j.succ val y) j.succ = 0 := by
      intro val hval y
      set w := Fin.insertNth (α := fun _ => ℝ) j.succ val y
      have hsqx : 4 ≤ sqNorm (Fin.tail w) := by
        have hle1 : (Fin.tail w j) ^ 2 ≤ sqNorm (Fin.tail w) :=
          Finset.single_le_sum (fun r _ => sq_nonneg _) (Finset.mem_univ j)
        have hwj : Fin.tail w j = val := by
          change (Fin.insertNth (α := fun _ => ℝ) j.succ val y) j.succ = val
          exact Fin.insertNth_apply_same (α := fun _ => ℝ) j.succ val y
        rw [hwj, ← sq_abs, hval] at hle1
        linarith
      have hsqR : 4 ≤ sqNorm (Rx (w 0) (Fin.tail w)) := by
        have := sqNorm_radExt_eq_of_ge (f := fun u => H (w 0, u)) (hHS (w 0)) (x := Fin.tail w) (by linarith)
        change 4 ≤ sqNorm (radExt (fun u => H (w 0, u)) (Fin.tail w))
        linarith
      have hbump0 : annulusBump m (Rx (w 0) (Fin.tail w)) = 0 := by
        by_contra hne
        have := (annulusBump_support hm hne).2.1
        linarith
      simp [V, hbump0]
    have hf1 : ∫ y in Set.Icc (a ∘ Fin.succAbove j.succ) (b ∘ Fin.succAbove j.succ),
        V (j.succ.insertNth (b j.succ) y) j.succ = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero fun y _ => hface 2 (by norm_num) y
    have hf2 : ∫ y in Set.Icc (a ∘ Fin.succAbove j.succ) (b ∘ Fin.succAbove j.succ),
        V (j.succ.insertNth (a j.succ) y) j.succ = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero fun y _ => hface (-2) (by norm_num) y
    rw [hf1, hf2, sub_self]
  rw [hspatial_zero, add_zero] at hdiv
  -- Compare `t = 0` and `t = 1` faces with `smoothDeg f₀` and `smoothDeg f₁`!
  have hface_a : a ∘ Fin.succAbove 0 = fun _ : Fin m => (-2 : ℝ) := by ext j; rfl
  have hface_b : b ∘ Fin.succAbove 0 = fun _ : Fin m => (2 : ℝ) := by ext j; rfl
  have hR0 : Rx 0 = radExt f₀ := by
    ext x i
    unfold Rx R radExtHom radExt
    split_ifs with h
    · rfl
    · have hpos : 0 < sqNorm x := by linarith
      have hu : sqNorm ((Real.sqrt (sqNorm x))⁻¹ • x) = 1 := by
        rw [sqNorm_smul, inv_pow, Real.sq_sqrt (le_of_lt hpos), inv_mul_cancel₀ (ne_of_gt hpos)]
      change (radFactor (sqNorm x) * √(sqNorm x)) * H (0, (√(sqNorm x))⁻¹ • x) i =
        (radFactor (sqNorm x) * √(sqNorm x)) * f₀ ((√(sqNorm x))⁻¹ • x) i
      rw [h0 _ hu]
  have hR1 : Rx 1 = radExt f₁ := by
    ext x i
    unfold Rx R radExtHom radExt
    split_ifs with h
    · rfl
    · have hpos : 0 < sqNorm x := by linarith
      have hu : sqNorm ((Real.sqrt (sqNorm x))⁻¹ • x) = 1 := by
        rw [sqNorm_smul, inv_pow, Real.sq_sqrt (le_of_lt hpos), inv_mul_cancel₀ (ne_of_gt hpos)]
      change (radFactor (sqNorm x) * √(sqNorm x)) * H (1, (√(sqNorm x))⁻¹ • x) i =
        (radFactor (sqNorm x) * √(sqNorm x)) * f₁ ((√(sqNorm x))⁻¹ • x) i
      rw [h1 _ hu]
  have hV0_1 : ∀ x : Fin m → ℝ, V (Fin.insertNth (α := fun _ => ℝ) 0 (b 0) x) 0 =
      annulusBump m (radExt f₁ x) * (jacMat (radExt f₁) x).det := by
    intro x
    have hb0 : b 0 = 1 := rfl
    have ht : Fin.tail (Fin.insertNth (α := fun _ => ℝ) 0 (1 : ℝ) x) = x := by ext j; simp
    have h0' : (Fin.insertNth (α := fun _ => ℝ) 0 (1 : ℝ) x) 0 = 1 := by simp
    simp only [V, Fin.cons_zero, hb0, h0', ht, hR1]
  have hV0_0 : ∀ x : Fin m → ℝ, V (Fin.insertNth (α := fun _ => ℝ) 0 (a 0) x) 0 =
      annulusBump m (radExt f₀ x) * (jacMat (radExt f₀) x).det := by
    intro x
    have ha0 : a 0 = 0 := rfl
    have ht : Fin.tail (Fin.insertNth (α := fun _ => ℝ) 0 (0 : ℝ) x) = x := by ext j; simp
    have h0' : (Fin.insertNth (α := fun _ => ℝ) 0 (0 : ℝ) x) 0 = 0 := by simp
    simp only [V, Fin.cons_zero, ha0, h0', ht, hR0]
  rw [hface_a, hface_b] at hdiv
  simp_rw [hV0_1, hV0_0] at hdiv
  unfold smoothDeg
  linarith

private lemma smoothDeg_comp {m : ℕ} (hm : 1 ≤ m)
    {f g : (Fin m → ℝ) → (Fin m → ℝ)}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hfS : ∀ u, sqNorm u = 1 → sqNorm (f u) = 1)
    (hgS : ∀ u, sqNorm u = 1 → sqNorm (g u) = 1) :
    smoothDeg (f ∘ g) = smoothDeg f * smoothDeg g := by
  let F := radExt f
  let G := radExt g
  have hF_cd : ContDiff ℝ ∞ F := contDiff_radExt hf
  have hG_cd : ContDiff ℝ ∞ G := contDiff_radExt hg
  -- Define `φ y := annulusBump m (F y) * det(DF y) - smoothDeg f * annulusBump m y`
  let φ : (Fin m → ℝ) → ℝ := fun y =>
    annulusBump m (F y) * (jacMat F y).det - smoothDeg f * annulusBump m y
  have hφ_cd : ContDiff ℝ 1 φ := by
    have hdet_cd : ContDiff ℝ 1 (fun y => (jacMat F y).det) := by
      have heq : (fun y => (jacMat F y).det) =
          fun y => ∑ σ : Equiv.Perm (Fin m), (Equiv.Perm.sign σ : ℝ) *
            ∏ k : Fin m, pderiv (fun z => F z (σ k)) k y := by
        ext y; rw [Matrix.det_apply']; simp [jacMat]
      rw [heq]
      exact ContDiff.sum fun σ _ => contDiff_const.mul
        (contDiff_finset_prod fun k _ => contDiff_pderiv (n := 1)
          (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) (σ k)).contDiff.comp hF_cd).of_le (by simp)) k)
    exact (((contDiff_annulusBump m).of_le (by simp) |>.comp (hF_cd.of_le (by simp))).mul hdet_cd).sub
      (contDiff_const.mul ((contDiff_annulusBump m).of_le (by simp)))
  have hφ_supp : ∀ y, (∃ i, 7 / 8 < |y i|) → φ y = 0 := by
    rintro y ⟨i, hi⟩
    have hsqy : (7 / 8 : ℝ) ^ 2 < sqNorm y := by
      have h1 : (y i) ^ 2 ≤ sqNorm y := Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
      nlinarith [sq_abs (y i)]
    have h1 : annulusBump m y = 0 := by
      by_contra hne; linarith [(annulusBump_support hm hne).2.1]
    have h2 : annulusBump m (F y) = 0 := by
      by_contra hne
      have hlt := (annulusBump_support hm hne).2.1
      have hsqF := sqNorm_radExt_eq_of_ge hfS (x := y) (by linarith)
      linarith
    simp [φ, h1, h2]
  have hφ_int : ∫ y in Set.Icc (fun _ : Fin m => (-1 : ℝ)) (fun _ : Fin m => 1), φ y = 0 := by
    have hbox_eq : ∫ y in Set.Icc (fun _ : Fin m => (-1 : ℝ)) (fun _ : Fin m => 1), φ y =
        ∫ y in Set.Icc (fun _ : Fin m => (-2 : ℝ)) (fun _ : Fin m => 2), φ y := by
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero,
        setIntegral_eq_integral_of_forall_compl_eq_zero]
      · intro y hy
        rw [Set.mem_Icc, not_and_or] at hy
        rcases hy with h | h
        · simp only [Pi.le_def, not_forall, not_le] at h; obtain ⟨i, hi⟩ := h
          exact hφ_supp y ⟨i, by rw [abs_of_neg (by linarith)]; linarith⟩
        · simp only [Pi.le_def, not_forall, not_le] at h; obtain ⟨i, hi⟩ := h
          exact hφ_supp y ⟨i, by rw [abs_of_pos (by linarith)]; linarith⟩
      · intro y hy
        rw [Set.mem_Icc, not_and_or] at hy
        rcases hy with h | h
        · simp only [Pi.le_def, not_forall, not_le] at h; obtain ⟨i, hi⟩ := h
          exact hφ_supp y ⟨i, by rw [abs_of_neg (by linarith)]; linarith⟩
        · simp only [Pi.le_def, not_forall, not_le] at h; obtain ⟨i, hi⟩ := h
          exact hφ_supp y ⟨i, by rw [abs_of_pos (by linarith)]; linarith⟩
    rw [hbox_eq]
    have hc1 : Continuous (fun y => annulusBump m (F y) * (jacMat F y).det) :=
      (hφ_cd.continuous.add ((continuous_const (y := smoothDeg f)).mul (contDiff_annulusBump m).continuous)).congr fun y => by
        simp [φ]
    have hc2 : Continuous (fun y => smoothDeg f * annulusBump m y) :=
      continuous_const.mul (contDiff_annulusBump m).continuous
    dsimp only [φ]
    rw [integral_sub hc1.continuousOn.integrableOn_Icc hc2.continuousOn.integrableOn_Icc,
      integral_const_mul, integral_annulusBump_box hm (by norm_num), mul_one]
    exact sub_self _
  -- Apply Box Poincaré Lemma to `φ`!
  obtain ⟨W, W', hW, hW'_cont, hW_supp, hW_div⟩ :=
    box_poincare m φ (fderiv ℝ φ) (fun y => (hφ_cd.differentiable (by simp) y).hasFDerivAt)
      (hφ_cd.continuous_fderiv (by simp)) hφ_supp hφ_int
  -- Define pulled-back vector field `U x j := ∑ i, adj(DG x)_{j, i} * W (G x) i`
  let U : (Fin m → ℝ) → (Fin m → ℝ) := fun x j =>
    ∑ i : Fin m, (jacMat G x).adjugate j i * W (G x) i
  have hG_cd2 : ContDiff ℝ 2 G := hG_cd.of_le (by simp)
  have hU_div : ∀ x, ∑ j : Fin m, pderiv (fun y => U y j) j x = φ (G x) * (jacMat G x).det := by
    intro x
    have hdiv_eq := div_pullback_identity hG_cd2 (fun y => (hW y).differentiableAt) x
    have hdivW : ∑ i : Fin m, pderiv (fun z => W z i) i (G x) = φ (G x) := by
      have : ∀ i : Fin m, pderiv (fun z => W z i) i (G x) = W' (G x) (Pi.single i 1) i := by
        intro i
        have hi : HasFDerivAt (fun z => W z i)
            ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) i).comp (W' (G x))) (G x) :=
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) i).hasFDerivAt.comp
            (G x) (hW (G x))
        rw [pderiv_eq_of_hasFDerivAt hi]; rfl
      simp_rw [this]
      exact hW_div (G x)
    rw [hdiv_eq, hdivW]
  -- Show `U` is `C^1` and vanishes on `∂([-2, 2]^m)`
  have hU_diff : ∀ x, DifferentiableAt ℝ U x := by
    intro x
    rw [differentiableAt_pi]
    intro j
    refine DifferentiableAt.fun_sum fun i _ => ?_
    have hadj_cd : ContDiff ℝ 1 (fun y => (jacMat G y).adjugate j i) := by
      have heq : (fun y => (jacMat G y).adjugate j i) =
          fun y => ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin m) => σ j = i),
            (Equiv.Perm.sign σ : ℝ) * ∏ k ∈ Finset.univ.erase j, pderiv (fun z => G z (σ k)) k y := by
        ext y; exact adjugate_entry_perm (jacMat G y) j i
      rw [heq]
      exact ContDiff.sum fun σ _ => contDiff_const.mul
        (contDiff_finset_prod fun k _ => contDiff_pderiv (n := 1)
          (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) (σ k)).contDiff.comp hG_cd).of_le (by simp)) k)
    have hWi : DifferentiableAt ℝ (fun y => W (G y) i) x :=
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) i).differentiableAt.comp
        (G x) (hW (G x)).differentiableAt).comp x (hG_cd.differentiable (by simp) x)
    exact (hadj_cd.differentiable (by simp) x).mul hWi
  have hU'_cont : Continuous (fderiv ℝ U) := by
    -- Each component `U · j` is a finite sum of products of `C^1` functions `adj(DG)_{j,i}` and `W_i ∘ G`
    have hW_cd1 : ContDiff ℝ 1 W := contDiff_one_iff_fderiv.mpr
      ⟨fun y => (hW y).differentiableAt, hW'_cont.congr fun y => (hW y).fderiv.symm⟩
    have hU_cd1 : ContDiff ℝ 1 U := by
      rw [contDiff_pi]
      intro j
      refine ContDiff.sum fun i _ => ?_
      have hadj_cd : ContDiff ℝ 1 (fun y => (jacMat G y).adjugate j i) := by
        have heq : (fun y => (jacMat G y).adjugate j i) =
            fun y => ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin m) => σ j = i),
              (Equiv.Perm.sign σ : ℝ) * ∏ k ∈ Finset.univ.erase j, pderiv (fun z => G z (σ k)) k y := by
          ext y; exact adjugate_entry_perm (jacMat G y) j i
        rw [heq]
        exact ContDiff.sum fun σ _ => contDiff_const.mul
          (contDiff_finset_prod fun k _ => contDiff_pderiv (n := 1)
            (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) (σ k)).contDiff.comp hG_cd).of_le (by simp)) k)
      have hWi_cd : ContDiff ℝ 1 (fun y => W (G y) i) :=
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) i).contDiff.comp hW_cd1).comp
          (hG_cd.of_le (by simp))
      exact hadj_cd.mul hWi_cd
    exact hU_cd1.continuous_fderiv (by simp)
  -- Apply `integral_div_eq_zero_of_vanish_boundary` on `[-R, R]^{n+1}` with `R = 2 * (n + 1) + 2`
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  let R : ℝ := 2 * ((n + 1 : ℕ) : ℝ) + 2
  have hR_pos : 0 < R := by positivity
  have hR_ge2 : (2 : ℝ) ≤ R := by dsimp only [R]; linarith [Nat.cast_nonneg (α := ℝ) (n + 1)]
  have hintR : ∫ x in Set.Icc (fun _ : Fin (n + 1) => -R) (fun _ : Fin (n + 1) => R),
      φ (G x) * (jacMat G x).det = 0 := by
    have heq_div : ∀ x, φ (G x) * (jacMat G x).det =
        ∑ j : Fin (n + 1), fderiv ℝ U x (Pi.single j 1) j := by
      intro x
      rw [← hU_div x]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hj : HasFDerivAt (fun y => U y j)
          ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) => ℝ) j).comp (fderiv ℝ U x)) x :=
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) => ℝ) j).hasFDerivAt.comp
          x (hU_diff x).hasFDerivAt
      rw [pderiv_eq_of_hasFDerivAt hj]; rfl
    simp_rw [heq_div]
    refine integral_div_eq_zero_of_vanish_boundary hR_pos
      (fun x => (hU_diff x).hasFDerivAt) hU'_cont fun i y _ => ?_
    have hvan : ∀ val : ℝ, |val| = R → U (Fin.insertNth (α := fun _ => ℝ) i val y) i = 0 := by
      intro val hval
      set x := Fin.insertNth (α := fun _ => ℝ) i val y
      have hsqx : R ^ 2 ≤ sqNorm x := by
        have h1 : (x i) ^ 2 ≤ sqNorm x := Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
        have hxi : x i = val := Fin.insertNth_apply_same (α := fun _ => ℝ) i val y
        rw [hxi, ← sq_abs, hval] at h1; exact h1
      have hsqG : R ^ 2 ≤ sqNorm (G x) := by
        have := sqNorm_radExt_eq_of_ge hgS (x := x) (by nlinarith)
        linarith
      have hex : ∃ r : Fin (n + 1), 7 / 8 < |G x r| := by
        by_contra hall
        push Not at hall
        have hle_sum : sqNorm (G x) ≤ ((n + 1 : ℕ) : ℝ) * (7 / 8 : ℝ) ^ 2 := by
          calc sqNorm (G x) = ∑ r : Fin (n + 1), (G x r) ^ 2 := rfl
            _ ≤ ∑ _r : Fin (n + 1), (7 / 8 : ℝ) ^ 2 := Finset.sum_le_sum fun r _ => by
                nlinarith [hall r, sq_abs (G x r), abs_nonneg (G x r)]
            _ = ((n + 1 : ℕ) : ℝ) * (7 / 8 : ℝ) ^ 2 := by
                rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        have hn1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (Nat.succ_pos n)
        dsimp only [R] at hsqG
        nlinarith
      have hW0 : W (G x) = 0 := hW_supp (G x) hex
      dsimp only [U]
      refine Finset.sum_eq_zero fun r _ => ?_
      rw [hW0]; simp
    exact ⟨hvan R (abs_of_pos hR_pos), hvan (-R) (by rw [abs_neg, abs_of_pos hR_pos])⟩
  -- Shrink the integral from `[-R, R]^{n+1}` back to `[-2, 2]^{n+1}` (integrand vanishes when `∃ i, |x i| ≥ 1`)
  have hvan_out : ∀ x : Fin (n + 1) → ℝ, (∃ i, 1 ≤ |x i|) → φ (G x) * (jacMat G x).det = 0 := by
    rintro x ⟨i, hi⟩
    have hsqx : 1 ≤ sqNorm x := by
      have h1 : (x i) ^ 2 ≤ sqNorm x := Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
      nlinarith [sq_abs (x i)]
    have hsqG : 1 ≤ sqNorm (G x) := by
      rw [sqNorm_radExt_eq_of_ge hgS (by linarith)]; exact hsqx
    have hsqFG : 1 ≤ sqNorm (F (G x)) := by
      rw [sqNorm_radExt_eq_of_ge hfS (by linarith)]; exact hsqG
    have hb1 : annulusBump (n + 1) (G x) = 0 := by
      by_contra hne; linarith [(annulusBump_support hm hne).2.1]
    have hb2 : annulusBump (n + 1) (F (G x)) = 0 := by
      by_contra hne; linarith [(annulusBump_support hm hne).2.1]
    simp [φ, hb1, hb2]
  have hint0 : ∫ x in Set.Icc (fun _ : Fin (n + 1) => (-2 : ℝ)) (fun _ : Fin (n + 1) => 2),
      φ (G x) * (jacMat G x).det = 0 := by
    have h1 : ∫ x in Set.Icc (fun _ : Fin (n + 1) => (-2 : ℝ)) (fun _ : Fin (n + 1) => 2),
        φ (G x) * (jacMat G x).det =
        ∫ x in Set.Icc (fun _ : Fin (n + 1) => -R) (fun _ : Fin (n + 1) => R),
          φ (G x) * (jacMat G x).det := by
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero,
        setIntegral_eq_integral_of_forall_compl_eq_zero]
      · intro x hx
        rw [Set.mem_Icc, not_and_or] at hx
        rcases hx with h | h
        · simp only [Pi.le_def, not_forall, not_le] at h; obtain ⟨i, hi⟩ := h
          exact hvan_out x ⟨i, by rw [abs_of_neg (by linarith)]; linarith⟩
        · simp only [Pi.le_def, not_forall, not_le] at h; obtain ⟨i, hi⟩ := h
          exact hvan_out x ⟨i, by rw [abs_of_pos (by linarith)]; linarith⟩
      · intro x hx
        rw [Set.mem_Icc, not_and_or] at hx
        rcases hx with h | h
        · simp only [Pi.le_def, not_forall, not_le] at h; obtain ⟨i, hi⟩ := h
          exact hvan_out x ⟨i, by rw [abs_of_neg (by linarith)]; linarith⟩
        · simp only [Pi.le_def, not_forall, not_le] at h; obtain ⟨i, hi⟩ := h
          exact hvan_out x ⟨i, by rw [abs_of_pos (by linarith)]; linarith⟩
    rw [h1, hintR]
  -- Compare `annulusBump (F (G x)) * det(DF (G x)) * det(DG x)` with `annulusBump (radExt (f ∘ g) x) * det(D(radExt (f ∘ g)) x)`!
  have hchain : ∀ x : Fin (n + 1) → ℝ,
      annulusBump (n + 1) (F (G x)) * (jacMat F (G x)).det * (jacMat G x).det =
        annulusBump (n + 1) (radExt (f ∘ g) x) * (jacMat (radExt (f ∘ g)) x).det := by
    intro x
    by_cases hx : 1 / 4 < sqNorm x
    · have hopen : IsOpen {y : Fin (n + 1) → ℝ | (1 / 4 : ℝ) < sqNorm y} :=
        isOpen_lt continuous_const contDiff_sqNorm.continuous
      have hev : (F ∘ G) =ᶠ[𝓝 x] radExt (f ∘ g) := by
        filter_upwards [hopen.mem_nhds hx] with y hy
        exact radExt_comp_eq_of_ge hgS (le_of_lt hy)
      have hJ : jacMat (F ∘ G) x = jacMat (radExt (f ∘ g)) x := by
        ext i j
        have hev_i : (fun y => (F ∘ G) y i) =ᶠ[𝓝 x] (fun y => radExt (f ∘ g) y i) :=
          hev.mono fun y hy => congrFun hy i
        simp only [jacMat, pderiv, hev_i.fderiv_eq]
      dsimp only [F, G]
      rw [radExt_comp_eq_of_ge hgS (le_of_lt hx), mul_assoc, ← Matrix.det_mul,
        ← jacMat_comp (hF_cd.differentiable (by simp) (G x)) (hG_cd.differentiable (by simp) x), hJ]
    · have hle : sqNorm x ≤ 1 / 4 := not_lt.mp hx
      have h1 : annulusBump (n + 1) (F (G x)) = 0 := by
        by_contra hne
        have hlt := (annulusBump_support hm hne).1
        have hsq1 := sqNorm_radExt_le hfS (G x)
        have hsq2 := sqNorm_radExt_le hgS x
        linarith
      have h2 : annulusBump (n + 1) (radExt (f ∘ g) x) = 0 := by
        by_contra hne
        have hlt := (annulusBump_support hm hne).1
        have hsq := sqNorm_radExt_le (f := f ∘ g) (fun u hu => hfS _ (hgS u hu)) x
        linarith
      rw [h1, h2, zero_mul, zero_mul, zero_mul]
  -- Expand `φ (G x) * det(DG x)` and conclude!
  have hdetG_cont : Continuous (fun x : Fin (n + 1) → ℝ => (jacMat G x).det) := by
    have heq : (fun y => (jacMat G y).det) =
        fun y => ∑ σ : Equiv.Perm (Fin (n + 1)), (Equiv.Perm.sign σ : ℝ) *
          ∏ k : Fin (n + 1), pderiv (fun z => G z (σ k)) k y := by
      ext y; rw [Matrix.det_apply']; simp [jacMat]
    rw [heq]
    exact continuous_finsetSum _ fun σ _ => continuous_const.mul
      (continuous_finsetProd _ fun k _ => (contDiff_pderiv (n := 1)
        (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) => ℝ) (σ k)).contDiff.comp hG_cd).of_le (by simp)) k).continuous)
  have hterm1_cont : Continuous (fun x : Fin (n + 1) → ℝ =>
      annulusBump (n + 1) (radExt (f ∘ g) x) * (jacMat (radExt (f ∘ g)) x).det) := by
    have hFG_cd : ContDiff ℝ ∞ (radExt (f ∘ g)) := contDiff_radExt (hf.comp hg)
    have hdetFG_cont : Continuous (fun x : Fin (n + 1) → ℝ => (jacMat (radExt (f ∘ g)) x).det) := by
      have heq : (fun y => (jacMat (radExt (f ∘ g)) y).det) =
          fun y => ∑ σ : Equiv.Perm (Fin (n + 1)), (Equiv.Perm.sign σ : ℝ) *
            ∏ k : Fin (n + 1), pderiv (fun z => radExt (f ∘ g) z (σ k)) k y := by
        ext y; rw [Matrix.det_apply']; simp [jacMat]
      rw [heq]
      exact continuous_finsetSum _ fun σ _ => continuous_const.mul
        (continuous_finsetProd _ fun k _ => (contDiff_pderiv (n := 1)
          (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) => ℝ) (σ k)).contDiff.comp hFG_cd).of_le (by simp)) k).continuous)
    exact ((contDiff_annulusBump (n + 1)).continuous.comp hFG_cd.continuous).mul hdetFG_cont
  have hterm2_cont : Continuous (fun x : Fin (n + 1) → ℝ =>
      smoothDeg f * (annulusBump (n + 1) (G x) * (jacMat G x).det)) :=
    continuous_const.mul (((contDiff_annulusBump (n + 1)).continuous.comp hG_cd.continuous).mul hdetG_cont)
  have hsplit_fn : (fun x : Fin (n + 1) → ℝ => φ (G x) * (jacMat G x).det) =
      fun x => annulusBump (n + 1) (radExt (f ∘ g) x) * (jacMat (radExt (f ∘ g)) x).det -
        smoothDeg f * (annulusBump (n + 1) (G x) * (jacMat G x).det) := by
    ext x
    dsimp only [φ]
    rw [sub_mul, hchain x]
    ring
  rw [hsplit_fn, integral_sub hterm1_cont.continuousOn.integrableOn_Icc
    hterm2_cont.continuousOn.integrableOn_Icc, integral_const_mul] at hint0
  have h1 : ∫ x in Set.Icc (fun _ : Fin (n + 1) => (-2 : ℝ)) (fun _ : Fin (n + 1) => 2),
      annulusBump (n + 1) (radExt (f ∘ g) x) * (jacMat (radExt (f ∘ g)) x).det =
      smoothDeg (f ∘ g) := rfl
  have h2 : ∫ x in Set.Icc (fun _ : Fin (n + 1) => (-2 : ℝ)) (fun _ : Fin (n + 1) => 2),
      annulusBump (n + 1) (G x) * (jacMat G x).det = smoothDeg g := rfl
  rw [h1, h2] at hint0
  linarith

/-! ### 5. Smooth Approximation (Stone-Weierstrass) and Continuous Degree `sphereDeg` -/

/-- Coordinate embedding `sphereS d → (Fin (d + 1) → ℝ)`. -/
private def sphereToPi (d : ℕ) (u : sphereS d) : Fin (d + 1) → ℝ := fun i => u.1 i

private lemma continuous_sphereToPi (d : ℕ) : Continuous (sphereToPi d) :=
  continuous_pi fun i => (EuclideanSpace.proj i).continuous.comp continuous_subtype_val

private lemma sqNorm_sphereToPi (d : ℕ) (u : sphereS d) : sqNorm (sphereToPi d u) = 1 := by
  have hu : ‖u.1‖ = 1 := by
    have h2 := u.2; simp only [sphereS, Metric.mem_sphere, dist_zero_right] at h2; exact h2
  rw [show sqNorm (sphereToPi d u) = ‖u.1‖ ^ 2 from sqNorm_euclid u.1, hu, one_pow]

private def piToSphere (d : ℕ) (x : Fin (d + 1) → ℝ) (hx : sqNorm x = 1) : sphereS d :=
  ⟨WithLp.toLp 2 x, by
    have hsq : ‖WithLp.toLp 2 x‖ ^ 2 = 1 := by
      rw [← sqNorm_euclid]; exact hx
    have hn : ‖WithLp.toLp 2 x‖ = 1 := by
      have := congrArg Real.sqrt hsq
      simpa [Real.sqrt_sq (norm_nonneg _)] using this
    simp [sphereS, hn]⟩

private lemma piToSphere_sphereToPi (d : ℕ) (u : sphereS d) :
    piToSphere d (sphereToPi d u) (sqNorm_sphereToPi d u) = u := by
  apply Subtype.ext; ext i; rfl

private lemma sphereToPi_piToSphere (d : ℕ) (x : Fin (d + 1) → ℝ) (hx : sqNorm x = 1) :
    sphereToPi d (piToSphere d x hx) = x := rfl

/-- General Stone-Weierstrass smooth approximation on any compact space embedded into `Fin k → ℝ`. -/
private lemma exists_smooth_approx_real {X : Type*} [TopologicalSpace X] [CompactSpace X]
    {k : ℕ} (emb : X → Fin k → ℝ) (hemb_cont : Continuous emb) (hemb_inj : Function.Injective emb)
    (f : C(X, ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ G : (Fin k → ℝ) → ℝ, ContDiff ℝ ∞ G ∧ ∀ x : X, |G (emb x) - f x| < ε := by
  let A : Subalgebra ℝ C(X, ℝ) := {
    carrier := {g : C(X, ℝ) | ∃ G : (Fin k → ℝ) → ℝ, ContDiff ℝ ∞ G ∧ ∀ x, g x = G (emb x)}
    mul_mem' := by
      rintro _ _ ⟨G₁, hG₁, hg₁⟩ ⟨G₂, hG₂, hg₂⟩
      exact ⟨fun y => G₁ y * G₂ y, hG₁.mul hG₂, fun x => by simp [hg₁ x, hg₂ x]⟩
    one_mem' := ⟨fun _ => 1, contDiff_const, fun _ => rfl⟩
    add_mem' := by
      rintro _ _ ⟨G₁, hG₁, hg₁⟩ ⟨G₂, hG₂, hg₂⟩
      exact ⟨fun y => G₁ y + G₂ y, hG₁.add hG₂, fun x => by simp [hg₁ x, hg₂ x]⟩
    zero_mem' := ⟨fun _ => 0, contDiff_const, fun _ => rfl⟩
    algebraMap_mem' := fun r => ⟨fun _ => r, contDiff_const, fun _ => rfl⟩
  }
  have hsep : A.SeparatesPoints := by
    intro x₁ x₂ hne
    have hene : emb x₁ ≠ emb x₂ := fun h => hne (hemb_inj h)
    have hex : ∃ i : Fin k, emb x₁ i ≠ emb x₂ i := by
      by_contra hall; push Not at hall; exact hene (funext hall)
    obtain ⟨i, hi⟩ := hex
    refine ⟨fun x => emb x i, ⟨⟨fun x => emb x i, (continuous_apply i).comp hemb_cont⟩,
      ⟨fun y => y i, (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin k => ℝ) i).contDiff,
        fun _ => rfl⟩, rfl⟩, hi⟩
  obtain ⟨⟨g, ⟨G, hG, hg⟩⟩, hdist⟩ :=
    ContinuousMap.exists_mem_subalgebra_near_continuous_of_separatesPoints A hsep f f.continuous ε hε
  refine ⟨G, hG, fun x => ?_⟩
  have h1 := hdist x
  rw [Real.norm_eq_abs, hg x] at h1
  exact h1

/-- Smooth approximation of a continuous map `f : sphereS d → sphereS n` by a `C^∞` map
`G : ℝ^{d+1} → ℝ^{n+1}` keeping `S^d` in `S^n` and close to `f` in `L^2`. -/
private lemma exists_smooth_sphere_approx {d n : ℕ} (f : C(sphereS d, sphereS n))
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1 / 2) :
    ∃ G : (Fin (d + 1) → ℝ) → (Fin (n + 1) → ℝ),
      ContDiff ℝ ∞ G ∧
      (∀ u, sqNorm u = 1 → sqNorm (G u) = 1) ∧
      (∀ u : sphereS d, sqNorm (G (sphereToPi d u) - sphereToPi n (f u)) < ε ^ 2) := by
  -- Approximate each coordinate within `δ := ε / (4 * √(n + 1))`
  have : CompactSpace (sphereS d) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1)
  let δ : ℝ := ε / (4 * Real.sqrt ((n + 1 : ℕ) : ℝ))
  have hδ_pos : 0 < δ := by positivity
  have hemb_inj : Function.Injective (sphereToPi d) := by
    intro u₁ u₂ h
    apply Subtype.ext; ext i; exact congrFun h i
  have hcoord : ∀ j : Fin (n + 1),
      ∃ P : (Fin (d + 1) → ℝ) → ℝ, ContDiff ℝ ∞ P ∧
        ∀ u : sphereS d, |P (sphereToPi d u) - sphereToPi n (f u) j| < δ := fun j =>
    exists_smooth_approx_real (sphereToPi d) (continuous_sphereToPi d) hemb_inj
      ⟨fun u => sphereToPi n (f u) j, ((continuous_apply j).comp (continuous_sphereToPi n)).comp f.continuous⟩
      hδ_pos
  choose P hP_cd hP_approx using hcoord
  let Pvec : (Fin (d + 1) → ℝ) → (Fin (n + 1) → ℝ) := fun x j => P j x
  have hPvec_cd : ContDiff ℝ ∞ Pvec := contDiff_pi.mpr hP_cd
  -- On `S^d`, `sqNorm (Pvec u - f u) < (ε/4)^2 ≤ 1/64`, so `sqNorm (Pvec u) ≥ (7/8)^2 > 1/2`!
  have hP_err : ∀ u : sphereS d, sqNorm (Pvec (sphereToPi d u) - sphereToPi n (f u)) < (ε / 4) ^ 2 := by
    intro u
    calc sqNorm (Pvec (sphereToPi d u) - sphereToPi n (f u))
        = ∑ j : Fin (n + 1), (P j (sphereToPi d u) - sphereToPi n (f u) j) ^ 2 := rfl
      _ < ∑ _j : Fin (n + 1), δ ^ 2 := by
          refine Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun j _ => ?_
          have hj := hP_approx j u
          nlinarith [sq_abs (P j (sphereToPi d u) - sphereToPi n (f u) j), abs_nonneg (P j (sphereToPi d u) - sphereToPi n (f u) j)]
      _ = ((n + 1 : ℕ) : ℝ) * δ ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ = (ε / 4) ^ 2 := by
          dsimp only [δ]
          have hn_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
          rw [div_pow, mul_pow, Real.sq_sqrt (le_of_lt hn_pos)]
          field_simp
  have hP_norm_ge : ∀ u : Fin (d + 1) → ℝ, sqNorm u = 1 → (1 / 2 : ℝ) < sqNorm (Pvec u) := by
    intro u hu
    let us : sphereS d := piToSphere d u hu
    have herr := hP_err us
    have hdiff : Real.sqrt (sqNorm (Pvec u - sphereToPi n (f us))) < ε / 4 := by
      rw [Real.sqrt_lt' (by linarith)]
      have hsu : sphereToPi d us = u := sphereToPi_piToSphere d u hu
      rwa [hsu] at herr
    -- Triangle inequality in `EuclideanSpace`
    let vP : EuclideanSpace ℝ (Fin (n + 1)) := WithLp.toLp 2 (Pvec u)
    let vf : EuclideanSpace ℝ (Fin (n + 1)) := (f us).1
    have hnf : ‖vf‖ = 1 := by
      have h2 := (f us).2; simp only [sphereS, Metric.mem_sphere, dist_zero_right] at h2; exact h2
    have hndiff : ‖vP - vf‖ < ε / 4 := by
      have : ‖vP - vf‖ ^ 2 = sqNorm (Pvec u - sphereToPi n (f us)) := (sqNorm_euclid (vP - vf)).symm
      rw [← Real.sqrt_sq (norm_nonneg _), this]; exact hdiff
    have hnP : 1 - ε / 4 < ‖vP‖ := by
      have htri : ‖vf‖ ≤ ‖vP‖ + ‖vf - vP‖ := norm_le_norm_add_norm_sub' vf vP
      rw [norm_sub_rev] at htri
      linarith
    have hsqP : sqNorm (Pvec u) = ‖vP‖ ^ 2 := sqNorm_euclid vP
    rw [hsqP]
    nlinarith
  -- Smoothly normalize `Pvec` using `√(sqNorm (Pvec x) + bump(sqNorm (Pvec x)))`!
  let bSafe : ContDiffBump (0 : ℝ) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  let denom : (Fin (d + 1) → ℝ) → ℝ := fun x => Real.sqrt (sqNorm (Pvec x) + bSafe (sqNorm (Pvec x)))
  have hdenom_pos : ∀ x, 0 < sqNorm (Pvec x) + bSafe (sqNorm (Pvec x)) := by
    intro x
    by_cases h : sqNorm (Pvec x) < 1 / 4
    · have hmem : sqNorm (Pvec x) ∈ Metric.closedBall (0 : ℝ) bSafe.rIn := by
        rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_of_nonneg (sqNorm_nonneg _)]
        exact le_of_lt h
      rw [bSafe.one_of_mem_closedBall hmem]
      linarith [sqNorm_nonneg (Pvec x)]
    · linarith [bSafe.nonneg (x := sqNorm (Pvec x))]
  have hdenom_cd : ContDiff ℝ ∞ denom := by
    rw [contDiff_iff_contDiffAt]
    intro x
    have hsq_cd : ContDiffAt ℝ ∞ (fun y => sqNorm (Pvec y)) x :=
      contDiff_sqNorm.contDiffAt.comp x hPvec_cd.contDiffAt
    exact (hsq_cd.add (bSafe.contDiff.contDiffAt.comp x hsq_cd)).sqrt (ne_of_gt (hdenom_pos x))
  let G : (Fin (d + 1) → ℝ) → (Fin (n + 1) → ℝ) := fun x => (denom x)⁻¹ • Pvec x
  have hG_cd : ContDiff ℝ ∞ G := by
    rw [contDiff_iff_contDiffAt]
    intro x
    exact (hdenom_cd.contDiffAt.inv (ne_of_gt (Real.sqrt_pos.mpr (hdenom_pos x)))).smul hPvec_cd.contDiffAt
  have hdenom_sphere : ∀ u, sqNorm u = 1 → denom u = Real.sqrt (sqNorm (Pvec u)) := by
    intro u hu
    have hgt := hP_norm_ge u hu
    have hnotmem : sqNorm (Pvec u) ∉ Function.support bSafe := by
      rw [bSafe.support_eq, Metric.mem_ball, dist_zero_right, Real.norm_eq_abs,
        abs_of_nonneg (sqNorm_nonneg _)]
      change ¬ sqNorm (Pvec u) < 1 / 2
      linarith
    simp [denom, Function.notMem_support.mp hnotmem]
  have hGS : ∀ u, sqNorm u = 1 → sqNorm (G u) = 1 := by
    intro u hu
    have hgt := hP_norm_ge u hu
    rw [show G u = (Real.sqrt (sqNorm (Pvec u)))⁻¹ • Pvec u by simp [G, hdenom_sphere u hu],
      sqNorm_smul, inv_pow, Real.sq_sqrt (by linarith), inv_mul_cancel₀ (by linarith)]
  refine ⟨G, hG_cd, hGS, fun u => ?_⟩
  -- Bound `‖G u - f u‖ ≤ ‖G u - Pvec u‖ + ‖Pvec u - f u‖ = |1 - ‖Pvec u‖| + ‖Pvec u - f u‖ ≤ 2 * ‖Pvec u - f u‖ < ε/2 < ε`
  let vP : EuclideanSpace ℝ (Fin (n + 1)) := WithLp.toLp 2 (Pvec (sphereToPi d u))
  let vG : EuclideanSpace ℝ (Fin (n + 1)) := WithLp.toLp 2 (G (sphereToPi d u))
  let vf : EuclideanSpace ℝ (Fin (n + 1)) := (f u).1
  have hnf : ‖vf‖ = 1 := by
    have h2 := (f u).2; simp only [sphereS, Metric.mem_sphere, dist_zero_right] at h2; exact h2
  have hndiff : ‖vP - vf‖ < ε / 4 := by
    have h1 : ‖vP - vf‖ ^ 2 = sqNorm (Pvec (sphereToPi d u) - sphereToPi n (f u)) := (sqNorm_euclid (vP - vf)).symm
    have h2 := hP_err u
    nlinarith [norm_nonneg (vP - vf)]
  have hnP_pos : 0 < ‖vP‖ := by
    have hgt := hP_norm_ge (sphereToPi d u) (sqNorm_sphereToPi d u)
    have hsq : ‖vP‖ ^ 2 = sqNorm (Pvec (sphereToPi d u)) := (sqNorm_euclid vP).symm
    nlinarith [norm_nonneg vP]
  have hvG_eq : vG = (‖vP‖)⁻¹ • vP := by
    ext j
    have hden : denom (sphereToPi d u) = ‖vP‖ := by
      rw [hdenom_sphere _ (sqNorm_sphereToPi d u), sqNorm_euclid vP, Real.sqrt_sq (norm_nonneg _)]
    change (denom (sphereToPi d u))⁻¹ * Pvec (sphereToPi d u) j = ‖vP‖⁻¹ * Pvec (sphereToPi d u) j
    rw [hden]
  have hGP : ‖vG - vP‖ ≤ ‖vP - vf‖ := by
    have hsub : vG - vP = (‖vP‖⁻¹ - 1) • vP := by rw [hvG_eq, sub_smul, one_smul]
    rw [hsub, norm_smul, Real.norm_eq_abs]
    have hmul : |‖vP‖⁻¹ - 1| * ‖vP‖ = |1 - ‖vP‖| := by
      conv_lhs => arg 2; rw [← abs_of_pos hnP_pos]
      rw [← abs_mul, sub_mul, inv_mul_cancel₀ (ne_of_gt hnP_pos), one_mul]
    rw [hmul, ← hnf, abs_sub_comm]
    exact abs_norm_sub_norm_le vP vf
  have hGf : ‖vG - vf‖ < ε := by
    calc ‖vG - vf‖ = ‖(vG - vP) + (vP - vf)‖ := by abel_nf
      _ ≤ ‖vG - vP‖ + ‖vP - vf‖ := norm_add_le _ _
      _ ≤ ‖vP - vf‖ + ‖vP - vf‖ := by linarith
      _ < ε := by linarith
  have hsq_eq : sqNorm (G (sphereToPi d u) - sphereToPi n (f u)) = ‖vG - vf‖ ^ 2 :=
    sqNorm_euclid (vG - vf)
  rw [hsq_eq]
  nlinarith [norm_nonneg (vG - vf)]

/-- Smooth straight-line homotopy between two smooth sphere maps within `L^2` distance `< 2`. -/
private lemma smoothDeg_eq_of_close {d : ℕ}
    {f g : (Fin (d + 1) → ℝ) → (Fin (d + 1) → ℝ)}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hfS : ∀ u, sqNorm u = 1 → sqNorm (f u) = 1)
    (hgS : ∀ u, sqNorm u = 1 → sqNorm (g u) = 1)
    (hclose : ∀ u, sqNorm u = 1 → sqNorm (f u - g u) < 2) :
    smoothDeg f = smoothDeg g := by
  -- For `t ∈ [-1/4, 5/4]` and `u ∈ S^d`, `w(t, u) = (1 - t) • f u + t • g u` satisfies
  -- `sqNorm (w(t, u)) = 1 - t*(1-t)*sqNorm(f u - g u) ≥ 1 - (1/4)*2 = 1/2` (for `t ∈ [0,1]`),
  -- and even on `t ∈ [-1/4, 5/4]`, wait: we only evaluate `H(t, u)` for `t ∈ [0, 1]`!
  -- Clamp `t` smoothly with `bSafe` in the denominator so `H` is `C^∞` everywhere on `ℝ × ℝ^{d+1}`!
  let w : ℝ × (Fin (d + 1) → ℝ) → (Fin (d + 1) → ℝ) := fun p =>
    (1 - p.1) • f p.2 + p.1 • g p.2
  have hw_cd : ContDiff ℝ ∞ w :=
    ((contDiff_const.sub contDiff_fst).smul (hf.comp contDiff_snd)).add
      (contDiff_fst.smul (hg.comp contDiff_snd))
  -- Wait: `H` needs `sqNorm (H (t, u)) = 1` for ALL `t : ℝ` and `u ∈ S^d` (actually only `t ∈ [0, 1]` in `smoothDeg_homotopy`?
  -- Check `smoothDeg_homotopy`: `hHS` quantified over all `t : ℝ`, so let's replace `t` by a smooth clamp `τ(t) ∈ [0, 1]`!)
  -- Even simpler: `τ(t) = (1 - bClamp(t))` is `0` at `t = 0`, `1` at `t = 1`, `∈ [0, 1]` for ALL `t : ℝ`!
  -- Better: `b0 : ContDiffBump (0 : ℝ)` with `rIn = 1/4, rOut = 3/4` has `b0 0 = 1`, `b0 1 = 0`, `0 ≤ b0 t ≤ 1` for ALL `t : ℝ`!
  -- So `τ(t) := 1 - b0 t` has `τ 0 = 0`, `τ 1 = 1`, `0 ≤ τ t ≤ 1` for ALL `t : ℝ`, and `ContDiff ℝ ∞ τ`!!
  let b0 : ContDiffBump (0 : ℝ) := ⟨1 / 4, 3 / 4, by norm_num, by norm_num⟩
  let τ : ℝ → ℝ := fun t => 1 - b0 t
  have hτ_cd : ContDiff ℝ ∞ τ := contDiff_const.sub b0.contDiff
  have hτ0 : τ 0 = 0 := by
    have hm : (0 : ℝ) ∈ Metric.closedBall (0 : ℝ) b0.rIn := by simp [b0]
    simp [τ, b0.one_of_mem_closedBall hm]
  have hτ1 : τ 1 = 1 := by
    have hnm : (1 : ℝ) ∉ Function.support b0 := by
      rw [b0.support_eq, Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_one]
      change ¬ (1 : ℝ) < 3 / 4; norm_num
    simp [τ, Function.notMem_support.mp hnm]
  have hτ_Icc : ∀ t : ℝ, 0 ≤ τ t ∧ τ t ≤ 1 := fun t =>
    ⟨by linarith [b0.le_one (x := t)], by linarith [b0.nonneg (x := t)]⟩
  let wτ : ℝ × (Fin (d + 1) → ℝ) → (Fin (d + 1) → ℝ) := fun p =>
    (1 - τ p.1) • f p.2 + τ p.1 • g p.2
  have hwτ_cd : ContDiff ℝ ∞ wτ :=
    ((contDiff_const.sub (hτ_cd.comp contDiff_fst)).smul (hf.comp contDiff_snd)).add
      ((hτ_cd.comp contDiff_fst).smul (hg.comp contDiff_snd))
  have hwτ_norm : ∀ t u, sqNorm u = 1 → (1 / 2 : ℝ) < sqNorm (wτ (t, u)) := by
    intro t u hu
    have hcalc : sqNorm (wτ (t, u)) =
        (1 - τ t) * sqNorm (f u) + τ t * sqNorm (g u) - τ t * (1 - τ t) * sqNorm (f u - g u) := by
      simp only [sqNorm, wτ, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
        Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [hcalc, hfS u hu, hgS u hu]
    have hI := hτ_Icc t
    have hprod : τ t * (1 - τ t) ≤ 1 / 4 := by nlinarith [sq_nonneg (τ t - 1 / 2)]
    have hcl := hclose u hu
    have hnn := sqNorm_nonneg (f u - g u)
    nlinarith
  let bSafe : ContDiffBump (0 : ℝ) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  let denom : ℝ × (Fin (d + 1) → ℝ) → ℝ := fun p =>
    Real.sqrt (sqNorm (wτ p) + bSafe (sqNorm (wτ p)))
  have hdenom_pos : ∀ p, 0 < sqNorm (wτ p) + bSafe (sqNorm (wτ p)) := by
    intro p
    by_cases h : sqNorm (wτ p) < 1 / 4
    · have hmem : sqNorm (wτ p) ∈ Metric.closedBall (0 : ℝ) bSafe.rIn := by
        rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_of_nonneg (sqNorm_nonneg _)]
        exact le_of_lt h
      rw [bSafe.one_of_mem_closedBall hmem]; linarith [sqNorm_nonneg (wτ p)]
    · linarith [bSafe.nonneg (x := sqNorm (wτ p))]
  have hdenom_cd : ContDiff ℝ ∞ denom := by
    rw [contDiff_iff_contDiffAt]
    intro p
    have hsq_cd : ContDiffAt ℝ ∞ (fun q => sqNorm (wτ q)) p :=
      contDiff_sqNorm.contDiffAt.comp p hwτ_cd.contDiffAt
    exact (hsq_cd.add (bSafe.contDiff.contDiffAt.comp p hsq_cd)).sqrt (ne_of_gt (hdenom_pos p))
  let H : ℝ × (Fin (d + 1) → ℝ) → (Fin (d + 1) → ℝ) := fun p => (denom p)⁻¹ • wτ p
  have hH_cd : ContDiff ℝ ∞ H := by
    rw [contDiff_iff_contDiffAt]
    intro p
    exact (hdenom_cd.contDiffAt.inv (ne_of_gt (Real.sqrt_pos.mpr (hdenom_pos p)))).smul hwτ_cd.contDiffAt
  have hdenom_sphere : ∀ t u, sqNorm u = 1 → denom (t, u) = Real.sqrt (sqNorm (wτ (t, u))) := by
    intro t u hu
    have hgt := hwτ_norm t u hu
    have hnm : sqNorm (wτ (t, u)) ∉ Function.support bSafe := by
      rw [bSafe.support_eq, Metric.mem_ball, dist_zero_right, Real.norm_eq_abs,
        abs_of_nonneg (sqNorm_nonneg _)]
      change ¬ sqNorm (wτ (t, u)) < 1 / 2; linarith
    simp [denom, Function.notMem_support.mp hnm]
  refine smoothDeg_homotopy (Nat.succ_pos d) hH_cd ?_ ?_ ?_
  · intro t u hu
    have hgt := hwτ_norm t u hu
    rw [show H (t, u) = (Real.sqrt (sqNorm (wτ (t, u))))⁻¹ • wτ (t, u) by simp [H, hdenom_sphere t u hu],
      sqNorm_smul, inv_pow, Real.sq_sqrt (by linarith), inv_mul_cancel₀ (by linarith)]
  · intro u hu
    have h0 : wτ (0, u) = f u := by simp [wτ, hτ0]
    rw [show H (0, u) = (Real.sqrt (sqNorm (wτ (0, u))))⁻¹ • wτ (0, u) by simp [H, hdenom_sphere 0 u hu],
      h0, hfS u hu, Real.sqrt_one, inv_one, one_smul]
  · intro u hu
    have h1 : wτ (1, u) = g u := by simp [wτ, hτ1]
    rw [show H (1, u) = (Real.sqrt (sqNorm (wτ (1, u))))⁻¹ • wτ (1, u) by simp [H, hdenom_sphere 1 u hu],
      h1, hgS u hu, Real.sqrt_one, inv_one, one_smul]

/-- Analytic Brouwer degree `sphereDeg : C(sphereS d, sphereS d) → ℝ`. -/
private noncomputable def sphereDeg {d : ℕ} (f : C(sphereS d, sphereS d)) : ℝ :=
  smoothDeg (exists_smooth_sphere_approx f (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num)).choose

private lemma sphereDeg_eq_smoothDeg {d : ℕ} (f : C(sphereS d, sphereS d))
    {G : (Fin (d + 1) → ℝ) → (Fin (d + 1) → ℝ)}
    (hG : ContDiff ℝ ∞ G) (hGS : ∀ u, sqNorm u = 1 → sqNorm (G u) = 1)
    (happrox : ∀ u : sphereS d, sqNorm (G (sphereToPi d u) - sphereToPi d (f u)) < (1 / 2) ^ 2) :
    sphereDeg f = smoothDeg G := by
  let G₀ := (exists_smooth_sphere_approx f (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num)).choose
  have hspec := (exists_smooth_sphere_approx f (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num)).choose_spec
  refine smoothDeg_eq_of_close hspec.1 hG hspec.2.1 hGS fun u hu => ?_
  let us : sphereS d := piToSphere d u hu
  have h1 := hspec.2.2 us
  have h2 := happrox us
  have hrew : G₀ u - G u = (G₀ (sphereToPi d us) - sphereToPi d (f us)) -
      (G (sphereToPi d us) - sphereToPi d (f us)) := by
    have hsu : sphereToPi d us = u := sphereToPi_piToSphere d u hu
    rw [hsu]; abel
  rw [hrew]
  -- `sqNorm (a - b) ≤ 2 * (sqNorm a + sqNorm b)`
  have hcs : sqNorm ((G₀ (sphereToPi d us) - sphereToPi d (f us)) -
      (G (sphereToPi d us) - sphereToPi d (f us))) ≤
      2 * sqNorm (G₀ (sphereToPi d us) - sphereToPi d (f us)) +
      2 * sqNorm (G (sphereToPi d us) - sphereToPi d (f us)) := by
    simp only [sqNorm, Pi.sub_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => by nlinarith [sq_nonneg ((G₀ (sphereToPi d us) i - sphereToPi d (f us) i) + (G (sphereToPi d us) i - sphereToPi d (f us) i))]
  linarith

private lemma sphereDeg_id (d : ℕ) : sphereDeg (ContinuousMap.id (sphereS d)) = 1 := by
  rw [sphereDeg_eq_smoothDeg (ContinuousMap.id _) contDiff_id (fun _ hu => hu) (fun u => by
    simp [sqNorm_zero])]
  exact smoothDeg_id (Nat.succ_pos d)

private lemma sphereDeg_const {d : ℕ} (hd : 1 ≤ d) (c : sphereS d) :
    sphereDeg (ContinuousMap.const (sphereS d) c) = 0 := by
  rw [sphereDeg_eq_smoothDeg (ContinuousMap.const _ c) contDiff_const
    (fun _ _ => sqNorm_sphereToPi d c) (fun u => by simp [sqNorm_zero])]
  exact smoothDeg_const (by omega) (sphereToPi d c)

private lemma sphereDeg_homotopy {d : ℕ} {f₀ f₁ : C(sphereS d, sphereS d)}
    (H : ContinuousMap.Homotopy f₀ f₁) : sphereDeg f₀ = sphereDeg f₁ := by
  -- Use compactness of `I × S^d`: uniform continuity gives `N` such that
  -- `|t - t'| ≤ 1/N → ‖H(t, u) - H(t', u)‖ < 1/4`, then chain `smoothDeg_eq_of_close`!
  have : CompactSpace (sphereS d) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1)
  have huc' : UniformContinuous (fun p : unitInterval × sphereS d => (H p).1) :=
    CompactSpace.uniformContinuous_of_continuous (continuous_subtype_val.comp H.continuous)
  obtain ⟨δ, hδ, hdist⟩ := Metric.uniformContinuous_iff.mp huc' (1 / 4) (by norm_num)
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
  have hN_pos : 0 < N := by
    by_contra h0
    have hN0 : N = 0 := by omega
    rw [hN0] at hN; simp at hN; linarith [div_pos zero_lt_one hδ]
  let slice : ℕ → C(sphereS d, sphereS d) := fun k =>
    ⟨fun u => H (⟨min 1 ((k : ℝ) / N), by
      refine ⟨le_min zero_le_one (by positivity), min_le_left _ _⟩⟩, u),
      H.continuous.comp (continuous_const.prodMk continuous_id)⟩
  have hstep : ∀ k < N, sphereDeg (slice k) = sphereDeg (slice (k + 1)) := by
    intro k hk
    let G₁ := (exists_smooth_sphere_approx (slice k) (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num)).choose
    have h1 := (exists_smooth_sphere_approx (slice k) (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num)).choose_spec
    let G₂ := (exists_smooth_sphere_approx (slice (k + 1)) (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num)).choose
    have h2 := (exists_smooth_sphere_approx (slice (k + 1)) (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num)).choose_spec
    change smoothDeg G₁ = smoothDeg G₂
    refine smoothDeg_eq_of_close h1.1 h2.1 h1.2.1 h2.2.1 fun u hu => ?_
    let us : sphereS d := piToSphere d u hu
    have ht_dist : dist
        (⟨min 1 ((k : ℝ) / N), ⟨le_min zero_le_one (by positivity), min_le_left _ _⟩⟩ : unitInterval)
        (⟨min 1 (((k + 1 : ℕ) : ℝ) / N), ⟨le_min zero_le_one (by positivity), min_le_left _ _⟩⟩ : unitInterval) < δ := by
      have hk1 : ((k : ℝ) / N) ≤ 1 := by
        rw [div_le_one (by positivity)]; exact_mod_cast (le_of_lt hk)
      have hk2 : (((k + 1 : ℕ) : ℝ) / N) ≤ 1 := by
        rw [div_le_one (by positivity)]; exact_mod_cast (Nat.succ_le_of_lt hk)
      change |min 1 ((k : ℝ) / N) - min 1 (((k + 1 : ℕ) : ℝ) / N)| < δ
      rw [min_eq_right hk1, min_eq_right hk2]
      have hsub : (k : ℝ) / N - ((k + 1 : ℕ) : ℝ) / N = -(1 / (N : ℝ)) := by
        push_cast; ring
      rw [hsub, abs_neg, abs_of_pos (by positivity)]
      rw [div_lt_iff₀ (by positivity)]
      rw [div_lt_iff₀ hδ] at hN
      linarith
    have hslice_dist : ‖(slice k us).1 - (slice (k + 1) us).1‖ < 1 / 4 := by
      rw [← dist_eq_norm]
      refine hdist (by rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]; exact ht_dist)
    let v1 : EuclideanSpace ℝ (Fin (d + 1)) := WithLp.toLp 2 (G₁ u)
    let v2 : EuclideanSpace ℝ (Fin (d + 1)) := WithLp.toLp 2 (G₂ u)
    have h1n : ‖v1 - (slice k us).1‖ < 1 / 4 := by
      have hsq : ‖v1 - (slice k us).1‖ ^ 2 = sqNorm (G₁ (sphereToPi d us) - sphereToPi d (slice k us)) :=
        (sqNorm_euclid (v1 - (slice k us).1)).symm
      nlinarith [h1.2.2 us, norm_nonneg (v1 - (slice k us).1)]
    have h2n : ‖v2 - (slice (k + 1) us).1‖ < 1 / 4 := by
      have hsq : ‖v2 - (slice (k + 1) us).1‖ ^ 2 = sqNorm (G₂ (sphereToPi d us) - sphereToPi d (slice (k + 1) us)) :=
        (sqNorm_euclid (v2 - (slice (k + 1) us).1)).symm
      nlinarith [h2.2.2 us, norm_nonneg (v2 - (slice (k + 1) us).1)]
    have h12 : ‖v1 - v2‖ < 3 / 4 := by
      calc ‖v1 - v2‖
          = ‖(v1 - (slice k us).1) + ((slice k us).1 - (slice (k + 1) us).1) - (v2 - (slice (k + 1) us).1)‖ := by abel_nf
        _ ≤ ‖(v1 - (slice k us).1) + ((slice k us).1 - (slice (k + 1) us).1)‖ + ‖v2 - (slice (k + 1) us).1‖ :=
            norm_sub_le _ _
        _ ≤ ‖v1 - (slice k us).1‖ + ‖(slice k us).1 - (slice (k + 1) us).1‖ + ‖v2 - (slice (k + 1) us).1‖ := by
            linarith [norm_add_le (v1 - (slice k us).1) ((slice k us).1 - (slice (k + 1) us).1)]
        _ < 3 / 4 := by linarith
    have hsq12 : sqNorm (G₁ u - G₂ u) = ‖v1 - v2‖ ^ 2 := sqNorm_euclid (v1 - v2)
    rw [hsq12]
    nlinarith [norm_nonneg (v1 - v2)]
  have hall : ∀ k ≤ N, sphereDeg (slice 0) = sphereDeg (slice k) := by
    intro k hk
    induction k with
    | zero => rfl
    | succ k ih => rw [ih (by omega), hstep k (by omega)]
  have h0_eq : slice 0 = f₀ := by
    ext u i
    have ht0 : (⟨min 1 ((0 : ℕ) / (N : ℝ)), ⟨le_min zero_le_one (by positivity), min_le_left _ _⟩⟩ : unitInterval) = 0 := by
      apply Subtype.ext; simp
    change (H (⟨min 1 ((0 : ℕ) / (N : ℝ)), ⟨le_min zero_le_one (by positivity), min_le_left _ _⟩⟩, u)).1 i = (f₀ u).1 i
    rw [ht0, H.apply_zero]
  have hN_eq : slice N = f₁ := by
    ext u i
    have ht1 : (⟨min 1 ((N : ℝ) / (N : ℝ)), ⟨le_min zero_le_one (by positivity), min_le_left _ _⟩⟩ : unitInterval) = 1 := by
      apply Subtype.ext; simp [div_self (by positivity : (N : ℝ) ≠ 0)]
    change (H (⟨min 1 ((N : ℝ) / (N : ℝ)), ⟨le_min zero_le_one (by positivity), min_le_left _ _⟩⟩, u)).1 i = (f₁ u).1 i
    rw [ht1, H.apply_one]
  rw [← h0_eq, ← hN_eq]
  exact hall N le_rfl

private lemma sphereDeg_comp {d : ℕ} (f g : C(sphereS d, sphereS d)) :
    sphereDeg (f.comp g) = sphereDeg f * sphereDeg g := by
  -- Approximate `f` by smooth `F` within `1/4`, then by uniform continuity of `F` on `S^d`
  -- pick `δ ≤ 1/4` such that `‖x - y‖ < δ → ‖F x - F y‖ < 1/4`, and approximate `g` by smooth `G` within `δ`!
  obtain ⟨F, hF_cd, hFS, hF_approx⟩ :=
    exists_smooth_sphere_approx f (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num)
  have : CompactSpace (sphereS d) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1)
  have hF_uc : UniformContinuous (fun u : sphereS d => WithLp.toLp 2 (F (sphereToPi d u))) :=
    CompactSpace.uniformContinuous_of_continuous
      ((PiLp.continuous_toLp 2 (fun _ : Fin (d + 1) => ℝ)).comp (hF_cd.continuous.comp (continuous_sphereToPi d)))
  obtain ⟨δ, hδ_pos, hδ_bound⟩ := Metric.uniformContinuous_iff.mp hF_uc (1 / 4) (by norm_num)
  let δ' := min δ (1 / 4)
  have hδ'_pos : 0 < δ' := lt_min hδ_pos (by norm_num)
  obtain ⟨G, hG_cd, hGS, hG_approx⟩ :=
    exists_smooth_sphere_approx g hδ'_pos (le_trans (min_le_right _ _) (by norm_num))
  have hdegF : sphereDeg f = smoothDeg F :=
    sphereDeg_eq_smoothDeg f hF_cd hFS fun u => lt_trans (hF_approx u) (by norm_num)
  have hdegG : sphereDeg g = smoothDeg G :=
    sphereDeg_eq_smoothDeg g hG_cd hGS fun u => by
      have h1 := hG_approx u
      have h2 : δ' ≤ 1 / 4 := min_le_right _ _
      nlinarith
  have hdegFG : sphereDeg (f.comp g) = smoothDeg (F ∘ G) := by
    refine sphereDeg_eq_smoothDeg (f.comp g) (hF_cd.comp hG_cd) (fun u hu => hFS _ (hGS u hu)) fun u => ?_
    let gu : sphereS d := piToSphere d (G (sphereToPi d u)) (hGS _ (sqNorm_sphereToPi d u))
    have hgu_dist : dist gu (g u) < δ := by
      have hsq : dist gu (g u) ^ 2 = sqNorm (G (sphereToPi d u) - sphereToPi d (g u)) := by
        rw [Subtype.dist_eq, dist_eq_norm]
        exact (sqNorm_euclid (gu.1 - (g u).1)).symm
      have h1 := hG_approx u
      have h2 : δ' ≤ δ := min_le_left _ _
      nlinarith [dist_nonneg (x := gu) (y := g u)]
    have hFgu : ‖WithLp.toLp 2 (F (sphereToPi d gu)) - WithLp.toLp 2 (F (sphereToPi d (g u)))‖ < 1 / 4 := by
      rw [← dist_eq_norm]; exact hδ_bound hgu_dist
    have hFapp : ‖WithLp.toLp 2 (F (sphereToPi d (g u))) - (f (g u)).1‖ < 1 / 4 := by
      have hsq : ‖WithLp.toLp 2 (F (sphereToPi d (g u))) - (f (g u)).1‖ ^ 2 =
          sqNorm (F (sphereToPi d (g u)) - sphereToPi d (f (g u))) :=
        (sqNorm_euclid (WithLp.toLp 2 (F (sphereToPi d (g u))) - (f (g u)).1)).symm
      nlinarith [hF_approx (g u), norm_nonneg (WithLp.toLp 2 (F (sphereToPi d (g u))) - (f (g u)).1)]
    have htot : ‖WithLp.toLp 2 (F (G (sphereToPi d u))) - (f (g u)).1‖ < 1 / 2 := by
      have hrew : F (G (sphereToPi d u)) = F (sphereToPi d gu) := rfl
      rw [hrew]
      calc ‖WithLp.toLp 2 (F (sphereToPi d gu)) - (f (g u)).1‖
          = ‖(WithLp.toLp 2 (F (sphereToPi d gu)) - WithLp.toLp 2 (F (sphereToPi d (g u)))) +
              (WithLp.toLp 2 (F (sphereToPi d (g u))) - (f (g u)).1)‖ := by abel_nf
        _ ≤ ‖WithLp.toLp 2 (F (sphereToPi d gu)) - WithLp.toLp 2 (F (sphereToPi d (g u)))‖ +
            ‖WithLp.toLp 2 (F (sphereToPi d (g u))) - (f (g u)).1‖ := norm_add_le _ _
        _ < 1 / 2 := by linarith
    have hsq_eq : sqNorm ((F ∘ G) (sphereToPi d u) - sphereToPi d ((f.comp g) u)) =
        ‖WithLp.toLp 2 (F (G (sphereToPi d u))) - (f (g u)).1‖ ^ 2 :=
      sqNorm_euclid (WithLp.toLp 2 (F (G (sphereToPi d u))) - (f (g u)).1)
    rw [hsq_eq]
    nlinarith [norm_nonneg (WithLp.toLp 2 (F (G (sphereToPi d u))) - (f (g u)).1)]
  rw [hdegFG, hdegF, hdegG]
  exact smoothDeg_comp (Nat.succ_pos d) hF_cd hG_cd hFS hGS

/-! ### 6. Null-Homotopy for Maps `sphereS m → sphereS n` when `m < n` -/

/-- Every continuous map `sphereS m → sphereS n` (`m < n`) is homotopic to a constant map. -/
private lemma nullHomotopic_of_lt {m n : ℕ} (hmn : m < n) (f : C(sphereS m, sphereS n)) :
    ∃ c : sphereS n, Nonempty (f.Homotopy (ContinuousMap.const (sphereS m) c)) := by
  -- Step 1: Approximate `f` by a `C^∞` map `G : ℝ^{m+1} → ℝ^{n+1}` within `1/4`
  obtain ⟨G, hG_cd, hGS, hG_approx⟩ :=
    exists_smooth_sphere_approx f (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num)
  let gC : C(sphereS m, sphereS n) :=
    ⟨fun u => piToSphere n (G (sphereToPi m u)) (hGS _ (sqNorm_sphereToPi m u)),
      ((PiLp.continuous_toLp 2 (fun _ : Fin (n + 1) => ℝ)).comp
        (hG_cd.continuous.comp (continuous_sphereToPi m))).subtype_mk _⟩
  -- `f` is homotopic to `gC` via normalized straight-line homotopy
  have hfg : Nonempty (f.Homotopy gC) := by
    have hne : ∀ (t : unitInterval) (u : sphereS m),
        (1 - (t : ℝ)) • (f u).1 + (t : ℝ) • (gC u).1 ≠ 0 := by
      intro t u h0
      have hnf : ‖(f u).1‖ = 1 := by
        have h2 := (f u).2; simp only [sphereS, Metric.mem_sphere, dist_zero_right] at h2; exact h2
      have hng : ‖(gC u).1‖ = 1 := by
        have h2 := (gC u).2; simp only [sphereS, Metric.mem_sphere, dist_zero_right] at h2; exact h2
      have hdist : ‖(gC u).1 - (f u).1‖ < 1 / 4 := by
        have hsq : ‖(gC u).1 - (f u).1‖ ^ 2 = sqNorm (G (sphereToPi m u) - sphereToPi n (f u)) :=
          (sqNorm_euclid ((gC u).1 - (f u).1)).symm
        nlinarith [hG_approx u, norm_nonneg ((gC u).1 - (f u).1)]
      have heq : (1 - (t : ℝ)) • (f u).1 = -((t : ℝ) • (gC u).1) := eq_neg_of_add_eq_zero_left h0
      have hnorm_eq : ‖(1 - (t : ℝ)) • (f u).1‖ = ‖-((t : ℝ) • (gC u).1)‖ := congrArg norm heq
      rw [norm_neg, norm_smul, norm_smul, hnf, hng, mul_one, mul_one,
        Real.norm_of_nonneg (sub_nonneg.mpr t.2.2), Real.norm_of_nonneg t.2.1] at hnorm_eq
      have ht_half : (t : ℝ) = 1 / 2 := by linarith
      rw [ht_half] at h0
      have hneg : (gC u).1 = -(f u).1 := by
        have : (1 / 2 : ℝ) • ((f u).1 + (gC u).1) = 0 := by
          rw [smul_add]; convert h0 using 1; norm_num
        have hadd0 : (f u).1 + (gC u).1 = 0 := (smul_eq_zero.mp this).resolve_left (by norm_num)
        exact eq_neg_of_add_eq_zero_right hadd0
      have h2norm : ‖(gC u).1 - (f u).1‖ = 2 := by
        rw [hneg, show -(f u).1 - (f u).1 = (-2 : ℝ) • (f u).1 by module,
          norm_smul, hnf, mul_one, Real.norm_eq_abs]; norm_num
      linarith
    let raw : unitInterval × sphereS m → EuclideanSpace ℝ (Fin (n + 1)) := fun p =>
      (1 - (p.1 : ℝ)) • (f p.2).1 + (p.1 : ℝ) • (gC p.2).1
    have hraw_cont : Continuous raw :=
      ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
        (continuous_subtype_val.comp (f.continuous.comp continuous_snd))).add
      ((continuous_subtype_val.comp continuous_fst).smul
        (continuous_subtype_val.comp (gC.continuous.comp continuous_snd)))
    have hraw_mem : ∀ p : unitInterval × sphereS m, (‖raw p‖)⁻¹ • raw p ∈ sphereS n := fun p => by
      have hp : ‖raw p‖ ≠ 0 := norm_ne_zero_iff.mpr (hne p.1 p.2)
      simp [sphereS, norm_smul, inv_mul_cancel₀ hp]
    refine ⟨{
      toFun := fun p => ⟨(‖raw p‖)⁻¹ • raw p, hraw_mem p⟩
      continuous_toFun :=
        ((hraw_cont.norm.inv₀ fun p => norm_ne_zero_iff.mpr (hne p.1 p.2)).smul hraw_cont).subtype_mk hraw_mem
      map_zero_left := fun u => by
        apply Subtype.ext
        have hnf : ‖(f u).1‖ = 1 := by
          have h2 := (f u).2; simp only [sphereS, Metric.mem_sphere, dist_zero_right] at h2; exact h2
        change (‖(1 - (0 : ℝ)) • (f u).1 + (0 : ℝ) • (gC u).1‖)⁻¹ •
          ((1 - (0 : ℝ)) • (f u).1 + (0 : ℝ) • (gC u).1) = (f u).1
        simp [hnf]
      map_one_left := fun u => by
        apply Subtype.ext
        have hng : ‖(gC u).1‖ = 1 := by
          have h2 := (gC u).2; simp only [sphereS, Metric.mem_sphere, dist_zero_right] at h2; exact h2
        change (‖(1 - (1 : ℝ)) • (f u).1 + (1 : ℝ) • (gC u).1‖)⁻¹ •
          ((1 - (1 : ℝ)) • (f u).1 + (1 : ℝ) • (gC u).1) = (gC u).1
        simp [hng]
    }⟩
  -- Step 2: Show `G` misses a point `p ∈ S^n` by finite subcube volume counting in `ℝ^{n+1}`!
  -- First obtain a Lipschitz bound `L ≥ 1` for `G` on `[-2, 2]^{m+1}` (in `L^∞` Pi norm)
  let Bbox : Set (Fin (m + 1) → ℝ) := Set.Icc (fun _ => (-2 : ℝ)) (fun _ => 2)
  obtain ⟨L₀, hL₀⟩ := (isCompact_Icc (a := fun _ : Fin (m + 1) => (-2 : ℝ)) (b := fun _ => 2)).exists_bound_of_continuousOn
    (hG_cd.continuous_fderiv (by simp)).continuousOn
  let L : ℝ := max 1 L₀
  have hL_ge1 : 1 ≤ L := le_max_left _ _
  have hG_lip : ∀ x ∈ Bbox, ∀ y ∈ Bbox, ‖G x - G y‖ ≤ L * ‖x - y‖ := by
    intro x hx y hy
    have hconv : Convex ℝ Bbox := convex_Icc _ _
    have hlip := hconv.lipschitzOnWith_of_nnnorm_fderiv_le (C := Real.toNNReal L)
      (fun z _ => hG_cd.differentiable (by simp) z)
      (fun z hz => by
        rw [← NNReal.coe_le_coe, coe_nnnorm, Real.coe_toNNReal L (by linarith)]
        exact le_trans (hL₀ z hz) (le_max_right (1 : ℝ) L₀))
    have h := hlip.dist_le_mul x hx y hy
    simpa [dist_eq_norm, Real.coe_toNNReal L (by linarith)] using h
  -- Define the `2 * (m + 1)` hemisphere charts `φ_{i, s} : [1/2, 1] × D_m → ℝ^{n+1}`
  -- where `D_m = {v : Fin m → ℝ | sqNorm v ≤ 1 - 1/(m+1)}`
  let c0 : ℝ := 1 / ((m + 1 : ℕ) : ℝ)
  have hc0_pos : 0 < c0 := by positivity
  let phi (i : Fin (m + 1)) (s : Bool) (w : Fin (m + 1) → ℝ) : Fin (n + 1) → ℝ :=
    let r : ℝ := max (1 / 2) (min 1 (w 0))
    let v : Fin m → ℝ := Fin.tail w
    let u0 : Fin (m + 1) → ℝ :=
      Fin.insertNth (α := fun _ => ℝ) i ((if s then (1 : ℝ) else -1) * Real.sqrt (max c0 (1 - sqNorm v))) v
    r • G u0
  -- Prove a uniform `L^∞` Lipschitz bound `K ≥ 1` for EVERY `phi i s` on `[0, 1] × [-1, 1]^m`!
  let domBox : Set (Fin (m + 1) → ℝ) :=
    Set.Icc (Fin.cons (1 / 2 : ℝ) (fun _ => -1)) (Fin.cons (1 : ℝ) (fun _ => 1))
  let K : ℝ := 2 * L * (1 + ((m : ℝ) + 1) / Real.sqrt c0) + 2
  have hK_pos : 0 < K := by positivity
  have hphi_lip : ∀ (i : Fin (m + 1)) (s : Bool) (w₁ w₂ : Fin (m + 1) → ℝ),
      w₁ ∈ domBox → w₂ ∈ domBox →
      sqNorm (Fin.tail w₁) ≤ 1 - c0 → sqNorm (Fin.tail w₂) ≤ 1 - c0 →
      ‖phi i s w₁ - phi i s w₂‖ ≤ K * ‖w₁ - w₂‖ := by
    intro i s w₁ w₂ hw₁ hw₂ hv₁ hv₂
    let v₁ := Fin.tail w₁
    let v₂ := Fin.tail w₂
    let u₁ : Fin (m + 1) → ℝ := Fin.insertNth (α := fun _ => ℝ) i ((if s then (1 : ℝ) else -1) * Real.sqrt (max c0 (1 - sqNorm v₁))) v₁
    let u₂ : Fin (m + 1) → ℝ := Fin.insertNth (α := fun _ => ℝ) i ((if s then (1 : ℝ) else -1) * Real.sqrt (max c0 (1 - sqNorm v₂))) v₂
    have hu1_sq : sqNorm u₁ = 1 := by
      have h1 : max c0 (1 - sqNorm v₁) = 1 - sqNorm v₁ := max_eq_right (by linarith)
      unfold sqNorm
      rw [Fin.sum_univ_succAbove _ i]
      simp only [u₁, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove, mul_pow, h1,
        Real.sq_sqrt (by linarith : 0 ≤ 1 - sqNorm v₁)]
      have hs2 : (if s then (1 : ℝ) else -1) ^ 2 = 1 := by cases s <;> norm_num
      rw [hs2, one_mul]; exact sub_add_cancel _ _
    have hu2_sq : sqNorm u₂ = 1 := by
      have h2 : max c0 (1 - sqNorm v₂) = 1 - sqNorm v₂ := max_eq_right (by linarith)
      unfold sqNorm
      rw [Fin.sum_univ_succAbove _ i]
      simp only [u₂, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove, mul_pow, h2,
        Real.sq_sqrt (by linarith : 0 ≤ 1 - sqNorm v₂)]
      have hs2 : (if s then (1 : ℝ) else -1) ^ 2 = 1 := by cases s <;> norm_num
      rw [hs2, one_mul]; exact sub_add_cancel _ _
    have hu1_mem : u₁ ∈ Bbox := by
      rw [Set.mem_Icc]
      exact ⟨fun k => by linarith [(abs_le.mp (norm_le_sqNorm_of_mem_sphere hu1_sq k)).1],
        fun k => by linarith [(abs_le.mp (norm_le_sqNorm_of_mem_sphere hu1_sq k)).2]⟩
    have hu2_mem : u₂ ∈ Bbox := by
      rw [Set.mem_Icc]
      exact ⟨fun k => by linarith [(abs_le.mp (norm_le_sqNorm_of_mem_sphere hu2_sq k)).1],
        fun k => by linarith [(abs_le.mp (norm_le_sqNorm_of_mem_sphere hu2_sq k)).2]⟩
    -- Bound `‖u₁ - u₂‖` in terms of `‖w₁ - w₂‖`
    have hu_diff : ‖u₁ - u₂‖ ≤ (1 + ((m : ℝ) + 1) / Real.sqrt c0) * ‖w₁ - w₂‖ := by
      rw [pi_norm_le_iff_of_nonneg (by positivity)]
      intro k
      by_cases hk : k = i
      · subst hk
        have h1 : max c0 (1 - sqNorm v₁) = 1 - sqNorm v₁ := max_eq_right (by linarith)
        have h2 : max c0 (1 - sqNorm v₂) = 1 - sqNorm v₂ := max_eq_right (by linarith)
        have hsub_u : u₁ k - u₂ k =
            ((if s then (1 : ℝ) else -1) * Real.sqrt (max c0 (1 - sqNorm v₁))) -
            ((if s then (1 : ℝ) else -1) * Real.sqrt (max c0 (1 - sqNorm v₂))) := by
          simp [u₁, u₂]
        rw [Real.norm_eq_abs, Pi.sub_apply, hsub_u, h1, h2, ← mul_sub, abs_mul]
        have hs1 : |(if s then (1 : ℝ) else -1)| = 1 := by cases s <;> norm_num
        rw [hs1, one_mul]
        set a := Real.sqrt (1 - sqNorm v₁)
        set b := Real.sqrt (1 - sqNorm v₂)
        have ha : Real.sqrt c0 ≤ a := Real.sqrt_le_sqrt (by linarith)
        have hb : Real.sqrt c0 ≤ b := Real.sqrt_le_sqrt (by linarith)
        have hab_pos : 0 < a + b := by linarith [Real.sqrt_pos.mpr hc0_pos]
        have hdiff_sq : |a - b| * (a + b) = |sqNorm v₂ - sqNorm v₁| := by
          rw [← abs_of_pos hab_pos, ← abs_mul]
          have : (a - b) * (a + b) = a ^ 2 - b ^ 2 := by ring
          rw [this, Real.sq_sqrt (by linarith), Real.sq_sqrt (by linarith)]
          congr 1; ring
        have hsq_diff : |sqNorm v₂ - sqNorm v₁| ≤ 2 * (m : ℝ) * ‖w₁ - w₂‖ := by
          have hrew : sqNorm v₂ - sqNorm v₁ = ∑ j : Fin m, (v₂ j + v₁ j) * (v₂ j - v₁ j) := by
            simp only [sqNorm, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun j _ => by ring
          rw [hrew]
          calc |∑ j : Fin m, (v₂ j + v₁ j) * (v₂ j - v₁ j)|
              ≤ ∑ j : Fin m, |(v₂ j + v₁ j) * (v₂ j - v₁ j)| := Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ _j : Fin m, 2 * ‖w₁ - w₂‖ := by
                refine Finset.sum_le_sum fun j _ => ?_
                rw [abs_mul]
                have hv1j : |v₁ j| ≤ 1 := abs_le.mpr ⟨hw₁.1 j.succ, hw₁.2 j.succ⟩
                have hv2j : |v₂ j| ≤ 1 := abs_le.mpr ⟨hw₂.1 j.succ, hw₂.2 j.succ⟩
                have hadd : |v₂ j + v₁ j| ≤ 2 := le_trans (abs_add_le _ _) (by linarith)
                have hsub : |v₂ j - v₁ j| ≤ ‖w₁ - w₂‖ := by
                  rw [abs_sub_comm]; exact norm_le_pi_norm (w₁ - w₂) j.succ
                exact mul_le_mul hadd hsub (abs_nonneg _) (by norm_num)
            _ = 2 * (m : ℝ) * ‖w₁ - w₂‖ := by
                rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
        have hab_ge : 2 * Real.sqrt c0 ≤ a + b := by linarith
        have h1' : |a - b| ≤ |sqNorm v₂ - sqNorm v₁| / (2 * Real.sqrt c0) := by
          rw [le_div_iff₀ (by positivity)]
          calc |a - b| * (2 * Real.sqrt c0) ≤ |a - b| * (a + b) :=
                mul_le_mul_of_nonneg_left hab_ge (abs_nonneg _)
            _ = |sqNorm v₂ - sqNorm v₁| := hdiff_sq
        calc |a - b| ≤ (2 * (m : ℝ) * ‖w₁ - w₂‖) / (2 * Real.sqrt c0) :=
              le_trans h1' (div_le_div_of_nonneg_right hsq_diff (by positivity))
          _ = ((m : ℝ) / Real.sqrt c0) * ‖w₁ - w₂‖ := by field_simp
          _ ≤ (1 + ((m : ℝ) + 1) / Real.sqrt c0) * ‖w₁ - w₂‖ := by
              refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
              have hdiv : (m : ℝ) / Real.sqrt c0 ≤ ((m : ℝ) + 1) / Real.sqrt c0 :=
                div_le_div_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)
              linarith
      · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hk
        have hsub_u : u₁ (i.succAbove j) - u₂ (i.succAbove j) = v₁ j - v₂ j := by
          simp [u₁, u₂]
        rw [Real.norm_eq_abs, Pi.sub_apply, hsub_u]
        have h1 : |v₁ j - v₂ j| ≤ ‖w₁ - w₂‖ := norm_le_pi_norm (w₁ - w₂) j.succ
        have h2 : 1 ≤ 1 + ((m : ℝ) + 1) / Real.sqrt c0 := by
          have : (0 : ℝ) ≤ ((m : ℝ) + 1) / Real.sqrt c0 := by positivity
          linarith
        nlinarith [norm_nonneg (w₁ - w₂)]
    -- Combine `r₁ • G u₁ - r₂ • G u₂ = (r₁ - r₂) • G u₁ + r₂ • (G u₁ - G u₂)`
    have hw1_lo : 1 / 2 ≤ w₁ 0 := by simpa using hw₁.1 0
    have hw1_hi : w₁ 0 ≤ 1 := by simpa using hw₁.2 0
    have hw2_lo : 1 / 2 ≤ w₂ 0 := by simpa using hw₂.1 0
    have hw2_hi : w₂ 0 ≤ 1 := by simpa using hw₂.2 0
    have hr1 : max (1 / 2) (min 1 (w₁ 0)) = w₁ 0 := by
      rw [min_eq_right hw1_hi, max_eq_right hw1_lo]
    have hr2 : max (1 / 2) (min 1 (w₂ 0)) = w₂ 0 := by
      rw [min_eq_right hw2_hi, max_eq_right hw2_lo]
    have hphi_rew : phi i s w₁ - phi i s w₂ = (w₁ 0 - w₂ 0) • G u₁ + w₂ 0 • (G u₁ - G u₂) := by
      dsimp only [phi]
      rw [hr1, hr2]
      change w₁ 0 • G u₁ - w₂ 0 • G u₂ = (w₁ 0 - w₂ 0) • G u₁ + w₂ 0 • (G u₁ - G u₂)
      module
    have hGu1 : ‖G u₁‖ ≤ 1 := by
      rw [pi_norm_le_iff_of_nonneg zero_le_one]
      intro r; exact norm_le_sqNorm_of_mem_sphere (hGS u₁ hu1_sq) r
    have hw2_le : |w₂ 0| ≤ 1 := abs_le.mpr ⟨by linarith, hw2_hi⟩
    rw [hphi_rew]
    calc ‖(w₁ 0 - w₂ 0) • G u₁ + w₂ 0 • (G u₁ - G u₂)‖
        ≤ ‖(w₁ 0 - w₂ 0) • G u₁‖ + ‖w₂ 0 • (G u₁ - G u₂)‖ := norm_add_le _ _
      _ = |w₁ 0 - w₂ 0| * ‖G u₁‖ + |w₂ 0| * ‖G u₁ - G u₂‖ := by simp [norm_smul]
      _ ≤ ‖w₁ - w₂‖ * 1 + 1 * (L * ‖u₁ - u₂‖) := by
          refine add_le_add ?_ ?_
          · exact mul_le_mul (norm_le_pi_norm (w₁ - w₂) 0) hGu1 (norm_nonneg _) (norm_nonneg _)
          · exact mul_le_mul hw2_le (hG_lip u₁ hu1_mem u₂ hu2_mem) (norm_nonneg _) zero_le_one
      _ ≤ ‖w₁ - w₂‖ + L * ((1 + ((m : ℝ) + 1) / Real.sqrt c0) * ‖w₁ - w₂‖) := by
          linarith [mul_le_mul_of_nonneg_left hu_diff (by linarith : 0 ≤ L)]
      _ ≤ K * ‖w₁ - w₂‖ := by
          dsimp only [K]
          nlinarith [norm_nonneg (w₁ - w₂)]
  -- Step 3: Cover `A = ⋃_{i, s} phi i s (domBox ∩ {sqNorm tail ≤ 1 - c0})` by `2*(m+1)*N^{m+1}` small boxes
  -- and show `volume A < volume (targetBox)` where `targetBox ⊆ {1/2 ≤ ‖y‖_2 ≤ 1}`!
  let targetLo : ℝ := 5 / (8 * Real.sqrt ((n + 1 : ℕ) : ℝ))
  let targetHi : ℝ := 7 / (8 * Real.sqrt ((n + 1 : ℕ) : ℝ))
  let targetBox : Set (Fin (n + 1) → ℝ) := Set.Icc (fun _ => targetLo) (fun _ => targetHi)
  have htarget_vol : (volume targetBox).toReal = (1 / (4 * Real.sqrt ((n + 1 : ℕ) : ℝ))) ^ (n + 1) := by
    rw [Real.volume_Icc_pi_toReal (fun _ => by
      dsimp only [targetLo, targetHi]; gcongr; norm_num)]
    have hsub : targetHi - targetLo = 1 / (4 * Real.sqrt ((n + 1 : ℕ) : ℝ)) := by
      dsimp only [targetLo, targetHi]; ring
    simp [hsub]
  have htarget_pos : 0 < (volume targetBox).toReal := by
    rw [htarget_vol]; positivity
  -- Choose `N : ℕ` large enough that `2*(m+1) * (4*K)^{n+1} / N < (volume targetBox).toReal`
  let Ctot : ℝ := 2 * ((m + 1 : ℕ) : ℝ) * (4 * K) ^ (n + 1)
  obtain ⟨N, hN_gt⟩ := exists_nat_gt (Ctot / (volume targetBox).toReal)
  have hN_pos : 0 < N := by
    by_contra h0; have : N = 0 := by omega
    rw [this] at hN_gt; simp at hN_gt
    have : 0 < Ctot / (volume targetBox).toReal := by positivity
    linarith
  -- Image of all charts on `S := {w ∈ domBox | sqNorm (Fin.tail w) ≤ 1 - c0}`
  let S : Set (Fin (m + 1) → ℝ) := {w ∈ domBox | sqNorm (Fin.tail w) ≤ 1 - c0}
  let Im : Set (Fin (n + 1) → ℝ) := ⋃ (i : Fin (m + 1)) (s : Bool), phi i s '' S
  -- Subdivide `[-1, 1]^{m+1}` (which contains `domBox`) into `N^{m+1}` subcubes indexed by `Fin (m+1) → Fin N`
  let cell (idx : Fin (m + 1) → Fin N) : Set (Fin (m + 1) → ℝ) :=
    Set.Icc (fun k => -1 + 2 * (idx k : ℝ) / N) (fun k => -1 + 2 * ((idx k : ℝ) + 1) / N)
  have hcell_cover : domBox ⊆ ⋃ idx : Fin (m + 1) → Fin N, cell idx := by
    intro w hw
    have hidx : ∀ k : Fin (m + 1), ∃ j : Fin N,
        -1 + 2 * (j : ℝ) / N ≤ w k ∧ w k ≤ -1 + 2 * ((j : ℝ) + 1) / N := by
      intro k
      have hwk_lo : -1 ≤ w k := by
        have h1 : (Fin.cons (1 / 2 : ℝ) (fun _ => -1) : Fin (m + 1) → ℝ) k ≤ w k := hw.1 k
        revert h1
        refine Fin.cases (fun h1 => by simp at h1; linarith) (fun _ h1 => by simpa using h1) k
      have hwk_hi : w k ≤ 1 := by
        have h1 : w k ≤ (Fin.cons (1 : ℝ) (fun _ => 1) : Fin (m + 1) → ℝ) k := hw.2 k
        revert h1
        refine Fin.cases (fun h1 => by simpa using h1) (fun _ h1 => by simpa using h1) k
      let t : ℝ := (w k + 1) / 2 * N
      have ht_nn : 0 ≤ t := mul_nonneg (by linarith) (Nat.cast_nonneg N)
      have ht_le : t ≤ N := by
        dsimp only [t]
        have : (w k + 1) / 2 ≤ 1 := by linarith
        nlinarith [Nat.cast_nonneg (α := ℝ) N]
      let jn : ℕ := min (N - 1) ⌊t⌋₊
      have hjn_lt : jn < N := by omega
      refine ⟨⟨jn, hjn_lt⟩, ?_, ?_⟩
      · have hle1 : (jn : ℝ) ≤ t := by
          have : (jn : ℝ) ≤ (⌊t⌋₊ : ℝ) := by exact_mod_cast Nat.min_le_right _ _
          exact le_trans this (Nat.floor_le ht_nn)
        dsimp only [t] at hle1
        have hN_r : (0 : ℝ) < N := by positivity
        have : 2 * (jn : ℝ) / N ≤ w k + 1 := by
          rw [div_le_iff₀ hN_r]; linarith
        linarith
      · by_cases hfl : ⌊t⌋₊ < N
        · have hjn_eq : jn = ⌊t⌋₊ := by omega
          have hlt1 : t < (jn : ℝ) + 1 := by rw [hjn_eq]; exact Nat.lt_floor_add_one t
          dsimp only [t] at hlt1
          have hN_r : (0 : ℝ) < N := by positivity
          have : w k + 1 ≤ 2 * ((jn : ℝ) + 1) / N := by
            rw [le_div_iff₀ hN_r]; linarith
          linarith
        · have hjn_eq : jn = N - 1 := by omega
          have hjn1 : ((jn : ℝ) + 1) = (N : ℝ) := by
            rw [hjn_eq]; exact_mod_cast Nat.sub_add_cancel hN_pos
          rw [hjn1, mul_div_cancel_right₀ _ (by positivity : (N : ℝ) ≠ 0)]
          linarith
    choose idx hidx_spec using hidx
    exact Set.mem_iUnion.mpr ⟨idx, ⟨fun k => (hidx_spec k).1, fun k => (hidx_spec k).2⟩⟩
  -- For each `(i, s, idx)`, if `S ∩ cell idx` is nonempty with witness `w₀`, `phi i s '' (S ∩ cell idx)`
  -- fits in a closed `L^∞` box of radius `2*K/N` around `phi i s w₀`, whose measure is `(4*K/N)^{n+1}`!
  have hcell_meas : ∀ (i : Fin (m + 1)) (s : Bool) (idx : Fin (m + 1) → Fin N),
      volume (phi i s '' (S ∩ cell idx)) ≤ ENNReal.ofReal ((4 * K / N) ^ (n + 1)) := by
    intro i s idx
    by_cases hne : (S ∩ cell idx).Nonempty
    · obtain ⟨w₀, hw₀S, hw₀c⟩ := hne
      let rad : ℝ := 2 * K / N
      let box : Set (Fin (n + 1) → ℝ) :=
        Set.Icc (fun r => phi i s w₀ r - rad) (fun r => phi i s w₀ r + rad)
      have hsub : phi i s '' (S ∩ cell idx) ⊆ box := by
        rintro _ ⟨w, ⟨hwS, hwc⟩, rfl⟩
        have hwd : ‖w - w₀‖ ≤ 2 / N := by
          rw [pi_norm_le_iff_of_nonneg (by positivity)]
          intro k
          change |w k - w₀ k| ≤ 2 / N
          have h1 := hwc.1 k; have h2 := hwc.2 k
          have h3 := hw₀c.1 k; have h4 := hw₀c.2 k
          have hgap : (-1 + 2 * ((idx k : ℝ) + 1) / N) - (-1 + 2 * (idx k : ℝ) / N) = 2 / N := by ring
          rw [abs_le]
          constructor <;> linarith
        have hphid := le_trans (hphi_lip i s w w₀ hwS.1 hw₀S.1 hwS.2 hw₀S.2)
          (mul_le_mul_of_nonneg_left hwd (le_of_lt hK_pos))
        have hrad_eq : K * (2 / N) = rad := by dsimp only [rad]; ring
        rw [hrad_eq] at hphid
        dsimp only [box]
        rw [Set.mem_Icc]
        refine ⟨fun r => ?_, fun r => ?_⟩ <;>
          (have hr := abs_le.mp (le_trans (norm_le_pi_norm (phi i s w - phi i s w₀) r) hphid);
           dsimp only [Pi.sub_apply] at hr;
           linarith [hr.1, hr.2])
      calc volume (phi i s '' (S ∩ cell idx))
          ≤ volume box := measure_mono hsub
        _ = ∏ _r : Fin (n + 1), ENNReal.ofReal ((phi i s w₀ _ + rad) - (phi i s w₀ _ - rad)) :=
            Real.volume_Icc_pi
        _ = ENNReal.ofReal ((4 * K / N) ^ (n + 1)) := by
            have h2r : ∀ r : Fin (n + 1), (phi i s w₀ r + rad) - (phi i s w₀ r - rad) = 4 * K / N := fun _ => by
              dsimp only [rad]; ring
            simp_rw [h2r, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
            rw [← ENNReal.ofReal_pow (by positivity)]
    · rw [Set.not_nonempty_iff_eq_empty.mp hne, Set.image_empty, measure_empty]
      exact bot_le
  have hIm_meas : volume Im ≤ ENNReal.ofReal (Ctot / N) := by
    have hsub : Im ⊆ ⋃ p : Fin (m + 1) × Bool × (Fin (m + 1) → Fin N),
        phi p.1 p.2.1 '' (S ∩ cell p.2.2) := by
      intro y hy
      simp only [Im, Set.mem_iUnion, Set.mem_image] at hy
      obtain ⟨i, s, w, hwS, rfl⟩ := hy
      obtain ⟨idx, hidx⟩ := Set.mem_iUnion.mp (hcell_cover hwS.1)
      exact Set.mem_iUnion.mpr ⟨(i, s, idx), w, ⟨hwS, hidx⟩, rfl⟩
    calc volume Im
        ≤ volume (⋃ p : Fin (m + 1) × Bool × (Fin (m + 1) → Fin N),
            phi p.1 p.2.1 '' (S ∩ cell p.2.2)) := measure_mono hsub
      _ ≤ ∑ p : Fin (m + 1) × Bool × (Fin (m + 1) → Fin N),
            volume (phi p.1 p.2.1 '' (S ∩ cell p.2.2)) := measure_iUnion_fintype_le _ _
      _ ≤ ∑ _p : Fin (m + 1) × Bool × (Fin (m + 1) → Fin N),
            ENNReal.ofReal ((4 * K / N) ^ (n + 1)) :=
          Finset.sum_le_sum fun p _ => hcell_meas p.1 p.2.1 p.2.2
      _ = (Fintype.card (Fin (m + 1) × Bool × (Fin (m + 1) → Fin N)) : ENNReal) *
            ENNReal.ofReal ((4 * K / N) ^ (n + 1)) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ = ENNReal.ofReal ((2 * ((m + 1 : ℕ) : ℝ) * (N : ℝ) ^ (m + 1)) * (4 * K / N) ^ (n + 1)) := by
          have hcard : (Fintype.card (Fin (m + 1) × Bool × (Fin (m + 1) → Fin N)) : ℝ) =
              2 * ((m + 1 : ℕ) : ℝ) * (N : ℝ) ^ (m + 1) := by
            simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, Fintype.card_fun]
            push_cast; ring
          rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _), hcard]
      _ ≤ ENNReal.ofReal (Ctot / N) := by
          refine ENNReal.ofReal_le_ofReal ?_
          dsimp only [Ctot]
          have hN_r : (1 : ℝ) ≤ N := by exact_mod_cast hN_pos
          have hpow_le : (N : ℝ) ^ (m + 1) / (N : ℝ) ^ (n + 1) ≤ 1 / (N : ℝ) := by
            have hle_exp : m + 2 ≤ n + 1 := by omega
            have hpow_ge : (N : ℝ) ^ (m + 2) ≤ (N : ℝ) ^ (n + 1) :=
              pow_le_pow_right₀ hN_r hle_exp
            rw [div_le_div_iff₀ (by positivity) (by positivity)]
            calc (N : ℝ) ^ (m + 1) * N = (N : ℝ) ^ (m + 2) := by ring
              _ ≤ (N : ℝ) ^ (n + 1) := hpow_ge
              _ = 1 * (N : ℝ) ^ (n + 1) := (one_mul _).symm
          rw [div_pow]
          have hrew : 2 * ((m + 1 : ℕ) : ℝ) * (N : ℝ) ^ (m + 1) * ((4 * K) ^ (n + 1) / (N : ℝ) ^ (n + 1)) =
              (2 * ((m + 1 : ℕ) : ℝ) * (4 * K) ^ (n + 1)) * ((N : ℝ) ^ (m + 1) / (N : ℝ) ^ (n + 1)) := by ring
          rw [hrew]
          have hrew2 : 2 * ((m + 1 : ℕ) : ℝ) * (4 * K) ^ (n + 1) / N =
              (2 * ((m + 1 : ℕ) : ℝ) * (4 * K) ^ (n + 1)) * (1 / N) := by ring
          rw [hrew2]
          exact mul_le_mul_of_nonneg_left hpow_le (by positivity)
  have hvol_lt : volume Im < volume targetBox := by
    have h1 : Ctot / N < (volume targetBox).toReal := by
      rw [div_lt_iff₀ (by positivity)]
      rw [div_lt_iff₀ htarget_pos] at hN_gt
      linarith
    have h2 : volume targetBox = ENNReal.ofReal (volume targetBox).toReal := by
      rw [ENNReal.ofReal_toReal]
      exact (isCompact_Icc.measure_lt_top).ne
    calc volume Im ≤ ENNReal.ofReal (Ctot / N) := hIm_meas
      _ < ENNReal.ofReal (volume targetBox).toReal :=
          ENNReal.ofReal_lt_ofReal_iff htarget_pos |>.mpr h1
      _ = volume targetBox := h2.symm
  -- Hence there exists `y ∈ targetBox \ Im`!
  have hex_y : ∃ y ∈ targetBox, y ∉ Im := by
    by_contra hall
    push Not at hall
    have hsub : targetBox ⊆ Im := hall
    exact not_lt_of_ge (measure_mono hsub) hvol_lt
  obtain ⟨y, hy_box, hy_not⟩ := hex_y
  have hy_sq_lo : (5 / 8 : ℝ) ^ 2 ≤ sqNorm y := by
    calc (5 / 8 : ℝ) ^ 2 = ((n + 1 : ℕ) : ℝ) * targetLo ^ 2 := by
          dsimp only [targetLo]
          rw [div_pow, div_pow, mul_pow, Real.sq_sqrt (by positivity)]
          field_simp
      _ = ∑ _r : Fin (n + 1), targetLo ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ ∑ r : Fin (n + 1), (y r) ^ 2 := Finset.sum_le_sum fun r _ => by
          have h1 := hy_box.1 r
          have hpos : 0 ≤ targetLo := by positivity
          nlinarith
  have hy_sq_hi : sqNorm y ≤ (7 / 8 : ℝ) ^ 2 := by
    calc sqNorm y = ∑ r : Fin (n + 1), (y r) ^ 2 := rfl
      _ ≤ ∑ _r : Fin (n + 1), targetHi ^ 2 := Finset.sum_le_sum fun r _ => by
          have h1 := hy_box.1 r; have h2 := hy_box.2 r
          have hpos : 0 ≤ targetLo := by positivity
          nlinarith
      _ = ((n + 1 : ℕ) : ℝ) * targetHi ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ = (7 / 8 : ℝ) ^ 2 := by
          dsimp only [targetHi]
          rw [div_pow, div_pow, mul_pow, Real.sq_sqrt (by positivity)]
          field_simp
  let ry : ℝ := Real.sqrt (sqNorm y)
  have hry_lo : 1 / 2 ≤ ry := by
    have : (1 / 2 : ℝ) ≤ 5 / 8 := by norm_num
    have : 5 / 8 ≤ ry := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 5 / 8)]
      exact Real.sqrt_le_sqrt hy_sq_lo
    linarith
  have hry_hi : ry ≤ 1 := by
    have : ry ≤ 7 / 8 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 7 / 8)]
      exact Real.sqrt_le_sqrt hy_sq_hi
    linarith
  let p_vec : Fin (n + 1) → ℝ := ry⁻¹ • y
  have hp_sq : sqNorm p_vec = 1 := by
    rw [sqNorm_smul, inv_pow, Real.sq_sqrt (sqNorm_nonneg y), inv_mul_cancel₀ (by linarith)]
  let p : sphereS n := piToSphere n p_vec hp_sq
  -- Prove `∀ u : sphereS m, gC u ≠ p`!
  have hmiss : ∀ u : sphereS m, gC u ≠ p := by
    intro u hEq
    -- Pick a coordinate `i` with `(u i)^2 ≥ c0 = 1 / (m + 1)`
    have hex_i : ∃ i : Fin (m + 1), c0 ≤ (sphereToPi m u i) ^ 2 := by
      by_contra hall
      push Not at hall
      have hlt : sqNorm (sphereToPi m u) < 1 := by
        calc sqNorm (sphereToPi m u) = ∑ i : Fin (m + 1), (sphereToPi m u i) ^ 2 := rfl
          _ < ∑ _i : Fin (m + 1), c0 := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ => hall i
          _ = ((m + 1 : ℕ) : ℝ) * c0 := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          _ = 1 := by dsimp only [c0]; field_simp
      linarith [sqNorm_sphereToPi m u]
    obtain ⟨i, hi⟩ := hex_i
    let s : Bool := decide (0 ≤ sphereToPi m u i)
    let v : Fin m → ℝ := fun j => sphereToPi m u (i.succAbove j)
    let w : Fin (m + 1) → ℝ := Fin.cons ry v
    have hv_sq : sqNorm v = 1 - (sphereToPi m u i) ^ 2 := by
      have h1 := sqNorm_sphereToPi m u
      unfold sqNorm at h1 ⊢
      rw [Fin.sum_univ_succAbove _ i] at h1
      linarith
    have hwS : w ∈ S := by
      refine ⟨⟨fun k => ?_, fun k => ?_⟩, ?_⟩
      · refine Fin.cases ?_ ?_ k
        · simpa [w] using hry_lo
        · intro j; simpa [w, v] using (abs_le.mp (norm_le_sqNorm_of_mem_sphere (sqNorm_sphereToPi m u) (i.succAbove j))).1
      · refine Fin.cases ?_ ?_ k
        · simpa [w] using hry_hi
        · intro j; simpa [w, v] using (abs_le.mp (norm_le_sqNorm_of_mem_sphere (sqNorm_sphereToPi m u) (i.succAbove j))).2
      · change sqNorm v ≤ 1 - c0; linarith
    have hu_eq : Fin.insertNth (α := fun _ => ℝ) i ((if s then (1 : ℝ) else -1) * Real.sqrt (max c0 (1 - sqNorm v))) v =
        sphereToPi m u := by
      ext k
      by_cases hk : k = i
      · rw [hk, Fin.insertNth_apply_same (α := fun _ => ℝ), show 1 - sqNorm v = (sphereToPi m u i) ^ 2 by linarith,
          max_eq_right hi, Real.sqrt_sq_eq_abs]
        by_cases hnn : 0 ≤ sphereToPi m u i
        · simp [s, hnn, abs_of_nonneg hnn]
        · simp [s, hnn, abs_of_neg (not_le.mp hnn)]
      · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hk
        rw [Fin.insertNth_apply_succAbove (α := fun _ => ℝ)]
    have hphi_eq : phi i s w = y := by
      dsimp only [phi]
      have hw0 : w 0 = ry := rfl
      have hwt : Fin.tail w = v := by ext j; rfl
      rw [hw0, hwt, min_eq_right hry_hi, max_eq_right hry_lo, hu_eq]
      have hGu : G (sphereToPi m u) = p_vec := by
        ext r; exact congrArg (fun z : sphereS n => z.1 r) hEq
      rw [hGu]
      ext r
      change ry * (ry⁻¹ * y r) = y r
      rw [← mul_assoc, mul_inv_cancel₀ (by linarith), one_mul]
    exact hy_not (Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨s, w, hwS, hphi_eq⟩⟩)
  -- Step 4: Contract `gC` to `-p` via normalized straight-line homotopy!
  let negP : sphereS n := ⟨-p.1, by
    have hp2 := p.2; simp only [sphereS, Metric.mem_sphere, dist_zero_right] at hp2 ⊢
    rw [norm_neg]; exact hp2⟩
  have hg_const : Nonempty (gC.Homotopy (ContinuousMap.const (sphereS m) negP)) := by
    have hne : ∀ (t : unitInterval) (u : sphereS m),
        (1 - (t : ℝ)) • (gC u).1 + (t : ℝ) • negP.1 ≠ 0 := by
      intro t u h0
      have hng : ‖(gC u).1‖ = 1 := by
        have h2 := (gC u).2; simp only [sphereS, Metric.mem_sphere, dist_zero_right] at h2; exact h2
      have hnp : ‖p.1‖ = 1 := by
        have h2 := p.2; simp only [sphereS, Metric.mem_sphere, dist_zero_right] at h2; exact h2
      have heq : (1 - (t : ℝ)) • (gC u).1 = (t : ℝ) • p.1 := by
        have : (1 - (t : ℝ)) • (gC u).1 + (t : ℝ) • (-p.1) = 0 := h0
        rw [smul_neg] at this
        exact sub_eq_zero.mp (by simpa [sub_eq_add_neg] using this)
      have hnorm : ‖(1 - (t : ℝ)) • (gC u).1‖ = ‖(t : ℝ) • p.1‖ := congrArg norm heq
      rw [norm_smul, norm_smul, hng, hnp, mul_one, mul_one,
        Real.norm_of_nonneg (sub_nonneg.mpr t.2.2), Real.norm_of_nonneg t.2.1] at hnorm
      have ht : (t : ℝ) = 1 / 2 := by linarith
      rw [ht] at heq
      have hgp : (gC u).1 = p.1 := smul_right_injective _ (by norm_num : (1 / 2 : ℝ) ≠ 0) (by
        convert heq using 1; norm_num)
      exact hmiss u (Subtype.ext hgp)
    let raw : unitInterval × sphereS m → EuclideanSpace ℝ (Fin (n + 1)) := fun q =>
      (1 - (q.1 : ℝ)) • (gC q.2).1 + (q.1 : ℝ) • negP.1
    have hraw_cont : Continuous raw :=
      ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
        (continuous_subtype_val.comp (gC.continuous.comp continuous_snd))).add
      ((continuous_subtype_val.comp continuous_fst).smul continuous_const)
    have hraw_mem : ∀ q : unitInterval × sphereS m, (‖raw q‖)⁻¹ • raw q ∈ sphereS n := fun q => by
      have hp : ‖raw q‖ ≠ 0 := norm_ne_zero_iff.mpr (hne q.1 q.2)
      simp [sphereS, norm_smul, inv_mul_cancel₀ hp]
    refine ⟨{
      toFun := fun q => ⟨(‖raw q‖)⁻¹ • raw q, hraw_mem q⟩
      continuous_toFun :=
        ((hraw_cont.norm.inv₀ fun q => norm_ne_zero_iff.mpr (hne q.1 q.2)).smul hraw_cont).subtype_mk hraw_mem
      map_zero_left := fun u => by
        apply Subtype.ext
        have hng : ‖(gC u).1‖ = 1 := by
          have h2 := (gC u).2; simp only [sphereS, Metric.mem_sphere, dist_zero_right] at h2; exact h2
        change (‖(1 - (0 : ℝ)) • (gC u).1 + (0 : ℝ) • negP.1‖)⁻¹ •
          ((1 - (0 : ℝ)) • (gC u).1 + (0 : ℝ) • negP.1) = (gC u).1
        simp [hng]
      map_one_left := fun u => by
        apply Subtype.ext
        have hnp : ‖negP.1‖ = 1 := by
          have h2 := negP.2; simp only [sphereS, Metric.mem_sphere, dist_zero_right] at h2; exact h2
        change (‖(1 - (1 : ℝ)) • (gC u).1 + (1 : ℝ) • negP.1‖)⁻¹ •
          ((1 - (1 : ℝ)) • (gC u).1 + (1 : ℝ) • negP.1) = negP.1
        simp [hnp]
    }⟩
  obtain ⟨H₁⟩ := hfg
  obtain ⟨H₂⟩ := hg_const
  exact ⟨negP, ⟨H₁.trans H₂⟩⟩

end ElementaryAnalysis

/-! ### 7. Public Non-Equivalence Theorems for Spheres and Wedges (`1 ≤ d`) -/

public section

/-- No sphere `S^d` (`1 ≤ d`) is contractible. -/
theorem not_homotopyEquiv_unit_sphereS (d : ℕ) (hd : 1 ≤ d) :
    ¬ Nonempty (ContinuousMap.HomotopyEquiv Unit (sphereS d)) := by
  rintro ⟨e⟩
  have hid : sphereDeg (ContinuousMap.id (sphereS d)) = sphereDeg (e.toFun.comp e.invFun) :=
    sphereDeg_homotopy (Classical.choice e.right_inv).symm
  have hconst : e.toFun.comp e.invFun = ContinuousMap.const (sphereS d) (e.toFun ()) := by
    ext u i; rfl
  rw [sphereDeg_id, hconst, sphereDeg_const hd] at hid
  norm_num at hid

/-- Helper: horizontal composition of a homotopy with a continuous map on the left/right. -/
private def homotopyWhiskerLeft {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] {g₀ g₁ : C(X, Y)} (f : C(Y, Z)) (H : g₀.Homotopy g₁) :
    (f.comp g₀).Homotopy (f.comp g₁) where
  toFun p := f (H p)
  continuous_toFun := f.continuous.comp H.continuous
  map_zero_left x := by change f (H (0, x)) = f (g₀ x); rw [H.apply_zero]
  map_one_left x := by change f (H (1, x)) = f (g₁ x); rw [H.apply_one]

private def homotopyWhiskerRight {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] {f₀ f₁ : C(Y, Z)} (H : f₀.Homotopy f₁) (g : C(X, Y)) :
    (f₀.comp g).Homotopy (f₁.comp g) where
  toFun p := H (p.1, g p.2)
  continuous_toFun := H.continuous.comp (continuous_fst.prodMk (g.continuous.comp continuous_snd))
  map_zero_left x := by change H (0, g x) = f₀ (g x); rw [H.apply_zero]
  map_one_left x := by change H (1, g x) = f₁ (g x); rw [H.apply_one]

/-- Helper: the two inclusions and two retractions between `sphereS d` and `wedgeS d`. -/
private noncomputable def wedgeInclL (d : ℕ) : C(sphereS d, wedgeS d) :=
  ⟨fun u => (PartII.pointedWedgeSphereHomeo d) ⟨(u, PartII.sphereBasePos d), Or.inr rfl⟩,
    (PartII.pointedWedgeSphereHomeo d).continuous.comp
      ((continuous_id.prodMk continuous_const).subtype_mk _)⟩

private noncomputable def wedgeInclR (d : ℕ) : C(sphereS d, wedgeS d) :=
  ⟨fun u => (PartII.pointedWedgeSphereHomeo d) ⟨(PartII.sphereBaseNeg d, u), Or.inl rfl⟩,
    (PartII.pointedWedgeSphereHomeo d).continuous.comp
      ((continuous_const.prodMk continuous_id).subtype_mk _)⟩

private noncomputable def wedgeRetrL (d : ℕ) : C(wedgeS d, sphereS d) :=
  ⟨fun z => ((PartII.pointedWedgeSphereHomeo d).symm z).1.1,
    continuous_fst.comp (continuous_subtype_val.comp (PartII.pointedWedgeSphereHomeo d).symm.continuous)⟩

private noncomputable def wedgeRetrR (d : ℕ) : C(wedgeS d, sphereS d) :=
  ⟨fun z => ((PartII.pointedWedgeSphereHomeo d).symm z).1.2,
    continuous_snd.comp (continuous_subtype_val.comp (PartII.pointedWedgeSphereHomeo d).symm.continuous)⟩

private lemma wedgeRetrL_comp_inclL (d : ℕ) :
    (wedgeRetrL d).comp (wedgeInclL d) = ContinuousMap.id (sphereS d) := by
  ext u i
  change (((PartII.pointedWedgeSphereHomeo d).symm
    ((PartII.pointedWedgeSphereHomeo d) ⟨(u, PartII.sphereBasePos d), _⟩)).1.1).1 i = u.1 i
  rw [Homeomorph.symm_apply_apply]

private lemma wedgeRetrR_comp_inclR (d : ℕ) :
    (wedgeRetrR d).comp (wedgeInclR d) = ContinuousMap.id (sphereS d) := by
  ext u i
  change (((PartII.pointedWedgeSphereHomeo d).symm
    ((PartII.pointedWedgeSphereHomeo d) ⟨(PartII.sphereBaseNeg d, u), _⟩)).1.2).1 i = u.1 i
  rw [Homeomorph.symm_apply_apply]

private lemma wedgeRetrL_comp_inclR (d : ℕ) :
    (wedgeRetrL d).comp (wedgeInclR d) = ContinuousMap.const (sphereS d) (PartII.sphereBaseNeg d) := by
  ext u i
  change (((PartII.pointedWedgeSphereHomeo d).symm
    ((PartII.pointedWedgeSphereHomeo d) ⟨(PartII.sphereBaseNeg d, u), _⟩)).1.1).1 i =
    (PartII.sphereBaseNeg d).1 i
  rw [Homeomorph.symm_apply_apply]

/-- No wedge `S^d ∨ S^d` (`1 ≤ d`) is contractible. -/
theorem not_homotopyEquiv_unit_wedgeS (d : ℕ) (hd : 1 ≤ d) :
    ¬ Nonempty (ContinuousMap.HomotopyEquiv Unit (wedgeS d)) := by
  rintro ⟨e⟩
  obtain ⟨H⟩ := e.right_inv
  have hhom : ((wedgeRetrL d).comp (e.toFun.comp (e.invFun.comp (wedgeInclL d)))).Homotopy
      (ContinuousMap.id (sphereS d)) := by
    have h2 := homotopyWhiskerLeft (wedgeRetrL d) (homotopyWhiskerRight H (wedgeInclL d))
    have hL : (wedgeRetrL d).comp ((e.toFun.comp e.invFun).comp (wedgeInclL d)) =
        (wedgeRetrL d).comp (e.toFun.comp (e.invFun.comp (wedgeInclL d))) := by ext u i; rfl
    have hR : (wedgeRetrL d).comp ((ContinuousMap.id _).comp (wedgeInclL d)) =
        ContinuousMap.id (sphereS d) := by
      have : (ContinuousMap.id (wedgeS d)).comp (wedgeInclL d) = wedgeInclL d := rfl
      rw [this, wedgeRetrL_comp_inclL]
    rw [hL, hR] at h2
    exact h2
  have hdeg := sphereDeg_homotopy hhom
  have hconst : (wedgeRetrL d).comp (e.toFun.comp (e.invFun.comp (wedgeInclL d))) =
      ContinuousMap.const (sphereS d) (wedgeRetrL d (e.toFun ())) := by
    ext u i; rfl
  rw [hconst, sphereDeg_const hd, sphereDeg_id] at hdeg
  norm_num at hdeg

/-- No single sphere `S^{d'}` (`1 ≤ d'`) is homotopy equivalent to a wedge `S^d ∨ S^d` (`1 ≤ d`). -/
theorem not_homotopyEquiv_sphereS_wedgeS (d' d : ℕ) (hd' : 1 ≤ d') (hd : 1 ≤ d) :
    ¬ Nonempty (ContinuousMap.HomotopyEquiv (sphereS d') (wedgeS d)) := by
  have _ := hd'
  rintro ⟨e⟩
  let a₁ : C(sphereS d', sphereS d) := (wedgeRetrL d).comp e.toFun
  let a₂ : C(sphereS d', sphereS d) := (wedgeRetrR d).comp e.toFun
  let b₁ : C(sphereS d, sphereS d') := e.invFun.comp (wedgeInclL d)
  let b₂ : C(sphereS d, sphereS d') := e.invFun.comp (wedgeInclR d)
  obtain ⟨H⟩ := e.right_inv
  have h11 : (a₁.comp b₁).Homotopy (ContinuousMap.id (sphereS d)) := by
    have h2 := homotopyWhiskerLeft (wedgeRetrL d) (homotopyWhiskerRight H (wedgeInclL d))
    have hL : (wedgeRetrL d).comp ((e.toFun.comp e.invFun).comp (wedgeInclL d)) = a₁.comp b₁ := by
      ext u i; rfl
    have hR : (wedgeRetrL d).comp ((ContinuousMap.id _).comp (wedgeInclL d)) =
        ContinuousMap.id (sphereS d) := by
      have : (ContinuousMap.id (wedgeS d)).comp (wedgeInclL d) = wedgeInclL d := rfl
      rw [this, wedgeRetrL_comp_inclL]
    rw [hL, hR] at h2; exact h2
  have h22 : (a₂.comp b₂).Homotopy (ContinuousMap.id (sphereS d)) := by
    have h2 := homotopyWhiskerLeft (wedgeRetrR d) (homotopyWhiskerRight H (wedgeInclR d))
    have hL : (wedgeRetrR d).comp ((e.toFun.comp e.invFun).comp (wedgeInclR d)) = a₂.comp b₂ := by
      ext u i; rfl
    have hR : (wedgeRetrR d).comp ((ContinuousMap.id _).comp (wedgeInclR d)) =
        ContinuousMap.id (sphereS d) := by
      have : (ContinuousMap.id (wedgeS d)).comp (wedgeInclR d) = wedgeInclR d := rfl
      rw [this, wedgeRetrR_comp_inclR]
    rw [hL, hR] at h2; exact h2
  have h12 : (a₁.comp b₂).Homotopy (ContinuousMap.const (sphereS d) (PartII.sphereBaseNeg d)) := by
    have h2 := homotopyWhiskerLeft (wedgeRetrL d) (homotopyWhiskerRight H (wedgeInclR d))
    have hL : (wedgeRetrL d).comp ((e.toFun.comp e.invFun).comp (wedgeInclR d)) = a₁.comp b₂ := by
      ext u i; rfl
    have hR : (wedgeRetrL d).comp ((ContinuousMap.id _).comp (wedgeInclR d)) =
        ContinuousMap.const (sphereS d) (PartII.sphereBaseNeg d) := by
      have : (ContinuousMap.id (wedgeS d)).comp (wedgeInclR d) = wedgeInclR d := rfl
      rw [this, wedgeRetrL_comp_inclR]
    rw [hL, hR] at h2; exact h2
  rcases lt_trichotomy d' d with hlt | heq | hgt
  · obtain ⟨c, ⟨Hc⟩⟩ := nullHomotopic_of_lt hlt a₁
    have hcomp : (a₁.comp b₁).Homotopy (ContinuousMap.const (sphereS d) c) := by
      have h := homotopyWhiskerRight Hc b₁
      have hR : (ContinuousMap.const (sphereS d') c).comp b₁ = ContinuousMap.const (sphereS d) c := by
        ext u i; rfl
      rw [hR] at h; exact h
    have hdeg := sphereDeg_homotopy (h11.symm.trans hcomp)
    rw [sphereDeg_id, sphereDeg_const hd] at hdeg
    norm_num at hdeg
  · subst heq
    have hd11 : sphereDeg a₁ * sphereDeg b₁ = 1 := by
      rw [← sphereDeg_comp, sphereDeg_homotopy h11, sphereDeg_id]
    have hd22 : sphereDeg a₂ * sphereDeg b₂ = 1 := by
      rw [← sphereDeg_comp, sphereDeg_homotopy h22, sphereDeg_id]
    have hd12 : sphereDeg a₁ * sphereDeg b₂ = 0 := by
      rw [← sphereDeg_comp, sphereDeg_homotopy h12, sphereDeg_const hd]
    rcases mul_eq_zero.mp hd12 with ha1 | hb2
    · rw [ha1, zero_mul] at hd11; norm_num at hd11
    · rw [hb2, mul_zero] at hd22; norm_num at hd22
  · obtain ⟨c, ⟨Hc⟩⟩ := nullHomotopic_of_lt hgt b₁
    have hcomp : (a₁.comp b₁).Homotopy (ContinuousMap.const (sphereS d) (a₁ c)) := by
      have h := homotopyWhiskerLeft a₁ Hc
      have hR : a₁.comp (ContinuousMap.const (sphereS d) c) = ContinuousMap.const (sphereS d) (a₁ c) := by
        ext u i; rfl
      rw [hR] at h; exact h
    have hdeg := sphereDeg_homotopy (h11.symm.trans hcomp)
    rw [sphereDeg_id, sphereDeg_const hd] at hdeg
    norm_num at hdeg

end

end MandelRobinsBoundingErrorAndExactness

