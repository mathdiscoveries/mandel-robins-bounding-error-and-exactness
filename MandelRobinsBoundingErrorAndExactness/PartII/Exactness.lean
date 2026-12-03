/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import MandelRobinsBoundingErrorAndExactness.Core.CircleAndCube

set_option autoImplicit false

/-! Part II, Theorem II.2 (Exactness = Double Interlace Certificate; Polyhedral Decomposition):
- `thm_II_2_a`: exactness iff some interlace certificate `ω ∈ U_n` is a double root of `p_{il(p)}`,
  and every multiple root of `p_{il(p)}` lies in `U_n`, is an interlace certificate, and has
  multiplicity `2`.
- `thm_II_2_a_cones`: per-cone decomposition `E(n) ∩ C_j`.
- `thm_II_2_b`: polyhedral cone decomposition `E(n) = C_0 ∪ C_{n/2} ∪ ⋃_{r=1}^{m-1} (C_r ∩ H_r)`,
  `C_m ∩ H_m = {0}` for odd `n`, and exact cubical subcomplex identification under `Φ⁻¹`. -/

@[expose] public noncomputable section

namespace MandelRobinsBoundingErrorAndExactness

open Polynomial Real Filter Topology
open scoped Classical

/-! ## Section 1: Exact cubical subcomplex `exactCube n` and complex root multiplicities -/

/-- The exact cubical subcomplex `ℰ_n := F_m ∪ (F_0 if 2 ∣ n) ∪ ⋃_{k=1}^{m-1} R_k ⊆ ∂B_m`. -/
def exactCube (n : ℕ) : Set (Fin (n / 2) → ℝ) :=
  faceFm n ∪ {u | Even n ∧ u ∈ faceF0 n} ∪ ⋃ k ∈ Finset.Ico 1 (n / 2), ridgeR n k

lemma exactCube_subset_cubeB (n : ℕ) : exactCube n ⊆ cubeB n := by
  intro u hu
  rcases hu with (hu1 | hu2) | hu3
  · exact hu1.1
  · exact hu2.2.1
  · simp only [Set.mem_iUnion] at hu3
    rcases hu3 with ⟨k, _, hk⟩
    exact hk.1

lemma exactCube_subset_frontier {n : ℕ} (hn : 2 ≤ n) : exactCube n ⊆ frontier (cubeB n) := by
  intro u hu
  rw [frontier_cubeB_eq hn]
  refine ⟨exactCube_subset_cubeB n hu, ?_⟩
  rcases hu with (⟨_, i, hi1, hi2⟩ | ⟨heven, _, i, hi1, hi2⟩) | hu3
  · refine ⟨i, Or.inr ?_⟩
    have h0 : n / 2 - i.1 - 1 = 0 := by omega
    rw [h0, cosNode_zero]; exact hi2
  · refine ⟨i, Or.inl ?_⟩
    rw [hi1, Nat.sub_zero]
    have hcos : cosNode n (n / 2) = -1 := by
      unfold cosNode
      rcases heven with ⟨k, rfl⟩
      have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have harg : 2 * π * ((k + k) / 2 : ℕ) / ((k + k : ℕ) : ℝ) = π := by
        have hdiv : (k + k) / 2 = k := by omega
        rw [hdiv]; push_cast; field_simp; ring
      rw [harg, Real.cos_pi]
    rw [hcos]; exact hi2
  · simp only [Set.mem_iUnion, Finset.mem_Ico] at hu3
    rcases hu3 with ⟨k, ⟨hk1, hk2⟩, _, hridge⟩
    refine ⟨⟨k, hk2⟩, Or.inl ?_⟩
    exact hridge ⟨k, hk2⟩ (Or.inr rfl)

lemma cosNode_half_of_even {n : ℕ} (hn : 2 ≤ n) (heven : Even n) : cosNode n (n / 2) = -1 := by
  unfold cosNode
  rcases heven with ⟨k, rfl⟩
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have harg : 2 * π * ((k + k) / 2 : ℕ) / ((k + k : ℕ) : ℝ) = π := by
    have hdiv : (k + k) / 2 = k := by omega
    rw [hdiv]; push_cast; field_simp; ring
  rw [harg, Real.cos_pi]

lemma cosNode_half_gt_neg_one_of_odd {n : ℕ} (hn : 2 ≤ n) (hodd : Odd n) :
    -1 < cosNode n (n / 2) := by
  unfold cosNode
  rw [← Real.cos_pi]
  apply Real.strictAntiOn_cos
  · refine ⟨by positivity, ?_⟩
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < n)]
    have : (2 : ℝ) * ((n / 2 : ℕ) : ℝ) ≤ n := by
      exact_mod_cast (show 2 * (n / 2) ≤ n by omega)
    nlinarith [Real.pi_pos]
  · exact ⟨le_of_lt Real.pi_pos, le_rfl⟩
  · rw [div_lt_iff₀ (by positivity : (0 : ℝ) < n)]
    rcases hodd with ⟨k, rfl⟩
    have hdiv : (2 * k + 1) / 2 = k := by omega
    rw [hdiv]; push_cast; nlinarith [Real.pi_pos]

/-- Complex quadratic `X^2 - 2u X + 1` for `u ∈ [-1, 1]` factors into `(X - e^{iθ})(X - e^{-iθ})`. -/
lemma quad_map_complex_factor {u : ℝ} (hu1 : -1 ≤ u) (hu2 : u ≤ 1) :
    let ζ : ℂ := Complex.exp ((Real.arccos u : ℂ) * Complex.I)
    (X ^ 2 - C (2 * u) * X + 1 : ℝ[X]).map (algebraMap ℝ ℂ) =
      (X - C ζ) * (X - C (starRingEnd ℂ ζ)) := by
  intro ζ
  have hsum : ζ + starRingEnd ℂ ζ = ((2 * u : ℝ) : ℂ) := by
    have hconj : starRingEnd ℂ ζ = Complex.exp (-((Real.arccos u : ℂ) * Complex.I)) := by
      dsimp only [ζ]
      rw [← Complex.exp_conj]
      simp [Complex.conj_ofReal]
    rw [hconj]
    apply Complex.ext
    · simp only [ζ, Complex.add_re, Complex.exp_ofReal_mul_I_re, Complex.ofReal_re]
      have hneg : -((Real.arccos u : ℂ) * Complex.I) = ((-Real.arccos u : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [hneg, Complex.exp_ofReal_mul_I_re, Real.cos_neg, Real.cos_arccos hu1 hu2]
      ring
    · simp only [ζ, Complex.add_im, Complex.exp_ofReal_mul_I_im, Complex.ofReal_im]
      have hneg : -((Real.arccos u : ℂ) * Complex.I) = ((-Real.arccos u : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [hneg, Complex.exp_ofReal_mul_I_im, Real.sin_neg]; ring
  have hprod : ζ * starRingEnd ℂ ζ = 1 := by
    have hconj : starRingEnd ℂ ζ = Complex.exp (-((Real.arccos u : ℂ) * Complex.I)) := by
      dsimp only [ζ]; rw [← Complex.exp_conj]; simp [Complex.conj_ofReal]
    rw [hconj, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  simp only [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow,
    Polynomial.map_C, Polynomial.map_X, Polynomial.map_one]
  have halg : (algebraMap ℝ ℂ) (2 * u) = ((2 * u : ℝ) : ℂ) := rfl
  rw [halg, ← hsum]
  calc (X : ℂ[X]) ^ 2 - C (ζ + starRingEnd ℂ ζ) * X + 1
      = (X - C ζ) * (X - C (starRingEnd ℂ ζ)) + (1 - C (ζ * starRingEnd ℂ ζ)) := by
        rw [map_add, map_mul]; ring
    _ = (X - C ζ) * (X - C (starRingEnd ℂ ζ)) := by rw [hprod, map_one, sub_self, add_zero]

/-- Root multiplicity of `w : ℂ` in `(X^2 - 2u X + 1)` for `u ∈ [-1, 1]`. -/
lemma rootMultiplicity_quad_complex {u : ℝ} (hu1 : -1 ≤ u) (hu2 : u ≤ 1) (w : ℂ) :
    rootMultiplicity w ((X ^ 2 - C (2 * u) * X + 1 : ℝ[X]).map (algebraMap ℝ ℂ)) =
      if ‖w‖ = 1 ∧ w.re = u then (if w = 1 ∨ w = -1 then 2 else 1) else 0 := by
  rw [quad_map_complex_factor hu1 hu2]
  set ζ : ℂ := Complex.exp ((Real.arccos u : ℂ) * Complex.I)
  have hne : (X - C ζ : ℂ[X]) * (X - C (starRingEnd ℂ ζ)) ≠ 0 :=
    mul_ne_zero (Polynomial.X_sub_C_ne_zero _) (Polynomial.X_sub_C_ne_zero _)
  rw [Polynomial.rootMultiplicity_mul hne, Polynomial.rootMultiplicity_X_sub_C,
      Polynomial.rootMultiplicity_X_sub_C]
  have hζ_norm : ‖ζ‖ = 1 := Complex.norm_exp_ofReal_mul_I (Real.arccos u)
  have hζ_re : ζ.re = u := by
    dsimp only [ζ]; rw [Complex.exp_ofReal_mul_I_re, Real.cos_arccos hu1 hu2]
  have hζc_norm : ‖starRingEnd ℂ ζ‖ = 1 := by rw [Complex.norm_conj]; exact hζ_norm
  have hζc_re : (starRingEnd ℂ ζ).re = u := by rw [Complex.conj_re]; exact hζ_re
  have hiff_root : (w = ζ ∨ w = starRingEnd ℂ ζ) ↔ ‖w‖ = 1 ∧ w.re = u := by
    constructor
    · rintro (rfl | rfl)
      · exact ⟨hζ_norm, hζ_re⟩
      · exact ⟨hζc_norm, hζc_re⟩
    · rintro ⟨hnorm, hre⟩
      have hsq_w : w.re ^ 2 + w.im ^ 2 = 1 := by
        have h1 := Complex.normSq_eq_norm_sq w
        rw [Complex.normSq_apply, hnorm, one_pow, ← sq, ← sq] at h1
        exact h1
      have hsq_ζ : ζ.re ^ 2 + ζ.im ^ 2 = 1 := by
        have h1 := Complex.normSq_eq_norm_sq ζ
        rw [Complex.normSq_apply, hζ_norm, one_pow, ← sq, ← sq] at h1
        exact h1
      have him_sq : w.im ^ 2 = ζ.im ^ 2 := by
        rw [hre] at hsq_w; rw [hζ_re] at hsq_ζ; linarith
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp him_sq with him | him
      · left; exact Complex.ext (by rw [hre, hζ_re]) him
      · right; exact Complex.ext (by rw [hre, hζc_re]) (by rw [Complex.conj_im, him])
  have heq_iff_pm1 : (ζ = starRingEnd ℂ ζ) ↔ (ζ = 1 ∨ ζ = -1) := by
    constructor
    · intro h
      have him0 : ζ.im = 0 := by
        have := congr_arg Complex.im h; rw [Complex.conj_im] at this; linarith
      have hsq : ζ.re ^ 2 = 1 := by
        have h1 := Complex.normSq_eq_norm_sq ζ
        rw [Complex.normSq_apply, hζ_norm, him0] at h1; nlinarith
      rcases sq_eq_one_iff.mp hsq with h1 | h1
      · left; exact Complex.ext (by simp [h1]) (by simp [him0])
      · right; exact Complex.ext (by simp [h1]) (by simp [him0])
    · rintro (h | h) <;> rw [h] <;> simp
  by_cases hw : ‖w‖ = 1 ∧ w.re = u
  · simp only [hw.1, hw.2, and_self, ↓reduceIte]
    rcases hiff_root.mpr hw with rfl | rfl
    · by_cases hpm : ζ = 1 ∨ ζ = -1
      · have hc := heq_iff_pm1.mpr hpm
        simp only [hpm, ↓reduceIte, ← hc]
      · have hc : ζ ≠ starRingEnd ℂ ζ := mt heq_iff_pm1.mp hpm
        simp only [hpm, ↓reduceIte, hc]
    · by_cases hpm : starRingEnd ℂ ζ = 1 ∨ starRingEnd ℂ ζ = -1
      · have hpm' : ζ = 1 ∨ ζ = -1 := by
          rcases hpm with h | h
          · left; simpa using congr_arg (starRingEnd ℂ) h
          · right; simpa using congr_arg (starRingEnd ℂ) h
        have hc := heq_iff_pm1.mpr hpm'
        rw [← hc]; simp [hpm']
      · have hpm' : ¬ (ζ = 1 ∨ ζ = -1) := by
          intro h; apply hpm; rcases h with h1 | h1 <;> [left; right] <;> simp [h1]
        have hc : ζ ≠ starRingEnd ℂ ζ := mt heq_iff_pm1.mp hpm'
        simp only [hpm, ↓reduceIte, Ne.symm hc]
  · simp only [hw, ↓reduceIte]
    have h1 : w ≠ ζ := fun h => hw (hiff_root.mp (Or.inl h))
    have h2 : w ≠ starRingEnd ℂ ζ := fun h => hw (hiff_root.mp (Or.inr h))
    simp only [h1, h2, ↓reduceIte, add_zero]

lemma rootMultiplicity_X_add_one_pow (w : ℂ) (k : ℕ) :
    rootMultiplicity w ((X + 1 : ℂ[X]) ^ k) = if w = -1 then k else 0 := by
  have hX1 : (X + 1 : ℂ[X]) = X - C (-1 : ℂ) := by simp [sub_neg_eq_add]
  have hne : (X + 1 : ℂ[X]) ≠ 0 := by
    intro h0; have := congr_arg (fun f : ℂ[X] => f.eval 0) h0; simp at this
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Polynomial.rootMultiplicity_mul (mul_ne_zero (pow_ne_zero k hne) hne), ih,
        hX1, Polynomial.rootMultiplicity_X_sub_C]
    by_cases hw : w = -1
    · subst hw; simp
    · simp [hw]

lemma rootMultiplicity_prod_complex {ι : Type*} (s : Finset ι) (f : ι → ℂ[X])
    (hf : ∀ i ∈ s, f i ≠ 0) (w : ℂ) :
    rootMultiplicity w (∏ i ∈ s, f i) = ∑ i ∈ s, rootMultiplicity w (f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    have ha0 : f a ≠ 0 := hf a (Finset.mem_insert_self a s)
    have hs0 : (∏ i ∈ s, f i) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i hi => hf i (Finset.mem_insert_of_mem hi)
    rw [Polynomial.rootMultiplicity_mul (mul_ne_zero ha0 hs0),
        ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

lemma eq_theta_pow_or_conj_of_norm_re {n r : ℕ} (hn : 2 ≤ n) (hr : r ≤ n / 2)
    {w : ℂ} (hnorm : ‖w‖ = 1) (hre : w.re = cosNode n r) :
    w = theta n ^ r ∨ w = theta n ^ (n - r) := by
  have h1 := theta_pow_norm n r
  have h2 := theta_pow_re n r
  have hsq_w : w.re ^ 2 + w.im ^ 2 = 1 := by
    have h := Complex.normSq_eq_norm_sq w
    rw [Complex.normSq_apply, hnorm, one_pow, ← sq, ← sq] at h; exact h
  have hsq_t : (theta n ^ r).re ^ 2 + (theta n ^ r).im ^ 2 = 1 := by
    have h := Complex.normSq_eq_norm_sq (theta n ^ r)
    rw [Complex.normSq_apply, h1, one_pow, ← sq, ← sq] at h; exact h
  have him_sq : w.im ^ 2 = (theta n ^ r).im ^ 2 := by
    rw [hre] at hsq_w; rw [h2] at hsq_t; linarith
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp him_sq with him | him
  · left; exact Complex.ext (by rw [hre, h2]) him
  · right
    rw [← theta_pow_conj (by omega : 0 < n) (by omega : r ≤ n)]
    exact Complex.ext (by rw [Complex.conj_re, hre, h2]) (by rw [Complex.conj_im, him])

/-- Helper: `ω = theta n ^ r` (`r < n`) is an interlace certificate of `p ∈ T(n)` iff
`interlaceFun n (min r (n - r)) p = il n p`. -/
lemma isInterlaceCert_theta_pow_iff {n r : ℕ} (hn : 2 ≤ n) (hr : r ≤ n / 2)
    {p : ℝ[X]} (hp : p ∈ Tspace n) :
    IsInterlaceCert n p (theta n ^ r) ↔ interlaceFun n r p = il n p := by
  unfold IsInterlaceCert interlaceFun
  have hmem : theta n ^ r ∈ unityRoots n := ⟨r, by omega, rfl⟩
  have him : (aeval (theta n ^ r) p).im = 0 := aeval_theta_pow_im_eq_zero hn r hp
  have hreal : aeval (theta n ^ r) p = (((aeval (theta n ^ r) p).re : ℝ) : ℂ) :=
    Complex.ext rfl (by simp [him])
  constructor
  · rintro ⟨_, heq⟩
    have hre := congr_arg Complex.re heq
    rw [hreal] at hre
    simpa [Complex.mul_re, Complex.ofReal_re] using hre
  · intro heq
    refine ⟨hmem, ?_⟩
    rw [hreal, ← heq]
    push_cast; ring

lemma isInterlaceCert_theta_pow_sub_iff {n r : ℕ} (hn : 2 ≤ n) (hr1 : 1 ≤ r) (hr2 : r ≤ n / 2)
    {p : ℝ[X]} (hp : p ∈ Tspace n) :
    IsInterlaceCert n p (theta n ^ (n - r)) ↔ interlaceFun n r p = il n p := by
  have hmem : theta n ^ (n - r) ∈ unityRoots n := ⟨n - r, by omega, rfl⟩
  have hconj : theta n ^ (n - r) = starRingEnd ℂ (theta n ^ r) :=
    (theta_pow_conj (by omega : 0 < n) (by omega : r ≤ n)).symm
  have heval_conj : aeval (theta n ^ (n - r)) p = aeval (theta n ^ r) p := by
    rw [hconj, Polynomial.aeval_conj]
    have him : (aeval (theta n ^ r) p).im = 0 := aeval_theta_pow_im_eq_zero hn r hp
    exact Complex.ext (by simp) (by simp [him])
  unfold IsInterlaceCert
  rw [heval_conj]
  constructor
  · rintro ⟨_, h⟩
    exact (isInterlaceCert_theta_pow_iff hn hr2 hp).mp ⟨⟨r, by omega, rfl⟩, h⟩
  · intro h
    exact ⟨hmem, ((isInterlaceCert_theta_pow_iff hn hr2 hp).mpr h).2⟩

/-- Step 1 of Theorem II.2: complete characterization of all multiple roots of `(Phi n u)_1`
for `u ∈ cubeB n`. -/
lemma rootMultiplicity_Phi_pencil_one {n : ℕ} (hn : 2 ≤ n) {u : Fin (n / 2) → ℝ} (hu : u ∈ cubeB n) :
    let P1 : ℂ[X] := (pencil n (Phi n u) 1).map (algebraMap ℝ ℂ)
    (∀ z : ℂ, 2 ≤ rootMultiplicity z P1 →
      z ∈ unityRoots n ∧ IsInterlaceCert n (Phi n u) z ∧ rootMultiplicity z P1 = 2 ∧
      u ∈ exactCube n) ∧
    (u ∈ exactCube n → ∃ ω : ℂ, IsInterlaceCert n (Phi n u) ω ∧ rootMultiplicity ω P1 = 2) := by
  let m := n / 2
  have hm0 : 0 < m := by omega
  set p := Phi n u
  have hp_T : p ∈ Tspace n := Phi_mem_Tspace hn u
  set P1 : ℂ[X] := (pencil n p 1).map (algebraMap ℝ ℂ)
  have hP1_fac : P1 = (X + 1 : ℂ[X]) ^ (n % 2) *
      ∏ i : Fin m, ((X ^ 2 - C (2 * u i) * X + 1 : ℝ[X]).map (algebraMap ℝ ℂ)) := by
    dsimp only [P1, p]
    rw [pencil_Phi_one, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_add,
        Polynomial.map_X, Polynomial.map_one, Polynomial.map_prod]
  have hquad_ne : ∀ i : Fin m, ((X ^ 2 - C (2 * u i) * X + 1 : ℝ[X]).map (algebraMap ℝ ℂ)) ≠ 0 := by
    intro i h0
    have := congr_arg (fun q : ℂ[X] => q.eval 0) h0
    simp at this
  have hX1_ne : ((X + 1 : ℂ[X]) ^ (n % 2)) ≠ 0 := by
    apply pow_ne_zero; intro h0
    have := congr_arg (fun q : ℂ[X] => q.eval 0) h0; simp at this
  have hprod_ne : (∏ i : Fin m, ((X ^ 2 - C (2 * u i) * X + 1 : ℝ[X]).map (algebraMap ℝ ℂ))) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => hquad_ne i
  have hu_Icc : ∀ i : Fin m, -1 ≤ u i ∧ u i ≤ 1 := fun i => by
    have h1 := (hu i).1
    have h2 := (hu i).2
    exact ⟨le_trans (Real.neg_one_le_cos _) h1, le_trans h2 (Real.cos_le_one _)⟩
  have hmult_eq : ∀ z : ℂ, rootMultiplicity z P1 =
      (if z = -1 then n % 2 else 0) +
      ∑ i : Fin m, (if ‖z‖ = 1 ∧ z.re = u i then (if z = 1 ∨ z = -1 then 2 else 1) else 0) := by
    intro z
    rw [hP1_fac, Polynomial.rootMultiplicity_mul (mul_ne_zero hX1_ne hprod_ne),
        rootMultiplicity_X_add_one_pow,
        rootMultiplicity_prod_complex _ _ (fun i _ => hquad_ne i)]
    congr 1
    refine Finset.sum_congr rfl fun i _ =>
      rootMultiplicity_quad_complex (hu_Icc i).1 (hu_Icc i).2 z
  -- Helper: on `cubeB n`, `u i = u j` with `i < j` forces `j = i + 1` and `u i = u j = cosNode n (m - j)`.
  have hu_eq_pair : ∀ i j : Fin m, i < j → u i = u j →
      j.1 = i.1 + 1 ∧ u i = cosNode n (m - j.1) := by
    intro i j hij heq
    have h1 : u i ≤ cosNode n (m - i.1 - 1) := (hu i).2
    have h2 : cosNode n (m - j.1) ≤ u j := (hu j).1
    have h3 : cosNode n (m - j.1) ≤ cosNode n (m - i.1 - 1) := by linarith
    have hidx_le : m - i.1 - 1 ≤ m - j.1 := by
      by_contra hgt; push Not at hgt
      have := cosNode_strictAnti hn hgt (by omega)
      linarith
    have hj_eq : j.1 = i.1 + 1 := by omega
    have hidx_eq : m - i.1 - 1 = m - j.1 := by omega
    rw [hidx_eq] at h1
    exact ⟨hj_eq, by linarith⟩
  have hface := (thm_II_1 n hn).2.2.2.2 u hu
  have hil_eq_one_of_I : ∀ r ≤ m, interlaceFun n r p = 1 → il n p = 1 := by
    intro r hr hIr
    apply le_antisymm
    · exact (Phi_mem_Istar hn hu).2
    · rw [← hIr]
      exact Finset.le_sup' (fun k => interlaceFun n k p) (Finset.mem_range.mpr (by omega))
  constructor
  · intro z hz2
    rw [hmult_eq z] at hz2
    by_cases hz1 : z = 1
    · subst hz1
      have hne_neg1 : (1 : ℂ) ≠ -1 := by norm_num
      have hother : ∀ i : Fin m, i.1 + 1 ≠ m →
          (if ‖(1 : ℂ)‖ = 1 ∧ (1 : ℂ).re = u i then (if (1 : ℂ) = 1 ∨ (1 : ℂ) = -1 then 2 else 1) else 0) = 0 := by
        intro i hi
        have hlt : u i < 1 := by
          have h1 := (hu i).2
          have h2 : cosNode n (m - i.1 - 1) < cosNode n 0 :=
            cosNode_strictAnti hn (by omega) (by omega)
          rw [cosNode_zero] at h2; linarith
        have hnot : ¬ (‖(1 : ℂ)‖ = 1 ∧ (1 : ℂ).re = u i) := by simp; linarith
        simp only [hnot, ↓reduceIte]
      have hsum_single : ∑ i : Fin m,
          (if ‖(1 : ℂ)‖ = 1 ∧ (1 : ℂ).re = u i then (if (1 : ℂ) = 1 ∨ (1 : ℂ) = -1 then 2 else 1) else 0) =
          (if ‖(1 : ℂ)‖ = 1 ∧ (1 : ℂ).re = u ⟨m - 1, by omega⟩ then 2 else 0) := by
        rw [Finset.sum_eq_single ⟨m - 1, by omega⟩]
        · simp
        · intro i _ hi; exact hother i (fun h => hi (Fin.ext (by dsimp; omega)))
        · intro hnot; exact absurd (Finset.mem_univ _) hnot
      rw [show (if (1 : ℂ) = -1 then n % 2 else 0) = 0 by simp [hne_neg1], zero_add, hsum_single] at hz2
      have hu_last : u ⟨m - 1, by omega⟩ = 1 := by
        by_contra hne
        have hnot : ¬ (‖(1 : ℂ)‖ = 1 ∧ (1 : ℂ).re = u ⟨m - 1, by omega⟩) := by simp; exact Ne.symm hne
        simp only [hnot, ↓reduceIte] at hz2; omega
      have hFm : u ∈ faceFm n := ⟨hu, ⟨m - 1, by omega⟩, by dsimp; omega, hu_last⟩
      have hI0 : interlaceFun n 0 p = 1 := hface.1.mpr ⟨⟨m - 1, by omega⟩, by dsimp; omega, hu_last⟩
      have hil1 : il n p = 1 := hil_eq_one_of_I 0 (Nat.zero_le _) hI0
      have h1_th : (1 : ℂ) = theta n ^ 0 := by simp
      refine ⟨⟨0, by omega, h1_th⟩, ?_, ?_, Or.inl (Or.inl hFm)⟩
      · rw [h1_th]; exact (isInterlaceCert_theta_pow_iff hn (Nat.zero_le _) hp_T).mpr (by rw [hI0, hil1])
      · rw [hmult_eq 1, show (if (1 : ℂ) = -1 then n % 2 else 0) = 0 by simp [hne_neg1], zero_add, hsum_single]
        simp [hu_last]
    · by_cases hzm1 : z = -1
      · subst hzm1
        rcases Nat.even_or_odd n with heven | hodd
        · have hmod0 : n % 2 = 0 := Nat.even_iff.mp heven
          have hother : ∀ i : Fin m, i.1 ≠ 0 →
              (if ‖(-1 : ℂ)‖ = 1 ∧ (-1 : ℂ).re = u i then (if (-1 : ℂ) = 1 ∨ (-1 : ℂ) = -1 then 2 else 1) else 0) = 0 := by
            intro i hi
            have hgt : -1 < u i := by
              have h1 := (hu i).1
              have h2 : cosNode n m < cosNode n (m - i.1) := cosNode_strictAnti hn (by omega) le_rfl
              rw [cosNode_half_of_even hn heven] at h2; linarith
            have hnot : ¬ (‖(-1 : ℂ)‖ = 1 ∧ (-1 : ℂ).re = u i) := by simp; linarith
            simp only [hnot, ↓reduceIte]
          have hsum_single : ∑ i : Fin m,
              (if ‖(-1 : ℂ)‖ = 1 ∧ (-1 : ℂ).re = u i then (if (-1 : ℂ) = 1 ∨ (-1 : ℂ) = -1 then 2 else 1) else 0) =
              (if ‖(-1 : ℂ)‖ = 1 ∧ (-1 : ℂ).re = u ⟨0, hm0⟩ then 2 else 0) := by
            rw [Finset.sum_eq_single ⟨0, hm0⟩]
            · simp
            · intro i _ hi; exact hother i (fun h => hi (Fin.ext h))
            · intro hnot; exact absurd (Finset.mem_univ _) hnot
          rw [show (if (-1 : ℂ) = -1 then n % 2 else 0) = 0 by simp [hmod0], zero_add, hsum_single] at hz2
          have hu_first : u ⟨0, hm0⟩ = -1 := by
            by_contra hne
            have hnot : ¬ (‖(-1 : ℂ)‖ = 1 ∧ (-1 : ℂ).re = u ⟨0, hm0⟩) := by simp; exact Ne.symm hne
            simp only [hnot, ↓reduceIte] at hz2; omega
          have hF0 : u ∈ faceF0 n := ⟨hu, ⟨0, hm0⟩, rfl, hu_first⟩
          have hIm : interlaceFun n m p = 1 :=
            hface.2.1.mpr ⟨⟨0, hm0⟩, rfl, by rw [cosNode_half_of_even hn heven, hu_first]⟩
          have hil1 : il n p = 1 := hil_eq_one_of_I m le_rfl hIm
          have hm1_th : (-1 : ℂ) = theta n ^ m := by
            rw [theta_pow_eq]
            rcases heven with ⟨k, hk⟩
            have harg : (2 * π * (m : ℕ) / (n : ℝ)) = π := by
              have hdiv : m = k := by dsimp only [m]; omega
              have hn_eq : (n : ℝ) = 2 * (k : ℝ) := by exact_mod_cast (by omega : n = 2 * k)
              have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
              rw [hdiv, hn_eq]; field_simp
            rw [harg]; exact Complex.exp_pi_mul_I.symm
          refine ⟨⟨m, by omega, hm1_th⟩, ?_, ?_, Or.inl (Or.inr ⟨heven, hF0⟩)⟩
          · rw [hm1_th]; exact (isInterlaceCert_theta_pow_iff hn le_rfl hp_T).mpr (by rw [hIm, hil1])
          · rw [hmult_eq (-1), show (if (-1 : ℂ) = -1 then n % 2 else 0) = 0 by simp [hmod0], zero_add, hsum_single]
            simp [hu_first]
        · -- Odd `n`: every `u i ≥ cosNode n m > -1`, so sum is 0 and multiplicity is `n % 2 = 1 < 2`, contradiction!
          have hmod1 : n % 2 = 1 := Nat.odd_iff.mp hodd
          have hsum0 : ∑ i : Fin m,
              (if ‖(-1 : ℂ)‖ = 1 ∧ (-1 : ℂ).re = u i then (if (-1 : ℂ) = 1 ∨ (-1 : ℂ) = -1 then 2 else 1) else 0) = 0 := by
            apply Finset.sum_eq_zero; intro i _
            have h1 := (hu i).1
            have h2 : cosNode n m ≤ cosNode n (m - i.1) := cosNode_antitone hn (by omega) le_rfl
            have h3 := cosNode_half_gt_neg_one_of_odd hn hodd
            have hnot : ¬ (‖(-1 : ℂ)‖ = 1 ∧ (-1 : ℂ).re = u i) := by simp; linarith
            simp only [hnot, ↓reduceIte]
          rw [show (if (-1 : ℂ) = -1 then n % 2 else 0) = 1 by simp [hmod1], hsum0, add_zero] at hz2
          omega
      · -- `z ≠ 1 ∧ z ≠ -1`: each `i` contributes at most `1`, so at least two indices match `z.re`!
        have hnpm : ¬ (z = 1 ∨ z = -1) := fun h => h.elim hz1 hzm1
        have hsum_card : (Finset.univ.filter (fun i : Fin m => ‖z‖ = 1 ∧ z.re = u i)).card =
            ∑ i : Fin m, (if ‖z‖ = 1 ∧ z.re = u i then (if z = 1 ∨ z = -1 then 2 else 1) else 0) := by
          rw [Finset.card_filter]
          exact Finset.sum_congr rfl fun i _ => by simp only [hnpm, ↓reduceIte]
        rw [show (if z = -1 then n % 2 else 0) = 0 by simp [hzm1], zero_add, ← hsum_card] at hz2
        obtain ⟨i₁, hi₁, i₂, hi₂, hine⟩ := Finset.one_lt_card.mp
          (show 1 < (Finset.univ.filter (fun i : Fin m => ‖z‖ = 1 ∧ z.re = u i)).card by omega)
        have hnorm : ‖z‖ = 1 := (Finset.mem_filter.mp hi₁).2.1
        have hre1 : z.re = u i₁ := (Finset.mem_filter.mp hi₁).2.2
        have hre2 : z.re = u i₂ := (Finset.mem_filter.mp hi₂).2.2
        wlog hlt12 : i₁ < i₂ generalizing i₁ i₂
        · exact this i₂ hi₂ i₁ hi₁ (Ne.symm hine) hre2 hre1
            (lt_of_le_of_ne (le_of_not_gt hlt12) (Ne.symm hine))
        obtain ⟨hi2_eq, hu1_eq⟩ := hu_eq_pair i₁ i₂ hlt12 (by linarith)
        set k : ℕ := i₂.1
        have hk1 : 1 ≤ k := by omega
        have hk2 : k < m := i₂.2
        set r : ℕ := m - k
        have hr1 : 1 ≤ r := by omega
        have hr2 : r < m := by omega
        have hridge : u ∈ ridgeR n k := by
          refine ⟨hu, fun i hi => ?_⟩
          rcases hi with h | h
          · have : i = i₁ := by ext; omega
            rw [this, hu1_eq]
          · have : i = i₂ := by ext; omega
            rw [this, ← hre2, hre1, hu1_eq]
        -- Show ONLY `i₁` and `i₂` are in the filter (so multiplicity = 2)!
        have hfilt_eq : Finset.univ.filter (fun i : Fin m => ‖z‖ = 1 ∧ z.re = u i) = {i₁, i₂} := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨_, hre_i⟩
            by_cases hlt : i < i₁
            · exfalso
              have := (hu_eq_pair i i₂ (lt_trans hlt hlt12) (by linarith)).1
              omega
            · by_cases hgt : i₂ < i
              · exfalso
                have := (hu_eq_pair i₁ i (lt_trans hlt12 hgt) (by linarith)).1
                omega
              · have : i.1 = i₁.1 ∨ i.1 = i₂.1 := by omega
                rcases this with h | h <;> [left; right] <;> exact Fin.ext h
          · rintro (rfl | rfl)
            · exact ⟨hnorm, hre1⟩
            · exact ⟨hnorm, hre2⟩
        have hIr : interlaceFun n r p = 1 :=
          (hface.2.2 r hr1 hr2).mpr ⟨i₂, Or.inr (by omega), by rw [← hre2, hre1, hu1_eq]⟩
        have hil1 : il n p = 1 := hil_eq_one_of_I r (by omega) hIr
        have hz_re_cos : z.re = cosNode n r := by rw [hre1, hu1_eq]
        have hz_or := eq_theta_pow_or_conj_of_norm_re hn (by omega : r ≤ m) hnorm hz_re_cos
        have hmult2 : rootMultiplicity z P1 = 2 := by
          rw [hmult_eq z, show (if z = -1 then n % 2 else 0) = 0 by simp [hzm1], zero_add,
              ← hsum_card, hfilt_eq, Finset.card_pair hine]
        have hcube : u ∈ exactCube n := Or.inr (Set.mem_iUnion.mpr ⟨k, Set.mem_iUnion.mpr
          ⟨Finset.mem_Ico.mpr ⟨hk1, hk2⟩, hridge⟩⟩)
        rcases hz_or with rfl | rfl
        · exact ⟨⟨r, by omega, rfl⟩,
            (isInterlaceCert_theta_pow_iff hn (by omega) hp_T).mpr (by rw [hIr, hil1]), hmult2, hcube⟩
        · exact ⟨⟨n - r, by omega, rfl⟩,
            (isInterlaceCert_theta_pow_sub_iff hn hr1 (by omega) hp_T).mpr (by rw [hIr, hil1]), hmult2, hcube⟩
  · -- Converse: `u ∈ exactCube n → ∃ ω, IsInterlaceCert n p ω ∧ rootMultiplicity ω P1 = 2`
    intro hu_ex
    rcases hu_ex with (⟨_, i, hi1, hi2⟩ | ⟨heven, _, i, hi1, hi2⟩) | hu3
    · refine ⟨1, ?_, ?_⟩
      · have hI0 : interlaceFun n 0 p = 1 := hface.1.mpr ⟨i, hi1, hi2⟩
        have hil1 : il n p = 1 := hil_eq_one_of_I 0 (Nat.zero_le _) hI0
        have h1_th : (1 : ℂ) = theta n ^ 0 := by simp
        rw [h1_th]; exact (isInterlaceCert_theta_pow_iff hn (Nat.zero_le _) hp_T).mpr (by rw [hI0, hil1])
      · rw [hmult_eq 1]
        have hne_neg1 : (1 : ℂ) ≠ -1 := by norm_num
        simp only [hne_neg1, ↓reduceIte, zero_add]
        rw [Finset.sum_eq_single i]
        · simp [hi2]
        · intro j _ hji
          have hlt : u j < 1 := by
            have h1 := (hu j).2
            have h2 : cosNode n (m - j.1 - 1) < cosNode n 0 :=
              cosNode_strictAnti hn (by have := j.2; omega) (by omega)
            rw [cosNode_zero] at h2; linarith
          have hnot : ¬ (‖(1 : ℂ)‖ = 1 ∧ (1 : ℂ).re = u j) := by simp; linarith
          simp only [hnot, ↓reduceIte]
        · intro hnot; exact absurd (Finset.mem_univ _) hnot
    · refine ⟨-1, ?_, ?_⟩
      · have hIm : interlaceFun n m p = 1 :=
          hface.2.1.mpr ⟨i, hi1, by rw [cosNode_half_of_even hn heven, hi2]⟩
        have hil1 : il n p = 1 := hil_eq_one_of_I m le_rfl hIm
        have hm1_th : (-1 : ℂ) = theta n ^ m := by
          rw [theta_pow_eq]
          rcases heven with ⟨k, hk⟩
          have harg : (2 * π * (m : ℕ) / (n : ℝ)) = π := by
            have hdiv : m = k := by dsimp only [m]; omega
            have hn_eq : (n : ℝ) = 2 * (k : ℝ) := by exact_mod_cast (by omega : n = 2 * k)
            have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
            rw [hdiv, hn_eq]; field_simp
          rw [harg]; exact Complex.exp_pi_mul_I.symm
        rw [hm1_th]; exact (isInterlaceCert_theta_pow_iff hn le_rfl hp_T).mpr (by rw [hIm, hil1])
      · rw [hmult_eq (-1)]
        have hmod0 : n % 2 = 0 := Nat.even_iff.mp heven
        simp only [↓reduceIte, hmod0, zero_add]
        rw [Finset.sum_eq_single i]
        · simp [hi2]
        · intro j _ hji
          have hgt : -1 < u j := by
            have h1 := (hu j).1
            have h2 : cosNode n m < cosNode n (m - j.1) :=
              cosNode_strictAnti hn (by have := j.2; omega) le_rfl
            rw [cosNode_half_of_even hn heven] at h2; linarith
          have hnot : ¬ (‖(-1 : ℂ)‖ = 1 ∧ (-1 : ℂ).re = u j) := by simp; linarith
          simp only [hnot, ↓reduceIte]
        · intro hnot; exact absurd (Finset.mem_univ _) hnot
    · simp only [Set.mem_iUnion, Finset.mem_Ico] at hu3
      rcases hu3 with ⟨k, ⟨hk1, hk2⟩, _, hridge⟩
      set r : ℕ := m - k
      have hr1 : 1 ≤ r := by omega
      have hr2 : r < m := by omega
      set ω : ℂ := theta n ^ r
      have hω_re : ω.re = cosNode n r := theta_pow_re n r
      have hω_norm : ‖ω‖ = 1 := theta_pow_norm n r
      have hω_ne1 : ω ≠ 1 := theta_pow_ne_one hr1 (by omega)
      have hω_nem1 : ω ≠ -1 := by
        intro h
        have hre := congr_arg Complex.re h
        rw [hω_re] at hre; simp at hre
        have hlt : cosNode n m < cosNode n r := cosNode_strictAnti hn hr2 le_rfl
        unfold cosNode at hlt hre
        linarith [Real.neg_one_le_cos (2 * π * (m : ℕ) / (n : ℝ))]
      have hIr : interlaceFun n r p = 1 :=
        (hface.2.2 r hr1 hr2).mpr ⟨⟨k, hk2⟩, Or.inr (by dsimp; omega), hridge ⟨k, hk2⟩ (Or.inr rfl)⟩
      have hil1 : il n p = 1 := hil_eq_one_of_I r (by omega) hIr
      refine ⟨ω, (isInterlaceCert_theta_pow_iff hn (by omega) hp_T).mpr (by rw [hIr, hil1]), ?_⟩
      rw [hmult_eq ω]
      have hnpm : ¬ (ω = 1 ∨ ω = -1) := fun h => h.elim hω_ne1 hω_nem1
      have hsum_card : (Finset.univ.filter (fun i : Fin m => ‖ω‖ = 1 ∧ ω.re = u i)).card =
          ∑ i : Fin m, (if ‖ω‖ = 1 ∧ ω.re = u i then (if ω = 1 ∨ ω = -1 then 2 else 1) else 0) := by
        rw [Finset.card_filter]
        exact Finset.sum_congr rfl fun i _ => by simp only [hnpm, ↓reduceIte]
      rw [show (if ω = -1 then n % 2 else 0) = 0 by simp [hω_nem1], zero_add, ← hsum_card]
      let i₁ : Fin m := ⟨k - 1, by omega⟩
      let i₂ : Fin m := ⟨k, hk2⟩
      have hine : i₁ ≠ i₂ := fun h => by have := congr_arg Fin.val h; dsimp [i₁, i₂] at this; omega
      have hfilt_eq : Finset.univ.filter (fun i : Fin m => ‖ω‖ = 1 ∧ ω.re = u i) = {i₁, i₂} := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨_, hre_i⟩
          by_cases hlt : i.1 < k - 1
          · exfalso
            have h1 : u i ≤ cosNode n (m - i.1 - 1) := (hu i).2
            have h2 : cosNode n (m - i.1 - 1) < cosNode n r := cosNode_strictAnti hn (by omega) (by omega)
            linarith
          · by_cases hgt : k < i.1
            · exfalso
              have h1 : cosNode n (m - i.1) ≤ u i := (hu i).1
              have h2 : cosNode n r < cosNode n (m - i.1) := cosNode_strictAnti hn (by omega) (by omega)
              linarith
            · have : i.1 = k - 1 ∨ i.1 = k := by omega
              rcases this with h | h <;> [left; right] <;> exact Fin.ext h
        · rintro (rfl | rfl)
          · exact ⟨hω_norm, by rw [hω_re, hridge i₁ (Or.inl (by dsimp [i₁]; omega))]⟩
          · exact ⟨hω_norm, by rw [hω_re, hridge i₂ (Or.inr rfl)]⟩
      rw [hfilt_eq, Finset.card_pair hine]

/-! ## Section 2: Steps 2 & 3 — `Phi n u ∈ exactSet n ↔ u ∈ exactCube n` (for `u ∈ frontier (cubeB n)`) -/

lemma coeff_comp_neg_X (f : ℝ[X]) (j : ℕ) :
    (f.comp (-X)).coeff j = (-1 : ℝ) ^ j * f.coeff j := by
  induction f using Polynomial.induction_on' generalizing j with
  | add p q ihp ihq =>
    rw [Polynomial.add_comp, coeff_add, coeff_add, ihp, ihq]; ring
  | monomial n a =>
    rw [Polynomial.monomial_comp, show (-X : ℝ[X]) = C (-1 : ℝ) * X by simp,
        mul_pow, ← C_pow, coeff_C_mul, coeff_C_mul, coeff_X_pow]
    by_cases h : j = n
    · subst h; simp; ring
    · simp [Polynomial.coeff_monomial, h, Ne.symm h]

lemma pencil_leadingCoeff_eq {n : ℕ} (hn : 2 ≤ n) {p : ℝ[X]} (hp : p ∈ Tspace n)
    {α : ℝ} (hα : α ≠ 0) : (pencil n p α).leadingCoeff = α := by
  unfold pencil
  have h1 : (1 : ℝ[X]).natDegree < (X ^ n : ℝ[X]).natDegree := by
    rw [natDegree_one, natDegree_X_pow]; omega
  have hxn1_deg : (X ^ n + 1 : ℝ[X]).natDegree = n := by
    rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt h1, Polynomial.natDegree_X_pow]
  have hxn1_lc : (X ^ n + 1 : ℝ[X]).leadingCoeff = 1 := by
    rw [add_comm, Polynomial.leadingCoeff_add_of_degree_lt (Polynomial.degree_lt_degree h1),
        Polynomial.leadingCoeff_X_pow]
  have hxn_deg : (C α * (X ^ n + 1 : ℝ[X])).natDegree = n := by
    rw [Polynomial.natDegree_C_mul hα, hxn1_deg]
  have hp_lt : p.natDegree < (C α * (X ^ n + 1 : ℝ[X])).natDegree := by
    rw [hxn_deg]; exact Tspace_natDegree_lt (by omega) hp
  rw [add_comm, Polynomial.leadingCoeff_add_of_degree_lt (Polynomial.degree_lt_degree hp_lt),
      leadingCoeff_mul, leadingCoeff_C, hxn1_lc, mul_one]

/-- Step 2 of Theorem II.2 (using root-tuple compactness instead of Rouché):
for `u ∈ exactCube n`, `cn n (Phi n u) = 1 = il n (Phi n u)`. -/
lemma cn_eq_one_of_mem_exactCube {n : ℕ} (hn : 2 ≤ n) {u : Fin (n / 2) → ℝ}
    (hu : u ∈ exactCube n) : cn n (Phi n u) = 1 := by
  let m := n / 2
  have hm0 : 0 < m := by omega
  have huB : u ∈ cubeB n := exactCube_subset_cubeB n hu
  set p := Phi n u
  have hp_T : p ∈ Tspace n := Phi_mem_Tspace hn u
  have hil1 : il n p = 1 := by
    have hbdry : p ∈ IstarBdry n := by
      rw [← (thm_II_1 n hn).2.2.1]
      exact ⟨u, exactCube_subset_frontier hn hu, rfl⟩
    rw [(thm_II_1 n hn).2.2.2.1] at hbdry
    exact hbdry.2
  have hp0 : p ≠ 0 := by
    intro h0; rw [h0, (def_cn_il_be n hn).2.1] at hil1; norm_num at hil1
  have hcn_le : cn n p ≤ 1 := by rw [← hil1]; exact ((def_cn_il_be n hn).2.2.1 p hp_T hp0).2.1
  have hcn_pos : 0 < cn n p := ((def_cn_il_be n hn).2.2.1 p hp_T hp0).1
  apply le_antisymm hcn_le
  by_contra hlt; push Not at hlt
  have hcr_all : ∀ α : ℝ, cn n p < α → α < 1 → CircleRooted (pencil n p α) :=
    fun α hα _ => circleRooted_pencil_of_ge_cn hn hp_T hp0 (le_of_lt hα)
  rcases hu with (⟨_, i, hi1, hi2⟩ | ⟨heven, _, i, hi1, hi2⟩) | hu3
  · set α : ℝ := (cn n p + 1) / 2
    have hα_pos : 0 < α := by dsimp only [α]; linarith
    have hα_lt1 : α < 1 := by dsimp only [α]; linarith
    have hcr := hcr_all α (by dsimp only [α]; linarith) hα_lt1
    have hp1_1 : (pencil n p 1).eval 1 = 0 := by
      dsimp only [p]; rw [pencil_Phi_one, eval_mul, eval_prod]
      rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi2]; ring), mul_zero]
    have hpα_1 : (pencil n p α).eval 1 < 0 := by
      have hdiff : pencil n p α = pencil n p 1 - C (1 - α) * (X ^ n + 1) := by
        unfold pencil; rw [map_sub, map_one]; ring
      rw [hdiff, eval_sub, eval_mul, eval_C, eval_add, eval_pow, eval_X, eval_one, one_pow, hp1_1]
      linarith
    have hdeg_α : (pencil n p α).natDegree = n := def_pencil_degree n hn p hp_T α (ne_of_gt hα_pos)
    have hlc_α : (pencil n p α).leadingCoeff = α := pencil_leadingCoeff_eq hn hp_T (ne_of_gt hα_pos)
    have hlt_top : Tendsto (fun x : ℝ => (pencil n p α).eval x) atTop atTop :=
      Polynomial.tendsto_atTop_of_leadingCoeff_nonneg (pencil n p α)
        (by rw [Polynomial.degree_eq_natDegree (by intro h0; rw [h0, leadingCoeff_zero] at hlc_α; linarith), hdeg_α]; exact_mod_cast (by omega : 1 ≤ n))
        (by rw [hlc_α]; exact le_of_lt hα_pos)
    obtain ⟨M, hM_gt1, hM_pos⟩ : ∃ M : ℝ, 1 < M ∧ 0 < (pencil n p α).eval M := by
      have h1 := (tendsto_atTop.mp hlt_top) 1
      rw [Filter.eventually_atTop] at h1
      rcases h1 with ⟨B, hB⟩
      exact ⟨max 2 B, by linarith [le_max_left (2 : ℝ) B], by linarith [hB (max 2 B) (le_max_right 2 B)]⟩
    have h0_mem : (0 : ℝ) ∈ Set.Ioo ((pencil n p α).eval 1) ((pencil n p α).eval M) := ⟨hpα_1, hM_pos⟩
    obtain ⟨x, hx_Ioo, hx_root⟩ := intermediate_value_Ioo (le_of_lt hM_gt1) (pencil n p α).continuous.continuousOn h0_mem
    dsimp only at hx_root
    have hroot_c : aeval (x : ℂ) (pencil n p α) = 0 := by
      change aeval (algebraMap ℝ ℂ x) (pencil n p α) = 0
      rw [Polynomial.aeval_algebraMap_apply]
      change algebraMap ℝ ℂ ((pencil n p α).eval x) = 0
      rw [hx_root, map_zero]
    have hnorm := hcr (x : ℂ) hroot_c
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith [hx_Ioo.1])] at hnorm
    linarith [hx_Ioo.1]
  · set α : ℝ := (cn n p + 1) / 2
    have hα_pos : 0 < α := by dsimp only [α]; linarith
    have hα_lt1 : α < 1 := by dsimp only [α]; linarith
    have hcr := hcr_all α (by dsimp only [α]; linarith) hα_lt1
    have hp1_m1 : (pencil n p 1).eval (-1) = 0 := by
      dsimp only [p]; rw [pencil_Phi_one, eval_mul, eval_prod]
      rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi2]; ring), mul_zero]
    have hpα_m1 : (pencil n p α).eval (-1) < 0 := by
      have hdiff : pencil n p α = pencil n p 1 - C (1 - α) * (X ^ n + 1) := by
        unfold pencil; rw [map_sub, map_one]; ring
      rw [hdiff, eval_sub, eval_mul, eval_C, eval_add, eval_pow, eval_X, eval_one,
          heven.neg_one_pow, hp1_m1]
      linarith
    set q : ℝ[X] := (pencil n p α).comp (-X)
    have hq_eval : ∀ x : ℝ, q.eval x = (pencil n p α).eval (-x) := fun x => by
      dsimp only [q]; rw [Polynomial.eval_comp, eval_neg, eval_X]
    have hdeg_α : (pencil n p α).natDegree = n := def_pencil_degree n hn p hp_T α (ne_of_gt hα_pos)
    have hlc_α : (pencil n p α).leadingCoeff = α := pencil_leadingCoeff_eq hn hp_T (ne_of_gt hα_pos)
    have hq_deg : q.natDegree = n := by
      dsimp only [q]; rw [Polynomial.natDegree_comp, Polynomial.natDegree_neg, Polynomial.natDegree_X, mul_one, hdeg_α]
    have hq_lc : q.leadingCoeff = α := by
      have h1 : q.coeff n = (-1 : ℝ) ^ n * (pencil n p α).coeff n := coeff_comp_neg_X _ n
      rw [Polynomial.leadingCoeff, hq_deg, h1, heven.neg_one_pow, one_mul]
      have h2 : (pencil n p α).coeff n = (pencil n p α).leadingCoeff := by
        rw [Polynomial.leadingCoeff, hdeg_α]
      rw [h2, hlc_α]
    have hlt_top : Tendsto (fun x : ℝ => q.eval x) atTop atTop :=
      Polynomial.tendsto_atTop_of_leadingCoeff_nonneg q
        (by rw [Polynomial.degree_eq_natDegree (by intro h0; rw [h0, leadingCoeff_zero] at hq_lc; linarith), hq_deg]; exact_mod_cast (by omega : 1 ≤ n))
        (by rw [hq_lc]; exact le_of_lt hα_pos)
    obtain ⟨M, hM_gt1, hM_pos⟩ : ∃ M : ℝ, 1 < M ∧ 0 < q.eval M := by
      have h1 := (tendsto_atTop.mp hlt_top) 1
      rw [Filter.eventually_atTop] at h1
      rcases h1 with ⟨B, hB⟩
      exact ⟨max 2 B, by linarith [le_max_left (2 : ℝ) B], by linarith [hB (max 2 B) (le_max_right 2 B)]⟩
    have h0_mem : (0 : ℝ) ∈ Set.Ioo (q.eval 1) (q.eval M) := ⟨by rw [hq_eval]; exact hpα_m1, hM_pos⟩
    obtain ⟨x, hx_Ioo, hx_root⟩ := intermediate_value_Ioo (le_of_lt hM_gt1) q.continuous.continuousOn h0_mem
    dsimp only at hx_root
    rw [hq_eval] at hx_root
    have hroot_c : aeval ((-x : ℝ) : ℂ) (pencil n p α) = 0 := by
      change aeval (algebraMap ℝ ℂ (-x)) (pencil n p α) = 0
      rw [Polynomial.aeval_algebraMap_apply]
      change algebraMap ℝ ℂ ((pencil n p α).eval (-x)) = 0
      rw [hx_root, map_zero]
    have hnorm := hcr ((-x : ℝ) : ℂ) hroot_c
    rw [Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_pos (by linarith [hx_Ioo.1])] at hnorm
    linarith [hx_Ioo.1]
  · simp only [Set.mem_iUnion, Finset.mem_Ico] at hu3
    rcases hu3 with ⟨k, ⟨hk1, hk2⟩, _, hridge⟩
    set r : ℕ := m - k
    have hr1 : 1 ≤ r := by omega
    have hr2 : r < m := by omega
    set vr : ℝ := cosNode n r
    let i1 : Fin m := ⟨k - 1, by omega⟩
    let i2 : Fin m := ⟨k, hk2⟩
    have hi12 : i1 ≠ i2 := fun h => by have := congr_arg Fin.val h; dsimp [i1, i2] at this; omega
    have hu1 : u i1 = vr := hridge i1 (Or.inl (by dsimp [i1]; omega))
    have hu2 : u i2 = vr := hridge i2 (Or.inr rfl)
    set h : ℝ[X] := ∏ j ∈ (Finset.univ.erase i1).erase i2, (X - C (u j))
    have hQ1_eq : Dn n + cosPoly n p = C ((2 : ℝ) ^ m) * ((X - C vr) ^ 2 * h) := by
      dsimp only [p]; rw [cosPoly_Phi hn u]
      have hsplit : ∏ j : Fin m, (X - C (u j) : ℝ[X]) = (X - C vr) ^ 2 * h := by
        dsimp only [h]
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i1)]
        have hi2_mem : i2 ∈ (Finset.univ : Finset (Fin m)).erase i1 :=
          Finset.mem_erase.mpr ⟨Ne.symm hi12, Finset.mem_univ i2⟩
        rw [← Finset.mul_prod_erase _ _ hi2_mem, hu1, hu2]; ring
      rw [← hsplit]; ring
    set s : ℝ := (-1 : ℝ) ^ (r - 1)
    have hs_Dn_neg : s * (Dn n).eval vr < 0 := by
      have hpos := Dn_eval_cosNode_sign hn (by omega : r ≤ m)
      have hpow : (-1 : ℝ) ^ r = -s := by
        dsimp only [s]
        conv_lhs => rw [show r = (r - 1) + 1 by omega]
        rw [pow_succ]; ring
      rw [hpow] at hpos; dsimp only [vr]; linarith
    have hs_h_pos : 0 < s * h.eval vr := by
      dsimp only [h]; rw [eval_prod]
      have hrew : s * ∏ j ∈ (Finset.univ.erase i1).erase i2, (vr - u j) =
          ∏ j ∈ (Finset.univ.erase i1).erase i2, (if j.1 < k - 1 then vr - u j else u j - vr) := by
        have hneg_card : (((Finset.univ.erase i1).erase i2).filter (fun j : Fin m => ¬ j.1 < k - 1)).card = r - 1 := by
          have hbij : (((Finset.univ.erase i1).erase i2).filter (fun j : Fin m => ¬ j.1 < k - 1)) =
              (Finset.Ico (k + 1) m).attach.image (fun x => ⟨x.1, (Finset.mem_Ico.mp x.2).2⟩) := by
            have hi1_val : i1.1 = k - 1 := rfl
            have hi2_val : i2.1 = k := rfl
            ext j
            simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true,
              Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists, Finset.mem_Ico,
              Fin.ext_iff]
            constructor
            · rintro ⟨⟨hj2, hj1⟩, hjge⟩
              exact ⟨j.1, ⟨by omega, j.2⟩, rfl⟩
            · rintro ⟨x, ⟨hx1, hx2⟩, hxj⟩
              have hxj' : x = j.1 := hxj
              refine ⟨⟨?_, ?_⟩, ?_⟩ <;> omega
          rw [hbij, Finset.card_image_of_injective _ (fun a b hab => Subtype.ext (by simpa [Fin.ext_iff] using hab)),
              Finset.card_attach, Nat.card_Ico]; omega
        have h1 : ∏ j ∈ ((Finset.univ.erase i1).erase i2).filter (fun j : Fin m => j.1 < k - 1),
            (if j.1 < k - 1 then vr - u j else u j - vr) =
            ∏ j ∈ ((Finset.univ.erase i1).erase i2).filter (fun j : Fin m => j.1 < k - 1), (vr - u j) :=
          Finset.prod_congr rfl fun j hj => by simp only [(Finset.mem_filter.mp hj).2, ↓reduceIte]
        have h2 : ∏ j ∈ ((Finset.univ.erase i1).erase i2).filter (fun j : Fin m => ¬ j.1 < k - 1),
            (if j.1 < k - 1 then vr - u j else u j - vr) =
            s * ∏ j ∈ ((Finset.univ.erase i1).erase i2).filter (fun j : Fin m => ¬ j.1 < k - 1), (vr - u j) := by
          calc ∏ j ∈ ((Finset.univ.erase i1).erase i2).filter (fun j : Fin m => ¬ j.1 < k - 1),
                (if j.1 < k - 1 then vr - u j else u j - vr)
              = ∏ j ∈ ((Finset.univ.erase i1).erase i2).filter (fun j : Fin m => ¬ j.1 < k - 1),
                  ((-1 : ℝ) * (vr - u j)) :=
                Finset.prod_congr rfl fun j hj => by
                  simp only [(Finset.mem_filter.mp hj).2, ↓reduceIte]; ring
            _ = (-1 : ℝ) ^ (((Finset.univ.erase i1).erase i2).filter (fun j : Fin m => ¬ j.1 < k - 1)).card *
                ∏ j ∈ ((Finset.univ.erase i1).erase i2).filter (fun j : Fin m => ¬ j.1 < k - 1), (vr - u j) := by
                rw [Finset.prod_mul_distrib, Finset.prod_const]
            _ = s * ∏ j ∈ ((Finset.univ.erase i1).erase i2).filter (fun j : Fin m => ¬ j.1 < k - 1), (vr - u j) := by
                rw [hneg_card]
        symm
        rw [← Finset.prod_filter_mul_prod_filter_not ((Finset.univ.erase i1).erase i2) (fun j : Fin m => j.1 < k - 1),
            h1, h2]
        have hmul_back := Finset.prod_filter_mul_prod_filter_not
          ((Finset.univ.erase i1).erase i2) (fun j : Fin m => j.1 < k - 1) (fun j => vr - u j)
        rw [← hmul_back]; ring
      have heval_rew : ∏ j ∈ (Finset.univ.erase i1).erase i2, (X - C (u j) : ℝ[X]).eval vr =
          ∏ j ∈ (Finset.univ.erase i1).erase i2, (vr - u j) :=
        Finset.prod_congr rfl fun j _ => by simp
      rw [heval_rew, hrew]
      apply Finset.prod_pos
      intro j hj
      have hj2 : j ≠ i2 := (Finset.mem_erase.mp hj).1
      have hj1 : j ≠ i1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
      split_ifs with hlt_j
      · have hle : u j ≤ cosNode n (m - j.1 - 1) := (huB j).2
        have hlt_c : cosNode n (m - j.1 - 1) < vr := cosNode_strictAnti hn (by omega) (by omega)
        linarith
      · have hge_k1 : k + 1 ≤ j.1 := by
          have : j.1 ≠ k - 1 := fun h' => hj1 (Fin.ext h')
          have : j.1 ≠ k := fun h' => hj2 (Fin.ext h')
          omega
        have hle : cosNode n (m - j.1) ≤ u j := (huB j).1
        have hlt_c : vr < cosNode n (m - j.1) := cosNode_strictAnti hn (by omega) (by omega)
        linarith
    -- Pick `δ > 0` so `s * h(x) > 0` and `s * Dn(x) < 0` on `[vr - δ, vr + δ]`!
    have hcont_h : Continuous (fun x : ℝ => s * h.eval x) := continuous_const.mul h.continuous
    have hcont_Dn : Continuous (fun x : ℝ => s * (Dn n).eval x) := continuous_const.mul (Dn n).continuous
    have hnhds : ∀ᶠ x in 𝓝 vr, 0 < s * h.eval x ∧ s * (Dn n).eval x < 0 :=
      (hcont_h.continuousAt.eventually (lt_mem_nhds hs_h_pos)).and
        (hcont_Dn.continuousAt.eventually (gt_mem_nhds hs_Dn_neg))
    obtain ⟨δ, hδ_pos, hδ_prop⟩ := Metric.eventually_nhds_iff.mp hnhds
    -- Therefore for ANY `α ∈ (0, 1)` and `x` with `|x - vr| < δ`, `(C α * Dn n + cosPoly n p).eval x ≠ 0`!
    have hno_root : ∀ α x : ℝ, 0 < α → α < 1 → |x - vr| < δ → (C α * Dn n + cosPoly n p).eval x ≠ 0 := by
      intro α x _ hα_lt1 hx_dist
      have hprop := hδ_prop (by rw [Real.dist_eq]; exact hx_dist)
      have heq : C α * Dn n + cosPoly n p = (Dn n + cosPoly n p) - C (1 - α) * Dn n := by
        rw [map_sub, map_one]; ring
      intro h0
      have hmul : s * (C α * Dn n + cosPoly n p).eval x = 0 := by rw [h0, mul_zero]
      rw [heq, hQ1_eq] at hmul
      simp only [eval_sub, eval_mul, eval_C, eval_pow, eval_X] at hmul
      have hpos_val : 0 < s * ((2 : ℝ) ^ m * ((x - vr) ^ 2 * h.eval x) - (1 - α) * (Dn n).eval x) := by
        have h1 : 0 ≤ (2 : ℝ) ^ m * (x - vr) ^ 2 * (s * h.eval x) := by
          have : 0 ≤ (2 : ℝ) ^ m * (x - vr) ^ 2 := by positivity
          nlinarith [hprop.1]
        have h2 : 0 < (1 - α) * (-(s * (Dn n).eval x)) := by nlinarith [hprop.2]
        linarith
      linarith
    -- Take `α_ν := 1 - (1 - cn n p) / (ν + 2) → 1⁻`, extract sorted root tuples `w_ν ∈ [-1, 1]^m`,
    -- pass to convergent subsequence `w_{φ ν} → w* = u`, so `w_{φ ν} i2 → vr`, contradicting `hno_root`!
    let αseq : ℕ → ℝ := fun ν => 1 - (1 - cn n p) / ((ν : ℝ) + 2)
    have hα_bounds : ∀ ν : ℕ, cn n p < αseq ν ∧ αseq ν < 1 ∧ 0 < αseq ν := by
      intro ν
      have hden : (2 : ℝ) ≤ (ν : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) ν]
      have hdiv_pos : 0 < (1 - cn n p) / ((ν : ℝ) + 2) := div_pos (by linarith) (by linarith)
      have hdiv_lt : (1 - cn n p) / ((ν : ℝ) + 2) < 1 - cn n p := by
        rw [div_lt_iff₀ (by linarith)]; nlinarith
      exact ⟨by dsimp only [αseq]; linarith, by dsimp only [αseq]; linarith, by dsimp only [αseq]; linarith⟩
    have hfac_ex : ∀ ν : ℕ, ∃ w : Fin m → ℝ, Monotone w ∧ (∀ j, w j ∈ Set.Icc (-1 : ℝ) 1) ∧
        C (αseq ν) * Dn n + cosPoly n p =
          C (αseq ν * (2 : ℝ) ^ m) * ∏ j : Fin m, (X - C (w j)) := by
      intro ν
      have hcr := hcr_all (αseq ν) (hα_bounds ν).1 (hα_bounds ν).2.1
      obtain ⟨w0, hw0_Icc, hw0_fac⟩ :=
        (circleRooted_pencil_iff hn hp_T (ne_of_gt (hα_bounds ν).2.2)).mp hcr
      let e : Fin m ≃ Fin m := Tuple.sort w0
      refine ⟨w0 ∘ e, Tuple.monotone_sort w0, fun j => hw0_Icc (e j), ?_⟩
      rw [hw0_fac]; congr 1
      exact (Equiv.prod_comp e (fun j => (X - C (w0 j) : ℝ[X]))).symm
    choose wseq hw_mono hw_Icc hw_fac using hfac_ex
    have hα_lim : Tendsto αseq atTop (𝓝 1) := by
      have h0 : Tendsto (fun ν : ℕ => (1 - cn n p) / ((ν : ℝ) + 2)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa [αseq] using tendsto_const_nhds.sub h0
    have hKm : IsCompact (Set.pi Set.univ (fun _ : Fin m => Set.Icc (-1 : ℝ) 1)) :=
      isCompact_univ_pi fun _ => isCompact_Icc
    obtain ⟨wstar, _, φ, hφ_mono, hφ_lim⟩ :=
      hKm.tendsto_subseq (fun ν j _ => hw_Icc ν j)
    have hwstar_mono : Monotone wstar := by
      intro a b hab
      exact le_of_tendsto_of_tendsto ((continuous_apply a).tendsto wstar |>.comp hφ_lim)
        ((continuous_apply b).tendsto wstar |>.comp hφ_lim)
        (Filter.Eventually.of_forall fun ν => hw_mono (φ ν) hab)
    have hwstar_fac : Dn n + cosPoly n p = C ((2 : ℝ) ^ m) * ∏ j : Fin m, (X - C (wstar j)) := by
      ext j
      have h1 : Tendsto (fun ν => (C (αseq (φ ν)) * Dn n + cosPoly n p).coeff j) atTop
          (𝓝 ((Dn n + cosPoly n p).coeff j)) := by
        simp only [coeff_add, coeff_C_mul]
        simpa using ((hα_lim.comp hφ_mono.tendsto_atTop).mul tendsto_const_nhds).add tendsto_const_nhds
      have h2 : Tendsto (fun ν => (C (αseq (φ ν)) * Dn n + cosPoly n p).coeff j) atTop
          (𝓝 ((C ((2 : ℝ) ^ m) * ∏ i : Fin m, (X - C (wstar i))).coeff j)) := by
        have hrew : ∀ ν, (C (αseq (φ ν)) * Dn n + cosPoly n p).coeff j =
            (αseq (φ ν) * (2 : ℝ) ^ m) * (∏ i : Fin m, (X - C (wseq (φ ν) i))).coeff j := fun ν => by
          rw [hw_fac (φ ν), coeff_C_mul]
        simp_rw [hrew, coeff_C_mul]
        simpa using ((hα_lim.comp hφ_mono.tendsto_atTop).mul tendsto_const_nhds).mul
          (((continuous_prod_linear_coeff j).tendsto wstar).comp hφ_lim)
      exact tendsto_nhds_unique h1 h2
    have hprod_eq : ∏ j : Fin m, (X - C (wstar j) : ℝ[X]) = ∏ j : Fin m, (X - C (u j)) := by
      have h1 : C ((2 : ℝ) ^ m) * ∏ j : Fin m, (X - C (wstar j)) =
          C ((2 : ℝ) ^ m) * ∏ j : Fin m, (X - C (u j)) := by
        rw [← hwstar_fac]; dsimp only [p]; rw [cosPoly_Phi hn u]; ring
      exact mul_left_cancel₀ (by rw [ne_eq, C_eq_zero]; exact pow_ne_zero _ two_ne_zero) h1
    have hwstar_eq_u : wstar = u :=
      eq_of_prod_X_sub_C_eq_of_monotone hwstar_mono (cubeB_monotone hn huB) hprod_eq
    have hi2_lim : Tendsto (fun ν => wseq (φ ν) i2) atTop (𝓝 vr) := by
      rw [← hu2, ← hwstar_eq_u]
      exact ((continuous_apply i2).tendsto wstar).comp hφ_lim
    have hev : ∀ᶠ ν in atTop, |wseq (φ ν) i2 - vr| < δ := by
      have := (Metric.tendsto_atTop.mp hi2_lim) δ hδ_pos
      rw [Filter.eventually_atTop]
      rcases this with ⟨N, hN⟩
      exact ⟨N, fun ν hν => by simpa [Real.dist_eq] using hN ν hν⟩
    obtain ⟨ν, hν_dist⟩ := hev.exists
    have hroot : (C (αseq (φ ν)) * Dn n + cosPoly n p).eval (wseq (φ ν) i2) = 0 := by
      rw [hw_fac (φ ν), eval_mul, eval_prod_X_sub_C,
          Finset.prod_eq_zero (Finset.mem_univ i2) (sub_self _), mul_zero]
    exact hno_root (αseq (φ ν)) (wseq (φ ν) i2) (hα_bounds (φ ν)).2.2 (hα_bounds (φ ν)).2.1 hν_dist hroot

private lemma fin_strictMono_of_lt_succ {m : ℕ} {f : Fin m → ℝ}
    (h : ∀ i : Fin m, ∀ hi : i.1 + 1 < m, f i < f ⟨i.1 + 1, hi⟩) : StrictMono f := by
  intro i j hij
  have hstep : ∀ d : ℕ, ∀ a : Fin m, ∀ ha : a.1 + d + 1 < m, f a < f ⟨a.1 + d + 1, ha⟩ := by
    intro d
    induction d with
    | zero => intro a ha; exact h a ha
    | succ d ih =>
      intro a ha
      have h3 := h ⟨a.1 + d + 1, by omega⟩ (by dsimp; omega)
      have heq : (⟨a.1 + d + 1 + 1, by omega⟩ : Fin m) = ⟨a.1 + (d + 1) + 1, ha⟩ := by
        ext; dsimp; omega
      rw [heq] at h3
      exact lt_trans (ih a (by omega)) h3
  have h1 := hstep (j.1 - i.1 - 1) i (by omega)
  have hj : (⟨i.1 + (j.1 - i.1 - 1) + 1, by omega⟩ : Fin m) = j := by ext; dsimp; omega
  rwa [hj] at h1

/-- Step 3 of Theorem II.2: if `u ∈ cubeB n \ exactCube n`, then `cn n (Phi n u) < 1`. -/
lemma cn_lt_one_of_notMem_exactCube {n : ℕ} (hn : 2 ≤ n) {u : Fin (n / 2) → ℝ}
    (hu : u ∈ cubeB n) (hnot : u ∉ exactCube n) : cn n (Phi n u) < 1 := by
  let m := n / 2
  have hm0 : 0 < m := by omega
  set p := Phi n u
  have hp_T : p ∈ Tspace n := Phi_mem_Tspace hn u
  -- Show `-1 < u 0 < u 1 < ... < u (m - 1) < 1` strictly!
  have hu_gt_neg1 : -1 < u ⟨0, hm0⟩ := by
    rcases Nat.even_or_odd n with heven | hodd
    · have hge : -1 ≤ u ⟨0, hm0⟩ := by rw [← cosNode_half_of_even hn heven]; exact (hu ⟨0, hm0⟩).1
      refine lt_of_le_of_ne hge fun heq => hnot (Or.inl (Or.inr ⟨heven, hu, ⟨0, hm0⟩, rfl, heq.symm⟩))
    · have h1 : cosNode n m ≤ u ⟨0, hm0⟩ := by simpa [m] using (hu ⟨0, hm0⟩).1
      have h2 := cosNode_half_gt_neg_one_of_odd hn hodd
      linarith
  have hu_lt_one : u ⟨m - 1, by omega⟩ < 1 := by
    have hle : u ⟨m - 1, by omega⟩ ≤ 1 := by
      have := (hu ⟨m - 1, by omega⟩).2
      have h0 : m - (m - 1) - 1 = 0 := by omega
      rw [h0, cosNode_zero] at this; exact this
    refine lt_of_le_of_ne hle fun heq =>
      hnot (Or.inl (Or.inl ⟨hu, ⟨m - 1, by omega⟩, by dsimp; omega, heq⟩))
  have hu_strict : StrictMono u := by
    apply fin_strictMono_of_lt_succ
    intro i hi
    have hle : u i ≤ u ⟨i.1 + 1, hi⟩ := cubeB_monotone hn hu (Fin.mk_le_mk.mpr (by omega))
    refine lt_of_le_of_ne hle fun heq => ?_
    have h1 : u i ≤ cosNode n (m - i.1 - 1) := (hu i).2
    have h2 : cosNode n (m - (i.1 + 1)) ≤ u ⟨i.1 + 1, hi⟩ := (hu ⟨i.1 + 1, hi⟩).1
    have hidx : m - i.1 - 1 = m - (i.1 + 1) := by omega
    rw [hidx] at h1
    have hv : u i = cosNode n (m - (i.1 + 1)) := by linarith
    apply hnot
    right
    refine Set.mem_iUnion.mpr ⟨i.1 + 1, Set.mem_iUnion.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, hi⟩, ⟨hu, fun j hj => ?_⟩⟩⟩
    rcases hj with h | h
    · have : j = i := by ext; omega
      rw [this, hv]
    · have : j = ⟨i.1 + 1, hi⟩ := by ext; dsimp; omega
      rw [this, ← heq, hv]
  -- Define `m + 1` interlacing test points `t : Fin (m + 1) → ℝ` with `-1 = t 0 < u 0 < t 1 < ... < u (m-1) < t m = 1`
  let t : Fin (m + 1) → ℝ := fun k =>
    if h0 : k.1 = 0 then -1
    else if hm : k.1 < m then (u ⟨k.1 - 1, by omega⟩ + u ⟨k.1, hm⟩) / 2
    else 1
  have ht_Icc : ∀ k : Fin (m + 1), -1 ≤ t k ∧ t k ≤ 1 := by
    intro k; dsimp only [t]
    split_ifs with h0 hm
    · exact ⟨le_rfl, by norm_num⟩
    · have h1 := hu_strict.monotone
        (show (⟨0, hm0⟩ : Fin m) ≤ ⟨k.1 - 1, by omega⟩ from Fin.mk_le_mk.mpr (Nat.zero_le _))
      have h12 := hu_strict.monotone
        (show (⟨k.1 - 1, by omega⟩ : Fin m) ≤ ⟨k.1, hm⟩ from Fin.mk_le_mk.mpr (by omega))
      have h2 := hu_strict.monotone
        (show (⟨k.1, hm⟩ : Fin m) ≤ ⟨m - 1, by omega⟩ from Fin.mk_le_mk.mpr (by omega))
      exact ⟨by linarith, by linarith⟩
    · exact ⟨by norm_num, le_rfl⟩
  have ht_bracket : ∀ i : Fin m, t i.castSucc < u i ∧ u i < t i.succ := by
    intro i; dsimp only [t]
    constructor
    · by_cases hi0 : i.1 = 0
      · simp only [Fin.val_castSucc, hi0, ↓reduceDIte]
        have : i = ⟨0, hm0⟩ := Fin.ext hi0
        rw [this]; exact hu_gt_neg1
      · simp only [Fin.val_castSucc, hi0, i.2, ↓reduceDIte]
        have hlt := hu_strict (show (⟨i.1 - 1, by omega⟩ : Fin m) < i from Fin.mk_lt_mk.mpr (by omega))
        linarith
    · by_cases hi1 : i.1 + 1 < m
      · simp only [Fin.val_succ, show i.1 + 1 ≠ 0 by omega, hi1, ↓reduceDIte]
        have hlt := hu_strict (show i < ⟨i.1 + 1, hi1⟩ from Fin.mk_lt_mk.mpr (by omega))
        have heq : (⟨i.1 + 1 - 1, by omega⟩ : Fin m) = i := by ext; dsimp
        rw [heq]; linarith
      · simp only [Fin.val_succ, show i.1 + 1 ≠ 0 by omega, hi1, ↓reduceDIte]
        have : i = ⟨m - 1, by omega⟩ := by ext; dsimp; omega
        rw [this]; exact hu_lt_one
  -- At `α = 1`, `Q_1(t k) = 2^m ∏ j, (t k - u j)` has strict alternating sign `(-1)^(m - k)`!
  set Q1 : ℝ[X] := Dn n + cosPoly n p
  have hQ1_sign : ∀ i : Fin m, Q1.eval (t i.castSucc) * Q1.eval (t i.succ) < 0 := by
    intro i
    have hQ1_eq : Q1 = C ((2 : ℝ) ^ m) * ∏ j : Fin m, (X - C (u j)) := by
      dsimp only [Q1, p]; rw [cosPoly_Phi hn u]; ring
    rw [hQ1_eq, eval_mul, eval_C, eval_prod_X_sub_C, eval_mul, eval_C, eval_prod_X_sub_C]
    have hrew : (2 : ℝ) ^ m * (∏ j : Fin m, (t i.castSucc - u j)) *
        ((2 : ℝ) ^ m * (∏ j : Fin m, (t i.succ - u j))) =
        ((2 : ℝ) ^ m) ^ 2 * ∏ j : Fin m, ((t i.castSucc - u j) * (t i.succ - u j)) := by
      rw [Finset.prod_mul_distrib]; ring
    rw [hrew, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    have hi_neg : (t i.castSucc - u i) * (t i.succ - u i) < 0 :=
      mul_neg_of_neg_of_pos (by linarith [(ht_bracket i).1]) (by linarith [(ht_bracket i).2])
    have hrest_pos : 0 < ∏ j ∈ (Finset.univ : Finset (Fin m)).erase i,
        ((t i.castSucc - u j) * (t i.succ - u j)) := by
      apply Finset.prod_pos
      intro j hj
      have hji : j ≠ i := (Finset.mem_erase.mp hj).1
      rcases lt_or_gt_of_ne hji with hlt | hgt
      · have h1 : u j < t i.castSucc :=
          lt_of_lt_of_le (ht_bracket j).2 (by
            have hstep : t j.succ ≤ t i.castSucc := by
              have hle : j.1 + 1 ≤ i.1 := by omega
              rcases eq_or_lt_of_le hle with heq | hlt'
              · have : j.succ = i.castSucc := by ext; exact heq
                rw [this]
              · exact le_of_lt (lt_trans (by
                  have h' := (ht_bracket ⟨j.1 + 1, by omega⟩).1
                  have heq2 : (⟨j.1 + 1, by omega⟩ : Fin m).castSucc = j.succ := by ext; rfl
                  rwa [heq2] at h') (lt_of_le_of_lt (hu_strict.monotone (Fin.mk_le_mk.mpr (show j.1 + 1 ≤ i.1 - 1 by omega)))
                    (by
                      have h'' := (ht_bracket ⟨i.1 - 1, by omega⟩).2
                      have heq3 : (⟨i.1 - 1, by omega⟩ : Fin m).succ = i.castSucc := by ext; dsimp; omega
                      rwa [heq3] at h'')))
            exact hstep)
        have h2 : t i.castSucc < t i.succ := lt_trans (ht_bracket i).1 (ht_bracket i).2
        exact mul_pos (by linarith) (by linarith)
      · have h1 : t i.succ < u j :=
          lt_of_le_of_lt (by
            have hle : i.1 + 1 ≤ j.1 := by omega
            rcases eq_or_lt_of_le hle with heq | hlt'
            · have : i.succ = j.castSucc := by ext; exact heq
              rw [this]
            · exact le_of_lt (lt_trans (by
                have h' := (ht_bracket ⟨i.1 + 1, by omega⟩).1
                have heq2 : (⟨i.1 + 1, by omega⟩ : Fin m).castSucc = i.succ := by ext; rfl
                rwa [heq2] at h') (lt_of_le_of_lt (hu_strict.monotone (Fin.mk_le_mk.mpr (show i.1 + 1 ≤ j.1 - 1 by omega)))
                  (by
                    have h'' := (ht_bracket ⟨j.1 - 1, by omega⟩).2
                    have heq3 : (⟨j.1 - 1, by omega⟩ : Fin m).succ = j.castSucc := by ext; dsimp; omega
                    rwa [heq3] at h'')))) (ht_bracket j).1
        have h2 : t i.castSucc < t i.succ := lt_trans (ht_bracket i).1 (ht_bracket i).2
        exact mul_pos_of_neg_of_neg (by linarith) (by linarith)
    exact mul_neg_of_pos_of_neg (by positivity) (mul_neg_of_neg_of_pos hi_neg hrest_pos)
  -- By continuity in `α`, there exists `ε₀ ∈ (0, 1)` such that for all `α ∈ [1 - ε₀, 1]`,
  -- `(C α * Dn n + cosPoly n p).eval (t i.castSucc) * (C α * Dn n + cosPoly n p).eval (t i.succ) < 0`!
  have hcont_i : ∀ i : Fin m, Continuous (fun α : ℝ =>
      (C α * Dn n + cosPoly n p).eval (t i.castSucc) *
      (C α * Dn n + cosPoly n p).eval (t i.succ)) := fun i => by
    have hlin : ∀ x : ℝ, Continuous (fun α : ℝ => (C α * Dn n + cosPoly n p).eval x) := fun x => by
      simp only [eval_add, eval_mul, eval_C]
      exact (continuous_id.mul continuous_const).add continuous_const
    exact (hlin _).mul (hlin _)
  have hnhds_all : ∀ᶠ α in 𝓝 (1 : ℝ), ∀ i : Fin m,
      (C α * Dn n + cosPoly n p).eval (t i.castSucc) *
      (C α * Dn n + cosPoly n p).eval (t i.succ) < 0 := by
    rw [Filter.eventually_all]
    intro i
    have h1 : (C (1 : ℝ) * Dn n + cosPoly n p).eval (t i.castSucc) *
        (C (1 : ℝ) * Dn n + cosPoly n p).eval (t i.succ) < 0 := by
      simpa only [map_one, one_mul] using hQ1_sign i
    exact (hcont_i i).continuousAt.eventually (gt_mem_nhds h1)
  obtain ⟨δ, hδ_pos, hδ_prop⟩ := Metric.eventually_nhds_iff.mp hnhds_all
  set β : ℝ := 1 - min (1 / 2) (δ / 2)
  have hβ_pos : 0 < β := by
    have : min (1 / 2 : ℝ) (δ / 2) ≤ 1 / 2 := min_le_left _ _
    dsimp only [β]; linarith
  have hβ_lt1 : β < 1 := by
    have : 0 < min (1 / 2 : ℝ) (δ / 2) := lt_min (by norm_num) (by linarith)
    dsimp only [β]; linarith
  -- Show `CircleRooted (pencil n p α)` for EVERY `α ≥ β`!
  have hcr_ge : ∀ α : ℝ, β ≤ α → CircleRooted (pencil n p α) := by
    intro α hα
    by_cases hα1 : 1 ≤ α
    · exact circleRooted_of_il_le hn hp_T (by linarith) (le_trans (Phi_mem_Istar hn hu).2 hα1)
    · push Not at hα1
      have hα_pos : 0 < α := lt_of_lt_of_le hβ_pos hα
      have hdist : dist α 1 < δ := by
        rw [Real.dist_eq, abs_of_neg (by linarith)]
        have : min (1 / 2 : ℝ) (δ / 2) ≤ δ / 2 := min_le_right _ _
        dsimp only [β] at hα; linarith
      have hsgn := hδ_prop hdist
      set P : ℝ[X] := C α * Dn n + cosPoly n p
      have hroot_ex : ∀ i : Fin m, ∃ x ∈ Set.Ioo (t i.castSucc) (t i.succ), P.eval x = 0 := by
        intro i
        have hle := le_of_lt (lt_trans (ht_bracket i).1 (ht_bracket i).2)
        have hcont := P.continuous.continuousOn (s := Set.Icc (t i.castSucc) (t i.succ))
        rcases lt_or_gt_of_ne (left_ne_zero_of_mul (ne_of_lt (hsgn i))) with hL | hL
        · have hR : 0 < P.eval (t i.succ) := by nlinarith [hsgn i]
          exact intermediate_value_Ioo hle hcont ⟨hL, hR⟩
        · have hR : P.eval (t i.succ) < 0 := by nlinarith [hsgn i]
          exact intermediate_value_Ioo' hle hcont ⟨hR, hL⟩
      choose x hx_Ioo hx_root using hroot_ex
      have hx_strict : StrictMono x := by
        apply fin_strictMono_of_lt_succ
        intro i hi
        have h1 : x i < t i.succ := (hx_Ioo i).2
        have h2 : t (⟨i.1 + 1, hi⟩ : Fin m).castSucc < x ⟨i.1 + 1, hi⟩ := (hx_Ioo ⟨i.1 + 1, hi⟩).1
        have heq : i.succ = (⟨i.1 + 1, hi⟩ : Fin m).castSucc := by ext; rfl
        rw [heq] at h1; exact lt_trans h1 h2
      have hx_Icc : ∀ i : Fin m, -1 ≤ x i ∧ x i ≤ 1 := fun i =>
        ⟨le_trans (ht_Icc i.castSucc).1 (le_of_lt (hx_Ioo i).1),
         le_trans (le_of_lt (hx_Ioo i).2) (ht_Icc i.succ).2⟩
      have hdvd : ∀ s : Finset (Fin m), (∏ i ∈ s, (X - C (x i) : ℝ[X])) ∣ P := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          rw [Finset.prod_insert ha]
          have hcop : IsCoprime (X - C (x a) : ℝ[X]) (∏ i ∈ s, (X - C (x i))) :=
            IsCoprime.prod_right fun b hb =>
              Polynomial.isCoprime_X_sub_C_of_isUnit_sub
                (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr fun h => ha (hx_strict.injective h ▸ hb)))
          exact hcop.mul_dvd (Polynomial.dvd_iff_isRoot.mpr (hx_root a)) ih
      rcases hdvd Finset.univ with ⟨q, hq⟩
      have hP_deg : P.natDegree = m := cosPoly_pencil_natDegree hn p (ne_of_gt hα_pos)
      have hP_lc : P.leadingCoeff = α * (2 : ℝ) ^ m := cosPoly_pencil_leadingCoeff hn p (ne_of_gt hα_pos)
      have hP_ne : P ≠ 0 := by
        intro h0; rw [h0, leadingCoeff_zero] at hP_lc
        exact mul_ne_zero (ne_of_gt hα_pos) (pow_ne_zero _ two_ne_zero) hP_lc.symm
      have hprod_monic : (∏ i : Fin m, (X - C (x i) : ℝ[X])).Monic :=
        Polynomial.monic_prod_of_monic _ _ fun i _ => Polynomial.monic_X_sub_C _
      have hprod_deg : (∏ i : Fin m, (X - C (x i) : ℝ[X])).natDegree = m := by
        rw [Polynomial.natDegree_prod_of_monic _ _ fun i _ => Polynomial.monic_X_sub_C _]
        simp
      have hq_ne : q ≠ 0 := fun h0 => hP_ne (by rw [hq, h0, mul_zero])
      have hq_deg : q.natDegree = 0 := by
        have hmul := Polynomial.natDegree_mul hprod_monic.ne_zero hq_ne
        rw [← hq, hP_deg, hprod_deg] at hmul; omega
      have hq_eq : q = C (α * (2 : ℝ) ^ m) := by
        have hqC := Polynomial.eq_C_of_natDegree_eq_zero hq_deg
        have hlc : P.leadingCoeff = q.coeff 0 := by
          rw [hq, hqC, Polynomial.leadingCoeff_mul, hprod_monic.leadingCoeff, one_mul,
              Polynomial.leadingCoeff_C, Polynomial.coeff_C_zero]
        rw [hqC, ← hlc, hP_lc]
      have hfac : C α * Dn n + cosPoly n p = C (α * (2 : ℝ) ^ m) * ∏ i : Fin m, (X - C (x i)) := by
        change P = _; rw [hq, hq_eq, mul_comm]
      exact (circleRooted_pencil_iff hn hp_T (ne_of_gt hα_pos)).mpr ⟨x, hx_Icc, hfac⟩
  have hcn_le_β : cn n p ≤ β := by
    unfold cn
    apply csInf_le
    · exact ⟨0, fun _ h => le_of_lt h.1⟩
    · exact ⟨hβ_pos, hcr_ge⟩
  exact lt_of_le_of_lt hcn_le_β hβ_lt1

/-! ## Section 3: Step 4 — Hyperplane `H_r` derivative identity and Theorems II.2(a), II.2(b) -/

/-- Exact derivative identity on `U_n`: for `p = ofCoeffs n c` and any `r : ℕ` with `p_1(θ_n^r) = 0`,
`2 θ_n^r p_1'(θ_n^r) = -2i ∑_{i=0}^{m-1} c_i (n - 2(i+1)) sin(2πr(i+1)/n)`. -/
lemma two_theta_mul_deriv_pencil_one {n r : ℕ} (hn : 2 ≤ n) (c : Fin (n / 2) → ℝ)
    (hroot : aeval (theta n ^ r) (pencil n (ofCoeffs n c) 1) = 0) :
    2 * theta n ^ r * aeval (theta n ^ r) (Polynomial.derivative (pencil n (ofCoeffs n c) 1)) =
      -2 * Complex.I * ((∑ i : Fin (n / 2), c i * ((n : ℝ) - 2 * ((i.1 : ℝ) + 1)) *
        Real.sin (2 * π * r * ((i.1 : ℝ) + 1) / n) : ℝ) : ℂ) := by
  set ζ : ℂ := theta n ^ r
  have hζn : ζ ^ n = 1 := by
    dsimp only [ζ]; rw [← pow_mul, mul_comm, pow_mul, theta_pow_n (by omega), one_pow]
  have hp_val : aeval ζ (ofCoeffs n c) = -2 := by
    unfold pencil at hroot
    simp only [map_add, map_one, one_mul, map_pow, aeval_X] at hroot
    rw [hζn] at hroot
    linear_combination hroot
  have hderiv_pen : Polynomial.derivative (pencil n (ofCoeffs n c) 1) =
      C (n : ℝ) * X ^ (n - 1) + Polynomial.derivative (ofCoeffs n c) := by
    unfold pencil
    rw [map_one, one_mul, Polynomial.derivative_add, Polynomial.derivative_add,
        Polynomial.derivative_X_pow, Polynomial.derivative_one, add_zero]
  have h2ζ_eq : 2 * ζ * aeval ζ (Polynomial.derivative (pencil n (ofCoeffs n c) 1)) =
      2 * ζ * aeval ζ (Polynomial.derivative (ofCoeffs n c)) - (n : ℂ) * aeval ζ (ofCoeffs n c) := by
    rw [hderiv_pen, map_add, map_mul, aeval_C, map_pow, aeval_X, hp_val]
    have hpow : ζ * ζ ^ (n - 1) = 1 := by
      rw [← pow_succ', show n - 1 + 1 = n by omega, hζn]
    have halg : (algebraMap ℝ ℂ) (n : ℝ) = (n : ℂ) := by simp
    rw [halg]
    linear_combination 2 * (n : ℂ) * hpow
  rw [h2ζ_eq]
  -- Compute `2 ζ σ'_{n,j}(ζ) - n σ_{n,j}(ζ) = -2i (n - 2j) sin(2πrj/n)` for each `j = i.1 + 1 ≤ n/2`!
  have hterm : ∀ i : Fin (n / 2),
      2 * ζ * aeval ζ (Polynomial.derivative (C (c i) * sigmaBasis n (i.1 + 1))) -
        (n : ℂ) * aeval ζ (C (c i) * sigmaBasis n (i.1 + 1)) =
      -2 * Complex.I * (((c i * ((n : ℝ) - 2 * ((i.1 : ℝ) + 1)) *
        Real.sin (2 * π * r * ((i.1 : ℝ) + 1) / n) : ℝ)) : ℂ) := by
    intro i
    set j : ℕ := i.1 + 1
    have hj1 : 1 ≤ j := by omega
    have hj2 : j < n := by omega
    unfold sigmaBasis
    rw [Polynomial.derivative_C_mul, Polynomial.derivative_add,
        Polynomial.derivative_X_pow, Polynomial.derivative_X_pow]
    simp only [map_mul, map_add, aeval_C, map_pow, aeval_X]
    have hpow1 : ζ * ζ ^ (j - 1) = ζ ^ j := by rw [← pow_succ', show j - 1 + 1 = j by omega]
    have hpow2 : ζ * ζ ^ (n - j - 1) = ζ ^ (n - j) := by rw [← pow_succ', show n - j - 1 + 1 = n - j by omega]
    have hdiff_exp : ζ ^ (n - j) - ζ ^ j =
        -2 * Complex.I * ((Real.sin (2 * π * r * (j : ℝ) / n) : ℝ) : ℂ) := by
      have hconj : ζ ^ (n - j) = starRingEnd ℂ (ζ ^ j) := by
        dsimp only [ζ]
        rw [← pow_mul, ← pow_mul, mul_comm r (n - j), mul_comm r j, pow_mul, pow_mul]
        have h1 : theta n ^ (n - j) = starRingEnd ℂ (theta n ^ j) :=
          (theta_pow_conj (by omega : 0 < n) (by omega : j ≤ n)).symm
        rw [h1, ← map_pow]
      have harg : ζ ^ j = Complex.exp (↑(2 * π * (r : ℝ) * (j : ℝ) / n) * Complex.I) := by
        dsimp only [ζ]
        rw [← pow_mul, theta_pow_eq]; congr 1; push_cast; ring
      rw [hconj, harg]
      apply Complex.ext
      · simp only [Complex.sub_re, Complex.conj_re, Complex.mul_re, Complex.neg_re, Complex.neg_im,
          Complex.re_ofNat, Complex.im_ofNat, Complex.I_re, Complex.I_im, Complex.ofReal_re,
          Complex.ofReal_im]
        ring
      · simp only [Complex.sub_im, Complex.conj_im, Complex.exp_ofReal_mul_I_im,
          Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.re_ofNat, Complex.im_ofNat,
          Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
        ring
    have halg_c : (algebraMap ℝ ℂ) (c i) = (c i : ℂ) := rfl
    have halg_j : (algebraMap ℝ ℂ) (j : ℝ) = (j : ℂ) := by simp
    have halg_nj : (algebraMap ℝ ℂ) ((n - j : ℕ) : ℝ) = ((n : ℂ) - (j : ℂ)) := by
      rw [Nat.cast_sub (le_of_lt hj2)]; simp
    rw [halg_c, halg_j, halg_nj]
    have hnat_eq : (((i.1 : ℝ) + 1 : ℝ) : ℂ) = (j : ℂ) := by dsimp only [j]; push_cast; ring
    have hsin_eq : 2 * π * (r : ℝ) * ((i.1 : ℝ) + 1) / n = 2 * π * (r : ℝ) * (j : ℝ) / n := by
      dsimp only [j]; push_cast; ring
    rw [hsin_eq, Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_sub,
        Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_ofNat, hnat_eq]
    linear_combination (c i : ℂ) * (2 * (j : ℂ) * hpow1 + 2 * ((n : ℂ) - (j : ℂ)) * hpow2 +
      ((n : ℂ) - 2 * (j : ℂ)) * hdiff_exp)
  unfold ofCoeffs
  rw [Polynomial.derivative_sum, map_sum, map_sum, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_sub_distrib, Complex.ofReal_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => hterm i

/-- Helper: `p ∈ hyperplaneH n r` is closed under positive scalar multiplication and contains `0`. -/
lemma hyperplaneH_zero (n r : ℕ) : (0 : ℝ[X]) ∈ hyperplaneH n r :=
  ⟨0, (ofCoeffs_zero n).symm, by simp⟩

lemma hyperplaneH_C_mul {n r : ℕ} (c : ℝ) {p : ℝ[X]} (hp : p ∈ hyperplaneH n r) :
    C c * p ∈ hyperplaneH n r := by
  rcases hp with ⟨v, rfl, hsum⟩
  refine ⟨c • v, (ofCoeffs_smul n c v).symm, ?_⟩
  have hrew : ∑ i : Fin (n / 2), (c • v) i * ((n : ℝ) - 2 * ((i.1 : ℝ) + 1)) *
      Real.sin (2 * π * r * ((i.1 : ℝ) + 1) / n) =
      c * ∑ i : Fin (n / 2), v i * ((n : ℝ) - 2 * ((i.1 : ℝ) + 1)) *
      Real.sin (2 * π * r * ((i.1 : ℝ) + 1) / n) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by simp [Pi.smul_apply, smul_eq_mul]; ring
  rw [hrew, hsum, mul_zero]

lemma certCone_zero (n j : ℕ) : (0 : ℝ[X]) ∈ certCone n j := by
  refine ⟨⟨fun _ _ => by simp, fun _ _ _ => by simp⟩, ?_⟩
  have h0 : ∀ r : ℕ, interlaceFun n r 0 = 0 := fun r => by unfold interlaceFun; simp
  rw [h0 j]
  unfold il
  simp_rw [h0]
  simp

lemma certCone_C_mul_pos {n j : ℕ} {c : ℝ} (hc : 0 < c) {p : ℝ[X]} (hp : p ∈ certCone n j) :
    C c * p ∈ certCone n j :=
  ⟨Tspace_C_mul c hp.1, by rw [interlaceFun_C_mul, il_C_mul_pos n hc, hp.2]⟩

lemma certConeHalf_C_mul_pos {n : ℕ} {c : ℝ} (hc : 0 < c) {p : ℝ[X]} (hp : p ∈ certConeHalf n) :
    C c * p ∈ certConeHalf n :=
  ⟨hp.1, certCone_C_mul_pos hc hp.2⟩

/-- Core characterization on `∂Î*`: for `u ∈ cubeB n` and `1 ≤ r < n / 2`,
`u ∈ ridgeR n (n / 2 - r) ↔ Phi n u ∈ certCone n r ∩ hyperplaneH n r ∩ IstarBdry n`. -/
lemma mem_ridgeR_iff_Phi_mem_certCone_inter_H {n r : ℕ} (hn : 2 ≤ n) (hr1 : 1 ≤ r) (hr2 : r < n / 2)
    {u : Fin (n / 2) → ℝ} (hu : u ∈ cubeB n) :
    u ∈ ridgeR n (n / 2 - r) ↔
      Phi n u ∈ certCone n r ∩ hyperplaneH n r ∩ IstarBdry n := by
  let m := n / 2
  set p := Phi n u
  have hp_T : p ∈ Tspace n := Phi_mem_Tspace hn u
  set P1 : ℂ[X] := (pencil n p 1).map (algebraMap ℝ ℂ)
  have hP1_ne : P1 ≠ 0 := by
    dsimp only [P1]
    intro h0
    have h0' := (Polynomial.map_eq_zero_iff (algebraMap ℝ ℂ).injective).mp h0
    have hdeg := def_pencil_degree n hn p hp_T 1 one_ne_zero
    rw [h0', natDegree_zero] at hdeg; omega
  have hface := (thm_II_1 n hn).2.2.2.2 u hu
  have hroot_iff_Ir : aeval (theta n ^ r) (pencil n p 1) = 0 ↔ interlaceFun n r p = 1 := by
    unfold pencil interlaceFun
    have hth : (theta n ^ r) ^ n = 1 := by
      rw [← pow_mul, mul_comm, pow_mul, theta_pow_n (by omega), one_pow]
    have him : (aeval (theta n ^ r) p).im = 0 := aeval_theta_pow_im_eq_zero hn r hp_T
    simp only [map_add, map_one, one_mul, map_pow, aeval_X, hth]
    constructor
    · intro h
      have hre := congr_arg Complex.re h
      simp at hre; linarith
    · intro h
      apply Complex.ext
      · simp; linarith
      · simp [him]
  have hmult2_iff_ridge : 2 ≤ rootMultiplicity (theta n ^ r) P1 ↔ u ∈ ridgeR n (m - r) := by
    constructor
    · intro h2
      have hω_ne1 : theta n ^ r ≠ 1 := theta_pow_ne_one hr1 (by omega)
      have hω_nem1 : theta n ^ r ≠ -1 := by
        intro h
        have hre := congr_arg Complex.re h
        rw [theta_pow_re] at hre; simp at hre
        have hlt : cosNode n m < cosNode n r := cosNode_strictAnti hn hr2 le_rfl
        unfold cosNode at hlt hre
        linarith [Real.neg_one_le_cos (2 * π * (m : ℕ) / (n : ℝ))]
      have hP1_fac : P1 = (X + 1 : ℂ[X]) ^ (n % 2) *
          ∏ i : Fin m, ((X ^ 2 - C (2 * u i) * X + 1 : ℝ[X]).map (algebraMap ℝ ℂ)) := by
        dsimp only [P1, p]
        rw [pencil_Phi_one, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_add,
            Polynomial.map_X, Polynomial.map_one, Polynomial.map_prod]
      have hquad_ne : ∀ i : Fin m, ((X ^ 2 - C (2 * u i) * X + 1 : ℝ[X]).map (algebraMap ℝ ℂ)) ≠ 0 := by
        intro i h0; have := congr_arg (fun q : ℂ[X] => q.eval 0) h0; simp at this
      have hX1_ne : ((X + 1 : ℂ[X]) ^ (n % 2)) ≠ 0 := by
        apply pow_ne_zero; intro h0; have := congr_arg (fun q : ℂ[X] => q.eval 0) h0; simp at this
      have hprod_ne : (∏ i : Fin m, ((X ^ 2 - C (2 * u i) * X + 1 : ℝ[X]).map (algebraMap ℝ ℂ))) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun i _ => hquad_ne i
      rw [hP1_fac, Polynomial.rootMultiplicity_mul (mul_ne_zero hX1_ne hprod_ne),
          rootMultiplicity_X_add_one_pow,
          rootMultiplicity_prod_complex _ _ (fun i _ => hquad_ne i)] at h2
      simp only [hω_nem1, ↓reduceIte, zero_add] at h2
      have hu_Icc : ∀ i : Fin m, -1 ≤ u i ∧ u i ≤ 1 := fun i =>
        ⟨le_trans (Real.neg_one_le_cos _) (hu i).1, le_trans (hu i).2 (Real.cos_le_one _)⟩
      have hnpm : ¬ (theta n ^ r = 1 ∨ theta n ^ r = -1) := fun h => h.elim hω_ne1 hω_nem1
      have hrew_sum : ∑ i : Fin m, rootMultiplicity (theta n ^ r)
          ((X ^ 2 - C (2 * u i) * X + 1 : ℝ[X]).map (algebraMap ℝ ℂ)) =
          (Finset.univ.filter (fun i : Fin m => u i = cosNode n r)).card := by
        rw [Finset.card_filter]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [rootMultiplicity_quad_complex (hu_Icc i).1 (hu_Icc i).2, theta_pow_norm, theta_pow_re]
        simp only [true_and, hnpm, ↓reduceIte]
        by_cases h : u i = cosNode n r
        · simp [h]
        · simp [h, Ne.symm h]
      rw [hrew_sum] at h2
      -- Every `i` with `u i = cosNode n r` MUST have `i.1 = m - r - 1 ∨ i.1 = m - r`!
      have hsub : Finset.univ.filter (fun i : Fin m => u i = cosNode n r) ⊆
          {⟨m - r - 1, by omega⟩, ⟨m - r, by omega⟩} := by
        intro i hi
        have heq : u i = cosNode n r := (Finset.mem_filter.mp hi).2
        simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
        by_cases hlt : i.1 < m - r - 1
        · exfalso
          have h1 := (hu i).2
          have h3 := cosNode_strictAnti hn (show r < m - i.1 - 1 by omega) (by omega)
          linarith
        · by_cases hgt : m - r < i.1
          · exfalso
            have h1 := (hu i).1
            have h3 := cosNode_strictAnti hn (show m - i.1 < r by omega) (by omega)
            linarith
          · omega
      have hcard2 : ({(⟨m - r - 1, by omega⟩ : Fin m), ⟨m - r, by omega⟩} : Finset (Fin m)).card = 2 :=
        Finset.card_pair (by intro h; have := congr_arg Fin.val h; dsimp at this; omega)
      have heq_set : Finset.univ.filter (fun i : Fin m => u i = cosNode n r) =
          {⟨m - r - 1, by omega⟩, ⟨m - r, by omega⟩} :=
        Finset.eq_of_subset_of_card_le hsub (by omega)
      refine ⟨hu, fun i hi => ?_⟩
      have hmem : i ∈ Finset.univ.filter (fun j : Fin m => u j = cosNode n r) := by
        rw [heq_set]; simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
        rcases hi with h | h <;> [left; right] <;> omega
      have heq := (Finset.mem_filter.mp hmem).2
      have hmr : m - (m - r) = r := by omega
      rwa [hmr]
    · intro hridge
      have h1 : u ⟨m - r - 1, by omega⟩ = cosNode n r := by
        have := hridge.2 ⟨m - r - 1, by omega⟩ (Or.inl (by dsimp; omega))
        rwa [show m - (m - r) = r by omega] at this
      have h2 : u ⟨m - r, by omega⟩ = cosNode n r := by
        have := hridge.2 ⟨m - r, by omega⟩ (Or.inr rfl)
        rwa [show m - (m - r) = r by omega] at this
      have hP1_fac : P1 = (X + 1 : ℂ[X]) ^ (n % 2) *
          ∏ i : Fin m, ((X ^ 2 - C (2 * u i) * X + 1 : ℝ[X]).map (algebraMap ℝ ℂ)) := by
        dsimp only [P1, p]
        rw [pencil_Phi_one, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_add,
            Polynomial.map_X, Polynomial.map_one, Polynomial.map_prod]
      have hquad_ne : ∀ i : Fin m, ((X ^ 2 - C (2 * u i) * X + 1 : ℝ[X]).map (algebraMap ℝ ℂ)) ≠ 0 := by
        intro i h0; have := congr_arg (fun q : ℂ[X] => q.eval 0) h0; simp at this
      have hX1_ne : ((X + 1 : ℂ[X]) ^ (n % 2)) ≠ 0 := by
        apply pow_ne_zero; intro h0; have := congr_arg (fun q : ℂ[X] => q.eval 0) h0; simp at this
      have hprod_ne : (∏ i : Fin m, ((X ^ 2 - C (2 * u i) * X + 1 : ℝ[X]).map (algebraMap ℝ ℂ))) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun i _ => hquad_ne i
      rw [hP1_fac, Polynomial.rootMultiplicity_mul (mul_ne_zero hX1_ne hprod_ne),
          rootMultiplicity_prod_complex _ _ (fun i _ => hquad_ne i)]
      have hsub : ({(⟨m - r - 1, by omega⟩ : Fin m), ⟨m - r, by omega⟩} : Finset (Fin m)) ⊆ Finset.univ :=
        Finset.subset_univ _
      have hle_sum := Finset.sum_le_sum_of_subset hsub (f := fun i : Fin m =>
        rootMultiplicity (theta n ^ r) ((X ^ 2 - C (2 * u i) * X + 1 : ℝ[X]).map (algebraMap ℝ ℂ)))
      have hpair : ∑ i ∈ ({(⟨m - r - 1, by omega⟩ : Fin m), ⟨m - r, by omega⟩} : Finset (Fin m)),
          rootMultiplicity (theta n ^ r) ((X ^ 2 - C (2 * u i) * X + 1 : ℝ[X]).map (algebraMap ℝ ℂ)) ≥ 2 := by
        rw [Finset.sum_pair (by intro h; have := congr_arg Fin.val h; dsimp at this; omega)]
        have hu_Icc : ∀ i : Fin m, -1 ≤ u i ∧ u i ≤ 1 := fun i =>
          ⟨le_trans (Real.neg_one_le_cos _) (hu i).1, le_trans (hu i).2 (Real.cos_le_one _)⟩
        rw [rootMultiplicity_quad_complex (hu_Icc _).1 (hu_Icc _).2,
            rootMultiplicity_quad_complex (hu_Icc _).1 (hu_Icc _).2,
            theta_pow_norm, theta_pow_re, h1, h2]
        simp only [and_self, ↓reduceIte]
        split_ifs <;> omega
      omega
  -- Equivalence: `2 ≤ rootMultiplicity (theta n ^ r) P1 ↔ P1(θ^r) = 0 ∧ P1'(θ^r) = 0`!
  have hmult2_iff_deriv : 2 ≤ rootMultiplicity (theta n ^ r) P1 ↔
      aeval (theta n ^ r) (pencil n p 1) = 0 ∧
      aeval (theta n ^ r) (Polynomial.derivative (pencil n p 1)) = 0 := by
    have hev1 : P1.eval (theta n ^ r) = aeval (theta n ^ r) (pencil n p 1) := by
      dsimp only [P1]; rw [Polynomial.eval_map, Polynomial.aeval_def]
    have hev2 : (Polynomial.derivative P1).eval (theta n ^ r) =
        aeval (theta n ^ r) (Polynomial.derivative (pencil n p 1)) := by
      dsimp only [P1]; rw [Polynomial.derivative_map, Polynomial.eval_map, Polynomial.aeval_def]
    constructor
    · intro h2
      have hdvd2 : (X - C (theta n ^ r)) ^ 2 ∣ P1 :=
        (Polynomial.le_rootMultiplicity_iff hP1_ne).mp h2
      rcases hdvd2 with ⟨q, hq⟩
      refine ⟨?_, ?_⟩
      · rw [← hev1, hq]; simp
      · rw [← hev2, hq, Polynomial.derivative_mul, Polynomial.derivative_pow]; simp
    · rintro ⟨h0, hd0⟩
      have hdvd1 : (X - C (theta n ^ r)) ∣ P1 :=
        Polynomial.dvd_iff_isRoot.mpr (by rw [Polynomial.IsRoot, hev1]; exact h0)
      rcases hdvd1 with ⟨q, hq⟩
      have hq0 : q.eval (theta n ^ r) = 0 := by
        have hder := congr_arg (fun f : ℂ[X] => f.eval (theta n ^ r))
          (congr_arg Polynomial.derivative hq)
        rw [Polynomial.derivative_mul, Polynomial.derivative_X_sub_C] at hder
        simp only [eval_add, eval_mul, one_mul, eval_sub, eval_X, eval_C, sub_self,
          zero_mul, add_zero] at hder
        rw [hev2, hd0] at hder; exact hder.symm
      have hdvd_q : (X - C (theta n ^ r)) ∣ q := Polynomial.dvd_iff_isRoot.mpr hq0
      rcases hdvd_q with ⟨q', rfl⟩
      exact (Polynomial.le_rootMultiplicity_iff hP1_ne).mpr ⟨q', by rw [hq]; ring⟩
  -- Finally connect `aeval (theta n ^ r) (derivative (pencil n p 1)) = 0` with `p ∈ hyperplaneH n r`!
  have hH_iff : aeval (theta n ^ r) (pencil n p 1) = 0 →
      (aeval (theta n ^ r) (Polynomial.derivative (pencil n p 1)) = 0 ↔ p ∈ hyperplaneH n r) := by
    intro hroot
    set c := toCoeffs n p
    have hpc : p = ofCoeffs n c := (ofCoeffs_toCoeffs hp_T).symm
    have hroot_c : aeval (theta n ^ r) (pencil n (ofCoeffs n c) 1) = 0 := by rwa [← hpc]
    have hid := two_theta_mul_deriv_pencil_one hn c hroot_c
    rw [← hpc] at hid
    constructor
    · intro hd0
      rw [hd0, mul_zero] at hid
      have hsum0 : (∑ i : Fin m, c i * ((n : ℝ) - 2 * ((i.1 : ℝ) + 1)) *
          Real.sin (2 * π * r * ((i.1 : ℝ) + 1) / n)) = 0 := by
        have hne : (-2 * Complex.I : ℂ) ≠ 0 := mul_ne_zero (by norm_num) Complex.I_ne_zero
        have hc0 := (mul_eq_zero.mp hid.symm).resolve_left hne
        exact Complex.ofReal_eq_zero.mp hc0
      exact ⟨c, hpc, hsum0⟩
    · rintro ⟨c', hpc', hsum0⟩
      have hcc' : c' = c := ofCoeffs_injective n (hpc'.symm.trans hpc)
      rw [hcc'] at hsum0
      rw [hsum0, Complex.ofReal_zero, mul_zero] at hid
      have hne : 2 * theta n ^ r ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero _ (by unfold theta; exact Complex.exp_ne_zero _))
      exact (mul_eq_zero.mp hid).resolve_left hne
  rw [← hmult2_iff_ridge, hmult2_iff_deriv]
  constructor
  · rintro ⟨hroot, hd0⟩
    have hIr : interlaceFun n r p = 1 := hroot_iff_Ir.mp hroot
    have hil1 : il n p = 1 := le_antisymm (Phi_mem_Istar hn hu).2
      (by rw [← hIr]; exact Finset.le_sup' (fun j => interlaceFun n j p) (Finset.mem_range.mpr (by omega)))
    have hbdry : p ∈ IstarBdry n := by rw [(thm_II_1 n hn).2.2.2.1]; exact ⟨hp_T, hil1⟩
    exact ⟨⟨⟨hp_T, by rw [hIr, hil1]⟩, (hH_iff hroot).mp hd0⟩, hbdry⟩
  · rintro ⟨⟨hC, hH⟩, hbdry⟩
    rw [(thm_II_1 n hn).2.2.2.1] at hbdry
    have hIr : interlaceFun n r p = 1 := by rw [hC.2, hbdry.2]
    have hroot : aeval (theta n ^ r) (pencil n p 1) = 0 := hroot_iff_Ir.mpr hIr
    exact ⟨hroot, (hH_iff hroot).mpr hH⟩

/-- Theorem II.2(a): `p ∈ T(n) \ {0}` is exact iff some interlace certificate `ω ∈ U_n` is a
double root of `p_{il(p)}`; every multiple root of `p_{il(p)}` lies in `U_n`, is an interlace
certificate, and has multiplicity exactly `2`. -/
theorem thm_II_2_a (n : ℕ) (hn : 2 ≤ n) (p : ℝ[X]) (hp : p ∈ Tspace n) (hp0 : p ≠ 0) :
    (p ∈ exactSet n ↔ ∃ ω : ℂ, IsInterlaceCert n p ω ∧
      rootMultiplicity ω ((pencil n p (il n p)).map (algebraMap ℝ ℂ)) = 2) ∧
    ∀ z : ℂ, 2 ≤ rootMultiplicity z ((pencil n p (il n p)).map (algebraMap ℝ ℂ)) →
      z ∈ unityRoots n ∧ IsInterlaceCert n p z ∧
        rootMultiplicity z ((pencil n p (il n p)).map (algebraMap ℝ ℂ)) = 2 := by
  have hil_pos : 0 < il n p := il_pos_of_ne_zero hn hp hp0
  set α : ℝ := il n p
  set q : ℝ[X] := C α⁻¹ * p
  have hq_T : q ∈ Tspace n := Tspace_C_mul α⁻¹ hp
  have hq_il : il n q = 1 := by
    dsimp only [q]; rw [il_C_mul_pos n (inv_pos.mpr hil_pos), inv_mul_cancel₀ (ne_of_gt hil_pos)]
  obtain ⟨u, huB, hPhi_u⟩ := Phi_surj_Istar hn q ⟨hq_T, le_of_eq hq_il⟩
  have hp_eq : p = C α * Phi n u := by
    rw [hPhi_u]; dsimp only [q]
    rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ (ne_of_gt hil_pos), map_one, one_mul]
  -- Rescaling preserves `pencil n p (il n p)` up to `C α`, `IsInterlaceCert`, `rootMultiplicity`, and `exactSet`!
  have hpen_scale : pencil n p (il n p) = C α * pencil n (Phi n u) 1 := by
    have hil_a : il n p = α := rfl
    rw [hil_a, hp_eq]; unfold pencil; rw [mul_add, map_one, one_mul]; ring
  have hmult_scale : ∀ z : ℂ,
      rootMultiplicity z ((pencil n p (il n p)).map (algebraMap ℝ ℂ)) =
      rootMultiplicity z ((pencil n (Phi n u) 1).map (algebraMap ℝ ℂ)) := by
    intro z
    rw [hpen_scale, Polynomial.map_mul, Polynomial.map_C]
    have hαc : (algebraMap ℝ ℂ) α ≠ 0 := by
      rw [ne_eq, map_eq_zero_iff (algebraMap ℝ ℂ) (algebraMap ℝ ℂ).injective]; exact ne_of_gt hil_pos
    have hP1_ne : ((pencil n (Phi n u) 1).map (algebraMap ℝ ℂ)) ≠ 0 := by
      intro h0
      have h0' := (Polynomial.map_eq_zero_iff (algebraMap ℝ ℂ).injective).mp h0
      have hdeg := def_pencil_degree n hn (Phi n u) (Phi_mem_Tspace hn u) 1 one_ne_zero
      rw [h0', natDegree_zero] at hdeg; omega
    rw [Polynomial.rootMultiplicity_mul (mul_ne_zero (by rw [ne_eq, C_eq_zero]; exact hαc) hP1_ne),
        Polynomial.rootMultiplicity_C, zero_add]
  have hcert_scale : ∀ z : ℂ, IsInterlaceCert n p z ↔ IsInterlaceCert n (Phi n u) z := by
    intro z
    unfold IsInterlaceCert
    rw [hp_eq, map_mul, aeval_C, il_C_mul_pos n hil_pos, hPhi_u, hq_il, mul_one]
    have hαc : (algebraMap ℝ ℂ) α = (α : ℂ) := rfl
    have hα_ne : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hil_pos)
    constructor <;> rintro ⟨hm, heq⟩ <;> refine ⟨hm, ?_⟩
    · apply mul_left_cancel₀ hα_ne
      rw [hαc] at heq; simp only [Complex.ofReal_one, mul_one]; linear_combination heq
    · rw [hαc]; simp only [Complex.ofReal_one] at heq; linear_combination (α : ℂ) * heq
  have hexact_scale : p ∈ exactSet n ↔ Phi n u ∈ exactSet n := by
    simp only [exactSet, Set.mem_ofPred_eq, hp_eq, cn_C_mul hil_pos, il_C_mul_pos n hil_pos]
    constructor
    · rintro ⟨_, h⟩; exact ⟨Phi_mem_Tspace hn u, mul_left_cancel₀ (ne_of_gt hil_pos) h⟩
    · rintro ⟨_, h⟩; exact ⟨by rw [← hp_eq]; exact hp, by rw [h]⟩
  have hstep1 := rootMultiplicity_Phi_pencil_one hn huB
  constructor
  · rw [hexact_scale]
    constructor
    · intro hex
      have hcn1 : cn n (Phi n u) = 1 := by rw [hex.2, hPhi_u, hq_il]
      have hu_ex : u ∈ exactCube n := by
        by_contra hnot
        linarith [cn_lt_one_of_notMem_exactCube hn huB hnot]
      obtain ⟨ω, hω_cert, hω_m2⟩ := hstep1.2 hu_ex
      exact ⟨ω, (hcert_scale ω).mpr hω_cert, by rw [hmult_scale ω]; exact hω_m2⟩
    · rintro ⟨ω, _, hω_m2⟩
      rw [hmult_scale ω] at hω_m2
      have hu_ex := (hstep1.1 ω (by omega)).2.2.2
      exact ⟨Phi_mem_Tspace hn u, by rw [cn_eq_one_of_mem_exactCube hn hu_ex, hPhi_u, hq_il]⟩
  · intro z hz2
    rw [hmult_scale z] at hz2 ⊢
    obtain ⟨hm, hc, hm2, _⟩ := hstep1.1 z hz2
    exact ⟨hm, (hcert_scale z).mpr hc, hm2⟩

/-- Theorem II.2(b): `E(n) = C_0 ∪ C_{n/2} ∪ ⋃_{r=1}^{m-1} (C_r ∩ H_r)`, `C_m ∩ H_m = {0}` for
odd `n`; under `Φ^{-1}`, `E(n) ∩ ∂Î*` is the subcomplex `F_m ∪ (F_0 if 2 ∣ n) ∪ ⋃ R_k` of
`∂B_m`, with `Φ(F_m) = C_0 ∩ ∂Î*`, `Φ(F_0) = C_m ∩ ∂Î*` (`n` even) and
`Φ(R_{m-r}) = C_r ∩ H_r ∩ ∂Î*`. -/
theorem thm_II_2_b (n : ℕ) (hn : 2 ≤ n) :
    exactSet n = certCone n 0 ∪ certConeHalf n ∪
        (⋃ r ∈ Finset.Ico 1 (n / 2), (certCone n r ∩ hyperplaneH n r)) ∧
      (Odd n → certCone n (n / 2) ∩ hyperplaneH n (n / 2) = {0}) ∧
      {u | u ∈ cubeB n ∧ Phi n u ∈ exactSet n ∩ IstarBdry n} =
        faceFm n ∪ {u | Even n ∧ u ∈ faceF0 n} ∪ (⋃ k ∈ Finset.Ico 1 (n / 2), ridgeR n k) ∧
      faceFm n ∪ {u | Even n ∧ u ∈ faceF0 n} ∪ (⋃ k ∈ Finset.Ico 1 (n / 2), ridgeR n k) ⊆
        frontier (cubeB n) ∧
      Phi n '' faceFm n = certCone n 0 ∩ IstarBdry n ∧
      (Even n → Phi n '' faceF0 n = certCone n (n / 2) ∩ IstarBdry n) ∧
      ∀ r : ℕ, 1 ≤ r → r < n / 2 →
        Phi n '' ridgeR n (n / 2 - r) = certCone n r ∩ hyperplaneH n r ∩ IstarBdry n := by
  set m := n / 2
  have hsub_front : exactCube n ⊆ frontier (cubeB n) := exactCube_subset_frontier hn
  -- 1. `Phi n '' faceFm n = certCone n 0 ∩ IstarBdry n`
  have hFm_img : Phi n '' faceFm n = certCone n 0 ∩ IstarBdry n := by
    ext p
    simp only [Set.mem_image, Set.mem_inter_iff]
    constructor
    · rintro ⟨u, hu, rfl⟩
      have hI0 : interlaceFun n 0 (Phi n u) = 1 :=
        ((thm_II_1 n hn).2.2.2.2 u hu.1).1.mpr hu.2
      have hil1 : il n (Phi n u) = 1 := le_antisymm (Phi_mem_Istar hn hu.1).2
        (by rw [← hI0]; exact Finset.le_sup' (fun k => interlaceFun n k (Phi n u)) (Finset.mem_range.mpr (by omega)))
      refine ⟨⟨Phi_mem_Tspace hn u, by rw [hI0, hil1]⟩, ?_⟩
      rw [(thm_II_1 n hn).2.2.2.1]; exact ⟨Phi_mem_Tspace hn u, hil1⟩
    · rintro ⟨hC, hbdry⟩
      rw [(thm_II_1 n hn).2.2.2.1] at hbdry
      obtain ⟨u, huB, rfl⟩ := Phi_surj_Istar hn p ⟨hbdry.1, le_of_eq hbdry.2⟩
      have hI0 : interlaceFun n 0 (Phi n u) = 1 := by rw [hC.2, hbdry.2]
      exact ⟨u, ⟨huB, ((thm_II_1 n hn).2.2.2.2 u huB).1.mp hI0⟩, rfl⟩
  -- 2. `Even n → Phi n '' faceF0 n = certCone n m ∩ IstarBdry n`
  have hF0_img : Even n → Phi n '' faceF0 n = certCone n m ∩ IstarBdry n := by
    intro heven
    ext p
    simp only [Set.mem_image, Set.mem_inter_iff]
    constructor
    · rintro ⟨u, hu, rfl⟩
      have hIm : interlaceFun n m (Phi n u) = 1 := by
        apply ((thm_II_1 n hn).2.2.2.2 u hu.1).2.1.mpr
        rcases hu.2 with ⟨i, hi1, hi2⟩
        exact ⟨i, hi1, by rw [cosNode_half_of_even hn heven, hi2]⟩
      have hil1 : il n (Phi n u) = 1 := le_antisymm (Phi_mem_Istar hn hu.1).2
        (by rw [← hIm]; exact Finset.le_sup' (fun k => interlaceFun n k (Phi n u)) (Finset.mem_range.mpr (by omega)))
      refine ⟨⟨Phi_mem_Tspace hn u, by rw [hIm, hil1]⟩, ?_⟩
      rw [(thm_II_1 n hn).2.2.2.1]; exact ⟨Phi_mem_Tspace hn u, hil1⟩
    · rintro ⟨hC, hbdry⟩
      rw [(thm_II_1 n hn).2.2.2.1] at hbdry
      obtain ⟨u, huB, rfl⟩ := Phi_surj_Istar hn p ⟨hbdry.1, le_of_eq hbdry.2⟩
      have hIm : interlaceFun n m (Phi n u) = 1 := by rw [hC.2, hbdry.2]
      rcases ((thm_II_1 n hn).2.2.2.2 u huB).2.1.mp hIm with ⟨i, hi1, hi2⟩
      rw [cosNode_half_of_even hn heven] at hi2
      exact ⟨u, ⟨huB, i, hi1, hi2⟩, rfl⟩
  -- 3. `1 ≤ r < m → Phi n '' ridgeR n (m - r) = certCone n r ∩ hyperplaneH n r ∩ IstarBdry n`
  have hR_img : ∀ r : ℕ, 1 ≤ r → r < m →
      Phi n '' ridgeR n (m - r) = certCone n r ∩ hyperplaneH n r ∩ IstarBdry n := by
    intro r hr1 hr2
    ext p
    simp only [Set.mem_image]
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact (mem_ridgeR_iff_Phi_mem_certCone_inter_H hn hr1 hr2 hu.1).mp hu
    · intro hp
      have hbdry := hp.2
      rw [(thm_II_1 n hn).2.2.2.1] at hbdry
      obtain ⟨u, huB, rfl⟩ := Phi_surj_Istar hn p ⟨hbdry.1, le_of_eq hbdry.2⟩
      exact ⟨u, (mem_ridgeR_iff_Phi_mem_certCone_inter_H hn hr1 hr2 huB).mpr hp, rfl⟩
  -- 4. `{u | u ∈ cubeB n ∧ Phi n u ∈ exactSet n ∩ IstarBdry n} = exactCube n`
  have hpre : {u | u ∈ cubeB n ∧ Phi n u ∈ exactSet n ∩ IstarBdry n} = exactCube n := by
    ext u
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff]
    constructor
    · rintro ⟨huB, hex, hbdry⟩
      rw [(thm_II_1 n hn).2.2.2.1] at hbdry
      by_contra hnot
      have hlt := cn_lt_one_of_notMem_exactCube hn huB hnot
      linarith [hex.2, hbdry.2]
    · intro hu_ex
      have huB := exactCube_subset_cubeB n hu_ex
      have hbdry : Phi n u ∈ IstarBdry n := by
        rw [← (thm_II_1 n hn).2.2.1]
        exact ⟨u, hsub_front hu_ex, rfl⟩
      have hil1 : il n (Phi n u) = 1 := by
        rw [(thm_II_1 n hn).2.2.2.1] at hbdry; exact hbdry.2
      exact ⟨huB, ⟨Phi_mem_Tspace hn u, by rw [cn_eq_one_of_mem_exactCube hn hu_ex, hil1]⟩, hbdry⟩
  -- 5. `Odd n → certCone n m ∩ hyperplaneH n m = {0}`
  have hodd_m : Odd n → certCone n m ∩ hyperplaneH n m = {0} := by
    intro hodd
    ext p
    simp only [Set.mem_inter_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hC, hH⟩
      by_contra hp0
      have hil_pos : 0 < il n p := il_pos_of_ne_zero hn hC.1 hp0
      set q : ℝ[X] := C (il n p)⁻¹ * p
      have hq_C : q ∈ certCone n m := certCone_C_mul_pos (inv_pos.mpr hil_pos) hC
      have hq_H : q ∈ hyperplaneH n m := hyperplaneH_C_mul (il n p)⁻¹ hH
      have hq_il : il n q = 1 := by
        dsimp only [q]; rw [il_C_mul_pos n (inv_pos.mpr hil_pos), inv_mul_cancel₀ (ne_of_gt hil_pos)]
      obtain ⟨u, huB, hPhi⟩ := Phi_surj_Istar hn q ⟨hq_C.1, le_of_eq hq_il⟩
      have hIm : interlaceFun n m (Phi n u) = 1 := by rw [hPhi, hq_C.2, hq_il]
      -- Since `q ∈ certCone n m ∩ hyperplaneH n m` and `il q = 1`, `theta n ^ m` is a double root of `q_1`!
      have hroot : aeval (theta n ^ m) (pencil n q 1) = 0 := by
        unfold pencil; simp only [map_add, map_one, one_mul, map_pow, aeval_X]
        have hth : (theta n ^ m) ^ n = 1 := by
          rw [← pow_mul, mul_comm, pow_mul, theta_pow_n (by omega), one_pow]
        have him : (aeval (theta n ^ m) q).im = 0 := aeval_theta_pow_im_eq_zero hn m hq_C.1
        have hre_q : (aeval (theta n ^ m) q).re = -2 := by
          have : interlaceFun n m q = 1 := by rw [hq_C.2, hq_il]
          unfold interlaceFun at this; linarith
        rw [hth]; apply Complex.ext
        · simp [hre_q]; norm_num
        · simp [him]
      rcases hq_H with ⟨c, hqc, hsum0⟩
      have hderiv0 : aeval (theta n ^ m) (Polynomial.derivative (pencil n q 1)) = 0 := by
        have hroot_c : aeval (theta n ^ m) (pencil n (ofCoeffs n c) 1) = 0 := by rwa [← hqc]
        have hid := two_theta_mul_deriv_pencil_one hn c hroot_c
        rw [← hqc, hsum0, Complex.ofReal_zero, mul_zero] at hid
        have hne : 2 * theta n ^ m ≠ 0 := mul_ne_zero (by norm_num)
          (pow_ne_zero _ (by unfold theta; exact Complex.exp_ne_zero _))
        exact (mul_eq_zero.mp hid).resolve_left hne
      -- Therefore `2 ≤ rootMultiplicity (theta n ^ m) ((pencil n (Phi n u) 1).map _)`!
      set P1 : ℂ[X] := (pencil n q 1).map (algebraMap ℝ ℂ)
      have hP1_ne : P1 ≠ 0 := by
        intro h0
        have h0' := (Polynomial.map_eq_zero_iff (algebraMap ℝ ℂ).injective).mp h0
        have hdeg := def_pencil_degree n hn q hq_C.1 1 one_ne_zero
        rw [h0', natDegree_zero] at hdeg; omega
      have h2 : 2 ≤ rootMultiplicity (theta n ^ m) P1 := by
        have hdvd1 : (X - C (theta n ^ m)) ∣ P1 :=
          Polynomial.dvd_iff_isRoot.mpr (by dsimp only [P1]; rw [Polynomial.IsRoot, Polynomial.eval_map, ← Polynomial.aeval_def]; exact hroot)
        rcases hdvd1 with ⟨f, hf⟩
        have hf0 : f.eval (theta n ^ m) = 0 := by
          have hder := congr_arg (fun g : ℂ[X] => g.eval (theta n ^ m)) (congr_arg Polynomial.derivative hf)
          rw [Polynomial.derivative_mul, Polynomial.derivative_X_sub_C] at hder
          simp only [eval_add, eval_mul, one_mul, eval_sub, eval_X, eval_C, sub_self,
            zero_mul, add_zero] at hder
          have hev2 : (Polynomial.derivative P1).eval (theta n ^ m) =
              aeval (theta n ^ m) (Polynomial.derivative (pencil n q 1)) := by
            dsimp only [P1]; rw [Polynomial.derivative_map, Polynomial.eval_map, Polynomial.aeval_def]
          rw [hev2, hderiv0] at hder; exact hder.symm
        rcases Polynomial.dvd_iff_isRoot.mpr hf0 with ⟨f', rfl⟩
        exact (Polynomial.le_rootMultiplicity_iff hP1_ne).mpr ⟨f', by rw [hf]; ring⟩
      -- Contradiction: on `cubeB n` for odd `n`, `u i ≥ cosNode n m` and `u i ≥ cosNode n (m-1) > cosNode n m` for `i ≥ 1`!
      -- So `rootMultiplicity (theta n ^ m) P1 ≤ 1`!
      have hω_ne1 : theta n ^ m ≠ 1 := theta_pow_ne_one (by omega) (by omega)
      have hω_nem1 : theta n ^ m ≠ -1 := by
        intro h
        have hre := congr_arg Complex.re h
        rw [theta_pow_re] at hre; simp at hre
        linarith [cosNode_half_gt_neg_one_of_odd hn hodd]
      have hP1_fac : P1 = (X + 1 : ℂ[X]) ^ (n % 2) *
          ∏ i : Fin m, ((X ^ 2 - C (2 * u i) * X + 1 : ℝ[X]).map (algebraMap ℝ ℂ)) := by
        dsimp only [P1]; rw [← hPhi, pencil_Phi_one, Polynomial.map_mul, Polynomial.map_pow,
          Polynomial.map_add, Polynomial.map_X, Polynomial.map_one, Polynomial.map_prod]
      have hquad_ne : ∀ i : Fin m, ((X ^ 2 - C (2 * u i) * X + 1 : ℝ[X]).map (algebraMap ℝ ℂ)) ≠ 0 := by
        intro i h0; have := congr_arg (fun g : ℂ[X] => g.eval 0) h0; simp at this
      have hX1_ne : ((X + 1 : ℂ[X]) ^ (n % 2)) ≠ 0 := by
        apply pow_ne_zero; intro h0; have := congr_arg (fun g : ℂ[X] => g.eval 0) h0; simp at this
      have hprod_ne : (∏ i : Fin m, ((X ^ 2 - C (2 * u i) * X + 1 : ℝ[X]).map (algebraMap ℝ ℂ))) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun i _ => hquad_ne i
      rw [hP1_fac, Polynomial.rootMultiplicity_mul (mul_ne_zero hX1_ne hprod_ne),
          rootMultiplicity_X_add_one_pow,
          rootMultiplicity_prod_complex _ _ (fun i _ => hquad_ne i)] at h2
      simp only [hω_nem1, ↓reduceIte, zero_add] at h2
      have hu_Icc : ∀ i : Fin m, -1 ≤ u i ∧ u i ≤ 1 := fun i =>
        ⟨le_trans (Real.neg_one_le_cos _) (huB i).1, le_trans (huB i).2 (Real.cos_le_one _)⟩
      have hnpm : ¬ (theta n ^ m = 1 ∨ theta n ^ m = -1) := fun h => h.elim hω_ne1 hω_nem1
      have hsum_le1 : ∑ i : Fin m, rootMultiplicity (theta n ^ m)
          ((X ^ 2 - C (2 * u i) * X + 1 : ℝ[X]).map (algebraMap ℝ ℂ)) ≤ 1 := by
        rw [Finset.sum_eq_single ⟨0, by omega⟩]
        · rw [rootMultiplicity_quad_complex (hu_Icc _).1 (hu_Icc _).2, theta_pow_norm, theta_pow_re]
          simp only [true_and, hnpm, ↓reduceIte]; split_ifs <;> omega
        · intro i _ hi
          rw [rootMultiplicity_quad_complex (hu_Icc i).1 (hu_Icc i).2, theta_pow_norm, theta_pow_re]
          have hgt : cosNode n m < u i := by
            have h1 := (huB i).1
            have hi0 : 0 < i.1 := by by_contra h; exact hi (Fin.ext (by dsimp; omega))
            have h3 := cosNode_strictAnti hn (show m - i.1 < m by omega) le_rfl
            linarith
          have hnot : cosNode n m ≠ u i := ne_of_lt hgt
          simp only [hnot, and_false, ↓reduceIte]
        · intro hnot; exact absurd (Finset.mem_univ _) hnot
      omega
    · rintro rfl
      exact ⟨certCone_zero n m, hyperplaneH_zero n m⟩
  -- 6. Global cone identity `exactSet n = certCone n 0 ∪ certConeHalf n ∪ ⋃_{r=1}^{m-1} (certCone n r ∩ H_r)`
  have hglobal : exactSet n = certCone n 0 ∪ certConeHalf n ∪
      (⋃ r ∈ Finset.Ico 1 m, (certCone n r ∩ hyperplaneH n r)) := by
    ext p
    by_cases hp0 : p = 0
    · subst hp0
      simp only [Set.mem_union, (def_cn_il_be n hn).2.2.2.1, certCone_zero, true_or]
    · constructor
      · intro hex
        have hil_pos : 0 < il n p := il_pos_of_ne_zero hn hex.1 hp0
        set q : ℝ[X] := C (il n p)⁻¹ * p
        have hq_il : il n q = 1 := by
          dsimp only [q]; rw [il_C_mul_pos n (inv_pos.mpr hil_pos), inv_mul_cancel₀ (ne_of_gt hil_pos)]
        have hq_ex : q ∈ exactSet n := (def_cn_il_be n hn).2.2.2.2 p hex (il n p)⁻¹ (inv_pos.mpr hil_pos)
        have hq_bdry : q ∈ IstarBdry n := by rw [(thm_II_1 n hn).2.2.2.1]; exact ⟨hq_ex.1, hq_il⟩
        obtain ⟨u, huB, hPhi⟩ := Phi_surj_Istar hn q ⟨hq_ex.1, le_of_eq hq_il⟩
        have hu_ex : u ∈ exactCube n := by
          rw [← hpre]; exact ⟨huB, hPhi ▸ hq_ex, hPhi ▸ hq_bdry⟩
        have hp_rec : p = C (il n p) * q := by
          dsimp only [q]; rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ (ne_of_gt hil_pos), map_one, one_mul]
        rw [hp_rec]
        rcases hu_ex with (huFm | ⟨heven, huF0⟩) | huR
        · left; left
          have hq_C0 : q ∈ certCone n 0 := by
            have : q ∈ Phi n '' faceFm n := ⟨u, huFm, hPhi⟩
            rw [hFm_img] at this; exact this.1
          exact certCone_C_mul_pos hil_pos hq_C0
        · left; right
          have hq_Cm : q ∈ certCone n m := by
            have : q ∈ Phi n '' faceF0 n := ⟨u, huF0, hPhi⟩
            rw [hF0_img heven] at this; exact this.1
          exact ⟨heven, certCone_C_mul_pos hil_pos hq_Cm⟩
        · right
          simp only [Set.mem_iUnion, Finset.mem_Ico] at huR ⊢
          rcases huR with ⟨k, ⟨hk1, hk2⟩, huRk⟩
          refine ⟨m - k, ⟨by omega, by omega⟩, ?_⟩
          have hq_mem : q ∈ certCone n (m - k) ∩ hyperplaneH n (m - k) ∩ IstarBdry n := by
            rw [← hR_img (m - k) (by omega) (by omega)]
            exact ⟨u, by rwa [show m - (m - k) = k by omega], hPhi⟩
          exact ⟨certCone_C_mul_pos hil_pos hq_mem.1.1, hyperplaneH_C_mul (il n p) hq_mem.1.2⟩
      · intro hmem
        -- First extract `p ∈ Tspace n` from whichever cone `p` lies in:
        have hp_T : p ∈ Tspace n := by
          rcases hmem with (hC0 | hCh) | hR
          · exact hC0.1
          · exact hCh.2.1
          · simp only [Set.mem_iUnion] at hR
            rcases hR with ⟨r, _, hCr, _⟩
            exact hCr.1
        have hil_pos : 0 < il n p := il_pos_of_ne_zero hn hp_T hp0
        set q : ℝ[X] := C (il n p)⁻¹ * p
        have hq_T : q ∈ Tspace n := Tspace_C_mul _ hp_T
        have hq_il : il n q = 1 := by
          dsimp only [q]; rw [il_C_mul_pos n (inv_pos.mpr hil_pos), inv_mul_cancel₀ (ne_of_gt hil_pos)]
        have hq_bdry : q ∈ IstarBdry n := by rw [(thm_II_1 n hn).2.2.2.1]; exact ⟨hq_T, hq_il⟩
        have hq_ex : q ∈ exactSet n := by
          rcases hmem with (hC0 | ⟨heven, hCm⟩) | hR
          · have hmem' : q ∈ certCone n 0 ∩ IstarBdry n := ⟨certCone_C_mul_pos (inv_pos.mpr hil_pos) hC0, hq_bdry⟩
            rw [← hFm_img] at hmem'
            rcases hmem' with ⟨u, hu, hPhi_q⟩
            rw [← hPhi_q] at hq_il ⊢
            exact ⟨Phi_mem_Tspace hn u, by rw [cn_eq_one_of_mem_exactCube hn (Or.inl (Or.inl hu)), hq_il]⟩
          · have hmem' : q ∈ certCone n m ∩ IstarBdry n := ⟨certCone_C_mul_pos (inv_pos.mpr hil_pos) hCm, hq_bdry⟩
            rw [← hF0_img heven] at hmem'
            rcases hmem' with ⟨u, hu, hPhi_q⟩
            rw [← hPhi_q] at hq_il ⊢
            exact ⟨Phi_mem_Tspace hn u, by rw [cn_eq_one_of_mem_exactCube hn (Or.inl (Or.inr ⟨heven, hu⟩)), hq_il]⟩
          · simp only [Set.mem_iUnion, Finset.mem_Ico] at hR
            rcases hR with ⟨r, ⟨hr1, hr2⟩, hCr, hHr⟩
            have hmem' : q ∈ certCone n r ∩ hyperplaneH n r ∩ IstarBdry n :=
              ⟨⟨certCone_C_mul_pos (inv_pos.mpr hil_pos) hCr, hyperplaneH_C_mul _ hHr⟩, hq_bdry⟩
            rw [← hR_img r hr1 hr2] at hmem'
            rcases hmem' with ⟨u, hu, hPhi_q⟩
            rw [← hPhi_q] at hq_il ⊢
            have hu_ex : u ∈ exactCube n := Or.inr (Set.mem_iUnion.mpr
              ⟨m - r, Set.mem_iUnion.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, hu⟩⟩)
            exact ⟨Phi_mem_Tspace hn u, by rw [cn_eq_one_of_mem_exactCube hn hu_ex, hq_il]⟩
        have hp_rec : p = C (il n p) * q := by
          dsimp only [q]; rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ (ne_of_gt hil_pos), map_one, one_mul]
        rw [hp_rec]
        exact (def_cn_il_be n hn).2.2.2.2 q hq_ex (il n p) hil_pos
  exact ⟨hglobal, hodd_m, hpre, hsub_front, hFm_img, hF0_img, hR_img⟩

/-- Theorem II.2(a), remark on M-R p. 39: `E(n) ∩ C_j` is the union of the pieces
`C_j ∩ C_0`, `C_j ∩ C_{n/2}` and `C_j ∩ C_r ∩ H_r` (`1 ≤ r ≤ m - 1`), every nonzero point of
which carries a double interlace certificate. -/
theorem thm_II_2_a_cones (n : ℕ) (hn : 2 ≤ n) (j : ℕ) (_hj : j ≤ n / 2) :
    exactSet n ∩ certCone n j = (certCone n j ∩ certCone n 0) ∪ (certCone n j ∩ certConeHalf n) ∪
      (⋃ r ∈ Finset.Ico 1 (n / 2), (certCone n j ∩ certCone n r ∩ hyperplaneH n r)) ∧
    ∀ p ∈ exactSet n ∩ certCone n j, p ≠ 0 → ∃ ω : ℂ, IsInterlaceCert n p ω ∧
      rootMultiplicity ω ((pencil n p (il n p)).map (algebraMap ℝ ℂ)) = 2 := by
  constructor
  · rw [(thm_II_2_b n hn).1]
    ext p
    simp only [Set.mem_inter_iff, Set.mem_union, Set.mem_iUnion, Finset.mem_Ico]
    tauto
  · intro p hp hp0
    exact (thm_II_2_a n hn p hp.1.1 hp0).1.mp hp.1

end MandelRobinsBoundingErrorAndExactness
