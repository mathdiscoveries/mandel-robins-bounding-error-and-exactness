/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import MandelRobinsBoundingErrorAndExactness.PartII.Exactness

set_option autoImplicit false

/-! Part II, Theorem II.4(a) and II.4(b) (Arithmetic Dichotomy for Rational Exact Polynomials):
- `thm_II_4_a`: for odd prime `q`, `E(q) ∩ ℚ[x] = C_0 ∩ ℚ[x]`, no `C_0 ∩ C_r` (`1 ≤ r ≤ m`) has
  a nonzero rational polynomial, and `C_0` is the unique minimal rational exact FOIC face.
- `thm_II_4_b_exist`: interlace-rational exact polynomials outside `C_0 ∪ C_{n/2}` exist iff
  `n ≥ 4` is composite.
- `thm_II_4_b_order`: characterization of admissible double-root orders `d ∣ n`, `d ≥ 3`.
- `thm_II_4_b_four`: `n = 4` ray `ℚ_{>0} x^2`.
- `thm_II_4_b_family`: positive-dimensional rational families for composite `n ≥ 6`.
- `thm_II_4_b_single_ray` gives a single rational ray for `d = n = 2^a` with `a ≥ 2`.
- `thm_II_4_b_eight`: `poly8 ∈ E(8) ∩ ℤ[x]` with `il = cn = 5/2 + 2√2 ∉ ℚ`. -/

@[expose] public noncomputable section

namespace MandelRobinsBoundingErrorAndExactness

open Polynomial Real Filter Topology
open scoped Classical

/-! ## Section 1: `IsRatPoly` algebra and cyclotomic divisibility over `ℚ` -/

lemma isRatPoly_iff_exists_rat (p : ℝ[X]) :
    IsRatPoly p ↔ ∃ P : ℚ[X], p = P.map (algebraMap ℚ ℝ) := by
  constructor
  · intro hp
    choose q hq using hp
    refine ⟨∑ j ∈ Finset.range (p.natDegree + 1), C (q j) * X ^ j, ?_⟩
    ext j
    rw [Polynomial.coeff_map, Polynomial.finsetSum_coeff]
    simp only [coeff_C_mul, coeff_X_pow]
    by_cases hj : j ≤ p.natDegree
    · rw [Finset.sum_eq_single j]
      · simp [hq j]
      · intro b _ hbj; simp [Ne.symm hbj]
      · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
    · have hsum0 : ∑ x ∈ Finset.range (p.natDegree + 1), q x * (if j = x then 1 else 0) = 0 := by
        apply Finset.sum_eq_zero; intro b hb
        have hne : j ≠ b := by have := Finset.mem_range.mp hb; omega
        simp [hne]
      rw [hsum0, map_zero]
      exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  · rintro ⟨P, rfl⟩ j
    exact ⟨P.coeff j, by rw [Polynomial.coeff_map]; rfl⟩

lemma isRatPoly_of_map_rat (P : ℚ[X]) : IsRatPoly (P.map (algebraMap ℚ ℝ)) :=
  (isRatPoly_iff_exists_rat _).mpr ⟨P, rfl⟩

lemma isRatPoly_C (q : ℚ) : IsRatPoly (C (q : ℝ)) := by
  rw [isRatPoly_iff_exists_rat]; exact ⟨C q, by simp⟩

private lemma isRatPoly_X : IsRatPoly (X : ℝ[X]) := by
  rw [isRatPoly_iff_exists_rat]; exact ⟨X, by simp⟩

lemma isRatPoly_one : IsRatPoly (1 : ℝ[X]) := by
  rw [isRatPoly_iff_exists_rat]; exact ⟨1, by simp⟩

lemma isRatPoly_add {p q : ℝ[X]} (hp : IsRatPoly p) (hq : IsRatPoly q) : IsRatPoly (p + q) := by
  rcases (isRatPoly_iff_exists_rat p).mp hp with ⟨P, rfl⟩
  rcases (isRatPoly_iff_exists_rat q).mp hq with ⟨Q, rfl⟩
  rw [← Polynomial.map_add]; exact isRatPoly_of_map_rat _

lemma isRatPoly_sub {p q : ℝ[X]} (hp : IsRatPoly p) (hq : IsRatPoly q) : IsRatPoly (p - q) := by
  rcases (isRatPoly_iff_exists_rat p).mp hp with ⟨P, rfl⟩
  rcases (isRatPoly_iff_exists_rat q).mp hq with ⟨Q, rfl⟩
  rw [← Polynomial.map_sub]; exact isRatPoly_of_map_rat _

lemma isRatPoly_mul {p q : ℝ[X]} (hp : IsRatPoly p) (hq : IsRatPoly q) : IsRatPoly (p * q) := by
  rcases (isRatPoly_iff_exists_rat p).mp hp with ⟨P, rfl⟩
  rcases (isRatPoly_iff_exists_rat q).mp hq with ⟨Q, rfl⟩
  rw [← Polynomial.map_mul]; exact isRatPoly_of_map_rat _

lemma isRatPoly_pow {p : ℝ[X]} (hp : IsRatPoly p) (k : ℕ) : IsRatPoly (p ^ k) := by
  rcases (isRatPoly_iff_exists_rat p).mp hp with ⟨P, rfl⟩
  rw [← Polynomial.map_pow]; exact isRatPoly_of_map_rat _

lemma isRatPoly_prod {ι : Type*} (s : Finset ι) (f : ι → ℝ[X]) (hf : ∀ i ∈ s, IsRatPoly (f i)) :
    IsRatPoly (∏ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => simpa using isRatPoly_one
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact isRatPoly_mul (hf a (Finset.mem_insert_self _ _)) (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma isRatPoly_cyclotomic (d : ℕ) : IsRatPoly (cyclotomic d ℝ) := by
  rw [isRatPoly_iff_exists_rat]
  exact ⟨cyclotomic d ℚ, (Polynomial.map_cyclotomic d (algebraMap ℚ ℝ)).symm⟩

/-- Fundamental primitive root of unity `theta n ^ r` has exact order `n / gcd n r`. -/
lemma isPrimitiveRoot_theta_pow {n r : ℕ} (hn : 0 < n) :
    IsPrimitiveRoot (theta n ^ r) (n / Nat.gcd n r) := by
  have hprim1 : IsPrimitiveRoot (theta n) n := by
    unfold theta
    have h := Complex.isPrimitiveRoot_exp n (by omega)
    convert h using 2
  set g := Nat.gcd n r
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left r hn
  have hgn : g ∣ n := Nat.gcd_dvd_left n r
  have hgr : g ∣ r := Nat.gcd_dvd_right n r
  rw [IsPrimitiveRoot.iff_def]
  refine ⟨?_, ?_⟩
  · rw [← pow_mul]
    have hmul : r * (n / g) = (r / g) * n := by
      have h1 := Nat.div_mul_cancel hgn
      have h2 := Nat.div_mul_cancel hgr
      have h3 : g * (r * (n / g)) = g * ((r / g) * n) := by
        calc g * (r * (n / g)) = r * (n / g * g) := by ring
          _ = r * n := by rw [h1]
          _ = (r / g * g) * n := by rw [h2]
          _ = g * ((r / g) * n) := by ring
      exact Nat.eq_of_mul_eq_mul_left hg_pos h3
    rw [hmul, mul_comm, pow_mul, hprim1.pow_eq_one, one_pow]
  · intro l hl
    rw [← pow_mul] at hl
    have hdvd : n ∣ r * l := hprim1.dvd_of_pow_eq_one (r * l) hl
    have hcop : Nat.Coprime (n / g) (r / g) := Nat.coprime_div_gcd_div_gcd hg_pos
    have hdvd' : (n / g) ∣ (r / g) * l := by
      rcases hdvd with ⟨k, hk⟩
      refine ⟨k, ?_⟩
      apply Nat.eq_of_mul_eq_mul_left hg_pos
      have h1 := Nat.div_mul_cancel hgn
      have h2 := Nat.div_mul_cancel hgr
      calc g * ((r / g) * l) = (r / g * g) * l := by ring
        _ = r * l := by rw [h2]
        _ = n * k := hk
        _ = (n / g * g) * k := by rw [h1]
        _ = g * (n / g * k) := by ring
    exact hcop.dvd_of_dvd_mul_left hdvd'

/-- If `ζ : ℂ` is a primitive `d`-th root of unity (`d ≥ 1`) and `P : ℚ[X]` vanishes at `ζ`,
then `cyclotomic d ℚ ∣ P`. -/
lemma cyclotomic_dvd_of_aeval_zero {d : ℕ} (hd : 0 < d) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ d)
    {P : ℚ[X]} (hP : aeval ζ P = 0) : cyclotomic d ℚ ∣ P := by
  have hirr : Irreducible (cyclotomic d ℚ) := Polynomial.cyclotomic.irreducible_rat hd
  have hcyc_zero : aeval ζ (cyclotomic d ℚ) = 0 := by
    have : NeZero d := ⟨by omega⟩
    have hr := (Polynomial.isRoot_cyclotomic_iff (n := d) (μ := ζ)).mpr hζ
    rw [Polynomial.aeval_def, ← Polynomial.eval_map, Polynomial.map_cyclotomic]
    exact hr
  set g : ℚ[X] := EuclideanDomain.gcd (cyclotomic d ℚ) P
  have hg_dvd_cyc : g ∣ cyclotomic d ℚ := EuclideanDomain.gcd_dvd_left _ _
  have hg_dvd_P : g ∣ P := EuclideanDomain.gcd_dvd_right _ _
  rcases hirr.dvd_iff.mp hg_dvd_cyc with hunit | hassoc
  · exfalso
    rcases hunit with ⟨u, hu⟩
    have hbez : g = cyclotomic d ℚ * EuclideanDomain.gcdA (cyclotomic d ℚ) P +
        P * EuclideanDomain.gcdB (cyclotomic d ℚ) P := EuclideanDomain.gcd_eq_gcd_ab _ _
    have h1 : (1 : ℚ[X]) = (u⁻¹ : ℚ[X]ˣ) * g := by rw [← hu]; exact (Units.inv_mul u).symm
    have hev := congr_arg (aeval ζ) h1
    rw [map_one, map_mul, hbez, map_add, map_mul, map_mul, hcyc_zero, hP, zero_mul, zero_mul,
        add_zero, mul_zero] at hev
    exact one_ne_zero hev
  · exact dvd_trans hassoc.dvd hg_dvd_P

/-- If `ζ : ℂ` is a primitive `d`-th root of unity (`d ≥ 1`) and `ζ` has multiplicity `≥ 2` in
`P.map (algebraMap ℚ ℂ)` (`P : ℚ[X]`), then `(cyclotomic d ℚ) ^ 2 ∣ P`. -/
lemma cyclotomic_sq_dvd_of_rootMultiplicity_ge_two {d : ℕ} (hd : 0 < d) {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ d) {P : ℚ[X]}
    (h2 : 2 ≤ rootMultiplicity ζ (P.map (algebraMap ℚ ℂ))) :
    (cyclotomic d ℚ) ^ 2 ∣ P := by
  by_cases hP0 : P = 0
  · subst hP0; exact dvd_zero _
  have hPc_ne : P.map (algebraMap ℚ ℂ) ≠ 0 :=
    mt (Polynomial.map_eq_zero_iff (algebraMap ℚ ℂ).injective).mp hP0
  have hP_zero : aeval ζ P = 0 := by
    have h1 : 0 < rootMultiplicity ζ (P.map (algebraMap ℚ ℂ)) := by omega
    have hr := (Polynomial.rootMultiplicity_pos hPc_ne).mp h1
    simpa [Polynomial.IsRoot, Polynomial.aeval_def, Polynomial.eval_map] using hr
  obtain ⟨Q, hQ⟩ := cyclotomic_dvd_of_aeval_zero hd hζ hP_zero
  -- Show `rootMultiplicity ζ (cyclotomic d ℂ) = 1` (since `cyclotomic d ℂ ∣ X^d - 1`, whose derivative is `d X^(d-1)` ≠ 0 at `ζ`)
  have hcyc_mult : rootMultiplicity ζ (cyclotomic d ℂ) ≤ 1 := by
    have hdvd : cyclotomic d ℂ ∣ (X ^ d - 1 : ℂ[X]) := by
      rw [← Polynomial.prod_cyclotomic_eq_X_pow_sub_one hd ℂ]
      exact Finset.dvd_prod_of_mem _ (Nat.mem_divisors.mpr ⟨dvd_refl d, by omega⟩)
    have hXd_ne : (X ^ d - 1 : ℂ[X]) ≠ 0 := by
      intro h0; have := congr_arg (fun f : ℂ[X] => f.eval 0) h0
      simp [zero_pow (by omega : d ≠ 0)] at this
    have hle : rootMultiplicity ζ (cyclotomic d ℂ) ≤ rootMultiplicity ζ (X ^ d - 1 : ℂ[X]) :=
      Polynomial.rootMultiplicity_le_rootMultiplicity_of_dvd hXd_ne hdvd ζ
    have hXd_mult : rootMultiplicity ζ (X ^ d - 1 : ℂ[X]) ≤ 1 := by
      by_contra hge; push Not at hge
      have hdvd2 : (X - C ζ) ^ 2 ∣ (X ^ d - 1 : ℂ[X]) :=
        (Polynomial.le_rootMultiplicity_iff hXd_ne).mp hge
      rcases hdvd2 with ⟨f, hf⟩
      have hder := congr_arg (fun g : ℂ[X] => g.eval ζ) (congr_arg Polynomial.derivative hf)
      rw [Polynomial.derivative_sub, Polynomial.derivative_X_pow, Polynomial.derivative_one, sub_zero,
          Polynomial.derivative_mul, Polynomial.derivative_pow] at hder
      simp only [eval_mul, eval_C, eval_pow, eval_X, eval_add, eval_sub, sub_self,
        zero_pow (by omega : 2 - 1 ≠ 0), zero_pow (by norm_num : (2 : ℕ) ≠ 0),
        mul_zero, zero_mul, zero_add] at hder
      have hd_ne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hζ_ne : ζ ≠ 0 := hζ.ne_zero (by omega)
      exact mul_ne_zero hd_ne (pow_ne_zero _ hζ_ne) hder
    exact le_trans hle hXd_mult
  have hQ_zero : aeval ζ Q = 0 := by
    have hP_map : P.map (algebraMap ℚ ℂ) = cyclotomic d ℂ * Q.map (algebraMap ℚ ℂ) := by
      rw [hQ, Polynomial.map_mul, Polynomial.map_cyclotomic]
    rw [hP_map, Polynomial.rootMultiplicity_mul (by rwa [← hP_map])] at h2
    have hQ_pos : 0 < rootMultiplicity ζ (Q.map (algebraMap ℚ ℂ)) := by omega
    have hQc_ne : Q.map (algebraMap ℚ ℂ) ≠ 0 := fun h0 => by
      rw [h0, mul_zero] at hP_map; exact hPc_ne hP_map
    have hr := (Polynomial.rootMultiplicity_pos hQc_ne).mp hQ_pos
    simpa [Polynomial.IsRoot, Polynomial.aeval_def, Polynomial.eval_map] using hr
  obtain ⟨R, hR⟩ := cyclotomic_dvd_of_aeval_zero hd hζ hQ_zero
  exact ⟨R, by rw [hQ, hR]; ring⟩

/-! ## Section 2: Theorem II.4(a) — Odd Primes -/

/-- For odd prime `q`, `E(q) ∩ ℚ[x] = C_0 ∩ ℚ[x]`, no `C_0 ∩ C_r` (`1 ≤ r ≤ q/2`) contains a
nonzero rational polynomial, and `C_0` is the unique minimal rational exact FOIC face. -/
theorem thm_II_4_a (q : ℕ) (hq : q.Prime) (hodd : Odd q) :
    exactSet q ∩ {p | IsRatPoly p} = certCone q 0 ∩ {p | IsRatPoly p} ∧
      (∀ r : ℕ, 1 ≤ r → r ≤ q / 2 → ∀ p ∈ certCone q 0 ∩ certCone q r, IsRatPoly p → p = 0) ∧
      ∀ F : Set ℝ[X], IsMinRatExactFace q F ↔ F = certCone q 0 := by
  have hq3 : 3 ≤ q := by
    have h2 := hq.two_le
    rcases hodd with ⟨k, rfl⟩; omega
  have hq2 : 2 ≤ q := by omega
  have hq_pos : 0 < q := by omega
  set m := q / 2
  have hqm : 2 * m + 1 = q := by rcases hodd with ⟨k, rfl⟩; dsimp only [m]; omega
  -- Part 1: `exactSet q ∩ IsRatPoly = certCone q 0 ∩ IsRatPoly`
  have hpart1 : exactSet q ∩ {p | IsRatPoly p} = certCone q 0 ∩ {p | IsRatPoly p} := by
    ext p
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hex, hrat⟩
      refine ⟨?_, hrat⟩
      rw [(thm_II_2_b q hq2).1] at hex
      rcases hex with (hC0 | ⟨heven, _⟩) | hR
      · exact hC0
      · exfalso; exact (Nat.not_even_iff_odd.mpr hodd) heven
      · simp only [Set.mem_iUnion, Finset.mem_Ico] at hR
        rcases hR with ⟨r, ⟨hr1, hr2⟩, hCr, hHr⟩
        -- Show `p = 0 ∈ certCone q 0`!
        rcases hHr with ⟨c, rfl, hsum⟩
        -- Every `c i` is rational since `(ofCoeffs q c).coeff (i.1 + 1) = c i` (as `q` is odd)!
        have hc_rat : ∀ i : Fin m, ∃ a : ℚ, c i = a := by
          intro i
          have hcf := ofCoeffs_coeff q c (i.1 + 1) (by omega) (by omega)
          have hne : q ≠ 2 * (i.1 + 1) := by omega
          simp only [hne, ↓reduceIte] at hcf
          have hidx : (⟨i.1 + 1 - 1, by omega⟩ : Fin m) = i := Fin.ext rfl
          rw [hidx] at hcf
          rcases hrat (i.1 + 1) with ⟨a, ha⟩
          exact ⟨a, by linarith⟩
        choose cq hcq using hc_rat
        -- Construct `F : ℚ[X]` vanishing at `ζ = theta q`:
        let F : ℚ[X] := ∑ i : Fin m,
          C (cq i * ((q : ℚ) - 2 * ((i.1 : ℚ) + 1))) *
            (X ^ ((r * (i.1 + 1)) % q) - X ^ (q - (r * (i.1 + 1)) % q))
        have hmod_bounds : ∀ i : Fin m, 1 ≤ (r * (i.1 + 1)) % q ∧ (r * (i.1 + 1)) % q < q := by
          intro i
          refine ⟨?_, Nat.mod_lt _ hq_pos⟩
          by_contra h0; push Not at h0
          have hdvd : q ∣ r * (i.1 + 1) := Nat.dvd_of_mod_eq_zero (by omega)
          rcases hq.dvd_mul.mp hdvd with h1 | h2
          · have := Nat.le_of_dvd (by omega) h1; omega
          · have := Nat.le_of_dvd (by omega) h2; omega
        have hF_eval : aeval (theta q) F = 0 := by
          dsimp only [F]
          rw [map_sum]
          have hterm : ∀ i : Fin m,
              aeval (theta q) (C (cq i * ((q : ℚ) - 2 * ((i.1 : ℚ) + 1))) *
                (X ^ ((r * (i.1 + 1)) % q) - X ^ (q - (r * (i.1 + 1)) % q))) =
              2 * Complex.I * (((c i * ((q : ℝ) - 2 * ((i.1 : ℝ) + 1)) *
                Real.sin (2 * π * r * ((i.1 : ℝ) + 1) / q)) : ℝ) : ℂ) := by
            intro i
            simp only [map_mul, map_sub, map_pow, aeval_C, aeval_X]
            have h1 : theta q ^ ((r * (i.1 + 1)) % q) = theta q ^ (r * (i.1 + 1)) := by
              have hdiv := Nat.div_add_mod (r * (i.1 + 1)) q
              conv_rhs => rw [← hdiv, pow_add, pow_mul, theta_pow_n hq_pos, one_pow, one_mul]
            have h2 : theta q ^ (q - (r * (i.1 + 1)) % q) = starRingEnd ℂ (theta q ^ (r * (i.1 + 1))) := by
              rw [← theta_pow_conj hq_pos (le_of_lt (hmod_bounds i).2), h1]
            rw [h1, h2]
            have harg : theta q ^ (r * (i.1 + 1)) =
                Complex.exp (↑(2 * π * (r : ℝ) * ((i.1 : ℝ) + 1) / q) * Complex.I) := by
              rw [theta_pow_eq]; congr 1; push_cast; ring
            have hsub_sin : theta q ^ (r * (i.1 + 1)) - starRingEnd ℂ (theta q ^ (r * (i.1 + 1))) =
                2 * Complex.I * ((Real.sin (2 * π * (r : ℝ) * ((i.1 : ℝ) + 1) / q) : ℝ) : ℂ) := by
              rw [harg]
              apply Complex.ext
              · simp only [Complex.sub_re, Complex.conj_re, sub_self, Complex.mul_re,
                  Complex.re_ofNat, Complex.im_ofNat, Complex.I_re, Complex.I_im,
                  Complex.ofReal_re, Complex.ofReal_im]
                ring
              · simp only [Complex.sub_im, Complex.conj_im, Complex.exp_ofReal_mul_I_im,
                  Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat, Complex.I_re, Complex.I_im,
                  Complex.ofReal_re, Complex.ofReal_im]
                ring
            rw [hsub_sin]
            have hq_eq : (algebraMap ℚ ℂ) (cq i) = ((c i : ℝ) : ℂ) := by rw [hcq i]; rfl
            simp only [hq_eq, map_natCast, map_ofNat, map_add, map_one, Complex.ofReal_mul,
              Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_natCast, Complex.ofReal_ofNat,
              Complex.ofReal_one]
            ring
          calc ∑ i : Fin m, aeval (theta q) _
              = ∑ i : Fin m, 2 * Complex.I * (((c i * ((q : ℝ) - 2 * ((i.1 : ℝ) + 1)) *
                  Real.sin (2 * π * r * ((i.1 : ℝ) + 1) / q)) : ℝ) : ℂ) := Finset.sum_congr rfl fun i _ => hterm i
            _ = 2 * Complex.I * ((∑ i : Fin m, c i * ((q : ℝ) - 2 * ((i.1 : ℝ) + 1)) *
                  Real.sin (2 * π * r * ((i.1 : ℝ) + 1) / q) : ℝ) : ℂ) := by
                rw [← Finset.mul_sum, Complex.ofReal_sum]
            _ = 0 := by rw [hsum, Complex.ofReal_zero, mul_zero]
        have hprim : IsPrimitiveRoot (theta q) q := by
          simpa using isPrimitiveRoot_theta_pow (n := q) (r := 1) hq_pos
        obtain ⟨G, hFG⟩ := cyclotomic_dvd_of_aeval_zero hq_pos hprim hF_eval
        have hF_deg : F.natDegree ≤ q - 1 := by
          dsimp only [F]
          apply le_trans (Polynomial.natDegree_sum_le _ _)
          rw [Finset.fold_max_le]
          refine ⟨Nat.zero_le _, fun i _ => ?_⟩
          apply le_trans (Polynomial.natDegree_C_mul_le _ _)
          apply le_trans (Polynomial.natDegree_sub_le _ _)
          have hb := hmod_bounds i
          simp only [natDegree_X_pow]
          exact max_le (by omega) (by omega)
        have hF_c0 : F.coeff 0 = 0 := by
          dsimp only [F]
          rw [Polynomial.finsetSum_coeff]
          apply Finset.sum_eq_zero; intro i _
          have hb := hmod_bounds i
          rw [coeff_C_mul, coeff_sub, coeff_X_pow, coeff_X_pow]
          simp [show (0 : ℕ) ≠ (r * (i.1 + 1)) % q by omega,
                show (0 : ℕ) ≠ q - (r * (i.1 + 1)) % q by omega]
        have hcyc_deg : (cyclotomic q ℚ).natDegree = q - 1 := by
          rw [Polynomial.natDegree_cyclotomic, Nat.totient_prime hq]
        have hcyc_c0 : (cyclotomic q ℚ).coeff 0 = 1 := by
          have : Fact (Nat.Prime q) := ⟨hq⟩
          rw [Polynomial.cyclotomic_prime ℚ q, Polynomial.finsetSum_coeff]
          rw [Finset.sum_eq_single 0]
          · simp
          · intro b _ hb0; simp [Ne.symm hb0]
          · intro hnot; exact absurd (Finset.mem_range.mpr hq_pos) hnot
        have hG0 : G = 0 := by
          by_contra hGne
          have hcyc_ne : cyclotomic q ℚ ≠ 0 := Polynomial.cyclotomic_ne_zero q ℚ
          have hmul_deg := Polynomial.natDegree_mul hcyc_ne hGne
          rw [← hFG, hcyc_deg] at hmul_deg
          have hG_deg : G.natDegree = 0 := by omega
          have hGC := Polynomial.eq_C_of_natDegree_eq_zero hG_deg
          have hc0 : F.coeff 0 = G.coeff 0 := by
            conv_lhs => rw [hFG, hGC]
            rw [Polynomial.coeff_mul_C, hcyc_c0, one_mul]
          rw [hF_c0] at hc0
          exact hGne (by rw [hGC, ← hc0, map_zero])
        have hF0 : F = 0 := by rw [hFG, hG0, mul_zero]
        -- Extract `cq i = 0` for every `i : Fin m` by reading coeff `(r * (i.1 + 1)) % q` of `F = 0`!
        have hc0_all : c = 0 := by
          ext i
          have hcf := congr_arg (fun f : ℚ[X] => f.coeff ((r * (i.1 + 1)) % q)) hF0
          dsimp only [F] at hcf
          rw [coeff_zero, Polynomial.finsetSum_coeff] at hcf
          have huniq_pos : ∀ j : Fin m, (r * (i.1 + 1)) % q = (r * (j.1 + 1)) % q → j = i := by
            intro j hmod
            rcases le_or_gt (r * (j.1 + 1)) (r * (i.1 + 1)) with hle | hlt
            · have h1 : q ∣ r * (i.1 + 1) - r * (j.1 + 1) := (Nat.modEq_iff_dvd' hle).mp hmod.symm
              rw [← Nat.mul_sub_left_distrib] at h1
              rcases hq.dvd_mul.mp h1 with hr_dvd | hsub_dvd
              · exfalso; have := Nat.le_of_dvd (by omega) hr_dvd; omega
              · by_cases heq : i.1 + 1 = j.1 + 1
                · exact Fin.ext (by omega)
                · exfalso
                  have hjle : j.1 + 1 ≤ i.1 + 1 := Nat.le_of_mul_le_mul_left hle (by omega)
                  have := Nat.le_of_dvd (by omega : 0 < (i.1 + 1) - (j.1 + 1)) hsub_dvd; omega
            · have h1 : q ∣ r * (j.1 + 1) - r * (i.1 + 1) := (Nat.modEq_iff_dvd' (le_of_lt hlt)).mp hmod
              rw [← Nat.mul_sub_left_distrib] at h1
              rcases hq.dvd_mul.mp h1 with hr_dvd | hsub_dvd
              · exfalso; have := Nat.le_of_dvd (by omega) hr_dvd; omega
              · by_cases heq : j.1 + 1 = i.1 + 1
                · exact Fin.ext (by omega)
                · exfalso
                  have hile : i.1 + 1 ≤ j.1 + 1 := Nat.le_of_mul_le_mul_left (le_of_lt hlt) (by omega)
                  have := Nat.le_of_dvd (by omega : 0 < (j.1 + 1) - (i.1 + 1)) hsub_dvd; omega
          have hdisj_neg : ∀ j : Fin m, (r * (i.1 + 1)) % q ≠ q - (r * (j.1 + 1)) % q := by
            intro j heq
            have hsum_q : (r * (i.1 + 1)) % q + (r * (j.1 + 1)) % q = q := by
              have := (hmod_bounds j).2; omega
            have hdvd : q ∣ r * ((i.1 + 1) + (j.1 + 1)) := by
              rw [mul_add]
              apply Nat.dvd_of_mod_eq_zero
              rw [Nat.add_mod, hsum_q, Nat.mod_self]
            rcases hq.dvd_mul.mp hdvd with hr_dvd | hadd_dvd
            · have := Nat.le_of_dvd (by omega) hr_dvd; omega
            · have := Nat.le_of_dvd (by omega) hadd_dvd; omega
          rw [Finset.sum_eq_single i] at hcf
          · rw [coeff_C_mul, coeff_sub, coeff_X_pow, coeff_X_pow] at hcf
            simp only [↓reduceIte, hdisj_neg i, sub_zero, mul_one] at hcf
            have hne_q2i : ((q : ℚ) - 2 * ((i.1 : ℚ) + 1)) ≠ 0 := by
              intro hz
              have hq_nat : (q : ℚ) = ((2 * (i.1 + 1) : ℕ) : ℚ) := by push_cast; linarith
              have : q = 2 * (i.1 + 1) := by exact_mod_cast hq_nat
              omega
            have hcqi0 : cq i = 0 := (mul_eq_zero.mp hcf).resolve_right hne_q2i
            rw [hcq i, hcqi0]; simp
          · intro j _ hji
            rw [coeff_C_mul, coeff_sub, coeff_X_pow, coeff_X_pow]
            have hne1 : (r * (i.1 + 1)) % q ≠ (r * (j.1 + 1)) % q := fun h => hji (huniq_pos j h)
            simp [hne1, hdisj_neg j]
          · intro hnot; exact absurd (Finset.mem_univ _) hnot
        rw [hc0_all, ofCoeffs_zero]; exact certCone_zero q 0
    · rintro ⟨hC0, hrat⟩
      refine ⟨?_, hrat⟩
      rw [(thm_II_2_b q hq2).1]; left; left; exact hC0
  -- Part 2: `∀ r ∈ [1, q/2], ∀ p ∈ C_0 ∩ C_r, IsRatPoly p → p = 0`
  have hpart2 : ∀ r : ℕ, 1 ≤ r → r ≤ q / 2 → ∀ p ∈ certCone q 0 ∩ certCone q r, IsRatPoly p → p = 0 := by
    intro r hr1 hr2 p ⟨hC0, hCr⟩ hrat
    rcases (isRatPoly_iff_exists_rat p).mp hrat with ⟨P, rfl⟩
    have hT : P.map (algebraMap ℚ ℝ) ∈ Tspace q := hC0.1
    have hP0 : P.coeff 0 = 0 := by
      have h := hT.1 0 (Or.inl rfl)
      rw [Polynomial.coeff_map] at h
      exact (map_eq_zero_iff (algebraMap ℚ ℝ) (algebraMap ℚ ℝ).injective).mp h
    have hP_deg : P.natDegree ≤ q - 1 := by
      by_contra hgt; push Not at hgt
      have hne : P.coeff P.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr (by
        intro h0; rw [h0, natDegree_zero] at hgt; omega)
      have h0 := hT.1 P.natDegree (Or.inr (by omega))
      rw [Polynomial.coeff_map] at h0
      exact hne ((map_eq_zero_iff (algebraMap ℚ ℝ) (algebraMap ℚ ℝ).injective).mp h0)
    -- `I_r(p) = I_0(p)` gives `aeval (theta q ^ r) P = aeval 1 P = P.eval 1`!
    have hIeq : interlaceFun q r (P.map (algebraMap ℚ ℝ)) = interlaceFun q 0 (P.map (algebraMap ℚ ℝ)) := by
      rw [hCr.2, hC0.2]
    have heval_eq : aeval (theta q ^ r) P = ((P.eval 1 : ℚ) : ℂ) := by
      have hre_eq : (aeval (theta q ^ r) (P.map (algebraMap ℚ ℝ))).re =
          (aeval (1 : ℂ) (P.map (algebraMap ℚ ℝ))).re := by
        unfold interlaceFun at hIeq; simp only [pow_zero] at hIeq; linarith
      have him_eq : (aeval (theta q ^ r) (P.map (algebraMap ℚ ℝ))).im = 0 :=
        aeval_theta_pow_im_eq_zero hq2 r hT
      have h1_val : aeval (1 : ℂ) (P.map (algebraMap ℚ ℝ)) = ((P.eval 1 : ℚ) : ℂ) := by
        rw [Polynomial.aeval_map_algebraMap, ← map_one (algebraMap ℚ ℂ),
            Polynomial.aeval_algebraMap_apply]
        rfl
      have hmap_aeval : aeval (theta q ^ r) (P.map (algebraMap ℚ ℝ)) = aeval (theta q ^ r) P := by
        rw [Polynomial.aeval_map_algebraMap]
      rw [← hmap_aeval]
      apply Complex.ext
      · rw [hre_eq, h1_val]
      · rw [him_eq]; simp
    set G : ℚ[X] := P - C (P.eval 1)
    have hG_zero : aeval (theta q ^ r) G = 0 := by
      dsimp only [G]; rw [map_sub, aeval_C, heval_eq]; simp
    have hprim_r : IsPrimitiveRoot (theta q ^ r) q := by
      have h1 := isPrimitiveRoot_theta_pow (n := q) (r := r) hq_pos
      have hgcd : Nat.gcd q r = 1 := by
        have hcop : Nat.Coprime q r := hq.coprime_iff_not_dvd.mpr fun hd => by
          have := Nat.le_of_dvd (by omega) hd; omega
        exact hcop.gcd_eq_one
      simpa [hgcd] using h1
    obtain ⟨H, hGH⟩ := cyclotomic_dvd_of_aeval_zero hq_pos hprim_r hG_zero
    have hG_deg : G.natDegree ≤ q - 1 :=
      le_trans (Polynomial.natDegree_sub_le _ _) (max_le hP_deg (by simp))
    have hcyc_deg : (cyclotomic q ℚ).natDegree = q - 1 := by
      rw [Polynomial.natDegree_cyclotomic, Nat.totient_prime hq]
    have hH_deg : H.natDegree = 0 := by
      by_cases hH0 : H = 0
      · rw [hH0, natDegree_zero]
      · have hmul := Polynomial.natDegree_mul (Polynomial.cyclotomic_ne_zero q ℚ) hH0
        rw [← hGH, hcyc_deg] at hmul; omega
    have hHC := Polynomial.eq_C_of_natDegree_eq_zero hH_deg
    have hG_eval1 : G.eval 1 = 0 := by dsimp only [G]; simp
    have hcyc_eval1 : (cyclotomic q ℚ).eval 1 = (q : ℚ) := by
      have : Fact (Nat.Prime q) := ⟨hq⟩
      rw [Polynomial.cyclotomic_prime ℚ q, Polynomial.eval_finsetSum]
      simp
    have hH0_val : H.coeff 0 = 0 := by
      have h1 := congr_arg (fun f : ℚ[X] => f.eval 1) hGH
      rw [hG_eval1, hHC, eval_mul, eval_C, hcyc_eval1] at h1
      exact (mul_eq_zero.mp h1.symm).resolve_left (Nat.cast_ne_zero.mpr (by omega))
    have hG0 : G = 0 := by rw [hGH, hHC, hH0_val, map_zero, mul_zero]
    have hP_eq_C : P = C (P.eval 1) := sub_eq_zero.mp hG0
    have hPeval1 : P.eval 1 = 0 := by
      have := congr_arg (fun f : ℚ[X] => f.coeff 0) hP_eq_C
      rw [hP0, coeff_C_zero] at this; exact this.symm
    have hP_zero : P = 0 := by rw [hP_eq_C, hPeval1, map_zero]
    rw [hP_zero, Polynomial.map_zero]
  -- Part 3: `IsMinRatExactFace q F ↔ F = certCone q 0`
  have hC0_face : IsFoicFace q (certCone q 0) := by
    refine ⟨{0}, Finset.singleton_nonempty 0, by intro r hr; simp at hr ⊢; omega, ?_⟩
    ext p; simp [foicFace, certCone]
  have hC0_has : HasRatExact q (certCone q 0) := by
    set w : ℝ[X] := -∑ j ∈ Finset.Ioo 0 q, (X : ℝ[X]) ^ j
    have hw_T : w ∈ Tspace q := by
      have hw_coeff : ∀ j : ℕ, w.coeff j = if 0 < j ∧ j < q then (-1 : ℝ) else 0 := by
        intro j; dsimp only [w]
        rw [coeff_neg, Polynomial.finsetSum_coeff]
        simp only [coeff_X_pow]
        by_cases hj : 0 < j ∧ j < q
        · simp only [hj.1, hj.2, and_self, ↓reduceIte]
          rw [Finset.sum_eq_single j]
          · simp
          · intro b _ hbj; simp [Ne.symm hbj]
          · intro hnot; exact absurd (Finset.mem_Ioo.mpr hj) hnot
        · simp only [hj, ↓reduceIte]
          have h0 : ∑ x ∈ Finset.Ioo 0 q, (if j = x then (1 : ℝ) else 0) = 0 := by
            apply Finset.sum_eq_zero; intro b hb
            have hne : j ≠ b := fun h => hj (h ▸ Finset.mem_Ioo.mp hb)
            simp [hne]
          rw [h0, neg_zero]
      refine ⟨fun j hj => ?_, fun j hj1 hj2 => ?_⟩
      · rw [hw_coeff]; have hnot : ¬ (0 < j ∧ j < q) := by rcases hj with rfl | hge <;> omega
        simp only [hnot, ↓reduceIte]
      · rw [hw_coeff, hw_coeff]
        have h1 : 0 < j ∧ j < q := ⟨by omega, hj2⟩
        have h2 : 0 < q - j ∧ q - j < q := ⟨by omega, by omega⟩
        simp only [h1.1, h1.2, h2.1, h2.2, and_self, ↓reduceIte]
    have hw_ne : w ≠ 0 := by
      intro h0
      have h1 := congr_arg (fun f : ℝ[X] => f.eval 1) h0
      dsimp only [w] at h1
      rw [eval_zero, eval_neg, Polynomial.eval_finsetSum] at h1
      simp only [eval_pow, eval_X, one_pow, Finset.sum_const, Nat.card_Ioo, Nat.sub_zero,
        nsmul_eq_mul, mul_one] at h1
      have : (0 : ℝ) < ((q - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < q - 1 by omega)
      linarith
    have hw_rat : IsRatPoly w := by
      rw [isRatPoly_iff_exists_rat]
      refine ⟨-∑ j ∈ Finset.Ioo 0 q, (X : ℚ[X]) ^ j, ?_⟩
      simp [w, Polynomial.map_neg, Polynomial.map_sum, Polynomial.map_pow, Polynomial.map_X]
    have hw_I0 : interlaceFun q 0 w = ((q : ℝ) - 1) / 2 := by
      unfold interlaceFun; dsimp only [w]
      rw [pow_zero, map_neg, map_sum]
      simp only [map_pow, aeval_X, one_pow, Finset.sum_const, Nat.card_Ioo, Nat.sub_zero,
        nsmul_eq_mul, mul_one, Complex.neg_re, Complex.natCast_re]
      rw [Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one]; ring
    have hw_Ir : ∀ r : ℕ, 1 ≤ r → r ≤ q / 2 → interlaceFun q r w = -(1 / 2 : ℝ) := by
      intro r hr1 hr2
      unfold interlaceFun; dsimp only [w]
      have hgeom : ∑ j ∈ Finset.range q, (theta q ^ r) ^ j = 0 := by
        have h1 := geom_sum_mul (theta q ^ r) q
        rw [← pow_mul, mul_comm r q, pow_mul, theta_pow_n hq_pos, one_pow, sub_self] at h1
        have hne : theta q ^ r - 1 ≠ 0 := sub_ne_zero.mpr (theta_pow_ne_one hr1 (by omega))
        exact (mul_eq_zero.mp h1).resolve_right hne
      have hsplit : Finset.range q = insert 0 (Finset.Ioo 0 q) := by
        ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ioo]; omega
      rw [hsplit, Finset.sum_insert (by simp), pow_zero] at hgeom
      have hsum_val : ∑ j ∈ Finset.Ioo 0 q, (theta q ^ r) ^ j = -1 := by linear_combination hgeom
      rw [map_neg, map_sum]
      simp only [map_pow, aeval_X]
      rw [hsum_val]; simp
    have hw_il : il q w = ((q : ℝ) - 1) / 2 := by
      apply le_antisymm
      · unfold il; rw [Finset.sup'_le_iff]; intro r hr
        have hrm : r ≤ q / 2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
        by_cases hr0 : r = 0
        · rw [hr0, hw_I0]
        · rw [hw_Ir r (by omega) hrm]
          have : (3 : ℝ) ≤ q := by exact_mod_cast hq3
          linarith
      · rw [← hw_I0]; exact Finset.le_sup' (fun k => interlaceFun q k w) (Finset.mem_range.mpr (by omega))
    have hw_C0 : w ∈ certCone q 0 := ⟨hw_T, by rw [hw_I0, hw_il]⟩
    have hw_ex : w ∈ exactSet q := by rw [(thm_II_2_b q hq2).1]; left; left; exact hw_C0
    exact ⟨w, hw_C0, hw_ne, hw_rat, hw_ex⟩
  have hface_unique : ∀ F : Set ℝ[X], IsFoicFace q F → HasRatExact q F → F = certCone q 0 := by
    rintro F ⟨A, hA_ne, hA_sub, rfl⟩ ⟨p, hpF, hp0, hrat, hex⟩
    have hp_C0 : p ∈ certCone q 0 := by
      have : p ∈ exactSet q ∩ {p | IsRatPoly p} := ⟨hex, hrat⟩
      rw [hpart1] at this; exact this.1
    have hA_eq : A = {0} := by
      ext r
      simp only [Finset.mem_singleton]
      constructor
      · intro hr
        by_contra hr0
        have hrm : r ≤ q / 2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp (hA_sub hr))
        exact hp0 (hpart2 r (by omega) hrm p ⟨hp_C0, hpF.2 r hr⟩ hrat)
      · rintro rfl
        rcases hA_ne with ⟨r0, hr0⟩
        by_cases h0 : r0 = 0
        · rwa [← h0]
        · exfalso
          have hrm : r0 ≤ q / 2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp (hA_sub hr0))
          exact hp0 (hpart2 r0 (by omega) hrm p ⟨hp_C0, hpF.2 r0 hr0⟩ hrat)
    rw [hA_eq]
    ext f; simp [foicFace, certCone]
  refine ⟨hpart1, hpart2, fun F => ?_⟩
  constructor
  · rintro ⟨hF_face, hF_has, _⟩
    exact hface_unique F hF_face hF_has
  · rintro rfl
    exact ⟨hC0_face, hC0_has, fun F' hF' _ hF'_has => hface_unique F' hF' hF'_has⟩

/-! ## Section 3: Cyclotomic quadratic factorization on `orderSet n d` and `takenSlots n d` -/

/-- For admissible `(n, d)` (`d ∣ n`, `d ≥ 3`, and `d < n` if `Odd n`), `orderSet n d` has
cardinality `φ(d) / 2`, elements pairwise separated by `≥ 2`, and
`cyclotomic d ℝ = ∏ r ∈ orderSet n d, (X^2 - C (2 cosNode n r) * X + 1)`. -/
private lemma orderSet_props {n d : ℕ} (hn : 2 ≤ n) (hd : d ∣ n) (hd3 : 3 ≤ d)
    (hadm : Even n ∨ (Odd n ∧ d < n)) :
    (orderSet n d).card * 2 = d.totient ∧
    (∀ r₁ ∈ orderSet n d, ∀ r₂ ∈ orderSet n d, r₁ < r₂ → r₁ + 2 ≤ r₂) ∧
    (takenSlots n d).card = d.totient ∧
    cyclotomic d ℝ = ∏ r ∈ orderSet n d, (X ^ 2 - C (2 * cosNode n r) * X + 1) := by
  have hn_pos : 0 < n := by omega
  have hd_pos : 0 < d := by omega
  set m := n / 2
  -- First, show that `r ∈ orderSet n d` iff `1 ≤ r < m` and `n / gcd n r = d`, and that
  -- `S := (Finset.range n).filter (fun r => n / gcd n r = d)` has cardinality `d.totient`
  -- and splits disjointly into `orderSet n d` and `(orderSet n d).image (fun r => n - r)`!
  set S : Finset ℕ := (Finset.range n).filter (fun r => n / Nat.gcd n r = d)
  have hS_no_zero : 0 ∉ S := by
    simp only [S, Finset.mem_filter, Finset.mem_range, Nat.gcd_zero_right]
    rintro ⟨_, h⟩; rw [Nat.div_self hn_pos] at h; omega
  have hS_no_half : ∀ r ∈ S, 2 * r ≠ n := by
    intro r hr h2r
    have hdiv := (Finset.mem_filter.mp hr).2
    have hgcd : Nat.gcd n r = r := by
      have : r ∣ n := ⟨2, by omega⟩
      rw [Nat.gcd_comm, Nat.gcd_eq_left this]
    rw [hgcd] at hdiv
    have : n / r = 2 := by rw [← h2r, Nat.mul_div_cancel _ (by omega)]
    omega
  have hS_no_m_odd : Odd n → m ∉ S := by
    intro hodd hmS
    have hdiv := (Finset.mem_filter.mp hmS).2
    have hgcd : Nat.gcd n m = 1 := by
      rcases hodd with ⟨k, rfl⟩
      have hm_eq : (2 * k + 1) / 2 = k := by omega
      dsimp only [m]; rw [hm_eq]
      have : Nat.Coprime (2 * k + 1) k := by
        rw [Nat.coprime_iff_gcd_eq_one]
        apply Nat.eq_one_of_dvd_one
        have hd1 : Nat.gcd (2 * k + 1) k ∣ 2 * k + 1 := Nat.gcd_dvd_left _ _
        have hd2 : Nat.gcd (2 * k + 1) k ∣ k := Nat.gcd_dvd_right _ _
        have hd3' : Nat.gcd (2 * k + 1) k ∣ 2 * k := dvd_mul_of_dvd_right hd2 2
        exact (Nat.dvd_add_right hd3').mp hd1
      exact this
    rw [hgcd, Nat.div_one] at hdiv
    rcases hadm with heven | ⟨_, hlt⟩
    · exact (Nat.not_even_iff_odd.mpr hodd) heven
    · omega
  have hS_symm : ∀ r ∈ S, n - r ∈ S := by
    intro r hr
    have hr_lt : r < n := Finset.mem_range.mp (Finset.mem_filter.mp hr).1
    have hr_ne0 : r ≠ 0 := fun h => hS_no_zero (h ▸ hr)
    have hdiv := (Finset.mem_filter.mp hr).2
    rw [Finset.mem_filter, Finset.mem_range]
    refine ⟨by omega, ?_⟩
    have hgcd : Nat.gcd n (n - r) = Nat.gcd n r := by
      apply Nat.dvd_antisymm
      · exact Nat.dvd_gcd (Nat.gcd_dvd_left _ _)
          (by
            have h1' : Nat.gcd n (n - r) ∣ n := Nat.gcd_dvd_left _ _
            have h2' : Nat.gcd n (n - r) ∣ n - r := Nat.gcd_dvd_right _ _
            have h3' := Nat.dvd_sub h1' h2'
            rwa [Nat.sub_sub_self (le_of_lt hr_lt)] at h3')
      · exact Nat.dvd_gcd (Nat.gcd_dvd_left _ _) (Nat.dvd_sub (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _))
    rw [hgcd]; exact hdiv
  have hS_split : S = orderSet n d ∪ (orderSet n d).image (fun r => n - r) := by
    ext r
    simp only [Finset.mem_union, Finset.mem_image, orderSet, Finset.mem_filter, Finset.mem_Ico]
    constructor
    · intro hrS
      have hr_lt : r < n := Finset.mem_range.mp (Finset.mem_filter.mp hrS).1
      have hr_div := (Finset.mem_filter.mp hrS).2
      have hr_ne0 : r ≠ 0 := fun h => hS_no_zero (h ▸ hrS)
      by_cases hlt_m : r < m
      · left; exact ⟨⟨by omega, hlt_m⟩, hr_div⟩
      · right
        have hgt_m : m < r := by
          by_contra hle
          have hrm : r = m := by omega
          rcases Nat.even_or_odd n with heven | hodd
          · exact hS_no_half r hrS (by rcases heven with ⟨k, rfl⟩; dsimp only [m] at hrm; omega)
          · exact hS_no_m_odd hodd (hrm ▸ hrS)
        have hnrS := hS_symm r hrS
        have hr_lt : r < n := Finset.mem_range.mp (Finset.mem_filter.mp hrS).1
        have hnr_lt_m : n - r < m := by
          rcases Nat.even_or_odd n with ⟨k, hk⟩ | hodd
          · dsimp only [m] at hgt_m ⊢; omega
          · have hnr_ne_m : n - r ≠ m := fun heq => hS_no_m_odd hodd (heq ▸ hnrS)
            rcases hodd with ⟨k, hk⟩; dsimp only [m] at hgt_m hnr_ne_m ⊢; omega
        exact ⟨n - r, ⟨⟨by omega, hnr_lt_m⟩, (Finset.mem_filter.mp hnrS).2⟩, by omega⟩
    · rintro (⟨⟨hr1, hr2⟩, hdiv⟩ | ⟨s, ⟨⟨hs1, hs2⟩, hdiv⟩, rfl⟩)
      · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hdiv⟩
      · exact hS_symm s (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hdiv⟩)
  have hS_disj : Disjoint (orderSet n d) ((orderSet n d).image (fun r => n - r)) := by
    rw [Finset.disjoint_left]
    intro r hr1 hr2
    rcases Finset.mem_image.mp hr2 with ⟨s, hs, hrs⟩
    have h1 := (Finset.mem_Ico.mp (Finset.mem_filter.mp hr1).1).2
    have h2 := (Finset.mem_Ico.mp (Finset.mem_filter.mp hs).1).2
    omega
  -- Show `S.card = d.totient` via explicit bijection `s ∈ {1..d-1 | gcd s d = 1} ↦ (n / d) * s`!
  have hS_card : S.card = d.totient := by
    set T : Finset ℕ := (Finset.range d).filter (fun s => Nat.Coprime d s)
    have hT_card : T.card = d.totient := by
      dsimp only [T]; rw [Nat.totient_eq_card_coprime]
    rcases hd with ⟨q, hq⟩
    have hq_pos : 0 < q := by
      by_contra h0; push Not at h0; rw [show q = 0 by omega, mul_zero] at hq; omega
    have hbij : S = T.image (fun s => q * s) := by
      ext r
      simp only [S, T, Finset.mem_filter, Finset.mem_range, Finset.mem_image]
      constructor
      · rintro ⟨hr_lt, hdiv⟩
        have hgcd_eq : Nat.gcd n r = q := by
          have h1 : d * Nat.gcd n r = d * q := by
            rw [← hq, ← hdiv]; exact Nat.div_mul_cancel (Nat.gcd_dvd_left n r)
          exact Nat.eq_of_mul_eq_mul_left hd_pos h1
        have hq_dvd_r : q ∣ r := hgcd_eq ▸ Nat.gcd_dvd_right n r
        rcases hq_dvd_r with ⟨s, rfl⟩
        refine ⟨s, ⟨?_, ?_⟩, rfl⟩
        · nlinarith
        · rw [Nat.coprime_iff_gcd_eq_one]
          have h2 : Nat.gcd (d * q) (q * s) = q := by rwa [← hq]
          rw [mul_comm d q, Nat.gcd_mul_left] at h2
          have h3 : q * Nat.gcd d s = q * 1 := by linarith
          exact Nat.eq_of_mul_eq_mul_left hq_pos h3
      · rintro ⟨s, ⟨hs_lt, hcop⟩, rfl⟩
        refine ⟨by nlinarith, ?_⟩
        rw [hq, mul_comm d q, Nat.gcd_mul_left, hcop.gcd_eq_one, mul_one, Nat.mul_div_cancel_left d hq_pos]
    rw [hbij, Finset.card_image_of_injective _ (fun a b hab => Nat.eq_of_mul_eq_mul_left hq_pos hab), hT_card]
  have hord_card : (orderSet n d).card * 2 = d.totient := by
    rw [← hS_card, hS_split, Finset.card_union_of_disjoint hS_disj,
        Finset.card_image_of_injOn (fun a ha b hb hab => by
          have ha2 := (Finset.mem_Ico.mp (Finset.mem_filter.mp ha).1).2
          have hb2 := (Finset.mem_Ico.mp (Finset.mem_filter.mp hb).1).2
          omega)]
    omega
  -- Separation `r₁ + 2 ≤ r₂` for `r₁ < r₂ ∈ orderSet n d`:
  have hsep : ∀ r₁ ∈ orderSet n d, ∀ r₂ ∈ orderSet n d, r₁ < r₂ → r₁ + 2 ≤ r₂ := by
    intro r₁ hr₁ r₂ hr₂ hlt
    rcases hd with ⟨q, hq⟩
    have hq_pos : 0 < q := by
      by_contra h0; push Not at h0; rw [show q = 0 by omega, mul_zero] at hq; omega
    have hdiv1 := (Finset.mem_filter.mp hr₁).2
    have hdiv2 := (Finset.mem_filter.mp hr₂).2
    have hg1 : Nat.gcd n r₁ = q := by
      have h1 : d * Nat.gcd n r₁ = d * q := by
        rw [← hq, ← hdiv1]; exact Nat.div_mul_cancel (Nat.gcd_dvd_left n r₁)
      exact Nat.eq_of_mul_eq_mul_left hd_pos h1
    have hg2 : Nat.gcd n r₂ = q := by
      have h2 : d * Nat.gcd n r₂ = d * q := by
        rw [← hq, ← hdiv2]; exact Nat.div_mul_cancel (Nat.gcd_dvd_left n r₂)
      exact Nat.eq_of_mul_eq_mul_left hd_pos h2
    by_cases hq2 : 2 ≤ q
    · rcases (hg1 ▸ Nat.gcd_dvd_right n r₁) with ⟨s₁, rfl⟩
      rcases (hg2 ▸ Nat.gcd_dvd_right n r₂) with ⟨s₂, rfl⟩
      have hs : s₁ < s₂ := lt_of_mul_lt_mul_left hlt (Nat.zero_le q)
      nlinarith
    · have hq1 : q = 1 := by omega
      have hdn : n = d := by rw [hq, hq1, mul_one]
      have heven : Even n := by
        rcases hadm with h | ⟨_, hlt_d⟩
        · exact h
        · omega
      rcases heven with ⟨k, hk⟩
      have h2dvd : 2 ∣ n := ⟨k, by omega⟩
      have hodd1 : ¬ 2 ∣ r₁ := fun h2r => by
        have h2g : 2 ∣ Nat.gcd n r₁ := Nat.dvd_gcd h2dvd h2r
        rw [hg1, hq1] at h2g; omega
      have hodd2 : ¬ 2 ∣ r₂ := fun h2r => by
        have h2g : 2 ∣ Nat.gcd n r₂ := Nat.dvd_gcd h2dvd h2r
        rw [hg2, hq1] at h2g; omega
      omega
  -- Card of `takenSlots n d`:
  have htaken_card : (takenSlots n d).card = d.totient := by
    unfold takenSlots
    rw [Finset.card_biUnion]
    · have hpair : ∀ r ∈ orderSet n d, ({m - r - 1, m - r} : Finset ℕ).card = 2 := by
        intro r hr
        have hr2 := (Finset.mem_Ico.mp (Finset.mem_filter.mp hr).1).2
        exact Finset.card_pair (by omega)
      rw [Finset.sum_congr rfl hpair, Finset.sum_const, smul_eq_mul, hord_card]
    · intro r₁ hr₁ r₂ hr₂ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx1 hx2
      have hr1_lt := (Finset.mem_Ico.mp (Finset.mem_filter.mp hr₁).1).2
      have hr2_lt := (Finset.mem_Ico.mp (Finset.mem_filter.mp hr₂).1).2
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have := hsep r₁ hr₁ r₂ hr₂ hlt; omega
      · have := hsep r₂ hr₂ r₁ hr₁ hgt; omega
  -- Cyclotomic polynomial identity `cyclotomic d ℝ = ∏ r ∈ orderSet n d, (X^2 - C (2 cosNode n r) * X + 1)`:
  have hcyc_eq : cyclotomic d ℝ = ∏ r ∈ orderSet n d, (X ^ 2 - C (2 * cosNode n r) * X + 1) := by
    apply Polynomial.map_injective (algebraMap ℝ ℂ) (algebraMap ℝ ℂ).injective
    rw [Polynomial.map_cyclotomic, Polynomial.map_prod]
    set P : ℂ[X] := ∏ r ∈ orderSet n d, ((X ^ 2 - C (2 * cosNode n r) * X + 1 : ℝ[X]).map (algebraMap ℝ ℂ))
    have hP_fac : P = ∏ r ∈ S, (X - C (theta n ^ r) : ℂ[X]) := by
      dsimp only [P]
      rw [hS_split, Finset.prod_union hS_disj,
          Finset.prod_image (fun a ha b hb hab => by
            have ha2 := (Finset.mem_Ico.mp (Finset.mem_filter.mp ha).1).2
            have hb2 := (Finset.mem_Ico.mp (Finset.mem_filter.mp hb).1).2
            omega),
          ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun r hr => ?_
      have hr_lt : r < m := (Finset.mem_Ico.mp (Finset.mem_filter.mp hr).1).2
      have hquad : ((X ^ 2 - C (2 * cosNode n r) * X + 1 : ℝ[X]).map (algebraMap ℝ ℂ)) =
          (X - C (theta n ^ r)) * (X - C (theta n ^ (n - r))) := by
        have hsum : theta n ^ r + theta n ^ (n - r) = ((2 * cosNode n r : ℝ) : ℂ) := by
          rw [← theta_pow_conj hn_pos (by omega : r ≤ n)]
          apply Complex.ext
          · simp only [Complex.add_re, Complex.conj_re, Complex.ofReal_re, theta_pow_re]; ring
          · simp only [Complex.add_im, Complex.conj_im, Complex.ofReal_im]; ring
        have hprod : theta n ^ r * theta n ^ (n - r) = 1 := by
          rw [← pow_add, show r + (n - r) = n by omega, theta_pow_n hn_pos]
        simp only [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow,
          Polynomial.map_C, Polynomial.map_X, Polynomial.map_one]
        have halg : (algebraMap ℝ ℂ) (2 * cosNode n r) = ((2 * cosNode n r : ℝ) : ℂ) := rfl
        rw [halg, ← hsum]
        calc (X : ℂ[X]) ^ 2 - C (theta n ^ r + theta n ^ (n - r)) * X + 1
            = (X - C (theta n ^ r)) * (X - C (theta n ^ (n - r))) + (1 - C (theta n ^ r * theta n ^ (n - r))) := by
              rw [map_add, map_mul]; ring
          _ = (X - C (theta n ^ r)) * (X - C (theta n ^ (n - r))) := by rw [hprod, map_one, sub_self, add_zero]
      exact hquad
    rw [hP_fac]
    -- Both `cyclotomic d ℂ` and `∏ r ∈ S, (X - C (theta n ^ r))` are monic of degree `d.totient`,
    -- and every `theta n ^ r` (`r ∈ S`) is a distinct root of `cyclotomic d ℂ`!
    have hmonic1 : (cyclotomic d ℂ).Monic := Polynomial.cyclotomic.monic d ℂ
    have hmonic2 : (∏ r ∈ S, (X - C (theta n ^ r) : ℂ[X])).Monic :=
      Polynomial.monic_prod_of_monic _ _ fun r _ => Polynomial.monic_X_sub_C _
    have hdeg1 : (cyclotomic d ℂ).natDegree = d.totient := Polynomial.natDegree_cyclotomic d ℂ
    have hdeg2 : (∏ r ∈ S, (X - C (theta n ^ r) : ℂ[X])).natDegree = d.totient := by
      rw [Polynomial.natDegree_prod_of_monic _ _ fun r _ => Polynomial.monic_X_sub_C _]
      simp only [Polynomial.natDegree_X_sub_C, Finset.sum_const, smul_eq_mul, mul_one, hS_card]
    have hdvd : (∏ r ∈ S, (X - C (theta n ^ r) : ℂ[X])) ∣ cyclotomic d ℂ := by
      have : NeZero d := ⟨by omega⟩
      have hgen : ∀ s : Finset ℕ, s ⊆ S → (∏ r ∈ s, (X - C (theta n ^ r) : ℂ[X])) ∣ cyclotomic d ℂ := by
        intro s hs
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          rw [Finset.prod_insert ha]
          have haS : a ∈ S := hs (Finset.mem_insert_self a s)
          have ha_lt : a < n := Finset.mem_range.mp (Finset.mem_filter.mp haS).1
          have ha_prim : IsPrimitiveRoot (theta n ^ a) d := by
            have := isPrimitiveRoot_theta_pow (n := n) (r := a) hn_pos
            rwa [(Finset.mem_filter.mp haS).2] at this
          have ha_dvd : (X - C (theta n ^ a) : ℂ[X]) ∣ cyclotomic d ℂ :=
            Polynomial.dvd_iff_isRoot.mpr (Polynomial.isRoot_cyclotomic_iff.mpr ha_prim)
          have hcop : IsCoprime (X - C (theta n ^ a) : ℂ[X]) (∏ r ∈ s, (X - C (theta n ^ r))) := by
            apply IsCoprime.prod_right
            intro b hb
            have hbS : b ∈ S := hs (Finset.mem_insert_of_mem hb)
            have hb_lt : b < n := Finset.mem_range.mp (Finset.mem_filter.mp hbS).1
            have hne : theta n ^ a ≠ theta n ^ b := fun heq =>
              ha ((theta_pow_injOn hn_pos (Finset.mem_range.mpr ha_lt) (Finset.mem_range.mpr hb_lt) heq) ▸ hb)
            exact Polynomial.isCoprime_X_sub_C_of_isUnit_sub (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hne))
          exact hcop.mul_dvd ha_dvd (ih (Finset.Subset.trans (Finset.subset_insert _ _) hs))
      exact hgen S Finset.Subset.rfl
    rcases hdvd with ⟨q, hq⟩
    have hq_ne : q ≠ 0 := fun h0 => Polynomial.cyclotomic_ne_zero d ℂ (by rw [hq, h0, mul_zero])
    have hq_deg : q.natDegree = 0 := by
      have hmul := Polynomial.natDegree_mul hmonic2.ne_zero hq_ne
      rw [← hq, hdeg1, hdeg2] at hmul; omega
    have hqC := Polynomial.eq_C_of_natDegree_eq_zero hq_deg
    have hlc : q.coeff 0 = 1 := by
      have h1 := hmonic1.leadingCoeff
      rw [hq, hqC, Polynomial.leadingCoeff_mul, hmonic2.leadingCoeff, one_mul, Polynomial.leadingCoeff_C] at h1
      exact h1
    rw [hq, hqC, hlc, map_one, mul_one]
  exact ⟨hord_card, hsep, htaken_card, hcyc_eq⟩

/-- Every `IsFamilyPoint n d u` (for admissible `(n, d)`) produces an interlace-rational exact
polynomial `Phi n u ∈ (E(n) ∩ ℚ[x]) \ (C_0 ∪ C_{n/2})` with `il = 1` and `Φ_d^2 ∣ p_1`. -/
private lemma familyPoint_props {n d : ℕ} (hn : 2 ≤ n) (hd : d ∣ n) (hd3 : 3 ≤ d)
    (hadm : Even n ∨ (Odd n ∧ d < n)) {u : Fin (n / 2) → ℝ} (hu : IsFamilyPoint n d u) :
    u ∈ cubeB n ∧
    Phi n u ∈ Tspace n ∧ IsRatPoly (Phi n u) ∧ il n (Phi n u) = 1 ∧
    Phi n u ∈ exactSet n ∧ Phi n u ∉ certCone n 0 ∪ certConeHalf n ∧
    (cyclotomic d ℝ) ^ 2 ∣ pencil n (Phi n u) 1 := by
  let m := n / 2
  obtain ⟨hord_card, hsep, htaken_card, hcyc_eq⟩ := orderSet_props hn hd hd3 hadm
  -- Helper: each slot `i ∈ takenSlots n d` comes from a unique `r ∈ orderSet n d` with `i = m - r - 1` or `m - r`
  have hslot_mem : ∀ i : Fin m, i.1 ∈ takenSlots n d →
      ∃ r ∈ orderSet n d, (i.1 + r + 1 = m ∨ i.1 + r = m) := by
    intro i hi
    unfold takenSlots at hi
    rw [Finset.mem_biUnion] at hi
    rcases hi with ⟨r, hr, hir⟩
    have hr2 := (Finset.mem_Ico.mp (Finset.mem_filter.mp hr).1).2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hir
    exact ⟨r, hr, by omega⟩
  -- 1. `u ∈ cubeB n`
  have huB : u ∈ cubeB n := by
    intro i
    by_cases hi : i.1 ∈ takenSlots n d
    · rcases hslot_mem i hi with ⟨r, hr, hidx⟩
      have hr1 := (Finset.mem_Ico.mp (Finset.mem_filter.mp hr).1).1
      have hr2 := (Finset.mem_Ico.mp (Finset.mem_filter.mp hr).1).2
      have hui : u i = cosNode n r := hu.1 r hr i hidx
      rw [hui]
      rcases hidx with h | h
      · have h1 : m - i.1 = r + 1 := by omega
        have h2 : m - i.1 - 1 = r := by omega
        rw [h2, h1]
        exact ⟨le_of_lt (cosNode_strictAnti hn (by omega) (by omega)), le_rfl⟩
      · have h1 : m - i.1 = r := by omega
        have h2 : m - i.1 - 1 = r - 1 := by omega
        rw [h2, h1]
        exact ⟨le_rfl, le_of_lt (cosNode_strictAnti hn (by omega) (by omega))⟩
    · have hfree := hu.2 i hi
      exact ⟨le_of_lt hfree.2.1, le_of_lt hfree.2.2⟩
  -- 2. `orderSet n d` is nonempty (since `d ≥ 3` → `d.totient ≥ 2` → `(orderSet n d).card ≥ 1`)
  have htot_ge2 : 2 ≤ d.totient := by
    have h1 := Nat.totient_pos.mpr (by omega : 0 < d)
    have h2 : Even d.totient := Nat.totient_even (by omega : 2 < d)
    rcases h2 with ⟨k, hk⟩; omega
  have hord_ne : (orderSet n d).Nonempty := Finset.card_pos.mp (by omega)
  rcases hord_ne with ⟨r0, hr0⟩
  have hr0_1 := (Finset.mem_Ico.mp (Finset.mem_filter.mp hr0).1).1
  have hr0_2 := (Finset.mem_Ico.mp (Finset.mem_filter.mp hr0).1).2
  -- So `u ∈ ridgeR n (m - r0) ⊆ exactCube n`!
  have hu_ridge : u ∈ ridgeR n (m - r0) := by
    refine ⟨huB, fun i hi => ?_⟩
    have hmr : m - (m - r0) = r0 := by omega
    rw [hmr]
    exact hu.1 r0 hr0 i (by omega)
  have hu_ex : u ∈ exactCube n := Or.inr (Set.mem_iUnion.mpr
    ⟨m - r0, Set.mem_iUnion.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, hu_ridge⟩⟩)
  -- 3. `il n (Phi n u) = 1` and `Phi n u ∈ exactSet n`
  have hil1 : il n (Phi n u) = 1 := by
    have hbdry : Phi n u ∈ IstarBdry n := by
      rw [← (thm_II_1 n hn).2.2.1]
      exact ⟨u, exactCube_subset_frontier hn hu_ex, rfl⟩
    rw [(thm_II_1 n hn).2.2.2.1] at hbdry; exact hbdry.2
  have hex : Phi n u ∈ exactSet n :=
    ⟨Phi_mem_Tspace hn u, by rw [cn_eq_one_of_mem_exactCube hn hu_ex, hil1]⟩
  -- 4. `Phi n u ∉ certCone n 0 ∪ certConeHalf n` (since `u_{m-1} < 1` and for even `n`, `u_0 > -1`)
  have hnot_C0_Cm : Phi n u ∉ certCone n 0 ∪ certConeHalf n := by
    have hface := (thm_II_1 n hn).2.2.2.2 u huB
    rintro (hC0 | ⟨heven, hCm⟩)
    · have hI0 : interlaceFun n 0 (Phi n u) = 1 := by rw [hC0.2, hil1]
      rcases hface.1.mp hI0 with ⟨i, hi1, hi2⟩
      by_cases hi : i.1 ∈ takenSlots n d
      · rcases hslot_mem i hi with ⟨r, hr, hidx⟩
        have hr1 := (Finset.mem_Ico.mp (Finset.mem_filter.mp hr).1).1
        have hr2 := (Finset.mem_Ico.mp (Finset.mem_filter.mp hr).1).2
        have hui := hu.1 r hr i hidx
        have hlt : cosNode n r < 1 := by
          rw [← cosNode_zero n]; exact cosNode_strictAnti hn (by omega) (by omega)
        linarith
      · have hfree := (hu.2 i hi).2.2
        have h0 : m - i.1 - 1 = 0 := by omega
        rw [h0, cosNode_zero] at hfree; linarith
    · have hIm : interlaceFun n m (Phi n u) = 1 := by rw [hCm.2, hil1]
      rcases hface.2.1.mp hIm with ⟨i, hi1, hi2⟩
      by_cases hi : i.1 ∈ takenSlots n d
      · rcases hslot_mem i hi with ⟨r, hr, hidx⟩
        have hr1 := (Finset.mem_Ico.mp (Finset.mem_filter.mp hr).1).1
        have hr2 := (Finset.mem_Ico.mp (Finset.mem_filter.mp hr).1).2
        have hui := hu.1 r hr i hidx
        have hgt : cosNode n m < cosNode n r := cosNode_strictAnti hn hr2 le_rfl
        linarith
      · have hfree := (hu.2 i hi).2.1
        rw [hi1, Nat.sub_zero] at hfree; linarith
  -- 5. Factor `pencil n (Phi n u) 1 = (X + 1)^(n%2) * (cyclotomic d ℝ)^2 * ∏_{i ∉ taken} (X^2 - 2 u_i X + 1)`
  set takenFin : Finset (Fin m) := Finset.univ.filter (fun i : Fin m => i.1 ∈ takenSlots n d)
  have hprod_taken : ∏ i ∈ takenFin, (X ^ 2 - C (2 * u i) * X + 1 : ℝ[X]) = (cyclotomic d ℝ) ^ 2 := by
    rw [hcyc_eq]
    conv_rhs => rw [sq, ← Finset.prod_mul_distrib]
    have hbiU : takenFin = (orderSet n d).biUnion (fun r =>
        if h : 1 ≤ r ∧ r < m then ({⟨m - r - 1, by omega⟩, ⟨m - r, by omega⟩} : Finset (Fin m)) else ∅) := by
      ext i
      simp only [takenFin, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
        takenSlots]
      constructor
      · rintro ⟨r, hr, hir⟩
        have hr1 : 1 ≤ r := (Finset.mem_Ico.mp (Finset.mem_filter.mp hr).1).1
        have hr2 : r < m := (Finset.mem_Ico.mp (Finset.mem_filter.mp hr).1).2
        refine ⟨r, hr, ?_⟩
        simp only [hr1, hr2, and_self, ↓reduceDIte, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
        simp only [Finset.mem_insert, Finset.mem_singleton] at hir
        exact hir
      · rintro ⟨r, hr, hir⟩
        have hr1 : 1 ≤ r := (Finset.mem_Ico.mp (Finset.mem_filter.mp hr).1).1
        have hr2 : r < m := (Finset.mem_Ico.mp (Finset.mem_filter.mp hr).1).2
        simp only [hr1, hr2, and_self, ↓reduceDIte, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff] at hir
        refine ⟨r, hr, ?_⟩
        simp only [Finset.mem_insert, Finset.mem_singleton]; exact hir
    rw [hbiU, Finset.prod_biUnion]
    · refine Finset.prod_congr rfl fun r hr => ?_
      have hr1 : 1 ≤ r := (Finset.mem_Ico.mp (Finset.mem_filter.mp hr).1).1
      have hr2 : r < m := (Finset.mem_Ico.mp (Finset.mem_filter.mp hr).1).2
      simp only [hr1, hr2, and_self, ↓reduceDIte]
      have hne : (⟨m - r - 1, by omega⟩ : Fin m) ≠ ⟨m - r, by omega⟩ := by
        intro h; have := congr_arg Fin.val h; dsimp at this; omega
      rw [Finset.prod_pair hne,
          hu.1 r hr ⟨m - r - 1, by omega⟩ (Or.inl (by dsimp; omega)),
          hu.1 r hr ⟨m - r, by omega⟩ (Or.inr (by dsimp; omega))]
    · intro r₁ hr₁ r₂ hr₂ hne
      have hr1_1 : 1 ≤ r₁ := (Finset.mem_Ico.mp (Finset.mem_filter.mp hr₁).1).1
      have hr1_2 : r₁ < m := (Finset.mem_Ico.mp (Finset.mem_filter.mp hr₁).1).2
      have hr2_1 : 1 ≤ r₂ := (Finset.mem_Ico.mp (Finset.mem_filter.mp hr₂).1).1
      have hr2_2 : r₂ < m := (Finset.mem_Ico.mp (Finset.mem_filter.mp hr₂).1).2
      simp only [hr1_1, hr1_2, hr2_1, hr2_2, and_self, ↓reduceDIte, Finset.disjoint_left, Finset.mem_insert,
        Finset.mem_singleton, Fin.ext_iff]
      intro x hx1 hx2
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have := hsep r₁ hr₁ r₂ hr₂ hlt; omega
      · have := hsep r₂ hr₂ r₁ hr₁ hgt; omega
  have hpen1_eq : pencil n (Phi n u) 1 =
      (X + 1) ^ (n % 2) * ((cyclotomic d ℝ) ^ 2 *
        ∏ i ∈ takenFinᶜ, (X ^ 2 - C (2 * u i) * X + 1)) := by
    rw [pencil_Phi_one, ← hprod_taken, mul_comm (∏ i ∈ takenFin, _), Finset.prod_compl_mul_prod]
  have hdvd_cyc2 : (cyclotomic d ℝ) ^ 2 ∣ pencil n (Phi n u) 1 := by
    rw [hpen1_eq]
    exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
  have hrat_pen1 : IsRatPoly (pencil n (Phi n u) 1) := by
    rw [hpen1_eq]
    refine isRatPoly_mul (isRatPoly_pow (isRatPoly_add isRatPoly_X isRatPoly_one) _)
      (isRatPoly_mul (isRatPoly_pow (isRatPoly_cyclotomic d) 2) (isRatPoly_prod _ _ fun i hi => ?_))
    have hnot : i.1 ∉ takenSlots n d := by
      simp only [Finset.mem_compl, takenFin, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      exact hi
    rcases (hu.2 i hnot).1 with ⟨q, hq⟩
    rw [hq]
    refine isRatPoly_add (isRatPoly_sub (isRatPoly_pow isRatPoly_X 2)
      (isRatPoly_mul ?_ isRatPoly_X)) isRatPoly_one
    have h2q : C (2 * (q : ℝ)) = C (((2 * q : ℚ) : ℝ)) := by push_cast; rfl
    rw [h2q]; exact isRatPoly_C (2 * q)
  have hrat_Phi : IsRatPoly (Phi n u) := by
    have hsub : Phi n u = pencil n (Phi n u) 1 - (X ^ n + 1) := by
      unfold pencil; rw [map_one, one_mul]; ring
    rw [hsub]
    exact isRatPoly_sub hrat_pen1 (isRatPoly_add (isRatPoly_pow isRatPoly_X n) isRatPoly_one)
  exact ⟨huB, Phi_mem_Tspace hn u, hrat_Phi, hil1, hex, hnot_C0_Cm, hdvd_cyc2⟩

/-- For any admissible `(n, d)`, there exists a canonical `IsFamilyPoint n d u` (picking any
rational in each free open interval `(cosNode n (m - i), cosNode n (m - i - 1))`). -/
private lemma exists_familyPoint {n d : ℕ} (hn : 2 ≤ n) (hd : d ∣ n) (hd3 : 3 ≤ d)
    (hadm : Even n ∨ (Odd n ∧ d < n)) :
    ∃ u : Fin (n / 2) → ℝ, IsFamilyPoint n d u := by
  let m := n / 2
  obtain ⟨_, hsep, _, _⟩ := orderSet_props hn hd hd3 hadm
  have hex_i : ∀ i : Fin m, ∃ x : ℝ,
      (∀ r ∈ orderSet n d, (i.1 + r + 1 = m ∨ i.1 + r = m) → x = cosNode n r) ∧
      (i.1 ∉ takenSlots n d →
        (∃ q : ℚ, x = q) ∧ cosNode n (m - i.1) < x ∧ x < cosNode n (m - i.1 - 1)) := by
    intro i
    by_cases hi : i.1 ∈ takenSlots n d
    · unfold takenSlots at hi
      rw [Finset.mem_biUnion] at hi
      rcases hi with ⟨r0, hr0, hir0⟩
      have hr0_2 := (Finset.mem_Ico.mp (Finset.mem_filter.mp hr0).1).2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hir0
      refine ⟨cosNode n r0, fun r hr hidx => ?_, fun hnot => absurd (by
        unfold takenSlots; rw [Finset.mem_biUnion]
        exact ⟨r0, hr0, by simp only [Finset.mem_insert, Finset.mem_singleton]; exact hir0⟩) hnot⟩
      have hr_2 := (Finset.mem_Ico.mp (Finset.mem_filter.mp hr).1).2
      have hreq : r = r0 := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have := hsep r hr r0 hr0 hlt; omega
        · have := hsep r0 hr0 r hr hgt; omega
      rw [hreq]
    · have hlt : cosNode n (m - i.1) < cosNode n (m - i.1 - 1) :=
        cosNode_strictAnti hn (by omega) (by omega)
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hlt
      refine ⟨(q : ℝ), fun r hr hidx => ?_, fun _ => ⟨⟨q, rfl⟩, hq1, hq2⟩⟩
      exfalso; apply hi
      unfold takenSlots; rw [Finset.mem_biUnion]
      have hr2 := (Finset.mem_Ico.mp (Finset.mem_filter.mp hr).1).2
      refine ⟨r, hr, ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton]; omega
  choose u hu using hex_i
  exact ⟨u, fun r hr i hidx => (hu i).1 r hr hidx, fun i hi => (hu i).2 hi⟩

/-! ## Section 4: Theorems II.4(b) (all 6 Spec theorems) -/

private lemma pencil_one_leadingCoeff {n : ℕ} (hn : 2 ≤ n) {p : ℝ[X]} (hp : p ∈ Tspace n) :
    (pencil n p 1).leadingCoeff = 1 := by
  unfold pencil
  rw [map_one, one_mul]
  have h1 : (1 : ℝ[X]).natDegree < (X ^ n : ℝ[X]).natDegree := by
    rw [natDegree_one, natDegree_X_pow]; omega
  have hxn1_deg : (X ^ n + 1 : ℝ[X]).natDegree = n := by
    rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt h1, Polynomial.natDegree_X_pow]
  have hxn1_lc : (X ^ n + 1 : ℝ[X]).leadingCoeff = 1 := by
    rw [add_comm, Polynomial.leadingCoeff_add_of_degree_lt (Polynomial.degree_lt_degree h1),
        Polynomial.leadingCoeff_X_pow]
  have hp_lt : p.natDegree < (X ^ n + 1 : ℝ[X]).natDegree := by
    rw [hxn1_deg]; exact Tspace_natDegree_lt (by omega) hp
  rw [add_comm, Polynomial.leadingCoeff_add_of_degree_lt (Polynomial.degree_lt_degree hp_lt), hxn1_lc]

/-- Theorem II.4(b): for `d ∣ n`, `d ≥ 3`, an interlace-rational exact `p ∈ E(n) ∩ ℚ[x]` with
`il(p) = 1` whose `p_1` has a double root of multiplicative order `d` exists iff `2 ∣ n`, or
`2 ∤ n` and `3 ≤ d < n`. -/
theorem thm_II_4_b_order (n : ℕ) (hn : 2 ≤ n) (d : ℕ) (hd : d ∣ n) (hd3 : 3 ≤ d) :
    (∃ p ∈ Tspace n, IsRatPoly p ∧ p ∈ exactSet n ∧ il n p = 1 ∧
      ∃ ζ : ℂ, IsPrimitiveRoot ζ d ∧
        rootMultiplicity ζ ((pencil n p 1).map (algebraMap ℝ ℂ)) = 2) ↔
      (Even n ∨ (Odd n ∧ d < n)) := by
  constructor
  · rintro ⟨p, hp_T, hrat, hex, hil1, ζ, hζ_prim, hmult2⟩
    rcases Nat.even_or_odd n with heven | hodd
    · exact Or.inl heven
    · right; refine ⟨hodd, ?_⟩
      have hd_le : d ≤ n := Nat.le_of_dvd (by omega) hd
      refine lt_of_le_of_ne hd_le fun hdn => ?_
      subst d
      have hpen1_rat : IsRatPoly (pencil n p 1) := by
        unfold pencil; rw [map_one, one_mul]
        exact isRatPoly_add (isRatPoly_add (isRatPoly_pow isRatPoly_X n) isRatPoly_one) hrat
      rcases (isRatPoly_iff_exists_rat (pencil n p 1)).mp hpen1_rat with ⟨P1Q, hP1Q⟩
      have hP1c : (pencil n p 1).map (algebraMap ℝ ℂ) = P1Q.map (algebraMap ℚ ℂ) := by
        rw [hP1Q, Polynomial.map_map]; rfl
      rw [hP1c] at hmult2
      obtain ⟨Q, hQ⟩ := cyclotomic_sq_dvd_of_rootMultiplicity_ge_two (by omega : 0 < n) hζ_prim (le_of_eq hmult2.symm)
      let m := n / 2
      have hprim_m : IsPrimitiveRoot (theta n ^ m) n := by
        have h1 := isPrimitiveRoot_theta_pow (n := n) (r := m) (by omega)
        have hgcd : Nat.gcd n m = 1 := by
          rcases hodd with ⟨k, rfl⟩
          have hme : (2 * k + 1) / 2 = k := by omega
          dsimp only [m]; rw [hme]
          apply Nat.eq_one_of_dvd_one
          have h1' : Nat.gcd (2 * k + 1) k ∣ 2 * k + 1 := Nat.gcd_dvd_left _ _
          have h2' : Nat.gcd (2 * k + 1) k ∣ 2 * k := dvd_mul_of_dvd_right (Nat.gcd_dvd_right _ _) 2
          exact (Nat.dvd_add_right h2').mp h1'
        simpa [hgcd] using h1
      have hdvd_lin : (X - C (theta n ^ m)) ^ 2 ∣ P1Q.map (algebraMap ℚ ℂ) := by
        have : NeZero n := ⟨by omega⟩
        have h1 : (X - C (theta n ^ m)) ∣ cyclotomic n ℂ :=
          Polynomial.dvd_iff_isRoot.mpr (Polynomial.isRoot_cyclotomic_iff.mpr hprim_m)
        have h2 : (X - C (theta n ^ m)) ^ 2 ∣ (cyclotomic n ℂ) ^ 2 := pow_dvd_pow_of_dvd h1 2
        have h3 : (cyclotomic n ℂ) ^ 2 ∣ P1Q.map (algebraMap ℚ ℂ) := by
          rw [hQ, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_cyclotomic]
          exact dvd_mul_right _ _
        exact dvd_trans h2 h3
      have hP1_ne : (pencil n p 1).map (algebraMap ℝ ℂ) ≠ 0 := by
        intro h0
        have := (Polynomial.map_eq_zero_iff (algebraMap ℝ ℂ).injective).mp h0
        have hlc := pencil_one_leadingCoeff hn hp_T
        rw [this, leadingCoeff_zero] at hlc; norm_num at hlc
      have hm2 : 2 ≤ rootMultiplicity (theta n ^ m) ((pencil n p 1).map (algebraMap ℝ ℂ)) := by
        rw [hP1c]
        exact (Polynomial.le_rootMultiplicity_iff (hP1c ▸ hP1_ne)).mpr hdvd_lin
      obtain ⟨u, huB, rfl⟩ := Phi_surj_Istar hn p ⟨hp_T, le_of_eq hil1⟩
      have hω_ne1 : theta n ^ m ≠ 1 := theta_pow_ne_one (by omega) (by omega)
      have hω_nem1 : theta n ^ m ≠ -1 := by
        intro h
        have hre := congr_arg Complex.re h
        rw [theta_pow_re] at hre; simp at hre
        linarith [cosNode_half_gt_neg_one_of_odd hn hodd]
      have hodd_mod : n % 2 = 1 := Nat.odd_iff.mp hodd
      have hP1_fac : (pencil n (Phi n u) 1).map (algebraMap ℝ ℂ) = (X + 1 : ℂ[X]) *
          ∏ i : Fin m, ((X ^ 2 - C (2 * u i) * X + 1 : ℝ[X]).map (algebraMap ℝ ℂ)) := by
        rw [pencil_Phi_one, hodd_mod, pow_one, Polynomial.map_mul, Polynomial.map_add,
            Polynomial.map_X, Polynomial.map_one, Polynomial.map_prod]
      have hquad_ne : ∀ i : Fin m, ((X ^ 2 - C (2 * u i) * X + 1 : ℝ[X]).map (algebraMap ℝ ℂ)) ≠ 0 := by
        intro i h0; have := congr_arg (fun g : ℂ[X] => g.eval 0) h0; simp at this
      have hX1_ne : (X + 1 : ℂ[X]) ≠ 0 := by
        intro h0; have := congr_arg (fun g : ℂ[X] => g.eval 0) h0; simp at this
      have hprod_ne : (∏ i : Fin m, ((X ^ 2 - C (2 * u i) * X + 1 : ℝ[X]).map (algebraMap ℝ ℂ))) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun i _ => hquad_ne i
      rw [hP1_fac, Polynomial.rootMultiplicity_mul (mul_ne_zero hX1_ne hprod_ne),
          rootMultiplicity_prod_complex _ _ (fun i _ => hquad_ne i)] at hm2
      have hX1_0 : rootMultiplicity (theta n ^ m) (X + 1 : ℂ[X]) = 0 := by
        rw [show (X + 1 : ℂ[X]) = X - C (-1 : ℂ) by simp [sub_neg_eq_add],
            Polynomial.rootMultiplicity_X_sub_C]
        simp [hω_nem1]
      rw [hX1_0, zero_add] at hm2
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
  · intro hadm
    obtain ⟨u, hu⟩ := exists_familyPoint hn hd hd3 hadm
    obtain ⟨huB, hT, hrat, hil1, hex, _, hdvd_cyc2⟩ := familyPoint_props hn hd hd3 hadm hu
    obtain ⟨hord_card, _, _, _⟩ := orderSet_props hn hd hd3 hadm
    have htot_ge2 : 2 ≤ d.totient := by
      have h1 := Nat.totient_pos.mpr (by omega : 0 < d)
      rcases Nat.totient_even (by omega : 2 < d) with ⟨k, hk⟩; omega
    obtain ⟨r0, hr0⟩ := Finset.card_pos.mp (show 0 < (orderSet n d).card by omega)
    have hprim : IsPrimitiveRoot (theta n ^ r0) d := by
      have h1 := isPrimitiveRoot_theta_pow (n := n) (r := r0) (by omega)
      rwa [(Finset.mem_filter.mp hr0).2] at h1
    have hdvd_lin : (X - C (theta n ^ r0)) ^ 2 ∣ (pencil n (Phi n u) 1).map (algebraMap ℝ ℂ) := by
      have : NeZero d := ⟨by omega⟩
      have h1 : (X - C (theta n ^ r0)) ∣ cyclotomic d ℂ :=
        Polynomial.dvd_iff_isRoot.mpr (Polynomial.isRoot_cyclotomic_iff.mpr hprim)
      have h2 : (X - C (theta n ^ r0)) ^ 2 ∣ (cyclotomic d ℂ) ^ 2 := pow_dvd_pow_of_dvd h1 2
      rcases hdvd_cyc2 with ⟨q, hq⟩
      exact dvd_trans h2 ⟨q.map (algebraMap ℝ ℂ), by
        rw [hq, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_cyclotomic]⟩
    have hP1_ne : (pencil n (Phi n u) 1).map (algebraMap ℝ ℂ) ≠ 0 := by
      intro h0
      have := (Polynomial.map_eq_zero_iff (algebraMap ℝ ℂ).injective).mp h0
      have hlc := pencil_one_leadingCoeff hn hT
      rw [this, leadingCoeff_zero] at hlc; norm_num at hlc
    have hm2 : 2 ≤ rootMultiplicity (theta n ^ r0) ((pencil n (Phi n u) 1).map (algebraMap ℝ ℂ)) :=
      (Polynomial.le_rootMultiplicity_iff hP1_ne).mpr hdvd_lin
    have hm_eq2 : rootMultiplicity (theta n ^ r0) ((pencil n (Phi n u) 1).map (algebraMap ℝ ℂ)) = 2 :=
      ((rootMultiplicity_Phi_pencil_one hn huB).1 (theta n ^ r0) hm2).2.2.1
    exact ⟨Phi n u, hT, hrat, hex, hil1, theta n ^ r0, hprim, hm_eq2⟩

/-- Theorem II.4(b): interlace-rational exact polynomials in `(T(n) ∩ ℚ[x]) \ (C_0 ∪ C_{n/2})`
exist iff `n ≥ 4` is composite. -/
theorem thm_II_4_b_exist (n : ℕ) (hn : 2 ≤ n) :
    (∃ p ∈ Tspace n, IsRatPoly p ∧ p ∉ certCone n 0 ∪ certConeHalf n ∧ p ∈ exactSet n ∧
      ∃ q : ℚ, il n p = q) ↔ 4 ≤ n ∧ ¬ n.Prime := by
  constructor
  · rintro ⟨p, hp_T, hrat, hnot, hex, _⟩
    have hp0 : p ≠ 0 := fun h0 => hnot (Or.inl (h0 ▸ certCone_zero n 0))
    have hnot_prime : ¬ n.Prime := by
      intro hpr
      rcases Nat.even_or_odd n with heven | hodd
      · have hn2 : n = 2 := by
          rcases hpr.eq_two_or_odd with h2 | hodd'
          · exact h2
          · exfalso; rcases heven with ⟨k, rfl⟩; omega
        subst hn2
        rw [(thm_II_2_b 2 (by omega)).1] at hex
        have hIco : Finset.Ico 1 (2 / 2) = ∅ := by decide
        rw [hIco] at hex
        simp only [Finset.notMem_empty, Set.iUnion_of_empty, Set.iUnion_empty, Set.union_empty] at hex
        exact hnot hex
      · have hmem : p ∈ exactSet n ∩ {p | IsRatPoly p} := ⟨hex, hrat⟩
        rw [(thm_II_4_a n hpr hodd).1] at hmem
        exact hnot (Or.inl hmem.1)
    have hn4 : 4 ≤ n := by
      by_contra hlt; push Not at hlt
      have h23 : n = 2 ∨ n = 3 := by omega
      rcases h23 with rfl | rfl
      · exact hnot_prime Nat.prime_two
      · exact hnot_prime Nat.prime_three
    exact ⟨hn4, hnot_prime⟩
  · rintro ⟨hn4, hcomp⟩
    -- Pick admissible `d ∣ n` with `d ≥ 3` (either `d = 4` if `4 ∣ n`, or an odd prime factor `d = ℓ`)!
    have hex_d : ∃ d : ℕ, d ∣ n ∧ 3 ≤ d ∧ (Even n ∨ (Odd n ∧ d < n)) := by
      by_cases h4 : 4 ∣ n
      · exact ⟨4, h4, by omega, Or.inl (by rcases h4 with ⟨k, rfl⟩; exact ⟨2 * k, by ring⟩)⟩
      · rcases Nat.even_or_odd n with ⟨k, hk⟩ | hodd
        · have hk_ge3 : 3 ≤ k := by omega
          have hk_odd : Odd k := by
            by_contra hnot; rw [Nat.not_odd_iff_even] at hnot
            rcases hnot with ⟨j, rfl⟩; exact h4 ⟨j, by omega⟩
          set d := k.minFac
          have hd_pr : d.Prime := Nat.minFac_prime (by omega)
          have hd_dvd_k : d ∣ k := Nat.minFac_dvd k
          have hd_odd : Odd d := Odd.of_dvd_nat hk_odd hd_dvd_k
          have hd3 : 3 ≤ d := by have := hd_pr.two_le; rcases hd_odd with ⟨j, hj⟩; omega
          exact ⟨d, dvd_trans hd_dvd_k ⟨2, by omega⟩, hd3, Or.inl ⟨k, hk⟩⟩
        · set d := n.minFac
          have hd_pr : d.Prime := Nat.minFac_prime (by omega)
          have hd_dvd : d ∣ n := Nat.minFac_dvd n
          have hd_odd : Odd d := Odd.of_dvd_nat hodd hd_dvd
          have hd3 : 3 ≤ d := by have := hd_pr.two_le; rcases hd_odd with ⟨j, hj⟩; omega
          have hd_lt : d < n := lt_of_le_of_ne (Nat.le_of_dvd (by omega) hd_dvd)
            (fun heq => hcomp (heq ▸ hd_pr))
          exact ⟨d, hd_dvd, hd3, Or.inr ⟨hodd, hd_lt⟩⟩
    rcases hex_d with ⟨d, hd, hd3, hadm⟩
    obtain ⟨u, hu⟩ := exists_familyPoint hn hd hd3 hadm
    obtain ⟨_, hT, hrat, hil1, hex, hnot, _⟩ := familyPoint_props hn hd hd3 hadm hu
    exact ⟨Phi n u, hT, hrat, hnot, hex, ⟨1, by rw [hil1]; simp⟩⟩

/-- Theorem II.4(b): for `n = 4`, the ray `ℚ_{>0} x²` consists of interlace-rational exact
polynomials outside `C_0 ∪ C_2`. -/
theorem thm_II_4_b_four (c : ℚ) (hc : 0 < c) :
    C (c : ℝ) * X ^ 2 ∈ Tspace 4 ∧ IsRatPoly (C (c : ℝ) * X ^ 2) ∧
      C (c : ℝ) * X ^ 2 ∈ exactSet 4 ∧ (∃ q : ℚ, il 4 (C (c : ℝ) * X ^ 2) = q) ∧
      C (c : ℝ) * X ^ 2 ∉ certCone 4 0 ∪ certConeHalf 4 := by
  have hc_pos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast hc
  have h2x2_Phi : C (2 : ℝ) * X ^ 2 = Phi 4 ![0, 0] := by
    unfold Phi
    rw [Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, map_zero,
      zero_mul, sub_zero]
    norm_num only
    have h2 : (C (2 : ℝ) * X ^ 2 : ℝ[X]) = 2 * X ^ 2 := by rw [map_ofNat]
    rw [h2]; ring
  have h0_ridge : (![0, 0] : Fin 2 → ℝ) ∈ ridgeR 4 1 := by
    have hv0 : cosNode 4 0 = 1 := cosNode_zero 4
    have hv1 : cosNode 4 1 = 0 := by
      unfold cosNode; have : 2 * π * (1 : ℕ) / ((4 : ℕ) : ℝ) = π / 2 := by push_cast; ring
      rw [this, Real.cos_pi_div_two]
    have hv2 : cosNode 4 2 = -1 := cosNode_half_of_even (by omega) ⟨2, rfl⟩
    refine ⟨fun i => ?_, fun i hi => ?_⟩
    · fin_cases i
      · simp [hv2, hv1]
      · simp [hv1, hv0]
    · fin_cases i <;> simp [hv1]
  have huB : (![0, 0] : Fin 2 → ℝ) ∈ cubeB 4 := h0_ridge.1
  have hu_ex : (![0, 0] : Fin 2 → ℝ) ∈ exactCube 4 :=
    Or.inr (Set.mem_iUnion.mpr ⟨1, Set.mem_iUnion.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, h0_ridge⟩⟩)
  have h2x2_T : C (2 : ℝ) * X ^ 2 ∈ Tspace 4 := by rw [h2x2_Phi]; exact Phi_mem_Tspace (by omega) _
  have h2x2_il : il 4 (C (2 : ℝ) * X ^ 2) = 1 := by
    rw [h2x2_Phi]
    have hbdry : Phi 4 ![0, 0] ∈ IstarBdry 4 := by
      rw [← (thm_II_1 4 (by omega)).2.2.1]
      exact ⟨![0, 0], exactCube_subset_frontier (by omega) hu_ex, rfl⟩
    rw [(thm_II_1 4 (by omega)).2.2.2.1] at hbdry; exact hbdry.2
  have h2x2_ex : C (2 : ℝ) * X ^ 2 ∈ exactSet 4 := by
    rw [h2x2_Phi]
    exact ⟨Phi_mem_Tspace (by omega) _, by rw [cn_eq_one_of_mem_exactCube (by omega) hu_ex, ← h2x2_Phi, h2x2_il]⟩
  have hscale : C (c : ℝ) * X ^ 2 = C ((c : ℝ) / 2) * (C (2 : ℝ) * X ^ 2) := by
    rw [← mul_assoc, ← map_mul]; congr 2; ring
  have hs_pos : (0 : ℝ) < (c : ℝ) / 2 := by linarith
  refine ⟨?_, isRatPoly_mul (isRatPoly_C c) (isRatPoly_pow isRatPoly_X 2), ?_, ?_, ?_⟩
  · rw [hscale]; exact Tspace_C_mul _ h2x2_T
  · rw [hscale]; exact (def_cn_il_be 4 (by omega)).2.2.2.2 _ h2x2_ex _ hs_pos
  · refine ⟨c / 2, ?_⟩
    rw [hscale, il_C_mul_pos 4 hs_pos, h2x2_il, mul_one]; push_cast; rfl
  · have h2x2_not : C (2 : ℝ) * X ^ 2 ∉ certCone 4 0 ∪ certConeHalf 4 := by
      rw [h2x2_Phi]
      have hface := (thm_II_1 4 (by omega)).2.2.2.2 ![0, 0] huB
      have hil1 : il 4 (Phi 4 ![0, 0]) = 1 := by rwa [← h2x2_Phi]
      rintro (hC0 | ⟨_, hC2⟩)
      · rcases hface.1.mp (by rw [hC0.2, hil1]) with ⟨i, _, hi⟩
        fin_cases i <;> simp at hi
      · rcases hface.2.1.mp (by rw [hC2.2, hil1]) with ⟨i, _, hi⟩
        have hv2 : cosNode 4 2 = -1 := cosNode_half_of_even (by omega) ⟨2, rfl⟩
        fin_cases i <;> simp [hv2] at hi
    rintro (hC0 | hCh)
    · apply h2x2_not; left
      have hback : C (2 : ℝ) * X ^ 2 = C (2 / (c : ℝ)) * (C (c : ℝ) * X ^ 2) := by
        rw [← mul_assoc, ← map_mul]; congr 2; field_simp
      rw [hback]; exact certCone_C_mul_pos (div_pos (by norm_num) hc_pos) hC0
    · apply h2x2_not; right
      have hback : C (2 : ℝ) * X ^ 2 = C (2 / (c : ℝ)) * (C (c : ℝ) * X ^ 2) := by
        rw [← mul_assoc, ← map_mul]; congr 2; field_simp
      rw [hback]; exact certConeHalf_C_mul_pos (div_pos (by norm_num) hc_pos) hCh

/-- Theorem II.4(b): for composite `n ≥ 6` and `d = ℓ` an odd prime dividing `n`, or `d = 4`
with `4 ∣ n`, `n ≥ 8`: putting `Φ_d(x)²` into `p_1(x)` and arbitrary rational
`u_i ∈ (v_{m-i+1}, v_{m-i})` on the remaining `m - φ(d) ≥ 1` slots gives rays of
interlace-rational exact polynomials outside `C_0 ∪ C_{n/2}`, with `m - φ(d)` free rational
parameters. -/
theorem thm_II_4_b_family (n : ℕ) (hn : 6 ≤ n) (hcomp : ¬ n.Prime) (d : ℕ)
    (hd : (Odd d ∧ d.Prime ∧ d ∣ n) ∨ (d = 4 ∧ 4 ∣ n ∧ 8 ≤ n)) :
    (takenSlots n d).card = d.totient ∧ 1 ≤ n / 2 - d.totient ∧
    (∃ u : Fin (n / 2) → ℝ, IsFamilyPoint n d u) ∧
    (∀ u : Fin (n / 2) → ℝ, IsFamilyPoint n d u →
      Phi n u ∈ Tspace n ∧ IsRatPoly (Phi n u) ∧ il n (Phi n u) = 1 ∧
      Phi n u ∈ exactSet n ∧ Phi n u ∉ certCone n 0 ∪ certConeHalf n ∧
      (cyclotomic d ℝ) ^ 2 ∣ pencil n (Phi n u) 1 ∧
      ∀ c : ℚ, 0 < c → C (c : ℝ) * Phi n u ∈ exactSet n ∧ IsRatPoly (C (c : ℝ) * Phi n u) ∧
        (∃ q : ℚ, il n (C (c : ℝ) * Phi n u) = q) ∧
        C (c : ℝ) * Phi n u ∉ certCone n 0 ∪ certConeHalf n) ∧
    Set.InjOn (Phi n) {u | IsFamilyPoint n d u} := by
  have hn2 : 2 ≤ n := by omega
  have hd_dvd : d ∣ n := by rcases hd with ⟨_, _, h⟩ | ⟨rfl, h, _⟩ <;> exact h
  have hd3 : 3 ≤ d := by
    rcases hd with ⟨hodd, hpr, _⟩ | ⟨rfl, _, _⟩
    · have := hpr.two_le; rcases hodd with ⟨k, rfl⟩; omega
    · omega
  have hadm : Even n ∨ (Odd n ∧ d < n) := by
    rcases hd with ⟨_, hpr, hdvd⟩ | ⟨rfl, h4, _⟩
    · rcases Nat.even_or_odd n with heven | hodd
      · exact Or.inl heven
      · right; exact ⟨hodd, lt_of_le_of_ne (Nat.le_of_dvd (by omega) hdvd) (fun heq => hcomp (heq ▸ hpr))⟩
    · left; rcases h4 with ⟨k, rfl⟩; exact ⟨2 * k, by ring⟩
  have hfree_pos : 1 ≤ n / 2 - d.totient := by
    rcases hd with ⟨hodd, hpr, hdvd⟩ | ⟨rfl, _, hn8⟩
    · rw [Nat.totient_prime hpr]
      rcases hdvd with ⟨k, rfl⟩
      have hk2 : 2 ≤ k := by
        by_contra hlt; push Not at hlt
        rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl
        · omega
        · rw [mul_one] at hcomp; exact hcomp hpr
      rcases hodd with ⟨j, rfl⟩
      have hj1 : 1 ≤ j := by have := hpr.two_le; omega
      have hmul : (2 * j + 1) * k ≥ 2 * (2 * j + 1) := by nlinarith
      omega
    · have htot4 : Nat.totient 4 = 2 := by decide
      rw [htot4]; omega
  obtain ⟨_, _, htaken, _⟩ := orderSet_props hn2 hd_dvd hd3 hadm
  refine ⟨htaken, hfree_pos, exists_familyPoint hn2 hd_dvd hd3 hadm, fun u hu => ?_,
    fun u hu v hv heq => ?_⟩
  · obtain ⟨_, hT, hrat, hil1, hex, hnot, hdvd2⟩ := familyPoint_props hn2 hd_dvd hd3 hadm hu
    refine ⟨hT, hrat, hil1, hex, hnot, hdvd2, fun c hc => ?_⟩
    have hc_pos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast hc
    refine ⟨(def_cn_il_be n hn2).2.2.2.2 _ hex _ hc_pos,
      isRatPoly_mul (isRatPoly_C c) hrat,
      ⟨c, by rw [il_C_mul_pos n hc_pos, hil1, mul_one]⟩, ?_⟩
    rintro (hC0 | hCh)
    · apply hnot; left
      have hback : Phi n u = C ((c : ℝ)⁻¹) * (C (c : ℝ) * Phi n u) := by
        rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ (ne_of_gt hc_pos), map_one, one_mul]
      rw [hback]; exact certCone_C_mul_pos (inv_pos.mpr hc_pos) hC0
    · apply hnot; right
      have hback : Phi n u = C ((c : ℝ)⁻¹) * (C (c : ℝ) * Phi n u) := by
        rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ (ne_of_gt hc_pos), map_one, one_mul]
      rw [hback]; exact certConeHalf_C_mul_pos (inv_pos.mpr hc_pos) hCh
  · exact Phi_injOn_cubeB hn2
      (familyPoint_props hn2 hd_dvd hd3 hadm hu).1
      (familyPoint_props hn2 hd_dvd hd3 hadm hv).1 heq

/-- Theorem II.4(b): the choice `d = n = 2^a` (`n = 4, 8, 16, …`) gives `m - φ(d) = 0`, a single
rational ray. -/
theorem thm_II_4_b_single_ray (a : ℕ) (ha : 2 ≤ a) :
    2 ^ a / 2 - (2 ^ a).totient = 0 ∧ (2 ^ a).totient = 2 ^ a / 2 ∧
    ∃ p ∈ Tspace (2 ^ a), IsRatPoly p ∧ p ∈ exactSet (2 ^ a) ∧ il (2 ^ a) p = 1 ∧
      p ∉ certCone (2 ^ a) 0 ∪ certConeHalf (2 ^ a) ∧
      (cyclotomic (2 ^ a) ℝ) ^ 2 ∣ pencil (2 ^ a) p 1 ∧
      ∀ p' ∈ Tspace (2 ^ a), IsRatPoly p' → p' ∈ exactSet (2 ^ a) → il (2 ^ a) p' = 1 →
        (cyclotomic (2 ^ a) ℝ) ^ 2 ∣ pencil (2 ^ a) p' 1 → p' = p := by
  let n := 2 ^ a
  have hn_ge4 : 4 ≤ n := by
    have : 2 ^ 2 ≤ 2 ^ a := Nat.pow_le_pow_right (by omega) ha
    simpa [n] using this
  have hn2 : 2 ≤ n := by omega
  have heven : Even n := by
    refine ⟨2 ^ (a - 1), ?_⟩
    dsimp only [n]
    rw [← two_mul, ← pow_succ', show a - 1 + 1 = a by omega]
  have htot : n.totient = 2 ^ (a - 1) := by
    dsimp only [n]
    rw [Nat.totient_prime_pow Nat.prime_two (by omega : 0 < a)]
    simp
  have hhalf : n / 2 = 2 ^ (a - 1) := by
    dsimp only [n]
    have hpow : 2 ^ a = 2 * 2 ^ (a - 1) := by rw [← pow_succ', show a - 1 + 1 = a by omega]
    rw [hpow, Nat.mul_div_cancel_left _ (by omega)]
  have hdiff0 : n / 2 - n.totient = 0 := by rw [hhalf, htot, Nat.sub_self]
  obtain ⟨u, hu⟩ := exists_familyPoint hn2 dvd_rfl (by omega : 3 ≤ n) (Or.inl heven)
  obtain ⟨_, hT, hrat, hil1, hex, hnot, hdvd2⟩ := familyPoint_props hn2 dvd_rfl (by omega) (Or.inl heven) hu
  have htot_half : n.totient = n / 2 := by rw [htot, hhalf]
  refine ⟨hdiff0, htot_half, Phi n u, hT, hrat, hex, hil1, hnot, hdvd2, ?_⟩
  have hcyc2_monic : ((cyclotomic n ℝ) ^ 2).Monic := (Polynomial.cyclotomic.monic n ℝ).pow 2
  have hcyc2_deg : ((cyclotomic n ℝ) ^ 2).natDegree = n := by
    rw [Polynomial.Monic.natDegree_pow (Polynomial.cyclotomic.monic n ℝ),
        Polynomial.natDegree_cyclotomic, htot]
    have hpow : 2 ^ a = 2 * 2 ^ (a - 1) := by rw [← pow_succ', show a - 1 + 1 = a by omega]
    dsimp only [n]; linarith
  have heq_of_dvd : ∀ f ∈ Tspace n, (cyclotomic n ℝ) ^ 2 ∣ pencil n f 1 →
      pencil n f 1 = (cyclotomic n ℝ) ^ 2 := by
    intro f hf hdvd
    rcases hdvd with ⟨q, hq⟩
    have hf_deg : (pencil n f 1).natDegree = n := def_pencil_degree n hn2 f hf 1 one_ne_zero
    have hf_lc : (pencil n f 1).leadingCoeff = 1 := pencil_one_leadingCoeff hn2 hf
    have hf_ne : pencil n f 1 ≠ 0 := fun h0 => by rw [h0, leadingCoeff_zero] at hf_lc; norm_num at hf_lc
    have hq_ne : q ≠ 0 := fun h0 => hf_ne (by rw [hq, h0, mul_zero])
    have hq_deg : q.natDegree = 0 := by
      have hmul := Polynomial.natDegree_mul hcyc2_monic.ne_zero hq_ne
      rw [← hq, hf_deg, hcyc2_deg] at hmul; omega
    have hqC := Polynomial.eq_C_of_natDegree_eq_zero hq_deg
    have hq0 : q.coeff 0 = 1 := by
      rw [hq, hqC, Polynomial.leadingCoeff_mul, hcyc2_monic.leadingCoeff, one_mul,
          Polynomial.leadingCoeff_C] at hf_lc
      exact hf_lc
    rw [hq, hqC, hq0, map_one, mul_one]
  intro p' hp'_T _ _ _ hp'_dvd
  have h1 := heq_of_dvd p' hp'_T hp'_dvd
  have h2 := heq_of_dvd (Phi n u) hT hdvd2
  have heq_pen : pencil n p' 1 = pencil n (Phi n u) 1 := h1.trans h2.symm
  unfold pencil at heq_pen
  exact add_left_cancel heq_pen

/-- Theorem II.4(b): `p(x) = -(x⁷ + x) + 3(x⁵ + x³) + 5x⁴ ∈ E(8) ∩ ℤ[x]` lies outside
`C_0 ∪ C_4`, with `il(p) = cn(p) = 5/2 + 2√2 ∉ ℚ`. -/
theorem thm_II_4_b_eight :
    poly8 ∈ Tspace 8 ∧ (∀ j : ℕ, ∃ z : ℤ, poly8.coeff j = z) ∧ poly8 ∈ exactSet 8 ∧
      il 8 poly8 = 5 / 2 + 2 * Real.sqrt 2 ∧ cn 8 poly8 = 5 / 2 + 2 * Real.sqrt 2 ∧
      (¬ ∃ q : ℚ, 5 / 2 + 2 * Real.sqrt 2 = q) ∧ poly8 ∉ certCone 8 0 ∪ certConeHalf 8 := by
  have h3v : ((3 : Fin 4) : ℕ) = 3 := rfl
  have hpoly8_coeffs : poly8 = ofCoeffs 8 ![-1, 0, 3, 5 / 2] := by
    unfold poly8 ofCoeffs sigmaBasis
    rw [Fin.sum_univ_four]
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, h3v, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.tail_cons,
      Matrix.head_cons, map_zero, zero_mul, add_zero]
    norm_num only
    have h5 : C (5 / 2 : ℝ) * (X ^ 4 + X ^ 4) = C 5 * X ^ 4 := by
      have h2 : (X ^ 4 + X ^ 4 : ℝ[X]) = C 2 * X ^ 4 := by rw [map_ofNat]; ring
      rw [h2, ← mul_assoc, ← map_mul, show (5 / 2 : ℝ) * 2 = 5 by norm_num]
    rw [h5, map_neg, map_one]; ring
  have hT : poly8 ∈ Tspace 8 := by rw [hpoly8_coeffs]; exact ofCoeffs_mem_Tspace 8 _
  have hint : ∀ j : ℕ, ∃ z : ℤ, poly8.coeff j = z := by
    intro j
    have hP : poly8 = (-(X ^ 7 + X) + C 3 * (X ^ 5 + X ^ 3) + C 5 * X ^ 4 : ℤ[X]).map (algebraMap ℤ ℝ) := by
      unfold poly8
      simp only [Polynomial.map_add, Polynomial.map_neg, Polynomial.map_mul, Polynomial.map_pow,
        Polynomial.map_C, Polynomial.map_X]
      norm_num
    rw [hP, Polynomial.coeff_map]
    exact ⟨_, rfl⟩
  -- Compute all 5 interlace functionals `I_0, I_1, I_2, I_3, I_4` of `poly8`:
  have hI_form : ∀ r : ℕ, interlaceFun 8 r poly8 =
      -((-1 : ℝ) * Real.cos (2 * π * r / 8) + 3 * Real.cos (6 * π * r / 8) +
        (5 / 2 : ℝ) * Real.cos (8 * π * r / 8)) := by
    intro r
    rw [hpoly8_coeffs]; unfold interlaceFun
    rw [aeval_theta_pow_ofCoeffs (by omega : 2 ≤ 8) r ![-1, 0, 3, 5 / 2], Fin.sum_univ_four]
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, h3v, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.tail_cons,
      Matrix.head_cons, Complex.ofReal_re]
    have h1 : 2 * π * (r : ℝ) * ((0 + 1 : ℕ) : ℝ) / (8 : ℕ) = 2 * π * (r : ℝ) / 8 := by push_cast; ring
    have h3 : 2 * π * (r : ℝ) * ((2 + 1 : ℕ) : ℝ) / (8 : ℕ) = 6 * π * (r : ℝ) / 8 := by push_cast; ring
    have h4 : 2 * π * (r : ℝ) * ((3 + 1 : ℕ) : ℝ) / (8 : ℕ) = 8 * π * (r : ℝ) / 8 := by push_cast; ring
    rw [h1, h3, h4]; ring
  have hI0 : interlaceFun 8 0 poly8 = -(9 / 2 : ℝ) := by rw [hI_form 0]; simp; ring
  have hI1 : interlaceFun 8 1 poly8 = 5 / 2 + 2 * Real.sqrt 2 := by
    rw [hI_form 1]
    have h1 : 2 * π * (1 : ℕ) / 8 = π / 4 := by push_cast; ring
    have h3 : 6 * π * (1 : ℕ) / 8 = π - π / 4 := by push_cast; ring
    have h4 : 8 * π * (1 : ℕ) / 8 = π := by push_cast; ring
    rw [h1, h3, h4, Real.cos_pi_sub, Real.cos_pi_div_four, Real.cos_pi]; ring
  have hI2 : interlaceFun 8 2 poly8 = -(5 / 2 : ℝ) := by
    rw [hI_form 2]
    have h1 : 2 * π * (2 : ℕ) / 8 = π / 2 := by push_cast; ring
    have h3 : 6 * π * (2 : ℕ) / 8 = π / 2 + π := by push_cast; ring
    have h4 : 8 * π * (2 : ℕ) / 8 = 2 * π := by push_cast; ring
    rw [h1, h3, h4, Real.cos_add_pi, Real.cos_pi_div_two, Real.cos_two_pi]; ring
  have hI3 : interlaceFun 8 3 poly8 = 5 / 2 - 2 * Real.sqrt 2 := by
    rw [hI_form 3]
    have h1 : 2 * π * (3 : ℕ) / 8 = π - π / 4 := by push_cast; ring
    have h3 : 6 * π * (3 : ℕ) / 8 = π / 4 + 2 * π := by push_cast; ring
    have h4 : 8 * π * (3 : ℕ) / 8 = π + 2 * π := by push_cast; ring
    rw [h1, h3, h4, Real.cos_pi_sub, Real.cos_add_two_pi, Real.cos_add_two_pi,
        Real.cos_pi_div_four, Real.cos_pi]; ring
  have hI4 : interlaceFun 8 4 poly8 = -(1 / 2 : ℝ) := by
    rw [hI_form 4]
    have h1 : 2 * π * (4 : ℕ) / 8 = π := by push_cast; ring
    have h3 : 6 * π * (4 : ℕ) / 8 = π + 2 * π := by push_cast; ring
    have h4 : 8 * π * (4 : ℕ) / 8 = 2 * (2 * π) := by push_cast; ring
    rw [h1, h3, h4, Real.cos_add_two_pi, Real.cos_pi,
        show (2 : ℝ) * (2 * π) = (2 : ℤ) * (2 * π) by norm_num, Real.cos_int_mul_two_pi]; ring
  have hsq2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hil_eq : il 8 poly8 = 5 / 2 + 2 * Real.sqrt 2 := by
    apply le_antisymm
    · unfold il; rw [Finset.sup'_le_iff]; intro r hr
      have hr5 : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 := by have := Finset.mem_range.mp hr; omega
      rcases hr5 with rfl | rfl | rfl | rfl | rfl
      · rw [hI0]; linarith
      · rw [hI1]
      · rw [hI2]; linarith
      · rw [hI3]; linarith
      · rw [hI4]; linarith
    · rw [← hI1]; exact Finset.le_sup' (fun k => interlaceFun 8 k poly8) (Finset.mem_range.mpr (by omega))
  -- Check `poly8 ∈ certCone 8 1 ∩ hyperplaneH 8 1 ⊆ exactSet 8`!
  have hC1 : poly8 ∈ certCone 8 1 := ⟨hT, by rw [hI1, hil_eq]⟩
  have hH1 : poly8 ∈ hyperplaneH 8 1 := by
    refine ⟨![-1, 0, 3, 5 / 2], hpoly8_coeffs, ?_⟩
    rw [Fin.sum_univ_four]
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, h3v, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.tail_cons,
      Matrix.head_cons, zero_mul, add_zero]
    have h1 : 2 * π * (1 : ℕ) * (((0 : ℕ) : ℝ) + 1) / (8 : ℕ) = π / 4 := by push_cast; ring
    have h3 : 2 * π * (1 : ℕ) * (((2 : ℕ) : ℝ) + 1) / (8 : ℕ) = π - π / 4 := by push_cast; ring
    have h4 : ((8 : ℕ) : ℝ) - 2 * (((3 : ℕ) : ℝ) + 1) = 0 := by norm_num
    rw [h1, h3, h4, Real.sin_pi_sub]; norm_num
  have hex : poly8 ∈ exactSet 8 := by
    rw [(thm_II_2_b 8 (by omega)).1]; right
    exact Set.mem_iUnion.mpr ⟨1, Set.mem_iUnion.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, hC1, hH1⟩⟩
  have hcn_eq : cn 8 poly8 = 5 / 2 + 2 * Real.sqrt 2 := by rw [hex.2, hil_eq]
  have hirr : ¬ ∃ q : ℚ, (5 / 2 : ℝ) + 2 * Real.sqrt 2 = q := by
    rintro ⟨q, hq⟩
    have hsq2 : Real.sqrt 2 = (((q - 5 / 2) / 2 : ℚ) : ℝ) := by push_cast; linarith
    exact irrational_sqrt_two ⟨(q - 5 / 2) / 2, hsq2.symm⟩
  have hnot : poly8 ∉ certCone 8 0 ∪ certConeHalf 8 := by
    rintro (hC0 | ⟨_, hC4⟩)
    · linarith [hC0.2, hI0, hil_eq]
    · linarith [hC4.2, hI4, hil_eq]
  exact ⟨hT, hint, hex, hil_eq, hcn_eq, hirr, hnot⟩

end MandelRobinsBoundingErrorAndExactness
