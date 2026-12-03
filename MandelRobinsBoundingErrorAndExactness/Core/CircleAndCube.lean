/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import MandelRobinsBoundingErrorAndExactness.Core.CosineReduction

set_option autoImplicit false

/-! Complete Lemma I.1 (Cosine Reduction isomorphism `cosPoly`, `CircleRooted` ↔ all `m` roots
in `[-1, 1]`, ratio identity), Theorem II.1 (Global Cubical Homeomorphism `Φ : B_m ≃ₜ Î*`),
Corollary II.2.2 (`cn ≤ il`), Vieta positivity (`0 < cn`), and `def_cn_il_be`. -/

@[expose] public noncomputable section

namespace MandelRobinsBoundingErrorAndExactness

open Polynomial Real Filter Topology
open scoped Classical Pointwise

lemma cosNode_zero (n : ℕ) : cosNode n 0 = 1 := by
  unfold cosNode; simp

lemma cosNode_strictAnti {n r₁ r₂ : ℕ} (hn : 2 ≤ n) (hlt : r₁ < r₂) (h₂ : r₂ ≤ n / 2) :
    cosNode n r₂ < cosNode n r₁ := by
  have hstep := (def_roots_nodes n hn).2.2.1
  induction hlt with
  | refl => exact hstep r₁ (by omega)
  | @step m hm ih => exact lt_trans (hstep m (by omega)) (ih (by omega))

lemma cosNode_antitone {n r₁ r₂ : ℕ} (hn : 2 ≤ n) (hle : r₁ ≤ r₂) (h₂ : r₂ ≤ n / 2) :
    cosNode n r₂ ≤ cosNode n r₁ := by
  rcases eq_or_lt_of_le hle with rfl | hlt
  · exact le_rfl
  · exact le_of_lt (cosNode_strictAnti hn hlt h₂)

lemma il_nonneg {n : ℕ} (hn : 2 ≤ n) {p : ℝ[X]} (hp : p ∈ Tspace n) : 0 ≤ il n p := by
  by_cases hp0 : p = 0
  · subst hp0; rw [il_zero]
  · exact le_of_lt (il_pos_of_ne_zero hn hp hp0)

/-! ## Section 1: Cosine reduction linear isomorphism `cosPoly` (Lemma I.1(1) & (3)) -/

/-- The palindromic lift `Q ↦ (X + 1)^{n % 2} * liftEven (n / 2) Q`. -/
def liftTspace (n : ℕ) (Q : ℝ[X]) : ℝ[X] :=
  (X + 1) ^ (n % 2) * liftEven (n / 2) Q

lemma liftTspace_add (n : ℕ) (P Q : ℝ[X]) :
    liftTspace n (P + Q) = liftTspace n P + liftTspace n Q := by
  unfold liftTspace; rw [liftEven_add, mul_add]

lemma liftTspace_sub (n : ℕ) (P Q : ℝ[X]) :
    liftTspace n (P - Q) = liftTspace n P - liftTspace n Q := by
  unfold liftTspace; rw [liftEven_sub, mul_sub]

lemma liftTspace_C_mul (n : ℕ) (a : ℝ) (Q : ℝ[X]) :
    liftTspace n (C a * Q) = C a * liftTspace n Q := by
  unfold liftTspace; rw [liftEven_C_mul]; ring

lemma liftTspace_zero (n : ℕ) : liftTspace n 0 = 0 := by
  unfold liftTspace; rw [liftEven_zero, mul_zero]

lemma liftTspace_Dn {n : ℕ} (hn : 2 ≤ n) : liftTspace n (Dn n) = X ^ n + 1 :=
  (X_pow_add_one_eq_liftEven_Dn hn).symm

/-- `liftEven m Q = 0` with `deg Q ≤ m` implies `Q = 0`. -/
lemma eq_zero_of_liftEven_eq_zero {m : ℕ} {Q : ℝ[X]} (hdeg : Q.natDegree ≤ m)
    (h : liftEven m Q = 0) : Q = 0 := by
  by_contra hne
  have hzero : ∀ u ∈ Set.Icc (-1 : ℝ) 1, Q.eval u = 0 := by
    intro u hu
    have hθ := aeval_exp_liftEven hdeg (Real.arccos u)
    rw [h, map_zero, Real.cos_arccos hu.1 hu.2] at hθ
    have hexp_ne : Complex.exp (↑(m * Real.arccos u) * Complex.I) ≠ 0 := Complex.exp_ne_zero _
    have hval : ((Q.eval u : ℝ) : ℂ) = 0 := by
      rcases mul_eq_zero.mp hθ.symm with h1 | h2
      · exact absurd h1 hexp_ne
      · exact h2
    exact Complex.ofReal_eq_zero.mp hval
  -- Q has infinitely many roots in [-1, 1], contradicting Q ≠ 0
  set N : ℕ := Q.natDegree + 1
  let f : ℕ → ℝ := fun k => (k : ℝ) / (N : ℝ)
  have hf_inj : Set.InjOn f (Finset.range N : Set ℕ) := by
    intro a _ b _ hab
    dsimp only [f] at hab
    have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
    have : (a : ℝ) = (b : ℝ) := mul_right_cancel₀ (inv_ne_zero hN) (by simpa [div_eq_mul_inv] using hab)
    exact_mod_cast this
  have hsub : (Finset.range N).image f ⊆ Q.roots.toFinset := by
    intro x hx
    rw [Finset.mem_image] at hx
    rcases hx with ⟨k, hk, rfl⟩
    rw [Finset.mem_range] at hk
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hne, Polynomial.IsRoot]
    apply hzero
    constructor
    · have : (0 : ℝ) ≤ (k : ℝ) / (N : ℝ) := by positivity
      linarith
    · rw [div_le_one (by positivity : (0 : ℝ) < N)]
      exact_mod_cast le_of_lt hk
  have hcard1 : ((Finset.range N).image f).card = N := by
    rw [Finset.card_image_of_injOn hf_inj, Finset.card_range]
  have hcard2 : Q.roots.toFinset.card ≤ Q.natDegree :=
    le_trans (Multiset.toFinset_card_le _) (Polynomial.card_roots' Q)
  have hle := Finset.card_le_card hsub
  omega

/-- `liftTspace n Q = 0` with `deg Q ≤ n / 2` implies `Q = 0`. -/
lemma eq_zero_of_liftTspace_eq_zero {n : ℕ} {Q : ℝ[X]} (hdeg : Q.natDegree ≤ n / 2)
    (h : liftTspace n Q = 0) : Q = 0 := by
  unfold liftTspace at h
  have hX1 : ((X + 1 : ℝ[X]) ^ (n % 2)) ≠ 0 := by
    apply pow_ne_zero
    intro hz
    have := congr_arg (fun p => p.eval 0) hz
    simp at this
  have hle : liftEven (n / 2) Q = 0 := (mul_eq_zero.mp h).resolve_left hX1
  exact eq_zero_of_liftEven_eq_zero hdeg hle

/-- The linear map `(Fin (n/2) → ℝ) →ₗ[ℝ] (Fin (n/2) → ℝ)` sending coefficients of `Q` (deg `< m`)
to `σ`-basis coordinates of `liftTspace n Q`. -/
def liftTspaceLin (n : ℕ) : (Fin (n / 2) → ℝ) →ₗ[ℝ] (Fin (n / 2) → ℝ) where
  toFun a := toCoeffs n (liftTspace n (∑ i : Fin (n / 2), C (a i) * X ^ i.1))
  map_add' a b := by
    have hsum : (∑ i : Fin (n / 2), C ((a + b) i) * X ^ i.1) =
        (∑ i : Fin (n / 2), C (a i) * X ^ i.1) + ∑ i : Fin (n / 2), C (b i) * X ^ i.1 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => by simp [add_mul]
    rw [hsum, liftTspace_add]
    funext i
    unfold toCoeffs
    simp only [Pi.add_apply, coeff_add]
    split_ifs <;> ring
  map_smul' r a := by
    have hsum : (∑ i : Fin (n / 2), C ((r • a) i) * X ^ i.1) =
        C r * ∑ i : Fin (n / 2), C (a i) * X ^ i.1 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by simp [mul_assoc]
    rw [hsum, liftTspace_C_mul]
    funext i
    unfold toCoeffs
    simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, coeff_C_mul]
    split_ifs <;> ring

lemma polyOfVec_natDegree_lt {m : ℕ} (hm : 0 < m) (a : Fin m → ℝ) :
    (∑ i : Fin m, C (a i) * X ^ i.1).natDegree < m := by
  have hle : (∑ i : Fin m, C (a i) * X ^ i.1).natDegree ≤ m - 1 := by
    apply Polynomial.natDegree_sum_le_of_forall_le
    intro i _
    exact le_trans (natDegree_C_mul_le _ _) (by rw [natDegree_X_pow]; have := i.2; omega)
  omega

lemma polyOfVec_coeff {m : ℕ} (a : Fin m → ℝ) (i : Fin m) :
    (∑ j : Fin m, C (a j) * X ^ j.1).coeff i.1 = a i := by
  rw [Polynomial.finsetSum_coeff]
  simp only [coeff_C_mul, coeff_X_pow]
  rw [Finset.sum_eq_single i]
  · simp
  · intro b _ hbi
    have hne : i.1 ≠ b.1 := fun h => hbi (Fin.ext h.symm)
    simp [hne]
  · intro hi; exact absurd (Finset.mem_univ i) hi

lemma liftTspaceLin_bijective {n : ℕ} (hn : 2 ≤ n) : Function.Bijective (liftTspaceLin n) := by
  have hinj : Function.Injective (liftTspaceLin n) := by
    rw [injective_iff_map_eq_zero]
    intro a ha
    have hdeg : (∑ i : Fin (n / 2), C (a i) * X ^ i.1).natDegree < n / 2 :=
      polyOfVec_natDegree_lt (by omega) a
    have hmem : liftTspace n (∑ i : Fin (n / 2), C (a i) * X ^ i.1) ∈ Tspace n :=
      liftTspace_mem hn hdeg
    have hzero : liftTspace n (∑ i : Fin (n / 2), C (a i) * X ^ i.1) = 0 := by
      have h1 := ofCoeffs_toCoeffs hmem
      change ofCoeffs n (liftTspaceLin n a) = _ at h1
      rw [ha, ofCoeffs_zero] at h1
      exact h1.symm
    have hQ0 : (∑ i : Fin (n / 2), C (a i) * X ^ i.1) = 0 :=
      eq_zero_of_liftTspace_eq_zero (le_of_lt hdeg) hzero
    funext i
    have := congr_arg (fun p => p.coeff i.1) hQ0
    rwa [polyOfVec_coeff, coeff_zero] at this
  exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩

/-- The unique cosine-reduction polynomial `Q = cosPoly n p` of degree `< n / 2` such that
`p = (X + 1)^{n % 2} * liftEven (n / 2) Q` for `p ∈ Tspace n` (Lemma I.1(1)). -/
def cosPoly (n : ℕ) (p : ℝ[X]) : ℝ[X] :=
  if hn : 2 ≤ n then
    let e := LinearEquiv.ofBijective (liftTspaceLin n) (liftTspaceLin_bijective hn)
    ∑ i : Fin (n / 2), C (e.symm (toCoeffs n p) i) * X ^ i.1
  else 0

lemma cosPoly_natDegree_lt {n : ℕ} (hn : 2 ≤ n) (p : ℝ[X]) :
    (cosPoly n p).natDegree < n / 2 := by
  unfold cosPoly
  simp only [hn, ↓reduceDIte]
  exact polyOfVec_natDegree_lt (by omega) _

lemma liftTspace_cosPoly {n : ℕ} (hn : 2 ≤ n) {p : ℝ[X]} (hp : p ∈ Tspace n) :
    liftTspace n (cosPoly n p) = p := by
  unfold cosPoly
  simp only [hn, ↓reduceDIte]
  set e := LinearEquiv.ofBijective (liftTspaceLin n) (liftTspaceLin_bijective hn)
  have hmem : liftTspace n (∑ i : Fin (n / 2), C (e.symm (toCoeffs n p) i) * X ^ i.1) ∈ Tspace n :=
    liftTspace_mem hn (polyOfVec_natDegree_lt (by omega) _)
  have htc : toCoeffs n (liftTspace n (∑ i : Fin (n / 2), C (e.symm (toCoeffs n p) i) * X ^ i.1)) =
      toCoeffs n p := by
    change e (e.symm (toCoeffs n p)) = toCoeffs n p
    exact e.apply_symm_apply _
  calc liftTspace n (∑ i : Fin (n / 2), C (e.symm (toCoeffs n p) i) * X ^ i.1)
      = ofCoeffs n (toCoeffs n (liftTspace n (∑ i : Fin (n / 2), C (e.symm (toCoeffs n p) i) * X ^ i.1))) :=
        (ofCoeffs_toCoeffs hmem).symm
    _ = ofCoeffs n (toCoeffs n p) := by rw [htc]
    _ = p := ofCoeffs_toCoeffs hp

lemma cosPoly_unique {n : ℕ} (hn : 2 ≤ n) {p Q : ℝ[X]} (hp : p ∈ Tspace n)
    (hdeg : Q.natDegree < n / 2) (hlift : liftTspace n Q = p) : cosPoly n p = Q := by
  have hsub : liftTspace n (cosPoly n p - Q) = 0 := by
    rw [liftTspace_sub, liftTspace_cosPoly hn hp, hlift, sub_self]
  have hdeg_sub : (cosPoly n p - Q).natDegree ≤ n / 2 :=
    le_of_lt (lt_of_le_of_lt (natDegree_sub_le _ _) (max_lt (cosPoly_natDegree_lt hn p) hdeg))
  exact sub_eq_zero.mp (eq_zero_of_liftTspace_eq_zero hdeg_sub hsub)

lemma cosPoly_eq_zero_iff {n : ℕ} (hn : 2 ≤ n) {p : ℝ[X]} (hp : p ∈ Tspace n) :
    cosPoly n p = 0 ↔ p = 0 := by
  constructor
  · intro h; rw [← liftTspace_cosPoly hn hp, h, liftTspace_zero]
  · rintro rfl; exact cosPoly_unique hn (zero_mem_Tspace_core n) (by simp; omega) (liftTspace_zero n)

lemma cosPoly_pencil {n : ℕ} (hn : 2 ≤ n) {p : ℝ[X]} (hp : p ∈ Tspace n) (α : ℝ) :
    pencil n p α = liftTspace n (C α * Dn n + cosPoly n p) := by
  unfold pencil
  rw [liftTspace_add, liftTspace_C_mul, liftTspace_Dn hn, liftTspace_cosPoly hn hp]

lemma Dn_natDegree {n : ℕ} (_hn : 2 ≤ n) : (Dn n).natDegree = n / 2 := by
  unfold Dn
  have h2 : ((2 : ℝ) ^ (n / 2)) ≠ 0 := pow_ne_zero _ two_ne_zero
  rw [natDegree_C_mul h2,
      Polynomial.natDegree_prod_of_monic _ _ (fun i _ => Polynomial.monic_X_sub_C _)]
  simp

lemma Dn_leadingCoeff {n : ℕ} (_hn : 2 ≤ n) : (Dn n).leadingCoeff = (2 : ℝ) ^ (n / 2) := by
  unfold Dn
  have hprod_monic : (∏ i : Fin (n / 2), (X - C (tNode0 n i) : ℝ[X])).Monic :=
    Polynomial.monic_prod_of_monic _ _ (fun i _ => Polynomial.monic_X_sub_C _)
  rw [leadingCoeff_mul, leadingCoeff_C, hprod_monic.leadingCoeff, mul_one]

/-- Positive constant `κ_{n,r} > 0` in the evaluation `p_α(θ_n^r) = κ_{n,r} (-1)^r P_α(v_r)`. -/
def kappaNR (n r : ℕ) : ℝ :=
  if n % 2 = 0 then (1 : ℝ) else 2 * Real.cos (π * r / n)

lemma kappaNR_pos {n r : ℕ} (hn : 2 ≤ n) (hr : r ≤ n / 2) : 0 < kappaNR n r := by
  unfold kappaNR
  split_ifs with hmod
  · norm_num
  · have hpos : 0 < Real.cos (π * r / n) := by
      apply Real.cos_pos_of_mem_Ioo
      constructor
      · have : 0 ≤ π * (r : ℝ) / (n : ℝ) := by positivity
        linarith [Real.pi_pos]
      · have hn_pos : (0 : ℝ) < n := by positivity
        rw [div_lt_iff₀ hn_pos]
        have hlt : 2 * (r : ℝ) < (n : ℝ) := by exact_mod_cast (show 2 * r < n by omega)
        nlinarith [Real.pi_pos]
    linarith

lemma aeval_theta_pow_liftTspace {n r : ℕ} (hn : 2 ≤ n) {Q : ℝ[X]} (hdeg : Q.natDegree ≤ n / 2) :
    aeval (theta n ^ r) (liftTspace n Q) =
      (((kappaNR n r * (-1 : ℝ) ^ r * Q.eval (cosNode n r)) : ℝ) : ℂ) := by
  unfold liftTspace
  rw [map_mul, map_pow, theta_pow_eq, aeval_exp_liftEven hdeg]
  have hcos : Real.cos (2 * π * r / n) = cosNode n r := rfl
  rw [hcos]
  by_cases hmod : n % 2 = 0
  · rw [hmod, pow_zero, one_mul]
    have hkap : kappaNR n r = 1 := by unfold kappaNR; simp only [hmod, ↓reduceIte]
    have hexp : Complex.exp (↑((n / 2 : ℕ) * (2 * π * r / n)) * Complex.I) = ((-1 : ℝ) ^ r : ℂ) := by
      have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have h2m : ((n / 2 : ℕ) : ℝ) * 2 = (n : ℝ) := by exact_mod_cast (show (n / 2) * 2 = n by omega)
      have harg : ↑((n / 2 : ℕ) * (2 * π * r / n)) * Complex.I = (r : ℕ) * ((π : ℂ) * Complex.I) := by
        have h1 : ((n / 2 : ℕ) : ℝ) * (2 * π * r / n) = (r : ℝ) * π := by
          have hmul : ((n / 2 : ℕ) : ℝ) * (2 * π * r / n) = (((n / 2 : ℕ) : ℝ) * 2) * (π * r / n) := by ring
          rw [hmul, h2m]
          field_simp
        rw [h1]; push_cast; ring
      rw [harg, Complex.exp_nat_mul, Complex.exp_pi_mul_I]
      simp
    rw [hexp, hkap]
    push_cast; ring
  · have hmod1 : n % 2 = 1 := by omega
    rw [hmod1, pow_one, exp_add_one_factor]
    have hkap : kappaNR n r = 2 * Real.cos (π * r / n) := by unfold kappaNR; simp only [hmod, ↓reduceIte]
    have hhalf : (2 * π * r / n) / 2 = π * r / n := by ring
    rw [hhalf]
    have hexp : Complex.exp (↑(π * r / n) * Complex.I) *
        Complex.exp (↑((n / 2 : ℕ) * (2 * π * r / n)) * Complex.I) = ((-1 : ℝ) ^ r : ℂ) := by
      rw [← Complex.exp_add]
      have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have h2m : 2 * ((n / 2 : ℕ) : ℝ) + 1 = (n : ℝ) := by
        exact_mod_cast (show 2 * (n / 2) + 1 = n by omega)
      have harg : ↑(π * r / n) * Complex.I + ↑((n / 2 : ℕ) * (2 * π * r / n)) * Complex.I =
          (r : ℕ) * ((π : ℂ) * Complex.I) := by
        have h1 : π * r / n + ((n / 2 : ℕ) : ℝ) * (2 * π * r / n) = (r : ℝ) * π := by
          have hmul : π * (r : ℝ) / n + ((n / 2 : ℕ) : ℝ) * (2 * π * r / n) =
              (2 * ((n / 2 : ℕ) : ℝ) + 1) * (π * r / n) := by ring
          rw [hmul, h2m]
          field_simp
        rw [← add_mul, ← Complex.ofReal_add, h1]
        push_cast; ring
      rw [harg, Complex.exp_nat_mul, Complex.exp_pi_mul_I]
      simp
    rw [hkap]
    have hrew : (2 * (Real.cos (π * r / n) : ℂ) * Complex.exp (↑(π * r / n) * Complex.I)) *
        (Complex.exp (↑((n / 2 : ℕ) * (2 * π * r / n)) * Complex.I) * ((Q.eval (cosNode n r) : ℝ) : ℂ)) =
        2 * (Real.cos (π * r / n) : ℂ) *
          (Complex.exp (↑(π * r / n) * Complex.I) *
            Complex.exp (↑((n / 2 : ℕ) * (2 * π * r / n)) * Complex.I)) *
          ((Q.eval (cosNode n r) : ℝ) : ℂ) := by ring
    rw [hrew, hexp]
    push_cast; ring

/-- Lemma I.1(3): `D_n(v_r) ≠ 0` and `I_r(p) = -Q(v_r) / D_n(v_r)`. -/
lemma Dn_eval_cosNode_eq {n r : ℕ} (hn : 2 ≤ n) (_hr : r ≤ n / 2) :
    kappaNR n r * (-1 : ℝ) ^ r * (Dn n).eval (cosNode n r) = 2 := by
  have h1 := aeval_theta_pow_liftTspace (n := n) (r := r) hn (Q := Dn n) (le_of_eq (Dn_natDegree hn))
  rw [liftTspace_Dn hn] at h1
  have h2 : aeval (theta n ^ r) (X ^ n + 1 : ℝ[X]) = (2 : ℂ) := by
    rw [map_add, map_pow, aeval_X, map_one, ← pow_mul, mul_comm r n, pow_mul,
        theta_pow_n (by omega : 0 < n), one_pow]
    norm_num
  rw [h2] at h1
  have hre := congr_arg Complex.re h1
  rw [Complex.ofReal_re] at hre
  exact hre.symm

lemma Dn_eval_cosNode_ne_zero {n r : ℕ} (hn : 2 ≤ n) (hr : r ≤ n / 2) :
    (Dn n).eval (cosNode n r) ≠ 0 := by
  intro hz
  have h := Dn_eval_cosNode_eq hn hr
  rw [hz, mul_zero] at h
  norm_num at h

lemma interlaceFun_eq_neg_div_Dn {n r : ℕ} (hn : 2 ≤ n) (hr : r ≤ n / 2)
    {p : ℝ[X]} (hp : p ∈ Tspace n) :
    interlaceFun n r p = - (cosPoly n p).eval (cosNode n r) / (Dn n).eval (cosNode n r) := by
  unfold interlaceFun
  have h1 := aeval_theta_pow_liftTspace (n := n) (r := r) hn (Q := cosPoly n p)
    (le_of_lt (cosPoly_natDegree_lt hn p))
  rw [liftTspace_cosPoly hn hp] at h1
  rw [h1, Complex.ofReal_re]
  have hDn := Dn_eval_cosNode_eq hn hr
  have hDn_ne := Dn_eval_cosNode_ne_zero hn hr
  field_simp
  linear_combination -(cosPoly n p).eval (cosNode n r) * hDn

/-! ## Section 2: Lemma I.1(2) — `CircleRooted (pencil n p α)` ↔ all `m` roots of `P_α` in `[-1, 1]` -/

lemma quad_circleRooted_of_mem_Icc {u : ℝ} (hu1 : -1 ≤ u) (hu2 : u ≤ 1) :
    CircleRooted (X ^ 2 - C (2 * u) * X + 1 : ℝ[X]) := by
  intro z hz
  simp only [map_add, map_sub, map_mul, map_pow, aeval_X, aeval_C, map_one, map_ofNat] at hz
  -- Rewrite z^2 - 2uz + 1 = 0 ⇒ (z - u)^2 = -(1 - u^2)
  have hsq : (z - (u : ℂ)) ^ 2 = -(((1 - u ^ 2 : ℝ) : ℂ)) := by
    push_cast; linear_combination hz
  have h1u : 0 ≤ 1 - u ^ 2 := by nlinarith
  set s : ℝ := Real.sqrt (1 - u ^ 2)
  have hs2 : s ^ 2 = 1 - u ^ 2 := Real.sq_sqrt h1u
  have hfac : (z - ((u : ℂ) + (s : ℂ) * Complex.I)) * (z - ((u : ℂ) - (s : ℂ) * Complex.I)) = 0 := by
    have : (z - ((u : ℂ) + (s : ℂ) * Complex.I)) * (z - ((u : ℂ) - (s : ℂ) * Complex.I)) =
        (z - (u : ℂ)) ^ 2 + ((s ^ 2 : ℝ) : ℂ) := by
      push_cast; ring_nf; rw [Complex.I_sq]; ring
    rw [this, hs2, hsq, neg_add_cancel]
  have hnorm_us : ∀ sign : ℝ, sign ^ 2 = 1 → ‖(u : ℂ) + ((sign * s : ℝ) : ℂ) * Complex.I‖ = 1 := by
    intro sign hsign
    rw [Complex.norm_eq_sqrt_sq_add_sq]
    have hre : ((u : ℂ) + ((sign * s : ℝ) : ℂ) * Complex.I).re = u := by simp
    have him : ((u : ℂ) + ((sign * s : ℝ) : ℂ) * Complex.I).im = sign * s := by simp
    rw [hre, him]
    have hsum : u ^ 2 + (sign * s) ^ 2 = 1 := by
      have : (sign * s) ^ 2 = sign ^ 2 * s ^ 2 := by ring
      rw [this, hsign, one_mul, hs2]; ring
    rw [hsum, Real.sqrt_one]
  rcases mul_eq_zero.mp hfac with h1 | h2
  · have hz_eq : z = (u : ℂ) + ((1 * s : ℝ) : ℂ) * Complex.I := by
      push_cast; linear_combination h1
    rw [hz_eq]; exact hnorm_us 1 (by norm_num)
  · have hz_eq : z = (u : ℂ) + (((-1) * s : ℝ) : ℂ) * Complex.I := by
      push_cast; linear_combination h2
    rw [hz_eq]; exact hnorm_us (-1) (by norm_num)

lemma circleRooted_of_prod_quad {n : ℕ} {α : ℝ} (hα : α ≠ 0) {u : Fin (n / 2) → ℝ}
    (hu : ∀ i, -1 ≤ u i ∧ u i ≤ 1) :
    CircleRooted (C α * ((X + 1) ^ (n % 2) * ∏ i : Fin (n / 2), (X ^ 2 - C (2 * u i) * X + 1))) := by
  intro z hz
  rw [map_mul, map_mul, map_pow, map_prod, aeval_C] at hz
  have hαc : (algebraMap ℝ ℂ) α ≠ 0 := by
    intro h; exact hα (Complex.ofReal_eq_zero.mp h)
  rcases mul_eq_zero.mp hz with h1 | h2
  · exact absurd h1 hαc
  · rcases mul_eq_zero.mp h2 with h3 | h4
    · have h3' : aeval z (X + 1 : ℝ[X]) = 0 := by
        by_contra hne
        exact pow_ne_zero (n % 2) hne h3
      simp only [map_add, aeval_X, map_one] at h3'
      have hz1 : z = -1 := eq_neg_of_add_eq_zero_left h3'
      rw [hz1, norm_neg, norm_one]
    · rw [Finset.prod_eq_zero_iff] at h4
      rcases h4 with ⟨i, _, hi⟩
      exact quad_circleRooted_of_mem_Icc (hu i).1 (hu i).2 z hi

/-- Forward direction of Lemma I.1(2): if `P_α(u) = α * 2^m ∏ (u - u_i)` with `u_i ∈ [-1, 1]`,
then `pencil n p α` is circle-rooted. -/
lemma circleRooted_of_cosPoly_factor {n : ℕ} (hn : 2 ≤ n) {p : ℝ[X]} (hp : p ∈ Tspace n)
    {α : ℝ} (hα : α ≠ 0) {u : Fin (n / 2) → ℝ} (hu : ∀ i, -1 ≤ u i ∧ u i ≤ 1)
    (hfac : C α * Dn n + cosPoly n p = C (α * (2 : ℝ) ^ (n / 2)) * ∏ i : Fin (n / 2), (X - C (u i))) :
    CircleRooted (pencil n p α) := by
  rw [cosPoly_pencil hn hp α, hfac, map_mul, mul_assoc, liftTspace_C_mul]
  unfold liftTspace
  rw [← prod_quad_eq_liftEven u]
  exact circleRooted_of_prod_quad hα hu

/-- Reverse direction of Lemma I.1(2): if `f = liftEven m P` (`P` degree `m`, leading coeff `c ≠ 0`)
is circle-rooted, then `P` factors as `C c * ∏ i : Fin m, (X - C (u i))` with `u i ∈ [-1, 1]`. -/
lemma exists_real_roots_of_circleRooted_liftEven :
    ∀ (m : ℕ) (P : ℝ[X]), P.natDegree = m → P ≠ 0 → CircleRooted (liftEven m P) →
      ∃ u : Fin m → ℝ, (∀ i, -1 ≤ u i ∧ u i ≤ 1) ∧
        P = C P.leadingCoeff * ∏ i : Fin m, (X - C (u i)) := by
  intro m
  induction m with
  | zero =>
    intro P hdeg _ _
    refine ⟨Fin.elim0, fun i => Fin.elim0 i, ?_⟩
    simp only [Finset.univ_eq_empty, Finset.prod_empty, mul_one]
    rw [Polynomial.leadingCoeff, hdeg]
    exact Polynomial.eq_C_of_natDegree_eq_zero hdeg
  | succ m ih =>
    intro P hdeg hP0 hcr
    -- f = liftEven (m+1) P is palindromic of degree 2(m+1) with leading coeff c / 2^{m+1} ≠ 0.
    -- Its complex extension has at least one root z ∈ ℂ, which satisfies ‖z‖ = 1!
    set f : ℝ[X] := liftEven (m + 1) P
    have hf_deg : f.natDegree = 2 * (m + 1) := by
      -- Only k = m + 1 contributes to coeff (2*(m+1)) of liftEven (m+1) P
      have hterm_deg : ∀ k ∈ Finset.range (m + 1),
          (C (P.coeff k / (2 : ℝ) ^ k) * (X ^ (m + 1 - k) * (X ^ 2 + 1 : ℝ[X]) ^ k)).natDegree <
            2 * (m + 1) := by
        intro k hk
        rw [Finset.mem_range] at hk
        have h1 : ((X ^ 2 + 1 : ℝ[X]) ^ k).natDegree ≤ 2 * k := by
          calc ((X ^ 2 + 1 : ℝ[X]) ^ k).natDegree
              ≤ k * (X ^ 2 + 1 : ℝ[X]).natDegree := natDegree_pow_le
            _ = k * 2 := by
              have : (1 : ℝ[X]).natDegree < (X ^ 2 : ℝ[X]).natDegree := by
                rw [natDegree_one, natDegree_X_pow]; omega
              rw [natDegree_add_eq_left_of_natDegree_lt this, natDegree_X_pow]
            _ = 2 * k := by ring
        calc (C (P.coeff k / (2 : ℝ) ^ k) * (X ^ (m + 1 - k) * (X ^ 2 + 1 : ℝ[X]) ^ k)).natDegree
            ≤ (X ^ (m + 1 - k) * (X ^ 2 + 1 : ℝ[X]) ^ k).natDegree := natDegree_C_mul_le _ _
          _ ≤ (X ^ (m + 1 - k) : ℝ[X]).natDegree + ((X ^ 2 + 1 : ℝ[X]) ^ k).natDegree := natDegree_mul_le
          _ ≤ (m + 1 - k) + 2 * k := by rw [natDegree_X_pow]; omega
          _ < 2 * (m + 1) := by omega
      have htop_deg : (C (P.coeff (m + 1) / (2 : ℝ) ^ (m + 1)) *
          (X ^ (m + 1 - (m + 1)) * (X ^ 2 + 1 : ℝ[X]) ^ (m + 1))).natDegree = 2 * (m + 1) := by
        have hlc : P.coeff (m + 1) / (2 : ℝ) ^ (m + 1) ≠ 0 := by
          apply div_ne_zero _ (pow_ne_zero _ two_ne_zero)
          rw [← hdeg]; exact leadingCoeff_ne_zero.mpr hP0
        simp only [Nat.sub_self, pow_zero, one_mul]
        rw [natDegree_C_mul hlc]
        have hX2_monic : (X ^ 2 + 1 : ℝ[X]).Monic := by
          simpa [map_one] using Polynomial.monic_X_pow_add_C (1 : ℝ) (by omega : 2 ≠ 0)
        rw [hX2_monic.natDegree_pow]
        have h1 : (1 : ℝ[X]).natDegree < (X ^ 2 : ℝ[X]).natDegree := by
          rw [natDegree_one, natDegree_X_pow]; omega
        rw [natDegree_add_eq_left_of_natDegree_lt h1, natDegree_X_pow]; ring
      set top : ℝ[X] := C (P.coeff (m + 1) / (2 : ℝ) ^ (m + 1)) *
          (X ^ (m + 1 - (m + 1)) * (X ^ 2 + 1 : ℝ[X]) ^ (m + 1))
      set rest : ℝ[X] := ∑ k ∈ Finset.range (m + 1),
          C (P.coeff k / (2 : ℝ) ^ k) * (X ^ (m + 1 - k) * (X ^ 2 + 1 : ℝ[X]) ^ k)
      have hrest_lt : rest.natDegree < top.natDegree := by
        rw [htop_deg]
        have hsum_le : ∀ s : Finset ℕ, (∀ k ∈ s,
            (C (P.coeff k / (2 : ℝ) ^ k) *
              (X ^ (m + 1 - k) * (X ^ 2 + 1 : ℝ[X]) ^ k)).natDegree < 2 * (m + 1)) →
            (∑ k ∈ s, C (P.coeff k / (2 : ℝ) ^ k) *
              (X ^ (m + 1 - k) * (X ^ 2 + 1 : ℝ[X]) ^ k)).natDegree < 2 * (m + 1) := by
          intro s
          induction s using Finset.induction_on with
          | empty => intro _; rw [Finset.sum_empty, natDegree_zero]; omega
          | insert a s ha ih =>
            intro hall
            rw [Finset.sum_insert ha]
            have h1 := hall a (Finset.mem_insert_self a s)
            have h2 := ih (fun k hk => hall k (Finset.mem_insert_of_mem hk))
            exact lt_of_le_of_lt (Polynomial.natDegree_add_le _ _) (max_lt h1 h2)
        exact hsum_le (Finset.range (m + 1)) hterm_deg
      have hf_eq : f = top + rest := by
        dsimp only [f, top, rest]; unfold liftEven; rw [Finset.sum_range_succ, add_comm]
      rw [hf_eq, Polynomial.natDegree_add_eq_left_of_natDegree_lt hrest_lt, htop_deg]
    have hf0 : f ≠ 0 := by intro h; rw [h, natDegree_zero] at hf_deg; omega
    -- Find a complex root z of f (via IsAlgClosed ℂ)
    set fc : ℂ[X] := f.map (algebraMap ℝ ℂ)
    have hfc_deg : fc.degree ≠ 0 := by
      rw [Polynomial.degree_eq_natDegree (by
        intro h; exact hf0 ((Polynomial.map_eq_zero_iff (algebraMap ℝ ℂ).injective).mp h)),
        Polynomial.natDegree_map_eq_of_injective (algebraMap ℝ ℂ).injective, hf_deg]
      exact_mod_cast (by omega : 2 * (m + 1) ≠ 0)
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_root fc hfc_deg
    have hzaeval : aeval z f = 0 := by
      have h1 : fc.eval z = aeval z f := by dsimp only [fc]; rw [Polynomial.eval_map, Polynomial.aeval_def]
      rw [← h1]; exact hz
    have hznorm : ‖z‖ = 1 := hcr z hzaeval
    -- Write z = exp(i * Complex.arg z) and u0 = z.re = cos(arg z) ∈ [-1, 1]
    set θ : ℝ := Complex.arg z
    have hz_eq : z = Complex.exp (↑θ * Complex.I) := by
      have h := Complex.norm_mul_exp_arg_mul_I z
      rw [hznorm, Complex.ofReal_one, one_mul] at h
      exact h.symm
    set u0 : ℝ := Real.cos θ
    have hu0_mem : -1 ≤ u0 ∧ u0 ≤ 1 := ⟨Real.neg_one_le_cos θ, Real.cos_le_one θ⟩
    -- Evaluate P at u0: aeval (exp(iθ)) (liftEven (m+1) P) = exp(i(m+1)θ) * P(u0) = 0 ⇒ P(u0) = 0!
    have hPu0 : P.eval u0 = 0 := by
      have h1 := aeval_exp_liftEven (m := m + 1) (Q := P) (le_of_eq hdeg) θ
      rw [← hz_eq] at h1
      change aeval z f = _ at h1
      rw [hzaeval] at h1
      have hexp_ne : Complex.exp (↑((m + 1 : ℕ) * θ) * Complex.I) ≠ 0 := Complex.exp_ne_zero _
      have hval : ((P.eval u0 : ℝ) : ℂ) = 0 := (mul_eq_zero.mp h1.symm).resolve_left hexp_ne
      exact Complex.ofReal_eq_zero.mp hval
    -- Factor P = (X - C u0) * Q with deg Q = m!
    have hdvd : (X - C u0 : ℝ[X]) ∣ P := Polynomial.dvd_iff_isRoot.mpr hPu0
    rcases hdvd with ⟨Q, hPQ⟩
    have hQ0 : Q ≠ 0 := by intro h; rw [h, mul_zero] at hPQ; exact hP0 hPQ
    have hQ_deg : Q.natDegree = m := by
      have h1 := congr_arg Polynomial.natDegree hPQ
      rw [hdeg, Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero u0) hQ0, natDegree_X_sub_C] at h1
      omega
    -- Show liftEven (m+1) P = C (1/2) * (X^2 - 2u0 X + 1) * liftEven m Q (compare on unit circle!)
    have hlift_fac : f = C (1 / 2 : ℝ) * (X ^ 2 - C (2 * u0) * X + 1) * liftEven m Q := by
      apply eq_of_aeval_exp_eq
      intro φ
      dsimp only [f]
      rw [aeval_exp_liftEven (le_of_eq hdeg) φ, map_mul, map_mul, aeval_C,
          exp_quad_factor u0 φ, aeval_exp_liftEven (le_of_eq hQ_deg) φ,
          hPQ, eval_mul, eval_sub, eval_X, eval_C]
      have hexp : Complex.exp (↑(((m + 1 : ℕ) : ℝ) * φ) * Complex.I) =
          Complex.exp (↑φ * Complex.I) * Complex.exp (↑((m : ℝ) * φ) * Complex.I) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      have hhalf : (algebraMap ℝ ℂ) (1 / 2 : ℝ) = (1 / 2 : ℂ) := by
        show ((1 / 2 : ℝ) : ℂ) = 1 / 2; push_cast; rfl
      have hprod_c : (((Real.cos φ - u0) * Q.eval (Real.cos φ) : ℝ) : ℂ) =
          ((Real.cos φ : ℂ) - (u0 : ℂ)) * ((Q.eval (Real.cos φ) : ℝ) : ℂ) := by
        rw [Complex.ofReal_mul, Complex.ofReal_sub]
      rw [hexp, hhalf, hprod_c, Complex.ofReal_sub]
      ring
    have hQ_cr : CircleRooted (liftEven m Q) := by
      intro w hw
      apply hcr w
      rw [hlift_fac, map_mul, hw, mul_zero]
    obtain ⟨v, hv_mem, hQ_fac⟩ := ih Q hQ_deg hQ0 hQ_cr
    have hlc_eq : P.leadingCoeff = Q.leadingCoeff := by
      rw [hPQ, leadingCoeff_mul, (monic_X_sub_C u0).leadingCoeff, one_mul]
    refine ⟨Fin.cons u0 v, ?_, ?_⟩
    · intro i
      refine Fin.cases hu0_mem (fun j => hv_mem j) i
    · conv_lhs => rw [hPQ, hQ_fac, ← hlc_eq]
      rw [Fin.prod_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      ring

/-- Helper: `P_α = C α * Dn n + cosPoly n p` has degree `n / 2` and leading coeff `α * 2^(n/2)`
for `α ≠ 0`. -/
lemma cosPoly_pencil_natDegree {n : ℕ} (hn : 2 ≤ n) (p : ℝ[X]) {α : ℝ} (hα : α ≠ 0) :
    (C α * Dn n + cosPoly n p).natDegree = n / 2 := by
  have h1 : (C α * Dn n).natDegree = n / 2 := by
    rw [natDegree_C_mul hα, Dn_natDegree hn]
  have h2 : (cosPoly n p).natDegree < (C α * Dn n).natDegree := by
    rw [h1]; exact cosPoly_natDegree_lt hn p
  rw [natDegree_add_eq_left_of_natDegree_lt h2, h1]

lemma cosPoly_pencil_leadingCoeff {n : ℕ} (hn : 2 ≤ n) (p : ℝ[X]) {α : ℝ} (hα : α ≠ 0) :
    (C α * Dn n + cosPoly n p).leadingCoeff = α * (2 : ℝ) ^ (n / 2) := by
  have h1 : (C α * Dn n).natDegree = n / 2 := by
    rw [natDegree_C_mul hα, Dn_natDegree hn]
  have h2 : (cosPoly n p).natDegree < (C α * Dn n).natDegree := by
    rw [h1]; exact cosPoly_natDegree_lt hn p
  rw [add_comm, leadingCoeff_add_of_degree_lt (degree_lt_degree h2), leadingCoeff_mul, leadingCoeff_C,
      Dn_leadingCoeff hn]

/-- Lemma I.1(2): for `p ∈ T(n)` and `α ≠ 0`, `pencil n p α` is circle-rooted iff `P_α` factors
over `ℝ` as `α * 2^m ∏ (X - u_i)` with all `u_i ∈ [-1, 1]`. -/
lemma circleRooted_pencil_iff {n : ℕ} (hn : 2 ≤ n) {p : ℝ[X]} (hp : p ∈ Tspace n)
    {α : ℝ} (hα : α ≠ 0) :
    CircleRooted (pencil n p α) ↔
      ∃ u : Fin (n / 2) → ℝ, (∀ i, -1 ≤ u i ∧ u i ≤ 1) ∧
        C α * Dn n + cosPoly n p = C (α * (2 : ℝ) ^ (n / 2)) * ∏ i : Fin (n / 2), (X - C (u i)) := by
  constructor
  · intro hcr
    set P : ℝ[X] := C α * Dn n + cosPoly n p
    have hP_deg : P.natDegree = n / 2 := cosPoly_pencil_natDegree hn p hα
    have hP_lc : P.leadingCoeff = α * (2 : ℝ) ^ (n / 2) := cosPoly_pencil_leadingCoeff hn p hα
    have hP0 : P ≠ 0 := by
      intro hz
      have hlc : P.leadingCoeff = 0 := by rw [hz, leadingCoeff_zero]
      rw [hP_lc] at hlc
      exact mul_ne_zero hα (pow_ne_zero _ two_ne_zero) hlc
    have hcr_lift : CircleRooted (liftEven (n / 2) P) := by
      intro z hz
      apply hcr z
      rw [cosPoly_pencil hn hp α]
      unfold liftTspace
      rw [map_mul, hz, mul_zero]
    obtain ⟨u, hu, hfac⟩ := exists_real_roots_of_circleRooted_liftEven (n / 2) P hP_deg hP0 hcr_lift
    rw [hP_lc] at hfac
    exact ⟨u, hu, hfac⟩
  · rintro ⟨u, hu, hfac⟩
    exact circleRooted_of_cosPoly_factor hn hp hα hu hfac

/-! ## Section 3: Root-Tuple Compactness & Closedness of `CircleRooted` -/

lemma eval_prod_X_sub_C {m : ℕ} (u : Fin m → ℝ) (x : ℝ) :
    (∏ i : Fin m, (X - C (u i) : ℝ[X])).eval x = ∏ i : Fin m, (x - u i) := by
  rw [eval_prod]
  refine Finset.prod_congr rfl fun i _ => by simp

lemma continuous_prod_quad_coeff {m : ℕ} (j : ℕ) :
    Continuous (fun u : Fin m → ℝ =>
      (∏ i : Fin m, (X ^ 2 - C (2 * u i) * X + 1 : ℝ[X])).coeff j) := by
  -- Use induction on Finset.univ via a general lemma for Finset s
  have hgen : ∀ (s : Finset (Fin m)) (k : ℕ),
      Continuous (fun u : Fin m → ℝ =>
        (∏ i ∈ s, (X ^ 2 - C (2 * u i) * X + 1 : ℝ[X])).coeff k) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro k; simp only [Finset.prod_empty]; exact continuous_const
    | insert a s ha ih =>
      intro k
      simp_rw [Finset.prod_insert ha, coeff_mul]
      refine continuous_finsetSum _ fun ab _ => ?_
      refine Continuous.mul ?_ (ih ab.2)
      -- coeff ab.1 of (X^2 - C (2 * u a) * X + 1) is continuous in u
      have hq : ∀ u : Fin m → ℝ,
          (X ^ 2 - C (2 * u a) * X + 1 : ℝ[X]).coeff ab.1 =
            (X ^ 2 + 1 : ℝ[X]).coeff ab.1 - (2 * u a) * (X : ℝ[X]).coeff ab.1 := by
        intro u
        have heq : (X ^ 2 - C (2 * u a) * X + 1 : ℝ[X]) = (X ^ 2 + 1) - C (2 * u a) * X := by ring
        rw [heq, coeff_sub, coeff_C_mul]
      simp_rw [hq]
      exact continuous_const.sub ((continuous_const.mul (continuous_apply a)).mul continuous_const)
  exact hgen Finset.univ j

lemma continuous_prod_linear_coeff {m : ℕ} (j : ℕ) :
    Continuous (fun u : Fin m → ℝ => (∏ i : Fin m, (X - C (u i) : ℝ[X])).coeff j) := by
  have hgen : ∀ (s : Finset (Fin m)) (k : ℕ),
      Continuous (fun u : Fin m → ℝ => (∏ i ∈ s, (X - C (u i) : ℝ[X])).coeff k) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro k; simp only [Finset.prod_empty]; exact continuous_const
    | insert a s ha ih =>
      intro k
      simp_rw [Finset.prod_insert ha, coeff_mul]
      refine continuous_finsetSum _ fun ab _ => ?_
      refine Continuous.mul ?_ (ih ab.2)
      have hq : ∀ u : Fin m → ℝ,
          (X - C (u a) : ℝ[X]).coeff ab.1 = (X : ℝ[X]).coeff ab.1 - (C (u a)).coeff ab.1 := by
        intro u; exact coeff_sub _ _ _
      simp_rw [hq]
      refine continuous_const.sub ?_
      cases ab.1 with
      | zero => simp only [coeff_C_zero]; exact continuous_apply a
      | succ _ => simp only [coeff_C_succ]; exact continuous_const
  exact hgen Finset.univ j

/-- Compactness of root tuples in `K^m`: if `P_k = C c_k * ∏ (X - u_{k,i})` with `u_{k,i} ∈ K`
(compact), `c_k → c`, and `(P_k).coeff j → P.coeff j` for all `j`, then there exists `u : Fin m → ℝ`
with `u i ∈ K` and `P = C c * ∏ (X - u_i)`. -/
lemma exists_root_tuple_limit {m : ℕ} {K : Set ℝ} (hK : IsCompact K)
    {Pseq : ℕ → ℝ[X]} {P : ℝ[X]} {cseq : ℕ → ℝ} {c : ℝ}
    {useq : ℕ → Fin m → ℝ}
    (hu_mem : ∀ k i, useq k i ∈ K)
    (hfac : ∀ k, Pseq k = C (cseq k) * ∏ i : Fin m, (X - C (useq k i)))
    (hc : Tendsto cseq atTop (𝓝 c))
    (hP : ∀ j : ℕ, Tendsto (fun k => (Pseq k).coeff j) atTop (𝓝 (P.coeff j))) :
    ∃ u : Fin m → ℝ, (∀ i, u i ∈ K) ∧ P = C c * ∏ i : Fin m, (X - C (u i)) := by
  have hKm : IsCompact (Set.pi Set.univ (fun _ : Fin m => K)) := isCompact_univ_pi fun _ => hK
  have hmem : ∀ k, useq k ∈ Set.pi Set.univ (fun _ : Fin m => K) := fun k i _ => hu_mem k i
  obtain ⟨u, hu, φ, hφ_mono, hφ_lim⟩ := hKm.tendsto_subseq hmem
  refine ⟨u, fun i => hu i (Set.mem_univ i), ?_⟩
  ext j
  have h1 : Tendsto (fun k => (Pseq (φ k)).coeff j) atTop (𝓝 (P.coeff j)) :=
    (hP j).comp hφ_mono.tendsto_atTop
  have h2 : Tendsto (fun k => (Pseq (φ k)).coeff j) atTop
      (𝓝 ((C c * ∏ i : Fin m, (X - C (u i))).coeff j)) := by
    have hcoeff : ∀ k, (Pseq (φ k)).coeff j =
        cseq (φ k) * (∏ i : Fin m, (X - C (useq (φ k) i))).coeff j := by
      intro k; rw [hfac (φ k), coeff_C_mul]
    simp_rw [hcoeff, coeff_C_mul]
    exact (hc.comp hφ_mono.tendsto_atTop).mul
      (((continuous_prod_linear_coeff j).tendsto u).comp hφ_lim)
  exact tendsto_nhds_unique h1 h2

/-- For `p ∈ T(n)`, `circleSet n p ∩ (0, ∞)` is closed in `(0, ∞)` (equivalently, if `α_k → α > 0`
and `CircleRooted (pencil n p (α_k))`, then `CircleRooted (pencil n p α)`). -/
lemma circleRooted_pencil_of_tendsto {n : ℕ} (hn : 2 ≤ n) {p : ℝ[X]} (hp : p ∈ Tspace n)
    {αseq : ℕ → ℝ} {α : ℝ} (hα : α ≠ 0) (hα_seq : ∀ k, αseq k ≠ 0)
    (hlim : Tendsto αseq atTop (𝓝 α))
    (hcr : ∀ k, CircleRooted (pencil n p (αseq k))) :
    CircleRooted (pencil n p α) := by
  have hchoice : ∀ k, ∃ u : Fin (n / 2) → ℝ, (∀ i, u i ∈ Set.Icc (-1 : ℝ) 1) ∧
      C (αseq k) * Dn n + cosPoly n p =
        C (αseq k * (2 : ℝ) ^ (n / 2)) * ∏ i : Fin (n / 2), (X - C (u i)) := by
    intro k
    obtain ⟨u, hu, hfac⟩ := (circleRooted_pencil_iff hn hp (hα_seq k)).mp (hcr k)
    exact ⟨u, hu, hfac⟩
  choose useq hu_mem hfac using hchoice
  have hc : Tendsto (fun k => αseq k * (2 : ℝ) ^ (n / 2)) atTop (𝓝 (α * (2 : ℝ) ^ (n / 2))) :=
    hlim.mul tendsto_const_nhds
  have hP : ∀ j : ℕ, Tendsto (fun k => (C (αseq k) * Dn n + cosPoly n p).coeff j) atTop
      (𝓝 ((C α * Dn n + cosPoly n p).coeff j)) := by
    intro j
    simp only [coeff_add, coeff_C_mul]
    exact (hlim.mul tendsto_const_nhds).add tendsto_const_nhds
  obtain ⟨u, hu, hfac_lim⟩ :=
    exists_root_tuple_limit isCompact_Icc hu_mem hfac hc hP
  exact (circleRooted_pencil_iff hn hp hα).mpr ⟨u, hu, hfac_lim⟩

/-! ## Section 4: Theorem II.1 — Global Cubical Homeomorphism `Φ : B_m ≃ₜ Î*` -/

lemma Phi_add_X_pow_add_one (n : ℕ) (u : Fin (n / 2) → ℝ) :
    Phi n u + (X ^ n + 1) = (X + 1) ^ (n % 2) * ∏ i : Fin (n / 2), (X ^ 2 - C (2 * u i) * X + 1) := by
  unfold Phi; ring

lemma pencil_Phi_one (n : ℕ) (u : Fin (n / 2) → ℝ) :
    pencil n (Phi n u) 1 = (X + 1) ^ (n % 2) * ∏ i : Fin (n / 2), (X ^ 2 - C (2 * u i) * X + 1) := by
  unfold pencil; rw [map_one, one_mul, add_comm]; exact Phi_add_X_pow_add_one n u

lemma Phi_eq_liftTspace {n : ℕ} (hn : 2 ≤ n) (u : Fin (n / 2) → ℝ) :
    Phi n u = liftTspace n (C ((2 : ℝ) ^ (n / 2)) * ∏ i : Fin (n / 2), (X - C (u i)) - Dn n) := by
  rw [liftTspace_sub, liftTspace_Dn hn]
  unfold Phi liftTspace
  rw [← prod_quad_eq_liftEven u]

lemma Phi_cosPoly_natDegree_lt {n : ℕ} (hn : 2 ≤ n) (u : Fin (n / 2) → ℝ) :
    (C ((2 : ℝ) ^ (n / 2)) * ∏ i : Fin (n / 2), (X - C (u i)) - Dn n).natDegree < n / 2 := by
  set A : ℝ[X] := C ((2 : ℝ) ^ (n / 2)) * ∏ i : Fin (n / 2), (X - C (u i))
  have hprod_monic : (∏ i : Fin (n / 2), (X - C (u i) : ℝ[X])).Monic :=
    Polynomial.monic_prod_of_monic _ _ (fun i _ => monic_X_sub_C _)
  have hA_deg : A.natDegree = n / 2 := by
    dsimp only [A]
    rw [natDegree_C_mul (pow_ne_zero _ two_ne_zero),
        Polynomial.natDegree_prod_of_monic _ _ (fun i _ => monic_X_sub_C _)]
    simp
  have hA_lc : A.leadingCoeff = (2 : ℝ) ^ (n / 2) := by
    dsimp only [A]; rw [leadingCoeff_mul, leadingCoeff_C, hprod_monic.leadingCoeff, mul_one]
  have hD_deg : (Dn n).natDegree = n / 2 := Dn_natDegree hn
  have hD_lc : (Dn n).leadingCoeff = (2 : ℝ) ^ (n / 2) := Dn_leadingCoeff hn
  have hcoeff : (A - Dn n).coeff (n / 2) = 0 := by
    rw [coeff_sub]
    have h1 : A.coeff (n / 2) = (2 : ℝ) ^ (n / 2) := by
      conv_lhs => rw [← hA_deg]
      exact hA_lc
    have h2 : (Dn n).coeff (n / 2) = (2 : ℝ) ^ (n / 2) := by
      conv_lhs => rw [← hD_deg]
      exact hD_lc
    linarith
  have hle : (A - Dn n).natDegree ≤ n / 2 :=
    le_trans (natDegree_sub_le _ _) (max_le (le_of_eq hA_deg) (le_of_eq hD_deg))
  by_cases h0 : A - Dn n = 0
  · rw [h0, natDegree_zero]; omega
  · by_contra hge
    have heq : (A - Dn n).natDegree = n / 2 := by omega
    have hlc : (A - Dn n).coeff (A - Dn n).natDegree ≠ 0 := leadingCoeff_ne_zero.mpr h0
    rw [heq] at hlc
    exact hlc hcoeff

lemma Phi_mem_Tspace {n : ℕ} (hn : 2 ≤ n) (u : Fin (n / 2) → ℝ) : Phi n u ∈ Tspace n := by
  rw [Phi_eq_liftTspace hn u]
  exact liftTspace_mem hn (Phi_cosPoly_natDegree_lt hn u)

lemma cosPoly_Phi {n : ℕ} (hn : 2 ≤ n) (u : Fin (n / 2) → ℝ) :
    cosPoly n (Phi n u) = C ((2 : ℝ) ^ (n / 2)) * ∏ i : Fin (n / 2), (X - C (u i)) - Dn n :=
  cosPoly_unique hn (Phi_mem_Tspace hn u) (Phi_cosPoly_natDegree_lt hn u) (Phi_eq_liftTspace hn u).symm

lemma interlaceFun_Phi_eq {n r : ℕ} (hn : 2 ≤ n) (hr : r ≤ n / 2) (u : Fin (n / 2) → ℝ) :
    interlaceFun n r (Phi n u) =
      1 - ((2 : ℝ) ^ (n / 2) * ∏ i : Fin (n / 2), (cosNode n r - u i)) / (Dn n).eval (cosNode n r) := by
  rw [interlaceFun_eq_neg_div_Dn hn hr (Phi_mem_Tspace hn u), cosPoly_Phi hn u,
      eval_sub, eval_mul, eval_C, eval_prod_X_sub_C]
  have hDn := Dn_eval_cosNode_ne_zero hn hr
  field_simp
  ring

lemma Dn_eval_cosNode_sign {n r : ℕ} (hn : 2 ≤ n) (hr : r ≤ n / 2) :
    0 < (-1 : ℝ) ^ r * (Dn n).eval (cosNode n r) := by
  have h1 := Dn_eval_cosNode_eq hn hr
  have hkap := kappaNR_pos hn hr
  have h2 : kappaNR n r * ((-1 : ℝ) ^ r * (Dn n).eval (cosNode n r)) = 2 := by linarith
  nlinarith

/-- Sign-adjusted product identity on `cubeB n`: for `u ∈ cubeB n` and `r ≤ m`,
`(-1)^r ∏ i, (v_r - u_i) = ∏ i, (if i < m - r then v_r - u_i else u_i - v_r) ≥ 0`. -/
lemma sign_prod_cosNode_sub_cubeB {n r : ℕ} (hr : r ≤ n / 2) (u : Fin (n / 2) → ℝ) :
    (-1 : ℝ) ^ r * ∏ i : Fin (n / 2), (cosNode n r - u i) =
      ∏ i : Fin (n / 2), (if i.1 < n / 2 - r then cosNode n r - u i else u i - cosNode n r) := by
  have hcard : (Finset.univ.filter (fun i : Fin (n / 2) => ¬ i.1 < n / 2 - r)).card = r := by
    have hbij : (Finset.univ.filter (fun i : Fin (n / 2) => ¬ i.1 < n / 2 - r)) =
        (Finset.Ico (n / 2 - r) (n / 2)).attach.image (fun x => ⟨x.1, (Finset.mem_Ico.mp x.2).2⟩) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_attach]
      constructor
      · intro hi
        refine ⟨⟨i.1, Finset.mem_Ico.mpr ⟨by omega, i.2⟩⟩, rfl⟩
      · rintro ⟨⟨k, hk⟩, hki⟩
        have h1 : n / 2 - r ≤ k := (Finset.mem_Ico.mp hk).1
        have h2 : i.1 = k := (congr_arg Fin.val hki).symm
        omega
    rw [hbij, Finset.card_image_of_injective]
    · rw [Finset.card_attach, Nat.card_Ico]; omega
    · intro a b hab; exact Subtype.ext (congr_arg Fin.val hab)
  have hsign : (-1 : ℝ) ^ r =
      ∏ i : Fin (n / 2), (if i.1 < n / 2 - r then (1 : ℝ) else -1) := by
    rw [Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const, hcard]
  rw [hsign, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  split_ifs <;> ring

lemma cubeB_factor_nonneg {n r : ℕ} (hn : 2 ≤ n) (hr : r ≤ n / 2)
    {u : Fin (n / 2) → ℝ} (hu : u ∈ cubeB n) (i : Fin (n / 2)) :
    0 ≤ (if i.1 < n / 2 - r then cosNode n r - u i else u i - cosNode n r) := by
  have hbi := hu i
  split_ifs with hlt
  · have hle : cosNode n (n / 2 - i.1 - 1) ≤ cosNode n r :=
      cosNode_antitone hn (by omega) (by omega)
    linarith
  · have hle : cosNode n r ≤ cosNode n (n / 2 - i.1) :=
      cosNode_antitone hn (by omega) (by omega)
    linarith

lemma cubeB_factor_eq_zero_iff {n r : ℕ} (hn : 2 ≤ n) (hr : r ≤ n / 2)
    {u : Fin (n / 2) → ℝ} (hu : u ∈ cubeB n) (i : Fin (n / 2)) :
    (if i.1 < n / 2 - r then cosNode n r - u i else u i - cosNode n r) = 0 ↔
      (i.1 + r + 1 = n / 2 ∨ i.1 + r = n / 2) ∧ u i = cosNode n r := by
  have hbi := hu i
  split_ifs with hlt
  · constructor
    · intro h0
      have hui : u i = cosNode n r := by linarith
      have hge : cosNode n r ≤ cosNode n (n / 2 - i.1 - 1) := by linarith
      by_cases heq : i.1 + r + 1 = n / 2
      · exact ⟨Or.inl heq, hui⟩
      · exfalso
        have hlt' : cosNode n (n / 2 - i.1 - 1) < cosNode n r :=
          cosNode_strictAnti hn (by omega) (by omega)
        linarith
    · rintro ⟨hidx, hui⟩; linarith
  · constructor
    · intro h0
      have hui : u i = cosNode n r := by linarith
      have hle : cosNode n (n / 2 - i.1) ≤ cosNode n r := by linarith
      by_cases heq : i.1 + r = n / 2
      · exact ⟨Or.inr heq, hui⟩
      · exfalso
        have hlt' : cosNode n r < cosNode n (n / 2 - i.1) :=
          cosNode_strictAnti hn (by omega) (by omega)
        linarith
    · rintro ⟨hidx, hui⟩; linarith

lemma interlaceFun_Phi_le_one {n r : ℕ} (hn : 2 ≤ n) (hr : r ≤ n / 2)
    {u : Fin (n / 2) → ℝ} (hu : u ∈ cubeB n) :
    interlaceFun n r (Phi n u) ≤ 1 := by
  rw [interlaceFun_Phi_eq hn hr u]
  have hDn_pos := Dn_eval_cosNode_sign hn hr
  have hprod_nonneg : 0 ≤ (-1 : ℝ) ^ r * ∏ i : Fin (n / 2), (cosNode n r - u i) := by
    rw [sign_prod_cosNode_sub_cubeB hr u]
    exact Finset.prod_nonneg fun i _ => cubeB_factor_nonneg hn hr hu i
  have hquot : 0 ≤ ((2 : ℝ) ^ (n / 2) * ∏ i : Fin (n / 2), (cosNode n r - u i)) /
      (Dn n).eval (cosNode n r) := by
    have hsign_ne : (-1 : ℝ) ^ r ≠ 0 := pow_ne_zero r (by norm_num)
    have hrewrite :
        ((2 : ℝ) ^ (n / 2) * ∏ i : Fin (n / 2), (cosNode n r - u i)) / (Dn n).eval (cosNode n r) =
          ((2 : ℝ) ^ (n / 2) * ((-1 : ℝ) ^ r * ∏ i : Fin (n / 2), (cosNode n r - u i))) /
            ((-1 : ℝ) ^ r * (Dn n).eval (cosNode n r)) := by
      field_simp
    rw [hrewrite]
    exact div_nonneg (mul_nonneg (by positivity) hprod_nonneg) (le_of_lt hDn_pos)
  linarith

lemma interlaceFun_Phi_eq_one_iff {n r : ℕ} (hn : 2 ≤ n) (hr : r ≤ n / 2)
    {u : Fin (n / 2) → ℝ} (hu : u ∈ cubeB n) :
    interlaceFun n r (Phi n u) = 1 ↔
      ∃ i : Fin (n / 2), (i.1 + r + 1 = n / 2 ∨ i.1 + r = n / 2) ∧ u i = cosNode n r := by
  rw [interlaceFun_Phi_eq hn hr u]
  have hDn_ne := Dn_eval_cosNode_ne_zero hn hr
  have h2_ne : ((2 : ℝ) ^ (n / 2)) ≠ 0 := pow_ne_zero _ two_ne_zero
  have hsign_ne : (-1 : ℝ) ^ r ≠ 0 := pow_ne_zero r (by norm_num)
  constructor
  · intro h1
    have hq0 : ((2 : ℝ) ^ (n / 2) * ∏ i : Fin (n / 2), (cosNode n r - u i)) /
        (Dn n).eval (cosNode n r) = 0 := by linarith
    have hp0 : ∏ i : Fin (n / 2), (cosNode n r - u i) = 0 := by
      have := (div_eq_zero_iff.mp hq0).resolve_right hDn_ne
      exact (mul_eq_zero.mp this).resolve_left h2_ne
    have hsp0 : ∏ i : Fin (n / 2),
        (if i.1 < n / 2 - r then cosNode n r - u i else u i - cosNode n r) = 0 := by
      rw [← sign_prod_cosNode_sub_cubeB hr u, hp0, mul_zero]
    rw [Finset.prod_eq_zero_iff] at hsp0
    rcases hsp0 with ⟨i, _, hi⟩
    exact ⟨i, (cubeB_factor_eq_zero_iff hn hr hu i).mp hi⟩
  · rintro ⟨i, hidx, hui⟩
    have hsp0 : ∏ j : Fin (n / 2),
        (if j.1 < n / 2 - r then cosNode n r - u j else u j - cosNode n r) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) ((cubeB_factor_eq_zero_iff hn hr hu i).mpr ⟨hidx, hui⟩)
    rw [← sign_prod_cosNode_sub_cubeB hr u] at hsp0
    have hp0 : ∏ j : Fin (n / 2), (cosNode n r - u j) = 0 :=
      (mul_eq_zero.mp hsp0).resolve_left hsign_ne
    rw [hp0, mul_zero, zero_div, sub_zero]

lemma Phi_mem_Istar {n : ℕ} (hn : 2 ≤ n) {u : Fin (n / 2) → ℝ} (hu : u ∈ cubeB n) :
    Phi n u ∈ Istar n := by
  refine ⟨Phi_mem_Tspace hn u, ?_⟩
  unfold il
  rw [Finset.sup'_le_iff]
  intro r hr
  exact interlaceFun_Phi_le_one hn (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)) hu

/-- Two monotone tuples `u, w : Fin m → ℝ` giving the same monic polynomial `∏ (X - u_i)` are equal. -/
lemma eq_of_prod_X_sub_C_eq_of_monotone {m : ℕ} {u w : Fin m → ℝ}
    (hu : Monotone u) (hw : Monotone w)
    (heq : (∏ i : Fin m, (X - C (u i) : ℝ[X])) = ∏ i : Fin m, (X - C (w i))) : u = w := by
  have hroots : (Multiset.ofList (List.ofFn u)) = Multiset.ofList (List.ofFn w) := by
    have h1 : (∏ i : Fin m, (X - C (u i) : ℝ[X])).roots = (Finset.univ.val).map u := by
      rw [Polynomial.roots_prod _ _ (Finset.prod_ne_zero_iff.mpr fun i _ => X_sub_C_ne_zero _)]
      simp only [Polynomial.roots_X_sub_C, Multiset.bind_singleton]
    have h2 : (∏ i : Fin m, (X - C (w i) : ℝ[X])).roots = (Finset.univ.val).map w := by
      rw [Polynomial.roots_prod _ _ (Finset.prod_ne_zero_iff.mpr fun i _ => X_sub_C_ne_zero _)]
      simp only [Polynomial.roots_X_sub_C, Multiset.bind_singleton]
    have hfin : (Finset.univ.val : Multiset (Fin m)) = Multiset.ofList (List.finRange m) := rfl
    have hmap : ∀ f : Fin m → ℝ, (Finset.univ.val).map f = Multiset.ofList (List.ofFn f) := by
      intro f
      rw [hfin, Multiset.map_coe, List.ofFn_eq_map]
    rw [← hmap u, ← hmap w, ← h1, ← h2, heq]
  have hperm : (List.ofFn u).Perm (List.ofFn w) := Multiset.coe_eq_coe.mp hroots
  have hsu : (List.ofFn u).Pairwise (· ≤ ·) := by
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    simp only [List.getElem_ofFn]
    exact hu (Fin.mk_le_mk.mpr (le_of_lt hij))
  have hsw : (List.ofFn w).Pairwise (· ≤ ·) := by
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    simp only [List.getElem_ofFn]
    exact hw (Fin.mk_le_mk.mpr (le_of_lt hij))
  have hlist : List.ofFn u = List.ofFn w :=
    List.Perm.eq_of_pairwise (fun _ _ _ _ h1 h2 => le_antisymm h1 h2) hsu hsw hperm
  funext i
  have hget := congr_arg (fun l => l[i.1]?) hlist
  simpa [List.getElem?_ofFn] using hget

lemma cubeB_monotone {n : ℕ} (hn : 2 ≤ n) {u : Fin (n / 2) → ℝ} (hu : u ∈ cubeB n) : Monotone u := by
  intro i j hij
  by_cases heq : i = j
  · subst heq; exact le_rfl
  · have hlt : i.1 < j.1 := lt_of_le_of_ne hij (fun h => heq (Fin.ext h))
    have h1 : u i ≤ cosNode n (n / 2 - i.1 - 1) := (hu i).2
    have h2 : cosNode n (n / 2 - j.1) ≤ u j := (hu j).1
    have h3 : cosNode n (n / 2 - i.1 - 1) ≤ cosNode n (n / 2 - j.1) :=
      cosNode_antitone hn (by omega) (by omega)
    linarith

lemma Phi_injOn_cubeB {n : ℕ} (hn : 2 ≤ n) : Set.InjOn (Phi n) (cubeB n) := by
  intro u hu w hw heq
  have hcos : cosPoly n (Phi n u) = cosPoly n (Phi n w) := congr_arg (cosPoly n) heq
  rw [cosPoly_Phi hn u, cosPoly_Phi hn w] at hcos
  have hmul : C ((2 : ℝ) ^ (n / 2)) * ∏ i : Fin (n / 2), (X - C (u i)) =
      C ((2 : ℝ) ^ (n / 2)) * ∏ i : Fin (n / 2), (X - C (w i)) := by
    linear_combination hcos
  have hprod : (∏ i : Fin (n / 2), (X - C (u i) : ℝ[X])) =
      ∏ i : Fin (n / 2), (X - C (w i)) := by
    have hC0 : (C ((2 : ℝ) ^ (n / 2)) : ℝ[X]) ≠ 0 := by
      rw [ne_eq, C_eq_zero]; exact pow_ne_zero _ two_ne_zero
    exact mul_left_cancel₀ hC0 hmul
  exact eq_of_prod_X_sub_C_eq_of_monotone (cubeB_monotone hn hu) (cubeB_monotone hn hw) hprod

/-- Key IVT interlacing lemma: if `p ∈ T(n)` and `il n p < α`, then `P_α` has strictly interlacing
roots `u i ∈ (v_{m-i}, v_{m-1-i})` for every `i : Fin m`, and
`C α * Dn n + cosPoly n p = C (α * 2^m) * ∏ i, (X - C (u i))`. -/
lemma exists_strict_interlacing_roots_of_gt_il {n : ℕ} (hn : 2 ≤ n)
    {p : ℝ[X]} (hp : p ∈ Tspace n) {α : ℝ} (hα_gt : il n p < α) :
    ∃ u : Fin (n / 2) → ℝ,
      (∀ i : Fin (n / 2), cosNode n (n / 2 - i.1) < u i ∧ u i < cosNode n (n / 2 - i.1 - 1)) ∧
      C α * Dn n + cosPoly n p =
        C (α * (2 : ℝ) ^ (n / 2)) * ∏ i : Fin (n / 2), (X - C (u i)) := by
  have hα_pos : 0 < α := lt_of_le_of_lt (il_nonneg hn hp) hα_gt
  have hα_ne : α ≠ 0 := ne_of_gt hα_pos
  set P : ℝ[X] := C α * Dn n + cosPoly n p
  -- Evaluate P at v_r: (-1)^r * P(v_r) = (-1)^r * (α - I_r(p)) * D_n(v_r) > 0!
  have hsign : ∀ r : ℕ, r ≤ n / 2 → 0 < (-1 : ℝ) ^ r * P.eval (cosNode n r) := by
    intro r hr
    have hI_lt : interlaceFun n r p < α := by
      have hle : interlaceFun n r p ≤ il n p :=
        Finset.le_sup' (fun k => interlaceFun n k p) (Finset.mem_range.mpr (Nat.lt_succ_of_le hr))
      linarith
    have hI_eq := interlaceFun_eq_neg_div_Dn hn hr hp
    have hDn_ne := Dn_eval_cosNode_ne_zero hn hr
    have hP_eval : P.eval (cosNode n r) = (α - interlaceFun n r p) * (Dn n).eval (cosNode n r) := by
      dsimp only [P]
      rw [eval_add, eval_mul, eval_C, hI_eq]
      field_simp
      ring
    rw [hP_eval]
    have hmul : (-1 : ℝ) ^ r * ((α - interlaceFun n r p) * (Dn n).eval (cosNode n r)) =
        (α - interlaceFun n r p) * ((-1 : ℝ) ^ r * (Dn n).eval (cosNode n r)) := by ring
    rw [hmul]
    exact mul_pos (by linarith) (Dn_eval_cosNode_sign hn hr)
  -- By IVT on each open interval (v_{m-i}, v_{m-1-i}), P has a root u i!
  have hexists : ∀ i : Fin (n / 2), ∃ x : ℝ,
      cosNode n (n / 2 - i.1) < x ∧ x < cosNode n (n / 2 - i.1 - 1) ∧ P.eval x = 0 := by
    intro i
    set a := cosNode n (n / 2 - i.1)
    set b := cosNode n (n / 2 - i.1 - 1)
    have hab : a < b := cosNode_strictAnti hn (by omega) (by omega)
    have hcont : ContinuousOn (fun x => P.eval x) (Set.Icc a b) := P.continuous.continuousOn
    have ha := hsign (n / 2 - i.1) (by omega)
    have hb := hsign (n / 2 - i.1 - 1) (by omega)
    have hpow : (-1 : ℝ) ^ (n / 2 - i.1) = - ((-1 : ℝ) ^ (n / 2 - i.1 - 1)) := by
      have hsucc : n / 2 - i.1 = (n / 2 - i.1 - 1) + 1 := by omega
      conv_lhs => rw [hsucc]
      rw [pow_succ]; ring
    rw [hpow] at ha
    -- Either P(a) < 0 < P(b) or P(b) < 0 < P(a)
    by_cases hpos : 0 < (-1 : ℝ) ^ (n / 2 - i.1 - 1)
    · have hPa : P.eval a < 0 := by nlinarith
      have hPb : 0 < P.eval b := by nlinarith
      obtain ⟨x, hx_mem, hx0⟩ := intermediate_value_Ioo (le_of_lt hab) hcont ⟨hPa, hPb⟩
      exact ⟨x, hx_mem.1, hx_mem.2, hx0⟩
    · have hneg : (-1 : ℝ) ^ (n / 2 - i.1 - 1) < 0 := by
        have hne : (-1 : ℝ) ^ (n / 2 - i.1 - 1) ≠ 0 := pow_ne_zero _ (by norm_num)
        push Not at hpos; exact lt_of_le_of_ne hpos hne
      have hPa : 0 < P.eval a := by nlinarith
      have hPb : P.eval b < 0 := by nlinarith
      obtain ⟨x, hx_mem, hx0⟩ := intermediate_value_Ioo' (le_of_lt hab) hcont ⟨hPb, hPa⟩
      exact ⟨x, hx_mem.1, hx_mem.2, hx0⟩
  choose u hu_lo hu_hi hu_root using hexists
  refine ⟨u, fun i => ⟨hu_lo i, hu_hi i⟩, ?_⟩
  -- u is strictly increasing, hence injective, giving m distinct roots of P of degree m!
  have hu_strict : StrictMono u := by
    intro i j hij
    have h1 : u i < cosNode n (n / 2 - i.1 - 1) := hu_hi i
    have h2 : cosNode n (n / 2 - j.1) < u j := hu_lo j
    have h3 : cosNode n (n / 2 - i.1 - 1) ≤ cosNode n (n / 2 - j.1) :=
      cosNode_antitone hn (by omega) (by omega)
    linarith
  have hdvd : (∏ i : Fin (n / 2), (X - C (u i) : ℝ[X])) ∣ P := by
    apply Finset.prod_dvd_of_coprime
    · intro i _ j _ hij
      exact Polynomial.isCoprime_X_sub_C_of_isUnit_sub
        (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr (hu_strict.injective.ne hij)))
    · intro i _
      exact Polynomial.dvd_iff_isRoot.mpr (hu_root i)
  rcases hdvd with ⟨Q, hPQ⟩
  have hP_deg : P.natDegree = n / 2 := cosPoly_pencil_natDegree hn p hα_ne
  have hP_lc : P.leadingCoeff = α * (2 : ℝ) ^ (n / 2) := cosPoly_pencil_leadingCoeff hn p hα_ne
  have hprod_monic : (∏ i : Fin (n / 2), (X - C (u i) : ℝ[X])).Monic :=
    Polynomial.monic_prod_of_monic _ _ (fun i _ => monic_X_sub_C _)
  have hprod_deg : (∏ i : Fin (n / 2), (X - C (u i) : ℝ[X])).natDegree = n / 2 := by
    rw [Polynomial.natDegree_prod_of_monic _ _ (fun i _ => monic_X_sub_C _)]
    simp
  have hQ0 : Q ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hPQ
    have hlc : P.leadingCoeff = 0 := by rw [hPQ, leadingCoeff_zero]
    rw [hP_lc] at hlc
    exact mul_ne_zero hα_ne (pow_ne_zero _ two_ne_zero) hlc
  have hQ_deg : Q.natDegree = 0 := by
    have h1 := congr_arg Polynomial.natDegree hPQ
    rw [hP_deg, Polynomial.natDegree_mul hprod_monic.ne_zero hQ0, hprod_deg] at h1
    omega
  have hQ_eq : Q = C (α * (2 : ℝ) ^ (n / 2)) := by
    have hlc := congr_arg Polynomial.leadingCoeff hPQ
    rw [hP_lc, leadingCoeff_mul, hprod_monic.leadingCoeff, one_mul,
        Polynomial.leadingCoeff, hQ_deg] at hlc
    rw [Polynomial.eq_C_of_natDegree_eq_zero hQ_deg, ← hlc]
  rw [hPQ, hQ_eq, mul_comm]

/-- Surjectivity of `Phi` onto `Istar n` via `exists_strict_interlacing_roots_of_gt_il` + compactness. -/
lemma Phi_surj_Istar {n : ℕ} (hn : 2 ≤ n) : ∀ p ∈ Istar n, ∃ u ∈ cubeB n, Phi n u = p := by
  intro p ⟨hp, hil⟩
  -- For each k : ℕ, scale by s_k = 1 - 1/(k+2) ∈ (0, 1) so il(s_k * p) < 1
  let s : ℕ → ℝ := fun k => 1 - 1 / ((k : ℝ) + 2)
  have hs_pos : ∀ k, 0 < s k := by
    intro k; dsimp only [s]
    have : 1 / ((k : ℝ) + 2) < 1 := by rw [div_lt_one (by positivity)]; linarith
    linarith
  have hs_lt : ∀ k, s k < 1 := by
    intro k; dsimp only [s]
    have : (0 : ℝ) < 1 / ((k : ℝ) + 2) := by positivity
    linarith
  have hs_lim : Tendsto s atTop (𝓝 1) := by
    dsimp only [s]
    have h0 : Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa using tendsto_const_nhds.sub h0
  have hchoice : ∀ k, ∃ u : Fin (n / 2) → ℝ, u ∈ cubeB n ∧ Phi n u = C (s k) * p := by
    intro k
    have hsp_mem : C (s k) * p ∈ Tspace n := Tspace_C_mul (s k) hp
    have hsp_il : il n (C (s k) * p) < 1 := by
      rw [il_C_mul_pos n (hs_pos k) p]
      have h0 : 0 ≤ il n p := il_nonneg hn hp
      nlinarith [hs_pos k, hs_lt k, hil]
    obtain ⟨u, hu_open, hfac⟩ := exists_strict_interlacing_roots_of_gt_il hn hsp_mem hsp_il
    refine ⟨u, fun i => ⟨le_of_lt (hu_open i).1, le_of_lt (hu_open i).2⟩, ?_⟩
    rw [Phi_eq_liftTspace hn u]
    have hcos_eq : C ((2 : ℝ) ^ (n / 2)) * ∏ i : Fin (n / 2), (X - C (u i)) - Dn n =
        cosPoly n (C (s k) * p) := by
      simp only [map_one, one_mul] at hfac
      linear_combination -hfac
    rw [hcos_eq, liftTspace_cosPoly hn hsp_mem]
  choose useq hu_mem hPhi_eq using hchoice
  have hcube_compact : IsCompact (cubeB n) := by
    have heq : cubeB n = Set.pi Set.univ (fun i : Fin (n / 2) =>
        Set.Icc (cosNode n (n / 2 - i.1)) (cosNode n (n / 2 - i.1 - 1))) := by
      ext u; simp only [cubeB, Set.mem_pi, Set.mem_univ, forall_true_left, Set.mem_Icc, Set.mem_ofPred_eq]
    rw [heq]
    exact isCompact_univ_pi fun _ => isCompact_Icc
  obtain ⟨u, hu, φ, hφ_mono, hφ_lim⟩ := hcube_compact.tendsto_subseq hu_mem
  refine ⟨u, hu, ?_⟩
  ext j
  have hcont_Phi : Continuous (fun w : Fin (n / 2) → ℝ => (Phi n w).coeff j) := by
    have hrew : (fun w : Fin (n / 2) → ℝ => (Phi n w).coeff j) =
        (fun w => ((X + 1 : ℝ[X]) ^ (n % 2) *
            ∏ i : Fin (n / 2), (X ^ 2 - C (2 * w i) * X + 1)).coeff j - (X ^ n + 1 : ℝ[X]).coeff j) := by
      funext w; unfold Phi; exact coeff_sub _ _ _
    rw [hrew]
    have h1 : Continuous (fun w : Fin (n / 2) → ℝ =>
        ((X + 1 : ℝ[X]) ^ (n % 2) * ∏ i : Fin (n / 2), (X ^ 2 - C (2 * w i) * X + 1)).coeff j) := by
      simp_rw [coeff_mul]
      exact continuous_finsetSum _ fun ab _ =>
        continuous_const.mul (continuous_prod_quad_coeff ab.2)
    exact h1.sub continuous_const
  have hlim1 : Tendsto (fun k => (Phi n (useq (φ k))).coeff j) atTop (𝓝 ((Phi n u).coeff j)) :=
    (hcont_Phi.tendsto u).comp hφ_lim
  have hlim2 : Tendsto (fun k => (Phi n (useq (φ k))).coeff j) atTop (𝓝 (p.coeff j)) := by
    simp_rw [hPhi_eq, coeff_C_mul]
    simpa using (hs_lim.comp hφ_mono.tendsto_atTop).mul (tendsto_const_nhds (x := p.coeff j))
  exact tendsto_nhds_unique hlim1 hlim2

lemma continuous_toCoeffs_Phi (n : ℕ) : Continuous (fun u : Fin (n / 2) → ℝ => toCoeffs n (Phi n u)) := by
  rw [continuous_pi_iff]
  intro i
  unfold toCoeffs
  have hcont_Phi : Continuous (fun w : Fin (n / 2) → ℝ => (Phi n w).coeff (i.1 + 1)) := by
    have hrew : (fun w : Fin (n / 2) → ℝ => (Phi n w).coeff (i.1 + 1)) =
        (fun w => ((X + 1 : ℝ[X]) ^ (n % 2) *
            ∏ k : Fin (n / 2), (X ^ 2 - C (2 * w k) * X + 1)).coeff (i.1 + 1) -
            (X ^ n + 1 : ℝ[X]).coeff (i.1 + 1)) := by
      funext w; unfold Phi; exact coeff_sub _ _ _
    rw [hrew]
    have h1 : Continuous (fun w : Fin (n / 2) → ℝ =>
        ((X + 1 : ℝ[X]) ^ (n % 2) *
          ∏ k : Fin (n / 2), (X ^ 2 - C (2 * w k) * X + 1)).coeff (i.1 + 1)) := by
      simp_rw [coeff_mul]
      exact continuous_finsetSum _ fun ab _ =>
        continuous_const.mul (continuous_prod_quad_coeff ab.2)
    exact h1.sub continuous_const
  split_ifs
  · exact hcont_Phi.div_const 2
  · exact hcont_Phi

lemma frontier_cubeB_eq {n : ℕ} (_hn : 2 ≤ n) :
    frontier (cubeB n) =
      {u | u ∈ cubeB n ∧ ∃ i : Fin (n / 2),
        u i = cosNode n (n / 2 - i.1) ∨ u i = cosNode n (n / 2 - i.1 - 1)} := by
  have hcube_eq : cubeB n = Set.pi Set.univ (fun i : Fin (n / 2) =>
      Set.Icc (cosNode n (n / 2 - i.1)) (cosNode n (n / 2 - i.1 - 1))) := by
    ext u; simp only [cubeB, Set.mem_pi, Set.mem_univ, forall_true_left, Set.mem_Icc, Set.mem_ofPred_eq]
  have hclosed : IsClosed (cubeB n) := by
    rw [hcube_eq]; exact isClosed_set_pi fun _ _ => isClosed_Icc
  have hint : interior (cubeB n) =
      {u | ∀ i : Fin (n / 2), cosNode n (n / 2 - i.1) < u i ∧ u i < cosNode n (n / 2 - i.1 - 1)} := by
    rw [hcube_eq, interior_pi_set Set.finite_univ]
    ext u
    simp only [Set.mem_pi, Set.mem_univ, forall_true_left, interior_Icc, Set.mem_Ioo,
      Set.mem_ofPred_eq]
  rw [frontier, hclosed.closure_eq, hint]
  ext u
  simp only [Set.mem_sdiff, Set.mem_ofPred_eq, not_forall, not_and_or, not_lt]
  constructor
  · rintro ⟨hu, ⟨i, hi⟩⟩
    refine ⟨hu, i, ?_⟩
    rcases hi with hlo | hhi
    · exact Or.inl (le_antisymm hlo (hu i).1)
    · exact Or.inr (le_antisymm (hu i).2 hhi)
  · rintro ⟨hu, ⟨i, hi⟩⟩
    refine ⟨hu, i, ?_⟩
    rcases hi with hlo | hhi
    · exact Or.inl (le_of_eq hlo)
    · exact Or.inr (le_of_eq hhi.symm)

/-- Theorem II.1: `Φ` maps `B_m` into `T(n)` and homeomorphically onto `Î*`, taking `∂B_m`
onto `∂Î* = {il = 1}`; for `u ∈ B_m`, `I_0(Φ(u)) = 1` iff `u_m = 1`, `I_m(Φ(u)) = 1` iff
`u_1 = v_m`, and for `1 ≤ r ≤ m - 1`, `I_r(Φ(u)) = 1` iff `u_{m-r} = v_r` or
`u_{m-r+1} = v_r`. -/
theorem thm_II_1 (n : ℕ) (hn : 2 ≤ n) :
    (∀ u ∈ cubeB n, Phi n u ∈ Tspace n) ∧
      (∃ e : cubeB n ≃ₜ (ofCoeffs n ⁻¹' Istar n), ∀ u : cubeB n, ofCoeffs n (e u) = Phi n u) ∧
      Phi n '' frontier (cubeB n) = IstarBdry n ∧
      IstarBdry n = {p | p ∈ Tspace n ∧ il n p = 1} ∧
      ∀ u ∈ cubeB n,
        (interlaceFun n 0 (Phi n u) = 1 ↔ ∃ i : Fin (n / 2), i.1 + 1 = n / 2 ∧ u i = 1) ∧
        (interlaceFun n (n / 2) (Phi n u) = 1 ↔
          ∃ i : Fin (n / 2), i.1 = 0 ∧ u i = cosNode n (n / 2)) ∧
        ∀ r : ℕ, 1 ≤ r → r < n / 2 → (interlaceFun n r (Phi n u) = 1 ↔
          ∃ i : Fin (n / 2), (i.1 + r + 1 = n / 2 ∨ i.1 + r = n / 2) ∧ u i = cosNode n r) := by
  have hface : ∀ u ∈ cubeB n,
      (interlaceFun n 0 (Phi n u) = 1 ↔ ∃ i : Fin (n / 2), i.1 + 1 = n / 2 ∧ u i = 1) ∧
      (interlaceFun n (n / 2) (Phi n u) = 1 ↔
        ∃ i : Fin (n / 2), i.1 = 0 ∧ u i = cosNode n (n / 2)) ∧
      ∀ r : ℕ, 1 ≤ r → r < n / 2 → (interlaceFun n r (Phi n u) = 1 ↔
        ∃ i : Fin (n / 2), (i.1 + r + 1 = n / 2 ∨ i.1 + r = n / 2) ∧ u i = cosNode n r) := by
    intro u hu
    refine ⟨?_, ?_, ?_⟩
    · rw [interlaceFun_Phi_eq_one_iff hn (Nat.zero_le _) hu, cosNode_zero]
      constructor
      · rintro ⟨i, hidx, hui⟩
        rcases hidx with h1 | h2
        · exact ⟨i, by omega, hui⟩
        · exfalso; have := i.2; omega
      · rintro ⟨i, hidx, hui⟩
        exact ⟨i, Or.inl (by omega), hui⟩
    · rw [interlaceFun_Phi_eq_one_iff hn le_rfl hu]
      constructor
      · rintro ⟨i, hidx, hui⟩
        rcases hidx with h1 | h2
        · exfalso; omega
        · exact ⟨i, by omega, hui⟩
      · rintro ⟨i, hidx, hui⟩
        exact ⟨i, Or.inr (by omega), hui⟩
    · intro r hr1 hr2
      exact interlaceFun_Phi_eq_one_iff hn (le_of_lt hr2) hu
  have hbdry_eq : IstarBdry n = {p | p ∈ Tspace n ∧ il n p = 1} := IstarBdry_eq hn
  refine ⟨fun u _ => Phi_mem_Tspace hn u, ?_, ?_, hbdry_eq, hface⟩
  · -- Construct homeomorphism e : cubeB n ≃ₜ (ofCoeffs n ⁻¹' Istar n)
    let f : cubeB n → (ofCoeffs n ⁻¹' Istar n) := fun u =>
      ⟨toCoeffs n (Phi n u.1), by
        show ofCoeffs n (toCoeffs n (Phi n u.1)) ∈ Istar n
        rw [ofCoeffs_toCoeffs (Phi_mem_Tspace hn u.1)]
        exact Phi_mem_Istar hn u.2⟩
    have hf_cont : Continuous f :=
      Continuous.subtype_mk ((continuous_toCoeffs_Phi n).comp continuous_subtype_val) _
    have hf_bij : Function.Bijective f := by
      constructor
      · intro a b hab
        have hval : toCoeffs n (Phi n a.1) = toCoeffs n (Phi n b.1) := congr_arg Subtype.val hab
        have hPhi : Phi n a.1 = Phi n b.1 := by
          rw [← ofCoeffs_toCoeffs (Phi_mem_Tspace hn a.1), hval,
              ofCoeffs_toCoeffs (Phi_mem_Tspace hn b.1)]
        exact Subtype.ext (Phi_injOn_cubeB hn a.2 b.2 hPhi)
      · rintro ⟨c, hc⟩
        obtain ⟨u, hu, hPhi⟩ := Phi_surj_Istar hn (ofCoeffs n c) hc
        refine ⟨⟨u, hu⟩, Subtype.ext ?_⟩
        show toCoeffs n (Phi n u) = c
        rw [hPhi, toCoeffs_ofCoeffs n c]
    have hcube_compact : CompactSpace (cubeB n) := by
      rw [← isCompact_iff_compactSpace]
      have heq : cubeB n = Set.pi Set.univ (fun i : Fin (n / 2) =>
          Set.Icc (cosNode n (n / 2 - i.1)) (cosNode n (n / 2 - i.1 - 1))) := by
        ext u; simp only [cubeB, Set.mem_pi, Set.mem_univ, forall_true_left, Set.mem_Icc, Set.mem_ofPred_eq]
      rw [heq]; exact isCompact_univ_pi fun _ => isCompact_Icc
    let e := hf_cont.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hf_bij)
    refine ⟨e, fun u => ?_⟩
    show ofCoeffs n (toCoeffs n (Phi n u.1)) = Phi n u.1
    exact ofCoeffs_toCoeffs (Phi_mem_Tspace hn u.1)
  · -- Phi '' frontier (cubeB n) = IstarBdry n
    rw [hbdry_eq, frontier_cubeB_eq hn]
    ext p
    simp only [Set.mem_image, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨u, ⟨hu, i, hi⟩, rfl⟩
      refine ⟨Phi_mem_Tspace hn u, le_antisymm (Phi_mem_Istar hn hu).2 ?_⟩
      rcases hi with hlo | hhi
      · have hr : n / 2 - i.1 ≤ n / 2 := Nat.sub_le _ _
        have hI1 : interlaceFun n (n / 2 - i.1) (Phi n u) = 1 :=
          (interlaceFun_Phi_eq_one_iff hn hr hu).mpr ⟨i, Or.inr (by omega), hlo⟩
        rw [← hI1]
        exact Finset.le_sup' (fun k => interlaceFun n k (Phi n u))
          (Finset.mem_range.mpr (Nat.lt_succ_of_le hr))
      · have hr : n / 2 - i.1 - 1 ≤ n / 2 := by omega
        have hI1 : interlaceFun n (n / 2 - i.1 - 1) (Phi n u) = 1 :=
          (interlaceFun_Phi_eq_one_iff hn hr hu).mpr ⟨i, Or.inl (by omega), hhi⟩
        rw [← hI1]
        exact Finset.le_sup' (fun k => interlaceFun n k (Phi n u))
          (Finset.mem_range.mpr (Nat.lt_succ_of_le hr))
    · rintro ⟨hp, hil⟩
      obtain ⟨u, hu, rfl⟩ := Phi_surj_Istar hn p ⟨hp, le_of_eq hil⟩
      obtain ⟨r, hr_mem, hr_eq⟩ := Finset.exists_mem_eq_sup'
        (s := Finset.range (n / 2 + 1)) Finset.nonempty_range_add_one
        (fun k => interlaceFun n k (Phi n u))
      have hr : r ≤ n / 2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr_mem)
      have hIr1 : interlaceFun n r (Phi n u) = 1 := by
        change il n (Phi n u) = interlaceFun n r (Phi n u) at hr_eq
        linarith
      obtain ⟨i, hidx, hui⟩ := (interlaceFun_Phi_eq_one_iff hn hr hu).mp hIr1
      refine ⟨u, ⟨hu, i, ?_⟩, rfl⟩
      rcases hidx with h1 | h2
      · right; rw [hui]; congr 1; omega
      · left; rw [hui]; congr 1; omega

/-! ## Section 5: Corollary II.2.2 (`cn ≤ il`), Positivity (`0 < cn`), `def_cn_il_be`, and
`def_il_interlace_formula` (M–R Theorem 4.2) -/

/-- Corollary II.2.2: for `p ∈ T(n)` and `α ≥ il(p)` with `α > 0`, `pencil n p α` is circle-rooted. -/
lemma circleRooted_of_il_le {n : ℕ} (hn : 2 ≤ n) {p : ℝ[X]} (hp : p ∈ Tspace n)
    {α : ℝ} (hα_pos : 0 < α) (hα : il n p ≤ α) : CircleRooted (pencil n p α) := by
  by_cases hgt : il n p < α
  · obtain ⟨u, hu, hfac⟩ := exists_strict_interlacing_roots_of_gt_il hn hp hgt
    exact circleRooted_of_cosPoly_factor hn hp (ne_of_gt hα_pos)
      (fun i => by
        have h1 : -1 ≤ cosNode n (n / 2 - i.1) := Real.neg_one_le_cos _
        have h2 : cosNode n (n / 2 - i.1 - 1) ≤ 1 := Real.cos_le_one _
        exact ⟨by linarith [(hu i).1], by linarith [(hu i).2]⟩)
      hfac
  · -- α = il n p > 0: approximate from above by α + 1/(k+1)
    let αseq : ℕ → ℝ := fun k => α + 1 / ((k : ℝ) + 1)
    have hlim : Tendsto αseq atTop (𝓝 α) := by
      dsimp only [αseq]
      have h0 : Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa using tendsto_const_nhds.add h0
    apply circleRooted_pencil_of_tendsto hn hp (ne_of_gt hα_pos)
      (fun k => ne_of_gt (by dsimp only [αseq]; positivity)) hlim
    intro k
    have hgt_k : il n p < αseq k := by
      dsimp only [αseq]
      have : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
      linarith
    obtain ⟨u, hu, hfac⟩ := exists_strict_interlacing_roots_of_gt_il hn hp hgt_k
    exact circleRooted_of_cosPoly_factor hn hp (ne_of_gt (by dsimp only [αseq]; positivity))
      (fun i => by
        have h1 : -1 ≤ cosNode n (n / 2 - i.1) := Real.neg_one_le_cos _
        have h2 : cosNode n (n / 2 - i.1 - 1) ≤ 1 := Real.cos_le_one _
        exact ⟨by linarith [(hu i).1], by linarith [(hu i).2]⟩)
      hfac

lemma cn_le_il {n : ℕ} (hn : 2 ≤ n) {p : ℝ[X]} (hp : p ∈ Tspace n) (hp0 : p ≠ 0) :
    cn n p ≤ il n p := by
  have hil_pos : 0 < il n p := il_pos_of_ne_zero hn hp hp0
  unfold cn
  apply csInf_le
  · refine ⟨0, fun β hβ => le_of_lt hβ.1⟩
  · exact ⟨hil_pos, fun α hα => circleRooted_of_il_le hn hp (lt_of_lt_of_le hil_pos hα) hα⟩

/-- Uniform positive lower bound on every `α > 0` for which `pencil n p α` is circle-rooted. -/
lemma pos_lower_bound_of_circleRooted {n : ℕ} (hn : 2 ≤ n) {p : ℝ[X]} (hp : p ∈ Tspace n)
    (hp0 : p ≠ 0) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ α : ℝ, 0 < α → CircleRooted (pencil n p α) → δ ≤ α := by
  have hil_pos : 0 < il n p := il_pos_of_ne_zero hn hp hp0
  obtain ⟨r, hr_mem, hr_eq⟩ := Finset.exists_mem_eq_sup'
    (s := Finset.range (n / 2 + 1)) Finset.nonempty_range_add_one
    (fun k => interlaceFun n k p)
  have hr : r ≤ n / 2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr_mem)
  have hIr : interlaceFun n r p = il n p := hr_eq.symm
  set v : ℝ := cosNode n r
  have hv_mem : -1 ≤ v ∧ v ≤ 1 := ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩
  have hDn_ne : (Dn n).eval v ≠ 0 := Dn_eval_cosNode_ne_zero hn hr
  have hQ_eval : (cosPoly n p).eval v = - il n p * (Dn n).eval v := by
    have h1 := interlaceFun_eq_neg_div_Dn hn hr hp
    rw [hIr] at h1
    have h2 := (eq_div_iff hDn_ne).mp h1
    linarith
  have hQ_abs : |(cosPoly n p).eval v| = il n p * |(Dn n).eval v| := by
    rw [hQ_eval, abs_mul, abs_neg, abs_of_pos hil_pos]
  set M : ℝ := (4 : ℝ) ^ (n / 2) + |(Dn n).eval v|
  have hM_pos : 0 < M := by positivity
  refine ⟨|(cosPoly n p).eval v| / M, ?_, ?_⟩
  · apply div_pos _ hM_pos
    rw [hQ_abs]
    exact mul_pos hil_pos (abs_pos.mpr hDn_ne)
  · intro α hα_pos hcr
    obtain ⟨u, hu, hfac⟩ := (circleRooted_pencil_iff hn hp (ne_of_gt hα_pos)).mp hcr
    have hprod_le : |∏ i : Fin (n / 2), (v - u i)| ≤ (2 : ℝ) ^ (n / 2) := by
      rw [Finset.abs_prod]
      have hle_prod : ∀ s : Finset (Fin (n / 2)), ∏ i ∈ s, |v - u i| ≤ ∏ _i ∈ s, (2 : ℝ) := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          rw [Finset.prod_insert ha, Finset.prod_insert ha]
          refine mul_le_mul ?_ ih (Finset.prod_nonneg fun _ _ => abs_nonneg _) (by norm_num)
          rw [abs_le]
          constructor <;> linarith [hv_mem.1, hv_mem.2, (hu a).1, (hu a).2]
      calc ∏ i : Fin (n / 2), |v - u i|
          ≤ ∏ _i : Fin (n / 2), (2 : ℝ) := hle_prod Finset.univ
        _ = (2 : ℝ) ^ (n / 2) := by simp
    have heval := congr_arg (fun q : ℝ[X] => q.eval v) hfac
    simp only [eval_add, eval_mul, eval_C, eval_prod_X_sub_C] at heval
    have h1 : |α * (Dn n).eval v + (cosPoly n p).eval v| ≤ α * (4 : ℝ) ^ (n / 2) := by
      rw [heval, abs_mul, abs_of_pos (mul_pos hα_pos (by positivity))]
      have h4 : (4 : ℝ) ^ (n / 2) = (2 : ℝ) ^ (n / 2) * (2 : ℝ) ^ (n / 2) := by
        rw [← mul_pow]; norm_num
      rw [h4, ← mul_assoc]
      exact mul_le_mul_of_nonneg_left hprod_le (by positivity)
    have htri : |(cosPoly n p).eval v| - |α * (Dn n).eval v| ≤
        |α * (Dn n).eval v + (cosPoly n p).eval v| := by
      have h := abs_add_le (α * (Dn n).eval v + (cosPoly n p).eval v) (-(α * (Dn n).eval v))
      simp only [add_neg_cancel_comm, abs_neg] at h
      linarith
    rw [abs_mul, abs_of_pos hα_pos] at htri
    rw [div_le_iff₀ hM_pos]
    dsimp only [M]
    nlinarith

lemma cn_pos_of_ne_zero {n : ℕ} (hn : 2 ≤ n) {p : ℝ[X]} (hp : p ∈ Tspace n) (hp0 : p ≠ 0) :
    0 < cn n p := by
  obtain ⟨δ, hδ_pos, hδ⟩ := pos_lower_bound_of_circleRooted hn hp hp0
  have hne : {β : ℝ | 0 < β ∧ ∀ α : ℝ, β ≤ α → CircleRooted (pencil n p α)}.Nonempty :=
    ⟨il n p, il_pos_of_ne_zero hn hp hp0, fun α hα =>
      circleRooted_of_il_le hn hp (lt_of_lt_of_le (il_pos_of_ne_zero hn hp hp0) hα) hα⟩
  have hle : δ ≤ cn n p := by
    unfold cn
    apply le_csInf hne
    intro β hβ
    exact hδ β hβ.1 (hβ.2 β le_rfl)
  linarith

lemma circleRooted_C_mul_iff {c : ℝ} (hc : c ≠ 0) (f : ℝ[X]) :
    CircleRooted (C c * f) ↔ CircleRooted f := by
  have hcc : (algebraMap ℝ ℂ) c ≠ 0 := fun h => hc (Complex.ofReal_eq_zero.mp h)
  constructor
  · intro h z hz
    apply h z
    rw [map_mul, hz, mul_zero]
  · intro h z hz
    rw [map_mul, aeval_C] at hz
    exact h z ((mul_eq_zero.mp hz).resolve_left hcc)

lemma pencil_C_mul (n : ℕ) (p : ℝ[X]) (c α : ℝ) :
    pencil n (C c * p) (c * α) = C c * pencil n p α := by
  unfold pencil
  rw [map_mul]
  ring

lemma cn_C_mul {n : ℕ} {p : ℝ[X]} {c : ℝ} (hc : 0 < c) :
    cn n (C c * p) = c * cn n p := by
  unfold cn
  set S : Set ℝ := {β : ℝ | 0 < β ∧ ∀ α : ℝ, β ≤ α → CircleRooted (pencil n p α)}
  set Sc : Set ℝ := {β : ℝ | 0 < β ∧ ∀ α : ℝ, β ≤ α → CircleRooted (pencil n (C c * p) α)}
  have hSc : Sc = c • S := by
    ext γ
    simp only [Sc, S, Set.mem_smul_set, smul_eq_mul, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hγ, hcr⟩
      refine ⟨γ / c, ⟨div_pos hγ hc, fun α hα => ?_⟩, mul_div_cancel₀ γ (ne_of_gt hc)⟩
      have h1 : γ ≤ c * α := (div_le_iff₀' hc).mp hα
      have h2 := hcr (c * α) h1
      rwa [pencil_C_mul, circleRooted_C_mul_iff (ne_of_gt hc)] at h2
    · rintro ⟨β, ⟨hβ, hcr⟩, rfl⟩
      refine ⟨mul_pos hc hβ, fun α hα => ?_⟩
      have h1 : β ≤ α / c := (le_div_iff₀' hc).mpr hα
      have h2 : pencil n (C c * p) α = C c * pencil n p (α / c) := by
        rw [← pencil_C_mul, mul_div_cancel₀ α (ne_of_gt hc)]
      rw [h2, circleRooted_C_mul_iff (ne_of_gt hc)]
      exact hcr (α / c) h1
  rw [hSc, Real.sInf_smul_of_nonneg (le_of_lt hc), smul_eq_mul]

lemma be_C_mul {n : ℕ} {p : ℝ[X]} {c : ℝ} (hc : 0 < c) :
    be n (C c * p) = be n p := by
  unfold be
  rw [il_C_mul_pos n hc p, cn_C_mul hc, mul_div_mul_left _ _ (ne_of_gt hc)]

lemma cn_zero {n : ℕ} (hn : 2 ≤ n) : cn n 0 = 0 := by
  unfold cn
  have hset : {β : ℝ | 0 < β ∧ ∀ α : ℝ, β ≤ α → CircleRooted (pencil n 0 α)} = Set.Ioi (0 : ℝ) := by
    ext β
    simp only [Set.mem_ofPred_eq, Set.mem_Ioi]
    constructor
    · exact fun h => h.1
    · intro hβ
      refine ⟨hβ, fun α hα => ?_⟩
      have hα_pos : 0 < α := lt_of_lt_of_le hβ hα
      unfold pencil
      rw [add_zero, X_pow_add_one_eq_prod hn]
      exact circleRooted_of_prod_quad (ne_of_gt hα_pos)
        (fun i => ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩)
  rw [hset, csInf_Ioi]

lemma circleRooted_pencil_of_ge_cn {n : ℕ} (hn : 2 ≤ n) {p : ℝ[X]} (hp : p ∈ Tspace n)
    (hp0 : p ≠ 0) {α : ℝ} (hα : cn n p ≤ α) : CircleRooted (pencil n p α) := by
  have hcn_pos : 0 < cn n p := cn_pos_of_ne_zero hn hp hp0
  have hα_pos : 0 < α := lt_of_lt_of_le hcn_pos hα
  have hne : {β : ℝ | 0 < β ∧ ∀ γ : ℝ, β ≤ γ → CircleRooted (pencil n p γ)}.Nonempty :=
    ⟨il n p, il_pos_of_ne_zero hn hp hp0, fun γ hγ =>
      circleRooted_of_il_le hn hp (lt_of_lt_of_le (il_pos_of_ne_zero hn hp hp0) hγ) hγ⟩
  by_cases hgt : cn n p < α
  · obtain ⟨β, hβ, hβα⟩ := exists_lt_of_csInf_lt hne hgt
    exact hβ.2 α (le_of_lt hβα)
  · -- α = cn n p: approximate from above by α + 1/(k+1)
    let αseq : ℕ → ℝ := fun k => α + 1 / ((k : ℝ) + 1)
    have hlim : Tendsto αseq atTop (𝓝 α) := by
      dsimp only [αseq]
      have h0 : Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa using tendsto_const_nhds.add h0
    apply circleRooted_pencil_of_tendsto hn hp (ne_of_gt hα_pos)
      (fun k => ne_of_gt (by dsimp only [αseq]; positivity)) hlim
    intro k
    have hgt_k : cn n p < αseq k := by
      dsimp only [αseq]
      have : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
      linarith
    obtain ⟨β, hβ, hβα⟩ := exists_lt_of_csInf_lt hne hgt_k
    exact hβ.2 (αseq k) (le_of_lt hβα)

/-- Definition 8: `cn(0) = 0 = il(0)`, `0 < cn(p) ≤ il(p)` and `be(p) ≥ 0` for `p ≠ 0`, and
`E(n)` is a cone containing `0`. -/
theorem def_cn_il_be (n : ℕ) (hn : 2 ≤ n) :
    cn n 0 = 0 ∧ il n 0 = 0 ∧
      (∀ p ∈ Tspace n, p ≠ 0 → 0 < cn n p ∧ cn n p ≤ il n p ∧ 0 ≤ be n p) ∧
      (0 : ℝ[X]) ∈ exactSet n ∧ ∀ p ∈ exactSet n, ∀ c : ℝ, 0 < c → C c * p ∈ exactSet n := by
  refine ⟨cn_zero hn, il_zero n, ?_, ?_, ?_⟩
  · intro p hp hp0
    have hpos := cn_pos_of_ne_zero hn hp hp0
    have hle := cn_le_il hn hp hp0
    refine ⟨hpos, hle, ?_⟩
    unfold be
    have h1 : 1 ≤ il n p / cn n p := (one_le_div hpos).mpr hle
    linarith
  · exact ⟨zero_mem_Tspace_core n, by rw [cn_zero hn, il_zero n]⟩
  · intro p ⟨hp, heq⟩ c hc
    refine ⟨Tspace_C_mul c hp, ?_⟩
    rw [cn_C_mul hc, il_C_mul_pos n hc p, heq]

/-! ### M–R Theorem 4.2 (`def_il_interlace_formula`) -/

lemma sector_disjoint {n r₁ r₂ : ℕ} (hr₁ : r₁ < n) (hr₂ : r₂ < n) (hne : r₁ ≠ r₂) :
    Disjoint (sector n r₁) (sector n r₂) := by
  rw [Set.disjoint_left]
  rintro z ⟨t₁, ht₁, φ₁, hφ₁, rfl⟩ ⟨t₂, ht₂, φ₂, hφ₂, heq⟩
  have hnorm : t₁ = t₂ := by
    have h1 := congr_arg norm heq
    simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt ht₁),
      Real.norm_of_nonneg (le_of_lt ht₂), Complex.norm_exp_ofReal_mul_I, mul_one] at h1
    exact h1
  subst hnorm
  have ht1c : (t₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt ht₁)
  have hexp : Complex.exp ((φ₁ : ℂ) * Complex.I) = Complex.exp ((φ₂ : ℂ) * Complex.I) :=
    mul_left_cancel₀ ht1c heq
  rw [Complex.exp_eq_exp_iff_exists_int] at hexp
  rcases hexp with ⟨k, hk⟩
  have hreal : φ₁ = φ₂ + (k : ℝ) * (2 * π) := by
    have h1 : (φ₁ : ℂ) * Complex.I = ((φ₂ + (k : ℝ) * (2 * π) : ℝ) : ℂ) * Complex.I := by
      rw [hk]; push_cast; ring
    have h2 : (φ₁ : ℂ) = ((φ₂ + (k : ℝ) * (2 * π) : ℝ) : ℂ) :=
      mul_right_cancel₀ Complex.I_ne_zero h1
    exact Complex.ofReal_injective h2
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hφ₁_pos : 0 < φ₁ := lt_of_le_of_lt (by positivity) hφ₁.1
  have hφ₂_pos : 0 < φ₂ := lt_of_le_of_lt (by positivity) hφ₂.1
  have hφ₁_lt : φ₁ < 2 * π := by
    have hle : (2 * π * ((r₁ : ℝ) + 1)) / n ≤ 2 * π := by
      rw [div_le_iff₀ hn_pos]
      have : (r₁ : ℝ) + 1 ≤ n := by exact_mod_cast hr₁
      nlinarith [Real.pi_pos]
    linarith [hφ₁.2]
  have hφ₂_lt : φ₂ < 2 * π := by
    have hle : (2 * π * ((r₂ : ℝ) + 1)) / n ≤ 2 * π := by
      rw [div_le_iff₀ hn_pos]
      have : (r₂ : ℝ) + 1 ≤ n := by exact_mod_cast hr₂
      nlinarith [Real.pi_pos]
    linarith [hφ₂.2]
  have hk0 : k = 0 := by
    by_contra hk_ne
    rcases lt_or_gt_of_ne hk_ne with hlt | hgt
    · have : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hlt
      nlinarith [Real.pi_pos]
    · have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast Int.add_one_le_of_lt hgt
      nlinarith [Real.pi_pos]
  rw [hk0, Int.cast_zero, zero_mul, add_zero] at hreal
  -- Now φ₁ = φ₂ lies in both (2π r₁/n, 2π(r₁+1)/n) and (2π r₂/n, 2π(r₂+1)/n)
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hstep : (r₁ : ℝ) + 1 ≤ (r₂ : ℝ) := by exact_mod_cast hlt
    have hle : 2 * π * ((r₁ : ℝ) + 1) / n ≤ 2 * π * (r₂ : ℝ) / n := by
      apply div_le_div_of_nonneg_right _ (le_of_lt hn_pos)
      nlinarith [Real.pi_pos]
    linarith [hφ₁.2, hφ₂.1]
  · have hstep : (r₂ : ℝ) + 1 ≤ (r₁ : ℝ) := by exact_mod_cast hgt
    have hle : 2 * π * ((r₂ : ℝ) + 1) / n ≤ 2 * π * (r₁ : ℝ) / n := by
      apply div_le_div_of_nonneg_right _ (le_of_lt hn_pos)
      nlinarith [Real.pi_pos]
    linarith [hφ₂.2, hφ₁.1]

lemma aeval_inv_palindromic {n : ℕ} {f : ℝ[X]} (hdeg : f.natDegree ≤ n)
    (hpal : ∀ j ≤ n, f.coeff j = f.coeff (n - j)) {z : ℂ} (hz : z ≠ 0) :
    aeval z⁻¹ f = z⁻¹ ^ n * aeval z f := by
  have h1 : aeval z⁻¹ f = ∑ j ∈ Finset.range (n + 1), ((f.coeff j : ℝ) : ℂ) * (z⁻¹) ^ j := by
    rw [Polynomial.aeval_eq_sum_range' (Nat.lt_succ_of_le hdeg)]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [Algebra.smul_def]
  have h2 : aeval z f = ∑ j ∈ Finset.range (n + 1), ((f.coeff j : ℝ) : ℂ) * z ^ j := by
    rw [Polynomial.aeval_eq_sum_range' (Nat.lt_succ_of_le hdeg)]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [Algebra.smul_def]
  rw [h1, h2, Finset.mul_sum]
  rw [← Finset.sum_range_reflect (fun j => ((f.coeff j : ℝ) : ℂ) * (z⁻¹) ^ j) (n + 1)]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hsub : n + 1 - 1 - j = n - j := by omega
  rw [hsub, ← hpal j hjn]
  have hpow : z⁻¹ ^ (n - j) = z⁻¹ ^ n * z ^ j := by
    have hzn : z ^ n = z ^ (n - j) * z ^ j := by rw [← pow_add, Nat.sub_add_cancel hjn]
    have hz1 : z ^ j ≠ 0 := pow_ne_zero j hz
    have hz2 : z ^ (n - j) ≠ 0 := pow_ne_zero (n - j) hz
    rw [inv_pow, inv_pow, hzn, mul_inv, mul_assoc, inv_mul_cancel₀ hz1, mul_one]
  rw [hpow]; ring

lemma pencil_palindromic {n : ℕ} (hn : 2 ≤ n) {p : ℝ[X]} (hp : p ∈ Tspace n) (α : ℝ) :
    (pencil n p α).natDegree ≤ n ∧
      ∀ j ≤ n, (pencil n p α).coeff j = (pencil n p α).coeff (n - j) := by
  constructor
  · by_cases hα : α = 0
    · unfold pencil; rw [hα, map_zero, zero_mul, zero_add]
      exact le_of_lt (Tspace_natDegree_lt (by omega) hp)
    · exact le_of_eq (def_pencil_degree n hn p hp α hα)
  · intro j hj
    unfold pencil
    simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_one]
    have h1 : p.coeff j = p.coeff (n - j) := Tspace_symm_le hp hj
    have h2 : (if j = n then (1 : ℝ) else 0) + (if j = 0 then (1 : ℝ) else 0) =
        (if n - j = n then (1 : ℝ) else 0) + (if n - j = 0 then (1 : ℝ) else 0) := by
      by_cases hj0 : j = 0
      · rw [hj0, Nat.sub_zero]; simp [show (0 : ℕ) ≠ n by omega, show n ≠ 0 by omega]
      · by_cases hjn : j = n
        · rw [hjn, Nat.sub_self]; simp [show (0 : ℕ) ≠ n by omega, show n ≠ 0 by omega]
        · have h1' : n - j ≠ n := by omega
          have h2' : n - j ≠ 0 := by omega
          simp [hj0, hjn, h1', h2']
    rw [h1, h2]

lemma strictlyAngleInterlaces_iff_il_lt {n : ℕ} (hn : 2 ≤ n) {p : ℝ[X]} (hp : p ∈ Tspace n)
    {α : ℝ} (hα : 0 < α) :
    StrictlyAngleInterlaces n (pencil n p α) ↔ il n p < α := by
  have hα_ne : α ≠ 0 := ne_of_gt hα
  have hdeg_f : (pencil n p α).natDegree = n := def_pencil_degree n hn p hp α hα_ne
  have hf0 : pencil n p α ≠ 0 := by
    intro hz; rw [hz, natDegree_zero] at hdeg_f; omega
  set fc : ℂ[X] := (pencil n p α).map (algebraMap ℝ ℂ)
  have hfc0 : fc ≠ 0 := fun h => hf0 ((Polynomial.map_eq_zero_iff (algebraMap ℝ ℂ).injective).mp h)
  have hfc_deg : fc.natDegree = n := by
    dsimp only [fc]
    rw [Polynomial.natDegree_map_eq_of_injective (algebraMap ℝ ℂ).injective, hdeg_f]
  have hfc_card : fc.roots.card = n := by
    rw [IsAlgClosed.card_roots_eq_natDegree, hfc_deg]
  constructor
  · -- Reverse: StrictlyAngleInterlaces ⇒ il n p < α
    rintro ⟨_, hcount⟩
    -- Every root of fc lies in some sector n r (and is the unique root there, so ‖z‖ = 1!)
    have hroot_norm : ∀ z ∈ fc.roots, ∀ r < n, z ∈ sector n r → ‖z‖ = 1 := by
      intro z hz r hr hzr
      have hz_aeval : aeval z (pencil n p α) = 0 := by
        have h1 := (Polynomial.mem_roots hfc0).mp hz
        dsimp only [fc] at h1
        rwa [Polynomial.IsRoot, Polynomial.eval_map, ← Polynomial.aeval_def] at h1
      rcases hzr with ⟨t, ht, φ, hφ, hz_eq⟩
      have hz_ne : z ≠ 0 := by
        rw [hz_eq]
        exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (ne_of_gt ht)) (Complex.exp_ne_zero _)
      -- w = (starRingEnd ℂ z)⁻¹ = t⁻¹ * exp(iφ) is also a root in sector n r!
      set w : ℂ := (t⁻¹ : ℝ) * Complex.exp ((φ : ℂ) * Complex.I)
      have hw_eq : w = (starRingEnd ℂ z)⁻¹ := by
        dsimp only [w]
        rw [hz_eq, map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
        simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg, mul_inv,
          ← Complex.exp_neg, neg_neg, Complex.ofReal_inv]
      have hw_aeval : aeval w (pencil n p α) = 0 := by
        rw [hw_eq]
        have hconj_ne : starRingEnd ℂ z ≠ 0 := by simp [hz_ne]
        have hpal := pencil_palindromic hn hp α
        rw [aeval_inv_palindromic hpal.1 hpal.2 hconj_ne]
        have hconj_root : aeval (starRingEnd ℂ z) (pencil n p α) = 0 := by
          have h1 := Polynomial.aeval_conj (pencil n p α) z
          rw [hz_aeval, map_zero] at h1
          exact h1
        rw [hconj_root, mul_zero]
      have hw_mem : w ∈ fc.roots := by
        rw [Polynomial.mem_roots hfc0, Polynomial.IsRoot]
        dsimp only [fc]
        rw [Polynomial.eval_map, ← Polynomial.aeval_def]
        exact hw_aeval
      have hw_sec : w ∈ sector n r := ⟨t⁻¹, inv_pos.mpr ht, φ, hφ, rfl⟩
      -- Since countP (· ∈ sector n r) fc.roots = 1, w must equal z!
      have hzw : w = z := by
        by_contra hne
        have hfilt_sub : ({w, z} : Multiset ℂ) ≤ fc.roots.filter (fun x => x ∈ sector n r) := by
          have hpair : ({w, z} : Multiset ℂ) ≤ fc.roots := by
            rw [Multiset.le_iff_count]
            intro x
            by_cases hxw : x = w
            · rw [hxw]
              have hcnt : Multiset.count w ({w, z} : Multiset ℂ) = 1 := by simp [hne]
              rw [hcnt]; exact Multiset.count_pos.mpr hw_mem
            · by_cases hxz : x = z
              · rw [hxz]
                have hcnt : Multiset.count z ({w, z} : Multiset ℂ) = 1 := by simp [Ne.symm hne]
                rw [hcnt]; exact Multiset.count_pos.mpr hz
              · have hcnt : Multiset.count x ({w, z} : Multiset ℂ) = 0 := by simp [hxw, hxz]
                rw [hcnt]; exact Nat.zero_le _
          rw [Multiset.le_iff_count] at hpair ⊢
          intro x
          rw [Multiset.count_filter]
          split_ifs with hx
          · exact hpair x
          · have hxw : x ≠ w := fun h => hx (h ▸ hw_sec)
            have hxz : x ≠ z := fun h => hx (h ▸ ⟨t, ht, φ, hφ, hz_eq⟩)
            have hcnt : Multiset.count x ({w, z} : Multiset ℂ) = 0 := by simp [hxw, hxz]
            rw [hcnt]
        have hcard_le := Multiset.card_le_card hfilt_sub
        rw [← Multiset.countP_eq_card_filter, hcount r hr] at hcard_le
        simp at hcard_le
      have ht_eq : t⁻¹ = t := by
        have h1 := congr_arg norm hzw
        dsimp only [w] at h1
        rw [hz_eq] at h1
        simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt ht),
          Real.norm_of_nonneg (le_of_lt (inv_pos.mpr ht)),
          Complex.norm_exp_ofReal_mul_I, mul_one] at h1
        exact h1
      have ht1 : t = 1 := by
        have hsq : t ^ 2 = 1 := by
          have : t * t⁻¹ = t * t := congr_arg (t * ·) ht_eq
          rw [mul_inv_cancel₀ (ne_of_gt ht)] at this
          linarith
        nlinarith
      rw [hz_eq, ht1, Complex.ofReal_one, one_mul, Complex.norm_exp_ofReal_mul_I]
    -- For each i : Fin (n/2), pick the unique root in sector n (n/2 - 1 - i) and take its cos!
    set P : ℝ[X] := C α * Dn n + cosPoly n p
    have hexists_u : ∀ i : Fin (n / 2), ∃ x : ℝ,
        cosNode n (n / 2 - i.1) < x ∧ x < cosNode n (n / 2 - i.1 - 1) ∧ P.eval x = 0 := by
      intro i
      set r := n / 2 - 1 - i.1
      have hr : r < n := by omega
      have hpos_cnt : 0 < Multiset.countP (fun z => z ∈ sector n r) fc.roots := by
        rw [hcount r hr]; omega
      rw [Multiset.countP_pos] at hpos_cnt
      rcases hpos_cnt with ⟨z, hz_mem, hz_sec⟩
      have hznorm := hroot_norm z hz_mem r hr hz_sec
      rcases hz_sec with ⟨t, ht, φ, hφ, hz_eq⟩
      have ht1 : t = 1 := by
        have h1 := hznorm
        rw [hz_eq, norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt ht),
          Complex.norm_exp_ofReal_mul_I, mul_one] at h1
        exact h1
      rw [ht1, Complex.ofReal_one, one_mul] at hz_eq
      have hφ_Ioo : φ ∈ Set.Ioo (0 : ℝ) π := by
        have hn_pos : (0 : ℝ) < n := by positivity
        constructor
        · exact lt_of_le_of_lt (by positivity) hφ.1
        · have hle : 2 * π * ((r : ℝ) + 1) / n ≤ π := by
            rw [div_le_iff₀ hn_pos]
            have h2r : 2 * ((r : ℝ) + 1) ≤ (n : ℝ) := by exact_mod_cast (show 2 * (r + 1) ≤ n by omega)
            nlinarith [Real.pi_pos]
          linarith [hφ.2]
      refine ⟨Real.cos φ, ?_, ?_, ?_⟩
      · have heq_idx : n / 2 - i.1 = r + 1 := by omega
        rw [heq_idx]
        unfold cosNode
        apply Real.strictAntiOn_cos
        · exact ⟨le_of_lt hφ_Ioo.1, le_of_lt hφ_Ioo.2⟩
        · constructor
          · positivity
          · have hn_pos : (0 : ℝ) < n := by positivity
            rw [div_le_iff₀ hn_pos]
            have h2r : 2 * ((r + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 2 * (r + 1) ≤ n by omega)
            nlinarith [Real.pi_pos]
        · push_cast; exact hφ.2
      · have heq_idx : n / 2 - i.1 - 1 = r := by omega
        rw [heq_idx]
        unfold cosNode
        apply Real.strictAntiOn_cos
        · constructor
          · positivity
          · have hn_pos : (0 : ℝ) < n := by positivity
            rw [div_le_iff₀ hn_pos]
            have h2r : 2 * (r : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 2 * r ≤ n by omega)
            nlinarith [Real.pi_pos]
        · exact ⟨le_of_lt hφ_Ioo.1, le_of_lt hφ_Ioo.2⟩
        · exact hφ.1
      · -- Show P(cos φ) = 0 from aeval (exp(iφ)) (pencil n p α) = 0
        have hz_aeval : aeval (Complex.exp ((φ : ℂ) * Complex.I)) (pencil n p α) = 0 := by
          rw [← hz_eq]
          have h1 := (Polynomial.mem_roots hfc0).mp hz_mem
          dsimp only [fc] at h1
          rwa [Polynomial.IsRoot, Polynomial.eval_map, ← Polynomial.aeval_def] at h1
        rw [cosPoly_pencil hn hp α] at hz_aeval
        unfold liftTspace at hz_aeval
        rw [map_mul, map_pow, aeval_exp_liftEven (le_of_eq (cosPoly_pencil_natDegree hn p hα_ne))] at hz_aeval
        have hX1_ne : aeval (Complex.exp ((φ : ℂ) * Complex.I)) (X + 1 : ℝ[X]) ≠ 0 := by
          simp only [map_add, aeval_X, map_one]
          intro h0
          have him := congr_arg Complex.im h0
          rw [Complex.add_im, Complex.exp_ofReal_mul_I_im, Complex.one_im, add_zero,
              Complex.zero_im] at him
          exact ne_of_gt (Real.sin_pos_of_pos_of_lt_pi hφ_Ioo.1 hφ_Ioo.2) him
        have hfac0 := (mul_eq_zero.mp hz_aeval).resolve_left (pow_ne_zero _ hX1_ne)
        have hval := (mul_eq_zero.mp hfac0).resolve_left (Complex.exp_ne_zero _)
        exact Complex.ofReal_eq_zero.mp hval
    choose u hu_lo hu_hi hu_root using hexists_u
    -- Factor P = C (α * 2^m) * ∏ (X - C (u i)) just as in exists_strict_interlacing_roots
    have hu_strict : StrictMono u := by
      intro i j hij
      have h3 : cosNode n (n / 2 - i.1 - 1) ≤ cosNode n (n / 2 - j.1) :=
        cosNode_antitone hn (by omega) (by omega)
      linarith [hu_hi i, hu_lo j]
    have hdvd : (∏ i : Fin (n / 2), (X - C (u i) : ℝ[X])) ∣ P := by
      apply Finset.prod_dvd_of_coprime
      · intro i _ j _ hij
        exact Polynomial.isCoprime_X_sub_C_of_isUnit_sub
          (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr (hu_strict.injective.ne hij)))
      · intro i _
        exact Polynomial.dvd_iff_isRoot.mpr (hu_root i)
    rcases hdvd with ⟨Q, hPQ⟩
    have hP_deg : P.natDegree = n / 2 := cosPoly_pencil_natDegree hn p hα_ne
    have hP_lc : P.leadingCoeff = α * (2 : ℝ) ^ (n / 2) := cosPoly_pencil_leadingCoeff hn p hα_ne
    have hprod_monic : (∏ i : Fin (n / 2), (X - C (u i) : ℝ[X])).Monic :=
      Polynomial.monic_prod_of_monic _ _ (fun i _ => monic_X_sub_C _)
    have hprod_deg : (∏ i : Fin (n / 2), (X - C (u i) : ℝ[X])).natDegree = n / 2 := by
      rw [Polynomial.natDegree_prod_of_monic _ _ (fun i _ => monic_X_sub_C _)]
      simp
    have hQ0 : Q ≠ 0 := by
      intro h0; rw [h0, mul_zero] at hPQ
      have hlc : P.leadingCoeff = 0 := by rw [hPQ, leadingCoeff_zero]
      rw [hP_lc] at hlc
      exact mul_ne_zero hα_ne (pow_ne_zero _ two_ne_zero) hlc
    have hQ_deg : Q.natDegree = 0 := by
      have h1 := congr_arg Polynomial.natDegree hPQ
      rw [hP_deg, Polynomial.natDegree_mul hprod_monic.ne_zero hQ0, hprod_deg] at h1
      omega
    have hP_fac : P = C (α * (2 : ℝ) ^ (n / 2)) * ∏ i : Fin (n / 2), (X - C (u i)) := by
      have hlc := congr_arg Polynomial.leadingCoeff hPQ
      rw [hP_lc, leadingCoeff_mul, hprod_monic.leadingCoeff, one_mul,
          Polynomial.leadingCoeff, hQ_deg] at hlc
      rw [hPQ, Polynomial.eq_C_of_natDegree_eq_zero hQ_deg, ← hlc, mul_comm]
    -- Therefore I_r(p) < α for every r ≤ m, hence il n p < α!
    unfold il
    rw [Finset.sup'_lt_iff]
    intro r hr_mem
    have hr : r ≤ n / 2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr_mem)
    have hDn_ne := Dn_eval_cosNode_ne_zero hn hr
    have hDn_sign := Dn_eval_cosNode_sign hn hr
    have hP_ev := congr_arg (fun q : ℝ[X] => q.eval (cosNode n r)) hP_fac
    simp only [eval_mul, eval_C, eval_prod_X_sub_C] at hP_ev
    have hI_eq : α - interlaceFun n r p = P.eval (cosNode n r) / (Dn n).eval (cosNode n r) := by
      dsimp only [P]
      rw [interlaceFun_eq_neg_div_Dn hn hr hp, eval_add, eval_mul, eval_C]
      field_simp
      ring
    have hprod_pos : 0 < (-1 : ℝ) ^ r * ∏ i : Fin (n / 2), (cosNode n r - u i) := by
      rw [sign_prod_cosNode_sub_cubeB hr u]
      apply Finset.prod_pos
      intro i _
      split_ifs with hlt
      · have hle : cosNode n (n / 2 - i.1 - 1) ≤ cosNode n r :=
          cosNode_antitone hn (by omega) (by omega)
        linarith [hu_hi i]
      · have hle : cosNode n r ≤ cosNode n (n / 2 - i.1) :=
          cosNode_antitone hn (by omega) (by omega)
        linarith [hu_lo i]
    have hdiff_pos : 0 < α - interlaceFun n r p := by
      rw [hI_eq, hP_ev]
      have hsign_ne : (-1 : ℝ) ^ r ≠ 0 := pow_ne_zero r (by norm_num)
      have hrew : (α * (2 : ℝ) ^ (n / 2) * ∏ i : Fin (n / 2), (cosNode n r - u i)) /
          (Dn n).eval (cosNode n r) =
          (α * (2 : ℝ) ^ (n / 2) * ((-1 : ℝ) ^ r * ∏ i : Fin (n / 2), (cosNode n r - u i))) /
            ((-1 : ℝ) ^ r * (Dn n).eval (cosNode n r)) := by
        field_simp
      rw [hrew]
      exact div_pos (mul_pos (mul_pos hα (by positivity)) hprod_pos) hDn_sign
    linarith
  · -- Forward: il n p < α ⇒ StrictlyAngleInterlaces n (pencil n p α)
    intro hil_lt
    refine ⟨hf0, ?_⟩
    obtain ⟨u, hu_open, hfac⟩ := exists_strict_interlacing_roots_of_gt_il hn hp hil_lt
    have hf_prod : pencil n p α =
        C α * ((X + 1) ^ (n % 2) * ∏ i : Fin (n / 2), (X ^ 2 - C (2 * u i) * X + 1)) := by
      rw [cosPoly_pencil hn hp α, hfac, map_mul, mul_assoc, liftTspace_C_mul]
      unfold liftTspace
      rw [← prod_quad_eq_liftEven u]
    -- Compute the exact root multiset of fc by factoring each quadratic into (X - e^{iφ})(X - e^{i(2π-φ)})
    let φ : Fin (n / 2) → ℝ := fun i => Real.arccos (u i)
    have hφ_bounds : ∀ i : Fin (n / 2),
        2 * π * ((n / 2 - 1 - i.1 : ℕ) : ℝ) / n < φ i ∧
        φ i < 2 * π * ((n / 2 - i.1 : ℕ) : ℝ) / n := by
      intro i
      dsimp only [φ]
      have hn_pos : (0 : ℝ) < n := by positivity
      have hlo_mem : 0 ≤ 2 * π * ((n / 2 - 1 - i.1 : ℕ) : ℝ) / n ∧
          2 * π * ((n / 2 - 1 - i.1 : ℕ) : ℝ) / n ≤ π := by
        refine ⟨by positivity, ?_⟩
        rw [div_le_iff₀ hn_pos]
        have : 2 * ((n / 2 - 1 - i.1 : ℕ) : ℝ) ≤ (n : ℝ) := by
          exact_mod_cast (show 2 * (n / 2 - 1 - i.1) ≤ n by omega)
        nlinarith [Real.pi_pos]
      have hhi_mem : 0 ≤ 2 * π * ((n / 2 - i.1 : ℕ) : ℝ) / n ∧
          2 * π * ((n / 2 - i.1 : ℕ) : ℝ) / n ≤ π := by
        refine ⟨by positivity, ?_⟩
        rw [div_le_iff₀ hn_pos]
        have : 2 * ((n / 2 - i.1 : ℕ) : ℝ) ≤ (n : ℝ) := by
          exact_mod_cast (show 2 * (n / 2 - i.1) ≤ n by omega)
        nlinarith [Real.pi_pos]
      have hu_Icc : -1 ≤ u i ∧ u i ≤ 1 := by
        have h1 : -1 ≤ cosNode n (n / 2 - i.1) := Real.neg_one_le_cos _
        have h2 : cosNode n (n / 2 - i.1 - 1) ≤ 1 := Real.cos_le_one _
        exact ⟨by linarith [(hu_open i).1], by linarith [(hu_open i).2]⟩
      constructor
      · have h1 : Real.arccos (cosNode n (n / 2 - i.1 - 1)) < Real.arccos (u i) :=
          Real.strictAntiOn_arccos ⟨hu_Icc.1, hu_Icc.2⟩
            ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩ (hu_open i).2
        have heq_idx : n / 2 - i.1 - 1 = n / 2 - 1 - i.1 := by omega
        rw [heq_idx] at h1
        unfold cosNode at h1
        rwa [Real.arccos_cos hlo_mem.1 hlo_mem.2] at h1
      · have h2 : Real.arccos (u i) < Real.arccos (cosNode n (n / 2 - i.1)) :=
          Real.strictAntiOn_arccos ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩
            ⟨hu_Icc.1, hu_Icc.2⟩ (hu_open i).1
        unfold cosNode at h2
        rwa [Real.arccos_cos hhi_mem.1 hhi_mem.2] at h2
    have hquad_fac : ∀ i : Fin (n / 2),
        (X ^ 2 - C (2 * u i) * X + 1 : ℝ[X]).map (algebraMap ℝ ℂ) =
          (X - C (Complex.exp ((φ i : ℂ) * Complex.I))) *
          (X - C (Complex.exp (((2 * π - φ i : ℝ) : ℂ) * Complex.I))) := by
      intro i
      have hcos : Real.cos (φ i) = u i := by
        dsimp only [φ]
        have h1 : -1 ≤ cosNode n (n / 2 - i.1) := Real.neg_one_le_cos _
        have h2 : cosNode n (n / 2 - i.1 - 1) ≤ 1 := Real.cos_le_one _
        exact Real.cos_arccos (by linarith [(hu_open i).1]) (by linarith [(hu_open i).2])
      have hsum : Complex.exp ((φ i : ℂ) * Complex.I) +
          Complex.exp (((2 * π - φ i : ℝ) : ℂ) * Complex.I) = ((2 * u i : ℝ) : ℂ) := by
        have h2 : Complex.exp (((2 * π - φ i : ℝ) : ℂ) * Complex.I) =
            Complex.exp (((-φ i : ℝ) : ℂ) * Complex.I) := by
          have : (((2 * π - φ i : ℝ) : ℂ) * Complex.I) =
              2 * (π : ℂ) * Complex.I + (((-φ i : ℝ) : ℂ) * Complex.I) := by push_cast; ring
          rw [this, Complex.exp_add, Complex.exp_two_pi_mul_I, one_mul]
        rw [h2, Complex.exp_mul_I, Complex.exp_mul_I]
        simp only [Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg]
        rw [← hcos]
        push_cast; ring
      have hprod : Complex.exp ((φ i : ℂ) * Complex.I) *
          Complex.exp (((2 * π - φ i : ℝ) : ℂ) * Complex.I) = 1 := by
        rw [← Complex.exp_add]
        have : (φ i : ℂ) * Complex.I + ((2 * π - φ i : ℝ) : ℂ) * Complex.I =
            2 * (π : ℂ) * Complex.I := by push_cast; ring
        rw [this, Complex.exp_two_pi_mul_I]
      simp only [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow,
        Polynomial.map_X, Polynomial.map_C, Polynomial.map_one]
      have hrhs : (X - C (Complex.exp ((φ i : ℂ) * Complex.I))) *
          (X - C (Complex.exp (((2 * π - φ i : ℝ) : ℂ) * Complex.I))) =
          X ^ 2 - C (Complex.exp ((φ i : ℂ) * Complex.I) +
            Complex.exp (((2 * π - φ i : ℝ) : ℂ) * Complex.I)) * X +
          C (Complex.exp ((φ i : ℂ) * Complex.I) *
            Complex.exp (((2 * π - φ i : ℝ) : ℂ) * Complex.I)) := by
        simp only [map_add, map_mul]; ring
      rw [hrhs, hsum, hprod, map_one]
      rfl
    -- Now fc = C α * (X - (-1))^{n%2} * ∏ (X - e^{i φ_i})(X - e^{i(2π - φ_i)})
    -- Build explicit bijection z : Fin n → ℂ with fc = C α * ∏ k, (X - C (z k)) and z k ∈ sector n k!
    have hexists_root_in : ∀ r < n, ∃ z ∈ fc.roots, z ∈ sector n r := by
      intro r hr
      by_cases hlt : r < n / 2
      · set i : Fin (n / 2) := ⟨n / 2 - 1 - r, by omega⟩
        set z : ℂ := Complex.exp ((φ i : ℂ) * Complex.I)
        refine ⟨z, ?_, ?_⟩
        · rw [Polynomial.mem_roots hfc0, Polynomial.IsRoot]
          dsimp only [fc]
          rw [hf_prod, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_prod,
              eval_mul, eval_mul, eval_prod]
          have hi0 : ((X ^ 2 - C (2 * u i) * X + 1 : ℝ[X]).map (algebraMap ℝ ℂ)).eval z = 0 := by
            rw [hquad_fac i, eval_mul, eval_sub, eval_X, eval_C, sub_self, zero_mul]
          rw [Finset.prod_eq_zero (Finset.mem_univ i) hi0, mul_zero, mul_zero]
        · refine ⟨1, zero_lt_one, φ i, ?_, by simp [z]⟩
          have hb := hφ_bounds i
          have h1 : n / 2 - 1 - i.1 = r := by dsimp only [i]; omega
          have h2 : n / 2 - i.1 = r + 1 := by dsimp only [i]; omega
          rw [h1, h2] at hb
          exact ⟨hb.1, by push_cast at hb; exact hb.2⟩
      · by_cases hmid : n % 2 = 1 ∧ r = n / 2
        · set z : ℂ := -1
          refine ⟨z, ?_, ?_⟩
          · rw [Polynomial.mem_roots hfc0, Polynomial.IsRoot]
            dsimp only [fc]
            rw [hf_prod, hmid.1, pow_one, Polynomial.map_mul, Polynomial.map_mul,
                Polynomial.map_add, Polynomial.map_X, Polynomial.map_one,
                eval_mul, eval_mul, eval_add, eval_X, eval_one]
            simp [z]
          · refine ⟨1, zero_lt_one, π, ?_, by simp [z, Complex.exp_pi_mul_I]⟩
            have hn_pos : (0 : ℝ) < n := by positivity
            rw [hmid.2]
            constructor
            · rw [div_lt_iff₀ hn_pos]
              have : 2 * ((n / 2 : ℕ) : ℝ) < (n : ℝ) := by exact_mod_cast (show 2 * (n / 2) < n by omega)
              nlinarith [Real.pi_pos]
            · rw [lt_div_iff₀ hn_pos]
              have : (n : ℝ) < 2 * (((n / 2 : ℕ) : ℝ) + 1) := by
                exact_mod_cast (show n < 2 * (n / 2 + 1) by omega)
              nlinarith [Real.pi_pos]
        · -- Upper half: r ≥ n - n / 2, corresponds to i = r - (n - n / 2) and angle 2π - φ i
          have hr_ge : n - n / 2 ≤ r := by omega
          set i : Fin (n / 2) := ⟨r - (n - n / 2), by omega⟩
          set z : ℂ := Complex.exp (((2 * π - φ i : ℝ) : ℂ) * Complex.I)
          refine ⟨z, ?_, ?_⟩
          · rw [Polynomial.mem_roots hfc0, Polynomial.IsRoot]
            dsimp only [fc]
            rw [hf_prod, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_prod,
                eval_mul, eval_mul, eval_prod]
            have hi0 : ((X ^ 2 - C (2 * u i) * X + 1 : ℝ[X]).map (algebraMap ℝ ℂ)).eval z = 0 := by
              rw [hquad_fac i, eval_mul, eval_sub, eval_X, eval_C, eval_sub, eval_X, eval_C,
                  sub_self, mul_zero]
            rw [Finset.prod_eq_zero (Finset.mem_univ i) hi0, mul_zero, mul_zero]
          · refine ⟨1, zero_lt_one, 2 * π - φ i, ?_, by simp [z]⟩
            have hb := hφ_bounds i
            have hn_pos : (0 : ℝ) < n := by positivity
            have h1 : (n : ℝ) - ((n / 2 - i.1 : ℕ) : ℝ) = (r : ℝ) := by
              have : n - (n / 2 - i.1) = r := by dsimp only [i]; omega
              have hle : n / 2 - i.1 ≤ n := by omega
              rw [← Nat.cast_sub hle, this]
            have h2 : (n : ℝ) - ((n / 2 - 1 - i.1 : ℕ) : ℝ) = (r : ℝ) + 1 := by
              have : n - (n / 2 - 1 - i.1) = r + 1 := by dsimp only [i]; omega
              have hle : n / 2 - 1 - i.1 ≤ n := by omega
              rw [← Nat.cast_sub hle, this]; push_cast; ring
            constructor
            · have hrew : 2 * π * (r : ℝ) / n = 2 * π - 2 * π * ((n / 2 - i.1 : ℕ) : ℝ) / n := by
                rw [← h1]; field_simp
              linarith [hb.2]
            · have hrew : 2 * π * ((r : ℝ) + 1) / n =
                  2 * π - 2 * π * ((n / 2 - 1 - i.1 : ℕ) : ℝ) / n := by
                rw [← h2]; field_simp
              linarith [hb.1]
    -- Pigeonhole: ∑_{r < n} countP (· ∈ sector n r) fc.roots ≤ fc.roots.card = n, and each term ≥ 1!
    have hcountP_or : ∀ (m : Multiset ℂ) (P Q : ℂ → Prop)
        [DecidablePred P] [DecidablePred Q] [DecidablePred (fun z => P z ∨ Q z)],
        (∀ z, ¬ (P z ∧ Q z)) →
        Multiset.countP P m + Multiset.countP Q m = Multiset.countP (fun z => P z ∨ Q z) m := by
      intro m P Q _ _ _ hdisj
      induction m using Multiset.induction_on with
      | empty => simp
      | cons a m ih =>
        simp only [Multiset.countP_cons]
        by_cases hP : P a
        · have hQ : ¬ Q a := fun h => hdisj a ⟨hP, h⟩
          simp only [hP, hQ, true_or, ↓reduceIte]; omega
        · by_cases hQ : Q a
          · simp only [hP, hQ, or_true, ↓reduceIte]; omega
          · simp only [hP, hQ, or_self, ↓reduceIte]; omega
    have hge1 : ∀ r ∈ Finset.range n, 1 ≤ Multiset.countP (fun z => z ∈ sector n r) fc.roots := by
      intro r hr
      obtain ⟨z, hz_mem, hz_sec⟩ := hexists_root_in r (Finset.mem_range.mp hr)
      exact Nat.succ_le_of_lt (Multiset.countP_pos.mpr ⟨z, hz_mem, hz_sec⟩)
    have hsum_eq : ∀ s : Finset ℕ, s ⊆ Finset.range n →
        (∑ r ∈ s, Multiset.countP (fun z => z ∈ sector n r) fc.roots) =
          Multiset.countP (fun z => ∃ r ∈ s, z ∈ sector n r) fc.roots := by
      intro s
      induction s using Finset.induction_on with
      | empty => intro _; simp
      | insert a s ha ih =>
        intro hsub
        have hs_sub : s ⊆ Finset.range n := Finset.Subset.trans (Finset.subset_insert a s) hsub
        have ha_lt : a < n := Finset.mem_range.mp (hsub (Finset.mem_insert_self a s))
        rw [Finset.sum_insert ha, ih hs_sub]
        have hdisj : ∀ z : ℂ, ¬ (z ∈ sector n a ∧ ∃ r ∈ s, z ∈ sector n r) := by
          rintro z ⟨hza, r, hrs, hzr⟩
          have hr_lt : r < n := Finset.mem_range.mp (hs_sub hrs)
          have hne : a ≠ r := fun h => ha (h ▸ hrs)
          exact Set.disjoint_left.mp (sector_disjoint ha_lt hr_lt hne) hza hzr
        calc Multiset.countP (fun z => z ∈ sector n a) fc.roots +
              Multiset.countP (fun z => ∃ r ∈ s, z ∈ sector n r) fc.roots
            = Multiset.countP (fun z => z ∈ sector n a ∨ ∃ r ∈ s, z ∈ sector n r) fc.roots :=
              hcountP_or fc.roots (fun z => z ∈ sector n a) (fun z => ∃ r ∈ s, z ∈ sector n r) hdisj
          _ = Multiset.countP (fun z => ∃ r ∈ insert a s, z ∈ sector n r) fc.roots := by
              refine Multiset.countP_congr rfl fun z _ => ?_
              simp [Finset.mem_insert]
    have hsum_le : (∑ r ∈ Finset.range n,
        Multiset.countP (fun z => z ∈ sector n r) fc.roots) ≤ n := by
      rw [hsum_eq (Finset.range n) Finset.Subset.rfl, ← hfc_card]
      exact Multiset.countP_le_card _ _
    have hsum_ge : n ≤ ∑ r ∈ Finset.range n,
        Multiset.countP (fun z => z ∈ sector n r) fc.roots := by
      calc n = ∑ _r ∈ Finset.range n, 1 := by simp
        _ ≤ ∑ r ∈ Finset.range n, Multiset.countP (fun z => z ∈ sector n r) fc.roots :=
          Finset.sum_le_sum hge1
    have hsum_exact : (∑ r ∈ Finset.range n,
        Multiset.countP (fun z => z ∈ sector n r) fc.roots) = n := le_antisymm hsum_le hsum_ge
    intro r hr
    change Multiset.countP (fun z => z ∈ sector n r) fc.roots = 1
    by_contra hne
    have h1 := hge1 r (Finset.mem_range.mpr hr)
    have hgt1 : 2 ≤ Multiset.countP (fun z => z ∈ sector n r) fc.roots := by omega
    have hsplit : ∑ k ∈ Finset.range n, Multiset.countP (fun z => z ∈ sector n k) fc.roots =
        Multiset.countP (fun z => z ∈ sector n r) fc.roots +
        ∑ k ∈ (Finset.range n).erase r, Multiset.countP (fun z => z ∈ sector n k) fc.roots :=
      (Finset.add_sum_erase _ _ (Finset.mem_range.mpr hr)).symm
    have hrest : (Finset.range n).card - 1 ≤
        ∑ k ∈ (Finset.range n).erase r, Multiset.countP (fun z => z ∈ sector n k) fc.roots := by
      calc (Finset.range n).card - 1
          = ((Finset.range n).erase r).card := (Finset.card_erase_of_mem (Finset.mem_range.mpr hr)).symm
        _ = ∑ _k ∈ (Finset.range n).erase r, 1 := by simp
        _ ≤ _ := Finset.sum_le_sum fun k hk => hge1 k (Finset.mem_of_mem_erase hk)
    rw [Finset.card_range] at hrest
    omega

/-- Definition 6 (M-R Theorem 4.2, the interlace formula): for `p ≠ 0`, `il(p)` is
`inf {α > 0 : p_α strictly angle-interlaces U_n}`. -/
theorem def_il_interlace_formula (n : ℕ) (hn : 2 ≤ n) (p : ℝ[X]) (hp : p ∈ Tspace n)
    (hp0 : p ≠ 0) :
    IsGLB {α : ℝ | 0 < α ∧ StrictlyAngleInterlaces n (pencil n p α)} (il n p) := by
  have hil_pos : 0 < il n p := il_pos_of_ne_zero hn hp hp0
  have hset : {α : ℝ | 0 < α ∧ StrictlyAngleInterlaces n (pencil n p α)} = Set.Ioi (il n p) := by
    ext α
    simp only [Set.mem_ofPred_eq, Set.mem_Ioi]
    constructor
    · rintro ⟨hα, hI⟩
      exact (strictlyAngleInterlaces_iff_il_lt hn hp hα).mp hI
    · intro hlt
      have hα : 0 < α := lt_trans hil_pos hlt
      exact ⟨hα, (strictlyAngleInterlaces_iff_il_lt hn hp hα).mpr hlt⟩
  rw [hset]
  exact isGLB_Ioi

end MandelRobinsBoundingErrorAndExactness
