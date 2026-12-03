/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import MandelRobinsBoundingErrorAndExactness.Defs

set_option autoImplicit false

/-! Core foundation lemmas for Definitions 1–6 and Lemma II.2.1:
`def_Tspace_trim_palindromic`, `def_Tspace_sigma_basis`, `def_roots_nodes`,
`def_pencil_degree`, `def_il_unity`, plus `il` positivity, scaling, and `∂Î* = {il = 1}`. -/

@[expose] public noncomputable section

namespace MandelRobinsBoundingErrorAndExactness

open Polynomial Real Filter Topology

/-! ## Section 1: Basic properties of `Tspace`, `sigmaBasis`, and `ofCoeffs` -/

lemma zero_mem_Tspace_core (n : ℕ) : (0 : ℝ[X]) ∈ Tspace n :=
  ⟨fun _ _ => by simp, fun _ _ _ => by simp⟩

lemma Tspace_coeff_zero {n : ℕ} {p : ℝ[X]} (hp : p ∈ Tspace n) : p.coeff 0 = 0 :=
  hp.1 0 (Or.inl rfl)

lemma Tspace_coeff_eq_zero_of_ge {n j : ℕ} {p : ℝ[X]} (hp : p ∈ Tspace n) (hj : n ≤ j) :
    p.coeff j = 0 :=
  hp.1 j (Or.inr hj)

lemma Tspace_symm {n j : ℕ} {p : ℝ[X]} (hp : p ∈ Tspace n) (hj1 : 1 ≤ j) (hj2 : j < n) :
    p.coeff j = p.coeff (n - j) :=
  hp.2 j hj1 hj2

lemma Tspace_symm_le {n j : ℕ} {p : ℝ[X]} (hp : p ∈ Tspace n) (hj : j ≤ n) :
    p.coeff j = p.coeff (n - j) := by
  by_cases h0 : j = 0
  · subst h0; simp [Tspace_coeff_zero hp, Tspace_coeff_eq_zero_of_ge hp le_rfl]
  · by_cases hlt : j < n
    · exact hp.2 j (Nat.pos_of_ne_zero h0) hlt
    · have heq : j = n := le_antisymm hj (not_lt.mp hlt)
      subst heq; simp [Tspace_coeff_zero hp, Tspace_coeff_eq_zero_of_ge hp le_rfl]

lemma Tspace_natDegree_lt {n : ℕ} (hn : 1 ≤ n) {p : ℝ[X]} (hp : p ∈ Tspace n) :
    p.natDegree < n := by
  by_cases hp0 : p = 0
  · subst hp0; rw [natDegree_zero]; omega
  · by_contra hge
    push Not at hge
    have hlc : p.coeff p.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hp0
    exact hlc (Tspace_coeff_eq_zero_of_ge hp hge)

lemma Tspace_add {n : ℕ} {p q : ℝ[X]} (hp : p ∈ Tspace n) (hq : q ∈ Tspace n) :
    p + q ∈ Tspace n := by
  refine ⟨fun j hj => ?_, fun j hj1 hj2 => ?_⟩
  · simp [hp.1 j hj, hq.1 j hj]
  · simp [hp.2 j hj1 hj2, hq.2 j hj1 hj2]

lemma Tspace_neg {n : ℕ} {p : ℝ[X]} (hp : p ∈ Tspace n) : -p ∈ Tspace n := by
  refine ⟨fun j hj => ?_, fun j hj1 hj2 => ?_⟩
  · simp [hp.1 j hj]
  · simp [hp.2 j hj1 hj2]

lemma Tspace_sub {n : ℕ} {p q : ℝ[X]} (hp : p ∈ Tspace n) (hq : q ∈ Tspace n) :
    p - q ∈ Tspace n := by
  rw [sub_eq_add_neg]; exact Tspace_add hp (Tspace_neg hq)

lemma Tspace_C_mul {n : ℕ} (c : ℝ) {p : ℝ[X]} (hp : p ∈ Tspace n) :
    C c * p ∈ Tspace n := by
  refine ⟨fun j hj => ?_, fun j hj1 hj2 => ?_⟩
  · simp [hp.1 j hj]
  · simp [hp.2 j hj1 hj2]

lemma Tspace_sum {n : ℕ} {ι : Type*} (s : Finset ι) (f : ι → ℝ[X])
    (hf : ∀ i ∈ s, f i ∈ Tspace n) : ∑ i ∈ s, f i ∈ Tspace n := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero_mem_Tspace_core n
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact Tspace_add (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma sigmaBasis_mem_Tspace {n j : ℕ} (hj1 : 1 ≤ j) (hj2 : j < n) :
    sigmaBasis n j ∈ Tspace n := by
  refine ⟨fun k hk => ?_, fun k hk1 hk2 => ?_⟩
  · unfold sigmaBasis
    simp only [coeff_add, coeff_X_pow]
    rcases hk with rfl | hk
    · rw [ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega), add_zero]
    · rw [ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega), add_zero]
  · unfold sigmaBasis
    simp only [coeff_add, coeff_X_pow]
    split_ifs <;> first | rfl | omega | ring

lemma ofCoeffs_mem_Tspace (n : ℕ) (c : Fin (n / 2) → ℝ) : ofCoeffs n c ∈ Tspace n := by
  apply Tspace_sum
  intro i _
  exact Tspace_C_mul (c i) (sigmaBasis_mem_Tspace (by omega) (by omega))

lemma ofCoeffs_coeff (n : ℕ) (c : Fin (n / 2) → ℝ) (k : ℕ) (hk1 : 1 ≤ k) (hk2 : k ≤ n / 2) :
    (ofCoeffs n c).coeff k =
      if n = 2 * k then 2 * c ⟨k - 1, by omega⟩ else c ⟨k - 1, by omega⟩ := by
  unfold ofCoeffs sigmaBasis
  rw [Polynomial.finsetSum_coeff]
  have hterm : ∀ i : Fin (n / 2),
      (C (c i) * (X ^ (i.1 + 1) + X ^ (n - (i.1 + 1)))).coeff k =
        if i = ⟨k - 1, by omega⟩ then
          (if n = 2 * k then 2 * c i else c i)
        else 0 := by
    intro i
    simp only [coeff_C_mul, coeff_add, coeff_X_pow]
    by_cases hi : i = ⟨k - 1, by omega⟩
    · subst hi
      have h1 : k = k - 1 + 1 := by omega
      simp only [← h1, ↓reduceIte]
      by_cases h2 : n = 2 * k
      · have h3 : n - k = k := by omega
        rw [h3, ite_eq_left_iff.mpr (fun h => absurd rfl h),
            ite_eq_left_iff.mpr (fun h => absurd h2 h)]
        ring
      · have h3 : k ≠ n - k := by omega
        rw [ite_eq_right_iff.mpr (fun h => absurd h h3),
            ite_eq_right_iff.mpr (fun h => absurd h h2)]
        ring
    · have hi_ne : i.1 ≠ k - 1 := fun h => hi (Fin.ext h)
      have hne1 : k ≠ i.1 + 1 := by omega
      have hne2 : k ≠ n - (i.1 + 1) := by have := i.2; omega
      simp [hi, hne1, hne2]
  simp_rw [hterm]
  rw [Finset.sum_ite_eq' Finset.univ (⟨k - 1, by omega⟩ : Fin (n / 2))]
  simp

lemma ofCoeffs_add (n : ℕ) (c d : Fin (n / 2) → ℝ) :
    ofCoeffs n (c + d) = ofCoeffs n c + ofCoeffs n d := by
  unfold ofCoeffs
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [add_mul]

lemma ofCoeffs_smul (n : ℕ) (r : ℝ) (c : Fin (n / 2) → ℝ) :
    ofCoeffs n (r • c) = C r * ofCoeffs n c := by
  unfold ofCoeffs
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [mul_assoc]

lemma ofCoeffs_zero (n : ℕ) : ofCoeffs n 0 = 0 := by
  unfold ofCoeffs; simp

lemma ofCoeffs_injective (n : ℕ) : Function.Injective (ofCoeffs n) := by
  intro c d hcd
  funext i
  have hi2 := i.2
  have hk := congr_arg (fun p => p.coeff (i.1 + 1)) hcd
  rw [ofCoeffs_coeff n c (i.1 + 1) (by omega) (by omega),
      ofCoeffs_coeff n d (i.1 + 1) (by omega) (by omega)] at hk
  have hi : (⟨i.1 + 1 - 1, by omega⟩ : Fin (n / 2)) = i := Fin.ext (by dsimp)
  rw [hi] at hk
  split_ifs at hk <;> linarith

lemma ofCoeffs_eq_zero_iff (n : ℕ) (c : Fin (n / 2) → ℝ) : ofCoeffs n c = 0 ↔ c = 0 := by
  constructor
  · intro h; exact ofCoeffs_injective n (h.trans (ofCoeffs_zero n).symm)
  · rintro rfl; exact ofCoeffs_zero n

/-- Inverse coordinate map `T(n) → (Fin (n/2) → ℝ)`. -/
def toCoeffs (n : ℕ) (p : ℝ[X]) : Fin (n / 2) → ℝ :=
  fun i => if n = 2 * (i.1 + 1) then p.coeff (i.1 + 1) / 2 else p.coeff (i.1 + 1)

lemma ofCoeffs_toCoeffs {n : ℕ} {p : ℝ[X]} (hp : p ∈ Tspace n) :
    ofCoeffs n (toCoeffs n p) = p := by
  ext k
  by_cases hk0 : k = 0
  · subst hk0; rw [Tspace_coeff_zero (ofCoeffs_mem_Tspace n _), Tspace_coeff_zero hp]
  · by_cases hkn : n ≤ k
    · rw [Tspace_coeff_eq_zero_of_ge (ofCoeffs_mem_Tspace n _) hkn,
          Tspace_coeff_eq_zero_of_ge hp hkn]
    · push Not at hkn
      by_cases hkm : k ≤ n / 2
      · rw [ofCoeffs_coeff n (toCoeffs n p) k (Nat.pos_of_ne_zero hk0) hkm]
        unfold toCoeffs
        have h1 : k - 1 + 1 = k := by omega
        simp only [h1]
        split_ifs <;> ring
      · have hsym1 := Tspace_symm (ofCoeffs_mem_Tspace n (toCoeffs n p))
          (Nat.pos_of_ne_zero hk0) hkn
        have hsym2 := Tspace_symm hp (Nat.pos_of_ne_zero hk0) hkn
        rw [hsym1, hsym2]
        rw [ofCoeffs_coeff n (toCoeffs n p) (n - k) (by omega) (by omega)]
        unfold toCoeffs
        have h1 : n - k - 1 + 1 = n - k := by omega
        simp only [h1]
        split_ifs <;> ring

lemma toCoeffs_ofCoeffs (n : ℕ) (c : Fin (n / 2) → ℝ) :
    toCoeffs n (ofCoeffs n c) = c :=
  ofCoeffs_injective n (ofCoeffs_toCoeffs (ofCoeffs_mem_Tspace n c))

/-- Theorem 1 (Definition 2): `T(n)` is the set of trim palindromic polynomials of darga `n`,
together with `0`. -/
theorem def_Tspace_trim_palindromic (n : ℕ) (hn : 2 ≤ n) (p : ℝ[X]) :
    p ∈ Tspace n ↔ p = 0 ∨ (darga p = n ∧ (∀ j : ℕ, j ≤ n → p.coeff j = p.coeff (n - j)) ∧
      p.coeff 0 = 0 ∧ p.coeff n = 0) := by
  constructor
  · intro hp
    by_cases hp0 : p = 0
    · exact Or.inl hp0
    · right
      refine ⟨?_, fun j hj => Tspace_symm_le hp hj, Tspace_coeff_zero hp,
        Tspace_coeff_eq_zero_of_ge hp le_rfl⟩
      unfold darga
      have hdeg_lt : p.natDegree < n := Tspace_natDegree_lt (by omega) hp
      have hlc : p.coeff p.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hp0
      have htc : p.coeff p.natTrailingDegree ≠ 0 := Polynomial.coeff_natTrailingDegree_ne_zero.mpr hp0
      have htd_le_deg : p.natTrailingDegree ≤ p.natDegree :=
        Polynomial.natTrailingDegree_le_of_ne_zero hlc
      have hsym_deg : p.coeff (n - p.natDegree) ≠ 0 := by
        rw [← Tspace_symm_le hp (le_of_lt hdeg_lt)]; exact hlc
      have htd_le : p.natTrailingDegree ≤ n - p.natDegree :=
        Polynomial.natTrailingDegree_le_of_ne_zero hsym_deg
      have hsym_td : p.coeff (n - p.natTrailingDegree) ≠ 0 := by
        rw [← Tspace_symm_le hp (by omega)]; exact htc
      have hdeg_ge : n - p.natTrailingDegree ≤ p.natDegree :=
        Polynomial.le_natDegree_of_ne_zero hsym_td
      omega
  · rintro (rfl | ⟨hdg, hsym, h0, hn0⟩)
    · exact zero_mem_Tspace_core n
    · refine ⟨fun j hj => ?_, fun j hj1 hj2 => hsym j (le_of_lt hj2)⟩
      rcases hj with rfl | hj
      · exact h0
      · by_cases hjeq : j = n
        · subst hjeq; exact hn0
        · have hjgt : n < j := lt_of_le_of_ne hj (Ne.symm hjeq)
          have hdeg_le : p.natDegree ≤ n := by unfold darga at hdg; omega
          exact Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdeg_le hjgt)

/-- Theorem 2 (Definition 2): `T(n) ≅ ℝ^m`, `p = ∑ p̃_j σ_{n,j}` uniquely, and
`σ_{n,m} = 2x^m` for `n = 2m`. -/
theorem def_Tspace_sigma_basis (n : ℕ) (hn : 2 ≤ n) :
    Set.BijOn (ofCoeffs n) Set.univ (Tspace n) ∧
      (Even n → sigmaBasis n (n / 2) = C 2 * X ^ (n / 2)) := by
  refine ⟨⟨fun c _ => ofCoeffs_mem_Tspace n c, fun c _ d _ h => ofCoeffs_injective n h,
    fun p hp => ⟨toCoeffs n p, Set.mem_univ _, ofCoeffs_toCoeffs hp⟩⟩, ?_⟩
  rintro ⟨k, hk⟩
  unfold sigmaBasis
  have h1 : n / 2 = k := by omega
  have h2 : n - k = k := by omega
  rw [h1, h2]
  have htwo : (C (2 : ℝ) : ℝ[X]) = 2 := map_ofNat C 2
  rw [htwo, two_mul]

/-- Theorem 4 (Definition 5): for `α ≠ 0`, `p_α` has degree `n`. -/
theorem def_pencil_degree (n : ℕ) (hn : 2 ≤ n) (p : ℝ[X]) (hp : p ∈ Tspace n) (α : ℝ)
    (hα : α ≠ 0) : (pencil n p α).natDegree = n := by
  unfold pencil
  have h1 : (1 : ℝ[X]).natDegree < (X ^ n : ℝ[X]).natDegree := by
    rw [natDegree_one, natDegree_X_pow]; omega
  have hxn1 : (X ^ n + 1 : ℝ[X]).natDegree = n := by
    rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt h1, Polynomial.natDegree_X_pow]
  have hxn : (C α * (X ^ n + 1 : ℝ[X])).natDegree = n := by
    rw [Polynomial.natDegree_C_mul hα, hxn1]
  have hp_lt : p.natDegree < (C α * (X ^ n + 1 : ℝ[X])).natDegree := by
    rw [hxn]; exact Tspace_natDegree_lt (by omega) hp
  rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt hp_lt, hxn]

/-! ## Section 2: Roots of unity `theta`, `unityRoots`, `upperRoots`, `cosNode` -/

lemma theta_pow_eq (n r : ℕ) :
    theta n ^ r = Complex.exp (↑(2 * π * r / n) * Complex.I) := by
  unfold theta
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

lemma theta_pow_re (n r : ℕ) : (theta n ^ r).re = cosNode n r := by
  rw [theta_pow_eq, Complex.exp_ofReal_mul_I_re]; rfl

lemma theta_pow_im (n r : ℕ) : (theta n ^ r).im = Real.sin (2 * π * r / n) := by
  rw [theta_pow_eq, Complex.exp_ofReal_mul_I_im]

lemma theta_pow_n {n : ℕ} (hn : 0 < n) : theta n ^ n = 1 := by
  rw [theta_pow_eq]
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hn)
  have harg : (↑(2 * π * (n : ℝ) / (n : ℝ)) : ℂ) * Complex.I = 2 * (π : ℂ) * Complex.I := by
    have : 2 * π * (n : ℝ) / (n : ℝ) = 2 * π := by field_simp
    rw [this]; push_cast; ring
  rw [harg]
  exact Complex.exp_two_pi_mul_I

lemma theta_pow_norm (n r : ℕ) : ‖theta n ^ r‖ = 1 := by
  rw [theta_pow_eq]
  exact Complex.norm_exp_ofReal_mul_I _

lemma theta_pow_conj {n r : ℕ} (hn : 0 < n) (hr : r ≤ n) :
    starRingEnd ℂ (theta n ^ r) = theta n ^ (n - r) := by
  rw [theta_pow_eq, theta_pow_eq, ← Complex.exp_conj]
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg]
  rw [Complex.exp_eq_exp_iff_exists_int]
  refine ⟨-1, ?_⟩
  have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hn)
  have hsub : ((n - r : ℕ) : ℂ) = (n : ℂ) - (r : ℂ) := Nat.cast_sub hr
  push_cast
  rw [hsub]
  field_simp
  ring

lemma theta_pow_add_conj {n r j : ℕ} (hn : 0 < n) (hj : j ≤ n) :
    (theta n ^ r) ^ j + (theta n ^ r) ^ (n - j) =
      ((2 * Real.cos (2 * π * r * j / n) : ℝ) : ℂ) := by
  have h1 : (theta n ^ r) ^ j = Complex.exp (↑(2 * π * r * j / n) * Complex.I) := by
    rw [← pow_mul, theta_pow_eq]; congr 1; push_cast; ring
  have h2 : (theta n ^ r) ^ (n - j) = Complex.exp (↑(-(2 * π * r * j / n)) * Complex.I) := by
    rw [← pow_mul, theta_pow_eq, Complex.exp_eq_exp_iff_exists_int]
    refine ⟨(r : ℤ), ?_⟩
    have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hn)
    have hsub : ((n - j : ℕ) : ℂ) = (n : ℂ) - (j : ℂ) := Nat.cast_sub hj
    push_cast
    rw [hsub]
    field_simp
    ring
  rw [h1, h2]
  apply Complex.ext
  · rw [Complex.add_re, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_re,
        Complex.ofReal_re, Real.cos_neg]; ring
  · rw [Complex.add_im, Complex.exp_ofReal_mul_I_im, Complex.exp_ofReal_mul_I_im,
        Complex.ofReal_im, Real.sin_neg]; ring

/-- Theorem 3 (Definition 4 & 12): `V_n = U_n ∩ {Im z ≥ 0}`, `1 = v_0 > v_1 > ⋯ > v_m ≥ -1`,
`v_m = -1` iff `n` is even, and `B_m ⊂ [-1, 1]^m`. -/
theorem def_roots_nodes (n : ℕ) (hn : 2 ≤ n) :
    upperRoots n = unityRoots n ∩ {z : ℂ | 0 ≤ z.im} ∧ cosNode n 0 = 1 ∧
      (∀ r : ℕ, r < n / 2 → cosNode n (r + 1) < cosNode n r) ∧ -1 ≤ cosNode n (n / 2) ∧
      (cosNode n (n / 2) = -1 ↔ Even n) ∧
      cubeB n ⊆ {u | ∀ i : Fin (n / 2), -1 ≤ u i ∧ u i ≤ 1} := by
  have hn_pos : (0 : ℝ) < n := by positivity
  have hcos_dec : ∀ r : ℕ, r < n / 2 → cosNode n (r + 1) < cosNode n r := by
    intro r hr
    unfold cosNode
    apply Real.strictAntiOn_cos
    · constructor
      · positivity
      · have hle : (2 * r : ℝ) ≤ n := by exact_mod_cast (show 2 * r ≤ n by omega)
        have : 2 * π * (r : ℝ) ≤ π * n := by nlinarith [Real.pi_pos]
        exact (div_le_iff₀ hn_pos).mpr this
    · constructor
      · positivity
      · have hle : (2 * (r + 1) : ℝ) ≤ n := by exact_mod_cast (show 2 * (r + 1) ≤ n by omega)
        have : 2 * π * ((r + 1 : ℕ) : ℝ) ≤ π * n := by push_cast; nlinarith [Real.pi_pos]
        exact (div_le_iff₀ hn_pos).mpr this
    · apply div_lt_div_of_pos_right _ hn_pos
      push_cast; nlinarith [Real.pi_pos]
  have hcos_anti : ∀ a b : ℕ, a ≤ b → b ≤ n / 2 → cosNode n b ≤ cosNode n a := by
    intro a b hab hb
    induction hab with
    | refl => exact le_rfl
    | @step m hm ih => exact le_trans (le_of_lt (hcos_dec m (by omega))) (ih (by omega))
  refine ⟨?_, ?_, hcos_dec, ?_, ?_, ?_⟩
  · -- upperRoots n = unityRoots n ∩ {Im z ≥ 0}
    ext z
    simp only [upperRoots, unityRoots, Set.mem_inter_iff, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨r, hr, rfl⟩
      refine ⟨⟨r, by omega, rfl⟩, ?_⟩
      rw [theta_pow_im]
      apply Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
      have hle : (2 * r : ℝ) ≤ n := by exact_mod_cast (show 2 * r ≤ n by omega)
      exact (div_le_iff₀ hn_pos).mpr (by nlinarith [Real.pi_pos])
    · rintro ⟨⟨r, hr, rfl⟩, him⟩
      by_cases hle : r ≤ n / 2
      · exact ⟨r, hle, rfl⟩
      · exfalso
        rw [theta_pow_im] at him
        have hgt : π < 2 * π * (r : ℝ) / n := by
          rw [lt_div_iff₀ hn_pos]
          have : (n : ℝ) < 2 * (r : ℝ) := by exact_mod_cast (show n < 2 * r by omega)
          nlinarith [Real.pi_pos]
        have hlt : 2 * π * (r : ℝ) / n < 2 * π := by
          rw [div_lt_iff₀ hn_pos]
          have : (r : ℝ) < n := by exact_mod_cast hr
          nlinarith [Real.pi_pos]
        have hsin_pos : 0 < Real.sin (2 * π * (r : ℝ) / n - π) :=
          Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
        rw [Real.sin_sub_pi] at hsin_pos
        linarith
  · -- cosNode n 0 = 1
    unfold cosNode; simp
  · -- -1 ≤ cosNode n (n / 2)
    unfold cosNode; exact Real.neg_one_le_cos _
  · -- cosNode n (n / 2) = -1 ↔ Even n
    unfold cosNode
    constructor
    · intro h
      by_contra hnot
      rw [Nat.not_even_iff_odd] at hnot
      rcases hnot with ⟨k, rfl⟩
      have harg_pos : 0 ≤ 2 * π * ((2 * k + 1) / 2 : ℕ) / (2 * k + 1 : ℕ) := by positivity
      have harg_lt : 2 * π * ((2 * k + 1) / 2 : ℕ) / (2 * k + 1 : ℕ) < π := by
        rw [div_lt_iff₀ hn_pos]
        have hk : ((2 * k + 1) / 2 : ℕ) = k := by omega
        rw [hk]; push_cast; nlinarith [Real.pi_pos]
      have hlt : Real.cos π < Real.cos (2 * π * ((2 * k + 1) / 2 : ℕ) / (2 * k + 1 : ℕ)) :=
        Real.strictAntiOn_cos ⟨harg_pos, le_of_lt harg_lt⟩ ⟨le_of_lt Real.pi_pos, le_rfl⟩ harg_lt
      rw [Real.cos_pi] at hlt
      linarith
    · rintro ⟨k, rfl⟩
      have hk : ((k + k) / 2 : ℕ) = k := by omega
      rw [hk]
      have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
      have harg : 2 * π * (k : ℝ) / ((k + k : ℕ) : ℝ) = π := by
        push_cast; field_simp; ring
      rw [harg, Real.cos_pi]
  · -- cubeB n ⊆ [-1, 1]^m
    intro u hu i
    have hi := hu i
    refine ⟨?_, ?_⟩
    · calc (-1 : ℝ) ≤ cosNode n (n / 2) := Real.neg_one_le_cos _
        _ ≤ cosNode n (n / 2 - i.1) := hcos_anti _ _ (by omega) le_rfl
        _ ≤ u i := hi.1
    · calc u i ≤ cosNode n (n / 2 - i.1 - 1) := hi.2
        _ ≤ cosNode n 0 := hcos_anti 0 _ (Nat.zero_le _) (by omega)
        _ = 1 := by unfold cosNode; simp

/-! ## Section 3: Evaluation of `T(n)` at `U_n`, `def_il_unity`, and Lemma II.2.1 -/

lemma aeval_theta_pow_ofCoeffs {n : ℕ} (hn : 2 ≤ n) (r : ℕ) (c : Fin (n / 2) → ℝ) :
    aeval (theta n ^ r) (ofCoeffs n c) =
      ((∑ i : Fin (n / 2), 2 * c i * Real.cos (2 * π * r * (i.1 + 1 : ℕ) / n) : ℝ) : ℂ) := by
  unfold ofCoeffs sigmaBasis
  rw [map_sum]
  push_cast
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, aeval_C, map_add, map_pow, map_pow, aeval_X,
      theta_pow_add_conj (by omega) (by omega)]
  change ((c i : ℂ) * ((2 * Real.cos (2 * π * ↑r * ↑(i.1 + 1) / ↑n) : ℝ) : ℂ)) = _
  push_cast
  ring

lemma aeval_theta_pow_im_eq_zero {n : ℕ} (hn : 2 ≤ n) (r : ℕ) {p : ℝ[X]} (hp : p ∈ Tspace n) :
    (aeval (theta n ^ r) p).im = 0 := by
  rw [← ofCoeffs_toCoeffs hp, aeval_theta_pow_ofCoeffs hn r]
  exact Complex.ofReal_im _

lemma interlaceFun_ofCoeffs {n : ℕ} (hn : 2 ≤ n) (r : ℕ) (c : Fin (n / 2) → ℝ) :
    interlaceFun n r (ofCoeffs n c) =
      - ∑ i : Fin (n / 2), c i * Real.cos (2 * π * r * (i.1 + 1 : ℕ) / n) := by
  unfold interlaceFun
  rw [aeval_theta_pow_ofCoeffs hn r, Complex.ofReal_re]
  have h2 : ∑ i : Fin (n / 2), 2 * c i * Real.cos (2 * π * r * (i.1 + 1 : ℕ) / n) =
      2 * ∑ i : Fin (n / 2), c i * Real.cos (2 * π * r * (i.1 + 1 : ℕ) / n) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
  rw [h2]; ring

lemma interlaceFun_symm {n r : ℕ} (hn : 2 ≤ n) (hr : r ≤ n) {p : ℝ[X]} (hp : p ∈ Tspace n) :
    interlaceFun n (n - r) p = interlaceFun n r p := by
  rw [← ofCoeffs_toCoeffs hp, interlaceFun_ofCoeffs hn (n - r), interlaceFun_ofCoeffs hn r]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsub : ((n - r : ℕ) : ℝ) = (n : ℝ) - (r : ℝ) := Nat.cast_sub hr
  have harg : 2 * π * ((n - r : ℕ) : ℝ) * ((i.1 + 1 : ℕ) : ℝ) / (n : ℝ) =
      ((i.1 + 1 : ℕ) : ℝ) * (2 * π) - 2 * π * (r : ℝ) * ((i.1 + 1 : ℕ) : ℝ) / (n : ℝ) := by
    rw [hsub]; field_simp
  rw [harg, Real.cos_sub]
  have hsin0 : Real.sin (((i.1 + 1 : ℕ) : ℝ) * (2 * π)) = 0 := by
    rw [show ((i.1 + 1 : ℕ) : ℝ) * (2 * π) = ((2 * (i.1 + 1) : ℕ) : ℝ) * π by push_cast; ring]
    exact Real.sin_nat_mul_pi _
  have hcos1 : Real.cos (((i.1 + 1 : ℕ) : ℝ) * (2 * π)) = 1 := by
    rw [show ((i.1 + 1 : ℕ) : ℝ) * (2 * π) = ((2 * (i.1 + 1) : ℕ) : ℝ) * π by push_cast; ring,
        Real.cos_nat_mul_pi]
    simp
  rw [hsin0, hcos1]; ring

/-- Theorem 5 (Definition 6): `I_r(p)` is real for `p ∈ T(n)`, and
`il(p) = ½ max_{ω ∈ U_n} (-p(ω))`. -/
theorem def_il_unity (n : ℕ) (hn : 2 ≤ n) (p : ℝ[X]) (hp : p ∈ Tspace n) :
    (∀ r : ℕ, (aeval (theta n ^ r) p).im = 0) ∧
      IsGreatest {x : ℝ | ∃ ω ∈ unityRoots n, x = (1 / 2) * (-(aeval ω p).re)} (il n p) := by
  refine ⟨fun r => aeval_theta_pow_im_eq_zero hn r hp, ?_, ?_⟩
  · -- il n p belongs to the set
    obtain ⟨r, hr, hreq⟩ :=
      Finset.exists_mem_eq_sup' (s := Finset.range (n / 2 + 1)) Finset.nonempty_range_add_one
        (fun r => interlaceFun n r p)
    rw [Finset.mem_range] at hr
    have hrn : r < n := by omega
    refine ⟨theta n ^ r, ⟨r, hrn, rfl⟩, ?_⟩
    rw [il, hreq, interlaceFun]; ring
  · -- il n p is an upper bound
    rintro x ⟨ω, ⟨r, hr, rfl⟩, rfl⟩
    have hx : (1 / 2) * -(aeval (theta n ^ r) p).re = interlaceFun n r p := by
      unfold interlaceFun; ring
    rw [hx]
    by_cases hle : r ≤ n / 2
    · exact Finset.le_sup' (fun k => interlaceFun n k p) (Finset.mem_range.mpr (by omega))
    · rw [← interlaceFun_symm hn (le_of_lt hr) hp]
      exact Finset.le_sup' (fun k => interlaceFun n k p) (Finset.mem_range.mpr (by omega))

/-! ## Section 4: Lemma II.2.1 (`il > 0`, positive homogeneity, compactness of `Istar`, `IstarBdry`) -/

lemma interlaceFun_zero (n r : ℕ) : interlaceFun n r 0 = 0 := by
  unfold interlaceFun; simp

lemma il_zero (n : ℕ) : il n 0 = 0 := by
  unfold il
  apply le_antisymm
  · exact Finset.sup'_le _ _ fun r _ => by rw [interlaceFun_zero]
  · calc (0 : ℝ) = interlaceFun n 0 0 := (interlaceFun_zero n 0).symm
      _ ≤ _ := Finset.le_sup' (fun r => interlaceFun n r 0) (Finset.mem_range.mpr (by omega))

lemma interlaceFun_C_mul (n r : ℕ) (c : ℝ) (p : ℝ[X]) :
    interlaceFun n r (C c * p) = c * interlaceFun n r p := by
  unfold interlaceFun
  rw [map_mul, aeval_C]
  change -(1 / 2) * (((c : ℂ) * aeval (theta n ^ r) p).re) = _
  rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
  ring

lemma il_C_mul_pos (n : ℕ) {c : ℝ} (hc : 0 < c) (p : ℝ[X]) :
    il n (C c * p) = c * il n p := by
  unfold il
  apply le_antisymm
  · refine Finset.sup'_le _ _ fun r hr => ?_
    rw [interlaceFun_C_mul]
    exact mul_le_mul_of_nonneg_left (Finset.le_sup' (fun k => interlaceFun n k p) hr) (le_of_lt hc)
  · obtain ⟨r, hr, hreq⟩ :=
      Finset.exists_mem_eq_sup' Finset.nonempty_range_add_one (fun k => interlaceFun n k p)
    rw [hreq, ← interlaceFun_C_mul]
    exact Finset.le_sup' (fun k => interlaceFun n k (C c * p)) hr

lemma interlaceFun_add (n r : ℕ) (p q : ℝ[X]) :
    interlaceFun n r (p + q) = interlaceFun n r p + interlaceFun n r q := by
  unfold interlaceFun; simp; ring

lemma il_add_le (n : ℕ) (p q : ℝ[X]) : il n (p + q) ≤ il n p + il n q := by
  unfold il
  refine Finset.sup'_le _ _ fun r hr => ?_
  rw [interlaceFun_add]
  exact add_le_add (Finset.le_sup' (fun k => interlaceFun n k p) hr)
    (Finset.le_sup' (fun k => interlaceFun n k q) hr)

lemma theta_pow_ne_one {n j : ℕ} (hj1 : 1 ≤ j) (hj2 : j < n) : theta n ^ j ≠ 1 := by
  intro heq
  rw [theta_pow_eq, Complex.exp_eq_one_iff] at heq
  rcases heq with ⟨k, hk⟩
  have him := congr_arg Complex.im hk
  simp only [Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im, mul_one, mul_zero, add_zero, zero_mul, sub_zero, Complex.intCast_re,
    Complex.intCast_im, Complex.re_ofNat, Complex.im_ofNat] at him
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hpi : (π : ℝ) ≠ 0 := Real.pi_ne_zero
  have hkn_real : (j : ℝ) = (k : ℝ) * (n : ℝ) := by
    have h1 : (j : ℝ) / (n : ℝ) = (k : ℝ) := by
      have : 2 * π * ((j : ℝ) / (n : ℝ)) = 2 * π * (k : ℝ) := by linear_combination him
      exact mul_left_cancel₀ (mul_ne_zero two_ne_zero hpi) this
    exact (div_eq_iff hn').mp h1
  have hkn_int : (j : ℤ) = k * (n : ℤ) := by exact_mod_cast hkn_real
  have hk_pos : 0 < k := by nlinarith
  have : (n : ℤ) ≤ k * (n : ℤ) := by nlinarith
  omega

lemma sum_theta_pow_eq_zero {n j : ℕ} (hj1 : 1 ≤ j) (hj2 : j < n) :
    ∑ r ∈ Finset.range n, (theta n ^ r) ^ j = 0 := by
  have hre : ∀ r, (theta n ^ r) ^ j = (theta n ^ j) ^ r := fun r => by
    rw [← pow_mul, ← pow_mul, mul_comm]
  simp_rw [hre]
  rw [geom_sum_eq (theta_pow_ne_one hj1 hj2), ← pow_mul, mul_comm j n, pow_mul,
      theta_pow_n (by omega), one_pow, sub_self, zero_div]

lemma sum_aeval_unityRoots_eq_zero {n : ℕ} (_hn : 2 ≤ n) {p : ℝ[X]} (hp : p ∈ Tspace n) :
    ∑ r ∈ Finset.range n, aeval (theta n ^ r) p = 0 := by
  have hp_eq : p = ∑ j ∈ Finset.Ioo 0 n, C (p.coeff j) * X ^ j := by
    ext k
    rw [Polynomial.finsetSum_coeff]
    simp only [coeff_C_mul, coeff_X_pow]
    by_cases hk : k ∈ Finset.Ioo 0 n
    · rw [Finset.sum_eq_single k]
      · simp
      · intro b _ hbk; rw [ite_eq_right_iff.mpr (fun h => absurd h.symm hbk), mul_zero]
      · intro hk'; exact absurd hk hk'
    · rw [Finset.sum_eq_zero]
      · simp only [Finset.mem_Ioo, not_and_or, not_lt] at hk
        rcases hk with h0 | hge
        · have : k = 0 := by omega
          subst this; exact Tspace_coeff_zero hp
        · exact Tspace_coeff_eq_zero_of_ge hp hge
      · intro b hb
        have hbk : k ≠ b := fun h => hk (h ▸ hb)
        rw [ite_eq_right_iff.mpr (fun h => absurd h hbk), mul_zero]
  rw [hp_eq]
  simp_rw [map_sum, map_mul, aeval_C, map_pow, aeval_X]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun j hj => ?_
  rw [Finset.mem_Ioo] at hj
  rw [← Finset.mul_sum, sum_theta_pow_eq_zero hj.1 hj.2, mul_zero]

lemma theta_pow_injOn {n : ℕ} (_hn : 0 < n) :
    Set.InjOn (fun r : ℕ => theta n ^ r) (Finset.range n : Set ℕ) := by
  have haux : ∀ x y : ℕ, x < n → y < n → x ≤ y → theta n ^ x = theta n ^ y → x = y := by
    intro x y hx hy hle hxy
    by_contra hne
    have hpow : theta n ^ (y - x) = 1 := by
      have hmul : theta n ^ x * theta n ^ (y - x) = theta n ^ x * 1 := by
        rw [← pow_add, Nat.add_sub_of_le hle, mul_one, hxy]
      have hx0 : theta n ^ x ≠ 0 := by
        intro hz; have := congr_arg norm hz; rw [theta_pow_norm, norm_zero] at this; norm_num at this
      exact mul_left_cancel₀ hx0 hmul
    exact theta_pow_ne_one (by omega) (by omega) hpow
  intro a ha b hb hab
  simp only [Finset.coe_range, Set.mem_Iio] at ha hb
  rcases le_total a b with hle | hle
  · exact haux a b ha hb hle hab
  · exact (haux b a hb ha hle hab.symm).symm

/-- Lemma II.2.1 (part 1): `il(p) > 0` for every `p ∈ T(n) \ {0}`. -/
lemma il_pos_of_ne_zero {n : ℕ} (hn : 2 ≤ n) {p : ℝ[X]} (hp : p ∈ Tspace n) (hp0 : p ≠ 0) :
    0 < il n p := by
  by_contra hle
  push Not at hle
  have hge : ∀ r ∈ Finset.range n, 0 ≤ (aeval (theta n ^ r) p).re := by
    intro r hr
    rw [Finset.mem_range] at hr
    have hI : interlaceFun n r p ≤ il n p := by
      have h := (def_il_unity n hn p hp).2.2
      have hmem : (1 / 2) * -(aeval (theta n ^ r) p).re ∈
          {x : ℝ | ∃ ω ∈ unityRoots n, x = (1 / 2) * -(aeval ω p).re} :=
        ⟨theta n ^ r, ⟨r, hr, rfl⟩, rfl⟩
      have hle' := h hmem
      unfold interlaceFun; linarith
    unfold interlaceFun at hI
    linarith
  have hsum : ∑ r ∈ Finset.range n, (aeval (theta n ^ r) p).re = 0 := by
    have h0 := congr_arg Complex.re (sum_aeval_unityRoots_eq_zero hn hp)
    simpa using h0
  have hall_re : ∀ r ∈ Finset.range n, (aeval (theta n ^ r) p).re = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg hge).mp hsum
  have hall : ∀ r ∈ Finset.range n, aeval (theta n ^ r) p = 0 := by
    intro r hr
    apply Complex.ext
    · exact hall_re r hr
    · exact aeval_theta_pow_im_eq_zero hn r hp
  set pc : ℂ[X] := p.map (algebraMap ℝ ℂ)
  have hpc0 : pc ≠ 0 := by
    intro h; exact hp0 ((Polynomial.map_eq_zero_iff (algebraMap ℝ ℂ).injective).mp h)
  have hroots_sub : (Finset.range n).image (fun r => theta n ^ r) ⊆ pc.roots.toFinset := by
    intro z hz
    rw [Finset.mem_image] at hz
    rcases hz with ⟨r, hr, rfl⟩
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hpc0, Polynomial.IsRoot]
    have heval : pc.eval (theta n ^ r) = aeval (theta n ^ r) p := by
      dsimp only [pc]
      rw [Polynomial.eval_map, Polynomial.aeval_def]
    rw [heval]
    exact hall r hr
  have hcard1 : ((Finset.range n).image (fun r => theta n ^ r)).card = n := by
    rw [Finset.card_image_of_injOn (theta_pow_injOn (by omega)), Finset.card_range]
  have hcard2 : pc.roots.toFinset.card ≤ pc.natDegree :=
    le_trans (Multiset.toFinset_card_le _) (Polynomial.card_roots' pc)
  have hdeg : pc.natDegree < n := by
    rw [Polynomial.natDegree_map_eq_of_injective (algebraMap ℝ ℂ).injective]
    exact Tspace_natDegree_lt (by omega) hp
  have hle_card := Finset.card_le_card hroots_sub
  omega

private lemma continuous_finset_sup' {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) (hs : s.Nonempty) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun a => s.sup' hs (fun i => f i a)) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact absurd hs Finset.not_nonempty_empty
  | insert x s hx ih =>
    by_cases hs' : s.Nonempty
    · have heq : (fun a => (insert x s).sup' hs (fun i => f i a)) =
          fun a => max (f x a) (s.sup' hs' (fun i => f i a)) := by
        funext a; exact Finset.sup'_insert hs' (fun i => f i a)
      rw [heq]
      exact (hf x (Finset.mem_insert_self x s)).max
        (ih hs' fun i hi => hf i (Finset.mem_insert_of_mem hi))
    · rw [Finset.not_nonempty_iff_eq_empty] at hs'
      subst hs'
      simpa using hf x (Finset.mem_insert_self x ∅)

lemma continuous_il_ofCoeffs {n : ℕ} (hn : 2 ≤ n) :
    Continuous (fun c : Fin (n / 2) → ℝ => il n (ofCoeffs n c)) := by
  have hterm : ∀ r : ℕ, Continuous (fun c : Fin (n / 2) → ℝ => interlaceFun n r (ofCoeffs n c)) := by
    intro r
    simp_rw [interlaceFun_ofCoeffs hn r]
    refine Continuous.neg (continuous_finsetSum _ fun i _ => ?_)
    exact (continuous_apply i).mul continuous_const
  unfold il
  exact continuous_finset_sup' _ Finset.nonempty_range_add_one
    (fun r c => interlaceFun n r (ofCoeffs n c)) (fun r _ => hterm r)

/-- Lemma II.2.1 (part 2): `∂Î* = {p ∈ T(n) : il(p) = 1}` in `σ`-coordinates. -/
lemma frontier_Istar_eq {n : ℕ} (hn : 2 ≤ n) :
    frontier (ofCoeffs n ⁻¹' Istar n) = {c : Fin (n / 2) → ℝ | il n (ofCoeffs n c) = 1} := by
  have hpre : ofCoeffs n ⁻¹' Istar n = {c | il n (ofCoeffs n c) ≤ 1} := by
    ext c; simp [Istar, ofCoeffs_mem_Tspace]
  rw [hpre]
  have hcont := continuous_il_ofCoeffs hn
  have hclosed : IsClosed {c : Fin (n / 2) → ℝ | il n (ofCoeffs n c) ≤ 1} :=
    isClosed_le hcont continuous_const
  have hopen : IsOpen {c : Fin (n / 2) → ℝ | il n (ofCoeffs n c) < 1} :=
    isOpen_lt hcont continuous_const
  ext c
  rw [frontier, hclosed.closure_eq, Set.mem_sdiff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hle, hnotint⟩
    by_contra hne
    have hlt : il n (ofCoeffs n c) < 1 := lt_of_le_of_ne hle hne
    have hsub : {d : Fin (n / 2) → ℝ | il n (ofCoeffs n d) < 1} ⊆
        {d : Fin (n / 2) → ℝ | il n (ofCoeffs n d) ≤ 1} := fun d (hd : il n (ofCoeffs n d) < 1) =>
      show il n (ofCoeffs n d) ≤ 1 from le_of_lt hd
    exact hnotint (interior_maximal hsub hopen hlt)
  · intro (heq : il n (ofCoeffs n c) = 1)
    refine ⟨le_of_eq heq, ?_⟩
    intro hint
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior c hint
    have hc0 : c ≠ 0 := by
      rintro rfl; rw [ofCoeffs_zero, il_zero] at heq; norm_num at heq
    have hnorm : 0 < ‖c‖ := norm_pos_iff.mpr hc0
    set t : ℝ := ε / (2 * ‖c‖)
    have ht : 0 < t := by positivity
    set c' : Fin (n / 2) → ℝ := (1 + t) • c
    have hdist : c' ∈ Metric.ball c ε := by
      rw [Metric.mem_ball, dist_eq_norm]
      have hsub : c' - c = t • c := by
        show (1 + t) • c - c = t • c
        rw [add_smul, one_smul, add_sub_cancel_left]
      rw [hsub, norm_smul, Real.norm_of_nonneg (le_of_lt ht)]
      dsimp only [t]
      have : ε / (2 * ‖c‖) * ‖c‖ = ε / 2 := by field_simp
      linarith
    have hmem : il n (ofCoeffs n c') ≤ 1 := by
      have h := interior_subset (hball hdist)
      exact h
    have hil' : il n (ofCoeffs n c') = (1 + t) * il n (ofCoeffs n c) := by
      rw [ofCoeffs_smul, il_C_mul_pos n (by linarith)]
    rw [hil', heq, mul_one] at hmem
    linarith

lemma IstarBdry_eq {n : ℕ} (hn : 2 ≤ n) :
    IstarBdry n = {p | p ∈ Tspace n ∧ il n p = 1} := by
  unfold IstarBdry
  rw [frontier_Istar_eq hn]
  ext p
  simp only [Set.mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨c, hc, rfl⟩
    exact ⟨ofCoeffs_mem_Tspace n c, hc⟩
  · rintro ⟨hp, hil⟩
    exact ⟨toCoeffs n p, by rwa [ofCoeffs_toCoeffs hp], ofCoeffs_toCoeffs hp⟩

lemma isCompact_preimage_Istar {n : ℕ} (hn : 2 ≤ n) :
    IsCompact (ofCoeffs n ⁻¹' Istar n) := by
  have hpre : ofCoeffs n ⁻¹' Istar n = {c | il n (ofCoeffs n c) ≤ 1} := by
    ext c; simp [Istar, ofCoeffs_mem_Tspace]
  rw [hpre]
  have hcont := continuous_il_ofCoeffs hn
  have hclosed : IsClosed {c : Fin (n / 2) → ℝ | il n (ofCoeffs n c) ≤ 1} :=
    isClosed_le hcont continuous_const
  have hm : 0 < n / 2 := by omega
  let e0 : Fin (n / 2) → ℝ := fun i => if i = ⟨0, hm⟩ then 1 else 0
  have he0_norm : ‖e0‖ = 1 := by
    rw [Pi.norm_def]
    have hle : Finset.univ.sup (fun i : Fin (n / 2) => ‖e0 i‖₊) = 1 := by
      apply le_antisymm
      · refine Finset.sup_le fun i _ => ?_
        dsimp only [e0]; split_ifs <;> simp
      · calc (1 : NNReal) = ‖e0 ⟨0, hm⟩‖₊ := by simp [e0]
          _ ≤ Finset.univ.sup (fun i : Fin (n / 2) => ‖e0 i‖₊) :=
            Finset.le_sup (f := fun i : Fin (n / 2) => ‖e0 i‖₊) (Finset.mem_univ _)
    exact_mod_cast hle
  have hsphere_ne : (Metric.sphere (0 : Fin (n / 2) → ℝ) 1).Nonempty :=
    ⟨e0, by rw [Metric.mem_sphere, dist_zero_right]; exact he0_norm⟩
  have hsphere_comp : IsCompact (Metric.sphere (0 : Fin (n / 2) → ℝ) 1) := isCompact_sphere 0 1
  obtain ⟨c0, hc0_mem, hc0_min⟩ := hsphere_comp.exists_isMinOn hsphere_ne hcont.continuousOn
  have hc0_norm : ‖c0‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hc0_mem
  have hc0_ne : c0 ≠ 0 := by intro h; rw [h, norm_zero] at hc0_norm; norm_num at hc0_norm
  have hmin_pos : 0 < il n (ofCoeffs n c0) :=
    il_pos_of_ne_zero hn (ofCoeffs_mem_Tspace n c0) (fun h => hc0_ne ((ofCoeffs_eq_zero_iff n c0).mp h))
  set δ : ℝ := il n (ofCoeffs n c0)
  have hsub : {c : Fin (n / 2) → ℝ | il n (ofCoeffs n c) ≤ 1} ⊆ Metric.closedBall 0 (1 / δ) := by
    intro c (hc : il n (ofCoeffs n c) ≤ 1)
    rw [Metric.mem_closedBall, dist_zero_right]
    by_cases hc0' : c = 0
    · rw [hc0', norm_zero]; positivity
    · have hcn : 0 < ‖c‖ := norm_pos_iff.mpr hc0'
      have hu_mem : ‖c‖⁻¹ • c ∈ Metric.sphere (0 : Fin (n / 2) → ℝ) 1 := by
        rw [Metric.mem_sphere, dist_zero_right, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (ne_of_gt hcn)]
      have hge : δ ≤ il n (ofCoeffs n (‖c‖⁻¹ • c)) := hc0_min hu_mem
      rw [ofCoeffs_smul, il_C_mul_pos n (inv_pos.mpr hcn)] at hge
      have h1 : δ * ‖c‖ ≤ il n (ofCoeffs n c) := by
        have := mul_le_mul_of_nonneg_right hge (le_of_lt hcn)
        rwa [inv_mul_eq_div, div_mul_cancel₀ _ (ne_of_gt hcn)] at this
      exact (le_div_iff₀ hmin_pos).mpr (by nlinarith)
  exact (isCompact_closedBall (0 : Fin (n / 2) → ℝ) (1 / δ)).of_isClosed_subset hclosed hsub

end MandelRobinsBoundingErrorAndExactness
