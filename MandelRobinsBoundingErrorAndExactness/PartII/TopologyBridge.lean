/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import MandelRobinsBoundingErrorAndExactness.Defs
public import MandelRobinsBoundingErrorAndExactness.Core.BasicDefs
public import MandelRobinsBoundingErrorAndExactness.Core.CircleAndCube
public import MandelRobinsBoundingErrorAndExactness.PartII.Exactness
public import MandelRobinsBoundingErrorAndExactness.PartII.Rational
public import MandelRobinsBoundingErrorAndExactness.PartII.HomotopyUtils
public import MandelRobinsBoundingErrorAndExactness.PartII.IndPath
public import MandelRobinsBoundingErrorAndExactness.PartII.SphereDegree
public import MandelRobinsBoundingErrorAndExactness.PartII.CubicalNerve

/-!
# Part II Topology Bridge: Theorems II.3(a)–(b) and II.4(c)

Connects the radial cone geometry of `exactPunct n`, `exactConePunct n j`, and
`certCone n j \ {0}` in `σ`-coordinates `Fin (n / 2) → ℝ` via `thm_II_1` and `thm_II_2_b`
to the cubical nerve / collar-gluing homotopy classification of `exactSubcomplex n` and
`exactSubcomplexSlice n j` in `PartII/CubicalNerve.lean`, proving:
- `thm_II_3_a` and `thm_II_3_a_connected`
- `thm_II_3_b_boundary_cones`, `thm_II_3_b_odd_last`, `thm_II_3_b_middle`,
  `thm_II_3_b_types`, `thm_II_3_b_connected`
- `thm_II_4_c_five_seven` and `thm_II_4_c`
-/

set_option autoImplicit false

open Polynomial Real Filter Topology Set
open scoped BigOperators

namespace MandelRobinsBoundingErrorAndExactness

open PartII

public section

noncomputable section

/-! ## Section 1: Positive cones and radial homeomorphisms to `∂Î* × (0, ∞)` -/

private lemma mem_IstarBdry_iff {n : ℕ} (hn : 2 ≤ n) {p : ℝ[X]} :
    p ∈ IstarBdry n ↔ p ∈ Tspace n ∧ il n p = 1 := by
  rw [IstarBdry_eq hn]; rfl

private lemma certCone_C_mul_pos_tb {n j : ℕ} {p : ℝ[X]} {c : ℝ} (hc : 0 < c)
    (hp : p ∈ certCone n j) : C c * p ∈ certCone n j := by
  refine ⟨Tspace_C_mul c hp.1, ?_⟩
  rw [il_C_mul_pos n hc p, ← hp.2]
  unfold interlaceFun
  rw [map_mul, aeval_C, Complex.coe_algebraMap, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  ring

private lemma hyperplaneH_C_mul_pos_tb {n r : ℕ} {p : ℝ[X]} {c : ℝ}
    (hp : p ∈ hyperplaneH n r) : C c * p ∈ hyperplaneH n r := by
  rcases hp with ⟨v, rfl, hsum⟩
  refine ⟨c • v, (ofCoeffs_smul n c v).symm, ?_⟩
  have hfac : (∑ i : Fin (n / 2), (c • v) i * ((n : ℝ) - 2 * ((i.1 : ℝ) + 1)) *
      Real.sin (2 * π * r * ((i.1 : ℝ) + 1) / n)) =
      c * ∑ i : Fin (n / 2), v i * ((n : ℝ) - 2 * ((i.1 : ℝ) + 1)) *
        Real.sin (2 * π * r * ((i.1 : ℝ) + 1) / n) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Pi.smul_apply, smul_eq_mul]; ring
  rw [hfac, hsum, mul_zero]

/-- Radial homeomorphism `ofCoeffs⁻¹(K \ {0}) ≃ₜ ofCoeffs⁻¹(K ∩ ∂Î*) × (0, ∞)` for any
positive cone `K ⊆ ℝ[X]`. -/
private def conePunctHomeoBdryProd (n : ℕ) (hn : 2 ≤ n) (K : Set ℝ[X])
    (hcone : ∀ p ∈ K, ∀ c : ℝ, 0 < c → C c * p ∈ K) :
    ↥(ofCoeffs n ⁻¹' (K \ {0})) ≃ₜ
      (↥(ofCoeffs n ⁻¹' (K ∩ IstarBdry n)) × ↥(Set.Ioi (0 : ℝ))) where
  toFun x :=
    let t := il n (ofCoeffs n x.1)
    have ht : 0 < t := il_pos_of_ne_zero hn (ofCoeffs_mem_Tspace n x.1) x.2.2
    have hK : ofCoeffs n (t⁻¹ • x.1) ∈ K := by
      rw [ofCoeffs_smul]; exact hcone _ x.2.1 _ (inv_pos.mpr ht)
    have hB : ofCoeffs n (t⁻¹ • x.1) ∈ IstarBdry n := by
      rw [mem_IstarBdry_iff hn]
      refine ⟨ofCoeffs_mem_Tspace n _, ?_⟩
      rw [ofCoeffs_smul, il_C_mul_pos n (inv_pos.mpr ht), inv_mul_cancel₀ (ne_of_gt ht)]
    (⟨t⁻¹ • x.1, hK, hB⟩, ⟨t, ht⟩)
  invFun y :=
    have ht : 0 < y.2.1 := y.2.2
    have hil1 : il n (ofCoeffs n y.1.1) = 1 := ((mem_IstarBdry_iff hn).mp y.1.2.2).2
    have hK : ofCoeffs n (y.2.1 • y.1.1) ∈ K := by
      rw [ofCoeffs_smul]; exact hcone _ y.1.2.1 _ ht
    have hne : ofCoeffs n (y.2.1 • y.1.1) ≠ 0 := by
      intro h0
      have hil0 : il n (ofCoeffs n (y.2.1 • y.1.1)) = 0 := by rw [h0, il_zero]
      rw [ofCoeffs_smul, il_C_mul_pos n ht, hil1, mul_one] at hil0
      linarith
    ⟨y.2.1 • y.1.1, hK, hne⟩
  left_inv x := by
    apply Subtype.ext
    dsimp only
    exact smul_inv_smul₀ (ne_of_gt (il_pos_of_ne_zero hn (ofCoeffs_mem_Tspace n x.1) x.2.2)) x.1
  right_inv y := by
    have ht : 0 < y.2.1 := y.2.2
    have hil1 : il n (ofCoeffs n y.1.1) = 1 := ((mem_IstarBdry_iff hn).mp y.1.2.2).2
    have hil_tc : il n (ofCoeffs n (y.2.1 • y.1.1)) = y.2.1 := by
      rw [ofCoeffs_smul, il_C_mul_pos n ht, hil1, mul_one]
    apply Prod.ext
    · apply Subtype.ext; dsimp only; rw [hil_tc, inv_smul_smul₀ (ne_of_gt ht)]
    · apply Subtype.ext; dsimp only; exact hil_tc
  continuous_toFun := by
    have h_il : Continuous (fun x : ↥(ofCoeffs n ⁻¹' (K \ {0})) => il n (ofCoeffs n x.1)) :=
      (continuous_il_ofCoeffs hn).comp continuous_subtype_val
    have h_inv : Continuous (fun x : ↥(ofCoeffs n ⁻¹' (K \ {0})) => (il n (ofCoeffs n x.1))⁻¹) :=
      h_il.inv₀ fun x => ne_of_gt (il_pos_of_ne_zero hn (ofCoeffs_mem_Tspace n x.1) x.2.2)
    exact Continuous.prodMk
      ((h_inv.smul continuous_subtype_val).subtype_mk _)
      (h_il.subtype_mk _)
  continuous_invFun :=
    ((continuous_subtype_val.comp continuous_snd).smul
      (continuous_subtype_val.comp continuous_fst)).subtype_mk _

/-- Projection `X × (0, ∞) ≃ₕ X` via straight-line radial deformation to `1 ∈ (0, ∞)`. -/
private def prodIoiHomotopyEquiv (X : Type*) [TopologicalSpace X] :
    ContinuousMap.HomotopyEquiv (X × ↥(Set.Ioi (0 : ℝ))) X where
  toFun := ContinuousMap.fst
  invFun := ⟨fun x => (x, ⟨1, one_pos⟩), continuous_id.prodMk continuous_const⟩
  left_inv := by
    refine ⟨{
      toFun := fun p =>
        (p.2.1, ⟨(1 - (p.1 : ℝ)) * 1 + (p.1 : ℝ) * p.2.2.1, by
          have hs0 : 0 ≤ (p.1 : ℝ) := p.1.2.1
          have hs1 : (p.1 : ℝ) ≤ 1 := p.1.2.2
          have ht : 0 < p.2.2.1 := p.2.2.2
          by_cases h0 : (p.1 : ℝ) = 0
          · change 0 < _; rw [h0]; norm_num
          · have hpos : 0 < (p.1 : ℝ) := lt_of_le_of_ne hs0 (Ne.symm h0)
            have h1 : 0 ≤ 1 - (p.1 : ℝ) := sub_nonneg.mpr hs1
            change 0 < _; positivity⟩)
      continuous_toFun := by
        refine Continuous.prodMk (continuous_fst.comp continuous_snd) (Continuous.subtype_mk ?_ _)
        have hc1 : Continuous (fun p : unitInterval × (X × ↥(Set.Ioi (0 : ℝ))) => (p.1 : ℝ)) :=
          continuous_subtype_val.comp continuous_fst
        have hc2 : Continuous (fun p : unitInterval × (X × ↥(Set.Ioi (0 : ℝ))) => p.2.2.1) :=
          continuous_subtype_val.comp (continuous_snd.comp continuous_snd)
        exact ((continuous_const.sub hc1).mul continuous_const).add (hc1.mul hc2)
      map_zero_left := fun ⟨x, t⟩ => by
        apply Prod.ext
        · rfl
        · apply Subtype.ext; simp
      map_one_left := fun ⟨x, t⟩ => by
        apply Prod.ext
        · rfl
        · apply Subtype.ext; simp
    }⟩
  right_inv := ⟨ContinuousMap.Homotopy.refl _⟩

private lemma contractibleSpace_Ioi_zero : ContractibleSpace ↥(Set.Ioi (0 : ℝ)) := by
  refine ⟨⟨{
    toFun := ⟨fun _ => (), continuous_const⟩
    invFun := ⟨fun _ => ⟨1, one_pos⟩, continuous_const⟩
    left_inv := ⟨{
      toFun := fun p =>
        ⟨(1 - (p.1 : ℝ)) * 1 + (p.1 : ℝ) * p.2.1, by
          have hs0 : 0 ≤ (p.1 : ℝ) := p.1.2.1
          have hs1 : (p.1 : ℝ) ≤ 1 := p.1.2.2
          have ht : 0 < p.2.1 := p.2.2
          by_cases h0 : (p.1 : ℝ) = 0
          · change 0 < _; rw [h0]; norm_num
          · have hpos : 0 < (p.1 : ℝ) := lt_of_le_of_ne hs0 (Ne.symm h0)
            have h1 : 0 ≤ 1 - (p.1 : ℝ) := sub_nonneg.mpr hs1
            change 0 < _; positivity⟩
      continuous_toFun := by
        refine Continuous.subtype_mk ?_ _
        have hc1 : Continuous (fun p : unitInterval × ↥(Set.Ioi (0 : ℝ)) => (p.1 : ℝ)) :=
          continuous_subtype_val.comp continuous_fst
        have hc2 : Continuous (fun p : unitInterval × ↥(Set.Ioi (0 : ℝ)) => p.2.1) :=
          continuous_subtype_val.comp continuous_snd
        exact ((continuous_const.sub hc1).mul continuous_const).add (hc1.mul hc2)
      map_zero_left := fun x => Subtype.ext (by simp)
      map_one_left := fun x => Subtype.ext (by simp)
    }⟩
    right_inv := ⟨ContinuousMap.Homotopy.refl _⟩
  }⟩⟩

private lemma contractibleSpace_of_homotopyEquiv_tb {A B : Type*} [TopologicalSpace A]
    [TopologicalSpace B] (e : ContinuousMap.HomotopyEquiv A B) [ContractibleSpace B] :
    ContractibleSpace A :=
  ContractibleSpace.mk ((ContractibleSpace.hequiv_unit B).map fun eB => e.trans eB)

private def phiHomeo (n : ℕ) (hn : 2 ≤ n) :
    ↥(cubeB n) ≃ₜ ↥(ofCoeffs n ⁻¹' Istar n) :=
  Classical.choose (thm_II_1 n hn).2.1

private lemma phiHomeo_spec (n : ℕ) (hn : 2 ≤ n) (u : ↥(cubeB n)) :
    ofCoeffs n (phiHomeo n hn u).1 = Phi n u.1 :=
  Classical.choose_spec (thm_II_1 n hn).2.1 u

/-- Restricting the homeomorphism `cubeB n ≃ₜ ofCoeffs⁻¹(Î*)` from `thm_II_1` to any subset
`S_cube ⊆ cubeB n` matching `K ∩ ∂Î*` under `Φ`. -/
private def cubeSubsetHomeoBdry (n : ℕ) (hn : 2 ≤ n) (S_cube : Set (Fin (n / 2) → ℝ))
    (hS_sub : S_cube ⊆ cubeB n) (K : Set ℝ[X])
    (hmatch : ∀ u ∈ cubeB n, u ∈ S_cube ↔ Phi n u ∈ K ∩ IstarBdry n) :
    ↥S_cube ≃ₜ ↥(ofCoeffs n ⁻¹' (K ∩ IstarBdry n)) :=
  have hbdry_sub : ∀ c : Fin (n / 2) → ℝ, c ∈ ofCoeffs n ⁻¹' (K ∩ IstarBdry n) →
      c ∈ ofCoeffs n ⁻¹' Istar n := by
    intro c hc
    have hB := (mem_IstarBdry_iff hn).mp hc.2
    exact ⟨hB.1, le_of_eq hB.2⟩
  { toFun := fun u =>
      ⟨(phiHomeo n hn ⟨u.1, hS_sub u.2⟩).1, by
        change ofCoeffs n (phiHomeo n hn ⟨u.1, hS_sub u.2⟩).1 ∈ K ∩ IstarBdry n
        rw [phiHomeo_spec n hn ⟨u.1, hS_sub u.2⟩]
        exact (hmatch u.1 (hS_sub u.2)).mp u.2⟩
    invFun := fun c =>
      let uB : ↥(cubeB n) := (phiHomeo n hn).symm ⟨c.1, hbdry_sub c.1 c.2⟩
      ⟨uB.1, (hmatch uB.1 uB.2).mpr (by
        rw [← phiHomeo_spec n hn uB]
        have happ : phiHomeo n hn uB = ⟨c.1, hbdry_sub c.1 c.2⟩ := (phiHomeo n hn).apply_symm_apply _
        rw [happ]; exact c.2)⟩
    left_inv := fun u => by
      apply Subtype.ext
      have h1 : (⟨(phiHomeo n hn ⟨u.1, hS_sub u.2⟩).1, hbdry_sub _ (by
          change ofCoeffs n (phiHomeo n hn ⟨u.1, hS_sub u.2⟩).1 ∈ K ∩ IstarBdry n
          rw [phiHomeo_spec n hn ⟨u.1, hS_sub u.2⟩]; exact (hmatch u.1 (hS_sub u.2)).mp u.2)⟩ :
          ↥(ofCoeffs n ⁻¹' Istar n)) = phiHomeo n hn ⟨u.1, hS_sub u.2⟩ := Subtype.ext rfl
      change ((phiHomeo n hn).symm ⟨(phiHomeo n hn ⟨u.1, hS_sub u.2⟩).1, _⟩).1 = u.1
      rw [h1, (phiHomeo n hn).symm_apply_apply]
    right_inv := fun c => by
      apply Subtype.ext
      have h1 : (⟨((phiHomeo n hn).symm ⟨c.1, hbdry_sub c.1 c.2⟩).1,
          ((phiHomeo n hn).symm ⟨c.1, hbdry_sub c.1 c.2⟩).2⟩ :
          ↥(cubeB n)) = (phiHomeo n hn).symm ⟨c.1, hbdry_sub c.1 c.2⟩ := Subtype.ext rfl
      change (phiHomeo n hn ⟨((phiHomeo n hn).symm ⟨c.1, hbdry_sub c.1 c.2⟩).1, _⟩).1 = c.1
      rw [h1, (phiHomeo n hn).apply_symm_apply]
    continuous_toFun :=
      (continuous_subtype_val.comp ((phiHomeo n hn).continuous.comp
        (continuous_subtype_val.subtype_mk (fun u => hS_sub u.2)))).subtype_mk _
    continuous_invFun :=
      (continuous_subtype_val.comp ((phiHomeo n hn).symm.continuous.comp
        (continuous_subtype_val.subtype_mk (fun c => hbdry_sub c.1 c.2)))).subtype_mk _ }

/-- Combined radial + `Φ` homeomorphism `ofCoeffs⁻¹(K \ {0}) ≃ₜ S_cube × (0, ∞)`. -/
private def conePunctHomeoCubeProd (n : ℕ) (hn : 2 ≤ n) (S_cube : Set (Fin (n / 2) → ℝ))
    (hS_sub : S_cube ⊆ cubeB n) (K : Set ℝ[X])
    (hcone : ∀ p ∈ K, ∀ c : ℝ, 0 < c → C c * p ∈ K)
    (hmatch : ∀ u ∈ cubeB n, u ∈ S_cube ↔ Phi n u ∈ K ∩ IstarBdry n) :
    ↥(ofCoeffs n ⁻¹' (K \ {0})) ≃ₜ (↥S_cube × ↥(Set.Ioi (0 : ℝ))) :=
  (conePunctHomeoBdryProd n hn K hcone).trans
    ((cubeSubsetHomeoBdry n hn S_cube hS_sub K hmatch).symm.prodCongr (Homeomorph.refl _))

/-- Combined homotopy equivalence `ofCoeffs⁻¹(K \ {0}) ≃ₕ S_cube`. -/
private def conePunctHomotopyEquivCube (n : ℕ) (hn : 2 ≤ n) (S_cube : Set (Fin (n / 2) → ℝ))
    (hS_sub : S_cube ⊆ cubeB n) (K : Set ℝ[X])
    (hcone : ∀ p ∈ K, ∀ c : ℝ, 0 < c → C c * p ∈ K)
    (hmatch : ∀ u ∈ cubeB n, u ∈ S_cube ↔ Phi n u ∈ K ∩ IstarBdry n) :
    ContinuousMap.HomotopyEquiv ↥(ofCoeffs n ⁻¹' (K \ {0})) ↥S_cube :=
  (conePunctHomeoCubeProd n hn S_cube hS_sub K hcone hmatch).toHomotopyEquiv.trans
    (prodIoiHomotopyEquiv ↥S_cube)

/-! ## Section 2: Matching `exactSubcomplex` and `exactSubcomplexSlice` with `E(n)` and `E(n) ∩ C_j` -/

private lemma exactSubcomplex_match (n : ℕ) (hn : 2 ≤ n) :
    ∀ u ∈ cubeB n, u ∈ exactSubcomplex n ↔ Phi n u ∈ exactSet n ∩ IstarBdry n := by
  intro u huB
  have h2b := (thm_II_2_b n hn).2.2.1
  have hmem : u ∈ {u | u ∈ cubeB n ∧ Phi n u ∈ exactSet n ∩ IstarBdry n} ↔ u ∈ exactSubcomplex n := by
    rw [h2b]; rfl
  exact ⟨fun h => (hmem.mpr h).2, fun h => hmem.mp ⟨huB, h⟩⟩

private lemma exactSubcomplexSlice_subset_cubeB (n j : ℕ) :
    exactSubcomplexSlice n j ⊆ cubeB n := by
  intro u hu
  unfold exactSubcomplexSlice at hu
  split_ifs at hu with h1 h2 h3
  · exact hu.1
  · exact hu.1
  · exact exactSubcomplex_subset_cubeB n hu.1
  · exact exactSubcomplex_subset_cubeB n hu.1

private lemma exactSubcomplexSlice_match (n j : ℕ) (hn : 2 ≤ n) (hj : j ≤ n / 2) :
    ∀ u ∈ cubeB n, u ∈ exactSubcomplexSlice n j ↔
      Phi n u ∈ (exactSet n ∩ certCone n j) ∩ IstarBdry n := by
  intro u huB
  have hface := (thm_II_1 n hn).2.2.2.2 u huB
  have hex_m := exactSubcomplex_match n hn u huB
  have hC_iff : Phi n u ∈ IstarBdry n → (Phi n u ∈ certCone n j ↔ interlaceFun n j (Phi n u) = 1) := by
    intro hB
    have hB' := (mem_IstarBdry_iff hn).mp hB
    exact ⟨fun hC => hC.2.trans hB'.2, fun hI => ⟨hB'.1, hI.trans hB'.2.symm⟩⟩
  unfold exactSubcomplexSlice
  by_cases hj0 : j = 0
  · subst hj0
    simp only [↓reduceIte]
    constructor
    · intro hFm
      have hexB : Phi n u ∈ exactSet n ∩ IstarBdry n :=
        hex_m.mp (Or.inl (Or.inl hFm))
      exact ⟨⟨hexB.1, (hC_iff hexB.2).mpr (hface.1.mpr hFm.2)⟩, hexB.2⟩
    · rintro ⟨⟨_, hC0⟩, hB⟩
      exact ⟨huB, hface.1.mp ((hC_iff hB).mp hC0)⟩
  · simp only [hj0, ↓reduceIte]
    by_cases hjm : j = n / 2
    · subst hjm
      simp only [↓reduceIte]
      by_cases he : Even n
      · simp only [he, ↓reduceIte]
        have hcos : cosNode n (n / 2) = -1 := cosNode_half_of_even hn he
        constructor
        · intro hF0
          have hexB : Phi n u ∈ exactSet n ∩ IstarBdry n :=
            hex_m.mp (Or.inl (Or.inr ⟨he, hF0⟩))
          refine ⟨⟨hexB.1, (hC_iff hexB.2).mpr (hface.2.1.mpr ?_)⟩, hexB.2⟩
          rw [hcos]; exact hF0.2
        · rintro ⟨⟨_, hCm⟩, hB⟩
          refine ⟨huB, ?_⟩
          have := hface.2.1.mp ((hC_iff hB).mp hCm)
          rwa [hcos] at this
      · simp only [he, ↓reduceIte]
        constructor
        · rintro ⟨hsub, hcond⟩
          have hexB := hex_m.mp hsub
          exact ⟨⟨hexB.1, (hC_iff hexB.2).mpr (hface.2.1.mpr hcond)⟩, hexB.2⟩
        · rintro ⟨⟨hex, hCm⟩, hB⟩
          exact ⟨hex_m.mpr ⟨hex, hB⟩, hface.2.1.mp ((hC_iff hB).mp hCm)⟩
    · simp only [hjm, ↓reduceIte]
      have hj1 : 1 ≤ j := by omega
      have hj2 : j < n / 2 := by omega
      constructor
      · rintro ⟨hsub, hcond⟩
        have hexB := hex_m.mp hsub
        exact ⟨⟨hexB.1, (hC_iff hexB.2).mpr ((hface.2.2 j hj1 hj2).mpr hcond)⟩, hexB.2⟩
      · rintro ⟨⟨hex, hCj⟩, hB⟩
        exact ⟨hex_m.mpr ⟨hex, hB⟩, (hface.2.2 j hj1 hj2).mp ((hC_iff hB).mp hCj)⟩

private def exactPunctHomeoSubcomplexProd (n : ℕ) (hn : 2 ≤ n) :
    ↥(exactPunct n) ≃ₜ (↥(exactSubcomplex n) × ↥(Set.Ioi (0 : ℝ))) :=
  conePunctHomeoCubeProd n hn (exactSubcomplex n) (exactSubcomplex_subset_cubeB n)
    (exactSet n) (fun p hp c hc => (def_cn_il_be n hn).2.2.2.2 p hp c hc)
    (exactSubcomplex_match n hn)

private def exactPunctHomotopyEquivSubcomplex (n : ℕ) (hn : 2 ≤ n) :
    ContinuousMap.HomotopyEquiv ↥(exactPunct n) ↥(exactSubcomplex n) :=
  conePunctHomotopyEquivCube n hn (exactSubcomplex n) (exactSubcomplex_subset_cubeB n)
    (exactSet n) (fun p hp c hc => (def_cn_il_be n hn).2.2.2.2 p hp c hc)
    (exactSubcomplex_match n hn)

private def exactConePunctHomotopyEquivSlice (n j : ℕ) (hn : 2 ≤ n) (hj : j ≤ n / 2) :
    ContinuousMap.HomotopyEquiv ↥(exactConePunct n j) ↥(exactSubcomplexSlice n j) :=
  conePunctHomotopyEquivCube n hn (exactSubcomplexSlice n j)
    (exactSubcomplexSlice_subset_cubeB n j) (exactSet n ∩ certCone n j)
    (fun p hp c hc => ⟨(def_cn_il_be n hn).2.2.2.2 p hp.1 c hc, certCone_C_mul_pos_tb hc hp.2⟩)
    (exactSubcomplexSlice_match n j hn hj)

/-! ## Section 3: Theorems II.3(a) and II.3(b) -/

/-- Theorem II.3(a): `E(n) \ {0} ≃ Ind(P_{N(n)})`, that is `≃ pt` if `N(n) ≡ 1 (mod 3)` and
`≃ S^{⌊(N(n)+1)/3⌋ - 1}` otherwise. -/
theorem thm_II_3_a (n : ℕ) (hn : 2 ≤ n) :
    Nonempty (ContinuousMap.HomotopyEquiv (exactPunct n) (indPath (numN n))) ∧
      (numN n % 3 = 1 → Nonempty (ContinuousMap.HomotopyEquiv (exactPunct n) Unit)) ∧
      (numN n % 3 ≠ 1 →
        Nonempty
          (ContinuousMap.HomotopyEquiv (exactPunct n) (sphereS ((numN n + 1) / 3 - 1)))) :=
  (exactPunct_classification_of_equiv n hn (exactPunct n)
    ⟨exactPunctHomotopyEquivSubcomplex n hn⟩).1

/-- Theorem II.3(a): `E(n) \ {0}` is path-connected for `n ∈ {3, 6}` and every `n ≥ 8`, and it
is disconnected (homotopy type `S^0`, two contractible components) iff `n ∈ {2, 4, 5, 7}`. -/
theorem thm_II_3_a_connected (n : ℕ) (hn : 2 ≤ n) :
    ((n = 3 ∨ n = 6 ∨ 8 ≤ n) → IsPathConnected (exactPunct n)) ∧
      (¬ IsConnected (exactPunct n) ↔ n ∈ ({2, 4, 5, 7} : Finset ℕ)) ∧
      (n ∈ ({2, 4, 5, 7} : Finset ℕ) →
        Nonempty (ContinuousMap.HomotopyEquiv (exactPunct n) (sphereS 0)) ∧
        numComponents (exactPunct n) = 2 ∧
        ∀ c ∈ exactPunct n, ContractibleSpace (connectedComponentIn (exactPunct n) c)) :=
  (exactPunct_classification_of_equiv n hn (exactPunct n)
    ⟨exactPunctHomotopyEquivSubcomplex n hn⟩).2

/-- Theorem II.3(b): `C_0 \ {0}`, and for even `n` also `C_m \ {0}`, are contained in `E(n)` and
contractible. -/
theorem thm_II_3_b_boundary_cones (n : ℕ) (hn : 2 ≤ n) :
    certCone n 0 \ {0} ⊆ exactSet n ∧
      ContractibleSpace (ofCoeffs n ⁻¹' (certCone n 0 \ {0})) ∧
      (Even n → certCone n (n / 2) \ {0} ⊆ exactSet n ∧
        ContractibleSpace (ofCoeffs n ⁻¹' (certCone n (n / 2) \ {0}))) := by
  have hC0_sub : certCone n 0 \ {0} ⊆ exactSet n := by
    intro p hp; rw [(thm_II_2_b n hn).1]; exact Or.inl (Or.inl hp.1)
  have hC0_match : ∀ u ∈ cubeB n, u ∈ faceFm n ↔ Phi n u ∈ certCone n 0 ∩ IstarBdry n := by
    intro u huB
    have h1 := exactSubcomplexSlice_match n 0 hn (Nat.zero_le _) u huB
    simp only [exactSubcomplexSlice, ↓reduceIte] at h1
    rw [h1]
    constructor
    · rintro ⟨⟨_, hC0⟩, hB⟩; exact ⟨hC0, hB⟩
    · rintro ⟨hC0, hB⟩
      refine ⟨⟨?_, hC0⟩, hB⟩
      rw [(thm_II_2_b n hn).1]; exact Or.inl (Or.inl hC0)
  have : ContractibleSpace ↥(faceFm n) := contractibleSpace_faceFm n hn
  have hC0_contr : ContractibleSpace ↥(ofCoeffs n ⁻¹' (certCone n 0 \ {0})) :=
    contractibleSpace_of_homotopyEquiv_tb
      (conePunctHomotopyEquivCube n hn (faceFm n) (fun _ h => h.1) (certCone n 0)
        (fun _ hp _ hc => certCone_C_mul_pos_tb hc hp) hC0_match)
  refine ⟨hC0_sub, hC0_contr, fun heven => ?_⟩
  have hCm_sub : certCone n (n / 2) \ {0} ⊆ exactSet n := by
    intro p hp; rw [(thm_II_2_b n hn).1]; exact Or.inl (Or.inr ⟨heven, hp.1⟩)
  have hCm_match : ∀ u ∈ cubeB n, u ∈ faceF0 n ↔ Phi n u ∈ certCone n (n / 2) ∩ IstarBdry n := by
    intro u huB
    have hm_ne : n / 2 ≠ 0 := by omega
    have h1 := exactSubcomplexSlice_match n (n / 2) hn le_rfl u huB
    unfold exactSubcomplexSlice at h1
    simp only [hm_ne, ↓reduceIte, heven] at h1
    rw [h1]
    constructor
    · rintro ⟨⟨_, hCm⟩, hB⟩; exact ⟨hCm, hB⟩
    · rintro ⟨hCm, hB⟩
      refine ⟨⟨?_, hCm⟩, hB⟩
      rw [(thm_II_2_b n hn).1]; exact Or.inl (Or.inr ⟨heven, hCm⟩)
  have : ContractibleSpace ↥(faceF0 n) := contractibleSpace_faceF0 n hn heven
  have hCm_contr : ContractibleSpace ↥(ofCoeffs n ⁻¹' (certCone n (n / 2) \ {0})) :=
    contractibleSpace_of_homotopyEquiv_tb
      (conePunctHomotopyEquivCube n hn (faceF0 n) (fun _ h => h.1) (certCone n (n / 2))
        (fun _ hp _ hc => certCone_C_mul_pos_tb hc hp) hCm_match)
  exact ⟨hCm_sub, hCm_contr⟩

/-- Theorem II.3(b): for odd `n = 2m + 1` and `j = m`, `E(n) ∩ C_m \ {0} ≃ Ind(P_{m-1})`. -/
theorem thm_II_3_b_odd_last (n : ℕ) (hn : 2 ≤ n) (hodd : Odd n) :
    Nonempty (ContinuousMap.HomotopyEquiv (exactConePunct n (n / 2)) (indPath (n / 2 - 1))) := by
  have he1 := exactConePunctHomotopyEquivSlice n (n / 2) hn le_rfl
  have hslice : exactSubcomplexSlice n (n / 2) =
      exactSubcomplex n ∩ {u | ∃ i : Fin (n / 2), i.1 = 0 ∧ u i = cosNode n (n / 2)} := by
    unfold exactSubcomplexSlice
    have hm_ne : n / 2 ≠ 0 := by omega
    have hne : ¬ Even n := Nat.not_even_iff_odd.mpr hodd
    simp only [hm_ne, hne, ↓reduceIte]
  obtain ⟨he2⟩ := odd_last_slice_homotopyEquiv n hn hodd
  rw [hslice] at he1
  exact ⟨he1.trans he2⟩

/-- Theorem II.3(b): for `1 ≤ j ≤ m - 1`, `k = m - j`, `E(n) ∩ C_j ∩ ∂Î*` is homeomorphic to
`X_A ∪_{R_k} X_B` with `X_A ≃ Ind(P_{max(0,L)}) * Ind(P_{j+1})`,
`X_B ≃ Ind(P_{L+2}) * Ind(P_{j-1})`, glued along the contractible set `X_A ∩ X_B = R_k`. -/
theorem thm_II_3_b_middle (n : ℕ) (hn : 2 ≤ n) (j : ℕ) (hj1 : 1 ≤ j) (hj2 : j < n / 2) :
    ∃ XA XB : Set (Fin (n / 2) → ℝ), XA ⊆ cubeB n ∧ XB ⊆ cubeB n ∧ IsClosed XA ∧ IsClosed XB ∧
      XA ∩ XB = ridgeR n (n / 2 - j) ∧ ContractibleSpace (ridgeR n (n / 2 - j)) ∧
      Nonempty ((XA ∪ XB : Set (Fin (n / 2) → ℝ)) ≃ₜ
        (ofCoeffs n ⁻¹' (exactSet n ∩ certCone n j ∩ IstarBdry n))) ∧
      Nonempty (ContinuousMap.HomotopyEquiv XA (indPathJoin (max 0 (numL n j)).toNat (j + 1))) ∧
      Nonempty (ContinuousMap.HomotopyEquiv XB (indPathJoin (numL n j + 2).toNat (j - 1))) := by
  obtain ⟨hA_sub, hB_sub, hA_cl, hB_cl, hinter, hcontr, hunion, hEqA, hEqB, _⟩ :=
    middle_slice_decomposition n hn j hj1 hj2
  have hhomeo : ↥(exactSubcomplexSlice n j) ≃ₜ
      ↥(ofCoeffs n ⁻¹' (exactSet n ∩ certCone n j ∩ IstarBdry n)) :=
    cubeSubsetHomeoBdry n hn (exactSubcomplexSlice n j) (exactSubcomplexSlice_subset_cubeB n j)
      (exactSet n ∩ certCone n j) (exactSubcomplexSlice_match n j hn (le_of_lt hj2))
  refine ⟨middleXA n j, middleXB n j, hA_sub, hB_sub, hA_cl, hB_cl, hinter, hcontr, ?_, hEqA, hEqB⟩
  rw [hunion]
  exact ⟨hhomeo⟩

/-- Theorem II.3(b), consequences: `E(n) ∩ C_j \ {0}` is empty (only at `(n, j) = (3, 1)`), or
has the homotopy type of a point, of `S^d` (`d ≥ 1`), of `S^d ∨ S^d` (`d ≥ 1`; this occurs iff
`j ≡ 1` and `L ≡ 0 (mod 3)`, with `d = (j - 1 + L)/3 ≥ 1`), or of `2` or `3` contractible
components. -/
theorem thm_II_3_b_types (n : ℕ) (hn : 2 ≤ n) (j : ℕ) (hj : j ≤ n / 2) :
    (exactConePunct n j = ∅ ↔ n = 3 ∧ j = 1) ∧
    (exactConePunct n j = ∅ ∨
      Nonempty (ContinuousMap.HomotopyEquiv (exactConePunct n j) Unit) ∨
      (∃ d : ℕ, 1 ≤ d ∧ Nonempty (ContinuousMap.HomotopyEquiv (exactConePunct n j) (sphereS d))) ∨
      (∃ d : ℕ, 1 ≤ d ∧ Nonempty (ContinuousMap.HomotopyEquiv (exactConePunct n j) (wedgeS d))) ∨
      Nonempty (ContinuousMap.HomotopyEquiv (exactConePunct n j) (Fin 2)) ∨
      Nonempty (ContinuousMap.HomotopyEquiv (exactConePunct n j) (Fin 3))) ∧
    ((∃ d : ℕ, 1 ≤ d ∧ Nonempty (ContinuousMap.HomotopyEquiv (exactConePunct n j) (wedgeS d))) ↔
      WedgeCase n j) ∧
    (WedgeCase n j →
      Nonempty (ContinuousMap.HomotopyEquiv (exactConePunct n j) (wedgeS (wedgeDim n j)))) :=
  exactConePunct_types_of_equiv n j hn hj (exactConePunct n j)
    ⟨exactConePunctHomotopyEquivSlice n j hn hj⟩

/-- Theorem II.3(b): `E(n) ∩ C_j \ {0}` is path-connected for every `0 ≤ j ≤ m` iff
`n ∈ {2, 8}` or `n ≥ 10`; the pairs `(n, j)` where it is not path-connected are exactly the
`11` pairs of `badPairs`: `(3, 1)` empty, `(4, 1)` and `(7, 1)` with `3` components, the other
eight with `2` components. -/
theorem thm_II_3_b_connected :
    (∀ n : ℕ, 2 ≤ n →
      ((∀ j : ℕ, j ≤ n / 2 → IsPathConnected (exactConePunct n j)) ↔
        (n = 2 ∨ n = 8 ∨ 10 ≤ n))) ∧
    {nj : ℕ × ℕ | 2 ≤ nj.1 ∧ nj.2 ≤ nj.1 / 2 ∧ ¬ IsPathConnected (exactConePunct nj.1 nj.2)} =
      (badPairs : Set (ℕ × ℕ)) ∧
    exactConePunct 3 1 = ∅ ∧ numComponents (exactConePunct 4 1) = 3 ∧
    (∀ c ∈ exactConePunct 4 1, ContractibleSpace (connectedComponentIn (exactConePunct 4 1) c)) ∧
    numComponents (exactConePunct 7 1) = 3 ∧
    (∀ c ∈ exactConePunct 7 1, ContractibleSpace (connectedComponentIn (exactConePunct 7 1) c)) ∧
    ∀ nj ∈ ({(5, 1), (6, 1), (6, 2), (7, 2), (7, 3), (9, 1), (9, 2), (9, 4)} : Finset (ℕ × ℕ)),
      numComponents (exactConePunct nj.1 nj.2) = 2 ∧
      ∀ c ∈ exactConePunct nj.1 nj.2,
        ContractibleSpace (connectedComponentIn (exactConePunct nj.1 nj.2) c) :=
  exactConePunct_connected_of_equiv (fun n => Fin (n / 2) → ℝ) exactConePunct
    (fun n j hn hj => ⟨exactConePunctHomotopyEquivSlice n j hn hj⟩)

/-! ## Section 4: Theorem II.4(c) — Rational Points in Connected Components of `E(n) \ {0}` -/

/-- Universal rational, interlace-rational exact witness `c₀ = fun _ => -1` in `C_0 \ {0}` for
every `n ≥ 2` (`I_0 = ⌊n/2⌋ = il`, `IsRatPoly`). -/
private lemma universal_rat_witness (n : ℕ) (hn : 2 ≤ n) :
    let c0 : Fin (n / 2) → ℝ := fun _ => -1
    c0 ∈ exactPunct n ∧ ofCoeffs n c0 ∈ certCone n 0 ∧
      IsRatPoly (ofCoeffs n c0) ∧ ∃ q : ℚ, il n (ofCoeffs n c0) = q := by
  intro c0
  have hT : ofCoeffs n c0 ∈ Tspace n := ofCoeffs_mem_Tspace n c0
  have hI_val : ∀ r : ℕ, interlaceFun n r (ofCoeffs n c0) =
      ∑ i : Fin (n / 2), Real.cos (2 * π * r * ((i.1 + 1 : ℕ) : ℝ) / (n : ℕ)) := by
    intro r
    unfold interlaceFun
    rw [aeval_theta_pow_ofCoeffs hn r c0, Complex.ofReal_re, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp only [c0]; ring
  have hI0 : interlaceFun n 0 (ofCoeffs n c0) = ((n / 2 : ℕ) : ℝ) := by
    rw [hI_val 0]
    simp only [Nat.cast_zero, mul_zero, zero_mul, zero_div, Real.cos_zero,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  have hil_eq : il n (ofCoeffs n c0) = ((n / 2 : ℕ) : ℝ) := by
    apply le_antisymm
    · unfold il; rw [Finset.sup'_le_iff]; intro r _
      rw [hI_val r]
      calc ∑ i : Fin (n / 2), Real.cos (2 * π * r * ((i.1 + 1 : ℕ) : ℝ) / (n : ℕ))
          ≤ ∑ _i : Fin (n / 2), (1 : ℝ) := Finset.sum_le_sum fun i _ => Real.cos_le_one _
        _ = ((n / 2 : ℕ) : ℝ) := by simp
    · rw [← hI0]
      exact Finset.le_sup' (fun k => interlaceFun n k (ofCoeffs n c0))
        (Finset.mem_range.mpr (by omega))
  have hC0 : ofCoeffs n c0 ∈ certCone n 0 := ⟨hT, hI0.trans hil_eq.symm⟩
  have hne : ofCoeffs n c0 ≠ 0 := by
    intro h0
    have := il_zero n; rw [← h0, hil_eq] at this
    have hm : (0 : ℝ) < ((n / 2 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    linarith
  have hex : ofCoeffs n c0 ∈ exactSet n := by
    rw [(thm_II_2_b n hn).1]; exact Or.inl (Or.inl hC0)
  have hrat : IsRatPoly (ofCoeffs n c0) := by
    intro j
    unfold ofCoeffs sigmaBasis
    simp only [c0, finsetSum_coeff, coeff_C_mul, coeff_add, coeff_X_pow]
    refine ⟨∑ i : Fin (n / 2), (-1 : ℚ) * ((if j = i.1 + 1 then 1 else 0) +
        (if j = n - (i.1 + 1) then 1 else 0)), ?_⟩
    push_cast
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs <;> norm_num
  exact ⟨⟨hex, hne⟩, hC0, hrat, ⟨((n / 2 : ℕ) : ℚ), by rw [hil_eq]; norm_cast⟩⟩

/-- Splitting `exactPunct n` into two disjoint closed connected components induced by a clopen
partition `exactSubcomplex n = A_cube ∪ B_cube` into disjoint closed connected sets. -/
private lemma exactPunct_two_components_of_cube_partition (n : ℕ) (hn : 2 ≤ n)
    (A_cube B_cube : Set (Fin (n / 2) → ℝ))
    (hAB_union : exactSubcomplex n = A_cube ∪ B_cube)
    (hAB_disj : Disjoint A_cube B_cube)
    (hA_cl : IsClosed A_cube) (hB_cl : IsClosed B_cube)
    (hA_conn : IsConnected A_cube) (hB_conn : IsConnected B_cube) :
    let h := exactPunctHomeoSubcomplexProd n hn
    let A : Set (Fin (n / 2) → ℝ) :=
      Subtype.val '' (h ⁻¹' ((Subtype.val ⁻¹' A_cube : Set ↥(exactSubcomplex n)) ×ˢ
        (Set.univ : Set ↥(Set.Ioi (0 : ℝ)))))
    let B : Set (Fin (n / 2) → ℝ) :=
      Subtype.val '' (h ⁻¹' ((Subtype.val ⁻¹' B_cube : Set ↥(exactSubcomplex n)) ×ˢ
        (Set.univ : Set ↥(Set.Ioi (0 : ℝ)))))
    A ∪ B = exactPunct n ∧ Disjoint A B ∧ A.Nonempty ∧ B.Nonempty ∧
      (∀ c ∈ A, connectedComponentIn (exactPunct n) c = A) ∧
      (∀ c ∈ B, connectedComponentIn (exactPunct n) c = B) := by
  intro h A B
  have hA_sub : A ⊆ exactPunct n := by rintro _ ⟨x, _, rfl⟩; exact x.2
  have hB_sub : B ⊆ exactPunct n := by rintro _ ⟨x, _, rfl⟩; exact x.2
  have hAB_eq : A ∪ B = exactPunct n := by
    ext c
    constructor
    · rintro (hc | hc); exact hA_sub hc; exact hB_sub hc
    · intro hc
      have hu : (h ⟨c, hc⟩).1.1 ∈ A_cube ∪ B_cube := hAB_union ▸ (h ⟨c, hc⟩).1.2
      rcases hu with hA' | hB'
      · left; exact ⟨⟨c, hc⟩, ⟨hA', trivial⟩, rfl⟩
      · right; exact ⟨⟨c, hc⟩, ⟨hB', trivial⟩, rfl⟩
  have hdisj : Disjoint A B := by
    rw [Set.disjoint_left]
    rintro c ⟨x, hxA, rfl⟩ ⟨y, hyB, hxy⟩
    have hxy' : x = y := Subtype.ext hxy.symm
    subst hxy'
    exact Set.disjoint_left.mp hAB_disj hxA.1 hyB.1
  have hIoi_conn : IsConnected (Set.univ : Set ↥(Set.Ioi (0 : ℝ))) := by
    have : ContractibleSpace ↥(Set.Ioi (0 : ℝ)) := contractibleSpace_Ioi_zero
    exact ⟨⟨⟨1, one_pos⟩, trivial⟩, isPreconnected_univ⟩
  have hA_sub_conn : IsConnected (Subtype.val ⁻¹' A_cube : Set ↥(exactSubcomplex n)) := by
    have hAs : A_cube ⊆ exactSubcomplex n := by rw [hAB_union]; exact Set.subset_union_left
    refine ⟨?_, ?_⟩
    · rcases hA_conn.1 with ⟨u, hu⟩; exact ⟨⟨u, hAs hu⟩, hu⟩
    · have himg : Subtype.val '' (Subtype.val ⁻¹' A_cube : Set ↥(exactSubcomplex n)) = A_cube :=
        Subtype.coe_image_of_subset hAs
      exact Topology.IsInducing.subtypeVal.isPreconnected_image.mp (himg.symm ▸ hA_conn.2)
  have hB_sub_conn : IsConnected (Subtype.val ⁻¹' B_cube : Set ↥(exactSubcomplex n)) := by
    have hBs : B_cube ⊆ exactSubcomplex n := by rw [hAB_union]; exact Set.subset_union_right
    refine ⟨?_, ?_⟩
    · rcases hB_conn.1 with ⟨u, hu⟩; exact ⟨⟨u, hBs hu⟩, hu⟩
    · have himg : Subtype.val '' (Subtype.val ⁻¹' B_cube : Set ↥(exactSubcomplex n)) = B_cube :=
        Subtype.coe_image_of_subset hBs
      exact Topology.IsInducing.subtypeVal.isPreconnected_image.mp (himg.symm ▸ hB_conn.2)
  have hA_prod_conn : IsConnected
      ((Subtype.val ⁻¹' A_cube : Set ↥(exactSubcomplex n)) ×ˢ
        (Set.univ : Set ↥(Set.Ioi (0 : ℝ)))) :=
    hA_sub_conn.prod hIoi_conn
  have hB_prod_conn : IsConnected
      ((Subtype.val ⁻¹' B_cube : Set ↥(exactSubcomplex n)) ×ˢ
        (Set.univ : Set ↥(Set.Ioi (0 : ℝ)))) :=
    hB_sub_conn.prod hIoi_conn
  have hA_conn' : IsConnected A := by
    have h1 : IsConnected (h.symm '' ((Subtype.val ⁻¹' A_cube : Set ↥(exactSubcomplex n)) ×ˢ
        (Set.univ : Set ↥(Set.Ioi (0 : ℝ))))) :=
      hA_prod_conn.image _ h.symm.continuous.continuousOn
    rw [h.image_symm] at h1
    exact h1.image _ continuous_subtype_val.continuousOn
  have hB_conn' : IsConnected B := by
    have h1 : IsConnected (h.symm '' ((Subtype.val ⁻¹' B_cube : Set ↥(exactSubcomplex n)) ×ˢ
        (Set.univ : Set ↥(Set.Ioi (0 : ℝ))))) :=
      hB_prod_conn.image _ h.symm.continuous.continuousOn
    rw [h.image_symm] at h1
    exact h1.image _ continuous_subtype_val.continuousOn
  have hA_cl_sub : IsClosed (h ⁻¹' ((Subtype.val ⁻¹' A_cube : Set ↥(exactSubcomplex n)) ×ˢ
      (Set.univ : Set ↥(Set.Ioi (0 : ℝ))))) :=
    ((hA_cl.preimage continuous_subtype_val).prod isClosed_univ).preimage h.continuous
  have hB_cl_sub : IsClosed (h ⁻¹' ((Subtype.val ⁻¹' B_cube : Set ↥(exactSubcomplex n)) ×ˢ
      (Set.univ : Set ↥(Set.Ioi (0 : ℝ))))) :=
    ((hB_cl.preimage continuous_subtype_val).prod isClosed_univ).preimage h.continuous
  obtain ⟨U, hU_cl, hU_eq⟩ := isClosed_induced_iff.mp hA_cl_sub
  obtain ⟨V, hV_cl, hV_eq⟩ := isClosed_induced_iff.mp hB_cl_sub
  have hAU : exactPunct n ∩ U = A := by
    ext c
    simp only [Set.mem_inter_iff, A, Set.mem_image]
    constructor
    · rintro ⟨hc, hcU⟩
      exact ⟨⟨c, hc⟩, by rw [← hU_eq]; exact hcU, rfl⟩
    · rintro ⟨⟨x, hx⟩, hxA, rfl⟩
      exact ⟨hx, by rw [← hU_eq] at hxA; exact hxA⟩
  have hBV : exactPunct n ∩ V = B := by
    ext c
    simp only [Set.mem_inter_iff, B, Set.mem_image]
    constructor
    · rintro ⟨hc, hcV⟩
      exact ⟨⟨c, hc⟩, by rw [← hV_eq]; exact hcV, rfl⟩
    · rintro ⟨⟨x, hx⟩, hxB, rfl⟩
      exact ⟨hx, by rw [← hV_eq] at hxB; exact hxB⟩
  have hcc_sub : ∀ c ∈ exactPunct n,
      connectedComponentIn (exactPunct n) c ⊆ U ∨ connectedComponentIn (exactPunct n) c ⊆ V := by
    intro c hc
    have hT_sub : connectedComponentIn (exactPunct n) c ⊆ exactPunct n :=
      connectedComponentIn_subset _ _
    have hUV : connectedComponentIn (exactPunct n) c ⊆ U ∪ V := by
      intro x hx
      have hxE : x ∈ exactPunct n := hT_sub hx
      rw [← hAB_eq] at hxE
      rcases hxE with hxA | hxB
      · left; exact (hAU ▸ hxA).2
      · right; exact (hBV ▸ hxB).2
    have hT_disj : ∀ x ∈ connectedComponentIn (exactPunct n) c, ¬ (x ∈ U ∧ x ∈ V) := by
      rintro x hxT ⟨hxU, hxV⟩
      have hxE : x ∈ exactPunct n := hT_sub hxT
      have hxA : x ∈ A := hAU ▸ (⟨hxE, hxU⟩ : x ∈ exactPunct n ∩ U)
      have hxB : x ∈ B := hBV ▸ (⟨hxE, hxV⟩ : x ∈ exactPunct n ∩ V)
      exact Set.disjoint_left.mp hdisj hxA hxB
    by_contra hnot
    push Not at hnot
    rcases hnot with ⟨hnotU, hnotV⟩
    obtain ⟨xV, hxVT, hxVnU⟩ := Set.not_subset.mp hnotU
    obtain ⟨xU, hxUT, hxUnV⟩ := Set.not_subset.mp hnotV
    have hcov : connectedComponentIn (exactPunct n) c ⊆ Uᶜ ∪ Vᶜ := by
      intro x hx
      by_cases hxU : x ∈ U
      · right; exact fun hxV => hT_disj x hx ⟨hxU, hxV⟩
      · left; exact hxU
    obtain ⟨z, hzT, hzU, hzV⟩ := isPreconnected_connectedComponentIn Uᶜ Vᶜ
      hU_cl.isOpen_compl hV_cl.isOpen_compl hcov ⟨xV, hxVT, hxVnU⟩ ⟨xU, hxUT, hxUnV⟩
    exact (hUV hzT).elim hzU hzV
  refine ⟨hAB_eq, hdisj, hA_conn'.1, hB_conn'.1, ?_, ?_⟩
  · intro c hcA
    apply Set.Subset.antisymm
    · rcases hcc_sub c (hA_sub hcA) with hsubU | hsubV
      · intro x hx; rw [← hAU]; exact ⟨connectedComponentIn_subset _ _ hx, hsubU hx⟩
      · exfalso
        have hcV : c ∈ V := hsubV (mem_connectedComponentIn (hA_sub hcA))
        exact Set.disjoint_left.mp hdisj hcA (hBV ▸ ⟨hA_sub hcA, hcV⟩)
    · exact hA_conn'.2.subset_connectedComponentIn hcA hA_sub
  · intro c hcB
    apply Set.Subset.antisymm
    · rcases hcc_sub c (hB_sub hcB) with hsubU | hsubV
      · exfalso
        have hcU : c ∈ U := hsubU (mem_connectedComponentIn (hB_sub hcB))
        exact Set.disjoint_left.mp hdisj (hAU ▸ ⟨hB_sub hcB, hcU⟩) hcB
      · intro x hx; rw [← hBV]; exact ⟨connectedComponentIn_subset _ _ hx, hsubV hx⟩
    · exact hB_conn'.2.subset_connectedComponentIn hcB hB_sub

/-- Under `exactPunctHomeoSubcomplexProd`, the radial image of `ridgeR n (n / 2 - 1)` is
`ofCoeffs⁻¹((C_1 ∩ H_1) \ {0})` (for `n ≥ 4`). -/
private lemma ridge1_radial_image_eq (n : ℕ) (hn : 4 ≤ n) :
    let h := exactPunctHomeoSubcomplexProd n (by omega)
    Subtype.val ''
        (h ⁻¹' ((Subtype.val ⁻¹' ridgeR n (n / 2 - 1) : Set ↥(exactSubcomplex n)) ×ˢ
          (Set.univ : Set ↥(Set.Ioi (0 : ℝ))))) =
      ofCoeffs n ⁻¹' ((certCone n 1 ∩ hyperplaneH n 1) \ {0}) := by
  intro h
  have hn2 : 2 ≤ n := by omega
  have h1_lt : 1 < n / 2 := by omega
  have hR_img := (thm_II_2_b n hn2).2.2.2.2.2.2 1 le_rfl h1_lt
  have h_Phi : ∀ (x : ↥(exactPunct n)),
      Phi n (h x).1.1 = C ((il n (ofCoeffs n x.1))⁻¹) * ofCoeffs n x.1 := by
    intro x
    set b : ↥(ofCoeffs n ⁻¹' (exactSet n ∩ IstarBdry n)) :=
      (conePunctHomeoBdryProd n hn2 (exactSet n)
        (fun p hp c hc => (def_cn_il_be n hn2).2.2.2.2 p hp c hc) x).1
    have hbd : b.1 ∈ ofCoeffs n ⁻¹' Istar n := by
      have hB := (mem_IstarBdry_iff hn2).mp b.2.2; exact ⟨hB.1, le_of_eq hB.2⟩
    have hval : (h x).1.1 = ((phiHomeo n hn2).symm ⟨b.1, hbd⟩).1 := rfl
    rw [hval, ← phiHomeo_spec n hn2 ((phiHomeo n hn2).symm ⟨b.1, hbd⟩),
        (phiHomeo n hn2).apply_symm_apply]
    change ofCoeffs n ((il n (ofCoeffs n x.1))⁻¹ • x.1) = _
    rw [ofCoeffs_smul]
  ext c
  simp only [Set.mem_image, Set.mem_preimage, Set.mem_prod, Set.mem_univ, and_true,
    Set.mem_sdiff, Set.mem_singleton_iff, Set.mem_inter_iff]
  constructor
  · rintro ⟨x, hxR, rfl⟩
    have ht : 0 < il n (ofCoeffs n x.1) := il_pos_of_ne_zero hn2 (ofCoeffs_mem_Tspace n x.1) x.2.2
    have hPhi_mem : Phi n (h x).1.1 ∈ certCone n 1 ∩ hyperplaneH n 1 ∩ IstarBdry n := by
      rw [← hR_img]; exact ⟨(h x).1.1, hxR, rfl⟩
    rw [h_Phi x] at hPhi_mem
    have hback : ofCoeffs n x.1 = C (il n (ofCoeffs n x.1)) *
        (C ((il n (ofCoeffs n x.1))⁻¹) * ofCoeffs n x.1) := by
      rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ (ne_of_gt ht), map_one, one_mul]
    rw [hback]
    refine ⟨⟨certCone_C_mul_pos_tb ht hPhi_mem.1.1, hyperplaneH_C_mul_pos_tb hPhi_mem.1.2⟩, ?_⟩
    rw [← hback]; exact x.2.2
  · rintro ⟨⟨hC1, hH1⟩, hne⟩
    have hex : ofCoeffs n c ∈ exactSet n := by
      rw [(thm_II_2_b n hn2).1]; right
      exact Set.mem_iUnion.mpr ⟨1, Set.mem_iUnion.mpr ⟨Finset.mem_Ico.mpr ⟨le_rfl, h1_lt⟩, hC1, hH1⟩⟩
    have hc_ex : c ∈ exactPunct n := ⟨hex, hne⟩
    refine ⟨⟨c, hc_ex⟩, ?_, rfl⟩
    have ht : 0 < il n (ofCoeffs n c) := il_pos_of_ne_zero hn2 (ofCoeffs_mem_Tspace n c) hne
    have hPhi_mem : Phi n (h ⟨c, hc_ex⟩).1.1 ∈ certCone n 1 ∩ hyperplaneH n 1 ∩ IstarBdry n := by
      rw [h_Phi ⟨c, hc_ex⟩]
      refine ⟨⟨certCone_C_mul_pos_tb (inv_pos.mpr ht) hC1, hyperplaneH_C_mul_pos_tb hH1⟩, ?_⟩
      rw [mem_IstarBdry_iff hn2]
      exact ⟨Tspace_C_mul _ (ofCoeffs_mem_Tspace n c), by
        rw [il_C_mul_pos n (inv_pos.mpr ht), inv_mul_cancel₀ (ne_of_gt ht)]⟩
    rw [← hR_img] at hPhi_mem
    rcases hPhi_mem with ⟨u, huR, huEq⟩
    have heq : (h ⟨c, hc_ex⟩).1.1 = u :=
      Phi_injOn_cubeB hn2 (exactSubcomplex_subset_cubeB n (h ⟨c, hc_ex⟩).1.2) huR.1 huEq.symm
    exact heq ▸ huR

/-- Theorem II.4(c): for `n ∈ {5, 7}`, the component of `E(n) \ {0}` disjoint from `C_0`,
namely `(C_1 ∩ H_1) \ {0}`, contains no rational polynomial. -/
theorem thm_II_4_c_five_seven (n : ℕ) (hn : n = 5 ∨ n = 7) :
    (∃ c ∈ exactPunct n, connectedComponentIn (exactPunct n) c =
      ofCoeffs n ⁻¹' ((certCone n 1 ∩ hyperplaneH n 1) \ {0})) ∧
    (∀ c ∈ exactPunct n,
      Disjoint (connectedComponentIn (exactPunct n) c) (ofCoeffs n ⁻¹' certCone n 0) ↔
        connectedComponentIn (exactPunct n) c =
          ofCoeffs n ⁻¹' ((certCone n 1 ∩ hyperplaneH n 1) \ {0})) ∧
    ∀ c ∈ ofCoeffs n ⁻¹' ((certCone n 1 ∩ hyperplaneH n 1) \ {0}), ¬ IsRatPoly (ofCoeffs n c) := by
  have hn2 : 2 ≤ n := by omega
  have hn4 : 4 ≤ n := by omega
  have hpr : n.Prime := by rcases hn with rfl | rfl <;> decide
  have hodd : Odd n := by rcases hn with rfl | rfl <;> [exact ⟨2, rfl⟩; exact ⟨3, rfl⟩]
  have hneven : ¬ Even n := Nat.not_even_iff_odd.mpr hodd
  let A_cube : Set (Fin (n / 2) → ℝ) :=
    if n = 5 then faceFm n else faceFm n ∪ ridgeR n 1
  let B_cube : Set (Fin (n / 2) → ℝ) := ridgeR n (n / 2 - 1)
  have hAB_union : exactSubcomplex n = A_cube ∪ B_cube := by
    unfold exactSubcomplex
    simp only [hneven, false_and, Set.ofPred_false, Set.union_empty]
    rcases hn with rfl | rfl
    · simp only [A_cube, B_cube, ↓reduceIte]
      have hIco : Finset.Ico 1 (5 / 2) = {1} := by decide
      rw [hIco]; simp
    · simp only [A_cube, B_cube, show (7 : ℕ) ≠ 5 by omega, ↓reduceIte]
      have hIco : Finset.Ico 1 (7 / 2) = {1, 2} := by decide
      rw [hIco]; ext u; simp [or_assoc]
  have hAB_disj : Disjoint A_cube B_cube := by
    rw [Set.disjoint_left]
    rcases hn with rfl | rfl
    · simp only [A_cube, B_cube, ↓reduceIte]
      rintro u ⟨_, i, hi, hui⟩ ⟨_, hR⟩
      have h1 := hR i (Or.inr (by omega))
      have hlt : cosNode 5 1 < 1 := by
        rw [← cosNode_zero 5]; exact cosNode_strictAnti (by omega) (by omega) (by omega)
      linarith
    · simp only [A_cube, B_cube, show (7 : ℕ) ≠ 5 by omega, ↓reduceIte]
      rintro u (⟨_, i, hi, hui⟩ | ⟨_, hR1⟩) ⟨_, hR2⟩
      · have h2 := hR2 i (Or.inr (by omega))
        have hlt : cosNode 7 1 < 1 := by
          rw [← cosNode_zero 7]; exact cosNode_strictAnti (by omega) (by omega) (by omega)
        linarith
      · have h1 := hR1 ⟨1, by omega⟩ (Or.inr rfl)
        have h2 := hR2 ⟨1, by omega⟩ (Or.inl (by decide))
        have hlt : cosNode 7 2 < cosNode 7 1 := cosNode_strictAnti (by omega) (by omega) (by omega)
        linarith
  have hA_cl : IsClosed A_cube := by
    rcases hn with rfl | rfl
    · simpa [A_cube] using isClosed_faceFm 5
    · simpa [A_cube] using (isClosed_faceFm 7).union (isClosed_ridgeR 7 1)
  have hB_cl : IsClosed B_cube := isClosed_ridgeR n (n / 2 - 1)
  have hFm_conn : IsConnected (faceFm n) := by
    have : ContractibleSpace ↥(faceFm n) := contractibleSpace_faceFm n hn2
    exact isConnected_iff_connectedSpace.mpr inferInstance
  have hB_conn : IsConnected B_cube := by
    have : ContractibleSpace ↥B_cube := contractibleSpace_ridgeR n (n / 2 - 1) hn2 (by omega) (by omega)
    exact isConnected_iff_connectedSpace.mpr inferInstance
  have hA_conn : IsConnected A_cube := by
    rcases hn with rfl | rfl
    · simpa [A_cube] using hFm_conn
    · simp only [A_cube, show (7 : ℕ) ≠ 5 by omega, ↓reduceIte]
      have hR1_conn : IsConnected (ridgeR 7 1) := by
        have : ContractibleSpace ↥(ridgeR 7 1) := contractibleSpace_ridgeR 7 1 (by omega) (by omega) (by omega)
        exact isConnected_iff_connectedSpace.mpr inferInstance
      let pt : Fin 3 → ℝ := ![cosNode 7 2, cosNode 7 2, 1]
      have hpt_Fm : pt ∈ faceFm 7 := by
        refine ⟨fun i => ?_, ⟨2, by omega⟩, rfl, rfl⟩
        fin_cases i
        · simp [pt, le_of_lt (cosNode_strictAnti (by omega : 2 ≤ 7) (by omega : 2 < 3) (by omega : 3 ≤ 7 / 2))]
        · simp [pt, le_of_lt (cosNode_strictAnti (by omega : 2 ≤ 7) (by omega : 1 < 2) (by omega : 2 ≤ 7 / 2))]
        · have h1 : cosNode 7 1 ≤ 1 := Real.cos_le_one _
          simp [pt, cosNode_zero, h1]
      have hpt_R1 : pt ∈ ridgeR 7 1 := by
        refine ⟨hpt_Fm.1, fun i hi => ?_⟩
        fin_cases i
        · rfl
        · rfl
        · simp at hi
      exact ⟨hFm_conn.1.mono Set.subset_union_left, hFm_conn.2.union pt hpt_Fm hpt_R1 hR1_conn.2⟩
  obtain ⟨hAB_eq, hdisj, hA_ne, hB_ne, hccA, hccB⟩ :=
    exactPunct_two_components_of_cube_partition n hn2 A_cube B_cube
      hAB_union hAB_disj hA_cl hB_cl hA_conn hB_conn
  set h := exactPunctHomeoSubcomplexProd n hn2
  set A : Set (Fin (n / 2) → ℝ) :=
    Subtype.val '' (h ⁻¹' ((Subtype.val ⁻¹' A_cube : Set ↥(exactSubcomplex n)) ×ˢ
      (Set.univ : Set ↥(Set.Ioi (0 : ℝ)))))
  set B : Set (Fin (n / 2) → ℝ) :=
    Subtype.val '' (h ⁻¹' ((Subtype.val ⁻¹' B_cube : Set ↥(exactSubcomplex n)) ×ˢ
      (Set.univ : Set ↥(Set.Ioi (0 : ℝ)))))
  have hB_eq : B = ofCoeffs n ⁻¹' ((certCone n 1 ∩ hyperplaneH n 1) \ {0}) :=
    ridge1_radial_image_eq n hn4
  have hB_disj_C0 : Disjoint B (ofCoeffs n ⁻¹' certCone n 0) := by
    rw [hB_eq, Set.disjoint_left]
    rintro c ⟨⟨hC1, hH1⟩, hne⟩ hC0
    have ht : 0 < il n (ofCoeffs n c) := il_pos_of_ne_zero hn2 (ofCoeffs_mem_Tspace n c) hne
    have hB_norm : C ((il n (ofCoeffs n c))⁻¹) * ofCoeffs n c ∈ IstarBdry n := by
      rw [mem_IstarBdry_iff hn2]
      exact ⟨Tspace_C_mul _ (ofCoeffs_mem_Tspace n c), by
        rw [il_C_mul_pos n (inv_pos.mpr ht), inv_mul_cancel₀ (ne_of_gt ht)]⟩
    have hmem_R : C ((il n (ofCoeffs n c))⁻¹) * ofCoeffs n c ∈
        Phi n '' ridgeR n (n / 2 - 1) := by
      rw [(thm_II_2_b n hn2).2.2.2.2.2.2 1 le_rfl (by omega)]
      exact ⟨⟨certCone_C_mul_pos_tb (inv_pos.mpr ht) hC1, hyperplaneH_C_mul_pos_tb hH1⟩, hB_norm⟩
    have hmem_Fm : C ((il n (ofCoeffs n c))⁻¹) * ofCoeffs n c ∈ Phi n '' faceFm n := by
      rw [(thm_II_2_b n hn2).2.2.2.2.1]
      exact ⟨certCone_C_mul_pos_tb (inv_pos.mpr ht) hC0, hB_norm⟩
    rcases hmem_R with ⟨u1, hu1, heq1⟩
    rcases hmem_Fm with ⟨u2, hu2, heq2⟩
    have hu_eq : u1 = u2 := Phi_injOn_cubeB hn2 hu1.1 hu2.1 (heq1.trans heq2.symm)
    subst hu_eq
    have huA : u1 ∈ A_cube := by rcases hn with rfl | rfl <;> [exact hu2; exact Or.inl hu2]
    exact Set.disjoint_left.mp hAB_disj huA hu1
  have hA_not_disj_C0 : ¬ Disjoint A (ofCoeffs n ⁻¹' certCone n 0) := by
    intro hdisj0
    obtain ⟨hc0_ex, hc0_C0, _, _⟩ := universal_rat_witness n hn2
    have hc0_AB : (fun _ : Fin (n / 2) => (-1 : ℝ)) ∈ A ∪ B := hAB_eq.symm ▸ hc0_ex
    rcases hc0_AB with hc0A | hc0B
    · exact Set.disjoint_left.mp hdisj0 hc0A hc0_C0
    · exact Set.disjoint_left.mp hB_disj_C0 hc0B hc0_C0
  have hno_rat : ∀ c ∈ ofCoeffs n ⁻¹' ((certCone n 1 ∩ hyperplaneH n 1) \ {0}),
      ¬ IsRatPoly (ofCoeffs n c) := by
    rintro c ⟨⟨hC1, hH1⟩, hne⟩ hrat
    have hex : ofCoeffs n c ∈ exactSet n := by
      rw [(thm_II_2_b n hn2).1]; right
      exact Set.mem_iUnion.mpr ⟨1, Set.mem_iUnion.mpr ⟨Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩, hC1, hH1⟩⟩
    have h4a := thm_II_4_a n hpr hodd
    have hmem0 : ofCoeffs n c ∈ certCone n 0 ∩ {p | IsRatPoly p} := by
      rw [← h4a.1]; exact ⟨hex, hrat⟩
    exact hne (h4a.2.1 1 le_rfl (by omega) (ofCoeffs n c) ⟨hmem0.1, hC1⟩ hrat)
  refine ⟨?_, ?_, hno_rat⟩
  · rcases hB_ne with ⟨c, hcB⟩
    exact ⟨c, hAB_eq ▸ Or.inr hcB, (hccB c hcB).trans hB_eq⟩
  · intro c hc
    rw [← hAB_eq] at hc
    rcases hc with hcA | hcB
    · rw [hccA c hcA, ← hB_eq]
      constructor
      · intro hd; exact absurd hd hA_not_disj_C0
      · intro hABeq
        rcases hA_ne with ⟨a, ha⟩
        exact absurd (hABeq ▸ ha) (Set.disjoint_left.mp hdisj ha)
    · rw [hccB c hcB, ← hB_eq]
      exact ⟨fun _ => rfl, fun _ => hB_disj_C0⟩

/-- Theorem II.4(c): every connected component of `E(n) \ {0}` contains a rational (in fact an
interlace-rational) polynomial iff `n ∉ {5, 7}`. -/
theorem thm_II_4_c (n : ℕ) (hn : 2 ≤ n) :
    ((∀ c ∈ exactPunct n, ∃ c' ∈ connectedComponentIn (exactPunct n) c,
      IsRatPoly (ofCoeffs n c')) ↔ n ∉ ({5, 7} : Finset ℕ)) ∧
    (n ∉ ({5, 7} : Finset ℕ) → ∀ c ∈ exactPunct n, ∃ c' ∈ connectedComponentIn (exactPunct n) c,
      IsRatPoly (ofCoeffs n c') ∧ ∃ q : ℚ, il n (ofCoeffs n c') = q) := by
  have hgood : n ∉ ({5, 7} : Finset ℕ) → ∀ c ∈ exactPunct n,
      ∃ c' ∈ connectedComponentIn (exactPunct n) c,
        IsRatPoly (ofCoeffs n c') ∧ ∃ q : ℚ, il n (ofCoeffs n c') = q := by
    intro hnot57 c hc
    have hcases : (n = 3 ∨ n = 6 ∨ 8 ≤ n) ∨ n = 2 ∨ n = 4 := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot57; omega
    rcases hcases with hconn_n | rfl | rfl
    · -- Connected case (`n = 3, 6, ≥ 8`): single component contains `c0 = fun _ => -1`!
      have hconn : IsConnected (exactPunct n) :=
        ((thm_II_3_a_connected n hn).1 hconn_n).isConnected
      obtain ⟨hc0_ex, _, hc0_rat, hc0_il⟩ := universal_rat_witness n hn
      exact ⟨fun _ => -1, hconn.2.subset_connectedComponentIn hc (Set.Subset.refl _) hc0_ex,
        hc0_rat, hc0_il⟩
    · -- `n = 2`: `exactPunct 2 = {c | c 0 < 0} ∪ {c | 0 < c 0}`, both convex rays!
      have hne0 : c 0 ≠ 0 := by
        intro h0
        have hc0 : c = 0 := by ext i; fin_cases i; exact h0
        exact hc.2 (by rw [hc0, ofCoeffs_zero]; rfl)
      have hil_two : ∀ v : Fin 1 → ℝ,
          interlaceFun 2 0 (ofCoeffs 2 v) = -v 0 ∧
          interlaceFun 2 1 (ofCoeffs 2 v) = v 0 ∧
          il 2 (ofCoeffs 2 v) = max (-v 0) (v 0) := by
        intro v
        have hI0 : interlaceFun 2 0 (ofCoeffs 2 v) = -v 0 := by
          unfold interlaceFun; rw [aeval_theta_pow_ofCoeffs (by omega : 2 ≤ 2) 0 v, Fin.sum_univ_one]
          simp
        have hI1 : interlaceFun 2 1 (ofCoeffs 2 v) = v 0 := by
          unfold interlaceFun; rw [aeval_theta_pow_ofCoeffs (by omega : 2 ≤ 2) 1 v, Fin.sum_univ_one]
          have hpi : 2 * π * (1 : ℕ) * ((0 + 1 : ℕ) : ℝ) / (2 : ℕ) = π := by push_cast; ring
          simp only [Fin.val_zero, hpi, Real.cos_pi, Complex.ofReal_re]; ring
        refine ⟨hI0, hI1, le_antisymm ?_ ?_⟩
        · unfold il; rw [Finset.sup'_le_iff]; intro r hr
          have hr2 : r = 0 ∨ r = 1 := by have := Finset.mem_range.mp hr; omega
          rcases hr2 with rfl | rfl
          · rw [hI0]; exact le_max_left _ _
          · rw [hI1]; exact le_max_right _ _
        · rw [max_le_iff]
          exact ⟨hI0 ▸ Finset.le_sup' (fun r => interlaceFun 2 r (ofCoeffs 2 v))
              (Finset.mem_range.mpr (by omega)),
            hI1 ▸ Finset.le_sup' (fun r => interlaceFun 2 r (ofCoeffs 2 v))
              (Finset.mem_range.mpr (by omega))⟩
      have hex_all : ∀ v : Fin 1 → ℝ, v 0 ≠ 0 → v ∈ exactPunct 2 := by
        intro v hv
        have hT : ofCoeffs 2 v ∈ Tspace 2 := ofCoeffs_mem_Tspace 2 v
        have hof : ofCoeffs 2 v = C (2 * v 0) * X := by
          unfold ofCoeffs sigmaBasis; rw [Fin.sum_univ_one]
          simp only [Fin.val_zero, zero_add, Nat.reduceSub, pow_one, map_mul, map_ofNat]; ring
        obtain ⟨hI0, hI1, hil_eq⟩ := hil_two v
        have hex : ofCoeffs 2 v ∈ exactSet 2 := by
          rw [(thm_II_2_b 2 (by omega)).1]
          rcases lt_or_gt_of_ne hv with hneg | hpos
          · left; left; exact ⟨hT, by rw [hI0, hil_eq, max_eq_left (by linarith)]⟩
          · left; right; exact ⟨⟨1, rfl⟩, ⟨hT, by rw [hI1, hil_eq, max_eq_right (by linarith)]⟩⟩
        refine ⟨hex, fun h0 => hv ?_⟩
        have := congr_arg (fun f : ℝ[X] => f.coeff 1) (hof.symm.trans h0)
        simp at this; linarith
      rcases lt_or_gt_of_ne hne0 with hneg | hpos
      · have hray_sub : {v : Fin 1 → ℝ | v 0 < 0} ⊆ exactPunct 2 := fun v hv => hex_all v (ne_of_lt hv)
        have hray_conv : Convex ℝ {v : Fin 1 → ℝ | v 0 < 0} := by
          intro x hx y hy a b ha hb hab
          change a * x 0 + b * y 0 < 0
          have hx' : x 0 < 0 := hx; have hy' : y 0 < 0 := hy
          by_cases ha0 : a = 0
          · have hb1 : b = 1 := by linarith
            rw [ha0, hb1]; linarith
          · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
            nlinarith
        obtain ⟨_, _, hrat, hil_q⟩ := universal_rat_witness 2 (by omega)
        have hmem_cc : (fun _ : Fin 1 => (-1 : ℝ)) ∈ connectedComponentIn (exactPunct 2) c :=
          hray_conv.isPreconnected.subset_connectedComponentIn hneg hray_sub (by norm_num)
        exact ⟨fun _ => -1, hmem_cc, hrat, hil_q⟩
      · have hray_sub : {v : Fin 1 → ℝ | 0 < v 0} ⊆ exactPunct 2 := fun v hv => hex_all v (ne_of_gt hv)
        have hray_conv : Convex ℝ {v : Fin 1 → ℝ | 0 < v 0} := by
          intro x hx y hy a b ha hb hab
          change 0 < a * x 0 + b * y 0
          have hx' : 0 < x 0 := hx; have hy' : 0 < y 0 := hy
          by_cases ha0 : a = 0
          · have hb1 : b = 1 := by linarith
            rw [ha0, hb1]; linarith
          · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
            nlinarith
        have hmem_cc : (fun _ : Fin 1 => (1 : ℝ)) ∈ connectedComponentIn (exactPunct 2) c :=
          hray_conv.isPreconnected.subset_connectedComponentIn hpos hray_sub (by norm_num)
        have hof1 : ofCoeffs 2 (fun _ => (1 : ℝ)) = C 2 * X := by
          unfold ofCoeffs sigmaBasis; rw [Fin.sum_univ_one]
          simp only [Fin.val_zero, zero_add, Nat.reduceSub, pow_one, map_one, one_mul, map_ofNat]
          ring
        have hrat1 : IsRatPoly (ofCoeffs 2 (fun _ => (1 : ℝ))) := by
          rw [hof1]; intro j; simp only [coeff_C_mul, coeff_X]
          split_ifs <;> [exact ⟨2, by norm_num⟩; exact ⟨0, by norm_num⟩]
        have hil1 : il 2 (ofCoeffs 2 (fun _ => (1 : ℝ))) = ((1 : ℚ) : ℝ) := by
          rw [(hil_two (fun _ => 1)).2.2]; norm_num
        exact ⟨fun _ => 1, hmem_cc, hrat1, ⟨1, hil1⟩⟩
    · -- `n = 4`: `exactSubcomplex 4 = (faceFm 4 ∪ faceF0 4) ∪ ridgeR 4 1`
      let A4 : Set (Fin 2 → ℝ) := faceFm 4 ∪ faceF0 4
      let B4 : Set (Fin 2 → ℝ) := ridgeR 4 1
      have hAB_union : exactSubcomplex 4 = A4 ∪ B4 := by
        unfold exactSubcomplex
        have hIco : Finset.Ico 1 (4 / 2) = {1} := by decide
        have he4 : Even 4 := ⟨2, rfl⟩
        rw [hIco]; ext u; simp [A4, B4, he4]
      have hv1 : cosNode 4 1 = 0 := by
        unfold cosNode
        have : 2 * π * (1 : ℕ) / ((4 : ℕ) : ℝ) = π / 2 := by push_cast; ring
        rw [this, Real.cos_pi_div_two]
      have hv2 : cosNode 4 2 = -1 := cosNode_half_of_even (by omega) ⟨2, rfl⟩
      have hAB_disj : Disjoint A4 B4 := by
        rw [Set.disjoint_left]
        rintro u (⟨_, i, hi, hui⟩ | ⟨_, i, hi, hui⟩) ⟨_, hR⟩
        · have := hR i (Or.inr (by omega)); rw [hv1] at this; linarith
        · have := hR i (Or.inl (by omega)); rw [hv1] at this; linarith
      have hA_cl : IsClosed A4 := (isClosed_faceFm 4).union (isClosed_faceF0 4)
      have hB_cl : IsClosed B4 := isClosed_ridgeR 4 1
      have hFm_conn : IsConnected (faceFm 4) := by
        have : ContractibleSpace ↥(faceFm 4) := contractibleSpace_faceFm 4 (by omega)
        exact isConnected_iff_connectedSpace.mpr inferInstance
      have hF0_conn : IsConnected (faceF0 4) := by
        have : ContractibleSpace ↥(faceF0 4) := contractibleSpace_faceF0 4 (by omega) ⟨2, rfl⟩
        exact isConnected_iff_connectedSpace.mpr inferInstance
      have hA_conn : IsConnected A4 := by
        let pt : Fin 2 → ℝ := ![-1, 1]
        have hpt_Fm : pt ∈ faceFm 4 := by
          refine ⟨fun i => ?_, ⟨1, by omega⟩, rfl, rfl⟩
          fin_cases i
          · simp [pt, hv2, hv1]
          · simp [pt, hv1, cosNode_zero]
        have hpt_F0 : pt ∈ faceF0 4 := by
          refine ⟨hpt_Fm.1, ⟨0, by omega⟩, rfl, rfl⟩
        exact ⟨hFm_conn.1.mono Set.subset_union_left, hFm_conn.2.union pt hpt_Fm hpt_F0 hF0_conn.2⟩
      have hB_conn : IsConnected B4 := by
        have : ContractibleSpace ↥B4 := contractibleSpace_ridgeR 4 1 (by omega) le_rfl (by omega)
        exact isConnected_iff_connectedSpace.mpr inferInstance
      obtain ⟨hAB_eq, _, _, _, hccA, hccB⟩ :=
        exactPunct_two_components_of_cube_partition 4 (by omega) A4 B4
          hAB_union hAB_disj hA_cl hB_cl hA_conn hB_conn
      set h := exactPunctHomeoSubcomplexProd 4 (by omega)
      set A : Set (Fin 2 → ℝ) :=
        Subtype.val '' (h ⁻¹' ((Subtype.val ⁻¹' A4 : Set ↥(exactSubcomplex 4)) ×ˢ
          (Set.univ : Set ↥(Set.Ioi (0 : ℝ)))))
      set B : Set (Fin 2 → ℝ) :=
        Subtype.val '' (h ⁻¹' ((Subtype.val ⁻¹' B4 : Set ↥(exactSubcomplex 4)) ×ˢ
          (Set.univ : Set ↥(Set.Ioi (0 : ℝ)))))
      have hB_eq : B = ofCoeffs 4 ⁻¹' ((certCone 4 1 ∩ hyperplaneH 4 1) \ {0}) :=
        ridge1_radial_image_eq 4 le_rfl
      rw [← hAB_eq] at hc
      rcases hc with hcA | hcB
      · obtain ⟨hc0_ex, hc0_C0, hc0_rat, hc0_il⟩ := universal_rat_witness 4 (by omega)
        have hc0_A : (fun _ : Fin 2 => (-1 : ℝ)) ∈ A := by
          have hc0_AB : (fun _ : Fin 2 => (-1 : ℝ)) ∈ A ∪ B := hAB_eq.symm ▸ hc0_ex
          rcases hc0_AB with hA | hB
          · exact hA
          · exfalso
            rw [hB_eq] at hB
            have ht : 0 < il 4 (ofCoeffs 4 (fun _ => -1)) :=
              il_pos_of_ne_zero (by omega) (ofCoeffs_mem_Tspace 4 _) hB.2
            have hB_norm : C ((il 4 (ofCoeffs 4 (fun _ => -1)))⁻¹) * ofCoeffs 4 (fun _ => -1) ∈
                IstarBdry 4 := by
              rw [mem_IstarBdry_iff (by omega)]
              exact ⟨Tspace_C_mul _ (ofCoeffs_mem_Tspace 4 _), by
                rw [il_C_mul_pos 4 (inv_pos.mpr ht), inv_mul_cancel₀ (ne_of_gt ht)]⟩
            have hR : C ((il 4 (ofCoeffs 4 (fun _ => -1)))⁻¹) * ofCoeffs 4 (fun _ => -1) ∈
                Phi 4 '' ridgeR 4 1 := by
              rw [(thm_II_2_b 4 (by omega)).2.2.2.2.2.2 1 le_rfl (by omega)]
              exact ⟨⟨certCone_C_mul_pos_tb (inv_pos.mpr ht) hB.1.1,
                hyperplaneH_C_mul_pos_tb hB.1.2⟩, hB_norm⟩
            have hFm : C ((il 4 (ofCoeffs 4 (fun _ => -1)))⁻¹) * ofCoeffs 4 (fun _ => -1) ∈
                Phi 4 '' faceFm 4 := by
              rw [(thm_II_2_b 4 (by omega)).2.2.2.2.1]
              exact ⟨certCone_C_mul_pos_tb (inv_pos.mpr ht) hc0_C0, hB_norm⟩
            rcases hR with ⟨u1, hu1, heq1⟩
            rcases hFm with ⟨u2, hu2, heq2⟩
            have := Phi_injOn_cubeB (by omega) hu1.1 hu2.1 (heq1.trans heq2.symm)
            subst this
            exact Set.disjoint_left.mp hAB_disj (Or.inl hu2) hu1
        exact ⟨fun _ => -1, (hccA c hcA).symm ▸ hc0_A, hc0_rat, hc0_il⟩
      · have h4b := thm_II_4_b_four 1 one_pos
        have hof_x2 : ofCoeffs 4 ![0, 1 / 2] = C ((1 : ℚ) : ℝ) * X ^ 2 := by
          unfold ofCoeffs sigmaBasis; rw [Fin.sum_univ_two]
          simp only [Fin.val_zero, Fin.val_one, Matrix.cons_val_zero, Matrix.cons_val_one,
            zero_add, Nat.reduceSub, map_zero, zero_mul, zero_add, Rat.cast_one, map_one, one_mul]
          norm_num only
          have h2 : (X ^ 2 + X ^ 2 : ℝ[X]) = C 2 * X ^ 2 := by rw [map_ofNat]; ring
          rw [h2, ← mul_assoc, ← map_mul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, map_one, one_mul]
        have hx2_ne : C ((1 : ℚ) : ℝ) * X ^ 2 ≠ 0 := by
          intro h0; have := congr_arg (fun f : ℝ[X] => f.coeff 2) h0; simp at this
        have hx2_B : (![0, 1 / 2] : Fin 2 → ℝ) ∈ B := by
          rw [hB_eq]; refine ⟨?_, by rw [hof_x2]; exact hx2_ne⟩
          have hex := h4b.2.2.1
          rw [(thm_II_2_b 4 (by omega)).1] at hex
          rcases hex with (hC0 | hC2) | hR
          · exact absurd (Or.inl hC0) h4b.2.2.2.2
          · exact absurd (Or.inr hC2) h4b.2.2.2.2
          · simp only [Set.mem_iUnion, Finset.mem_Ico] at hR
            rcases hR with ⟨r, ⟨hr1, hr2⟩, hCr, hHr⟩
            have hr_eq : r = 1 := by omega
            subst hr_eq; rw [hof_x2]; exact ⟨hCr, hHr⟩
        exact ⟨![0, 1 / 2], (hccB c hcB).symm ▸ hx2_B,
          by rw [hof_x2]; exact h4b.2.1,
          by rw [hof_x2]; exact h4b.2.2.2.1⟩
  refine ⟨⟨?_, fun hnot c hc => let ⟨c', hmem, hrat, _⟩ := hgood hnot c hc; ⟨c', hmem, hrat⟩⟩, hgood⟩
  intro hall h57
  have h57' : n = 5 ∨ n = 7 := by simpa using h57
  obtain ⟨⟨c, hc, hcc⟩, _, hnorat⟩ := thm_II_4_c_five_seven n h57'
  obtain ⟨c', hc', hrat⟩ := hall c hc
  rw [hcc] at hc'
  exact hnorat c' hc' hrat

end

end

end MandelRobinsBoundingErrorAndExactness
