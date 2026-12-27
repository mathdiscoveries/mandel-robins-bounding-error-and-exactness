/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MandelRobinsBoundingErrorAndExactness.Defs
public import MandelRobinsBoundingErrorAndExactness.PartII.HomotopyUtils
public import MandelRobinsBoundingErrorAndExactness.PartII.IndPath
public import MandelRobinsBoundingErrorAndExactness.PartII.SphereDegree

/-!
# Cubical Nerve Theorem, Collar Gluing, and Topology of `exactSubcomplex`

This module formalizes the pure cubical topology of `exactSubcomplex n ⊆ cubeB n`
and all of its certificate-cone slices, delivering:

1. Coordinatewise affine rescaling `cubeBHomeoUnitCube : cubeB n ≃ₜ unitCube (n / 2)`.
2. `cubicalNerveEquiv` gives a homotopy equivalence between a finite union of nonempty closed cube
   faces and the independence complex of their conflict graph. `cubicalNervePointed` fixes the
   chosen face center and corresponding vertex when no other indexed face contains the chosen face.
3. `cubicalCollarGluing` identifies the homotopy type of `UA ∪ UB` with `PointedWedge YA yA YB yB`
   for closed subsets of the respective facets `t_{k-1} = 1` and `t_k = 0` meeting in their ridge,
   subject to the coordinate collar conditions and pointed homotopy equivalences based at a common
   ridge point to the T₁ spaces `YA` and `YB`.
4. Complete homotopy classification and connectedness / component-count theorems for:
   - `exactSubcomplex n` (Theorem II.3(a)),
   - the odd last slice `exactSubcomplex n ∩ {u_0 = cosNode n (n/2)}` (Theorem II.3(b)),
   - the middle slice decomposition `XA, XB` and `XA ∪ XB` (Theorem II.3(b)),
   - all slices `exactSubcomplexSlice n j` (`0 ≤ j ≤ n / 2`), including the `WedgeCase`
     biconditional (via `SphereDegree`), `wedgeDim`, the 11 `badPairs`, component counts,
     and contractibility of components — plus transport wrappers ready for `exactPunct` and
     `exactConePunct`.
-/

set_option autoImplicit false

open Set Filter Topology Real
open scoped BigOperators

namespace MandelRobinsBoundingErrorAndExactness

open PartII

public section

noncomputable section

/-! ## 1. `exactSubcomplex`, `unitCube`, and affine rescaling `cubeB n ≃ₜ unitCube (n / 2)` -/

/-- The standard closed unit cube `[0, 1]^m ⊆ ℝ^m`. -/
@[expose] def unitCube (m : ℕ) : Set (Fin m → ℝ) :=
  {t | ∀ i : Fin m, 0 ≤ t i ∧ t i ≤ 1}

/-- The cubical subcomplex `X(n) = F_m ∪ (Even n ? F_0 : ∅) ∪ ⋃_{1 ≤ k < m} R_k ⊆ B_m`. -/
@[expose] def exactSubcomplex (n : ℕ) : Set (Fin (n / 2) → ℝ) :=
  faceFm n ∪ {u | Even n ∧ u ∈ faceF0 n} ∪ (⋃ k ∈ Finset.Ico 1 (n / 2), ridgeR n k)

/-- The `j`-th slice of `exactSubcomplex n` (`0 ≤ j ≤ n / 2`), matching the preimage of
`E(n) ∩ C_j ∩ ∂Î*` under `Φ`. -/
@[expose] def exactSubcomplexSlice (n j : ℕ) : Set (Fin (n / 2) → ℝ) :=
  if j = 0 then faceFm n
  else if j = n / 2 then
    if Even n then faceF0 n
    else exactSubcomplex n ∩ {u | ∃ i : Fin (n / 2), i.1 = 0 ∧ u i = cosNode n (n / 2)}
  else
    exactSubcomplex n ∩
      {u | ∃ i : Fin (n / 2), (i.1 + j + 1 = n / 2 ∨ i.1 + j = n / 2) ∧ u i = cosNode n j}

private lemma cosNode_zero (n : ℕ) : cosNode n 0 = 1 := by
  simp [cosNode]

private lemma cosNode_half_even {n : ℕ} (hn : 2 ≤ n) (heven : Even n) :
    cosNode n (n / 2) = -1 := by
  unfold cosNode
  obtain ⟨m, rfl⟩ := heven
  have hm : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  have h1 : (m + m) / 2 = m := by omega
  rw [h1]
  have h2 : 2 * π * (m : ℝ) / ((m + m : ℕ) : ℝ) = π := by
    push_cast; field_simp; ring
  rw [h2, Real.cos_pi]

private lemma cosNode_strictAnti {n r₁ r₂ : ℕ} (hn : 2 ≤ n) (hlt : r₁ < r₂) (h2 : r₂ ≤ n / 2) :
    cosNode n r₂ < cosNode n r₁ := by
  unfold cosNode
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hle1 : (0 : ℝ) ≤ 2 * π * (r₁ : ℝ) / n := by positivity
  have hle2 : 2 * π * (r₂ : ℝ) / n ≤ π := by
    rw [div_le_iff₀ hn_pos]
    have h2r : (2 * r₂ : ℕ) ≤ n := by omega
    have h2r' : 2 * (r₂ : ℝ) ≤ (n : ℝ) := by exact_mod_cast h2r
    nlinarith [Real.pi_pos]
  have hlt' : 2 * π * (r₁ : ℝ) / n < 2 * π * (r₂ : ℝ) / n := by
    rw [div_lt_div_iff_of_pos_right hn_pos]
    have hr : (r₁ : ℝ) < (r₂ : ℝ) := by exact_mod_cast hlt
    nlinarith [Real.pi_pos]
  exact Real.strictAntiOn_cos ⟨hle1, le_trans (le_of_lt hlt') hle2⟩
    ⟨le_trans hle1 (le_of_lt hlt'), hle2⟩ hlt'

private lemma cosNode_slot_lt {n : ℕ} (hn : 2 ≤ n) (i : Fin (n / 2)) :
    cosNode n (n / 2 - i.1) < cosNode n (n / 2 - i.1 - 1) :=
  cosNode_strictAnti hn (by omega) (by omega)

lemma exactSubcomplex_subset_cubeB (n : ℕ) : exactSubcomplex n ⊆ cubeB n := by
  rintro u ((hFm | ⟨_, hF0⟩) | hR)
  · exact hFm.1
  · exact hF0.1
  · simp only [Set.mem_iUnion] at hR
    obtain ⟨k, _, hk⟩ := hR
    exact hk.1

lemma isClosed_cubeB (n : ℕ) : IsClosed (cubeB n) := by
  have heq : cubeB n = ⋂ i : Fin (n / 2),
      {u : Fin (n / 2) → ℝ | cosNode n (n / 2 - i.1) ≤ u i} ∩
      {u : Fin (n / 2) → ℝ | u i ≤ cosNode n (n / 2 - i.1 - 1)} := by
    ext u; simp [cubeB]
  rw [heq]
  exact isClosed_iInter fun i =>
    (isClosed_le continuous_const (continuous_apply i)).inter
      (isClosed_le (continuous_apply i) continuous_const)

lemma isClosed_unitCube (m : ℕ) : IsClosed (unitCube m) := by
  have heq : unitCube m = ⋂ i : Fin m,
      {t : Fin m → ℝ | (0 : ℝ) ≤ t i} ∩ {t : Fin m → ℝ | t i ≤ 1} := by
    ext t; simp [unitCube]
  rw [heq]
  exact isClosed_iInter fun i =>
    (isClosed_le continuous_const (continuous_apply i)).inter
      (isClosed_le (continuous_apply i) continuous_const)

lemma isClosed_faceFm (n : ℕ) : IsClosed (faceFm n) := by
  have heq : faceFm n = cubeB n ∩ ⋃ i ∈ Finset.univ.filter (fun i : Fin (n / 2) => i.1 + 1 = n / 2),
      {u : Fin (n / 2) → ℝ | u i = 1} := by
    ext u; simp [faceFm]
  rw [heq]
  exact (isClosed_cubeB n).inter (isClosed_biUnion_finset fun i _ =>
    isClosed_eq (continuous_apply i) continuous_const)

lemma isClosed_faceF0 (n : ℕ) : IsClosed (faceF0 n) := by
  have heq : faceF0 n = cubeB n ∩ ⋃ i ∈ Finset.univ.filter (fun i : Fin (n / 2) => i.1 = 0),
      {u : Fin (n / 2) → ℝ | u i = -1} := by
    ext u; simp [faceF0]
  rw [heq]
  exact (isClosed_cubeB n).inter (isClosed_biUnion_finset fun i _ =>
    isClosed_eq (continuous_apply i) continuous_const)

lemma isClosed_ridgeR (n k : ℕ) : IsClosed (ridgeR n k) := by
  have heq : ridgeR n k = cubeB n ∩ ⋂ i : Fin (n / 2),
      {u : Fin (n / 2) → ℝ | (i.1 + 1 = k ∨ i.1 = k) → u i = cosNode n (n / 2 - k)} := by
    ext u; simp [ridgeR]
  rw [heq]
  refine (isClosed_cubeB n).inter (isClosed_iInter fun i => ?_)
  by_cases h : i.1 + 1 = k ∨ i.1 = k
  · simp only [h, true_implies]
    exact isClosed_eq (continuous_apply i) continuous_const
  · simp only [h, false_implies, Set.ofPred_true]
    exact isClosed_univ

lemma isClosed_exactSubcomplex (n : ℕ) : IsClosed (exactSubcomplex n) := by
  unfold exactSubcomplex
  refine ((isClosed_faceFm n).union ?_).union (isClosed_biUnion_finset fun k _ => isClosed_ridgeR n k)
  by_cases he : Even n
  · simp [he, isClosed_faceF0 n]
  · simp [he]

/-- Coordinatewise affine rescaling `cubeB n ≃ₜ unitCube (n / 2)` for `2 ≤ n`. -/
def cubeBHomeoUnitCube (n : ℕ) (hn : 2 ≤ n) : cubeB n ≃ₜ unitCube (n / 2) where
  toFun u := ⟨fun i => (u.1 i - cosNode n (n / 2 - i.1)) /
      (cosNode n (n / 2 - i.1 - 1) - cosNode n (n / 2 - i.1)), fun i => by
    have hlt := cosNode_slot_lt hn i
    have hden : 0 < cosNode n (n / 2 - i.1 - 1) - cosNode n (n / 2 - i.1) := sub_pos.mpr hlt
    have hui := u.2 i
    exact ⟨div_nonneg (sub_nonneg.mpr hui.1) (le_of_lt hden),
      (div_le_one hden).mpr (sub_le_sub_right hui.2 _)⟩⟩
  invFun t := ⟨fun i => cosNode n (n / 2 - i.1) +
      t.1 i * (cosNode n (n / 2 - i.1 - 1) - cosNode n (n / 2 - i.1)), fun i => by
    have hlt := cosNode_slot_lt hn i
    have hden : 0 ≤ cosNode n (n / 2 - i.1 - 1) - cosNode n (n / 2 - i.1) := sub_nonneg.mpr (le_of_lt hlt)
    have hti := t.2 i
    constructor <;> nlinarith⟩
  left_inv u := by
    apply Subtype.ext; ext i
    have hne : cosNode n (n / 2 - i.1 - 1) - cosNode n (n / 2 - i.1) ≠ 0 :=
      ne_of_gt (sub_pos.mpr (cosNode_slot_lt hn i))
    change cosNode n (n / 2 - i.1) +
      ((u.1 i - cosNode n (n / 2 - i.1)) / (cosNode n (n / 2 - i.1 - 1) - cosNode n (n / 2 - i.1))) *
      (cosNode n (n / 2 - i.1 - 1) - cosNode n (n / 2 - i.1)) = u.1 i
    rw [div_mul_cancel₀ _ hne]; ring
  right_inv t := by
    apply Subtype.ext; ext i
    have hne : cosNode n (n / 2 - i.1 - 1) - cosNode n (n / 2 - i.1) ≠ 0 :=
      ne_of_gt (sub_pos.mpr (cosNode_slot_lt hn i))
    change (cosNode n (n / 2 - i.1) +
      t.1 i * (cosNode n (n / 2 - i.1 - 1) - cosNode n (n / 2 - i.1)) - cosNode n (n / 2 - i.1)) /
      (cosNode n (n / 2 - i.1 - 1) - cosNode n (n / 2 - i.1)) = t.1 i
    rw [add_sub_cancel_left, mul_div_cancel_right₀ _ hne]
  continuous_toFun := Continuous.subtype_mk (continuous_pi fun i =>
    (((continuous_apply i).comp continuous_subtype_val).sub continuous_const).div_const _) _
  continuous_invFun := Continuous.subtype_mk (continuous_pi fun i =>
    continuous_const.add (((continuous_apply i).comp continuous_subtype_val).mul continuous_const)) _

/-- Any subset `S ⊆ cubeB n` is homeomorphic to its image in `unitCube (n / 2)`. -/
def cubeBSubsetHomeo (n : ℕ) (hn : 2 ≤ n) (S : Set (Fin (n / 2) → ℝ)) (hS : S ⊆ cubeB n)
    (T : Set (Fin (n / 2) → ℝ)) (hT : T ⊆ unitCube (n / 2))
    (himg : ∀ (u : cubeB n), u.1 ∈ S ↔ (cubeBHomeoUnitCube n hn u).1 ∈ T) :
    S ≃ₜ T where
  toFun u := ⟨(cubeBHomeoUnitCube n hn ⟨u.1, hS u.2⟩).1, (himg ⟨u.1, hS u.2⟩).mp u.2⟩
  invFun t := ⟨((cubeBHomeoUnitCube n hn).symm ⟨t.1, hT t.2⟩).1, by
    have h := (himg ((cubeBHomeoUnitCube n hn).symm ⟨t.1, hT t.2⟩)).mpr
    rw [(cubeBHomeoUnitCube n hn).apply_symm_apply] at h
    exact h t.2⟩
  left_inv u := by
    apply Subtype.ext
    have h := congrArg Subtype.val ((cubeBHomeoUnitCube n hn).left_inv ⟨u.1, hS u.2⟩)
    exact h
  right_inv t := by
    apply Subtype.ext
    have h := congrArg Subtype.val ((cubeBHomeoUnitCube n hn).right_inv ⟨t.1, hT t.2⟩)
    exact h
  continuous_toFun := Continuous.subtype_mk
    (continuous_subtype_val.comp ((cubeBHomeoUnitCube n hn).continuous.comp
      (Continuous.subtype_mk continuous_subtype_val fun u => hS u.2))) _
  continuous_invFun := Continuous.subtype_mk
    (continuous_subtype_val.comp ((cubeBHomeoUnitCube n hn).symm.continuous.comp
      (Continuous.subtype_mk continuous_subtype_val fun t => hT t.2))) _

lemma cubeBHomeoUnitCube_eq_zero_iff {n : ℕ} (hn : 2 ≤ n) (u : cubeB n) (i : Fin (n / 2)) :
    (cubeBHomeoUnitCube n hn u).1 i = 0 ↔ u.1 i = cosNode n (n / 2 - i.1) := by
  have hne : cosNode n (n / 2 - i.1 - 1) - cosNode n (n / 2 - i.1) ≠ 0 :=
    ne_of_gt (sub_pos.mpr (cosNode_slot_lt hn i))
  change (u.1 i - cosNode n (n / 2 - i.1)) / (cosNode n (n / 2 - i.1 - 1) - cosNode n (n / 2 - i.1)) = 0 ↔ _
  rw [div_eq_zero_iff, or_iff_left hne, sub_eq_zero]

lemma cubeBHomeoUnitCube_eq_one_iff {n : ℕ} (hn : 2 ≤ n) (u : cubeB n) (i : Fin (n / 2)) :
    (cubeBHomeoUnitCube n hn u).1 i = 1 ↔ u.1 i = cosNode n (n / 2 - i.1 - 1) := by
  have hne : cosNode n (n / 2 - i.1 - 1) - cosNode n (n / 2 - i.1) ≠ 0 :=
    ne_of_gt (sub_pos.mpr (cosNode_slot_lt hn i))
  change (u.1 i - cosNode n (n / 2 - i.1)) / (cosNode n (n / 2 - i.1 - 1) - cosNode n (n / 2 - i.1)) = 1 ↔ _
  rw [div_eq_one_iff_eq hne]
  constructor <;> intro h <;> linarith

lemma contractibleSpace_of_convex_nonempty {m : ℕ} {S : Set (Fin m → ℝ)}
    (hconv : Convex ℝ S) (hne : S.Nonempty) : ContractibleSpace S := by
  obtain ⟨x₀, hx₀⟩ := hne
  have hmem : ∀ p : unitInterval × S, (1 - (p.1 : ℝ)) • x₀ + (p.1 : ℝ) • p.2.1 ∈ S := fun p =>
    hconv hx₀ p.2.2 (sub_nonneg.mpr p.1.2.2) p.1.2.1 (by ring)
  refine ContractibleSpace.mk ⟨{
    toFun := ContinuousMap.const S ()
    invFun := ContinuousMap.const Unit ⟨x₀, hx₀⟩
    left_inv := ⟨{
      toFun := fun p => ⟨(1 - (p.1 : ℝ)) • x₀ + (p.1 : ℝ) • p.2.1, hmem p⟩
      continuous_toFun := Continuous.subtype_mk
        (((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul continuous_const).add
          ((continuous_subtype_val.comp continuous_fst).smul
            (continuous_subtype_val.comp continuous_snd))) hmem
      map_zero_left := fun x => by apply Subtype.ext; ext i; simp
      map_one_left := fun x => by apply Subtype.ext; ext i; simp
    }⟩
    right_inv := ⟨ContinuousMap.Homotopy.refl _⟩
  }⟩

lemma contractibleSpace_faceFm (n : ℕ) (hn : 2 ≤ n) : ContractibleSpace (faceFm n) := by
  have hm : 0 < n / 2 := by omega
  refine contractibleSpace_of_convex_nonempty ?_ ?_
  · rintro u ⟨huB, i, hi, hui⟩ v ⟨hvB, j, hj, hvj⟩ a b ha hb hab
    have hij : i = j := Fin.ext (by omega)
    subst hij
    refine ⟨fun r => ⟨?_, ?_⟩, i, hi, ?_⟩
    · change cosNode n (n / 2 - r.1) ≤ a * u r + b * v r
      calc cosNode n (n / 2 - r.1)
          = a * cosNode n (n / 2 - r.1) + b * cosNode n (n / 2 - r.1) := by
            linear_combination -cosNode n (n / 2 - r.1) * hab
        _ ≤ a * u r + b * v r :=
            add_le_add (mul_le_mul_of_nonneg_left (huB r).1 ha) (mul_le_mul_of_nonneg_left (hvB r).1 hb)
    · change a * u r + b * v r ≤ cosNode n (n / 2 - r.1 - 1)
      calc a * u r + b * v r
          ≤ a * cosNode n (n / 2 - r.1 - 1) + b * cosNode n (n / 2 - r.1 - 1) :=
            add_le_add (mul_le_mul_of_nonneg_left (huB r).2 ha) (mul_le_mul_of_nonneg_left (hvB r).2 hb)
        _ = cosNode n (n / 2 - r.1 - 1) := by
            linear_combination cosNode n (n / 2 - r.1 - 1) * hab
    · simp [hui, hvj]; linarith
  · refine ⟨fun i => cosNode n (n / 2 - i.1 - 1), fun i => ⟨le_of_lt (cosNode_slot_lt hn i), le_rfl⟩,
      ⟨n / 2 - 1, by omega⟩, show (n / 2 - 1) + 1 = n / 2 by omega, ?_⟩
    have h0 : n / 2 - (n / 2 - 1) - 1 = 0 := by omega
    simp [h0, cosNode_zero]

lemma contractibleSpace_faceF0 (n : ℕ) (hn : 2 ≤ n) (heven : Even n) : ContractibleSpace (faceF0 n) := by
  have hm : 0 < n / 2 := by omega
  refine contractibleSpace_of_convex_nonempty ?_ ?_
  · rintro u ⟨huB, i, hi, hui⟩ v ⟨hvB, j, hj, hvj⟩ a b ha hb hab
    have hij : i = j := Fin.ext (by omega)
    subst hij
    refine ⟨fun r => ⟨?_, ?_⟩, i, hi, ?_⟩
    · change cosNode n (n / 2 - r.1) ≤ a * u r + b * v r
      calc cosNode n (n / 2 - r.1)
          = a * cosNode n (n / 2 - r.1) + b * cosNode n (n / 2 - r.1) := by
            linear_combination -cosNode n (n / 2 - r.1) * hab
        _ ≤ a * u r + b * v r :=
            add_le_add (mul_le_mul_of_nonneg_left (huB r).1 ha) (mul_le_mul_of_nonneg_left (hvB r).1 hb)
    · change a * u r + b * v r ≤ cosNode n (n / 2 - r.1 - 1)
      calc a * u r + b * v r
          ≤ a * cosNode n (n / 2 - r.1 - 1) + b * cosNode n (n / 2 - r.1 - 1) :=
            add_le_add (mul_le_mul_of_nonneg_left (huB r).2 ha) (mul_le_mul_of_nonneg_left (hvB r).2 hb)
        _ = cosNode n (n / 2 - r.1 - 1) := by
            linear_combination cosNode n (n / 2 - r.1 - 1) * hab
    · simp [hui, hvj]; linarith
  · refine ⟨fun i => cosNode n (n / 2 - i.1), fun i => ⟨le_rfl, le_of_lt (cosNode_slot_lt hn i)⟩,
      ⟨0, hm⟩, rfl, ?_⟩
    simp [cosNode_half_even hn heven]

lemma contractibleSpace_ridgeR (n k : ℕ) (hn : 2 ≤ n) (hk1 : 1 ≤ k) (hk2 : k < n / 2) :
    ContractibleSpace (ridgeR n k) := by
  have _ := hk1
  refine contractibleSpace_of_convex_nonempty ?_ ?_
  · rintro u ⟨huB, huR⟩ v ⟨hvB, hvR⟩ a b ha hb hab
    refine ⟨fun r => ⟨?_, ?_⟩, fun i hi => ?_⟩
    · change cosNode n (n / 2 - r.1) ≤ a * u r + b * v r
      calc cosNode n (n / 2 - r.1)
          = a * cosNode n (n / 2 - r.1) + b * cosNode n (n / 2 - r.1) := by
            linear_combination -cosNode n (n / 2 - r.1) * hab
        _ ≤ a * u r + b * v r :=
            add_le_add (mul_le_mul_of_nonneg_left (huB r).1 ha) (mul_le_mul_of_nonneg_left (hvB r).1 hb)
    · change a * u r + b * v r ≤ cosNode n (n / 2 - r.1 - 1)
      calc a * u r + b * v r
          ≤ a * cosNode n (n / 2 - r.1 - 1) + b * cosNode n (n / 2 - r.1 - 1) :=
            add_le_add (mul_le_mul_of_nonneg_left (huB r).2 ha) (mul_le_mul_of_nonneg_left (hvB r).2 hb)
        _ = cosNode n (n / 2 - r.1 - 1) := by
            linear_combination cosNode n (n / 2 - r.1 - 1) * hab
    · simp [huR i hi, hvR i hi]; linear_combination (cosNode n (n / 2 - k)) * hab
  · refine ⟨fun i => if i.1 + 1 = k then cosNode n (n / 2 - k) else cosNode n (n / 2 - i.1), ?_, ?_⟩
    · intro i
      by_cases h : i.1 + 1 = k
      · simp only [h, ↓reduceIte]
        have hsub : n / 2 - i.1 - 1 = n / 2 - k := by omega
        rw [← hsub]
        exact ⟨le_of_lt (cosNode_slot_lt hn i), le_rfl⟩
      · simp only [h, ↓reduceIte]
        exact ⟨le_rfl, le_of_lt (cosNode_slot_lt hn i)⟩
    · intro i hi
      rcases hi with h | h
      · simp [h]
      · simp [h]

/-! ## 2. General Cubical Nerve Theorem on `[0, 1]^m` (Unpointed & Strictly Pointed) -/

section CubicalNerveGeneral

variable {m : ℕ} {V : Type*} [Fintype V] [DecidableEq V]

/-- Closed face of `[0, 1]^m` fixing coordinates in `zeros v` to `0` and in `ones v` to `1`. -/
def cubicalFace (m : ℕ) (zeros ones : V → Finset (Fin m)) (v : V) : Set (Fin m → ℝ) :=
  {t ∈ unitCube m | (∀ i ∈ zeros v, t i = 0) ∧ (∀ i ∈ ones v, t i = 1)}

/-- Union of a finite family of closed faces of `[0, 1]^m`. -/
def cubicalUnion (m : ℕ) (zeros ones : V → Finset (Fin m)) : Set (Fin m → ℝ) :=
  ⋃ v : V, cubicalFace m zeros ones v

/-- The conflict graph on `V`: `v` and `w` are adjacent iff `K_v ∩ K_w = ∅`. -/
def conflictGraph (zeros ones : V → Finset (Fin m))
    (hdisj : ∀ v, Disjoint (zeros v) (ones v)) : SimpleGraph V where
  Adj v w := ¬ (Disjoint (zeros v) (ones w) ∧ Disjoint (ones v) (zeros w))
  symm := ⟨fun _ _ h ⟨h1, h2⟩ => h ⟨h2.symm, h1.symm⟩⟩
  loopless := ⟨fun v h => h ⟨hdisj v, (hdisj v).symm⟩⟩

/-- The center point of face `v`: `0` on `zeros v`, `1` on `ones v`, `1/2` elsewhere. -/
def cubicalFaceCenter (m : ℕ) (zeros ones : V → Finset (Fin m)) (v : V) : Fin m → ℝ :=
  fun i => if i ∈ zeros v then 0 else if i ∈ ones v then 1 else 1 / 2

omit [Fintype V] [DecidableEq V] in
lemma cubicalFaceCenter_mem_face (zeros ones : V → Finset (Fin m))
    (hdisj : ∀ v, Disjoint (zeros v) (ones v)) (v : V) :
    cubicalFaceCenter m zeros ones v ∈ cubicalFace m zeros ones v := by
  refine ⟨fun i => ?_, fun i hi => ?_, fun i hi => ?_⟩
  · unfold cubicalFaceCenter; split_ifs <;> constructor <;> norm_num
  · unfold cubicalFaceCenter; simp [hi]
  · unfold cubicalFaceCenter
    have hni : i ∉ zeros v := Finset.disjoint_right.mp (hdisj v) hi
    simp [hni, hi]

omit [Fintype V] [DecidableEq V] in
lemma cubicalFaceCenter_mem_union (zeros ones : V → Finset (Fin m))
    (hdisj : ∀ v, Disjoint (zeros v) (ones v)) (v : V) :
    cubicalFaceCenter m zeros ones v ∈ cubicalUnion m zeros ones :=
  Set.mem_iUnion.mpr ⟨v, cubicalFaceCenter_mem_face zeros ones hdisj v⟩

/-- Vertex `v₀` of `realization V (indComplex G)`. -/
def indVertex {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (v₀ : V) :
    realization V (indComplex G) :=
  ⟨fun w => if w = v₀ then 1 else 0, by
    refine ⟨fun w => by dsimp only; split_ifs <;> norm_num, by simp, ?_, ?_⟩
    · refine ⟨v₀, ?_⟩; simp
    · intro a ha b hb hne
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at ha hb
      have ha' : a = v₀ := by by_contra h; exact ha (by simp [h])
      have hb' : b = v₀ := by by_contra h; exact hb (by simp [h])
      exact absurd (ha'.trans hb'.symm) hne⟩

/-- Graph isomorphism induces a homeomorphism of independence-complex realizations. -/
def realizationIsoHomeo {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    realization V (indComplex G) ≃ₜ realization W (indComplex H) where
  toFun x := ⟨fun w => x.1 (e.symm w), by
    refine ⟨fun w => x.2.1 (e.symm w), ?_, ?_, ?_⟩
    · rw [← x.2.2.1]; exact Fintype.sum_equiv e.symm _ _ fun _ => rfl
    · obtain ⟨v, hv⟩ := x.2.2.2.1
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
      exact ⟨e v, by simp [hv]⟩
    · intro w₁ hw₁ w₂ hw₂ hne hadj
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hw₁ hw₂
      have hv1 : e.symm w₁ ∈ (Finset.univ.filter fun v => x.1 v ≠ 0 : Set V) := by simp [hw₁]
      have hv2 : e.symm w₂ ∈ (Finset.univ.filter fun v => x.1 v ≠ 0 : Set V) := by simp [hw₂]
      have hnev : e.symm w₁ ≠ e.symm w₂ := fun h => hne (e.symm.injective h)
      exact x.2.2.2.2 hv1 hv2 hnev (e.symm.map_rel_iff.mpr hadj)⟩
  invFun y := ⟨fun v => y.1 (e v), by
    refine ⟨fun v => y.2.1 (e v), ?_, ?_, ?_⟩
    · rw [← y.2.2.1]; exact Fintype.sum_equiv e _ _ fun _ => rfl
    · obtain ⟨w, hw⟩ := y.2.2.2.1
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
      exact ⟨e.symm w, by simp [hw]⟩
    · intro v₁ hv₁ v₂ hv₂ hne hadj
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hv₁ hv₂
      have hw1 : e v₁ ∈ (Finset.univ.filter fun w => y.1 w ≠ 0 : Set W) := by simp [hv₁]
      have hw2 : e v₂ ∈ (Finset.univ.filter fun w => y.1 w ≠ 0 : Set W) := by simp [hv₂]
      have hnew : e v₁ ≠ e v₂ := fun h => hne (e.injective h)
      exact y.2.2.2.2 hw1 hw2 hnew (e.map_rel_iff.mpr hadj)⟩
  left_inv x := by apply Subtype.ext; ext v; simp
  right_inv y := by apply Subtype.ext; ext w; simp
  continuous_toFun := by
    exact Continuous.subtype_mk
      (continuous_pi fun w => (continuous_apply (e.symm w)).comp
        (continuous_subtype_val (p := fun x : V → ℝ => x ∈ realization V (indComplex G)))) _
  continuous_invFun := by
    exact Continuous.subtype_mk
      (continuous_pi fun v => (continuous_apply (e v)).comp
        (continuous_subtype_val (p := fun y : W → ℝ => y ∈ realization W (indComplex H)))) _

lemma realizationIsoHomeo_vertex {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (v₀ : V) :
    realizationIsoHomeo e (indVertex G v₀) = indVertex H (e v₀) := by
  apply Subtype.ext; ext w
  change (if e.symm w = v₀ then (1 : ℝ) else 0) = if w = e v₀ then 1 else 0
  simp [RelIso.symm_apply_eq]

/-- `L^∞` distance from `t ∈ [0, 1]^m` to the face `(zeros v, ones v)`. -/
private def faceDistClean (m : ℕ) (zeros ones : V → Finset (Fin m)) (v : V) (t : Fin m → ℝ) : ℝ :=
  max ((zeros v).fold max 0 fun i => t i) ((ones v).fold max 0 fun i => 1 - t i)

private lemma continuous_finset_fold_max {α ι : Type*} [TopologicalSpace α] (s : Finset ι)
    (f : ι → α → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x => s.fold max (0 : ℝ) fun i => f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    simp_rw [Finset.fold_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).max (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma le_finset_fold_max {ι : Type*} (s : Finset ι) (f : ι → ℝ) {i : ι} (hi : i ∈ s) :
    f i ≤ s.fold max (0 : ℝ) f := by
  classical
  induction s using Finset.induction_on with
  | empty => exact absurd hi (Finset.notMem_empty _)
  | insert a s ha ih =>
    rw [Finset.fold_insert ha]
    rcases Finset.mem_insert.mp hi with rfl | hmem
    · exact le_max_left _ _
    · exact le_trans (ih hmem) (le_max_right _ _)

private lemma zero_le_finset_fold_max {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    0 ≤ s.fold max (0 : ℝ) f := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.fold_insert ha]
    exact le_trans ih (le_max_right _ _)

private lemma finset_fold_max_le {ι : Type*} (s : Finset ι) (f : ι → ℝ) {c : ℝ}
    (hc : 0 ≤ c) (hf : ∀ i ∈ s, f i ≤ c) : s.fold max (0 : ℝ) f ≤ c := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hc
  | insert a s ha ih =>
    rw [Finset.fold_insert ha]
    exact max_le (hf a (Finset.mem_insert_self a s)) (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma finset_fold_max_lt {ι : Type*} (s : Finset ι) (f : ι → ℝ) {c : ℝ}
    (hc : 0 < c) (hf : ∀ i ∈ s, f i < c) : s.fold max (0 : ℝ) f < c := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hc
  | insert a s ha ih =>
    rw [Finset.fold_insert ha]
    exact max_lt (hf a (Finset.mem_insert_self a s)) (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

omit [Fintype V] [DecidableEq V] in
private lemma continuous_faceDistClean (zeros ones : V → Finset (Fin m)) (v : V) :
    Continuous (faceDistClean m zeros ones v) :=
  (continuous_finset_fold_max (zeros v) (fun i (t : Fin m → ℝ) => t i) (fun i _ => continuous_apply i)).max
    (continuous_finset_fold_max (ones v) (fun i (t : Fin m → ℝ) => 1 - t i) (fun i _ => continuous_const.sub (continuous_apply i)))

omit [Fintype V] [DecidableEq V] in
private lemma faceDistClean_nonneg (zeros ones : V → Finset (Fin m)) (v : V) (t : Fin m → ℝ) :
    0 ≤ faceDistClean m zeros ones v t :=
  le_trans (zero_le_finset_fold_max _ _) (le_max_left _ _)

omit [Fintype V] [DecidableEq V] in
private lemma faceDistClean_eq_zero_of_mem (zeros ones : V → Finset (Fin m)) {v : V} {t : Fin m → ℝ}
    (ht : t ∈ cubicalFace m zeros ones v) : faceDistClean m zeros ones v t = 0 := by
  refine le_antisymm ?_ (faceDistClean_nonneg zeros ones v t)
  exact max_le (finset_fold_max_le _ _ le_rfl fun i hi => by rw [ht.2.1 i hi])
    (finset_fold_max_le _ _ le_rfl fun i hi => by rw [ht.2.2 i hi, sub_self])

/-- Weight `α_v(t) = max(0, 1/2 - d_v(t))`. -/
private def faceWeight (m : ℕ) (zeros ones : V → Finset (Fin m)) (v : V) (t : Fin m → ℝ) : ℝ :=
  max 0 (1 / 2 - faceDistClean m zeros ones v t)

omit [Fintype V] [DecidableEq V] in
private lemma continuous_faceWeight (zeros ones : V → Finset (Fin m)) (v : V) :
    Continuous (faceWeight m zeros ones v) :=
  continuous_const.max (continuous_const.sub (continuous_faceDistClean zeros ones v))

omit [Fintype V] [DecidableEq V] in
private lemma faceWeight_nonneg (zeros ones : V → Finset (Fin m)) (v : V) (t : Fin m → ℝ) :
    0 ≤ faceWeight m zeros ones v t := le_max_left _ _

omit [Fintype V] [DecidableEq V] in
private lemma faceWeight_le_half (zeros ones : V → Finset (Fin m)) (v : V) (t : Fin m → ℝ) :
    faceWeight m zeros ones v t ≤ 1 / 2 :=
  max_le (by norm_num) (by linarith [faceDistClean_nonneg zeros ones v t])

omit [Fintype V] [DecidableEq V] in
private lemma faceWeight_eq_half_of_mem (zeros ones : V → Finset (Fin m)) {v : V} {t : Fin m → ℝ}
    (ht : t ∈ cubicalFace m zeros ones v) : faceWeight m zeros ones v t = 1 / 2 := by
  unfold faceWeight
  rw [faceDistClean_eq_zero_of_mem zeros ones ht, sub_zero, max_eq_right (by norm_num)]

omit [DecidableEq V] in
private lemma faceWeight_sum_pos (zeros ones : V → Finset (Fin m)) {t : Fin m → ℝ}
    (ht : t ∈ cubicalUnion m zeros ones) : 0 < ∑ v : V, faceWeight m zeros ones v t := by
  obtain ⟨v₀, hv₀⟩ := Set.mem_iUnion.mp ht
  have hle : faceWeight m zeros ones v₀ t ≤ ∑ v : V, faceWeight m zeros ones v t :=
    Finset.single_le_sum (fun v _ => faceWeight_nonneg zeros ones v t) (Finset.mem_univ v₀)
  rw [faceWeight_eq_half_of_mem zeros ones hv₀] at hle
  linarith

omit [Fintype V] [DecidableEq V] in
private lemma faceWeight_conflict_zero (zeros ones : V → Finset (Fin m))
    (hdisj : ∀ v, Disjoint (zeros v) (ones v)) {v w : V}
    (hadj : (conflictGraph zeros ones hdisj).Adj v w) (t : Fin m → ℝ) :
    faceWeight m zeros ones v t = 0 ∨ faceWeight m zeros ones w t = 0 := by
  have hcon : ¬ Disjoint (zeros v) (ones w) ∨ ¬ Disjoint (ones v) (zeros w) :=
    not_and_or.mp hadj
  rcases hcon with h1 | h2
  · rw [Finset.not_disjoint_iff] at h1
    obtain ⟨i, hiv, hiw⟩ := h1
    have hdv : t i ≤ faceDistClean m zeros ones v t :=
      le_trans (le_finset_fold_max (zeros v) (fun r => t r) hiv) (le_max_left _ _)
    have hdw : 1 - t i ≤ faceDistClean m zeros ones w t :=
      le_trans (le_finset_fold_max (ones w) (fun r => 1 - t r) hiw) (le_max_right _ _)
    rcases le_total (1 / 2 : ℝ) (t i) with hge | hle
    · left; exact max_eq_left (by linarith)
    · right; exact max_eq_left (by linarith)
  · rw [Finset.not_disjoint_iff] at h2
    obtain ⟨i, hiv, hiw⟩ := h2
    have hdv : 1 - t i ≤ faceDistClean m zeros ones v t :=
      le_trans (le_finset_fold_max (ones v) (fun r => 1 - t r) hiv) (le_max_right _ _)
    have hdw : t i ≤ faceDistClean m zeros ones w t :=
      le_trans (le_finset_fold_max (zeros w) (fun r => t r) hiw) (le_max_left _ _)
    rcases le_total (1 / 2 : ℝ) (t i) with hge | hle
    · right; exact max_eq_left (by linarith)
    · left; exact max_eq_left (by linarith)

/-- Core forward map `U → realization V (indComplex (conflictGraph ...))`. -/
private def cubicalToNerveMap (zeros ones : V → Finset (Fin m))
    (hdisj : ∀ v, Disjoint (zeros v) (ones v)) :
    C(cubicalUnion m zeros ones, realization V (indComplex (conflictGraph zeros ones hdisj))) :=
  have hmem : ∀ t : cubicalUnion m zeros ones,
      (fun v => faceWeight m zeros ones v t.1 / ∑ w : V, faceWeight m zeros ones w t.1) ∈
        realization V (indComplex (conflictGraph zeros ones hdisj)) := fun t => by
    have hpos := faceWeight_sum_pos zeros ones t.2
    refine ⟨fun v => div_nonneg (faceWeight_nonneg zeros ones v t.1) (le_of_lt hpos), ?_, ?_, ?_⟩
    · rw [← Finset.sum_div, div_self (ne_of_gt hpos)]
    · obtain ⟨v₀, hv₀⟩ := Set.mem_iUnion.mp t.2
      refine ⟨v₀, ?_⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [faceWeight_eq_half_of_mem zeros ones hv₀]
      exact ne_of_gt (div_pos (by norm_num) hpos)
    · intro v hv w hw _ hadj
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hv hw
      rcases faceWeight_conflict_zero zeros ones hdisj hadj t.1 with h0 | h0
      · exact hv (by rw [h0, zero_div])
      · exact hw (by rw [h0, zero_div])
  ⟨fun t => ⟨fun v => faceWeight m zeros ones v t.1 / ∑ w : V, faceWeight m zeros ones w t.1, hmem t⟩,
    Continuous.subtype_mk (continuous_pi fun v =>
      ((continuous_faceWeight zeros ones v).comp continuous_subtype_val).div
        (continuous_finsetSum _ fun w _ => (continuous_faceWeight zeros ones w).comp continuous_subtype_val)
        (fun t => ne_of_gt (faceWeight_sum_pos zeros ones t.2))) hmem⟩

/-- Maximum of `0` and the coordinates of `x`, used to normalize the backward map. -/
private def nerveMaxCoord (x : V → ℝ) : ℝ :=
  Finset.univ.fold max (0 : ℝ) x

omit [DecidableEq V] in
private lemma nerveMaxCoord_pos {G : SimpleGraph V} (x : realization V (indComplex G)) :
    0 < nerveMaxCoord x.1 := by
  obtain ⟨v₀, hv₀⟩ := x.2.2.2.1
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv₀
  have hpos : 0 < x.1 v₀ := lt_of_le_of_ne (x.2.1 v₀) hv₀.symm
  exact lt_of_lt_of_le hpos (le_finset_fold_max Finset.univ x.1 (Finset.mem_univ v₀))

omit [DecidableEq V] in
private lemma exists_eq_nerveMaxCoord {G : SimpleGraph V} (x : realization V (indComplex G)) :
    ∃ v : V, x.1 v = nerveMaxCoord x.1 := by
  have hne : (Finset.univ : Finset V).Nonempty := by
    obtain ⟨v₀, _⟩ := x.2.2.2.1; exact ⟨v₀, Finset.mem_univ v₀⟩
  obtain ⟨v, _, hvmax⟩ := Finset.exists_max_image Finset.univ x.1 hne
  refine ⟨v, le_antisymm (le_finset_fold_max Finset.univ x.1 (Finset.mem_univ v)) ?_⟩
  exact finset_fold_max_le Finset.univ x.1 (x.2.1 v) fun w _ => hvmax w (Finset.mem_univ w)

private def nerveNormWeight (x : V → ℝ) (v : V) : ℝ :=
  x v / nerveMaxCoord x

private def nerveZ (zeros : V → Finset (Fin m)) (x : V → ℝ) (i : Fin m) : ℝ :=
  (Finset.univ.filter fun v => i ∈ zeros v).fold max 0 (nerveNormWeight x)

private def nerveO (ones : V → Finset (Fin m)) (x : V → ℝ) (i : Fin m) : ℝ :=
  (Finset.univ.filter fun v => i ∈ ones v).fold max 0 (nerveNormWeight x)

private def nerveToCubicalRaw (zeros ones : V → Finset (Fin m)) (x : V → ℝ) (i : Fin m) : ℝ :=
  (1 - nerveZ zeros x i + nerveO ones x i) / 2

omit [DecidableEq V] in
private lemma nerveNormWeight_Icc {G : SimpleGraph V} (x : realization V (indComplex G)) (v : V) :
    0 ≤ nerveNormWeight x.1 v ∧ nerveNormWeight x.1 v ≤ 1 := by
  have hM := nerveMaxCoord_pos x
  exact ⟨div_nonneg (x.2.1 v) (le_of_lt hM),
    (div_le_one hM).mpr (le_finset_fold_max Finset.univ x.1 (Finset.mem_univ v))⟩

omit [DecidableEq V] in
private lemma nerveZ_Icc {G : SimpleGraph V} (zeros : V → Finset (Fin m))
    (x : realization V (indComplex G)) (i : Fin m) :
    0 ≤ nerveZ zeros x.1 i ∧ nerveZ zeros x.1 i ≤ 1 :=
  ⟨zero_le_finset_fold_max _ _,
    finset_fold_max_le _ _ zero_le_one fun v _ => (nerveNormWeight_Icc x v).2⟩

omit [DecidableEq V] in
private lemma nerveO_Icc {G : SimpleGraph V} (ones : V → Finset (Fin m))
    (x : realization V (indComplex G)) (i : Fin m) :
    0 ≤ nerveO ones x.1 i ∧ nerveO ones x.1 i ≤ 1 :=
  ⟨zero_le_finset_fold_max _ _,
    finset_fold_max_le _ _ zero_le_one fun v _ => (nerveNormWeight_Icc x v).2⟩

omit [DecidableEq V] in
private lemma nerveZ_or_O_eq_zero (zeros ones : V → Finset (Fin m))
    (hdisj : ∀ v, Disjoint (zeros v) (ones v))
    (x : realization V (indComplex (conflictGraph zeros ones hdisj))) (i : Fin m) :
    nerveZ zeros x.1 i = 0 ∨ nerveO ones x.1 i = 0 := by
  by_cases hZ : ∃ v, i ∈ zeros v ∧ x.1 v ≠ 0
  · right
    obtain ⟨v, hiv, hvne⟩ := hZ
    refine le_antisymm ?_ (zero_le_finset_fold_max _ _)
    refine finset_fold_max_le _ _ le_rfl fun w hw => ?_
    have hiw : i ∈ ones w := (Finset.mem_filter.mp hw).2
    have hwx : x.1 w = 0 := by
      by_contra hwne
      have hne : v ≠ w := fun h => by subst h; exact Finset.disjoint_left.mp (hdisj v) hiv hiw
      have hadj : (conflictGraph zeros ones hdisj).Adj v w := fun h =>
        Finset.disjoint_left.mp h.1 hiv hiw
      exact x.2.2.2.2 (by simp [hvne]) (by simp [hwne]) hne hadj
    simp [nerveNormWeight, hwx]
  · left
    push Not at hZ
    refine le_antisymm ?_ (zero_le_finset_fold_max _ _)
    refine finset_fold_max_le _ _ le_rfl fun v hv => ?_
    have h0 := hZ v (Finset.mem_filter.mp hv).2
    simp [nerveNormWeight, h0]

omit [DecidableEq V] in
private lemma nerveToCubicalRaw_mem_face (zeros ones : V → Finset (Fin m))
    (hdisj : ∀ v, Disjoint (zeros v) (ones v))
    (x : realization V (indComplex (conflictGraph zeros ones hdisj)))
    {v : V} (hv : x.1 v = nerveMaxCoord x.1) :
    nerveToCubicalRaw zeros ones x.1 ∈ cubicalFace m zeros ones v := by
  have hM := nerveMaxCoord_pos x
  have hwv : nerveNormWeight x.1 v = 1 := by
    unfold nerveNormWeight; rw [hv, div_self (ne_of_gt hM)]
  have hvne : x.1 v ≠ 0 := by rw [hv]; exact ne_of_gt hM
  refine ⟨fun i => ?_, fun i hi => ?_, fun i hi => ?_⟩
  · have hZ := nerveZ_Icc zeros x i
    have hO := nerveO_Icc ones x i
    unfold nerveToCubicalRaw
    constructor <;> linarith
  · have hZ1 : nerveZ zeros x.1 i = 1 :=
      le_antisymm (nerveZ_Icc zeros x i).2
        (hwv ▸ le_finset_fold_max _ _ (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hi⟩))
    have hO0 : nerveO ones x.1 i = 0 :=
      (nerveZ_or_O_eq_zero zeros ones hdisj x i).resolve_left (by linarith)
    unfold nerveToCubicalRaw; rw [hZ1, hO0]; norm_num
  · have hO1 : nerveO ones x.1 i = 1 :=
      le_antisymm (nerveO_Icc ones x i).2
        (hwv ▸ le_finset_fold_max _ _ (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hi⟩))
    have hZ0 : nerveZ zeros x.1 i = 0 :=
      (nerveZ_or_O_eq_zero zeros ones hdisj x i).resolve_right (by linarith)
    unfold nerveToCubicalRaw; rw [hO1, hZ0]; norm_num

private def nerveToCubicalMap (zeros ones : V → Finset (Fin m))
    (hdisj : ∀ v, Disjoint (zeros v) (ones v)) :
    C(realization V (indComplex (conflictGraph zeros ones hdisj)), cubicalUnion m zeros ones) :=
  have hmem : ∀ x : realization V (indComplex (conflictGraph zeros ones hdisj)),
      nerveToCubicalRaw zeros ones x.1 ∈ cubicalUnion m zeros ones := fun x => by
    obtain ⟨v, hv⟩ := exists_eq_nerveMaxCoord x
    exact Set.mem_iUnion.mpr ⟨v, nerveToCubicalRaw_mem_face zeros ones hdisj x hv⟩
  ⟨fun x => ⟨nerveToCubicalRaw zeros ones x.1, hmem x⟩,
    Continuous.subtype_mk (continuous_pi fun i => by
      have hM_cont : Continuous (fun x : realization V (indComplex (conflictGraph zeros ones hdisj)) =>
          nerveMaxCoord x.1) :=
        continuous_finset_fold_max Finset.univ
          (fun v (x : realization V (indComplex (conflictGraph zeros ones hdisj))) => x.1 v)
          (fun v _ => (continuous_apply v).comp continuous_subtype_val)
      have hw_cont : ∀ v : V, Continuous (fun x : realization V (indComplex (conflictGraph zeros ones hdisj)) =>
          nerveNormWeight x.1 v) := fun v =>
        ((continuous_apply v).comp continuous_subtype_val).div hM_cont
          (fun x => ne_of_gt (nerveMaxCoord_pos x))
      have hZ_cont : Continuous (fun x : realization V (indComplex (conflictGraph zeros ones hdisj)) =>
          nerveZ zeros x.1 i) :=
        continuous_finset_fold_max _
          (fun v (x : realization V (indComplex (conflictGraph zeros ones hdisj))) => nerveNormWeight x.1 v)
          (fun v _ => hw_cont v)
      have hO_cont : Continuous (fun x : realization V (indComplex (conflictGraph zeros ones hdisj)) =>
          nerveO ones x.1 i) :=
        continuous_finset_fold_max _
          (fun v (x : realization V (indComplex (conflictGraph zeros ones hdisj))) => nerveNormWeight x.1 v)
          (fun v _ => hw_cont v)
      exact ((continuous_const.sub hZ_cont).add hO_cont).div_const 2) hmem⟩

omit [DecidableEq V] in
/-- Key invariance for the straight-line homotopy `f ∘ g ≃ id`:
if `u` is in the support of `x` and `v` conflicts with `u`, then `faceWeight v (g x) = 0`. -/
private lemma faceWeight_nerveToCubical_conflict (zeros ones : V → Finset (Fin m))
    (hdisj : ∀ v, Disjoint (zeros v) (ones v))
    (x : realization V (indComplex (conflictGraph zeros ones hdisj)))
    {u v : V} (hu : x.1 u ≠ 0) (hadj : (conflictGraph zeros ones hdisj).Adj u v) :
    faceWeight m zeros ones v (nerveToCubicalRaw zeros ones x.1) = 0 := by
  have hM := nerveMaxCoord_pos x
  have hwu : 0 < nerveNormWeight x.1 u := div_pos (lt_of_le_of_ne (x.2.1 u) hu.symm) hM
  rcases not_and_or.mp hadj with h1 | h2
  · rw [Finset.not_disjoint_iff] at h1
    obtain ⟨i, hiu, hiv⟩ := h1
    have hZ_pos : 0 < nerveZ zeros x.1 i :=
      lt_of_lt_of_le hwu (le_finset_fold_max _ _ (Finset.mem_filter.mpr ⟨Finset.mem_univ u, hiu⟩))
    have hO_zero : nerveO ones x.1 i = 0 :=
      (nerveZ_or_O_eq_zero zeros ones hdisj x i).resolve_left (ne_of_gt hZ_pos)
    have hti : nerveToCubicalRaw zeros ones x.1 i < 1 / 2 := by
      unfold nerveToCubicalRaw; rw [hO_zero]; linarith
    have hdv : 1 / 2 < faceDistClean m zeros ones v (nerveToCubicalRaw zeros ones x.1) :=
      lt_of_lt_of_le (by linarith : 1 / 2 < 1 - nerveToCubicalRaw zeros ones x.1 i)
        (le_trans (le_finset_fold_max (ones v) (fun r => 1 - nerveToCubicalRaw zeros ones x.1 r) hiv) (le_max_right _ _))
    exact max_eq_left (by linarith)
  · rw [Finset.not_disjoint_iff] at h2
    obtain ⟨i, hiu, hiv⟩ := h2
    have hO_pos : 0 < nerveO ones x.1 i :=
      lt_of_lt_of_le hwu (le_finset_fold_max _ _ (Finset.mem_filter.mpr ⟨Finset.mem_univ u, hiu⟩))
    have hZ_zero : nerveZ zeros x.1 i = 0 :=
      (nerveZ_or_O_eq_zero zeros ones hdisj x i).resolve_right (ne_of_gt hO_pos)
    have hti : 1 / 2 < nerveToCubicalRaw zeros ones x.1 i := by
      unfold nerveToCubicalRaw; rw [hZ_zero]; linarith
    have hdv : 1 / 2 < faceDistClean m zeros ones v (nerveToCubicalRaw zeros ones x.1) :=
      lt_of_lt_of_le hti (le_trans (le_finset_fold_max (zeros v) (fun r => nerveToCubicalRaw zeros ones x.1 r) hiv) (le_max_left _ _))
    exact max_eq_left (by linarith)

/-- **Unpointed Cubical Nerve Theorem** for any finite face family on `[0, 1]^m`. -/
def cubicalNerveEquiv (zeros ones : V → Finset (Fin m))
    (hdisj : ∀ v, Disjoint (zeros v) (ones v)) :
    ContinuousMap.HomotopyEquiv
      (cubicalUnion m zeros ones)
      (realization V (indComplex (conflictGraph zeros ones hdisj))) :=
  let f := cubicalToNerveMap zeros ones hdisj
  let g := nerveToCubicalMap zeros ones hdisj
  have hL_mem : ∀ p : unitInterval × cubicalUnion m zeros ones,
      (1 - (p.1 : ℝ)) • (g (f p.2)).1 + (p.1 : ℝ) • p.2.1 ∈ cubicalUnion m zeros ones := fun p => by
    obtain ⟨v₀, hv₀⟩ := Set.mem_iUnion.mp p.2.2
    have hgf_mem : (g (f p.2)).1 ∈ cubicalFace m zeros ones v₀ := by
      refine nerveToCubicalRaw_mem_face zeros ones hdisj (f p.2) ?_
      have hpos := faceWeight_sum_pos zeros ones p.2.2
      refine le_antisymm (le_finset_fold_max Finset.univ (f p.2).1 (Finset.mem_univ v₀)) ?_
      refine finset_fold_max_le Finset.univ (f p.2).1 ((f p.2).2.1 v₀) fun v _ => ?_
      change faceWeight m zeros ones v p.2.1 / ∑ w, faceWeight m zeros ones w p.2.1 ≤
        faceWeight m zeros ones v₀ p.2.1 / ∑ w, faceWeight m zeros ones w p.2.1
      rw [faceWeight_eq_half_of_mem zeros ones hv₀]
      exact div_le_div_of_nonneg_right (faceWeight_le_half zeros ones v p.2.1) (le_of_lt hpos)
    refine Set.mem_iUnion.mpr ⟨v₀, fun i => ⟨?_, ?_⟩, fun i hi => ?_, fun i hi => ?_⟩
    · have h1 := (hgf_mem.1 i).1; have h2 := (hv₀.1 i).1
      have ht1 := p.1.2.1; have ht2 := p.1.2.2
      change 0 ≤ (1 - (p.1 : ℝ)) * (g (f p.2)).1 i + (p.1 : ℝ) * p.2.1 i
      nlinarith
    · have h1 := (hgf_mem.1 i).2; have h2 := (hv₀.1 i).2
      have ht1 := p.1.2.1; have ht2 := p.1.2.2
      change (1 - (p.1 : ℝ)) * (g (f p.2)).1 i + (p.1 : ℝ) * p.2.1 i ≤ 1
      nlinarith
    · change (1 - (p.1 : ℝ)) * (g (f p.2)).1 i + (p.1 : ℝ) * p.2.1 i = 0
      rw [hgf_mem.2.1 i hi, hv₀.2.1 i hi]; ring
    · change (1 - (p.1 : ℝ)) * (g (f p.2)).1 i + (p.1 : ℝ) * p.2.1 i = 1
      rw [hgf_mem.2.2 i hi, hv₀.2.2 i hi]; ring
  have hR_mem : ∀ p : unitInterval × realization V (indComplex (conflictGraph zeros ones hdisj)),
      (1 - (p.1 : ℝ)) • (f (g p.2)).1 + (p.1 : ℝ) • p.2.1 ∈
        realization V (indComplex (conflictGraph zeros ones hdisj)) := fun p => by
    have ht1 := p.1.2.1; have ht2 := p.1.2.2
    have hgv : (g p.2).1 = nerveToCubicalRaw zeros ones p.2.1 := rfl
    refine ⟨fun v => ?_, ?_, ?_, ?_⟩
    · change 0 ≤ (1 - (p.1 : ℝ)) * (f (g p.2)).1 v + (p.1 : ℝ) * p.2.1 v
      nlinarith [(f (g p.2)).2.1 v, p.2.2.1 v]
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum, (f (g p.2)).2.2.1, p.2.2.2.1]
      ring
    · obtain ⟨v₀, hv₀⟩ := exists_eq_nerveMaxCoord p.2
      refine ⟨v₀, ?_⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hpos_x : 0 < p.2.1 v₀ := by rw [hv₀]; exact nerveMaxCoord_pos p.2
      have hfg_pos : 0 < (f (g p.2)).1 v₀ := by
        have hmem := nerveToCubicalRaw_mem_face zeros ones hdisj p.2 hv₀
        change 0 < faceWeight m zeros ones v₀ (g p.2).1 / ∑ w, faceWeight m zeros ones w (g p.2).1
        rw [hgv, faceWeight_eq_half_of_mem zeros ones hmem]
        exact div_pos (by norm_num) (faceWeight_sum_pos zeros ones (g p.2).2)
      change (1 - (p.1 : ℝ)) * (f (g p.2)).1 v₀ + (p.1 : ℝ) * p.2.1 v₀ ≠ 0
      refine ne_of_gt ?_
      by_cases h0 : (p.1 : ℝ) = 0
      · rw [h0]; linarith
      · have hpos_t : 0 < (p.1 : ℝ) := lt_of_le_of_ne ht1 (Ne.symm h0)
        nlinarith
    · intro u hu v hv hne hadj
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hu hv
      have hu_or : (f (g p.2)).1 u ≠ 0 ∨ p.2.1 u ≠ 0 := by
        by_contra h; push Not at h
        exact hu (by change (1 - (p.1 : ℝ)) * (f (g p.2)).1 u + (p.1 : ℝ) * p.2.1 u = 0; rw [h.1, h.2]; ring)
      have hv_or : (f (g p.2)).1 v ≠ 0 ∨ p.2.1 v ≠ 0 := by
        by_contra h; push Not at h
        exact hv (by change (1 - (p.1 : ℝ)) * (f (g p.2)).1 v + (p.1 : ℝ) * p.2.1 v = 0; rw [h.1, h.2]; ring)
      rcases hu_or with hu1 | hu2 <;> rcases hv_or with hv1 | hv2
      · have hind := (f (g p.2)).2.2.2.2
        unfold indComplex SimpleGraph.IsIndepSet at hind
        exact hind (Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu1⟩))
          (Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv1⟩)) hne hadj
      · have hw0 := faceWeight_nerveToCubical_conflict zeros ones hdisj p.2 hv2 hadj.symm
        exact hu1 (by change faceWeight m zeros ones u (g p.2).1 / _ = 0; rw [hgv, hw0, zero_div])
      · have hw0 := faceWeight_nerveToCubical_conflict zeros ones hdisj p.2 hu2 hadj
        exact hv1 (by change faceWeight m zeros ones v (g p.2).1 / _ = 0; rw [hgv, hw0, zero_div])
      · have hind := p.2.2.2.2.2
        unfold indComplex SimpleGraph.IsIndepSet at hind
        exact hind (Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu2⟩))
          (Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv2⟩)) hne hadj
  { toFun := f
    invFun := g
    left_inv := ⟨{
      toFun := fun p => ⟨(1 - (p.1 : ℝ)) • (g (f p.2)).1 + (p.1 : ℝ) • p.2.1, hL_mem p⟩
      continuous_toFun := Continuous.subtype_mk
        (((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
            (continuous_subtype_val.comp ((g.comp f).continuous.comp continuous_snd))).add
          ((continuous_subtype_val.comp continuous_fst).smul
            (continuous_subtype_val.comp continuous_snd))) hL_mem
      map_zero_left := fun t => by apply Subtype.ext; ext i; simp
      map_one_left := fun t => by apply Subtype.ext; ext i; simp
    }⟩
    right_inv := ⟨{
      toFun := fun p => ⟨(1 - (p.1 : ℝ)) • (f (g p.2)).1 + (p.1 : ℝ) • p.2.1, hR_mem p⟩
      continuous_toFun := Continuous.subtype_mk
        (((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
            (continuous_subtype_val.comp ((f.comp g).continuous.comp continuous_snd))).add
          ((continuous_subtype_val.comp continuous_fst).smul
            (continuous_subtype_val.comp continuous_snd))) hR_mem
      map_zero_left := fun x => by apply Subtype.ext; ext v; simp
      map_one_left := fun x => by apply Subtype.ext; ext v; simp
    }⟩ }

/-- **Strictly Pointed Cubical Nerve Theorem**: if `v₀` is not strictly contained in any
other face `v ≠ v₀`, then `f(c_{v₀}) = e_{v₀}`, `g(e_{v₀}) = c_{v₀}`, and BOTH straight-line
homotopies fix the basepoints strictly! -/
def cubicalNervePointed (zeros ones : V → Finset (Fin m))
    (hdisj : ∀ v, Disjoint (zeros v) (ones v)) (v₀ : V)
    (hmin : ∀ v, v ≠ v₀ → ¬ (zeros v ⊆ zeros v₀ ∧ ones v ⊆ ones v₀)) :
    PointedHomotopyEquiv
      (cubicalUnion m zeros ones) ⟨cubicalFaceCenter m zeros ones v₀, cubicalFaceCenter_mem_union zeros ones hdisj v₀⟩
      (realization V (indComplex (conflictGraph zeros ones hdisj))) (indVertex (conflictGraph zeros ones hdisj) v₀) :=
  let c₀ : cubicalUnion m zeros ones :=
    ⟨cubicalFaceCenter m zeros ones v₀, cubicalFaceCenter_mem_union zeros ones hdisj v₀⟩
  let e₀ := indVertex (conflictGraph zeros ones hdisj) v₀
  let f := cubicalToNerveMap zeros ones hdisj
  let g := nerveToCubicalMap zeros ones hdisj
  have hf_base : f c₀ = e₀ := by
    have hother : ∀ v, v ≠ v₀ → faceWeight m zeros ones v c₀.1 = 0 := by
      intro v hne
      rcases not_and_or.mp (hmin v hne) with hZ | hO
      · rw [Finset.not_subset] at hZ
        obtain ⟨i, hiv, hin0⟩ := hZ
        have hti : 1 / 2 ≤ c₀.1 i := by
          change 1 / 2 ≤ cubicalFaceCenter m zeros ones v₀ i
          unfold cubicalFaceCenter
          simp only [hin0, ↓reduceIte]
          split_ifs <;> norm_num
        have hdv : 1 / 2 ≤ faceDistClean m zeros ones v c₀.1 :=
          le_trans hti (le_trans (le_finset_fold_max _ _ hiv) (le_max_left _ _))
        exact max_eq_left (by linarith)
      · rw [Finset.not_subset] at hO
        obtain ⟨i, hiv, hin0⟩ := hO
        have hti : 1 / 2 ≤ 1 - c₀.1 i := by
          change 1 / 2 ≤ 1 - cubicalFaceCenter m zeros ones v₀ i
          unfold cubicalFaceCenter
          by_cases hz : i ∈ zeros v₀
          · simp [hz]; norm_num
          · simp [hz, hin0]; norm_num
        have hdv : 1 / 2 ≤ faceDistClean m zeros ones v c₀.1 :=
          le_trans hti (le_trans (le_finset_fold_max (ones v) (fun r => 1 - c₀.1 r) hiv) (le_max_right _ _))
        exact max_eq_left (by linarith)
    have hsum : ∑ w : V, faceWeight m zeros ones w c₀.1 = 1 / 2 := by
      rw [Finset.sum_eq_single v₀ (fun v _ hne => hother v hne) (fun h => absurd (Finset.mem_univ v₀) h)]
      exact faceWeight_eq_half_of_mem zeros ones (cubicalFaceCenter_mem_face zeros ones hdisj v₀)
    apply Subtype.ext; ext v
    change faceWeight m zeros ones v c₀.1 / ∑ w, faceWeight m zeros ones w c₀.1 = if v = v₀ then 1 else 0
    rw [hsum]
    by_cases hv : v = v₀
    · subst hv
      rw [faceWeight_eq_half_of_mem zeros ones (cubicalFaceCenter_mem_face zeros ones hdisj v)]
      norm_num
    · rw [hother v hv, zero_div, ite_eq_right hv]
  have hg_base : g e₀ = c₀ := by
    have hM1 : nerveMaxCoord e₀.1 = 1 := by
      refine le_antisymm (finset_fold_max_le Finset.univ e₀.1 zero_le_one fun v _ => ?_) ?_
      · change (if v = v₀ then (1 : ℝ) else 0) ≤ 1; split_ifs <;> norm_num
      · have h1 : e₀.1 v₀ = 1 := by simp [e₀, indVertex]
        rw [← h1]; exact le_finset_fold_max Finset.univ e₀.1 (Finset.mem_univ v₀)
    apply Subtype.ext; ext i
    change (1 - nerveZ zeros e₀.1 i + nerveO ones e₀.1 i) / 2 = cubicalFaceCenter m zeros ones v₀ i
    have hZ : nerveZ zeros e₀.1 i = if i ∈ zeros v₀ then 1 else 0 := by
      by_cases hi : i ∈ zeros v₀
      · simp only [hi, ↓reduceIte]
        refine le_antisymm (nerveZ_Icc zeros e₀ i).2 ?_
        have h1 : nerveNormWeight e₀.1 v₀ = 1 := by
          unfold nerveNormWeight; rw [hM1, div_one]; simp [e₀, indVertex]
        rw [← h1]
        exact le_finset_fold_max _ _ (Finset.mem_filter.mpr ⟨Finset.mem_univ v₀, hi⟩)
      · simp only [hi, ↓reduceIte]
        refine le_antisymm ?_ (zero_le_finset_fold_max _ _)
        refine finset_fold_max_le _ _ le_rfl fun v hv => ?_
        have hne : v ≠ v₀ := fun h => hi (h ▸ (Finset.mem_filter.mp hv).2)
        unfold nerveNormWeight; rw [hM1, div_one]; simp [e₀, indVertex, hne]
    have hO : nerveO ones e₀.1 i = if i ∈ ones v₀ then 1 else 0 := by
      by_cases hi : i ∈ ones v₀
      · simp only [hi, ↓reduceIte]
        refine le_antisymm (nerveO_Icc ones e₀ i).2 ?_
        have h1 : nerveNormWeight e₀.1 v₀ = 1 := by
          unfold nerveNormWeight; rw [hM1, div_one]; simp [e₀, indVertex]
        rw [← h1]
        exact le_finset_fold_max _ _ (Finset.mem_filter.mpr ⟨Finset.mem_univ v₀, hi⟩)
      · simp only [hi, ↓reduceIte]
        refine le_antisymm ?_ (zero_le_finset_fold_max _ _)
        refine finset_fold_max_le _ _ le_rfl fun v hv => ?_
        have hne : v ≠ v₀ := fun h => hi (h ▸ (Finset.mem_filter.mp hv).2)
        unfold nerveNormWeight; rw [hM1, div_one]; simp [e₀, indVertex, hne]
    rw [hZ, hO]
    unfold cubicalFaceCenter
    by_cases h1 : i ∈ zeros v₀
    · have h2 : i ∉ ones v₀ := Finset.disjoint_left.mp (hdisj v₀) h1
      simp [h1, h2]
    · by_cases h2 : i ∈ ones v₀
      · simp [h1, h2]
      · simp [h1, h2]
  -- Build explicit straight-line HomotopyRel fixing `c₀` and `e₀`!
  have hL_mem : ∀ p : unitInterval × cubicalUnion m zeros ones,
      (1 - (p.1 : ℝ)) • (g (f p.2)).1 + (p.1 : ℝ) • p.2.1 ∈ cubicalUnion m zeros ones := fun p => by
    obtain ⟨v, hv⟩ := Set.mem_iUnion.mp p.2.2
    have hgf_mem : (g (f p.2)).1 ∈ cubicalFace m zeros ones v := by
      refine nerveToCubicalRaw_mem_face zeros ones hdisj (f p.2) ?_
      have hpos := faceWeight_sum_pos zeros ones p.2.2
      refine le_antisymm (le_finset_fold_max Finset.univ (f p.2).1 (Finset.mem_univ v)) ?_
      refine finset_fold_max_le Finset.univ (f p.2).1 ((f p.2).2.1 v) fun w _ => ?_
      change faceWeight m zeros ones w p.2.1 / ∑ z, faceWeight m zeros ones z p.2.1 ≤
        faceWeight m zeros ones v p.2.1 / ∑ z, faceWeight m zeros ones z p.2.1
      rw [faceWeight_eq_half_of_mem zeros ones hv]
      exact div_le_div_of_nonneg_right (faceWeight_le_half zeros ones w p.2.1) (le_of_lt hpos)
    refine Set.mem_iUnion.mpr ⟨v, fun i => ⟨?_, ?_⟩, fun i hi => ?_, fun i hi => ?_⟩
    · change 0 ≤ (1 - (p.1 : ℝ)) * (g (f p.2)).1 i + (p.1 : ℝ) * p.2.1 i
      nlinarith [(hgf_mem.1 i).1, (hv.1 i).1, p.1.2.1, p.1.2.2]
    · change (1 - (p.1 : ℝ)) * (g (f p.2)).1 i + (p.1 : ℝ) * p.2.1 i ≤ 1
      nlinarith [(hgf_mem.1 i).2, (hv.1 i).2, p.1.2.1, p.1.2.2]
    · change (1 - (p.1 : ℝ)) * (g (f p.2)).1 i + (p.1 : ℝ) * p.2.1 i = 0
      rw [hgf_mem.2.1 i hi, hv.2.1 i hi]; ring
    · change (1 - (p.1 : ℝ)) * (g (f p.2)).1 i + (p.1 : ℝ) * p.2.1 i = 1
      rw [hgf_mem.2.2 i hi, hv.2.2 i hi]; ring
  have hR_mem : ∀ p : unitInterval × realization V (indComplex (conflictGraph zeros ones hdisj)),
      (1 - (p.1 : ℝ)) • (f (g p.2)).1 + (p.1 : ℝ) • p.2.1 ∈
        realization V (indComplex (conflictGraph zeros ones hdisj)) := fun p => by
    refine ⟨fun v => ?_, ?_, ?_, ?_⟩
    · change 0 ≤ (1 - (p.1 : ℝ)) * (f (g p.2)).1 v + (p.1 : ℝ) * p.2.1 v
      nlinarith [(f (g p.2)).2.1 v, p.2.2.1 v, p.1.2.1, p.1.2.2]
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum, (f (g p.2)).2.2.1, p.2.2.2.1]
      ring
    · obtain ⟨v, hv⟩ := exists_eq_nerveMaxCoord p.2
      refine ⟨v, ?_⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hpos_x : 0 < p.2.1 v := by rw [hv]; exact nerveMaxCoord_pos p.2
      have hgv : (g p.2).1 = nerveToCubicalRaw zeros ones p.2.1 := rfl
      have hfg_pos : 0 < (f (g p.2)).1 v := by
        have hmem := nerveToCubicalRaw_mem_face zeros ones hdisj p.2 hv
        change 0 < faceWeight m zeros ones v (g p.2).1 / ∑ w, faceWeight m zeros ones w (g p.2).1
        rw [hgv, faceWeight_eq_half_of_mem zeros ones hmem]
        exact div_pos (by norm_num) (faceWeight_sum_pos zeros ones (g p.2).2)
      change (1 - (p.1 : ℝ)) * (f (g p.2)).1 v + (p.1 : ℝ) * p.2.1 v ≠ 0
      refine ne_of_gt ?_
      by_cases h0 : (p.1 : ℝ) = 0
      · rw [h0]; linarith
      · have hpos_t : 0 < (p.1 : ℝ) := lt_of_le_of_ne p.1.2.1 (Ne.symm h0)
        nlinarith [p.1.2.2]
    · intro u hu v hv hne hadj
      have hgv : (g p.2).1 = nerveToCubicalRaw zeros ones p.2.1 := rfl
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hu hv
      have hu_or : (f (g p.2)).1 u ≠ 0 ∨ p.2.1 u ≠ 0 := by
        by_contra h; push Not at h
        exact hu (by change (1 - (p.1 : ℝ)) * (f (g p.2)).1 u + (p.1 : ℝ) * p.2.1 u = 0; rw [h.1, h.2]; ring)
      have hv_or : (f (g p.2)).1 v ≠ 0 ∨ p.2.1 v ≠ 0 := by
        by_contra h; push Not at h
        exact hv (by change (1 - (p.1 : ℝ)) * (f (g p.2)).1 v + (p.1 : ℝ) * p.2.1 v = 0; rw [h.1, h.2]; ring)
      rcases hu_or with hu1 | hu2 <;> rcases hv_or with hv1 | hv2
      · have hind := (f (g p.2)).2.2.2.2
        unfold indComplex SimpleGraph.IsIndepSet at hind
        exact hind (Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu1⟩))
          (Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv1⟩)) hne hadj
      · have hw0 := faceWeight_nerveToCubical_conflict zeros ones hdisj p.2 hv2 hadj.symm
        exact hu1 (by change faceWeight m zeros ones u (g p.2).1 / _ = 0; rw [hgv, hw0, zero_div])
      · have hw0 := faceWeight_nerveToCubical_conflict zeros ones hdisj p.2 hu2 hadj
        exact hv1 (by change faceWeight m zeros ones v (g p.2).1 / _ = 0; rw [hgv, hw0, zero_div])
      · have hind := p.2.2.2.2.2
        unfold indComplex SimpleGraph.IsIndepSet at hind
        exact hind (Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu2⟩))
          (Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv2⟩)) hne hadj
  let hL_hom : ContinuousMap.Homotopy (g.comp f) (ContinuousMap.id _) := {
    toFun := fun p => ⟨(1 - (p.1 : ℝ)) • (g (f p.2)).1 + (p.1 : ℝ) • p.2.1, hL_mem p⟩
    continuous_toFun := Continuous.subtype_mk
      (((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
          (continuous_subtype_val.comp ((g.comp f).continuous.comp continuous_snd))).add
        ((continuous_subtype_val.comp continuous_fst).smul
          (continuous_subtype_val.comp continuous_snd))) hL_mem
    map_zero_left := fun t => by apply Subtype.ext; ext i; simp
    map_one_left := fun t => by apply Subtype.ext; ext i; simp
  }
  let hR_hom : ContinuousMap.Homotopy (f.comp g) (ContinuousMap.id _) := {
    toFun := fun p => ⟨(1 - (p.1 : ℝ)) • (f (g p.2)).1 + (p.1 : ℝ) • p.2.1, hR_mem p⟩
    continuous_toFun := Continuous.subtype_mk
      (((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
          (continuous_subtype_val.comp ((f.comp g).continuous.comp continuous_snd))).add
        ((continuous_subtype_val.comp continuous_fst).smul
          (continuous_subtype_val.comp continuous_snd))) hR_mem
    map_zero_left := fun x => by apply Subtype.ext; ext v; simp
    map_one_left := fun x => by apply Subtype.ext; ext v; simp
  }
  { toFun := f
    invFun := g
    map_base := hf_base
    inv_base := hg_base
    left_inv := {
      toHomotopy := hL_hom
      prop' := fun s t ht => by
        rw [Set.mem_singleton_iff.mp ht]
        apply Subtype.ext; ext i
        change (1 - (s : ℝ)) * (g (f c₀)).1 i + (s : ℝ) * c₀.1 i = (g (f c₀)).1 i
        rw [hf_base, hg_base]; ring
    }
    right_inv := {
      toHomotopy := hR_hom
      prop' := fun s x hx => by
        rw [Set.mem_singleton_iff.mp hx]
        apply Subtype.ext; ext v
        change (1 - (s : ℝ)) * (f (g e₀)).1 v + (s : ℝ) * e₀.1 v = (f (g e₀)).1 v
        rw [hg_base, hf_base]; ring
    } }

end CubicalNerveGeneral

/-! ## 3. Explicit Collar Gluing along a Ridge `R_k = {t_{k-1} = 1, t_k = 0}` -/

section CollarGluing

open scoped Classical

private lemma continuousOn_subtype_mk {α β : Type*} [TopologicalSpace α] [TopologicalSpace β]
    {p : β → Prop} {f : α → β} {s : Set α} (hf : ContinuousOn f s) (hp : ∀ x, p (f x)) :
    ContinuousOn (fun x => (⟨f x, hp x⟩ : Subtype p)) s :=
  continuousOn_iff_continuous_domRestrict.mpr
    ((continuousOn_iff_continuous_domRestrict.mp hf).subtype_mk (fun x => hp x.1))

/-- **Collar Gluing Theorem**: Suppose `UA, UB ⊆ unitCube m` are closed subsets meeting
precisely in the ridge `R = {t ∈ unitCube m | t kPrev = 1 ∧ t k = 0}`, with `UA ⊆ {t kPrev = 1}`,
`UB ⊆ {t k = 0}`, `kPrev ≠ k`, and `c_*` is a point of `R`. Suppose moreover that `UA` is
closed under decreasing coordinate `k` (keeping `t k ∈ [0, 1]` when `t k ≥ 1/2`, or landing in
`R` when `t k ≤ 1/2`), and symmetrically `UB` is closed under increasing coordinate `kPrev`.
Then given pointed homotopy equivalences `(UA, c_*) ≃ₕ_* (YA, yA)` and `(UB, c_*) ≃ₕ_* (YB, yB)`
(with `T1Space`), `UA ∪ UB ≃ₕ PointedWedge YA yA YB yB`! -/
def cubicalCollarGluing {m : ℕ} {kPrev k : Fin m} (hne : kPrev ≠ k)
    {UA UB : Set (Fin m → ℝ)} (hUA_cl : IsClosed UA) (hUB_cl : IsClosed UB)
    (hUA_sub : UA ⊆ {t ∈ unitCube m | t kPrev = 1})
    (hUB_sub : UB ⊆ {t ∈ unitCube m | t k = 0})
    (hinter : UA ∩ UB = {t ∈ unitCube m | t kPrev = 1 ∧ t k = 0})
    (c₀ : Fin m → ℝ) (hc₀ : c₀ ∈ UA ∩ UB)
    (hUA_collar : ∀ t ∈ UA, ∀ r : ℝ, 0 ≤ r → r ≤ t k → (t k = 1 → r = 1) → Function.update t k r ∈ UA)
    (hUB_collar : ∀ t ∈ UB, ∀ r : ℝ, t kPrev ≤ r → r ≤ 1 → (t kPrev = 0 → r = 0) → Function.update t kPrev r ∈ UB)
    {YA YB : Type*} [TopologicalSpace YA] [TopologicalSpace YB] [T1Space YA] [T1Space YB]
    {yA : YA} {yB : YB}
    (eA : PointedHomotopyEquiv UA ⟨c₀, hc₀.1⟩ YA yA)
    (eB : PointedHomotopyEquiv UB ⟨c₀, hc₀.2⟩ YB yB) :
    ContinuousMap.HomotopyEquiv (UA ∪ UB : Set (Fin m → ℝ)) (PointedWedge YA yA YB yB) :=
  -- Helper: `R = UA ∩ UB` is convex!
  have hR_conv : Convex ℝ (UA ∩ UB) := by
    rw [hinter]
    rintro t ⟨htU, ht1, ht0⟩ s ⟨hsU, hs1, hs0⟩ a b ha hb hab
    refine ⟨fun i => ⟨?_, ?_⟩, ?_, ?_⟩
    · change 0 ≤ a * t i + b * s i; nlinarith [(htU i).1, (hsU i).1]
    · change a * t i + b * s i ≤ 1; nlinarith [(htU i).2, (hsU i).2]
    · change a * t kPrev + b * s kPrev = 1; rw [ht1, hs1]; linarith
    · change a * t k + b * s k = 0; rw [ht0, hs0]; ring
  -- Define collar map `ρA : UA → UA`:
  --   if `t k ≥ 1/2`, `Function.update t k (2 * t k - 1)`
  --   if `t k ≤ 1/2`, `(2 * t k) • Function.update t k 0 + (1 - 2 * t k) • c₀` (in `R ⊆ UA`!)
  let ρA_raw : (Fin m → ℝ) → (Fin m → ℝ) := fun t =>
    if 1 / 2 ≤ t k then Function.update t k (2 * t k - 1)
    else (2 * t k) • Function.update t k 0 + (1 - 2 * t k) • c₀
  have hρA_mem : ∀ t ∈ UA, ρA_raw t ∈ UA := by
    intro t ht
    have htU := (hUA_sub ht).1
    dsimp only [ρA_raw]
    split_ifs with h
    · exact hUA_collar t ht (2 * t k - 1) (by linarith) (by linarith [(htU k).2]) (fun h1 => by linarith)
    · have ht0_mem : Function.update t k 0 ∈ UA ∩ UB := by
        rw [hinter]
        refine ⟨fun i => ?_, ?_, by simp⟩
        · by_cases hi : i = k
          · subst hi; simp
          · simp [hi, htU i]
        · simp [hne, (hUA_sub ht).2]
      exact (hR_conv ht0_mem hc₀ (by linarith [(htU k).1]) (by linarith) (by ring)).1
  have hρA_cont : ContinuousOn ρA_raw UA := by
    let S₁ := UA ∩ {t | 1 / 2 ≤ t k}
    let S₂ := UA ∩ {t | t k ≤ 1 / 2}
    have hS1_cl : IsClosed S₁ := hUA_cl.inter (isClosed_le continuous_const (continuous_apply k))
    have hS2_cl : IsClosed S₂ := hUA_cl.inter (isClosed_le (continuous_apply k) continuous_const)
    have hcov : UA = S₁ ∪ S₂ := by
      ext t; simp only [S₁, S₂, Set.mem_union, Set.mem_inter_iff, Set.mem_ofPred_eq]
      exact ⟨fun ht => (le_total (1 / 2) (t k)).imp (fun h => ⟨ht, h⟩) (fun h => ⟨ht, h⟩),
        fun h => h.elim And.left And.left⟩
    rw [hcov]
    have hc1 : ContinuousOn (fun t : Fin m → ℝ => Function.update t k (2 * t k - 1)) S₁ := by
      refine (continuous_pi fun i => ?_).continuousOn
      by_cases hi : i = k
      · subst hi; simp only [Function.update_self]
        exact (continuous_const.mul (continuous_apply i)).sub continuous_const
      · simp only [Function.update_of_ne hi]; exact continuous_apply i
    have hc2 : ContinuousOn (fun t : Fin m → ℝ =>
        (2 * t k) • Function.update t k 0 + (1 - 2 * t k) • c₀) S₂ := by
      refine (continuous_pi fun i => ?_).continuousOn
      by_cases hi : i = k
      · subst hi
        simp only [Pi.add_apply, Pi.smul_apply, Function.update_self, smul_eq_mul, mul_zero, zero_add]
        exact (continuous_const.sub (continuous_const.mul (continuous_apply i))).mul continuous_const
      · simp only [Pi.add_apply, Pi.smul_apply, Function.update_of_ne hi, smul_eq_mul]
        exact ((continuous_const.mul (continuous_apply k)).mul (continuous_apply i)).add
          ((continuous_const.sub (continuous_const.mul (continuous_apply k))).mul continuous_const)
    have hagree : ∀ t ∈ S₁, ρA_raw t = Function.update t k (2 * t k - 1) := fun t ht => by
      dsimp only [ρA_raw]; rw [ite_eq_left_iff]; intro hnot; exact absurd ht.2 hnot
    have hagree2 : ∀ t ∈ S₂, ρA_raw t = (2 * t k) • Function.update t k 0 + (1 - 2 * t k) • c₀ := by
      intro t ht
      dsimp only [ρA_raw]
      split_ifs with h
      · have htk : t k = 1 / 2 := le_antisymm ht.2 h
        ext i; by_cases hi : i = k
        · subst hi; simp [htk]
        · simp [hi, htk]
      · rfl
    exact (hc1.congr hagree).union_of_isClosed (hc2.congr hagree2) hS1_cl hS2_cl
  let ρA : C(UA, UA) :=
    ⟨fun t => ⟨ρA_raw t.1, hρA_mem t.1 t.2⟩,
      Continuous.subtype_mk (continuousOn_iff_continuous_domRestrict.mp hρA_cont) _⟩
  -- Homotopy `DA : id ≃ ρA` in 2 phases:
  --   `s ∈ [0, 1/2]`: push `t k` linearly from `t k` to `max 0 (2 * t k - 1)` (constant on `R`!)
  --   `s ∈ [1/2, 1]`: if `t k ≤ 1/2`, interpolate `Function.update t k 0` to `c₀` with weight `(2*s - 1)*(1 - 2*t k)`
  let DA_raw : unitInterval × (Fin m → ℝ) → (Fin m → ℝ) := fun p =>
    if (p.1 : ℝ) ≤ 1 / 2 then
      Function.update p.2 k ((1 - 2 * (p.1 : ℝ)) * p.2 k + (2 * (p.1 : ℝ)) * max 0 (2 * p.2 k - 1))
    else if 1 / 2 ≤ p.2 k then
      Function.update p.2 k (2 * p.2 k - 1)
    else
      let lam : ℝ := (2 * (p.1 : ℝ) - 1) * (1 - 2 * p.2 k)
      (1 - lam) • Function.update p.2 k 0 + lam • c₀
  have hDA_mem : ∀ (s : unitInterval) (t : Fin m → ℝ), t ∈ UA → DA_raw (s, t) ∈ UA := by
    intro s t ht
    have htU := (hUA_sub ht).1
    dsimp only [DA_raw]
    split_ifs with hs hk
    · refine hUA_collar t ht _ ?_ ?_ ?_
      · have h1 : 0 ≤ max 0 (2 * t k - 1) := le_max_left _ _
        nlinarith [s.2.1, (htU k).1]
      · have h2 : max 0 (2 * t k - 1) ≤ t k := max_le (htU k).1 (by linarith [(htU k).2])
        nlinarith [s.2.1]
      · intro h1; rw [h1]; norm_num
    · exact hUA_collar t ht (2 * t k - 1) (by linarith) (by linarith [(htU k).2]) (fun h1 => by linarith)
    · have ht0_mem : Function.update t k 0 ∈ UA ∩ UB := by
        rw [hinter]
        refine ⟨fun i => ?_, ?_, by simp⟩
        · by_cases hi : i = k
          · subst hi; simp
          · simp [hi, htU i]
        · simp [hne, (hUA_sub ht).2]
      have hlam_nn : 0 ≤ (2 * (s : ℝ) - 1) * (1 - 2 * t k) := by nlinarith [s.2.2, (htU k).1]
      have hlam_le : (2 * (s : ℝ) - 1) * (1 - 2 * t k) ≤ 1 := by nlinarith [s.2.2, (htU k).1]
      exact (hR_conv ht0_mem hc₀ (by linarith) hlam_nn (by ring)).1
  have hDA_cont : Continuous (fun p : unitInterval × UA => DA_raw (p.1, p.2.1)) := by
    let P1 : Set (unitInterval × UA) := {p | (p.1 : ℝ) ≤ 1 / 2}
    let P2 : Set (unitInterval × UA) := {p | 1 / 2 ≤ (p.1 : ℝ) ∧ 1 / 2 ≤ p.2.1 k}
    let P3 : Set (unitInterval × UA) := {p | 1 / 2 ≤ (p.1 : ℝ) ∧ p.2.1 k ≤ 1 / 2}
    have hP1 : IsClosed P1 := isClosed_le (continuous_subtype_val.comp continuous_fst) continuous_const
    have hP2 : IsClosed P2 := (isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst)).inter
      (isClosed_le continuous_const ((continuous_apply k).comp (continuous_subtype_val.comp continuous_snd)))
    have hP3 : IsClosed P3 := (isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst)).inter
      (isClosed_le ((continuous_apply k).comp (continuous_subtype_val.comp continuous_snd)) continuous_const)
    have hcov : (Set.univ : Set (unitInterval × UA)) = P1 ∪ (P2 ∪ P3) := by
      ext p; simp only [P1, P2, P3, Set.mem_univ, Set.mem_union, Set.mem_ofPred_eq, true_iff]
      rcases le_total (p.1 : ℝ) (1 / 2) with hs | hs
      · exact Or.inl hs
      · rcases le_total (1 / 2) (p.2.1 k) with hk | hk
        · exact Or.inr (Or.inl ⟨hs, hk⟩)
        · exact Or.inr (Or.inr ⟨hs, hk⟩)
    rw [← continuousOn_univ, hcov]
    have hc1 : ContinuousOn (fun p : unitInterval × UA => DA_raw (p.1, p.2.1)) P1 := by
      refine ContinuousOn.congr (f := fun p : unitInterval × UA =>
          Function.update p.2.1 k ((1 - 2 * (p.1 : ℝ)) * p.2.1 k +
            (2 * (p.1 : ℝ)) * max 0 (2 * p.2.1 k - 1))) ?_ (fun p hp => by
        dsimp only [DA_raw]; rw [ite_eq_left_iff]; intro hnot; exact absurd hp hnot)
      refine (continuous_pi fun i => ?_).continuousOn
      by_cases hi : i = k
      · subst hi; simp only [Function.update_self]
        let sF : unitInterval × UA → ℝ := fun p => (p.1 : ℝ)
        let xF : unitInterval × UA → ℝ := fun p => p.2.1 i
        have hsF : Continuous sF := continuous_subtype_val.comp continuous_fst
        have hxF : Continuous xF := (continuous_apply i).comp (continuous_subtype_val.comp continuous_snd)
        exact ((continuous_const.sub (continuous_const.mul hsF)).mul hxF).add
          ((continuous_const.mul hsF).mul (continuous_const.max ((continuous_const.mul hxF).sub continuous_const)))
      · simp only [Function.update_of_ne hi]
        exact (continuous_apply i).comp (continuous_subtype_val.comp continuous_snd)
    have hc2 : ContinuousOn (fun p : unitInterval × UA => DA_raw (p.1, p.2.1)) P2 := by
      refine ContinuousOn.congr (f := fun p : unitInterval × UA =>
          Function.update p.2.1 k (2 * p.2.1 k - 1)) ?_ (fun p hp => ?_)
      · refine (continuous_pi fun i => ?_).continuousOn
        by_cases hi : i = k
        · subst hi; simp only [Function.update_self]
          exact (continuous_const.mul ((continuous_apply i).comp (continuous_subtype_val.comp continuous_snd))).sub
            continuous_const
        · simp only [Function.update_of_ne hi]
          exact (continuous_apply i).comp (continuous_subtype_val.comp continuous_snd)
      · dsimp only [DA_raw]
        split_ifs with hs hk
        · have hs' : (p.1 : ℝ) = 1 / 2 := le_antisymm hs hp.1
          have hmax : max 0 (2 * p.2.1 k - 1) = 2 * p.2.1 k - 1 := max_eq_right (by linarith [hp.2])
          rw [hs', hmax]; congr 1; ring
        · rfl
        · exact absurd hp.2 hk
    have hc3 : ContinuousOn (fun p : unitInterval × UA => DA_raw (p.1, p.2.1)) P3 := by
      refine ContinuousOn.congr (f := fun p : unitInterval × UA =>
          let lam : ℝ := (2 * (p.1 : ℝ) - 1) * (1 - 2 * p.2.1 k)
          (1 - lam) • Function.update p.2.1 k 0 + lam • c₀) ?_ (fun p hp => ?_)
      · refine (continuous_pi fun i => ?_).continuousOn
        have hlam : Continuous (fun p : unitInterval × UA =>
            (2 * (p.1 : ℝ) - 1) * (1 - 2 * p.2.1 k)) :=
          ((continuous_const.mul (continuous_subtype_val.comp continuous_fst)).sub continuous_const).mul
            (continuous_const.sub (continuous_const.mul ((continuous_apply k).comp
              (continuous_subtype_val.comp continuous_snd))))
        by_cases hi : i = k
        · subst hi
          simp only [Pi.add_apply, Pi.smul_apply, Function.update_self, smul_eq_mul, mul_zero, zero_add]
          exact hlam.mul continuous_const
        · simp only [Pi.add_apply, Pi.smul_apply, Function.update_of_ne hi, smul_eq_mul]
          exact ((continuous_const.sub hlam).mul ((continuous_apply i).comp
            (continuous_subtype_val.comp continuous_snd))).add (hlam.mul continuous_const)
      · dsimp only [DA_raw]
        split_ifs with hs hk
        · have hs' : (p.1 : ℝ) = 1 / 2 := le_antisymm hs hp.1
          have hmax : max 0 (2 * p.2.1 k - 1) = 0 := max_eq_left (by linarith [hp.2])
          rw [hs', hmax]; ext i; by_cases hi : i = k <;> simp [hi]
        · have htk : p.2.1 k = 1 / 2 := le_antisymm hp.2 hk
          ext i; by_cases hi : i = k <;> simp [hi, htk]
        · rfl
    exact hc1.union_of_isClosed (hc2.union_of_isClosed hc3 hP2 hP3) hP1 (hP2.union hP3)
  -- Symmetrically define `ρB : UB → UB` and `DB : id ≃ ρB` using `1 - t kPrev`!
  let ρB_raw : (Fin m → ℝ) → (Fin m → ℝ) := fun t =>
    if t kPrev ≤ 1 / 2 then Function.update t kPrev (2 * t kPrev)
    else (2 * (1 - t kPrev)) • Function.update t kPrev 1 + (1 - 2 * (1 - t kPrev)) • c₀
  have hρB_mem : ∀ t ∈ UB, ρB_raw t ∈ UB := by
    intro t ht
    have htU := (hUB_sub ht).1
    dsimp only [ρB_raw]
    split_ifs with h
    · exact hUB_collar t ht (2 * t kPrev) (by linarith [(htU kPrev).1]) (by linarith) (fun h0 => by linarith)
    · have ht1_mem : Function.update t kPrev 1 ∈ UA ∩ UB := by
        rw [hinter]
        refine ⟨fun i => ?_, by simp, ?_⟩
        · by_cases hi : i = kPrev
          · subst hi; simp
          · simp [hi, htU i]
        · simp [hne.symm, (hUB_sub ht).2]
      exact (hR_conv ht1_mem hc₀ (by linarith [(htU kPrev).2]) (by linarith) (by ring)).2
  have hρB_cont : ContinuousOn ρB_raw UB := by
    let S₁ := UB ∩ {t | t kPrev ≤ 1 / 2}
    let S₂ := UB ∩ {t | 1 / 2 ≤ t kPrev}
    have hS1_cl : IsClosed S₁ := hUB_cl.inter (isClosed_le (continuous_apply kPrev) continuous_const)
    have hS2_cl : IsClosed S₂ := hUB_cl.inter (isClosed_le continuous_const (continuous_apply kPrev))
    have hcov : UB = S₁ ∪ S₂ := by
      ext t; simp only [S₁, S₂, Set.mem_union, Set.mem_inter_iff, Set.mem_ofPred_eq]
      exact ⟨fun ht => (le_total (t kPrev) (1 / 2)).imp (fun h => ⟨ht, h⟩) (fun h => ⟨ht, h⟩),
        fun h => h.elim And.left And.left⟩
    rw [hcov]
    have hc1 : ContinuousOn (fun t : Fin m → ℝ => Function.update t kPrev (2 * t kPrev)) S₁ := by
      refine (continuous_pi fun i => ?_).continuousOn
      by_cases hi : i = kPrev
      · subst hi; simp only [Function.update_self]; exact continuous_const.mul (continuous_apply i)
      · simp only [Function.update_of_ne hi]; exact continuous_apply i
    have hc2 : ContinuousOn (fun t : Fin m → ℝ =>
        (2 * (1 - t kPrev)) • Function.update t kPrev 1 + (1 - 2 * (1 - t kPrev)) • c₀) S₂ := by
      refine (continuous_pi fun i => ?_).continuousOn
      have hlam : Continuous (fun t : Fin m → ℝ => 2 * (1 - t kPrev)) :=
        continuous_const.mul (continuous_const.sub (continuous_apply kPrev))
      by_cases hi : i = kPrev
      · subst hi
        simp only [Pi.add_apply, Pi.smul_apply, Function.update_self, smul_eq_mul, mul_one]
        exact hlam.add ((continuous_const.sub hlam).mul continuous_const)
      · simp only [Pi.add_apply, Pi.smul_apply, Function.update_of_ne hi, smul_eq_mul]
        exact (hlam.mul (continuous_apply i)).add ((continuous_const.sub hlam).mul continuous_const)
    have hagree : ∀ t ∈ S₁, ρB_raw t = Function.update t kPrev (2 * t kPrev) := fun t ht => by
      dsimp only [ρB_raw]; rw [ite_eq_left_iff]; intro hnot; exact absurd ht.2 hnot
    have hagree2 : ∀ t ∈ S₂, ρB_raw t =
        (2 * (1 - t kPrev)) • Function.update t kPrev 1 + (1 - 2 * (1 - t kPrev)) • c₀ := by
      intro t ht
      dsimp only [ρB_raw]
      split_ifs with h
      · have htp : t kPrev = 1 / 2 := le_antisymm h ht.2
        ext i; by_cases hi : i = kPrev
        · subst hi; simp [htp]; ring
        · simp [hi, htp]; ring
      · rfl
    exact (hc1.congr hagree).union_of_isClosed (hc2.congr hagree2) hS1_cl hS2_cl
  let ρB : C(UB, UB) :=
    ⟨fun t => ⟨ρB_raw t.1, hρB_mem t.1 t.2⟩,
      Continuous.subtype_mk (continuousOn_iff_continuous_domRestrict.mp hρB_cont) _⟩
  let DB_raw : unitInterval × (Fin m → ℝ) → (Fin m → ℝ) := fun p =>
    if (p.1 : ℝ) ≤ 1 / 2 then
      Function.update p.2 kPrev ((1 - 2 * (p.1 : ℝ)) * p.2 kPrev + (2 * (p.1 : ℝ)) * min 1 (2 * p.2 kPrev))
    else if p.2 kPrev ≤ 1 / 2 then
      Function.update p.2 kPrev (2 * p.2 kPrev)
    else
      let lam : ℝ := (2 * (p.1 : ℝ) - 1) * (2 * p.2 kPrev - 1)
      (1 - lam) • Function.update p.2 kPrev 1 + lam • c₀
  have hDB_mem : ∀ (s : unitInterval) (t : Fin m → ℝ), t ∈ UB → DB_raw (s, t) ∈ UB := by
    intro s t ht
    have htU := (hUB_sub ht).1
    dsimp only [DB_raw]
    split_ifs with hs hk
    · refine hUB_collar t ht _ ?_ ?_ ?_
      · have h1 : t kPrev ≤ min 1 (2 * t kPrev) := le_min (htU kPrev).2 (by linarith [(htU kPrev).1])
        nlinarith [s.2.1]
      · have h2 : min 1 (2 * t kPrev) ≤ 1 := min_le_left _ _
        nlinarith [s.2.1, (htU kPrev).2]
      · intro h0; rw [h0]; norm_num
    · exact hUB_collar t ht (2 * t kPrev) (by linarith [(htU kPrev).1]) (by linarith) (fun h0 => by linarith)
    · have ht1_mem : Function.update t kPrev 1 ∈ UA ∩ UB := by
        rw [hinter]
        refine ⟨fun i => ?_, by simp, ?_⟩
        · by_cases hi : i = kPrev
          · subst hi; simp
          · simp [hi, htU i]
        · simp [hne.symm, (hUB_sub ht).2]
      have hlam_nn : 0 ≤ (2 * (s : ℝ) - 1) * (2 * t kPrev - 1) := by nlinarith [s.2.2, (htU kPrev).2]
      have hlam_le : (2 * (s : ℝ) - 1) * (2 * t kPrev - 1) ≤ 1 := by nlinarith [s.2.2, (htU kPrev).2]
      exact (hR_conv ht1_mem hc₀ (by linarith) hlam_nn (by ring)).2
  have hDB_cont : Continuous (fun p : unitInterval × UB => DB_raw (p.1, p.2.1)) := by
    let P1 : Set (unitInterval × UB) := {p | (p.1 : ℝ) ≤ 1 / 2}
    let P2 : Set (unitInterval × UB) := {p | 1 / 2 ≤ (p.1 : ℝ) ∧ p.2.1 kPrev ≤ 1 / 2}
    let P3 : Set (unitInterval × UB) := {p | 1 / 2 ≤ (p.1 : ℝ) ∧ 1 / 2 ≤ p.2.1 kPrev}
    have hP1 : IsClosed P1 := isClosed_le (continuous_subtype_val.comp continuous_fst) continuous_const
    have hP2 : IsClosed P2 := (isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst)).inter
      (isClosed_le ((continuous_apply kPrev).comp (continuous_subtype_val.comp continuous_snd)) continuous_const)
    have hP3 : IsClosed P3 := (isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst)).inter
      (isClosed_le continuous_const ((continuous_apply kPrev).comp (continuous_subtype_val.comp continuous_snd)))
    have hcov : (Set.univ : Set (unitInterval × UB)) = P1 ∪ (P2 ∪ P3) := by
      ext p; simp only [P1, P2, P3, Set.mem_univ, Set.mem_union, Set.mem_ofPred_eq, true_iff]
      rcases le_total (p.1 : ℝ) (1 / 2) with hs | hs
      · exact Or.inl hs
      · rcases le_total (p.2.1 kPrev) (1 / 2) with hk | hk
        · exact Or.inr (Or.inl ⟨hs, hk⟩)
        · exact Or.inr (Or.inr ⟨hs, hk⟩)
    rw [← continuousOn_univ, hcov]
    have hc1 : ContinuousOn (fun p : unitInterval × UB => DB_raw (p.1, p.2.1)) P1 := by
      refine ContinuousOn.congr (f := fun p : unitInterval × UB =>
          Function.update p.2.1 kPrev ((1 - 2 * (p.1 : ℝ)) * p.2.1 kPrev +
            (2 * (p.1 : ℝ)) * min 1 (2 * p.2.1 kPrev))) ?_ (fun p hp => by
        dsimp only [DB_raw]; rw [ite_eq_left_iff]; intro hnot; exact absurd hp hnot)
      refine (continuous_pi fun i => ?_).continuousOn
      by_cases hi : i = kPrev
      · subst hi; simp only [Function.update_self]
        let sF : unitInterval × UB → ℝ := fun p => (p.1 : ℝ)
        let xF : unitInterval × UB → ℝ := fun p => p.2.1 i
        have hsF : Continuous sF := continuous_subtype_val.comp continuous_fst
        have hxF : Continuous xF := (continuous_apply i).comp (continuous_subtype_val.comp continuous_snd)
        exact ((continuous_const.sub (continuous_const.mul hsF)).mul hxF).add
          ((continuous_const.mul hsF).mul (continuous_const.min (continuous_const.mul hxF)))
      · simp only [Function.update_of_ne hi]
        exact (continuous_apply i).comp (continuous_subtype_val.comp continuous_snd)
    have hc2 : ContinuousOn (fun p : unitInterval × UB => DB_raw (p.1, p.2.1)) P2 := by
      refine ContinuousOn.congr (f := fun p : unitInterval × UB =>
          Function.update p.2.1 kPrev (2 * p.2.1 kPrev)) ?_ (fun p hp => ?_)
      · refine (continuous_pi fun i => ?_).continuousOn
        by_cases hi : i = kPrev
        · subst hi; simp only [Function.update_self]
          exact continuous_const.mul ((continuous_apply i).comp (continuous_subtype_val.comp continuous_snd))
        · simp only [Function.update_of_ne hi]
          exact (continuous_apply i).comp (continuous_subtype_val.comp continuous_snd)
      · dsimp only [DB_raw]
        split_ifs with hs hk
        · have hs' : (p.1 : ℝ) = 1 / 2 := le_antisymm hs hp.1
          have hmin : min 1 (2 * p.2.1 kPrev) = 2 * p.2.1 kPrev := min_eq_right (by linarith [hp.2])
          rw [hs', hmin]; congr 1; ring
        · rfl
        · exact absurd hp.2 hk
    have hc3 : ContinuousOn (fun p : unitInterval × UB => DB_raw (p.1, p.2.1)) P3 := by
      refine ContinuousOn.congr (f := fun p : unitInterval × UB =>
          let lam : ℝ := (2 * (p.1 : ℝ) - 1) * (2 * p.2.1 kPrev - 1)
          (1 - lam) • Function.update p.2.1 kPrev 1 + lam • c₀) ?_ (fun p hp => ?_)
      · refine (continuous_pi fun i => ?_).continuousOn
        have hlam : Continuous (fun p : unitInterval × UB =>
            (2 * (p.1 : ℝ) - 1) * (2 * p.2.1 kPrev - 1)) :=
          ((continuous_const.mul (continuous_subtype_val.comp continuous_fst)).sub continuous_const).mul
            ((continuous_const.mul ((continuous_apply kPrev).comp
              (continuous_subtype_val.comp continuous_snd))).sub continuous_const)
        by_cases hi : i = kPrev
        · subst hi
          simp only [Pi.add_apply, Pi.smul_apply, Function.update_self, smul_eq_mul, mul_one]
          exact (continuous_const.sub hlam).add (hlam.mul continuous_const)
        · simp only [Pi.add_apply, Pi.smul_apply, Function.update_of_ne hi, smul_eq_mul]
          exact ((continuous_const.sub hlam).mul ((continuous_apply i).comp
            (continuous_subtype_val.comp continuous_snd))).add (hlam.mul continuous_const)
      · dsimp only [DB_raw]
        split_ifs with hs hk
        · have hs' : (p.1 : ℝ) = 1 / 2 := le_antisymm hs hp.1
          have hmin : min 1 (2 * p.2.1 kPrev) = 1 := min_eq_left (by linarith [hp.2])
          rw [hs', hmin]; ext i; by_cases hi : i = kPrev <;> simp [hi]
        · have htp : p.2.1 kPrev = 1 / 2 := le_antisymm hk hp.2
          ext i; by_cases hi : i = kPrev <;> simp [hi, htp]
        · rfl
    exact hc1.union_of_isClosed (hc2.union_of_isClosed hc3 hP2 hP3) hP1 (hP2.union hP3)
  -- Key agreement facts on `R = UA ∩ UB` and at `c₀`:
  have hρA_on_R : ∀ t ∈ UA ∩ UB, ρA_raw t = c₀ := by
    intro t ht
    have htk : t k = 0 := (hUB_sub ht.2).2
    dsimp only [ρA_raw]
    rw [ite_eq_right (by linarith : ¬ (1 / 2 : ℝ) ≤ t k), htk]; simp
  have hρB_on_R : ∀ t ∈ UA ∩ UB, ρB_raw t = c₀ := by
    intro t ht
    have htp : t kPrev = 1 := (hUA_sub ht.1).2
    dsimp only [ρB_raw]
    rw [ite_eq_right (by linarith : ¬ t kPrev ≤ 1 / 2), htp]; simp
  have hDA_on_R : ∀ (s : unitInterval) (t : Fin m → ℝ), t ∈ UA ∩ UB →
      DA_raw (s, t) = if (s : ℝ) ≤ 1 / 2 then t
        else (2 - 2 * (s : ℝ)) • t + (2 * (s : ℝ) - 1) • c₀ := by
    intro s t ht
    have htk : t k = 0 := (hUB_sub ht.2).2
    dsimp only [DA_raw]
    split_ifs with hs hk
    · have hmax : max 0 (2 * t k - 1) = 0 := by rw [htk]; norm_num
      rw [hmax, htk]; ext i; by_cases hi : i = k <;> simp [hi, htk]
    · linarith
    · have hupd : Function.update t k 0 = t := by ext i; by_cases hi : i = k <;> simp [hi, htk]
      rw [hupd, htk]; ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  have hDB_on_R : ∀ (s : unitInterval) (t : Fin m → ℝ), t ∈ UA ∩ UB →
      DB_raw (s, t) = if (s : ℝ) ≤ 1 / 2 then t
        else (2 - 2 * (s : ℝ)) • t + (2 * (s : ℝ) - 1) • c₀ := by
    intro s t ht
    have htp : t kPrev = 1 := (hUA_sub ht.1).2
    dsimp only [DB_raw]
    split_ifs with hs hk
    · have hmin : min 1 (2 * t kPrev) = 1 := by rw [htp]; norm_num
      rw [hmin, htp]; ext i; by_cases hi : i = kPrev <;> simp [hi, htp]
    · linarith
    · have hupd : Function.update t kPrev 1 = t := by ext i; by_cases hi : i = kPrev <;> simp [hi, htp]
      rw [hupd, htp]; ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  have hDA_base : ∀ s : unitInterval, DA_raw (s, c₀) = c₀ := fun s => by
    rw [hDA_on_R s c₀ hc₀]; split_ifs
    · rfl
    · ext i; simp; ring
  have hDB_base : ∀ s : unitInterval, DB_raw (s, c₀) = c₀ := fun s => by
    rw [hDB_on_R s c₀ hc₀]; split_ifs
    · rfl
    · ext i; simp; ring
  have hDA_0 : ∀ t ∈ UA, DA_raw (0, t) = t := fun t _ => by
    dsimp only [DA_raw]; simp
  have hDA_1 : ∀ t ∈ UA, DA_raw (1, t) = ρA_raw t := fun t _ => by
    dsimp only [DA_raw, ρA_raw]
    rw [ite_eq_right (by norm_num : ¬ ((1 : unitInterval) : ℝ) ≤ 1 / 2)]
    split_ifs
    · rfl
    · ext i; simp; ring
  have hDB_0 : ∀ t ∈ UB, DB_raw (0, t) = t := fun t _ => by
    dsimp only [DB_raw]; simp
  have hDB_1 : ∀ t ∈ UB, DB_raw (1, t) = ρB_raw t := fun t _ => by
    dsimp only [DB_raw, ρB_raw]
    rw [ite_eq_right (by norm_num : ¬ ((1 : unitInterval) : ℝ) ≤ 1 / 2)]
    split_ifs
    · rfl
    · ext i; simp; ring
  -- Define `Φ : UA ∪ UB → PointedWedge YA yA YB yB` and `Ψ : PointedWedge YA yA YB yB → UA ∪ UB`
  let Phi_fun : (UA ∪ UB : Set (Fin m → ℝ)) → PointedWedge YA yA YB yB := fun t =>
    if h : t.1 ∈ UA then PointedWedge.inl (eA.toFun (ρA ⟨t.1, h⟩))
    else PointedWedge.inr (eB.toFun (ρB ⟨t.1, t.2.resolve_left h⟩))
  have hPhi_on_A : ∀ (t : (UA ∪ UB : Set (Fin m → ℝ))) (h : t.1 ∈ UA),
      Phi_fun t = PointedWedge.inl (eA.toFun (ρA ⟨t.1, h⟩)) := fun t h => by
    dsimp only [Phi_fun]; rw [dite_eq_left_of_eq_true (eq_true h)]
  have hPhi_on_B : ∀ (t : (UA ∪ UB : Set (Fin m → ℝ))) (h : t.1 ∈ UB),
      Phi_fun t = PointedWedge.inr (eB.toFun (ρB ⟨t.1, h⟩)) := fun t h => by
    dsimp only [Phi_fun]
    split_ifs with hA
    · have hAeq : ρA ⟨t.1, hA⟩ = ⟨c₀, hc₀.1⟩ := Subtype.ext (hρA_on_R t.1 ⟨hA, h⟩)
      have hBeq : ρB ⟨t.1, h⟩ = ⟨c₀, hc₀.2⟩ := Subtype.ext (hρB_on_R t.1 ⟨hA, h⟩)
      rw [hAeq, hBeq, eA.map_base, eB.map_base]; rfl
    · rfl
  let SA : Set (UA ∪ UB : Set (Fin m → ℝ)) := {t | t.1 ∈ UA}
  let SB : Set (UA ∪ UB : Set (Fin m → ℝ)) := {t | t.1 ∈ UB}
  have hSA_cl : IsClosed SA := hUA_cl.preimage continuous_subtype_val
  have hSB_cl : IsClosed SB := hUB_cl.preimage continuous_subtype_val
  have hS_cov : (Set.univ : Set (UA ∪ UB : Set (Fin m → ℝ))) = SA ∪ SB := by
    ext t; exact ⟨fun _ => t.2, fun _ => trivial⟩
  have hPhi_cont : Continuous Phi_fun := by
    rw [← continuousOn_univ, hS_cov]
    have hcA : ContinuousOn Phi_fun SA := by
      let fA_val : (UA ∪ UB : Set (Fin m → ℝ)) → Fin m → ℝ := fun t => if t.1 ∈ UA then ρA_raw t.1 else c₀
      have hfA_mem : ∀ t, fA_val t ∈ UA := fun t => by
        dsimp only [fA_val]; split_ifs with h; exact hρA_mem t.1 h; exact hc₀.1
      have hfA_raw : ContinuousOn fA_val SA :=
        (hρA_cont.comp continuous_subtype_val.continuousOn fun _ ht => ht).congr fun t ht => by
          simp only [Function.comp_apply, fA_val, show t.1 ∈ UA from ht, ↓reduceIte]
      have hsub : ContinuousOn (fun t => (⟨fA_val t, hfA_mem t⟩ : UA)) SA :=
        continuousOn_subtype_mk hfA_raw hfA_mem
      refine ((PointedWedge.continuous_inl.comp eA.toFun.continuous).comp_continuousOn hsub).congr fun t ht => ?_
      rw [hPhi_on_A t ht]; congr 2; apply Subtype.ext
      simp only [ρA, fA_val, show t.1 ∈ UA from ht, ↓reduceIte]; rfl
    have hcB : ContinuousOn Phi_fun SB := by
      let fB_val : (UA ∪ UB : Set (Fin m → ℝ)) → Fin m → ℝ := fun t => if t.1 ∈ UB then ρB_raw t.1 else c₀
      have hfB_mem : ∀ t, fB_val t ∈ UB := fun t => by
        dsimp only [fB_val]; split_ifs with h; exact hρB_mem t.1 h; exact hc₀.2
      have hfB_raw : ContinuousOn fB_val SB :=
        (hρB_cont.comp continuous_subtype_val.continuousOn fun _ ht => ht).congr fun t ht => by
          simp only [Function.comp_apply, fB_val, show t.1 ∈ UB from ht, ↓reduceIte]
      have hsub : ContinuousOn (fun t => (⟨fB_val t, hfB_mem t⟩ : UB)) SB :=
        continuousOn_subtype_mk hfB_raw hfB_mem
      refine ((PointedWedge.continuous_inr.comp eB.toFun.continuous).comp_continuousOn hsub).congr fun t ht => ?_
      rw [hPhi_on_B t ht]; congr 2; apply Subtype.ext
      simp only [ρB, fB_val, show t.1 ∈ UB from ht, ↓reduceIte]; rfl
    exact hcA.union_of_isClosed hcB hSA_cl hSB_cl
  let Φ : C((UA ∪ UB : Set (Fin m → ℝ)), PointedWedge YA yA YB yB) := ⟨Phi_fun, hPhi_cont⟩
  let inclA : C(UA, (UA ∪ UB : Set (Fin m → ℝ))) :=
    ⟨fun t => ⟨t.1, Or.inl t.2⟩, continuous_subtype_val.subtype_mk _⟩
  let inclB : C(UB, (UA ∪ UB : Set (Fin m → ℝ))) :=
    ⟨fun t => ⟨t.1, Or.inr t.2⟩, continuous_subtype_val.subtype_mk _⟩
  let Ψ : C(PointedWedge YA yA YB yB, (UA ∪ UB : Set (Fin m → ℝ))) :=
    PointedWedge.lift (inclA.comp eA.invFun) (inclB.comp eB.invFun) (by
      apply Subtype.ext
      change (eA.invFun yA).1 = (eB.invFun yB).1
      rw [eA.inv_base, eB.inv_base])
  -- Left homotopy `Ψ ∘ Φ ≃ id`: 2 stages glued across `SA` and `SB`
  -- Stage 1: `Ψ(Φ(t)) = eA.invFun(eA.toFun(ρA t)) ≃ ρA t` via `eA.left_inv` (and `eB.left_inv` on `SB`)
  -- Stage 2: `ρA t ≃ t` via `DA.symm` (and `DB.symm` on `SB`)
  let stage1_fun : unitInterval × (UA ∪ UB : Set (Fin m → ℝ)) → (UA ∪ UB : Set (Fin m → ℝ)) := fun p =>
    if h : p.2.1 ∈ UA then inclA (eA.left_inv (p.1, ρA ⟨p.2.1, h⟩))
    else inclB (eB.left_inv (p.1, ρB ⟨p.2.1, p.2.2.resolve_left h⟩))
  have hstage1_A : ∀ (s : unitInterval) (t : (UA ∪ UB : Set (Fin m → ℝ))) (h : t.1 ∈ UA),
      stage1_fun (s, t) = inclA (eA.left_inv (s, ρA ⟨t.1, h⟩)) := fun s t h => by
    dsimp only [stage1_fun]; rw [dite_eq_left_of_eq_true (eq_true h)]
  have hstage1_B : ∀ (s : unitInterval) (t : (UA ∪ UB : Set (Fin m → ℝ))) (h : t.1 ∈ UB),
      stage1_fun (s, t) = inclB (eB.left_inv (s, ρB ⟨t.1, h⟩)) := fun s t h => by
    dsimp only [stage1_fun]
    split_ifs with hA
    · have hAeq : ρA ⟨t.1, hA⟩ = ⟨c₀, hc₀.1⟩ := Subtype.ext (hρA_on_R t.1 ⟨hA, h⟩)
      have hBeq : ρB ⟨t.1, h⟩ = ⟨c₀, hc₀.2⟩ := Subtype.ext (hρB_on_R t.1 ⟨hA, h⟩)
      have hpA : eA.left_inv (s, ⟨c₀, hc₀.1⟩) = ⟨c₀, hc₀.1⟩ := by
        have := eA.left_inv.prop' s ⟨c₀, hc₀.1⟩ (Set.mem_singleton _)
        simpa [eA.map_base, eA.inv_base] using this
      have hpB : eB.left_inv (s, ⟨c₀, hc₀.2⟩) = ⟨c₀, hc₀.2⟩ := by
        have := eB.left_inv.prop' s ⟨c₀, hc₀.2⟩ (Set.mem_singleton _)
        simpa [eB.map_base, eB.inv_base] using this
      rw [hAeq, hBeq, hpA, hpB]; rfl
    · rfl
  let mid_fun : (UA ∪ UB : Set (Fin m → ℝ)) → (UA ∪ UB : Set (Fin m → ℝ)) := fun t =>
    if h : t.1 ∈ UA then inclA (ρA ⟨t.1, h⟩) else inclB (ρB ⟨t.1, t.2.resolve_left h⟩)
  have hmid_cont : Continuous mid_fun := by
    rw [← continuousOn_univ, hS_cov]
    have hcA : ContinuousOn mid_fun SA := by
      let fA_val : (UA ∪ UB : Set (Fin m → ℝ)) → Fin m → ℝ := fun t => if t.1 ∈ UA then ρA_raw t.1 else c₀
      have hfA_mem : ∀ t, fA_val t ∈ UA ∪ UB := fun t =>
        Or.inl (by dsimp only [fA_val]; split_ifs with h; exact hρA_mem t.1 h; exact hc₀.1)
      have hfA_raw : ContinuousOn fA_val SA :=
        (hρA_cont.comp continuous_subtype_val.continuousOn fun _ ht => ht).congr fun t ht => by
          simp only [Function.comp_apply, fA_val, show t.1 ∈ UA from ht, ↓reduceIte]
      refine (continuousOn_subtype_mk hfA_raw hfA_mem).congr fun t ht => ?_
      apply Subtype.ext
      simp only [mid_fun, fA_val, show t.1 ∈ UA from ht, ↓reduceDIte, ↓reduceIte]; rfl
    have hcB : ContinuousOn mid_fun SB := by
      let fB_val : (UA ∪ UB : Set (Fin m → ℝ)) → Fin m → ℝ := fun t => if t.1 ∈ UB then ρB_raw t.1 else c₀
      have hfB_mem : ∀ t, fB_val t ∈ UA ∪ UB := fun t =>
        Or.inr (by dsimp only [fB_val]; split_ifs with h; exact hρB_mem t.1 h; exact hc₀.2)
      have hfB_raw : ContinuousOn fB_val SB :=
        (hρB_cont.comp continuous_subtype_val.continuousOn fun _ ht => ht).congr fun t ht => by
          simp only [Function.comp_apply, fB_val, show t.1 ∈ UB from ht, ↓reduceIte]
      refine (continuousOn_subtype_mk hfB_raw hfB_mem).congr fun t ht => ?_
      apply Subtype.ext
      have htB : t.1 ∈ UB := ht
      simp only [mid_fun, fB_val, htB, ↓reduceIte]
      split_ifs with hA
      · change ρA_raw t.1 = ρB_raw t.1
        rw [hρA_on_R t.1 ⟨hA, htB⟩, hρB_on_R t.1 ⟨hA, htB⟩]
      · rfl
    exact hcA.union_of_isClosed hcB hSA_cl hSB_cl
  let midMap : C((UA ∪ UB : Set (Fin m → ℝ)), (UA ∪ UB : Set (Fin m → ℝ))) := ⟨mid_fun, hmid_cont⟩
  have hstage1_cont : Continuous stage1_fun := by
    let PA : Set (unitInterval × (UA ∪ UB : Set (Fin m → ℝ))) := {p | p.2.1 ∈ UA}
    let PB : Set (unitInterval × (UA ∪ UB : Set (Fin m → ℝ))) := {p | p.2.1 ∈ UB}
    have hPA : IsClosed PA := hUA_cl.preimage (continuous_subtype_val.comp continuous_snd)
    have hPB : IsClosed PB := hUB_cl.preimage (continuous_subtype_val.comp continuous_snd)
    have hPcov : (Set.univ : Set (unitInterval × (UA ∪ UB : Set (Fin m → ℝ)))) = PA ∪ PB := by
      ext p; exact ⟨fun _ => p.2.2, fun _ => trivial⟩
    rw [← continuousOn_univ, hPcov]
    have hcA : ContinuousOn stage1_fun PA := by
      let fA_val : unitInterval × (UA ∪ UB : Set (Fin m → ℝ)) → Fin m → ℝ :=
        fun p => if p.2.1 ∈ UA then ρA_raw p.2.1 else c₀
      have hfA_mem : ∀ p, fA_val p ∈ UA := fun p => by
        dsimp only [fA_val]; split_ifs with h; exact hρA_mem p.2.1 h; exact hc₀.1
      have hfA_raw : ContinuousOn fA_val PA :=
        (hρA_cont.comp (continuous_subtype_val.comp continuous_snd).continuousOn fun _ hp => hp).congr fun p hp => by
          simp only [Function.comp_apply, fA_val, show p.2.1 ∈ UA from hp, ↓reduceIte]
      have hsub := continuousOn_subtype_mk hfA_raw hfA_mem
      refine ((inclA.continuous.comp eA.left_inv.continuous).comp_continuousOn
        (continuous_fst.continuousOn.prodMk hsub)).congr fun p hp => ?_
      rw [hstage1_A p.1 p.2 hp]; congr 3; apply Subtype.ext
      simp only [ρA, fA_val, show p.2.1 ∈ UA from hp, ↓reduceIte]; rfl
    have hcB : ContinuousOn stage1_fun PB := by
      let fB_val : unitInterval × (UA ∪ UB : Set (Fin m → ℝ)) → Fin m → ℝ :=
        fun p => if p.2.1 ∈ UB then ρB_raw p.2.1 else c₀
      have hfB_mem : ∀ p, fB_val p ∈ UB := fun p => by
        dsimp only [fB_val]; split_ifs with h; exact hρB_mem p.2.1 h; exact hc₀.2
      have hfB_raw : ContinuousOn fB_val PB :=
        (hρB_cont.comp (continuous_subtype_val.comp continuous_snd).continuousOn fun _ hp => hp).congr fun p hp => by
          simp only [Function.comp_apply, fB_val, show p.2.1 ∈ UB from hp, ↓reduceIte]
      have hsub := continuousOn_subtype_mk hfB_raw hfB_mem
      refine ((inclB.continuous.comp eB.left_inv.continuous).comp_continuousOn
        (continuous_fst.continuousOn.prodMk hsub)).congr fun p hp => ?_
      rw [hstage1_B p.1 p.2 hp]; congr 3; apply Subtype.ext
      simp only [ρB, fB_val, show p.2.1 ∈ UB from hp, ↓reduceIte]; rfl
    exact hcA.union_of_isClosed hcB hPA hPB
  let H_left1 : ContinuousMap.Homotopy (Ψ.comp Φ) midMap := {
    toFun := stage1_fun
    continuous_toFun := hstage1_cont
    map_zero_left := fun t => by
      rcases t.2 with hA | hB
      · rw [hstage1_A 0 t hA, eA.left_inv.apply_zero]
        change inclA (eA.invFun (eA.toFun (ρA ⟨t.1, hA⟩))) = Ψ (Phi_fun t)
        rw [hPhi_on_A t hA]; simp [Ψ]
      · rw [hstage1_B 0 t hB, eB.left_inv.apply_zero]
        change inclB (eB.invFun (eB.toFun (ρB ⟨t.1, hB⟩))) = Ψ (Phi_fun t)
        rw [hPhi_on_B t hB]; simp [Ψ]
    map_one_left := fun t => by
      rcases t.2 with hA | hB
      · rw [hstage1_A 1 t hA, eA.left_inv.apply_one]
        change inclA (ρA ⟨t.1, hA⟩) = mid_fun t
        dsimp only [mid_fun]; rw [dite_eq_left_of_eq_true (eq_true hA)]
      · rw [hstage1_B 1 t hB, eB.left_inv.apply_one]
        change inclB (ρB ⟨t.1, hB⟩) = mid_fun t
        dsimp only [mid_fun]
        split_ifs with hA
        · apply Subtype.ext; change ρB_raw t.1 = ρA_raw t.1
          rw [hρA_on_R t.1 ⟨hA, hB⟩, hρB_on_R t.1 ⟨hA, hB⟩]
        · rfl
  }
  let stage2_fun : unitInterval × (UA ∪ UB : Set (Fin m → ℝ)) → (UA ∪ UB : Set (Fin m → ℝ)) := fun p =>
    if h : p.2.1 ∈ UA then ⟨DA_raw (unitInterval.symm p.1, p.2.1), Or.inl (hDA_mem _ _ h)⟩
    else ⟨DB_raw (unitInterval.symm p.1, p.2.1), Or.inr (hDB_mem _ _ (p.2.2.resolve_left h))⟩
  have hstage2_A : ∀ (s : unitInterval) (t : (UA ∪ UB : Set (Fin m → ℝ))) (h : t.1 ∈ UA),
      stage2_fun (s, t) = ⟨DA_raw (unitInterval.symm s, t.1), Or.inl (hDA_mem _ _ h)⟩ := fun s t h => by
    dsimp only [stage2_fun]; rw [dite_eq_left_of_eq_true (eq_true h)]
  have hstage2_B : ∀ (s : unitInterval) (t : (UA ∪ UB : Set (Fin m → ℝ))) (h : t.1 ∈ UB),
      stage2_fun (s, t) = ⟨DB_raw (unitInterval.symm s, t.1), Or.inr (hDB_mem _ _ h)⟩ := fun s t h => by
    dsimp only [stage2_fun]
    split_ifs with hA
    · apply Subtype.ext
      change DA_raw (unitInterval.symm s, t.1) = DB_raw (unitInterval.symm s, t.1)
      rw [hDA_on_R _ t.1 ⟨hA, h⟩, hDB_on_R _ t.1 ⟨hA, h⟩]
    · rfl
  have hstage2_cont : Continuous stage2_fun := by
    let PA : Set (unitInterval × (UA ∪ UB : Set (Fin m → ℝ))) := {p | p.2.1 ∈ UA}
    let PB : Set (unitInterval × (UA ∪ UB : Set (Fin m → ℝ))) := {p | p.2.1 ∈ UB}
    have hPA : IsClosed PA := hUA_cl.preimage (continuous_subtype_val.comp continuous_snd)
    have hPB : IsClosed PB := hUB_cl.preimage (continuous_subtype_val.comp continuous_snd)
    have hPcov : (Set.univ : Set (unitInterval × (UA ∪ UB : Set (Fin m → ℝ)))) = PA ∪ PB := by
      ext p; exact ⟨fun _ => p.2.2, fun _ => trivial⟩
    rw [← continuousOn_univ, hPcov]
    have hcA : ContinuousOn stage2_fun PA := by
      let gA_val : unitInterval × (UA ∪ UB : Set (Fin m → ℝ)) → Fin m → ℝ :=
        fun p => if p.2.1 ∈ UA then p.2.1 else c₀
      have hgA_mem : ∀ p, gA_val p ∈ UA := fun p => by
        dsimp only [gA_val]; split_ifs with h; exact h; exact hc₀.1
      have hgA_raw : ContinuousOn gA_val PA :=
        (continuous_subtype_val.comp continuous_snd).continuousOn.congr fun p hp => by
          simp only [Function.comp_apply, gA_val, show p.2.1 ∈ UA from hp, ↓reduceIte]
      have hmap : ContinuousOn (fun p : unitInterval × (UA ∪ UB : Set (Fin m → ℝ)) =>
          (unitInterval.symm p.1, (⟨gA_val p, hgA_mem p⟩ : UA))) PA :=
        (unitInterval.continuous_symm.comp continuous_fst).continuousOn.prodMk
          (continuousOn_subtype_mk hgA_raw hgA_mem)
      have hcRaw := hDA_cont.comp_continuousOn hmap
      have hraw_mem : ∀ p, DA_raw (unitInterval.symm p.1, gA_val p) ∈ UA ∪ UB :=
        fun p => Or.inl (hDA_mem _ _ (hgA_mem p))
      refine (continuousOn_subtype_mk hcRaw hraw_mem).congr fun p hp => ?_
      rw [hstage2_A p.1 p.2 hp]; apply Subtype.ext
      simp only [Function.comp_apply, gA_val, show p.2.1 ∈ UA from hp, ↓reduceIte]
    have hcB : ContinuousOn stage2_fun PB := by
      let gB_val : unitInterval × (UA ∪ UB : Set (Fin m → ℝ)) → Fin m → ℝ :=
        fun p => if p.2.1 ∈ UB then p.2.1 else c₀
      have hgB_mem : ∀ p, gB_val p ∈ UB := fun p => by
        dsimp only [gB_val]; split_ifs with h; exact h; exact hc₀.2
      have hgB_raw : ContinuousOn gB_val PB :=
        (continuous_subtype_val.comp continuous_snd).continuousOn.congr fun p hp => by
          simp only [Function.comp_apply, gB_val, show p.2.1 ∈ UB from hp, ↓reduceIte]
      have hmap : ContinuousOn (fun p : unitInterval × (UA ∪ UB : Set (Fin m → ℝ)) =>
          (unitInterval.symm p.1, (⟨gB_val p, hgB_mem p⟩ : UB))) PB :=
        (unitInterval.continuous_symm.comp continuous_fst).continuousOn.prodMk
          (continuousOn_subtype_mk hgB_raw hgB_mem)
      have hcRaw := hDB_cont.comp_continuousOn hmap
      have hraw_mem : ∀ p, DB_raw (unitInterval.symm p.1, gB_val p) ∈ UA ∪ UB :=
        fun p => Or.inr (hDB_mem _ _ (hgB_mem p))
      refine (continuousOn_subtype_mk hcRaw hraw_mem).congr fun p hp => ?_
      rw [hstage2_B p.1 p.2 hp]; apply Subtype.ext
      simp only [Function.comp_apply, gB_val, show p.2.1 ∈ UB from hp, ↓reduceIte]
    exact hcA.union_of_isClosed hcB hPA hPB
  let H_left2 : ContinuousMap.Homotopy midMap (ContinuousMap.id _) := {
    toFun := stage2_fun
    continuous_toFun := hstage2_cont
    map_zero_left := fun t => by
      rcases t.2 with hA | hB
      · rw [hstage2_A 0 t hA]
        apply Subtype.ext
        change DA_raw (unitInterval.symm 0, t.1) = (mid_fun t).1
        rw [unitInterval.symm_zero, hDA_1 t.1 hA]
        dsimp only [mid_fun]
        rw [dite_eq_left_of_eq_true (eq_true hA)]; rfl
      · rw [hstage2_B 0 t hB]
        apply Subtype.ext
        change DB_raw (unitInterval.symm 0, t.1) = (mid_fun t).1
        rw [unitInterval.symm_zero, hDB_1 t.1 hB]
        dsimp only [mid_fun]
        split_ifs with hA
        · change ρB_raw t.1 = ρA_raw t.1
          rw [hρA_on_R t.1 ⟨hA, hB⟩, hρB_on_R t.1 ⟨hA, hB⟩]
        · rfl
    map_one_left := fun t => by
      rcases t.2 with hA | hB
      · rw [hstage2_A 1 t hA]
        apply Subtype.ext
        change DA_raw (unitInterval.symm 1, t.1) = t.1
        rw [unitInterval.symm_one]; exact hDA_0 t.1 hA
      · rw [hstage2_B 1 t hB]
        apply Subtype.ext
        change DB_raw (unitInterval.symm 1, t.1) = t.1
        rw [unitInterval.symm_one]; exact hDB_0 t.1 hB
  }
  -- Right homotopy `Φ ∘ Ψ ≃ id`: 2 stages via `PointedWedge.map` (each slice fixes `base`)!
  let DA_hom : ContinuousMap.HomotopyRel ρA (ContinuousMap.id UA) {⟨c₀, hc₀.1⟩} := {
    toFun := fun p => ⟨DA_raw (unitInterval.symm p.1, p.2.1), hDA_mem _ _ p.2.2⟩
    continuous_toFun := Continuous.subtype_mk
      (hDA_cont.comp ((unitInterval.continuous_symm.comp continuous_fst).prodMk continuous_snd))
      (fun p => hDA_mem _ _ p.2.2)
    map_zero_left := fun t => by apply Subtype.ext; change DA_raw (unitInterval.symm 0, t.1) = ρA_raw t.1; rw [unitInterval.symm_zero]; exact hDA_1 t.1 t.2
    map_one_left := fun t => by apply Subtype.ext; change DA_raw (unitInterval.symm 1, t.1) = t.1; rw [unitInterval.symm_one]; exact hDA_0 t.1 t.2
    prop' := fun s t ht => by
      rw [Set.mem_singleton_iff.mp ht]
      apply Subtype.ext
      change DA_raw (unitInterval.symm s, c₀) = ρA_raw c₀
      rw [hDA_base, hρA_on_R c₀ hc₀]
  }
  let DB_hom : ContinuousMap.HomotopyRel ρB (ContinuousMap.id UB) {⟨c₀, hc₀.2⟩} := {
    toFun := fun p => ⟨DB_raw (unitInterval.symm p.1, p.2.1), hDB_mem _ _ p.2.2⟩
    continuous_toFun := Continuous.subtype_mk
      (hDB_cont.comp ((unitInterval.continuous_symm.comp continuous_fst).prodMk continuous_snd))
      (fun p => hDB_mem _ _ p.2.2)
    map_zero_left := fun t => by apply Subtype.ext; change DB_raw (unitInterval.symm 0, t.1) = ρB_raw t.1; rw [unitInterval.symm_zero]; exact hDB_1 t.1 t.2
    map_one_left := fun t => by apply Subtype.ext; change DB_raw (unitInterval.symm 1, t.1) = t.1; rw [unitInterval.symm_one]; exact hDB_0 t.1 t.2
    prop' := fun s t ht => by
      rw [Set.mem_singleton_iff.mp ht]
      apply Subtype.ext
      change DB_raw (unitInterval.symm s, c₀) = ρB_raw c₀
      rw [hDB_base, hρB_on_R c₀ hc₀]
  }
  let hA_1 : ContinuousMap.HomotopyRel
      (eA.toFun.comp (ρA.comp eA.invFun)) (eA.toFun.comp eA.invFun) {yA} := {
    toFun := fun p => eA.toFun (DA_hom (p.1, eA.invFun p.2))
    continuous_toFun := eA.toFun.continuous.comp
      (DA_hom.continuous.comp (continuous_fst.prodMk (eA.invFun.continuous.comp continuous_snd)))
    map_zero_left := fun y => congrArg eA.toFun (DA_hom.map_zero_left (eA.invFun y))
    map_one_left := fun y => congrArg eA.toFun (DA_hom.map_one_left (eA.invFun y))
    prop' := fun s y hy => by
      rw [Set.mem_singleton_iff.mp hy]
      have h1 := DA_hom.prop' s (eA.invFun yA) (by rw [eA.inv_base]; exact Set.mem_singleton _)
      exact congrArg eA.toFun h1
  }
  let hB_1 : ContinuousMap.HomotopyRel
      (eB.toFun.comp (ρB.comp eB.invFun)) (eB.toFun.comp eB.invFun) {yB} := {
    toFun := fun p => eB.toFun (DB_hom (p.1, eB.invFun p.2))
    continuous_toFun := eB.toFun.continuous.comp
      (DB_hom.continuous.comp (continuous_fst.prodMk (eB.invFun.continuous.comp continuous_snd)))
    map_zero_left := fun y => congrArg eB.toFun (DB_hom.map_zero_left (eB.invFun y))
    map_one_left := fun y => congrArg eB.toFun (DB_hom.map_one_left (eB.invFun y))
    prop' := fun s y hy => by
      rw [Set.mem_singleton_iff.mp hy]
      have h1 := DB_hom.prop' s (eB.invFun yB) (by rw [eB.inv_base]; exact Set.mem_singleton _)
      exact congrArg eB.toFun h1
  }
  let hA_full : ContinuousMap.HomotopyRel
      (eA.toFun.comp (ρA.comp eA.invFun)) (ContinuousMap.id YA) {yA} :=
    hA_1.trans eA.right_inv
  let hB_full : ContinuousMap.HomotopyRel
      (eB.toFun.comp (ρB.comp eB.invFun)) (ContinuousMap.id YB) {yB} :=
    hB_1.trans eB.right_inv
  have hA_fix : ∀ s : unitInterval, hA_full (s, yA) = yA := fun s => by
    have hp := hA_full.prop' s yA (Set.mem_singleton _)
    have hρc : ρA ⟨c₀, hc₀.1⟩ = ⟨c₀, hc₀.1⟩ := Subtype.ext (hρA_on_R c₀ hc₀)
    simpa [eA.inv_base, hρc, eA.map_base] using hp
  have hB_fix : ∀ s : unitInterval, hB_full (s, yB) = yB := fun s => by
    have hp := hB_full.prop' s yB (Set.mem_singleton _)
    have hρc : ρB ⟨c₀, hc₀.2⟩ = ⟨c₀, hc₀.2⟩ := Subtype.ext (hρB_on_R c₀ hc₀)
    simpa [eB.inv_base, hρc, eB.map_base] using hp
  have hHR_mem : ∀ p : unitInterval × PointedWedge YA yA YB yB,
      hA_full (p.1, p.2.1.1) = yA ∨ hB_full (p.1, p.2.1.2) = yB := fun p => by
    rcases p.2.2 with h1 | h2
    · left; rw [h1]; exact hA_fix p.1
    · right; rw [h2]; exact hB_fix p.1
  let H_right : ContinuousMap.Homotopy (Φ.comp Ψ) (ContinuousMap.id _) := {
    toFun := fun p => ⟨(hA_full (p.1, p.2.1.1), hB_full (p.1, p.2.1.2)), hHR_mem p⟩
    continuous_toFun := Continuous.subtype_mk
      ((hA_full.continuous.comp (continuous_fst.prodMk
          (continuous_fst.comp (continuous_subtype_val.comp continuous_snd)))).prodMk
        (hB_full.continuous.comp (continuous_fst.prodMk
          (continuous_snd.comp (continuous_subtype_val.comp continuous_snd))))) hHR_mem
    map_zero_left := fun z => by
      apply Subtype.ext; apply Prod.ext
      · change hA_full (0, z.1.1) = (Phi_fun (Ψ z)).1.1
        rcases z.2 with h1 | h2
        · rw [h1, hA_fix 0]
          have hz : z = PointedWedge.inr z.1.2 := Subtype.ext (Prod.ext h1 rfl)
          rw [hz]; simp only [Ψ, PointedWedge.lift_inr]
          rw [hPhi_on_B _ (eB.invFun z.1.2).2]; rfl
        · rw [hA_full.apply_zero]
          have hz : z = PointedWedge.inl z.1.1 := Subtype.ext (Prod.ext rfl h2)
          rw [hz]; simp only [Ψ, PointedWedge.lift_inl]
          rw [hPhi_on_A _ (eA.invFun z.1.1).2]; rfl
      · change hB_full (0, z.1.2) = (Phi_fun (Ψ z)).1.2
        rcases z.2 with h1 | h2
        · rw [hB_full.apply_zero]
          have hz : z = PointedWedge.inr z.1.2 := Subtype.ext (Prod.ext h1 rfl)
          rw [hz]; simp only [Ψ, PointedWedge.lift_inr]
          rw [hPhi_on_B _ (eB.invFun z.1.2).2]; rfl
        · rw [h2, hB_fix 0]
          have hz : z = PointedWedge.inl z.1.1 := Subtype.ext (Prod.ext rfl h2)
          rw [hz]; simp only [Ψ, PointedWedge.lift_inl]
          rw [hPhi_on_A _ (eA.invFun z.1.1).2]; rfl
    map_one_left := fun z => by
      apply Subtype.ext; apply Prod.ext
      · exact hA_full.apply_one z.1.1
      · exact hB_full.apply_one z.1.2
  }
  { toFun := Φ
    invFun := Ψ
    left_inv := ⟨H_left1.trans H_left2⟩
    right_inv := ⟨H_right⟩ }

end CollarGluing

/-! ## 4. Theorem II.3(a): `exactSubcomplex n ≃ₕ indPath (numN n)` -/

section TheoremII3a

/-- Face zeros for `exactSubcomplex n` in `[0, 1]^m` (`m = n / 2`), indexed by `Fin (numN n)`. -/
private def exactZeros (n : ℕ) (v : Fin (numN n)) : Finset (Fin (n / 2)) :=
  if Even n then
    if h : v.1 < n / 2 then {⟨v.1, h⟩} else ∅
  else
    if h : v.1 + 1 < n / 2 then {⟨v.1 + 1, h⟩} else ∅

/-- Face ones for `exactSubcomplex n` in `[0, 1]^m` (`m = n / 2`), indexed by `Fin (numN n)`. -/
private def exactOnes (n : ℕ) (v : Fin (numN n)) : Finset (Fin (n / 2)) :=
  if Even n then
    if h : 1 ≤ v.1 ∧ v.1 - 1 < n / 2 then {⟨v.1 - 1, h.2⟩} else ∅
  else
    if h : v.1 < n / 2 then {⟨v.1, h⟩} else ∅

private lemma numN_odd {n : ℕ} (ho : ¬ Even n) : numN n = n / 2 := by
  have hodd : n % 2 = 1 := Nat.odd_iff.mp (Nat.not_even_iff_odd.mp ho)
  simp only [numN, ho, ↓reduceIte]; omega

private lemma exact_disj (n : ℕ) (v : Fin (numN n)) : Disjoint (exactZeros n v) (exactOnes n v) := by
  unfold exactZeros exactOnes
  split_ifs <;> (simp_all [Fin.ext_iff]; try omega)

private def exact_conflictGraph_iso (n : ℕ) (_hn : 2 ≤ n) :
    conflictGraph (exactZeros n) (exactOnes n) (exact_disj n) ≃g
      SimpleGraph.pathGraph (numN n) := {
  toEquiv := Equiv.refl _
  map_rel_iff' := by
    intro v w
    simp only [Equiv.refl_apply, conflictGraph, SimpleGraph.pathGraph_adj]
    unfold exactZeros exactOnes
    by_cases he : Even n
    · have hN : numN n = n / 2 + 1 := by simp [numN, he]
      have hv : v.1 ≤ n / 2 := by have := v.isLt; omega
      have hw : w.1 ≤ n / 2 := by have := w.isLt; omega
      simp only [he, ↓reduceIte]
      split_ifs <;> (simp_all [Fin.ext_iff]; try omega)
    · have hN : numN n = n / 2 := numN_odd he
      have hv : v.1 < n / 2 := by have := v.isLt; omega
      have hw : w.1 < n / 2 := by have := w.isLt; omega
      simp only [he, ↓reduceIte, hv, hw, ↓reduceDIte]
      split_ifs <;> (simp_all [Fin.ext_iff]; try omega)
}

private lemma exactSubcomplex_img_iff (n : ℕ) (hn : 2 ≤ n) (u : cubeB n) :
    u.1 ∈ exactSubcomplex n ↔
      (cubeBHomeoUnitCube n hn u).1 ∈ cubicalUnion (n / 2) (exactZeros n) (exactOnes n) := by
  have hm : 0 < n / 2 := by omega
  set t := (cubeBHomeoUnitCube n hn u).1
  have htU : t ∈ unitCube (n / 2) := (cubeBHomeoUnitCube n hn u).2
  have hFm_iff : u.1 ∈ faceFm n ↔ t ⟨n / 2 - 1, by omega⟩ = 1 := by
    rw [cubeBHomeoUnitCube_eq_one_iff hn u]
    have h0 : n / 2 - (n / 2 - 1) - 1 = 0 := by omega
    rw [h0, cosNode_zero]
    constructor
    · rintro ⟨_, i, hi, hui⟩
      have : i = ⟨n / 2 - 1, by omega⟩ := Fin.ext (by dsimp; omega)
      rwa [← this]
    · intro h; exact ⟨u.2, ⟨n / 2 - 1, by omega⟩, show (n / 2 - 1) + 1 = n / 2 by omega, h⟩
  have hF0_iff : Even n → (u.1 ∈ faceF0 n ↔ t ⟨0, hm⟩ = 0) := fun he => by
    rw [cubeBHomeoUnitCube_eq_zero_iff hn u]
    simp only [Nat.sub_zero, cosNode_half_even hn he]
    constructor
    · rintro ⟨_, i, hi, hui⟩
      have : i = ⟨0, hm⟩ := Fin.ext hi
      rwa [← this]
    · intro h; exact ⟨u.2, ⟨0, hm⟩, rfl, h⟩
  have hR_iff : ∀ (k : ℕ) (hk1 : 1 ≤ k) (hk2 : k < n / 2),
      (u.1 ∈ ridgeR n k ↔ t ⟨k - 1, by omega⟩ = 1 ∧ t ⟨k, by omega⟩ = 0) := fun k hk1 hk2 => by
    rw [cubeBHomeoUnitCube_eq_one_iff hn u, cubeBHomeoUnitCube_eq_zero_iff hn u]
    have hsub : n / 2 - (k - 1) - 1 = n / 2 - k := by omega
    rw [hsub]
    constructor
    · rintro ⟨_, hR⟩
      exact ⟨hR ⟨k - 1, by omega⟩ (Or.inl (show (k - 1) + 1 = k by omega)), hR ⟨k, by omega⟩ (Or.inr rfl)⟩
    · rintro ⟨h1, h2⟩
      refine ⟨u.2, fun i hi => ?_⟩
      rcases hi with hi | hi
      · have : i = ⟨k - 1, by omega⟩ := Fin.ext (by dsimp; omega)
        rwa [this]
      · have : i = ⟨k, by omega⟩ := Fin.ext hi
        rwa [this]
  constructor
  · rintro ((hFm | ⟨he, hF0⟩) | hR)
    · -- `F_m` is the last vertex `numN n - 1`
      have hN_pos : 0 < numN n := by
        by_cases he : Even n
        · simp [numN, he]
        · rw [numN_odd he]; omega
      refine Set.mem_iUnion.mpr ⟨⟨numN n - 1, by omega⟩, htU, ?_, ?_⟩
      · intro i hi
        unfold exactZeros at hi
        by_cases he : Even n
        · have hN : numN n = n / 2 + 1 := by simp [numN, he]
          dsimp only at hi; simp only [he, ↓reduceIte, hN] at hi
          have hnot : ¬ (n / 2 + 1 - 1 < n / 2) := by omega
          simp only [hnot, ↓reduceDIte] at hi
          exact absurd hi (Finset.notMem_empty _)
        · have hN : numN n = n / 2 := numN_odd he
          dsimp only at hi; simp only [he, ↓reduceIte, hN] at hi
          have hnot : ¬ (n / 2 - 1 + 1 < n / 2) := by omega
          simp only [hnot, ↓reduceDIte] at hi
          exact absurd hi (Finset.notMem_empty _)
      · intro i hi
        unfold exactOnes at hi
        by_cases he : Even n
        · have hN : numN n = n / 2 + 1 := by simp [numN, he]
          dsimp only at hi; simp only [he, ↓reduceIte, hN] at hi
          have hcond : 1 ≤ n / 2 + 1 - 1 ∧ n / 2 + 1 - 1 - 1 < n / 2 := by omega
          rw [dite_eq_left_of_eq_true (eq_true hcond), Finset.mem_singleton] at hi
          have heq : i = ⟨n / 2 - 1, by omega⟩ := Fin.ext (by have hv := congrArg Fin.val hi; dsimp at hv ⊢; omega)
          rw [heq]; exact hFm_iff.mp hFm
        · have hN : numN n = n / 2 := numN_odd he
          dsimp only at hi; simp only [he, ↓reduceIte, hN] at hi
          have hcond : n / 2 - 1 < n / 2 := by omega
          simp only [hcond, ↓reduceDIte, Finset.mem_singleton] at hi
          rw [hi]; exact hFm_iff.mp hFm
    · -- `F_0` (`Even n`) is vertex `0`
      have hN : numN n = n / 2 + 1 := by simp [numN, he]
      refine Set.mem_iUnion.mpr ⟨⟨0, by omega⟩, htU, ?_, ?_⟩
      · intro i hi; unfold exactZeros at hi; simp [he, hm] at hi; rw [hi]; exact (hF0_iff he).mp hF0
      · intro i hi; unfold exactOnes at hi; simp [he] at hi
    · -- `R_k` (`1 ≤ k < n / 2`)
      simp only [Set.mem_iUnion] at hR
      obtain ⟨k, hkmem, hRk⟩ := hR
      have hk1 : 1 ≤ k := (Finset.mem_Ico.mp hkmem).1
      have hk2 : k < n / 2 := (Finset.mem_Ico.mp hkmem).2
      have hpair := (hR_iff k hk1 hk2).mp hRk
      by_cases he : Even n
      · have hN : numN n = n / 2 + 1 := by simp [numN, he]
        refine Set.mem_iUnion.mpr ⟨⟨k, by omega⟩, htU, ?_, ?_⟩
        · intro i hi; unfold exactZeros at hi; simp [he, hk2] at hi; rw [hi]; exact hpair.2
        · intro i hi; unfold exactOnes at hi; simp [he, hk1, show k - 1 < n / 2 by omega] at hi
          rw [hi]; exact hpair.1
      · have hN : numN n = n / 2 := numN_odd he
        refine Set.mem_iUnion.mpr ⟨⟨k - 1, by omega⟩, htU, ?_, ?_⟩
        · intro i hi; unfold exactZeros at hi
          simp [he, show k - 1 + 1 < n / 2 by omega] at hi
          have heq : i = ⟨k, hk2⟩ := Fin.ext (by rw [hi]; dsimp; omega)
          rw [heq]; exact hpair.2
        · intro i hi; unfold exactOnes at hi
          simp [he, show k - 1 < n / 2 by omega] at hi
          rw [hi]; exact hpair.1
  · intro htmem
    obtain ⟨v, _, hZ, hO⟩ := Set.mem_iUnion.mp htmem
    by_cases he : Even n
    · have hN : numN n = n / 2 + 1 := by simp [numN, he]
      by_cases hv0 : v.1 = 0
      · left; right; refine ⟨he, (hF0_iff he).mpr ?_⟩
        have hi : (⟨0, hm⟩ : Fin (n / 2)) ∈ exactZeros n v := by
          unfold exactZeros; simp [he, hv0, hm]
        exact hZ _ hi
      · by_cases hvm : v.1 = n / 2
        · left; left; refine hFm_iff.mpr ?_
          have hi : (⟨n / 2 - 1, by omega⟩ : Fin (n / 2)) ∈ exactOnes n v := by
            unfold exactOnes
            have hcond : 1 ≤ v.1 ∧ v.1 - 1 < n / 2 := by omega
            simp only [he, ↓reduceIte]
            rw [dite_eq_left_of_eq_true (eq_true hcond), Finset.mem_singleton]
            exact Fin.ext (by dsimp; omega)
          exact hO _ hi
        · right; refine Set.mem_iUnion.mpr ⟨v.1, Set.mem_iUnion.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, ?_⟩⟩
          refine (hR_iff v.1 (by omega) (by omega)).mpr ⟨?_, ?_⟩
          · have hi : (⟨v.1 - 1, by omega⟩ : Fin (n / 2)) ∈ exactOnes n v := by
              unfold exactOnes; simp [he, show 1 ≤ v.1 by omega, show v.1 - 1 < n / 2 by omega]
            exact hO _ hi
          · have hi : (⟨v.1, by omega⟩ : Fin (n / 2)) ∈ exactZeros n v := by
              unfold exactZeros; simp [he, show v.1 < n / 2 by omega]
            exact hZ _ hi
    · have hN : numN n = n / 2 := numN_odd he
      by_cases hvm : v.1 + 1 = n / 2
      · left; left; refine hFm_iff.mpr ?_
        have hi : (⟨n / 2 - 1, by omega⟩ : Fin (n / 2)) ∈ exactOnes n v := by
          unfold exactOnes; simp [he, show v.1 < n / 2 by omega]; omega
        exact hO _ hi
      · right; refine Set.mem_iUnion.mpr ⟨v.1 + 1, Set.mem_iUnion.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, ?_⟩⟩
        refine (hR_iff (v.1 + 1) (by omega) (by omega)).mpr ⟨?_, ?_⟩
        · have hi : (⟨v.1, by omega⟩ : Fin (n / 2)) ∈ exactOnes n v := by
            unfold exactOnes; simp [he, show v.1 < n / 2 by omega]
          have h1 := hO _ hi
          have heq : (⟨v.1 + 1 - 1, by omega⟩ : Fin (n / 2)) = ⟨v.1, by omega⟩ := rfl
          rwa [heq]
        · have hi : (⟨v.1 + 1, by omega⟩ : Fin (n / 2)) ∈ exactZeros n v := by
            unfold exactZeros; simp [he, show v.1 + 1 < n / 2 by omega]
          exact hZ _ hi

/-- **Theorem II.3(a) (Cubical Core)**: `exactSubcomplex n ≃ₕ indPath (numN n)` for all `n ≥ 2`. -/
theorem exactSubcomplex_homotopyEquiv_indPath (n : ℕ) (hn : 2 ≤ n) :
    Nonempty (ContinuousMap.HomotopyEquiv (exactSubcomplex n) (indPath (numN n))) := by
  have hsub : cubicalUnion (n / 2) (exactZeros n) (exactOnes n) ⊆ unitCube (n / 2) := by
    rintro t ht; obtain ⟨v, hv⟩ := Set.mem_iUnion.mp ht; exact hv.1
  let h1 := (cubeBSubsetHomeo n hn (exactSubcomplex n) (exactSubcomplex_subset_cubeB n)
    (cubicalUnion (n / 2) (exactZeros n) (exactOnes n)) hsub (exactSubcomplex_img_iff n hn)).toHomotopyEquiv
  let h2 := cubicalNerveEquiv (exactZeros n) (exactOnes n) (exact_disj n)
  let h3 := (realizationIsoHomeo (exact_conflictGraph_iso n hn)).toHomotopyEquiv
  exact ⟨(h1.trans h2).trans h3⟩

/-- Transport wrapper for Theorem II.3(a): given any `S ≃ₕ exactSubcomplex n`, yields the full
statement of `thm_II_3_a` and `thm_II_3_a_connected`! -/
theorem exactPunct_classification_of_equiv {α : Type*} [TopologicalSpace α]
    (n : ℕ) (hn : 2 ≤ n) (S : Set α)
    (heq : Nonempty (ContinuousMap.HomotopyEquiv S (exactSubcomplex n))) :
    (Nonempty (ContinuousMap.HomotopyEquiv S (indPath (numN n))) ∧
      (numN n % 3 = 1 → Nonempty (ContinuousMap.HomotopyEquiv S Unit)) ∧
      (numN n % 3 ≠ 1 →
        Nonempty (ContinuousMap.HomotopyEquiv S (sphereS ((numN n + 1) / 3 - 1))))) ∧
    (((n = 3 ∨ n = 6 ∨ 8 ≤ n) → IsPathConnected S) ∧
      (¬ IsConnected S ↔ n ∈ ({2, 4, 5, 7} : Finset ℕ)) ∧
      (n ∈ ({2, 4, 5, 7} : Finset ℕ) →
        Nonempty (ContinuousMap.HomotopyEquiv S (sphereS 0)) ∧
        numComponents S = 2 ∧
        ∀ c ∈ S, ContractibleSpace (connectedComponentIn S c))) := by
  obtain ⟨e0⟩ := heq
  obtain ⟨e1⟩ := exactSubcomplex_homotopyEquiv_indPath n hn
  have hInd : Nonempty (ContinuousMap.HomotopyEquiv S (indPath (numN n))) := ⟨e0.trans e1⟩
  have hdef := def_indPath_homotopy_type (numN n)
  have hN_pos : 1 ≤ numN n := by
    by_cases he : Even n
    · simp [numN, he]
    · rw [numN_odd he]; omega
  have hUnit : numN n % 3 = 1 → Nonempty (ContinuousMap.HomotopyEquiv S Unit) := fun hmod => by
    obtain ⟨eU⟩ := hdef.2.1 hmod
    exact ⟨(e0.trans e1).trans eU⟩
  have hSph : numN n % 3 ≠ 1 →
      Nonempty (ContinuousMap.HomotopyEquiv S (sphereS ((numN n + 1) / 3 - 1))) := fun hmod => by
    have h2 : 2 ≤ numN n := by omega
    obtain ⟨eS⟩ := hdef.2.2 (by omega) h2
    exact ⟨(e0.trans e1).trans eS⟩
  have hN_small : numN n ∈ ({2, 3} : Finset ℕ) ↔ n ∈ ({2, 4, 5, 7} : Finset ℕ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, numN]
    by_cases he : Even n
    · obtain ⟨m, rfl⟩ := he; simp only [Even.add_self, ↓reduceIte]; omega
    · have hodd : n % 2 = 1 := Nat.odd_iff.mp (Nat.not_even_iff_odd.mp he)
      simp only [he, ↓reduceIte]; omega
  have hbad : n ∈ ({2, 4, 5, 7} : Finset ℕ) →
      Nonempty (ContinuousMap.HomotopyEquiv S (sphereS 0)) ∧
      numComponents S = 2 ∧
      ∀ c ∈ S, ContractibleSpace (connectedComponentIn S c) := by
    intro hmem
    have hN23 : numN n = 2 ∨ numN n = 3 := by simpa using hN_small.mpr hmem
    have hdim0 : (numN n + 1) / 3 - 1 = 0 := by omega
    obtain ⟨eS0⟩ := hSph (by omega)
    rw [hdim0] at eS0
    have eFin2 : ContinuousMap.HomotopyEquiv S (Fin 2) := eS0.trans (sphereSZeroHomeoFin2.toHomotopyEquiv)
    have hcomp := homotopyEquiv_fin_components eFin2
    exact ⟨⟨eS0⟩, hcomp.1, hcomp.2⟩
  have hgood : (n = 3 ∨ n = 6 ∨ 8 ≤ n) → IsPathConnected S := by
    intro h
    by_cases hmod : numN n % 3 = 1
    · obtain ⟨eU⟩ := hUnit hmod
      exact homotopyEquiv_isPathConnected_of_type eU
    · have hN4 : 5 ≤ numN n := by
        unfold numN at hmod ⊢
        by_cases he : Even n
        · obtain ⟨m, rfl⟩ := he; simp only [Even.add_self, ↓reduceIte] at hmod ⊢; omega
        · have hodd : n % 2 = 1 := Nat.odd_iff.mp (Nat.not_even_iff_odd.mp he)
          simp only [he, ↓reduceIte] at hmod ⊢; omega
      have hd1 : 1 ≤ (numN n + 1) / 3 - 1 := by omega
      obtain ⟨eS⟩ := hSph hmod
      exact homotopyEquiv_isPathConnected_of_set eS (isPathConnected_sphereS _ hd1)
  refine ⟨⟨hInd, hUnit, hSph⟩, hgood, ?_, hbad⟩
  constructor
  · intro hnc
    by_contra hnot
    have hg : n = 3 ∨ n = 6 ∨ 8 ≤ n := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot; omega
    exact hnc (hgood hg).isConnected
  · intro hmem
    obtain ⟨⟨eS0⟩, _, _⟩ := hbad hmem
    exact not_isConnected_of_homotopyEquiv_fin (by omega)
      (eS0.trans sphereSZeroHomeoFin2.toHomotopyEquiv)

end TheoremII3a

/-! ## 5. Theorem II.3(b): Odd Last Slice `j = n / 2` (`Odd n`) -/

section OddLastSlice

/-- Face zeros for the odd last slice `exactSubcomplex n ∩ {u_0 = cosNode n (n/2)}` (`Odd n`, `n ≥ 5`),
indexed by `Fin (n / 2 - 1)`: faces are `R_2 ∩ {t_0=0}, ..., R_{m-1} ∩ {t_0=0}, F_m ∩ {t_0=0}`. -/
private def oddLastZeros (n : ℕ) (v : Fin (n / 2 - 1)) : Finset (Fin (n / 2)) :=
  if h0 : 0 < n / 2 then
    if h : v.1 + 2 < n / 2 then {⟨0, h0⟩, ⟨v.1 + 2, h⟩} else {⟨0, h0⟩}
  else ∅

private def oddLastOnes (n : ℕ) (v : Fin (n / 2 - 1)) : Finset (Fin (n / 2)) :=
  if h : v.1 + 1 < n / 2 then {⟨v.1 + 1, h⟩} else ∅

private lemma oddLast_disj (n : ℕ) (v : Fin (n / 2 - 1)) :
    Disjoint (oddLastZeros n v) (oddLastOnes n v) := by
  unfold oddLastZeros oddLastOnes
  split_ifs <;> simp_all [Fin.ext_iff]

private def oddLast_conflictGraph_iso (n : ℕ) (hn : 4 ≤ n) :
    conflictGraph (oddLastZeros n) (oddLastOnes n) (oddLast_disj n) ≃g
      SimpleGraph.pathGraph (n / 2 - 1) := {
  toEquiv := Equiv.refl _
  map_rel_iff' := by
    intro v w
    simp only [Equiv.refl_apply, conflictGraph, SimpleGraph.pathGraph_adj]
    unfold oddLastZeros oddLastOnes
    have h0 : 0 < n / 2 := by omega
    have hv1 : v.1 + 1 < n / 2 := by have := v.isLt; omega
    have hw1 : w.1 + 1 < n / 2 := by have := w.isLt; omega
    simp only [h0, hv1, hw1, ↓reduceDIte]
    split_ifs <;> (simp_all [Fin.ext_iff]; try omega)
}

/-- **Theorem II.3(b), odd last slice (Cubical Core)**:
for odd `n ≥ 3`, `exactSubcomplex n ∩ {u_0 = cosNode n (n / 2)} ≃ₕ indPath (n / 2 - 1)`. -/
theorem odd_last_slice_homotopyEquiv (n : ℕ) (hn : 2 ≤ n) (hodd : Odd n) :
    Nonempty (ContinuousMap.HomotopyEquiv
      (exactSubcomplex n ∩ {u | ∃ i : Fin (n / 2), i.1 = 0 ∧ u i = cosNode n (n / 2)} : Set _)
      (indPath (n / 2 - 1))) := by
  have hnot_even : ¬ Even n := Nat.not_even_iff_odd.mpr hodd
  by_cases hn3 : n = 3
  · subst hn3
    -- Both sides are empty!
    have hL_empty : (exactSubcomplex 3 ∩ {u | ∃ i : Fin (3 / 2), i.1 = 0 ∧ u i = cosNode 3 (3 / 2)}) = ∅ := by
      ext u
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
      rintro ((hFm | ⟨he, _⟩) | hR) ⟨i, hi, hui⟩
      · obtain ⟨_, j, hj, huj⟩ := hFm
        have hij : i = j := Fin.ext (by omega)
        rw [hij, huj] at hui
        have hlt : cosNode 3 1 < cosNode 3 0 := cosNode_strictAnti (by omega) (by omega) (by omega)
        rw [cosNode_zero] at hlt
        linarith
      · exact hnot_even he
      · simp at hR
    have hR_empty : indPath (3 / 2 - 1) = ∅ := PartII.indPath_zero_eq_empty
    rw [hL_empty, hR_empty]
    exact ⟨{
      toFun := ⟨fun x => False.elim x.2, continuous_of_discreteTopology⟩
      invFun := ⟨fun x => False.elim x.2, continuous_of_discreteTopology⟩
      left_inv := ⟨{
        toFun := fun p => False.elim p.2.2
        continuous_toFun := continuous_of_discreteTopology
        map_zero_left := fun x => False.elim x.2
        map_one_left := fun x => False.elim x.2
      }⟩
      right_inv := ⟨{
        toFun := fun p => False.elim p.2.2
        continuous_toFun := continuous_of_discreteTopology
        map_zero_left := fun x => False.elim x.2
        map_one_left := fun x => False.elim x.2
      }⟩
    }⟩
  · have hn4 : 4 ≤ n := by obtain ⟨k, rfl⟩ := hodd; omega
    have hm : 2 ≤ n / 2 := by omega
    have hS_sub : (exactSubcomplex n ∩ {u | ∃ i : Fin (n / 2), i.1 = 0 ∧ u i = cosNode n (n / 2)}) ⊆ cubeB n :=
      Set.inter_subset_left.trans (exactSubcomplex_subset_cubeB n)
    have hT_sub : cubicalUnion (n / 2) (oddLastZeros n) (oddLastOnes n) ⊆ unitCube (n / 2) := by
      rintro t ht; obtain ⟨v, hv⟩ := Set.mem_iUnion.mp ht; exact hv.1
    have himg : ∀ u : cubeB n,
        u.1 ∈ (exactSubcomplex n ∩ {u | ∃ i : Fin (n / 2), i.1 = 0 ∧ u i = cosNode n (n / 2)}) ↔
        (cubeBHomeoUnitCube n hn u).1 ∈ cubicalUnion (n / 2) (oddLastZeros n) (oddLastOnes n) := by
      intro u
      set t := (cubeBHomeoUnitCube n hn u).1
      have ht0_iff : (∃ i : Fin (n / 2), i.1 = 0 ∧ u.1 i = cosNode n (n / 2)) ↔ t ⟨0, by omega⟩ = 0 := by
        rw [cubeBHomeoUnitCube_eq_zero_iff hn u]; simp only [Nat.sub_zero]
        exact ⟨fun ⟨i, hi, hui⟩ => by rwa [show (⟨0, by omega⟩ : Fin (n / 2)) = i from Fin.ext hi.symm],
          fun h => ⟨⟨0, by omega⟩, rfl, h⟩⟩
      rw [Set.mem_inter_iff, exactSubcomplex_img_iff n hn u]
      simp only [Set.mem_ofPred_eq, ht0_iff]
      have hN : numN n = n / 2 := numN_odd hnot_even
      constructor
      · rintro ⟨htE, ht0⟩
        obtain ⟨v, htU, hZ, hO⟩ := Set.mem_iUnion.mp htE
        have hv0 : v.1 ≠ 0 := by
          intro hv0
          have hi : (⟨0, by omega⟩ : Fin (n / 2)) ∈ exactOnes n v := by
            unfold exactOnes; simp [hnot_even, hv0, show 0 < n / 2 by omega]
          have h1 := hO _ hi
          linarith
        refine Set.mem_iUnion.mpr ⟨⟨v.1 - 1, by omega⟩, htU, ?_, ?_⟩
        · intro i hi
          unfold oddLastZeros at hi
          simp only [show 0 < n / 2 by omega, ↓reduceDIte] at hi
          split_ifs at hi with h2
          · rcases Finset.mem_insert.mp hi with rfl | hmem
            · exact ht0
            · rw [Finset.mem_singleton] at hmem
              have hiE : i ∈ exactZeros n v := by
                unfold exactZeros; simp [hnot_even, show v.1 + 1 < n / 2 by omega]
                rw [hmem]; apply Fin.ext; dsimp; omega
              exact hZ _ hiE
          · rw [Finset.mem_singleton] at hi; rw [hi]; exact ht0
        · intro i hi
          unfold oddLastOnes at hi
          simp only [show v.1 - 1 + 1 < n / 2 by omega, ↓reduceDIte, Finset.mem_singleton] at hi
          have hiE : i ∈ exactOnes n v := by
            unfold exactOnes; simp [hnot_even, show v.1 < n / 2 by omega]
            rw [hi]; apply Fin.ext; dsimp; omega
          exact hO _ hiE
      · intro htO
        obtain ⟨v, htU, hZ, hO⟩ := Set.mem_iUnion.mp htO
        have ht0 : t ⟨0, by omega⟩ = 0 := by
          apply hZ; unfold oddLastZeros; simp [show 0 < n / 2 by omega]; split_ifs <;> simp
        refine ⟨Set.mem_iUnion.mpr ⟨⟨v.1 + 1, by omega⟩, htU, ?_, ?_⟩, ht0⟩
        · intro i hi
          unfold exactZeros at hi; simp only [hnot_even, ↓reduceIte] at hi
          split_ifs at hi with h2
          · rw [Finset.mem_singleton] at hi
            apply hZ; unfold oddLastZeros; simp [show 0 < n / 2 by omega, show v.1 + 2 < n / 2 by omega]
            right; exact hi
          · exact absurd hi (Finset.notMem_empty _)
        · intro i hi
          unfold exactOnes at hi; simp only [hnot_even, ↓reduceIte] at hi
          split_ifs at hi with h2
          · rw [Finset.mem_singleton] at hi
            apply hO; unfold oddLastOnes; simp [show v.1 + 1 < n / 2 by omega, hi]
          · exact absurd hi (Finset.notMem_empty _)
    let h1 := (cubeBSubsetHomeo n hn _ hS_sub _ hT_sub himg).toHomotopyEquiv
    let h2 := cubicalNerveEquiv (oddLastZeros n) (oddLastOnes n) (oddLast_disj n)
    let h3 := (realizationIsoHomeo (oddLast_conflictGraph_iso n hn4)).toHomotopyEquiv
    exact ⟨(h1.trans h2).trans h3⟩

end OddLastSlice

/-! ## 6. Theorem II.3(b): Middle Slice Decomposition `1 ≤ j < n / 2`, Collar Gluing, and Full Classification -/

section MiddleSlice

/-- Left half `XA` of the middle slice `j` (`1 ≤ j < n / 2`), with `k = n / 2 - j`. -/
@[expose] def middleXA (n j : ℕ) : Set (Fin (n / 2) → ℝ) :=
  exactSubcomplex n ∩ {u | ∃ i : Fin (n / 2), i.1 + j + 1 = n / 2 ∧ u i = cosNode n j}

/-- Right half `XB` of the middle slice `j` (`1 ≤ j < n / 2`), with `k = n / 2 - j`. -/
@[expose] def middleXB (n j : ℕ) : Set (Fin (n / 2) → ℝ) :=
  exactSubcomplex n ∩ {u | ∃ i : Fin (n / 2), i.1 + j = n / 2 ∧ u i = cosNode n j}

lemma middleXA_subset_cubeB (n j : ℕ) : middleXA n j ⊆ cubeB n :=
  Set.inter_subset_left.trans (exactSubcomplex_subset_cubeB n)

lemma middleXB_subset_cubeB (n j : ℕ) : middleXB n j ⊆ cubeB n :=
  Set.inter_subset_left.trans (exactSubcomplex_subset_cubeB n)

lemma isClosed_middleXA (n j : ℕ) : IsClosed (middleXA n j) := by
  have heq : {u : Fin (n / 2) → ℝ | ∃ i : Fin (n / 2), i.1 + j + 1 = n / 2 ∧ u i = cosNode n j} =
      ⋃ i ∈ Finset.univ.filter (fun i : Fin (n / 2) => i.1 + j + 1 = n / 2),
        {u : Fin (n / 2) → ℝ | u i = cosNode n j} := by
    ext u; simp
  rw [middleXA, heq]
  exact (isClosed_exactSubcomplex n).inter (isClosed_biUnion_finset fun i _ =>
    isClosed_eq (continuous_apply i) continuous_const)

lemma isClosed_middleXB (n j : ℕ) : IsClosed (middleXB n j) := by
  have heq : {u : Fin (n / 2) → ℝ | ∃ i : Fin (n / 2), i.1 + j = n / 2 ∧ u i = cosNode n j} =
      ⋃ i ∈ Finset.univ.filter (fun i : Fin (n / 2) => i.1 + j = n / 2),
        {u : Fin (n / 2) → ℝ | u i = cosNode n j} := by
    ext u; simp
  rw [middleXB, heq]
  exact (isClosed_exactSubcomplex n).inter (isClosed_biUnion_finset fun i _ =>
    isClosed_eq (continuous_apply i) continuous_const)

lemma middleXA_union_XB (n j : ℕ) :
    middleXA n j ∪ middleXB n j =
      exactSubcomplex n ∩
        {u | ∃ i : Fin (n / 2), (i.1 + j + 1 = n / 2 ∨ i.1 + j = n / 2) ∧ u i = cosNode n j} := by
  ext u
  simp only [middleXA, middleXB, Set.mem_union, Set.mem_inter_iff, Set.mem_ofPred_eq]
  constructor
  · rintro (⟨hE, i, hi, hu⟩ | ⟨hE, i, hi, hu⟩)
    · exact ⟨hE, i, Or.inl hi, hu⟩
    · exact ⟨hE, i, Or.inr hi, hu⟩
  · rintro ⟨hE, i, hi | hi, hu⟩
    · exact Or.inl ⟨hE, i, hi, hu⟩
    · exact Or.inr ⟨hE, i, hi, hu⟩

lemma middleXA_inter_XB (n j : ℕ) (hj1 : 1 ≤ j) (hj2 : j < n / 2) :
    middleXA n j ∩ middleXB n j = ridgeR n (n / 2 - j) := by
  ext u
  simp only [middleXA, middleXB, ridgeR, Set.mem_inter_iff, Set.mem_ofPred_eq]
  have hsub : n / 2 - (n / 2 - j) = j := by omega
  rw [hsub]
  constructor
  · rintro ⟨⟨hE, i1, hi1, hu1⟩, ⟨_, i2, hi2, hu2⟩⟩
    refine ⟨exactSubcomplex_subset_cubeB n hE, fun i hi => ?_⟩
    rcases hi with h | h
    · have : i = i1 := Fin.ext (by omega)
      rwa [this]
    · have : i = i2 := Fin.ext (by omega)
      rwa [this]
  · rintro ⟨huB, huR⟩
    have hRk : u ∈ ridgeR n (n / 2 - j) := ⟨huB, by simpa [hsub] using huR⟩
    have hE : u ∈ exactSubcomplex n :=
      Or.inr (Set.mem_iUnion.mpr ⟨n / 2 - j, Set.mem_iUnion.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, hRk⟩⟩)
    exact ⟨⟨hE, ⟨n / 2 - j - 1, by omega⟩, show (n / 2 - j - 1) + j + 1 = n / 2 by omega,
        huR ⟨n / 2 - j - 1, by omega⟩ (Or.inl (show (n / 2 - j - 1) + 1 = n / 2 - j by omega))⟩,
      ⟨hE, ⟨n / 2 - j, by omega⟩, show (n / 2 - j) + j = n / 2 by omega,
        huR ⟨n / 2 - j, by omega⟩ (Or.inr rfl)⟩⟩

/-- Face index counts for `XA` and `XB`. -/
private abbrev aA (n j : ℕ) : ℕ := (max 0 (numL n j)).toNat
private abbrev aB (n j : ℕ) : ℕ := (numL n j + 2).toNat

private lemma aA_eq_even {n j : ℕ} (he : Even n) (hj2 : j < n / 2) :
    aA n j = n / 2 - j - 1 := by
  unfold aA numL; simp [he]; omega

private lemma aA_eq_odd {n j : ℕ} (ho : ¬ Even n) (hj2 : j < n / 2) :
    aA n j = n / 2 - j - 2 := by
  unfold aA numL; simp [ho]; omega

private lemma aB_eq_even {n j : ℕ} (he : Even n) (hj2 : j < n / 2) :
    aB n j = n / 2 - j + 1 := by
  unfold aB numL; simp [he]; omega

private lemma aB_eq_odd {n j : ℕ} (ho : ¬ Even n) (hj2 : j < n / 2) :
    aB n j = n / 2 - j := by
  have _ := hj2
  unfold aB numL; simp [ho]

/-- Face zeros & ones for `XA` in `[0, 1]^m` (`1 ≤ j < m`, `k = m - j`), indexed by `Fin (aA n j) ⊕ Fin (j + 1)`.
Every face includes `k - 1 ∈ ones`, and `Sum.inr 0` is `R_k` (`zeros = {k}`, `ones = {k - 1}`)! -/
private def xaZeros (n j : ℕ) (w : Fin (aA n j) ⊕ Fin (j + 1)) : Finset (Fin (n / 2)) :=
  let k := n / 2 - j
  match w with
  | Sum.inl i =>
    if Even n then
      if h : i.1 < n / 2 then {⟨i.1, h⟩} else ∅
    else
      if h : i.1 + 1 < n / 2 then {⟨i.1 + 1, h⟩} else ∅
  | Sum.inr r =>
    if h : k + r.1 < n / 2 then {⟨k + r.1, h⟩} else ∅

private def xaOnes (n j : ℕ) (w : Fin (aA n j) ⊕ Fin (j + 1)) : Finset (Fin (n / 2)) :=
  let k := n / 2 - j
  let base : Finset (Fin (n / 2)) := if h : k - 1 < n / 2 then {⟨k - 1, h⟩} else ∅
  match w with
  | Sum.inl i =>
    if Even n then
      if h : 1 ≤ i.1 ∧ i.1 - 1 < n / 2 then base ∪ {⟨i.1 - 1, h.2⟩} else base
    else
      if h : i.1 < n / 2 then base ∪ {⟨i.1, h⟩} else base
  | Sum.inr r =>
    if h : k + r.1 - 1 < n / 2 then base ∪ {⟨k + r.1 - 1, h⟩} else base

/-- Face zeros & ones for `XB` in `[0, 1]^m` (`1 ≤ j < m`, `k = m - j`), indexed by `Fin (aB n j) ⊕ Fin (j - 1)`.
Every face includes `k ∈ zeros`, and `Sum.inl ⟨aB n j - 1, _⟩` is `R_k` (`zeros = {k}`, `ones = {k - 1}`)! -/
private def xbZeros (n j : ℕ) (w : Fin (aB n j) ⊕ Fin (j - 1)) : Finset (Fin (n / 2)) :=
  let k := n / 2 - j
  let base : Finset (Fin (n / 2)) := if h : k < n / 2 then {⟨k, h⟩} else ∅
  match w with
  | Sum.inl i =>
    if Even n then
      if h : i.1 < n / 2 then base ∪ {⟨i.1, h⟩} else base
    else
      if h : i.1 + 1 < n / 2 then base ∪ {⟨i.1 + 1, h⟩} else base
  | Sum.inr r =>
    if h : k + 2 + r.1 < n / 2 then base ∪ {⟨k + 2 + r.1, h⟩} else base

private def xbOnes (n j : ℕ) (w : Fin (aB n j) ⊕ Fin (j - 1)) : Finset (Fin (n / 2)) :=
  let k := n / 2 - j
  match w with
  | Sum.inl i =>
    if Even n then
      if h : 1 ≤ i.1 ∧ i.1 - 1 < n / 2 then {⟨i.1 - 1, h.2⟩} else ∅
    else
      if h : i.1 < n / 2 then {⟨i.1, h⟩} else ∅
  | Sum.inr r =>
    if h : k + 1 + r.1 < n / 2 then {⟨k + 1 + r.1, h⟩} else ∅

private lemma xa_disj (n j : ℕ) (hj1 : 1 ≤ j) (hj2 : j < n / 2)
    (w : Fin (aA n j) ⊕ Fin (j + 1)) : Disjoint (xaZeros n j w) (xaOnes n j w) := by
  have hk1 : n / 2 - j - 1 < n / 2 := by omega
  unfold xaZeros xaOnes
  rcases w with i | r
  · by_cases he : Even n
    · have hi : i.1 < n / 2 - j - 1 := lt_of_lt_of_eq i.isLt (aA_eq_even he hj2)
      simp only [he, ↓reduceIte, hk1, show i.1 < n / 2 by omega, ↓reduceDIte]
      split_ifs <;> (simp_all [Fin.ext_iff]; try omega)
    · have hi : i.1 < n / 2 - j - 2 := lt_of_lt_of_eq i.isLt (aA_eq_odd he hj2)
      simp only [he, ↓reduceIte, hk1, show i.1 + 1 < n / 2 by omega, show i.1 < n / 2 by omega, ↓reduceDIte]
      simp_all [Fin.ext_iff]; omega
  · have hr := r.isLt
    simp only [hk1, show n / 2 - j + r.1 - 1 < n / 2 by omega, ↓reduceDIte]
    split_ifs <;> (simp_all [Fin.ext_iff]; try omega)

private lemma xb_disj (n j : ℕ) (hj1 : 1 ≤ j) (hj2 : j < n / 2)
    (w : Fin (aB n j) ⊕ Fin (j - 1)) : Disjoint (xbZeros n j w) (xbOnes n j w) := by
  have hk : n / 2 - j < n / 2 := by omega
  unfold xbZeros xbOnes
  rcases w with i | r
  · by_cases he : Even n
    · have hi : i.1 < n / 2 - j + 1 := lt_of_lt_of_eq i.isLt (aB_eq_even he hj2)
      simp only [he, ↓reduceIte, hk, show i.1 < n / 2 by omega, ↓reduceDIte]
      split_ifs <;> (simp_all [Fin.ext_iff]; try omega)
    · have hi : i.1 < n / 2 - j := lt_of_lt_of_eq i.isLt (aB_eq_odd he hj2)
      simp only [he, ↓reduceIte, hk, show i.1 + 1 < n / 2 by omega, show i.1 < n / 2 by omega, ↓reduceDIte]
      simp_all [Fin.ext_iff]; omega
  · have hr := r.isLt
    simp only [hk, show n / 2 - j + 1 + r.1 < n / 2 by omega, ↓reduceDIte]
    split_ifs <;> (simp_all [Fin.ext_iff]; try omega)

private def xa_conflictGraph_iso (n j : ℕ) (hj1 : 1 ≤ j) (hj2 : j < n / 2) :
    conflictGraph (xaZeros n j) (xaOnes n j) (xa_disj n j hj1 hj2) ≃g
      SimpleGraph.sum (SimpleGraph.pathGraph (aA n j)) (SimpleGraph.pathGraph (j + 1)) := {
  toEquiv := Equiv.refl _
  map_rel_iff' := by
    have hk1 : n / 2 - j - 1 < n / 2 := by omega
    intro w₁ w₂
    simp only [Equiv.refl_apply, conflictGraph, SimpleGraph.sum_adj]
    unfold xaZeros xaOnes
    rcases w₁ with i₁ | r₁ <;> rcases w₂ with i₂ | r₂
    · by_cases he : Even n
      · have hi1 : i₁.1 < n / 2 - j - 1 := lt_of_lt_of_eq i₁.isLt (aA_eq_even he hj2)
        have hi2 : i₂.1 < n / 2 - j - 1 := lt_of_lt_of_eq i₂.isLt (aA_eq_even he hj2)
        simp only [he, ↓reduceIte, hk1, show i₁.1 < n / 2 by omega, show i₂.1 < n / 2 by omega,
          ↓reduceDIte, SimpleGraph.pathGraph_adj]
        split_ifs <;> (simp_all [Fin.ext_iff]; try omega)
      · have hi1 : i₁.1 < n / 2 - j - 2 := lt_of_lt_of_eq i₁.isLt (aA_eq_odd he hj2)
        have hi2 : i₂.1 < n / 2 - j - 2 := lt_of_lt_of_eq i₂.isLt (aA_eq_odd he hj2)
        simp only [he, ↓reduceIte, hk1, show i₁.1 + 1 < n / 2 by omega, show i₂.1 + 1 < n / 2 by omega,
          show i₁.1 < n / 2 by omega, show i₂.1 < n / 2 by omega, ↓reduceDIte, SimpleGraph.pathGraph_adj]
        simp_all [Fin.ext_iff]; omega
    · by_cases he : Even n
      · have hi1 : i₁.1 < n / 2 - j - 1 := lt_of_lt_of_eq i₁.isLt (aA_eq_even he hj2)
        have hr2 := r₂.isLt
        simp only [he, ↓reduceIte, hk1, show i₁.1 < n / 2 by omega,
          show n / 2 - j + r₂.1 - 1 < n / 2 by omega, ↓reduceDIte]
        split_ifs <;> (simp_all [Fin.ext_iff]; try omega)
      · have hi1 : i₁.1 < n / 2 - j - 2 := lt_of_lt_of_eq i₁.isLt (aA_eq_odd he hj2)
        have hr2 := r₂.isLt
        simp only [he, ↓reduceIte, hk1, show i₁.1 + 1 < n / 2 by omega, show i₁.1 < n / 2 by omega,
          show n / 2 - j + r₂.1 - 1 < n / 2 by omega, ↓reduceDIte]
        split_ifs <;> (simp_all [Fin.ext_iff]; try omega)
    · by_cases he : Even n
      · have hr1 := r₁.isLt
        have hi2 : i₂.1 < n / 2 - j - 1 := lt_of_lt_of_eq i₂.isLt (aA_eq_even he hj2)
        simp only [he, ↓reduceIte, hk1, show i₂.1 < n / 2 by omega,
          show n / 2 - j + r₁.1 - 1 < n / 2 by omega, ↓reduceDIte]
        split_ifs <;> (simp_all [Fin.ext_iff]; try omega)
      · have hr1 := r₁.isLt
        have hi2 : i₂.1 < n / 2 - j - 2 := lt_of_lt_of_eq i₂.isLt (aA_eq_odd he hj2)
        simp only [he, ↓reduceIte, hk1, show i₂.1 + 1 < n / 2 by omega, show i₂.1 < n / 2 by omega,
          show n / 2 - j + r₁.1 - 1 < n / 2 by omega, ↓reduceDIte]
        split_ifs <;> (simp_all [Fin.ext_iff]; try omega)
    · have hr1 := r₁.isLt; have hr2 := r₂.isLt
      simp only [hk1, show n / 2 - j + r₁.1 - 1 < n / 2 by omega,
        show n / 2 - j + r₂.1 - 1 < n / 2 by omega, ↓reduceDIte, SimpleGraph.pathGraph_adj]
      split_ifs <;> (simp_all [Fin.ext_iff]; try omega)
}

private def xb_conflictGraph_iso (n j : ℕ) (hj1 : 1 ≤ j) (hj2 : j < n / 2) :
    conflictGraph (xbZeros n j) (xbOnes n j) (xb_disj n j hj1 hj2) ≃g
      SimpleGraph.sum (SimpleGraph.pathGraph (aB n j)) (SimpleGraph.pathGraph (j - 1)) := {
  toEquiv := Equiv.refl _
  map_rel_iff' := by
    have hk : n / 2 - j < n / 2 := by omega
    intro w₁ w₂
    simp only [Equiv.refl_apply, conflictGraph, SimpleGraph.sum_adj]
    unfold xbZeros xbOnes
    rcases w₁ with i₁ | r₁ <;> rcases w₂ with i₂ | r₂
    · by_cases he : Even n
      · have hi1 : i₁.1 < n / 2 - j + 1 := lt_of_lt_of_eq i₁.isLt (aB_eq_even he hj2)
        have hi2 : i₂.1 < n / 2 - j + 1 := lt_of_lt_of_eq i₂.isLt (aB_eq_even he hj2)
        simp only [he, ↓reduceIte, hk, show i₁.1 < n / 2 by omega, show i₂.1 < n / 2 by omega,
          ↓reduceDIte, SimpleGraph.pathGraph_adj]
        split_ifs <;> (simp_all [Fin.ext_iff]; try omega)
      · have hi1 : i₁.1 < n / 2 - j := lt_of_lt_of_eq i₁.isLt (aB_eq_odd he hj2)
        have hi2 : i₂.1 < n / 2 - j := lt_of_lt_of_eq i₂.isLt (aB_eq_odd he hj2)
        simp only [he, ↓reduceIte, hk, show i₁.1 + 1 < n / 2 by omega, show i₂.1 + 1 < n / 2 by omega,
          show i₁.1 < n / 2 by omega, show i₂.1 < n / 2 by omega, ↓reduceDIte, SimpleGraph.pathGraph_adj]
        simp_all [Fin.ext_iff]; omega
    · by_cases he : Even n
      · have hi1 : i₁.1 < n / 2 - j + 1 := lt_of_lt_of_eq i₁.isLt (aB_eq_even he hj2)
        have hr2 := r₂.isLt
        simp only [he, ↓reduceIte, hk, show i₁.1 < n / 2 by omega,
          show n / 2 - j + 1 + r₂.1 < n / 2 by omega, ↓reduceDIte]
        split_ifs <;> (simp_all [Fin.ext_iff]; try omega)
      · have hi1 : i₁.1 < n / 2 - j := lt_of_lt_of_eq i₁.isLt (aB_eq_odd he hj2)
        have hr2 := r₂.isLt
        simp only [he, ↓reduceIte, hk, show i₁.1 + 1 < n / 2 by omega, show i₁.1 < n / 2 by omega,
          show n / 2 - j + 1 + r₂.1 < n / 2 by omega, ↓reduceDIte]
        split_ifs <;> (simp_all [Fin.ext_iff]; try omega)
    · by_cases he : Even n
      · have hr1 := r₁.isLt
        have hi2 : i₂.1 < n / 2 - j + 1 := lt_of_lt_of_eq i₂.isLt (aB_eq_even he hj2)
        simp only [he, ↓reduceIte, hk, show i₂.1 < n / 2 by omega,
          show n / 2 - j + 1 + r₁.1 < n / 2 by omega, ↓reduceDIte]
        split_ifs <;> (simp_all [Fin.ext_iff]; try omega)
      · have hr1 := r₁.isLt
        have hi2 : i₂.1 < n / 2 - j := lt_of_lt_of_eq i₂.isLt (aB_eq_odd he hj2)
        simp only [he, ↓reduceIte, hk, show i₂.1 + 1 < n / 2 by omega, show i₂.1 < n / 2 by omega,
          show n / 2 - j + 1 + r₁.1 < n / 2 by omega, ↓reduceDIte]
        split_ifs <;> (simp_all [Fin.ext_iff]; try omega)
    · have hr1 := r₁.isLt; have hr2 := r₂.isLt
      simp only [hk, show n / 2 - j + 1 + r₁.1 < n / 2 by omega,
        show n / 2 - j + 1 + r₂.1 < n / 2 by omega, ↓reduceDIte, SimpleGraph.pathGraph_adj]
      split_ifs <;> (simp_all [Fin.ext_iff]; try omega)
}

private lemma xa_min_base (n j : ℕ) (hj1 : 1 ≤ j) (hj2 : j < n / 2)
    (w : Fin (aA n j) ⊕ Fin (j + 1)) (hne : w ≠ Sum.inr ⟨0, by omega⟩) :
    ¬ (xaZeros n j w ⊆ xaZeros n j (Sum.inr ⟨0, by omega⟩) ∧
      xaOnes n j w ⊆ xaOnes n j (Sum.inr ⟨0, by omega⟩)) := by
  rintro ⟨hZ, hO⟩
  unfold xaZeros at hZ
  unfold xaOnes at hO
  rcases w with i | r
  · by_cases he : Even n
    · have hi : i.1 < n / 2 - j - 1 := lt_of_lt_of_eq i.isLt (aA_eq_even he hj2)
      simp only [he, ↓reduceIte, show i.1 < n / 2 by omega, show n / 2 - j + 0 < n / 2 by omega, ↓reduceDIte] at hZ
      have := hZ (Finset.mem_singleton_self _)
      simp only [Finset.mem_singleton, Fin.ext_iff] at this; omega
    · have hi : i.1 < n / 2 - j - 2 := lt_of_lt_of_eq i.isLt (aA_eq_odd he hj2)
      simp only [he, ↓reduceIte, show i.1 + 1 < n / 2 by omega, show n / 2 - j + 0 < n / 2 by omega, ↓reduceDIte] at hZ
      have := hZ (Finset.mem_singleton_self _)
      simp only [Finset.mem_singleton, Fin.ext_iff] at this; omega
  · have hr0 : r.1 ≠ 0 := fun h => hne (congrArg Sum.inr (Fin.ext h))
    have hr := r.isLt
    simp only [show n / 2 - j - 1 < n / 2 by omega, show n / 2 - j + r.1 - 1 < n / 2 by omega,
      show n / 2 - j + 0 - 1 < n / 2 by omega, ↓reduceDIte] at hO
    have hmem : (⟨n / 2 - j + r.1 - 1, by omega⟩ : Fin (n / 2)) ∈
        ({⟨n / 2 - j - 1, by omega⟩} ∪ {⟨n / 2 - j + 0 - 1, by omega⟩} : Finset (Fin (n / 2))) :=
      hO (Finset.mem_union_right _ (Finset.mem_singleton_self _))
    simp only [Finset.mem_union, Finset.mem_singleton, Fin.ext_iff] at hmem; omega

private lemma aB_pos (n j : ℕ) (hj2 : j < n / 2) : 0 < aB n j := by
  by_cases he : Even n
  · rw [aB_eq_even he hj2]; omega
  · rw [aB_eq_odd he hj2]; omega

private lemma xb_min_base (n j : ℕ) (hj1 : 1 ≤ j) (hj2 : j < n / 2)
    (w : Fin (aB n j) ⊕ Fin (j - 1)) (hne : w ≠ Sum.inl ⟨aB n j - 1, by have := aB_pos n j hj2; omega⟩) :
    ¬ (xbZeros n j w ⊆ xbZeros n j (Sum.inl ⟨aB n j - 1, by have := aB_pos n j hj2; omega⟩) ∧
      xbOnes n j w ⊆ xbOnes n j (Sum.inl ⟨aB n j - 1, by have := aB_pos n j hj2; omega⟩)) := by
  rintro ⟨hZ, hO⟩
  unfold xbZeros at hZ
  unfold xbOnes at hO
  rcases w with i | r
  · by_cases he : Even n
    · have hab : aB n j = n / 2 - j + 1 := aB_eq_even he hj2
      have hi : i.1 < n / 2 - j := by
        have h1 : i.1 < n / 2 - j + 1 := by have := i.isLt; omega
        have h2 : i.1 ≠ n / 2 - j := fun h => hne (congrArg Sum.inl (Fin.ext (by dsimp; omega)))
        omega
      simp only [he, ↓reduceIte, show n / 2 - j < n / 2 by omega, show i.1 < n / 2 by omega,
        show aB n j - 1 < n / 2 by omega, ↓reduceDIte] at hZ
      have hmem := hZ (Finset.mem_union_right _ (Finset.mem_singleton_self _))
      simp only [Finset.mem_union, Finset.mem_singleton, Fin.ext_iff] at hmem; omega
    · have hab : aB n j = n / 2 - j := aB_eq_odd he hj2
      have hi : i.1 + 1 < n / 2 - j := by
        have h1 : i.1 < n / 2 - j := by have := i.isLt; omega
        have h2 : i.1 ≠ n / 2 - j - 1 := fun h => hne (congrArg Sum.inl (Fin.ext (by dsimp; omega)))
        omega
      simp only [he, ↓reduceIte, show n / 2 - j < n / 2 by omega, show i.1 + 1 < n / 2 by omega,
        show aB n j - 1 + 1 < n / 2 by omega, ↓reduceDIte] at hZ
      have hmem := hZ (Finset.mem_union_right _ (Finset.mem_singleton_self _))
      simp only [Finset.mem_union, Finset.mem_singleton, Fin.ext_iff] at hmem; omega
  · have hr := r.isLt
    by_cases he : Even n
    · have hab : aB n j = n / 2 - j + 1 := aB_eq_even he hj2
      have hcond : 1 ≤ aB n j - 1 ∧ aB n j - 1 - 1 < n / 2 := by omega
      simp only [he, ↓reduceIte, show n / 2 - j + 1 + r.1 < n / 2 by omega, ↓reduceDIte] at hO
      rw [dite_eq_left_of_eq_true (eq_true hcond)] at hO
      have hmem := hO (Finset.mem_singleton_self _)
      simp only [Finset.mem_singleton, Fin.ext_iff] at hmem; omega
    · have hab : aB n j = n / 2 - j := aB_eq_odd he hj2
      simp only [he, ↓reduceIte, show n / 2 - j + 1 + r.1 < n / 2 by omega,
        show aB n j - 1 < n / 2 by omega, ↓reduceDIte] at hO
      have hmem := hO (Finset.mem_singleton_self _)
      simp only [Finset.mem_singleton, Fin.ext_iff] at hmem; omega

private lemma middleXA_img_iff (n j : ℕ) (hn : 2 ≤ n) (hj1 : 1 ≤ j) (hj2 : j < n / 2) (u : cubeB n) :
    u.1 ∈ middleXA n j ↔
      (cubeBHomeoUnitCube n hn u).1 ∈ cubicalUnion (n / 2) (xaZeros n j) (xaOnes n j) := by
  set t := (cubeBHomeoUnitCube n hn u).1
  set k := n / 2 - j
  have ht1_iff : (∃ i : Fin (n / 2), i.1 + j + 1 = n / 2 ∧ u.1 i = cosNode n j) ↔
      t ⟨k - 1, by omega⟩ = 1 := by
    rw [cubeBHomeoUnitCube_eq_one_iff hn u]
    have hsub : n / 2 - (k - 1) - 1 = j := by omega
    rw [hsub]
    exact ⟨fun ⟨i, hi, hui⟩ => by rwa [show (⟨k - 1, by omega⟩ : Fin (n / 2)) = i from Fin.ext (by dsimp; omega)],
      fun h => ⟨⟨k - 1, by omega⟩, show (k - 1) + j + 1 = n / 2 by omega, h⟩⟩
  rw [middleXA, Set.mem_inter_iff, exactSubcomplex_img_iff n hn u]
  simp only [Set.mem_ofPred_eq, ht1_iff]
  constructor
  · rintro ⟨htE, htk1⟩
    obtain ⟨v, htU, hZ, hO⟩ := Set.mem_iUnion.mp htE
    by_cases he : Even n
    · have hN : numN n = n / 2 + 1 := by simp [numN, he]
      have hne : v.1 ≠ k - 1 := by
        intro hv
        have hi : (⟨k - 1, by omega⟩ : Fin (n / 2)) ∈ exactZeros n v := by
          unfold exactZeros; simp [he, hv, show k - 1 < n / 2 by omega]
        linarith [hZ _ hi]
      by_cases hlt : v.1 < k - 1
      · have hab : aA n j = k - 1 := aA_eq_even he hj2
        refine Set.mem_iUnion.mpr ⟨Sum.inl ⟨v.1, by omega⟩, htU, ?_, ?_⟩
        · intro i hi; dsimp only [xaZeros] at hi; simp only [he, ↓reduceIte, show v.1 < n / 2 by omega, ↓reduceDIte, Finset.mem_singleton] at hi
          apply hZ; unfold exactZeros; simp [he, show v.1 < n / 2 by omega, hi]
        · intro i hi; dsimp only [xaOnes] at hi
          simp only [he, ↓reduceIte, show n / 2 - j - 1 < n / 2 by omega, ↓reduceDIte] at hi
          split_ifs at hi with h1
          · rcases Finset.mem_union.mp hi with hbase | hnew
            · rw [Finset.mem_singleton] at hbase; rw [hbase]; exact htk1
            · rw [Finset.mem_singleton] at hnew
              apply hO; unfold exactOnes; simp [he, h1.1, h1.2, hnew]
          · rw [Finset.mem_singleton] at hi; rw [hi]; exact htk1
      · have hge : k ≤ v.1 := by omega
        refine Set.mem_iUnion.mpr ⟨Sum.inr ⟨v.1 - k, by have := v.isLt; omega⟩, htU, ?_, ?_⟩
        · intro i hi; dsimp only [xaZeros] at hi
          split_ifs at hi with h1
          · rw [Finset.mem_singleton] at hi
            apply hZ; unfold exactZeros; simp [he, show v.1 < n / 2 by omega]
            rw [hi]; apply Fin.ext; dsimp; omega
          · exact absurd hi (Finset.notMem_empty _)
        · intro i hi; dsimp only [xaOnes] at hi
          simp only [show n / 2 - j - 1 < n / 2 by omega, show n / 2 - j + (v.1 - k) - 1 < n / 2 by omega, ↓reduceDIte] at hi
          rcases Finset.mem_union.mp hi with hbase | hnew
          · rw [Finset.mem_singleton] at hbase; rw [hbase]; exact htk1
          · rw [Finset.mem_singleton] at hnew
            apply hO; unfold exactOnes; simp [he, show 1 ≤ v.1 by omega, show v.1 - 1 < n / 2 by omega]
            exact Fin.ext (by rw [congrArg Fin.val hnew]; dsimp; omega)
    · have hN : numN n = n / 2 := numN_odd he
      have hne : v.1 + 1 ≠ k - 1 := by
        intro hv
        have hi : (⟨k - 1, by omega⟩ : Fin (n / 2)) ∈ exactZeros n v := by
          unfold exactZeros; simp [he, show v.1 + 1 < n / 2 by omega]; omega
        linarith [hZ _ hi]
      by_cases hlt : v.1 + 1 < k - 1
      · have hab : aA n j = k - 2 := aA_eq_odd he hj2
        refine Set.mem_iUnion.mpr ⟨Sum.inl ⟨v.1, by omega⟩, htU, ?_, ?_⟩
        · intro i hi; dsimp only [xaZeros] at hi; simp only [he, ↓reduceIte, show v.1 + 1 < n / 2 by omega, ↓reduceDIte, Finset.mem_singleton] at hi
          apply hZ; unfold exactZeros; simp [he, show v.1 + 1 < n / 2 by omega, hi]
        · intro i hi; dsimp only [xaOnes] at hi
          simp only [he, ↓reduceIte, show n / 2 - j - 1 < n / 2 by omega, show v.1 < n / 2 by omega, ↓reduceDIte] at hi
          rcases Finset.mem_union.mp hi with hbase | hnew
          · rw [Finset.mem_singleton] at hbase; rw [hbase]; exact htk1
          · rw [Finset.mem_singleton] at hnew
            apply hO; unfold exactOnes; simp [he, show v.1 < n / 2 by omega, hnew]
      · have hge : k - 1 ≤ v.1 := by omega
        refine Set.mem_iUnion.mpr ⟨Sum.inr ⟨v.1 - (k - 1), by have := v.isLt; omega⟩, htU, ?_, ?_⟩
        · intro i hi; dsimp only [xaZeros] at hi
          split_ifs at hi with h1
          · rw [Finset.mem_singleton] at hi
            apply hZ; unfold exactZeros; simp [he, show v.1 + 1 < n / 2 by omega]
            rw [hi]; apply Fin.ext; dsimp; omega
          · exact absurd hi (Finset.notMem_empty _)
        · intro i hi; dsimp only [xaOnes] at hi
          simp only [show n / 2 - j - 1 < n / 2 by omega, show n / 2 - j + (v.1 - (k - 1)) - 1 < n / 2 by omega, ↓reduceDIte] at hi
          rcases Finset.mem_union.mp hi with hbase | hnew
          · rw [Finset.mem_singleton] at hbase; rw [hbase]; exact htk1
          · rw [Finset.mem_singleton] at hnew
            apply hO; unfold exactOnes; simp [he, show v.1 < n / 2 by omega]
            rw [hnew]; apply Fin.ext; dsimp; omega
  · intro htA
    obtain ⟨w, htU, hZ, hO⟩ := Set.mem_iUnion.mp htA
    have htk1 : t ⟨k - 1, by omega⟩ = 1 := by
      apply hO; dsimp only [xaOnes]; rcases w with i | r
      · by_cases he : Even n <;> simp only [he, ↓reduceIte, show n / 2 - j - 1 < n / 2 by omega, ↓reduceDIte] <;> split_ifs <;> simp [k]
      · simp only [show n / 2 - j - 1 < n / 2 by omega, ↓reduceDIte]; split_ifs <;> simp [k]
    refine ⟨?_, htk1⟩
    rcases w with i | r
    · by_cases he : Even n
      · have hN : numN n = n / 2 + 1 := by simp [numN, he]
        have hi : i.1 < k - 1 := lt_of_lt_of_eq i.isLt (aA_eq_even he hj2)
        refine Set.mem_iUnion.mpr ⟨⟨i.1, by omega⟩, htU, ?_, ?_⟩
        · intro l hl; unfold exactZeros at hl; simp [he, show i.1 < n / 2 by omega] at hl
          apply hZ; dsimp only [xaZeros]; simp [he, show i.1 < n / 2 by omega, hl]
        · intro l hl; unfold exactOnes at hl; simp only [he, ↓reduceIte] at hl
          split_ifs at hl with h1
          · rw [Finset.mem_singleton] at hl
            apply hO; dsimp only [xaOnes]
            simp [he, show n / 2 - j - 1 < n / 2 by omega, h1.1, h1.2, hl]
          · exact absurd hl (Finset.notMem_empty _)
      · have hN : numN n = n / 2 := numN_odd he
        have hi : i.1 < k - 2 := lt_of_lt_of_eq i.isLt (aA_eq_odd he hj2)
        refine Set.mem_iUnion.mpr ⟨⟨i.1, by omega⟩, htU, ?_, ?_⟩
        · intro l hl; unfold exactZeros at hl; simp [he, show i.1 + 1 < n / 2 by omega] at hl
          apply hZ; dsimp only [xaZeros]; simp [he, show i.1 + 1 < n / 2 by omega, hl]
        · intro l hl; unfold exactOnes at hl; simp [he, show i.1 < n / 2 by omega] at hl
          apply hO; dsimp only [xaOnes]; simp [he, show n / 2 - j - 1 < n / 2 by omega, show i.1 < n / 2 by omega, hl]
    · have hr := r.isLt
      by_cases he : Even n
      · have hN : numN n = n / 2 + 1 := by simp [numN, he]
        refine Set.mem_iUnion.mpr ⟨⟨k + r.1, by omega⟩, htU, ?_, ?_⟩
        · intro l hl; unfold exactZeros at hl; simp only [he, ↓reduceIte] at hl
          split_ifs at hl with h1
          · rw [Finset.mem_singleton] at hl
            apply hZ; dsimp only [xaZeros]
            have h1' : n / 2 - j + r.1 < n / 2 := h1
            simp only [h1', ↓reduceDIte, Finset.mem_singleton]
            exact hl
          · exact absurd hl (Finset.notMem_empty _)
        · intro l hl; unfold exactOnes at hl
          have hcond : 1 ≤ k + r.1 ∧ k + r.1 - 1 < n / 2 := by omega
          simp only [he, ↓reduceIte] at hl
          rw [dite_eq_left_of_eq_true (eq_true hcond), Finset.mem_singleton] at hl
          apply hO; dsimp only [xaOnes]
          simp only [show n / 2 - j - 1 < n / 2 by omega, show n / 2 - j + r.1 - 1 < n / 2 by omega,
            ↓reduceDIte, Finset.mem_union, Finset.mem_singleton]
          right; exact hl
      · have hN : numN n = n / 2 := numN_odd he
        refine Set.mem_iUnion.mpr ⟨⟨k - 1 + r.1, by omega⟩, htU, ?_, ?_⟩
        · intro l hl; unfold exactZeros at hl; simp only [he, ↓reduceIte] at hl
          split_ifs at hl with h1
          · rw [Finset.mem_singleton] at hl
            apply hZ; dsimp only [xaZeros]
            simp only [show n / 2 - j + r.1 < n / 2 by omega, ↓reduceDIte, Finset.mem_singleton]
            exact Fin.ext (by rw [congrArg Fin.val hl]; dsimp; omega)
          · exact absurd hl (Finset.notMem_empty _)
        · intro l hl; unfold exactOnes at hl; simp only [he, ↓reduceIte, show k - 1 + r.1 < n / 2 by omega, ↓reduceDIte, Finset.mem_singleton] at hl
          apply hO; dsimp only [xaOnes]
          simp only [show n / 2 - j - 1 < n / 2 by omega, show n / 2 - j + r.1 - 1 < n / 2 by omega,
            ↓reduceDIte, Finset.mem_union, Finset.mem_singleton]
          right; exact Fin.ext (by rw [congrArg Fin.val hl]; dsimp; omega)

private lemma middleXB_img_iff (n j : ℕ) (hn : 2 ≤ n) (hj1 : 1 ≤ j) (hj2 : j < n / 2) (u : cubeB n) :
    u.1 ∈ middleXB n j ↔
      (cubeBHomeoUnitCube n hn u).1 ∈ cubicalUnion (n / 2) (xbZeros n j) (xbOnes n j) := by
  set t := (cubeBHomeoUnitCube n hn u).1
  set k := n / 2 - j
  have htk0_iff : (∃ i : Fin (n / 2), i.1 + j = n / 2 ∧ u.1 i = cosNode n j) ↔
      t ⟨k, by omega⟩ = 0 := by
    rw [cubeBHomeoUnitCube_eq_zero_iff hn u]
    have hsub : n / 2 - k = j := by omega
    rw [hsub]
    exact ⟨fun ⟨i, hi, hui⟩ => by rwa [show (⟨k, by omega⟩ : Fin (n / 2)) = i from Fin.ext (by dsimp; omega)],
      fun h => ⟨⟨k, by omega⟩, show k + j = n / 2 by omega, h⟩⟩
  rw [middleXB, Set.mem_inter_iff, exactSubcomplex_img_iff n hn u]
  simp only [Set.mem_ofPred_eq, htk0_iff]
  constructor
  · rintro ⟨htE, htk0⟩
    obtain ⟨v, htU, hZ, hO⟩ := Set.mem_iUnion.mp htE
    by_cases he : Even n
    · have hN : numN n = n / 2 + 1 := by simp [numN, he]
      have hne : v.1 ≠ k + 1 := by
        intro hv
        have hi : (⟨k, by omega⟩ : Fin (n / 2)) ∈ exactOnes n v := by
          unfold exactOnes; simp [he, show 1 ≤ v.1 by omega, show v.1 - 1 < n / 2 by omega]; omega
        linarith [hO _ hi]
      by_cases hle : v.1 ≤ k
      · have hab : aB n j = k + 1 := aB_eq_even he hj2
        refine Set.mem_iUnion.mpr ⟨Sum.inl ⟨v.1, by omega⟩, htU, ?_, ?_⟩
        · intro i hi; dsimp only [xbZeros] at hi
          simp only [he, ↓reduceIte, show n / 2 - j < n / 2 by omega, show v.1 < n / 2 by omega, ↓reduceDIte] at hi
          rcases Finset.mem_union.mp hi with hbase | hnew
          · rw [Finset.mem_singleton] at hbase; rw [hbase]; exact htk0
          · rw [Finset.mem_singleton] at hnew
            apply hZ; unfold exactZeros; simp [he, show v.1 < n / 2 by omega, hnew]
        · intro i hi; dsimp only [xbOnes] at hi; simp only [he, ↓reduceIte] at hi
          split_ifs at hi with h1
          · rw [Finset.mem_singleton] at hi
            apply hO; unfold exactOnes; simp [he, h1.1, h1.2, hi]
          · exact absurd hi (Finset.notMem_empty _)
      · have hge : k + 2 ≤ v.1 := by omega
        refine Set.mem_iUnion.mpr ⟨Sum.inr ⟨v.1 - (k + 2), by have := v.isLt; omega⟩, htU, ?_, ?_⟩
        · intro i hi; dsimp only [xbZeros] at hi
          simp only [show n / 2 - j < n / 2 by omega, ↓reduceDIte] at hi
          split_ifs at hi with h1
          · rcases Finset.mem_union.mp hi with hbase | hnew
            · rw [Finset.mem_singleton] at hbase; rw [hbase]; exact htk0
            · rw [Finset.mem_singleton] at hnew
              apply hZ; unfold exactZeros; simp [he, show v.1 < n / 2 by omega]
              rw [hnew]; apply Fin.ext; dsimp; omega
          · rw [Finset.mem_singleton] at hi; rw [hi]; exact htk0
        · intro i hi; dsimp only [xbOnes] at hi
          simp only [show n / 2 - j + 1 + (v.1 - (k + 2)) < n / 2 by omega, ↓reduceDIte, Finset.mem_singleton] at hi
          apply hO; unfold exactOnes; simp [he, show 1 ≤ v.1 by omega, show v.1 - 1 < n / 2 by omega]
          rw [hi]; apply Fin.ext; dsimp; omega
    · have hN : numN n = n / 2 := numN_odd he
      have hne : v.1 ≠ k := by
        intro hv
        have hi : (⟨k, by omega⟩ : Fin (n / 2)) ∈ exactOnes n v := by
          unfold exactOnes; simp [he, hv, show k < n / 2 by omega]
        linarith [hO _ hi]
      by_cases hlt : v.1 < k
      · have hab : aB n j = k := aB_eq_odd he hj2
        refine Set.mem_iUnion.mpr ⟨Sum.inl ⟨v.1, by omega⟩, htU, ?_, ?_⟩
        · intro i hi; dsimp only [xbZeros] at hi
          simp only [he, ↓reduceIte, show n / 2 - j < n / 2 by omega, show v.1 + 1 < n / 2 by omega, ↓reduceDIte] at hi
          rcases Finset.mem_union.mp hi with hbase | hnew
          · rw [Finset.mem_singleton] at hbase; rw [hbase]; exact htk0
          · rw [Finset.mem_singleton] at hnew
            apply hZ; unfold exactZeros; simp [he, show v.1 + 1 < n / 2 by omega, hnew]
        · intro i hi; dsimp only [xbOnes] at hi; simp only [he, ↓reduceIte, show v.1 < n / 2 by omega, ↓reduceDIte, Finset.mem_singleton] at hi
          apply hO; unfold exactOnes; simp [he, show v.1 < n / 2 by omega, hi]
      · have hge : k + 1 ≤ v.1 := by omega
        refine Set.mem_iUnion.mpr ⟨Sum.inr ⟨v.1 - (k + 1), by have := v.isLt; omega⟩, htU, ?_, ?_⟩
        · intro i hi; dsimp only [xbZeros] at hi
          simp only [show n / 2 - j < n / 2 by omega, ↓reduceDIte] at hi
          split_ifs at hi with h1
          · rcases Finset.mem_union.mp hi with hbase | hnew
            · rw [Finset.mem_singleton] at hbase; rw [hbase]; exact htk0
            · rw [Finset.mem_singleton] at hnew
              apply hZ; unfold exactZeros; simp [he, show v.1 + 1 < n / 2 by omega]
              rw [hnew]; apply Fin.ext; dsimp; omega
          · rw [Finset.mem_singleton] at hi; rw [hi]; exact htk0
        · intro i hi; dsimp only [xbOnes] at hi
          simp only [show n / 2 - j + 1 + (v.1 - (k + 1)) < n / 2 by omega, ↓reduceDIte, Finset.mem_singleton] at hi
          apply hO; unfold exactOnes; simp [he, show v.1 < n / 2 by omega]
          rw [hi]; apply Fin.ext; dsimp; omega
  · intro htB
    obtain ⟨w, htU, hZ, hO⟩ := Set.mem_iUnion.mp htB
    have htk0 : t ⟨k, by omega⟩ = 0 := by
      apply hZ; dsimp only [xbZeros]; rcases w with i | r
      · by_cases he : Even n <;> simp only [he, ↓reduceIte, show n / 2 - j < n / 2 by omega, ↓reduceDIte] <;> split_ifs <;> simp [k]
      · simp only [show n / 2 - j < n / 2 by omega, ↓reduceDIte]; split_ifs <;> simp [k]
    refine ⟨?_, htk0⟩
    rcases w with i | r
    · by_cases he : Even n
      · have hN : numN n = n / 2 + 1 := by simp [numN, he]
        have hi : i.1 < k + 1 := lt_of_lt_of_eq i.isLt (aB_eq_even he hj2)
        refine Set.mem_iUnion.mpr ⟨⟨i.1, by omega⟩, htU, ?_, ?_⟩
        · intro l hl; unfold exactZeros at hl; simp [he, show i.1 < n / 2 by omega] at hl
          apply hZ; dsimp only [xbZeros]; simp [he, show n / 2 - j < n / 2 by omega, show i.1 < n / 2 by omega, hl]
        · intro l hl; unfold exactOnes at hl; simp only [he, ↓reduceIte] at hl
          split_ifs at hl with h1
          · rw [Finset.mem_singleton] at hl
            apply hO; dsimp only [xbOnes]; simp [he, h1.1, h1.2, hl]
          · exact absurd hl (Finset.notMem_empty _)
      · have hN : numN n = n / 2 := numN_odd he
        have hi : i.1 < k := lt_of_lt_of_eq i.isLt (aB_eq_odd he hj2)
        refine Set.mem_iUnion.mpr ⟨⟨i.1, by omega⟩, htU, ?_, ?_⟩
        · intro l hl; unfold exactZeros at hl; simp [he, show i.1 + 1 < n / 2 by omega] at hl
          apply hZ; dsimp only [xbZeros]; simp [he, show n / 2 - j < n / 2 by omega, show i.1 + 1 < n / 2 by omega, hl]
        · intro l hl; unfold exactOnes at hl; simp [he, show i.1 < n / 2 by omega] at hl
          apply hO; dsimp only [xbOnes]; simp [he, show i.1 < n / 2 by omega, hl]
    · have hr := r.isLt
      by_cases he : Even n
      · have hN : numN n = n / 2 + 1 := by simp [numN, he]
        refine Set.mem_iUnion.mpr ⟨⟨k + 2 + r.1, by omega⟩, htU, ?_, ?_⟩
        · intro l hl; unfold exactZeros at hl; simp only [he, ↓reduceIte] at hl
          split_ifs at hl with h1
          · rw [Finset.mem_singleton] at hl
            apply hZ; dsimp only [xbZeros]
            have h1' : n / 2 - j + 2 + r.1 < n / 2 := h1
            simp only [show n / 2 - j < n / 2 by omega, h1', ↓reduceDIte, Finset.mem_union, Finset.mem_singleton]
            right; exact hl
          · exact absurd hl (Finset.notMem_empty _)
        · intro l hl; unfold exactOnes at hl
          have hcond : 1 ≤ k + 2 + r.1 ∧ k + 2 + r.1 - 1 < n / 2 := by omega
          simp only [he, ↓reduceIte] at hl
          rw [dite_eq_left_of_eq_true (eq_true hcond), Finset.mem_singleton] at hl
          apply hO; dsimp only [xbOnes]
          simp only [show n / 2 - j + 1 + r.1 < n / 2 by omega, ↓reduceDIte, Finset.mem_singleton]
          exact Fin.ext (by rw [congrArg Fin.val hl]; dsimp; omega)
      · have hN : numN n = n / 2 := numN_odd he
        refine Set.mem_iUnion.mpr ⟨⟨k + 1 + r.1, by omega⟩, htU, ?_, ?_⟩
        · intro l hl; unfold exactZeros at hl; simp only [he, ↓reduceIte] at hl
          split_ifs at hl with h1
          · rw [Finset.mem_singleton] at hl
            apply hZ; dsimp only [xbZeros]
            simp only [show n / 2 - j < n / 2 by omega, show n / 2 - j + 2 + r.1 < n / 2 by omega,
              ↓reduceDIte, Finset.mem_union, Finset.mem_singleton]
            right; exact Fin.ext (by rw [congrArg Fin.val hl]; dsimp; omega)
          · exact absurd hl (Finset.notMem_empty _)
        · intro l hl; unfold exactOnes at hl
          simp only [he, ↓reduceIte, show k + 1 + r.1 < n / 2 by omega, ↓reduceDIte, Finset.mem_singleton] at hl
          apply hO; dsimp only [xbOnes]
          simp only [show n / 2 - j + 1 + r.1 < n / 2 by omega, ↓reduceDIte, Finset.mem_singleton]
          exact hl

/-- **Theorem II.3(b), middle slice decomposition & collar gluing**:
For `2 ≤ n`, `1 ≤ j < n / 2`:
1. `middleXA n j, middleXB n j ⊆ cubeB n` are closed,
2. `middleXA n j ∩ middleXB n j = ridgeR n (n / 2 - j)` (contractible),
3. `middleXA n j ∪ middleXB n j = exactSubcomplexSlice n j`,
4. `middleXA n j ≃ₕ indPathJoin (max 0 (numL n j)).toNat (j + 1)`,
5. `middleXB n j ≃ₕ indPathJoin (numL n j + 2).toNat (j - 1)`,
6. `exactSubcomplexSlice n j ≃ₕ PointedWedge (indPathJoin aA (j+1)) e_{inr 0} (indPathJoin aB (j-1)) e_{inl (aB-1)}`! -/
theorem middle_slice_decomposition (n : ℕ) (hn : 2 ≤ n) (j : ℕ) (hj1 : 1 ≤ j) (hj2 : j < n / 2) :
    middleXA n j ⊆ cubeB n ∧ middleXB n j ⊆ cubeB n ∧
    IsClosed (middleXA n j) ∧ IsClosed (middleXB n j) ∧
    middleXA n j ∩ middleXB n j = ridgeR n (n / 2 - j) ∧
    ContractibleSpace (ridgeR n (n / 2 - j)) ∧
    middleXA n j ∪ middleXB n j = exactSubcomplexSlice n j ∧
    Nonempty (ContinuousMap.HomotopyEquiv (middleXA n j) (indPathJoin (max 0 (numL n j)).toNat (j + 1))) ∧
    Nonempty (ContinuousMap.HomotopyEquiv (middleXB n j) (indPathJoin (numL n j + 2).toNat (j - 1))) ∧
    Nonempty (ContinuousMap.HomotopyEquiv (exactSubcomplexSlice n j)
      (PointedWedge
        (indPathJoin (max 0 (numL n j)).toNat (j + 1)) (PartII.indPathJoinInr _ _ ⟨0, by omega⟩)
        (indPathJoin (numL n j + 2).toNat (j - 1))
        (PartII.indPathJoinInl _ _ ⟨(numL n j + 2).toNat - 1, by have := aB_pos n j hj2; unfold aB at this; omega⟩))) := by
  have hslice_eq : middleXA n j ∪ middleXB n j = exactSubcomplexSlice n j := by
    rw [middleXA_union_XB]
    unfold exactSubcomplexSlice
    rw [ite_eq_right (by omega : j ≠ 0), ite_eq_right (by omega : j ≠ n / 2)]
  set k := n / 2 - j
  let UA := cubicalUnion (n / 2) (xaZeros n j) (xaOnes n j)
  let UB := cubicalUnion (n / 2) (xbZeros n j) (xbOnes n j)
  have hUA_sub_cube : UA ⊆ unitCube (n / 2) := by rintro t ht; obtain ⟨w, hw⟩ := Set.mem_iUnion.mp ht; exact hw.1
  have hUB_sub_cube : UB ⊆ unitCube (n / 2) := by rintro t ht; obtain ⟨w, hw⟩ := Set.mem_iUnion.mp ht; exact hw.1
  -- Center `c₀` of `R_k`: `t_{k-1} = 1`, `t_k = 0`, `1/2` elsewhere!
  let c₀ : Fin (n / 2) → ℝ := fun i =>
    if i.1 = k then 0 else if i.1 = k - 1 then 1 else 1 / 2
  have hc₀_A : cubicalFaceCenter (n / 2) (xaZeros n j) (xaOnes n j) (Sum.inr ⟨0, by omega⟩) = c₀ := by
    ext i
    dsimp only [cubicalFaceCenter, xaZeros, xaOnes, c₀, k]
    have hk0 : n / 2 - j < n / 2 := by omega
    have hk1 : n / 2 - j - 1 < n / 2 := by omega
    simp only [Nat.add_zero, hk0, hk1, ↓reduceDIte, Finset.mem_singleton, Finset.mem_union, Fin.ext_iff]
    by_cases h1 : i.1 = n / 2 - j
    · rw [ite_eq_left h1, ite_eq_left h1]
    · by_cases h2 : i.1 = n / 2 - j - 1
      · rw [ite_eq_right h1, ite_eq_left (Or.inl h2), ite_eq_right h1, ite_eq_left h2]
      · rw [ite_eq_right h1, ite_eq_right (by omega : ¬ (i.1 = n / 2 - j - 1 ∨ i.1 = n / 2 - j - 1)),
          ite_eq_right h1, ite_eq_right h2]
  have hc₀_B : cubicalFaceCenter (n / 2) (xbZeros n j) (xbOnes n j)
      (Sum.inl ⟨aB n j - 1, by have := aB_pos n j hj2; omega⟩) = c₀ := by
    ext i
    dsimp only [cubicalFaceCenter, xbZeros, xbOnes, c₀, k]
    have hklt : n / 2 - j < n / 2 := by omega
    by_cases he : Even n
    · have hab : aB n j = n / 2 - j + 1 := aB_eq_even he hj2
      have h1lt : aB n j - 1 < n / 2 := by omega
      have h2lt : 1 ≤ aB n j - 1 ∧ aB n j - 1 - 1 < n / 2 := by omega
      simp only [he, ↓reduceIte, hklt, h1lt, ↓reduceDIte]
      rw [dite_eq_left_of_eq_true (eq_true h2lt)]
      simp only [Finset.mem_union, Finset.mem_singleton, Fin.ext_iff]
      by_cases h1 : i.1 = n / 2 - j
      · rw [ite_eq_left (Or.inl h1), ite_eq_left h1]
      · by_cases h2 : i.1 = n / 2 - j - 1
        · rw [ite_eq_right (by omega : ¬ (i.1 = n / 2 - j ∨ i.1 = aB n j - 1)),
            ite_eq_left (by omega : i.1 = aB n j - 1 - 1), ite_eq_right h1, ite_eq_left h2]
        · rw [ite_eq_right (by omega : ¬ (i.1 = n / 2 - j ∨ i.1 = aB n j - 1)),
            ite_eq_right (by omega : i.1 ≠ aB n j - 1 - 1), ite_eq_right h1, ite_eq_right h2]
    · have hab : aB n j = n / 2 - j := aB_eq_odd he hj2
      have h1lt : aB n j - 1 + 1 < n / 2 := by omega
      have h2lt : aB n j - 1 < n / 2 := by omega
      simp only [he, ↓reduceIte, hklt, h1lt, h2lt, ↓reduceDIte,
        Finset.mem_union, Finset.mem_singleton, Fin.ext_iff]
      by_cases h1 : i.1 = n / 2 - j
      · rw [ite_eq_left (Or.inl h1), ite_eq_left h1]
      · by_cases h2 : i.1 = n / 2 - j - 1
        · rw [ite_eq_right (by omega : ¬ (i.1 = n / 2 - j ∨ i.1 = aB n j - 1 + 1)),
            ite_eq_left (by omega : i.1 = aB n j - 1), ite_eq_right h1, ite_eq_left h2]
        · rw [ite_eq_right (by omega : ¬ (i.1 = n / 2 - j ∨ i.1 = aB n j - 1 + 1)),
            ite_eq_right (by omega : i.1 ≠ aB n j - 1), ite_eq_right h1, ite_eq_right h2]
  -- Pointed nerve equivalences for `UA` and `UB`!
  let eA_raw := cubicalNervePointed (xaZeros n j) (xaOnes n j) (xa_disj n j hj1 hj2)
    (Sum.inr ⟨0, by omega⟩) (xa_min_base n j hj1 hj2)
  let eA_iso := PointedHomotopyEquiv.ofHomeomorphEq
    (realizationIsoHomeo (xa_conflictGraph_iso n j hj1 hj2))
    (realizationIsoHomeo_vertex (xa_conflictGraph_iso n j hj1 hj2) (Sum.inr ⟨0, by omega⟩))
  have hc₀_in_A : c₀ ∈ UA := hc₀_A ▸ cubicalFaceCenter_mem_union (xaZeros n j) (xaOnes n j) (xa_disj n j hj1 hj2) _
  let eA : PointedHomotopyEquiv UA ⟨c₀, hc₀_in_A⟩
      (indPathJoin (aA n j) (j + 1)) (PartII.indPathJoinInr _ _ ⟨0, by omega⟩) :=
    (PointedHomotopyEquiv.ofHomeomorphEq (Homeomorph.refl UA) (x₀ := ⟨c₀, hc₀_in_A⟩)
      (y₀ := ⟨cubicalFaceCenter (n / 2) (xaZeros n j) (xaOnes n j) (Sum.inr ⟨0, by omega⟩),
        cubicalFaceCenter_mem_union (xaZeros n j) (xaOnes n j) (xa_disj n j hj1 hj2) _⟩)
      (Subtype.ext hc₀_A.symm)).trans
      ((eA_raw.trans eA_iso).trans (PointedHomotopyEquiv.ofHomeomorphEq (Homeomorph.refl _) (by
        apply Subtype.ext; ext w
        cases w with
        | inl _ => simp [indVertex, PartII.indPathJoinInr, xa_conflictGraph_iso]
        | inr r =>
          change (if (Sum.inr r : Fin (aA n j) ⊕ Fin (j + 1)) = Sum.inr 0 then (1 : ℝ) else 0) =
            if r = 0 then 1 else 0
          by_cases hr : r = 0 <;> simp [hr])))
  let eB_raw := cubicalNervePointed (xbZeros n j) (xbOnes n j) (xb_disj n j hj1 hj2)
    (Sum.inl ⟨aB n j - 1, by have := aB_pos n j hj2; omega⟩) (xb_min_base n j hj1 hj2)
  let eB_iso := PointedHomotopyEquiv.ofHomeomorphEq
    (realizationIsoHomeo (xb_conflictGraph_iso n j hj1 hj2))
    (realizationIsoHomeo_vertex (xb_conflictGraph_iso n j hj1 hj2)
      (Sum.inl ⟨aB n j - 1, by have := aB_pos n j hj2; omega⟩))
  have hc₀_in_B : c₀ ∈ UB := hc₀_B ▸ cubicalFaceCenter_mem_union (xbZeros n j) (xbOnes n j) (xb_disj n j hj1 hj2) _
  let eB : PointedHomotopyEquiv UB ⟨c₀, hc₀_in_B⟩
      (indPathJoin (aB n j) (j - 1))
      (PartII.indPathJoinInl _ _ ⟨aB n j - 1, by have := aB_pos n j hj2; omega⟩) :=
    (PointedHomotopyEquiv.ofHomeomorphEq (Homeomorph.refl UB) (x₀ := ⟨c₀, hc₀_in_B⟩)
      (y₀ := ⟨cubicalFaceCenter (n / 2) (xbZeros n j) (xbOnes n j)
        (Sum.inl ⟨aB n j - 1, by have := aB_pos n j hj2; omega⟩),
        cubicalFaceCenter_mem_union (xbZeros n j) (xbOnes n j) (xb_disj n j hj1 hj2) _⟩)
      (Subtype.ext hc₀_B.symm)).trans
      ((eB_raw.trans eB_iso).trans (PointedHomotopyEquiv.ofHomeomorphEq (Homeomorph.refl _) (by
        apply Subtype.ext; ext w; cases w <;> simp [indVertex, PartII.indPathJoinInl, xb_conflictGraph_iso])))
  -- Unpointed equivalences for `middleXA` and `middleXB`
  let hXA := (cubeBSubsetHomeo n hn (middleXA n j) (middleXA_subset_cubeB n j)
    UA hUA_sub_cube (middleXA_img_iff n j hn hj1 hj2)).toHomotopyEquiv.trans eA.toHomotopyEquiv
  let hXB := (cubeBSubsetHomeo n hn (middleXB n j) (middleXB_subset_cubeB n j)
    UB hUB_sub_cube (middleXB_img_iff n j hn hj1 hj2)).toHomotopyEquiv.trans eB.toHomotopyEquiv
  -- Verify collar gluing hypotheses for `UA, UB` in `unitCube (n / 2)`!
  have hUA_cl : IsClosed UA := by
    have heq : UA = ⋃ w ∈ (Finset.univ : Finset (Fin (aA n j) ⊕ Fin (j + 1))),
        cubicalFace (n / 2) (xaZeros n j) (xaOnes n j) w := by ext t; simp [UA, cubicalUnion]
    rw [heq]
    refine isClosed_biUnion_finset fun w _ => ?_
    have hface : cubicalFace (n / 2) (xaZeros n j) (xaOnes n j) w =
        unitCube (n / 2) ∩ ((⋂ i ∈ xaZeros n j w, {t : Fin (n / 2) → ℝ | t i = 0}) ∩
          (⋂ i ∈ xaOnes n j w, {t : Fin (n / 2) → ℝ | t i = 1})) := by
      ext t; simp [cubicalFace]; tauto
    rw [hface]
    exact (isClosed_unitCube (n / 2)).inter
      ((isClosed_biInter fun i _ => isClosed_eq (continuous_apply i) continuous_const).inter
        (isClosed_biInter fun i _ => isClosed_eq (continuous_apply i) continuous_const))
  have hUB_cl : IsClosed UB := by
    have heq : UB = ⋃ w ∈ (Finset.univ : Finset (Fin (aB n j) ⊕ Fin (j - 1))),
        cubicalFace (n / 2) (xbZeros n j) (xbOnes n j) w := by ext t; simp [UB, cubicalUnion]
    rw [heq]
    refine isClosed_biUnion_finset fun w _ => ?_
    have hface : cubicalFace (n / 2) (xbZeros n j) (xbOnes n j) w =
        unitCube (n / 2) ∩ ((⋂ i ∈ xbZeros n j w, {t : Fin (n / 2) → ℝ | t i = 0}) ∩
          (⋂ i ∈ xbOnes n j w, {t : Fin (n / 2) → ℝ | t i = 1})) := by
      ext t; simp [cubicalFace]; tauto
    rw [hface]
    exact (isClosed_unitCube (n / 2)).inter
      ((isClosed_biInter fun i _ => isClosed_eq (continuous_apply i) continuous_const).inter
        (isClosed_biInter fun i _ => isClosed_eq (continuous_apply i) continuous_const))
  let kPrev : Fin (n / 2) := ⟨k - 1, by omega⟩
  let kFin : Fin (n / 2) := ⟨k, by omega⟩
  have hkne : kPrev ≠ kFin := by intro h; have := congrArg Fin.val h; simp [kPrev, kFin] at this; omega
  have hUA_sub : UA ⊆ {t ∈ unitCube (n / 2) | t kPrev = 1} := by
    intro t ht; obtain ⟨w, htU, _, hO⟩ := Set.mem_iUnion.mp ht
    refine ⟨htU, hO kPrev ?_⟩
    dsimp only [xaOnes]; rcases w with i | r
    · by_cases he : Even n <;> simp only [he, ↓reduceIte, show n / 2 - j - 1 < n / 2 by omega, ↓reduceDIte] <;> split_ifs <;> simp [kPrev, k]
    · simp only [show n / 2 - j - 1 < n / 2 by omega, ↓reduceDIte]; split_ifs <;> simp [kPrev, k]
  have hUB_sub : UB ⊆ {t ∈ unitCube (n / 2) | t kFin = 0} := by
    intro t ht; obtain ⟨w, htU, hZ, _⟩ := Set.mem_iUnion.mp ht
    refine ⟨htU, hZ kFin ?_⟩
    dsimp only [xbZeros]; rcases w with i | r
    · by_cases he : Even n <;> simp only [he, ↓reduceIte, show n / 2 - j < n / 2 by omega, ↓reduceDIte] <;> split_ifs <;> simp [kFin, k]
    · simp only [show n / 2 - j < n / 2 by omega, ↓reduceDIte]; split_ifs <;> simp [kFin, k]
  have hinter : UA ∩ UB = {t ∈ unitCube (n / 2) | t kPrev = 1 ∧ t kFin = 0} := by
    ext t; constructor
    · rintro ⟨hA, hB⟩; exact ⟨(hUA_sub hA).1, (hUA_sub hA).2, (hUB_sub hB).2⟩
    · rintro ⟨htU, h1, h0⟩
      refine ⟨Set.mem_iUnion.mpr ⟨Sum.inr ⟨0, by omega⟩, htU, ?_, ?_⟩,
        Set.mem_iUnion.mpr ⟨Sum.inl ⟨aB n j - 1, by have := aB_pos n j hj2; omega⟩, htU, ?_, ?_⟩⟩
      · intro i hi; dsimp only [xaZeros] at hi
        simp only [show n / 2 - j + 0 < n / 2 by omega, ↓reduceDIte, Finset.mem_singleton] at hi
        have heq : i = kFin := Fin.ext (by have hv := congrArg Fin.val hi; dsimp [kFin, k] at hv ⊢; omega)
        rw [heq]; exact h0
      · intro i hi; dsimp only [xaOnes] at hi
        simp only [show n / 2 - j - 1 < n / 2 by omega, show n / 2 - j + 0 - 1 < n / 2 by omega,
          ↓reduceDIte, Finset.mem_union, Finset.mem_singleton] at hi
        have heq : i = kPrev := by
          rcases hi with hi | hi <;> exact Fin.ext (by have hv := congrArg Fin.val hi; dsimp [kPrev, k] at hv ⊢; omega)
        rw [heq]; exact h1
      · intro i hi; dsimp only [xbZeros] at hi
        by_cases he : Even n
        · have hab : aB n j = k + 1 := aB_eq_even he hj2
          simp only [he, ↓reduceIte, show n / 2 - j < n / 2 by omega, show aB n j - 1 < n / 2 by omega,
            ↓reduceDIte, Finset.mem_union, Finset.mem_singleton] at hi
          have heq : i = kFin := by
            rcases hi with hi | hi <;> exact Fin.ext (by have hv := congrArg Fin.val hi; dsimp [kFin, k] at hv ⊢; omega)
          rw [heq]; exact h0
        · have hab : aB n j = k := aB_eq_odd he hj2
          simp only [he, ↓reduceIte, show n / 2 - j < n / 2 by omega, show aB n j - 1 + 1 < n / 2 by omega,
            ↓reduceDIte, Finset.mem_union, Finset.mem_singleton] at hi
          have heq : i = kFin := by
            rcases hi with hi | hi <;> exact Fin.ext (by have hv := congrArg Fin.val hi; dsimp [kFin, k] at hv ⊢; omega)
          rw [heq]; exact h0
      · intro i hi; dsimp only [xbOnes] at hi
        by_cases he : Even n
        · have hab : aB n j = k + 1 := aB_eq_even he hj2
          have hcond : 1 ≤ aB n j - 1 ∧ aB n j - 1 - 1 < n / 2 := by omega
          simp only [he, ↓reduceIte] at hi
          rw [dite_eq_left_of_eq_true (eq_true hcond), Finset.mem_singleton] at hi
          have : i = kPrev := Fin.ext (by rw [hi]; dsimp [kPrev, k]; omega)
          rw [this]; exact h1
        · have hab : aB n j = k := aB_eq_odd he hj2
          simp only [he, ↓reduceIte, show aB n j - 1 < n / 2 by omega, ↓reduceDIte, Finset.mem_singleton] at hi
          have : i = kPrev := Fin.ext (by rw [hi]; dsimp [kPrev, k]; omega)
          rw [this]; exact h1
  have hUA_collar : ∀ t ∈ UA, ∀ r : ℝ, 0 ≤ r → r ≤ t kFin → (t kFin = 1 → r = 1) →
      Function.update t kFin r ∈ UA := by
    intro t ht r hr0 hrt h1
    obtain ⟨w, htU, hZ, hO⟩ := Set.mem_iUnion.mp ht
    refine Set.mem_iUnion.mpr ⟨w, fun i => ?_, fun i hi => ?_, fun i hi => ?_⟩
    · by_cases hik : i = kFin
      · rw [hik, Function.update_self]; exact ⟨hr0, le_trans hrt (htU kFin).2⟩
      · simp [hik, htU i]
    · by_cases hik : i = kFin
      · rw [hik, Function.update_self]; linarith [hik ▸ hZ i hi]
      · simp [hik, hZ i hi]
    · by_cases hik : i = kFin
      · rw [hik, Function.update_self]; exact h1 (hik ▸ hO i hi)
      · simp [hik, hO i hi]
  have hUB_collar : ∀ t ∈ UB, ∀ r : ℝ, t kPrev ≤ r → r ≤ 1 → (t kPrev = 0 → r = 0) →
      Function.update t kPrev r ∈ UB := by
    intro t ht r htr hr1 h0
    obtain ⟨w, htU, hZ, hO⟩ := Set.mem_iUnion.mp ht
    refine Set.mem_iUnion.mpr ⟨w, fun i => ?_, fun i hi => ?_, fun i hi => ?_⟩
    · by_cases hik : i = kPrev
      · rw [hik, Function.update_self]; exact ⟨le_trans (htU kPrev).1 htr, hr1⟩
      · simp [hik, htU i]
    · by_cases hik : i = kPrev
      · rw [hik, Function.update_self]; exact h0 (hik ▸ hZ i hi)
      · simp [hik, hZ i hi]
    · by_cases hik : i = kPrev
      · rw [hik, Function.update_self]; linarith [hik ▸ hO i hi]
      · simp [hik, hO i hi]
  have hglue := cubicalCollarGluing hkne hUA_cl hUB_cl hUA_sub hUB_sub hinter
    c₀ ⟨hc₀_in_A, hc₀_in_B⟩ hUA_collar hUB_collar eA eB
  have hUAB_sub : UA ∪ UB ⊆ unitCube (n / 2) := Set.union_subset hUA_sub_cube hUB_sub_cube
  have hUAB_img : ∀ u : cubeB n, u.1 ∈ exactSubcomplexSlice n j ↔
      (cubeBHomeoUnitCube n hn u).1 ∈ UA ∪ UB := fun u => by
    rw [← hslice_eq, Set.mem_union, Set.mem_union,
      middleXA_img_iff n j hn hj1 hj2 u, middleXB_img_iff n j hn hj1 hj2 u]
  let hSliceHomeo := cubeBSubsetHomeo n hn (exactSubcomplexSlice n j)
    (hslice_eq ▸ Set.union_subset (middleXA_subset_cubeB n j) (middleXB_subset_cubeB n j))
    (UA ∪ UB) hUAB_sub hUAB_img
  refine ⟨middleXA_subset_cubeB n j, middleXB_subset_cubeB n j,
    isClosed_middleXA n j, isClosed_middleXB n j,
    middleXA_inter_XB n j hj1 hj2,
    contractibleSpace_ridgeR n (n / 2 - j) hn (by omega) (by omega),
    hslice_eq, ⟨hXA⟩, ⟨hXB⟩, ⟨hSliceHomeo.toHomotopyEquiv.trans hglue⟩⟩

end MiddleSlice

/-! ## 7. Full Homotopy-Type & Connectedness Classification of `exactSubcomplexSlice n j` -/

section SliceClassification

/-- Helper: homotopy type of a single `exactSubcomplexSlice n j` (`2 ≤ n`, `0 ≤ j ≤ n / 2`),
classified into the six disjoint types of Theorem II.3(b). -/
private inductive SliceType (n j : ℕ) : Prop
  | isEmpty : exactSubcomplexSlice n j = ∅ → n = 3 ∧ j = 1 → SliceType n j
  | isUnit : Nonempty (ContinuousMap.HomotopyEquiv (exactSubcomplexSlice n j) Unit) → ¬ WedgeCase n j → (n, j) ∉ badPairs → SliceType n j
  | isSphere (d : ℕ) : 1 ≤ d → Nonempty (ContinuousMap.HomotopyEquiv (exactSubcomplexSlice n j) (sphereS d)) →
      ¬ WedgeCase n j → (n, j) ∉ badPairs → SliceType n j
  | isWedge : WedgeCase n j → Nonempty (ContinuousMap.HomotopyEquiv (exactSubcomplexSlice n j) (wedgeS (wedgeDim n j))) →
      1 ≤ wedgeDim n j → (n, j) ∉ badPairs → SliceType n j
  | isFin2 : Nonempty (ContinuousMap.HomotopyEquiv (exactSubcomplexSlice n j) (Fin 2)) → ¬ WedgeCase n j →
      (n, j) ∈ ({(5, 1), (6, 1), (6, 2), (7, 2), (7, 3), (9, 1), (9, 2), (9, 4)} : Finset (ℕ × ℕ)) →
      SliceType n j
  | isFin3 : Nonempty (ContinuousMap.HomotopyEquiv (exactSubcomplexSlice n j) (Fin 3)) → ¬ WedgeCase n j →
      (n, j) ∈ ({(4, 1), (7, 1)} : Finset (ℕ × ℕ)) → SliceType n j

/-- Helper: `PointedWedge (sphereS d) (sphereBasePos d) (sphereS d) (sphereBasePos d) ≃ₜ wedgeS d`. -/
private def pointedWedgePosSphereHomeo (d : ℕ) :
    PointedWedge (sphereS d) (sphereBasePos d) (sphereS d) (sphereBasePos d) ≃ₜ wedgeS d :=
  have hneg_pos : sphereNegHomeo d (sphereBasePos d) = sphereBaseNeg d := by
    apply Subtype.ext; ext i; rfl
  have hneg_neg : sphereNegHomeo d (sphereBaseNeg d) = sphereBasePos d := by
    apply Subtype.ext; ext i; change -(-(EuclideanSpace.single (0 : Fin (d + 1)) (1 : ℝ) i)) = _
    rw [neg_neg]; rfl
  let flip : PointedWedge (sphereS d) (sphereBasePos d) (sphereS d) (sphereBasePos d) ≃ₜ
      PointedWedge (sphereS d) (sphereBaseNeg d) (sphereS d) (sphereBasePos d) := {
    toFun := fun p => ⟨(sphereNegHomeo d p.1.1, p.1.2), by
      rcases p.2 with h1 | h2
      · left; rw [h1]; exact hneg_pos
      · right; exact h2⟩
    invFun := fun p => ⟨(sphereNegHomeo d p.1.1, p.1.2), by
      rcases p.2 with h1 | h2
      · left; rw [h1]; exact hneg_neg
      · right; exact h2⟩
    left_inv := fun p => by
      apply Subtype.ext; apply Prod.ext
      · apply Subtype.ext; simp [sphereNegHomeo]
      · rfl
    right_inv := fun p => by
      apply Subtype.ext; apply Prod.ext
      · apply Subtype.ext; simp [sphereNegHomeo]
      · rfl
    continuous_toFun := Continuous.subtype_mk
      (((sphereNegHomeo d).continuous.comp (continuous_fst.comp continuous_subtype_val)).prodMk
        (continuous_snd.comp continuous_subtype_val)) _
    continuous_invFun := Continuous.subtype_mk
      (((sphereNegHomeo d).continuous.comp (continuous_fst.comp continuous_subtype_val)).prodMk
        (continuous_snd.comp continuous_subtype_val)) _
  }
  flip.trans (pointedWedgeSphereHomeo d)

private def fin2SwapHomeo : Fin 2 ≃ₜ Fin 2 where
  toEquiv := Equiv.swap (0 : Fin 2) 1
  continuous_toFun := continuous_of_discreteTopology
  continuous_invFun := continuous_of_discreteTopology

/-- Helper: `PointedWedge (sphereS 0) (sphereBasePos 0) (sphereS 0) (sphereBasePos 0) ≃ₜ Fin 3`. -/
private def pointedWedgeS0HomeoFin3 :
    PointedWedge (sphereS 0) (sphereBasePos 0) (sphereS 0) (sphereBasePos 0) ≃ₜ Fin 3 :=
  let h0 : sphereS 0 ≃ₜ Fin 2 :=
    if sphereSZeroHomeoFin2 (sphereBasePos 0) = 0 then sphereSZeroHomeoFin2
    else sphereSZeroHomeoFin2.trans fin2SwapHomeo
  have hbase : h0 (sphereBasePos 0) = 0 := by
    dsimp only [h0]
    split_ifs with h
    · exact h
    · have h1 : sphereSZeroHomeoFin2 (sphereBasePos 0) = 1 := by
        generalize hx : sphereSZeroHomeoFin2 (sphereBasePos 0) = x
        fin_cases x
        · exact absurd hx h
        · rfl
      change Equiv.swap (0 : Fin 2) 1 (sphereSZeroHomeoFin2 (sphereBasePos 0)) = 0
      rw [h1]; decide
  have hto_mem : ∀ p : PointedWedge (sphereS 0) (sphereBasePos 0) (sphereS 0) (sphereBasePos 0),
      h0 p.1.1 = 0 ∨ h0 p.1.2 = 0 := fun p => by
    rcases p.2 with h1 | h2
    · left; rw [h1, hbase]
    · right; rw [h2, hbase]
  have hinv_mem : ∀ p : PointedWedge (Fin 2) 0 (Fin 2) 0,
      h0.symm p.1.1 = sphereBasePos 0 ∨ h0.symm p.1.2 = sphereBasePos 0 := fun p => by
    rcases p.2 with h1 | h2
    · left; exact h0.symm_apply_eq.mpr (h1.trans hbase.symm)
    · right; exact h0.symm_apply_eq.mpr (h2.trans hbase.symm)
  let hW : PointedWedge (sphereS 0) (sphereBasePos 0) (sphereS 0) (sphereBasePos 0) ≃ₜ
      PointedWedge (Fin 2) 0 (Fin 2) 0 := {
    toFun := fun p => ⟨(h0 p.1.1, h0 p.1.2), hto_mem p⟩
    invFun := fun p => ⟨(h0.symm p.1.1, h0.symm p.1.2), hinv_mem p⟩
    left_inv := fun p => by apply Subtype.ext; apply Prod.ext <;> exact h0.left_inv _
    right_inv := fun p => by apply Subtype.ext; apply Prod.ext <;> exact h0.right_inv _
    continuous_toFun := Continuous.subtype_mk
      ((h0.continuous.comp (continuous_fst.comp continuous_subtype_val)).prodMk
        (h0.continuous.comp (continuous_snd.comp continuous_subtype_val))) hto_mem
    continuous_invFun := Continuous.subtype_mk
      ((h0.symm.continuous.comp (continuous_fst.comp continuous_subtype_val)).prodMk
        (h0.symm.continuous.comp (continuous_snd.comp continuous_subtype_val))) hinv_mem
  }
  hW.trans PointedWedge.wedgeFin2

private lemma classify_exactSubcomplexSlice_wedge (n j : ℕ) (hn : 2 ≤ n) (hj1 : 1 ≤ j) (hj2 : j < n / 2)
    (hl0 : (numL n j).toNat % 3 = 0) (hL0 : 0 ≤ numL n j) (hj_mod1 : j % 3 = 1)
    (hnotbase : ¬ ((numL n j).toNat = 0 ∧ j = 1)) :
    SliceType n j := by
  obtain ⟨_, _, _, _, _, _, _, _, _, ⟨eW⟩⟩ := middle_slice_decomposition n hn j hj1 hj2
  set L := numL n j
  set l : ℕ := L.toNat
  have hLl : (l : ℤ) = L := Int.toNat_of_nonneg hL0
  have haA_eq : aA n j = l := by unfold aA; change (max 0 L).toNat = l; rw [max_eq_right hL0]
  have haB_eq : aB n j = l + 2 := by unfold aB; change (L + 2).toNat = l + 2; omega
  have hA_cls := PartII.indPathJoin_pointed_inr0 (aA n j) (j + 1) (by omega)
  have hB_cls := PartII.indPathJoin_pointed_inl_last (aB n j) (j - 1) (aB_pos n j hj2)
  have hd_ge1 : 1 ≤ ((j : ℤ) - 1 + L) / 3 := by omega
  have hw : WedgeCase n j := ⟨hj1, hj2, hj_mod1, by omega, hd_ge1⟩
  have hd_eq : wedgeDim n j = (j - 1 + l) / 3 := by
    unfold wedgeDim; change (((j : ℤ) - 1 + L) / 3).toNat = (j - 1 + l) / 3; omega
  have hd1 : 1 ≤ wedgeDim n j := by omega
  have hnb : (n, j) ∉ badPairs := by
    clear eW hA_cls hB_cls haA_eq haB_eq hw hd_eq hd1
    have hge : 1 ≤ (j - 1 + l) / 3 := by omega
    by_cases he : Even n
    · obtain ⟨m, rfl⟩ := he
      have hm_ge : 5 ≤ m := by unfold L numL at hLl; simp at hLl; omega
      simp only [badPairs, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, not_or]
      omega
    · obtain ⟨m, rfl⟩ := Nat.not_even_iff_odd.mp he
      have hm_ge : 6 ≤ m := by unfold L numL at hLl; simp [he] at hLl; omega
      simp only [badPairs, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, not_or]
      omega
  have heA_sph : Nonempty (PointedHomotopyEquiv (indPathJoin (aA n j) (j + 1))
      (PartII.indPathJoinInr (aA n j) (j + 1) ⟨0, by omega⟩)
      (sphereS (wedgeDim n j)) (sphereBasePos (wedgeDim n j))) := by
    clear eW hB_cls hnb hw
    by_cases hlz : l = 0
    · have ha0 : aA n j = 0 := by rw [haA_eq, hlz]
      have hjm : (j + 1) % 3 ≠ 1 := by omega
      have hj2' : 2 ≤ j + 1 := by omega
      obtain ⟨e⟩ := hA_cls.2.1 ha0 hjm hj2'
      have hdim : (j + 1 + 1) / 3 - 1 = wedgeDim n j := by omega
      rw [hdim] at e; exact ⟨e⟩
    · have ha2 : 2 ≤ aA n j := by omega
      have ham : aA n j % 3 ≠ 1 := by omega
      have hjm : (j + 1) % 3 ≠ 1 := by omega
      have hj2' : 2 ≤ j + 1 := by omega
      obtain ⟨e⟩ := hA_cls.2.2 ha2 ham hjm hj2'
      have hdim : ((aA n j + 1) / 3 - 1) + ((j + 1 + 1) / 3 - 1) + 1 = wedgeDim n j := by omega
      rw [hdim] at e; exact ⟨e⟩
  have heB_sph : Nonempty (PointedHomotopyEquiv (indPathJoin (aB n j) (j - 1))
      (PartII.indPathJoinInl (aB n j) (j - 1) ⟨aB n j - 1, by have := aB_pos n j hj2; omega⟩)
      (sphereS (wedgeDim n j)) (sphereBasePos (wedgeDim n j))) := by
    clear eW hA_cls heA_sph hnb hw
    by_cases hj_is_1 : j = 1
    · subst hj_is_1
      have ham : aB n 1 % 3 ≠ 1 := by omega
      have ha2 : 2 ≤ aB n 1 := by omega
      obtain ⟨e⟩ := hB_cls.2.1 rfl ham ha2
      have hdim : (aB n 1 + 1) / 3 - 1 = wedgeDim n 1 := by omega
      rw [hdim] at e; exact ⟨e⟩
    · have hjm2 : 2 ≤ j - 1 := by omega
      have ham : aB n j % 3 ≠ 1 := by omega
      have hjm : (j - 1) % 3 ≠ 1 := by omega
      have ha2 : 2 ≤ aB n j := by omega
      obtain ⟨e⟩ := hB_cls.2.2 hjm2 ham hjm ha2
      have hdim : ((j - 1 + 1) / 3 - 1) + ((aB n j + 1) / 3 - 1) + 1 = wedgeDim n j := by omega
      rw [hdim] at e; exact ⟨e⟩
  obtain ⟨eAS⟩ := heA_sph
  obtain ⟨eBS⟩ := heB_sph
  have eFin := eW.trans ((PointedWedge.homotopyEquiv eAS eBS).trans
    (pointedWedgePosSphereHomeo (wedgeDim n j)).toHomotopyEquiv)
  exact SliceType.isWedge hw ⟨eFin⟩ hd1 hnb

private lemma classify_exactSubcomplexSlice (n j : ℕ) (hn : 2 ≤ n) (hj : j ≤ n / 2) :
    SliceType n j := by
  by_cases hj0 : j = 0
  · subst hj0
    have hslice : exactSubcomplexSlice n 0 = faceFm n := by simp [exactSubcomplexSlice]
    have : ContractibleSpace (exactSubcomplexSlice n 0) := hslice ▸ contractibleSpace_faceFm n hn
    have hnw : ¬ WedgeCase n 0 := fun h => by unfold WedgeCase at h; omega
    have hnb : (n, 0) ∉ badPairs := by simp [badPairs]
    exact SliceType.isUnit (ContractibleSpace.hequiv_unit _) hnw hnb
  · by_cases hjm : j = n / 2
    · subst hjm
      by_cases he : Even n
      · have hslice : exactSubcomplexSlice n (n / 2) = faceF0 n := by
          unfold exactSubcomplexSlice
          rw [ite_eq_right hj0, ite_eq_left rfl, ite_eq_left he]
        have : ContractibleSpace (exactSubcomplexSlice n (n / 2)) :=
          hslice ▸ contractibleSpace_faceF0 n hn he
        have hnw : ¬ WedgeCase n (n / 2) := fun h => by unfold WedgeCase at h; omega
        have hnb : (n, n / 2) ∉ badPairs := by
          obtain ⟨m, rfl⟩ := he
          simp only [badPairs, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, not_or]
          omega
        exact SliceType.isUnit (ContractibleSpace.hequiv_unit _) hnw hnb
      · have hodd : Odd n := Nat.not_even_iff_odd.mp he
        have hslice : exactSubcomplexSlice n (n / 2) =
            exactSubcomplex n ∩ {u | ∃ i : Fin (n / 2), i.1 = 0 ∧ u i = cosNode n (n / 2)} := by
          unfold exactSubcomplexSlice
          rw [ite_eq_right hj0, ite_eq_left rfl, ite_eq_right he]
        obtain ⟨e⟩ := odd_last_slice_homotopyEquiv n hn hodd
        rw [← hslice] at e
        have hnw : ¬ WedgeCase n (n / 2) := fun h => by unfold WedgeCase at h; omega
        by_cases hn3 : n = 3
        · subst hn3
          have hemp : exactSubcomplexSlice 3 (3 / 2) = ∅ :=
            (homotopyEquiv_empty_iff e).mpr (by
              rw [show 3 / 2 - 1 = 0 by omega, PartII.indPath_zero_eq_empty]
              exact Set.isEmpty_coe_sort.mpr rfl)
          exact SliceType.isEmpty hemp ⟨rfl, rfl⟩
        · have hdef := def_indPath_homotopy_type (n / 2 - 1)
          by_cases hmod : (n / 2 - 1) % 3 = 1
          · obtain ⟨eU⟩ := hdef.2.1 hmod
            have hnb : (n, n / 2) ∉ badPairs := by
              obtain ⟨k, rfl⟩ := hodd
              simp only [badPairs, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, not_or]
              omega
            exact SliceType.isUnit ⟨e.trans eU⟩ hnw hnb
          · have hge2 : 2 ≤ n / 2 - 1 := by obtain ⟨k, rfl⟩ := hodd; omega
            obtain ⟨eS⟩ := hdef.2.2 (by omega) hge2
            by_cases hd0 : (n / 2 - 1 + 1) / 3 - 1 = 0
            · rw [hd0] at eS
              have hfin : (n, n / 2) ∈ ({(5, 1), (6, 1), (6, 2), (7, 2), (7, 3), (9, 1), (9, 2), (9, 4)} : Finset (ℕ × ℕ)) := by
                obtain ⟨k, rfl⟩ := hodd
                simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
                omega
              exact SliceType.isFin2 ⟨(e.trans eS).trans sphereSZeroHomeoFin2.toHomotopyEquiv⟩ hnw hfin
            · have hd1 : 1 ≤ (n / 2 - 1 + 1) / 3 - 1 := by omega
              have hnb : (n, n / 2) ∉ badPairs := by
                obtain ⟨k, rfl⟩ := hodd
                simp only [badPairs, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, not_or]
                omega
              exact SliceType.isSphere _ hd1 ⟨e.trans eS⟩ hnw hnb
    · -- Middle slice `1 ≤ j < n / 2`!
      have hj1 : 1 ≤ j := by omega
      have hj2 : j < n / 2 := by omega
      obtain ⟨_, _, _, _, _, _, _, _, _, ⟨eW⟩⟩ := middle_slice_decomposition n hn j hj1 hj2
      set L := numL n j
      have hL_ge : -1 ≤ L := by
        unfold L numL; split_ifs <;> omega
      have hA_cls := PartII.indPathJoin_pointed_inr0 (aA n j) (j + 1) (by omega)
      have hB_cls := PartII.indPathJoin_pointed_inl_last (aB n j) (j - 1) (aB_pos n j hj2)
      -- Helper to close `PointedWedge X x₀ Unit () ≃ₕ X` and `PointedWedge Unit () Y y₀ ≃ₕ Y`
      -- Case split on `L = -1` vs `L ≥ 0`
      by_cases hLm1 : L = -1
      · have hnw : ¬ WedgeCase n j := fun h => by
          have : L % 3 = 0 := h.2.2.2.1; rw [hLm1] at this; norm_num at this
        have haA0 : aA n j = 0 := by unfold aA; change (max 0 L).toNat = 0; rw [hLm1]; simp
        have haB1 : aB n j = 1 := by unfold aB; change (L + 2).toNat = 1; rw [hLm1]; simp
        obtain ⟨eBU⟩ := hB_cls.1 (Or.inl (by rw [haB1]))
        by_cases hjmod : (j + 1) % 3 = 1
        · obtain ⟨eAU⟩ := hA_cls.1 (Or.inr hjmod)
          have eFin : ContinuousMap.HomotopyEquiv (exactSubcomplexSlice n j) Unit :=
            eW.trans ((PointedWedge.homotopyEquiv eAU eBU).trans
              (PointedWedge.wedgeUnitRight Unit ()).toHomotopyEquiv)
          have hnb : (n, j) ∉ badPairs := by
            have hodd : ¬ Even n := by intro he; unfold L numL at hLm1; simp [he] at hLm1; omega
            have hnm : n / 2 - j = 1 := by unfold L numL at hLm1; simp [hodd] at hLm1; omega
            simp only [badPairs, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, not_or]
            omega
          exact SliceType.isUnit ⟨eFin⟩ hnw hnb
        · obtain ⟨eAS⟩ := hA_cls.2.1 haA0 hjmod (by omega)
          have eFin : ContinuousMap.HomotopyEquiv (exactSubcomplexSlice n j) (sphereS ((j + 1 + 1) / 3 - 1)) :=
            eW.trans ((PointedWedge.homotopyEquiv eAS eBU).trans
              (PointedWedge.wedgeUnitRight _ _).toHomotopyEquiv)
          by_cases hd0 : (j + 1 + 1) / 3 - 1 = 0
          · rw [hd0] at eFin
            have hodd : Odd n := Nat.not_even_iff_odd.mp fun he => by
              unfold L numL at hLm1; simp [he] at hLm1; omega
            have hfin : (n, j) ∈ ({(5, 1), (6, 1), (6, 2), (7, 2), (7, 3), (9, 1), (9, 2), (9, 4)} : Finset (ℕ × ℕ)) := by
              clear eW hA_cls hB_cls eAS eBU eFin hnw haA0 haB1
              obtain ⟨k, rfl⟩ := hodd
              have hkj : k - j = 1 := by
                unfold L numL at hLm1
                simp [Nat.not_even_iff_odd.mpr ⟨k, rfl⟩] at hLm1
                omega
              have hkj_cases : (k = 2 ∧ j = 1) ∨ (k = 3 ∧ j = 2) := by omega
              rcases hkj_cases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
            exact SliceType.isFin2 ⟨eFin.trans sphereSZeroHomeoFin2.toHomotopyEquiv⟩ hnw hfin
          · have hd1 : 1 ≤ (j + 1 + 1) / 3 - 1 := by omega
            have hnb : (n, j) ∉ badPairs := by
              have hodd : ¬ Even n := fun he => by unfold L numL at hLm1; simp [he] at hLm1; omega
              have hnm : n / 2 - j = 1 := by unfold L numL at hLm1; simp [hodd] at hLm1; omega
              simp only [badPairs, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, not_or]
              omega
            exact SliceType.isSphere _ hd1 ⟨eFin⟩ hnw hnb
      · -- `L ≥ 0`: let `l := L.toNat`, so `aA = l`, `aB = l + 2`!
        have hL0 : 0 ≤ L := by omega
        set l : ℕ := L.toNat
        have hLl : (l : ℤ) = L := Int.toNat_of_nonneg hL0
        have haA_eq : aA n j = l := by unfold aA; change (max 0 L).toNat = l; rw [max_eq_right hL0]
        have haB_eq : aB n j = l + 2 := by unfold aB; change (L + 2).toNat = l + 2; omega
        -- Case split on `l % 3`
        by_cases hl1 : l % 3 = 1
        · have hnw : ¬ WedgeCase n j := fun h => by
            have : L % 3 = 0 := h.2.2.2.1; omega
          obtain ⟨eAU⟩ := hA_cls.1 (Or.inl (by rw [haA_eq]; exact hl1))
          by_cases hj1_eq : j = 1
          · subst hj1_eq
            obtain ⟨eBS⟩ := hB_cls.2.1 rfl (by omega) (by omega)
            have eFin : ContinuousMap.HomotopyEquiv (exactSubcomplexSlice n 1) (sphereS ((aB n 1 + 1) / 3 - 1)) :=
              eW.trans ((PointedWedge.homotopyEquiv eAU eBS).trans
                (PointedWedge.wedgeUnitLeft _ _).toHomotopyEquiv)
            by_cases hd0 : (aB n 1 + 1) / 3 - 1 = 0
            · rw [hd0] at eFin
              have hl_is_1 : l = 1 := by omega
              have hfin : (n, 1) ∈ ({(5, 1), (6, 1), (6, 2), (7, 2), (7, 3), (9, 1), (9, 2), (9, 4)} : Finset (ℕ × ℕ)) := by
                clear eW hA_cls hB_cls eAU eBS eFin hnw haA_eq haB_eq
                by_cases he : Even n
                · obtain ⟨m, rfl⟩ := he
                  have hm3 : m = 3 := by unfold L numL at hLl; simp at hLl; omega
                  subst hm3; simp
                · obtain ⟨m, rfl⟩ := Nat.not_even_iff_odd.mp he
                  have hm4 : m = 4 := by unfold L numL at hLl; simp [he] at hLl; omega
                  subst hm4; simp
              exact SliceType.isFin2 ⟨eFin.trans sphereSZeroHomeoFin2.toHomotopyEquiv⟩ hnw hfin
            · have hd1 : 1 ≤ (aB n 1 + 1) / 3 - 1 := by omega
              have hnb : (n, 1) ∉ badPairs := by
                have hl4 : 4 ≤ l := by omega
                have hn10 : 10 ≤ n := by unfold L numL at hLl; split_ifs at hLl <;> omega
                simp only [badPairs, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, not_or]
                omega
              exact SliceType.isSphere _ hd1 ⟨eFin⟩ hnw hnb
          · by_cases hjm2 : (j - 1) % 3 = 1
            · obtain ⟨eBU⟩ := hB_cls.1 (Or.inr hjm2)
              have eFin : ContinuousMap.HomotopyEquiv (exactSubcomplexSlice n j) Unit :=
                eW.trans ((PointedWedge.homotopyEquiv eAU eBU).trans
                  (PointedWedge.wedgeUnitLeft _ _).toHomotopyEquiv)
              have hnb : (n, j) ∉ badPairs := by
                clear eW hA_cls hB_cls eAU eBU eFin hnw haA_eq haB_eq
                have hge2 : 2 ≤ j := by omega
                by_cases he : Even n
                · obtain ⟨m, rfl⟩ := he
                  have hm4 : 4 ≤ m := by unfold L numL at hLl; simp at hLl; omega
                  simp only [badPairs, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, not_or]
                  omega
                · obtain ⟨m, rfl⟩ := Nat.not_even_iff_odd.mp he
                  have hm5 : 5 ≤ m := by unfold L numL at hLl; simp [he] at hLl; omega
                  simp only [badPairs, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, not_or]
                  omega
              exact SliceType.isUnit ⟨eFin⟩ hnw hnb
            · have hjm_ge2 : 2 ≤ j - 1 := by omega
              obtain ⟨eBS⟩ := hB_cls.2.2 hjm_ge2 (by omega) hjm2 (by omega)
              have eFin := eW.trans ((PointedWedge.homotopyEquiv eAU eBS).trans
                (PointedWedge.wedgeUnitLeft _ _).toHomotopyEquiv)
              have hnb : (n, j) ∉ badPairs := by
                have hge3 : 3 ≤ j := by omega
                have hnm : 5 ≤ n / 2 := by unfold L numL at hLl; split_ifs at hLl <;> omega
                simp only [badPairs, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, not_or]
                omega
              exact SliceType.isSphere _ (by omega) ⟨eFin⟩ hnw hnb
        · by_cases hl2 : l % 3 = 2
          · have hnw : ¬ WedgeCase n j := fun h => by
              have : L % 3 = 0 := h.2.2.2.1; omega
            obtain ⟨eBU⟩ := hB_cls.1 (Or.inl (by omega))
            have hnb : (n, j) ∉ badPairs := by
              have hlge2 : 2 ≤ l := by omega
              have hnm : 4 ≤ n / 2 := by unfold L numL at hLl; split_ifs at hLl <;> omega
              by_cases he : Even n
              · obtain ⟨m, rfl⟩ := he
                have hm_ge : m - j ≥ 3 := by unfold L numL at hLl; simp at hLl; omega
                simp only [badPairs, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, not_or]
                omega
              · obtain ⟨m, rfl⟩ := Nat.not_even_iff_odd.mp he
                have hm_ge : m - j ≥ 4 := by unfold L numL at hLl; simp [he] at hLl; omega
                simp only [badPairs, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, not_or]
                omega
            by_cases hjp1 : (j + 1) % 3 = 1
            · obtain ⟨eAU⟩ := hA_cls.1 (Or.inr hjp1)
              have eFin := eW.trans ((PointedWedge.homotopyEquiv eAU eBU).trans
                (PointedWedge.wedgeUnitRight _ _).toHomotopyEquiv)
              exact SliceType.isUnit ⟨eFin⟩ hnw hnb
            · obtain ⟨eAS⟩ := hA_cls.2.2 (by omega) (by omega) hjp1 (by omega)
              have eFin := eW.trans ((PointedWedge.homotopyEquiv eAS eBU).trans
                (PointedWedge.wedgeUnitRight _ _).toHomotopyEquiv)
              exact SliceType.isSphere _ (by omega) ⟨eFin⟩ hnw hnb
          · -- `l % 3 = 0`!
            have hl0 : l % 3 = 0 := by omega
            by_cases hj_mod0 : j % 3 = 0
            · have hnw : ¬ WedgeCase n j := fun h => by unfold WedgeCase at h; omega
              obtain ⟨eAU⟩ := hA_cls.1 (Or.inr (by omega))
              obtain ⟨eBS⟩ := hB_cls.2.2 (by omega) (by omega) (by omega) (by omega)
              have eFin := eW.trans ((PointedWedge.homotopyEquiv eAU eBS).trans
                (PointedWedge.wedgeUnitLeft _ _).toHomotopyEquiv)
              have hnb : (n, j) ∉ badPairs := by
                have hj3 : 3 ≤ j := by omega
                have hnm : 4 ≤ n / 2 := by omega
                simp only [badPairs, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, not_or]
                omega
              exact SliceType.isSphere _ (by omega) ⟨eFin⟩ hnw hnb
            · by_cases hj_mod2 : j % 3 = 2
              · have hnw : ¬ WedgeCase n j := fun h => by unfold WedgeCase at h; omega
                obtain ⟨eBU⟩ := hB_cls.1 (Or.inr (by omega))
                by_cases hl_zero : l = 0
                · obtain ⟨eAS⟩ := hA_cls.2.1 (by omega) (by omega) (by omega)
                  have eFin : ContinuousMap.HomotopyEquiv (exactSubcomplexSlice n j) (sphereS ((j + 1 + 1) / 3 - 1)) :=
                    eW.trans ((PointedWedge.homotopyEquiv eAS eBU).trans
                      (PointedWedge.wedgeUnitRight _ _).toHomotopyEquiv)
                  by_cases hj2_eq : j = 2
                  · subst hj2_eq
                    have hd0 : (2 + 1 + 1) / 3 - 1 = 0 := by norm_num
                    rw [hd0] at eFin
                    have hfin : (n, 2) ∈ ({(5, 1), (6, 1), (6, 2), (7, 2), (7, 3), (9, 1), (9, 2), (9, 4)} : Finset (ℕ × ℕ)) := by
                      clear eW hA_cls hB_cls eBU eAS eFin hnw haA_eq haB_eq
                      by_cases he : Even n
                      · obtain ⟨m, rfl⟩ := he
                        have hm3 : m = 3 := by unfold L numL at hLl; simp at hLl; omega
                        subst hm3; simp
                      · obtain ⟨m, rfl⟩ := Nat.not_even_iff_odd.mp he
                        have hm4 : m = 4 := by unfold L numL at hLl; simp [he] at hLl; omega
                        subst hm4; simp
                    exact SliceType.isFin2 ⟨eFin.trans sphereSZeroHomeoFin2.toHomotopyEquiv⟩ hnw hfin
                  · have hd1 : 1 ≤ (j + 1 + 1) / 3 - 1 := by omega
                    have hnb : (n, j) ∉ badPairs := by
                      have hj5 : 5 ≤ j := by omega
                      simp only [badPairs, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, not_or]
                      omega
                    exact SliceType.isSphere _ hd1 ⟨eFin⟩ hnw hnb
                · have hl3 : 3 ≤ l := by omega
                  obtain ⟨eAS⟩ := hA_cls.2.2 (by omega) (by omega) (by omega) (by omega)
                  have eFin := eW.trans ((PointedWedge.homotopyEquiv eAS eBU).trans
                    (PointedWedge.wedgeUnitRight _ _).toHomotopyEquiv)
                  have hnb : (n, j) ∉ badPairs := by
                    have hnm : 5 ≤ n / 2 := by unfold L numL at hLl; split_ifs at hLl <;> omega
                    simp only [badPairs, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, not_or]
                    omega
                  exact SliceType.isSphere _ (by omega) ⟨eFin⟩ hnw hnb
              · -- `l % 3 = 0` AND `j % 3 = 1`!!
                have hj_mod1 : j % 3 = 1 := by omega
                by_cases hbase : l = 0 ∧ j = 1
                · rcases hbase with ⟨hl_z, rfl⟩
                  have hnw : ¬ WedgeCase n 1 := fun h => by
                    have h1 : 1 ≤ ((1 : ℤ) - 1 + L) / 3 := h.2.2.2.2; omega
                  obtain ⟨eAS⟩ := hA_cls.2.1 (by omega) (by omega) (by omega)
                  obtain ⟨eBS⟩ := hB_cls.2.1 rfl (by omega) (by omega)
                  have hdA0 : (1 + 1 + 1) / 3 - 1 = 0 := by norm_num
                  have hdB0 : (aB n 1 + 1) / 3 - 1 = 0 := by omega
                  rw [hdA0] at eAS
                  rw [hdB0] at eBS
                  have eFin := eW.trans ((PointedWedge.homotopyEquiv eAS eBS).trans
                    pointedWedgeS0HomeoFin3.toHomotopyEquiv)
                  have hfin : (n, 1) ∈ ({(4, 1), (7, 1)} : Finset (ℕ × ℕ)) := by
                    clear eW hA_cls hB_cls eAS eBS eFin hnw haA_eq haB_eq
                    by_cases he : Even n
                    · obtain ⟨m, rfl⟩ := he
                      have hm2 : m = 2 := by unfold L numL at hLl; simp at hLl; omega
                      subst hm2; simp
                    · obtain ⟨m, rfl⟩ := Nat.not_even_iff_odd.mp he
                      have hm3 : m = 3 := by unfold L numL at hLl; simp [he] at hLl; omega
                      subst hm3; simp
                  exact SliceType.isFin3 ⟨eFin⟩ hnw hfin
                · -- TRUE WEDGE CASE (`d = wedgeDim n j ≥ 1`)!!
                  exact classify_exactSubcomplexSlice_wedge n j hn hj1 hj2 hl0 hL0 hj_mod1 hbase

/-- Helper: `¬ Nonempty (Fin k ≃ₕ wedgeS d)` for `1 ≤ d` and `2 ≤ k` (since `wedgeS d` is path-connected). -/
private lemma not_homotopyEquiv_fin_wedgeS (k d : ℕ) (hk : 2 ≤ k) (hd : 1 ≤ d) :
    ¬ Nonempty (ContinuousMap.HomotopyEquiv (Fin k) (wedgeS d)) := by
  rintro ⟨e⟩
  have hpc : PathConnectedSpace (wedgeS d) :=
    isPathConnected_iff_pathConnectedSpace.mp (isPathConnected_wedgeS d hd)
  have hfin_pc : PathConnectedSpace (Fin k) := homotopyEquiv_pathConnectedSpace e
  have hconn := hfin_pc.joined ⟨0, by omega⟩ ⟨1, by omega⟩
  obtain ⟨γ⟩ := hconn
  have hconst : γ 0 = γ 1 := by
    have hcl : IsClopen (γ ⁻¹' {γ 0}) :=
      ⟨isClosed_discrete _ |>.preimage γ.continuous, isOpen_discrete _ |>.preimage γ.continuous⟩
    have huniv : γ ⁻¹' {γ 0} = Set.univ :=
      isClopen_iff.mp hcl |>.resolve_left (Set.nonempty_iff_ne_empty.mp ⟨0, by simp⟩)
    have hmem : (1 : unitInterval) ∈ γ ⁻¹' {γ 0} := by rw [huniv]; trivial
    exact (Set.mem_singleton_iff.mp hmem).symm
  rw [γ.source, γ.target] at hconst
  have := congrArg Fin.val hconst
  simp at this

/-- Helper: `¬ Nonempty (∅ ≃ₕ wedgeS d)` (since `wedgeS d` is nonempty). -/
private lemma not_homotopyEquiv_empty_wedgeS {α : Type*} [TopologicalSpace α] (d : ℕ) :
    ¬ Nonempty (ContinuousMap.HomotopyEquiv (∅ : Set α) (wedgeS d)) := by
  rintro ⟨e⟩
  have hne : (wedgeS d).Nonempty := ⟨0, Or.inl (by simp)⟩
  obtain ⟨y, hy⟩ := hne
  exact (e.invFun ⟨y, hy⟩).2

/-- **Transport wrapper for Theorem II.3(b) (`thm_II_3_b_types`)**:
Given any set `S ≃ₕ exactSubcomplexSlice n j` (`2 ≤ n`, `j ≤ n / 2`), yields the EXACT
four-part statement of `thm_II_3_b_types`! -/
theorem exactConePunct_types_of_equiv {α : Type*} [TopologicalSpace α]
    (n j : ℕ) (hn : 2 ≤ n) (hj : j ≤ n / 2) (S : Set α)
    (heq : Nonempty (ContinuousMap.HomotopyEquiv S (exactSubcomplexSlice n j))) :
    (S = ∅ ↔ n = 3 ∧ j = 1) ∧
    (S = ∅ ∨
      Nonempty (ContinuousMap.HomotopyEquiv S Unit) ∨
      (∃ d : ℕ, 1 ≤ d ∧ Nonempty (ContinuousMap.HomotopyEquiv S (sphereS d))) ∨
      (∃ d : ℕ, 1 ≤ d ∧ Nonempty (ContinuousMap.HomotopyEquiv S (wedgeS d))) ∨
      Nonempty (ContinuousMap.HomotopyEquiv S (Fin 2)) ∨
      Nonempty (ContinuousMap.HomotopyEquiv S (Fin 3))) ∧
    ((∃ d : ℕ, 1 ≤ d ∧ Nonempty (ContinuousMap.HomotopyEquiv S (wedgeS d))) ↔
      WedgeCase n j) ∧
    (WedgeCase n j →
      Nonempty (ContinuousMap.HomotopyEquiv S (wedgeS (wedgeDim n j)))) := by
  obtain ⟨e0⟩ := heq
  rcases classify_exactSubcomplexSlice n j hn hj with
    ⟨hemp, hn3, hj1⟩ | ⟨⟨eU⟩, hnw, hnb⟩ | ⟨d, hd1, ⟨eS⟩, hnw, hnb⟩ |
    ⟨hw, ⟨eW⟩, hd1, hnb⟩ | ⟨⟨e2⟩, hnw, hmem⟩ | ⟨⟨e3⟩, hnw, hmem⟩
  · -- Empty case `(3, 1)`
    have hS_emp : S = ∅ := (homotopyEquiv_empty_iff e0).mpr (Set.isEmpty_coe_sort.mpr hemp)
    refine ⟨⟨fun _ => ⟨hn3, hj1⟩, fun _ => hS_emp⟩, Or.inl hS_emp,
      ⟨?_, fun hw => by unfold WedgeCase at hw; omega⟩, fun hw => by unfold WedgeCase at hw; omega⟩
    rintro ⟨d, _, ⟨e⟩⟩
    rw [hS_emp] at e
    exact False.elim (not_homotopyEquiv_empty_wedgeS d ⟨e⟩)
  · -- Unit case
    have hS_ne : S ≠ ∅ := mt (homotopyEquiv_empty_iff (e0.trans eU)).mp (not_isEmpty_iff.mpr ⟨()⟩)
    have hne31 : ¬ (n = 3 ∧ j = 1) := by
      rintro ⟨rfl, rfl⟩; exact hnb (by simp [badPairs])
    refine ⟨⟨fun h => absurd h hS_ne, fun h => absurd h hne31⟩,
      Or.inr (Or.inl ⟨e0.trans eU⟩), ⟨?_, fun h => absurd h hnw⟩, fun h => absurd h hnw⟩
    rintro ⟨d, hd, ⟨eW⟩⟩
    exact False.elim (not_homotopyEquiv_unit_wedgeS d hd ⟨(e0.trans eU).symm.trans eW⟩)
  · -- Sphere `S^d` (`d ≥ 1`) case
    have hS_ne : S ≠ ∅ := mt (homotopyEquiv_empty_iff (e0.trans eS)).mp (not_isEmpty_iff.mpr ⟨sphereBasePos d⟩)
    have hne31 : ¬ (n = 3 ∧ j = 1) := by
      rintro ⟨rfl, rfl⟩; exact hnb (by simp [badPairs])
    refine ⟨⟨fun h => absurd h hS_ne, fun h => absurd h hne31⟩,
      Or.inr (Or.inr (Or.inl ⟨d, hd1, ⟨e0.trans eS⟩⟩)),
      ⟨?_, fun h => absurd h hnw⟩, fun h => absurd h hnw⟩
    rintro ⟨d', hd', ⟨eW⟩⟩
    exact False.elim (not_homotopyEquiv_sphereS_wedgeS d d' hd1 hd' ⟨(e0.trans eS).symm.trans eW⟩)
  · -- Wedge `S^d ∨ S^d` (`d = wedgeDim n j ≥ 1`) case
    have hS_ne : S ≠ ∅ :=
      mt (homotopyEquiv_empty_iff (e0.trans eW)).mp (not_isEmpty_iff.mpr ⟨⟨0, Or.inl (by simp)⟩⟩)
    have hne31 : ¬ (n = 3 ∧ j = 1) := by
      rintro ⟨rfl, rfl⟩; exact hnb (by simp [badPairs])
    refine ⟨⟨fun h => absurd h hS_ne, fun h => absurd h hne31⟩,
      Or.inr (Or.inr (Or.inr (Or.inl ⟨wedgeDim n j, hd1, ⟨e0.trans eW⟩⟩))),
      ⟨fun _ => hw, fun _ => ⟨wedgeDim n j, hd1, ⟨e0.trans eW⟩⟩⟩, fun _ => ⟨e0.trans eW⟩⟩
  · -- `Fin 2` case
    have hS_ne : S ≠ ∅ := mt (homotopyEquiv_empty_iff (e0.trans e2)).mp (not_isEmpty_iff.mpr ⟨0⟩)
    have hne31 : ¬ (n = 3 ∧ j = 1) := by
      rintro ⟨rfl, rfl⟩; simp at hmem
    refine ⟨⟨fun h => absurd h hS_ne, fun h => absurd h hne31⟩,
      Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨e0.trans e2⟩)))),
      ⟨?_, fun h => absurd h hnw⟩, fun h => absurd h hnw⟩
    rintro ⟨d, hd, ⟨eW⟩⟩
    exact False.elim (not_homotopyEquiv_fin_wedgeS 2 d (by omega) hd ⟨(e0.trans e2).symm.trans eW⟩)
  · -- `Fin 3` case
    have hS_ne : S ≠ ∅ := mt (homotopyEquiv_empty_iff (e0.trans e3)).mp (not_isEmpty_iff.mpr ⟨0⟩)
    have hne31 : ¬ (n = 3 ∧ j = 1) := by
      rintro ⟨rfl, rfl⟩; simp at hmem
    refine ⟨⟨fun h => absurd h hS_ne, fun h => absurd h hne31⟩,
      Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨e0.trans e3⟩)))),
      ⟨?_, fun h => absurd h hnw⟩, fun h => absurd h hnw⟩
    rintro ⟨d, hd, ⟨eW⟩⟩
    exact False.elim (not_homotopyEquiv_fin_wedgeS 3 d (by omega) hd ⟨(e0.trans e3).symm.trans eW⟩)

/-- **Transport wrapper for Theorem II.3(b) (`thm_II_3_b_connected`)**:
Given any family `E : ∀ n, ℕ → Set (α n)` with `E n j ≃ₕ exactSubcomplexSlice n j` for all
`2 ≤ n` and `j ≤ n / 2`, yields the EXACT statement of `thm_II_3_b_connected`! -/
theorem exactConePunct_connected_of_equiv (α : ℕ → Type*) [∀ n, TopologicalSpace (α n)]
    (E : ∀ n, ℕ → Set (α n))
    (heq : ∀ n j, 2 ≤ n → j ≤ n / 2 → Nonempty (ContinuousMap.HomotopyEquiv (E n j) (exactSubcomplexSlice n j))) :
    (∀ n : ℕ, 2 ≤ n →
      ((∀ j : ℕ, j ≤ n / 2 → IsPathConnected (E n j)) ↔
        (n = 2 ∨ n = 8 ∨ 10 ≤ n))) ∧
    {nj : ℕ × ℕ | 2 ≤ nj.1 ∧ nj.2 ≤ nj.1 / 2 ∧ ¬ IsPathConnected (E nj.1 nj.2)} =
      (badPairs : Set (ℕ × ℕ)) ∧
    E 3 1 = ∅ ∧ numComponents (E 4 1) = 3 ∧
    (∀ c ∈ E 4 1, ContractibleSpace (connectedComponentIn (E 4 1) c)) ∧
    numComponents (E 7 1) = 3 ∧
    (∀ c ∈ E 7 1, ContractibleSpace (connectedComponentIn (E 7 1) c)) ∧
    ∀ nj ∈ ({(5, 1), (6, 1), (6, 2), (7, 2), (7, 3), (9, 1), (9, 2), (9, 4)} : Finset (ℕ × ℕ)),
      numComponents (E nj.1 nj.2) = 2 ∧
      ∀ c ∈ E nj.1 nj.2,
        ContractibleSpace (connectedComponentIn (E nj.1 nj.2) c) := by
  have hpc_iff : ∀ n j, 2 ≤ n → j ≤ n / 2 → (IsPathConnected (E n j) ↔ (n, j) ∉ badPairs) := by
    intro n j hn hj
    obtain ⟨e0⟩ := heq n j hn hj
    rcases classify_exactSubcomplexSlice n j hn hj with
      ⟨hemp, rfl, rfl⟩ | ⟨⟨eU⟩, _, hnb⟩ | ⟨d, hd1, ⟨eS⟩, _, hnb⟩ |
      ⟨_, ⟨eW⟩, hd1, hnb⟩ | ⟨⟨e2⟩, _, hmem⟩ | ⟨⟨e3⟩, _, hmem⟩
    · have hE0 : E 3 1 = ∅ := (homotopyEquiv_empty_iff e0).mpr (Set.isEmpty_coe_sort.mpr hemp)
      have hbad : (3, 1) ∈ badPairs := by simp [badPairs]
      have hne : ¬ IsPathConnected (∅ : Set (α 3)) := fun h => h.nonempty.ne_empty rfl
      simp [hE0, hbad, hne]
    · exact ⟨fun _ => hnb, fun _ => homotopyEquiv_isPathConnected_of_type (e0.trans eU)⟩
    · exact ⟨fun _ => hnb, fun _ => homotopyEquiv_isPathConnected_of_set (e0.trans eS) (isPathConnected_sphereS d hd1)⟩
    · exact ⟨fun _ => hnb, fun _ => homotopyEquiv_isPathConnected_of_set (e0.trans eW) (isPathConnected_wedgeS _ hd1)⟩
    · have hbad : (n, j) ∈ badPairs := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with h | h | h | h | h | h | h | h <;> rw [h] <;> simp [badPairs]
      have hnpc := not_isPathConnected_of_homotopyEquiv_fin (by omega) (e0.trans e2)
      simp [hbad, hnpc]
    · have hbad : (n, j) ∈ badPairs := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with h | h <;> rw [h] <;> simp [badPairs]
      have hnpc := not_isPathConnected_of_homotopyEquiv_fin (by omega) (e0.trans e3)
      simp [hbad, hnpc]
  have hbad_eq : {nj : ℕ × ℕ | 2 ≤ nj.1 ∧ nj.2 ≤ nj.1 / 2 ∧ ¬ IsPathConnected (E nj.1 nj.2)} =
      (badPairs : Set (ℕ × ℕ)) := by
    ext ⟨n, j⟩
    simp only [Set.mem_ofPred_eq, Finset.mem_coe]
    constructor
    · rintro ⟨hn, hj, hnpc⟩
      by_contra hnb
      exact hnpc ((hpc_iff n j hn hj).mpr hnb)
    · intro hmem
      have hbounds : 2 ≤ n ∧ j ≤ n / 2 := by
        simp only [badPairs, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hmem
        rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
          ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
      exact ⟨hbounds.1, hbounds.2, fun hpc => ((hpc_iff n j hbounds.1 hbounds.2).mp hpc) hmem⟩
  have hall_j : ∀ n : ℕ, 2 ≤ n → ((∀ j : ℕ, j ≤ n / 2 → IsPathConnected (E n j)) ↔ (n = 2 ∨ n = 8 ∨ 10 ≤ n)) := by
    intro n hn
    constructor
    · intro hall
      by_contra hnot
      have hcases : n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 9 := by omega
      rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl
      · exact ((hpc_iff 3 1 (by omega) (by omega)).mp (hall 1 (by omega))) (by simp [badPairs])
      · exact ((hpc_iff 4 1 (by omega) (by omega)).mp (hall 1 (by omega))) (by simp [badPairs])
      · exact ((hpc_iff 5 1 (by omega) (by omega)).mp (hall 1 (by omega))) (by simp [badPairs])
      · exact ((hpc_iff 6 1 (by omega) (by omega)).mp (hall 1 (by omega))) (by simp [badPairs])
      · exact ((hpc_iff 7 1 (by omega) (by omega)).mp (hall 1 (by omega))) (by simp [badPairs])
      · exact ((hpc_iff 9 1 (by omega) (by omega)).mp (hall 1 (by omega))) (by simp [badPairs])
    · intro hgood j hj
      refine (hpc_iff n j hn hj).mpr ?_
      simp only [badPairs, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, not_or]
      omega
  have hE31 : E 3 1 = ∅ := by
    exact (exactConePunct_types_of_equiv 3 1 (by omega) (by omega) (E 3 1) (heq 3 1 (by omega) (by omega))).1.mpr ⟨rfl, rfl⟩
  have hcomp3 : ∀ n, (n, 1) ∈ ({(4, 1), (7, 1)} : Finset (ℕ × ℕ)) →
      numComponents (E n 1) = 3 ∧ ∀ c ∈ E n 1, ContractibleSpace (connectedComponentIn (E n 1) c) := by
    intro n hmem
    have hn : 2 ≤ n := by simp at hmem; omega
    have hj : 1 ≤ n / 2 := by simp at hmem; omega
    obtain ⟨e0⟩ := heq n 1 hn hj
    rcases classify_exactSubcomplexSlice n 1 hn hj with
      ⟨_, hn3, _⟩ | ⟨_, _, hnb⟩ | ⟨_, _, _, _, hnb⟩ | ⟨_, _, _, hnb⟩ | ⟨_, _, h2⟩ | ⟨⟨e3⟩, _, _⟩
    · simp at hmem; omega
    · exfalso; apply hnb; simp at hmem; rcases hmem with rfl | rfl <;> simp [badPairs]
    · exfalso; apply hnb; simp at hmem; rcases hmem with rfl | rfl <;> simp [badPairs]
    · exfalso; apply hnb; simp at hmem; rcases hmem with rfl | rfl <;> simp [badPairs]
    · exfalso; simp at hmem h2; omega
    · exact homotopyEquiv_fin_components (e0.trans e3)
  have hcomp2 : ∀ nj ∈ ({(5, 1), (6, 1), (6, 2), (7, 2), (7, 3), (9, 1), (9, 2), (9, 4)} : Finset (ℕ × ℕ)),
      numComponents (E nj.1 nj.2) = 2 ∧
      ∀ c ∈ E nj.1 nj.2, ContractibleSpace (connectedComponentIn (E nj.1 nj.2) c) := by
    rintro ⟨n, j⟩ hmem
    have hbounds : 2 ≤ n ∧ j ≤ n / 2 := by
      simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
    obtain ⟨e0⟩ := heq n j hbounds.1 hbounds.2
    rcases classify_exactSubcomplexSlice n j hbounds.1 hbounds.2 with
      ⟨_, hn3, hj1⟩ | ⟨_, _, hnb⟩ | ⟨_, _, _, _, hnb⟩ | ⟨_, _, _, hnb⟩ | ⟨⟨e2⟩, _, _⟩ | ⟨_, _, h3⟩
    · simp at hmem; omega
    · exfalso; apply hnb
      simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [badPairs]
    · exfalso; apply hnb
      simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [badPairs]
    · exfalso; apply hnb
      simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [badPairs]
    · exact homotopyEquiv_fin_components (e0.trans e2)
    · exfalso; simp at hmem h3; omega
  have h41 := hcomp3 4 (by simp)
  have h71 := hcomp3 7 (by simp)
  exact ⟨hall_j, hbad_eq, hE31, h41.1, h41.2, h71.1, h71.2, hcomp2⟩

end SliceClassification

end

end

end MandelRobinsBoundingErrorAndExactness
