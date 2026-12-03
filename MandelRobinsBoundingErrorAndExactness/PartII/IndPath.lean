/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import MandelRobinsBoundingErrorAndExactness.Defs
public import MandelRobinsBoundingErrorAndExactness.PartII.HomotopyUtils

set_option autoImplicit false

@[expose] public noncomputable section

namespace MandelRobinsBoundingErrorAndExactness

open Topology Filter ContinuousMap Set
open MandelRobinsBoundingErrorAndExactness.PartII

namespace PartII

/-! ## General continuity helper for `0 * (bounded)` maps -/

/-- If `g : α → ℝ` is continuous and nonnegative, `h : {a // 0 < g a} → E` is continuous and
uniformly bounded in norm by `C`, then `a ↦ g a • h a` (defined as `0` when `g a = 0`) is
continuous everywhere on `α`. -/
lemma continuous_scale_of_bounded {α E : Type*} [TopologicalSpace α] [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] (g : α → ℝ) (hg : Continuous g) (hg0 : ∀ a, 0 ≤ g a)
    (h : {a : α // 0 < g a} → E) (hh : Continuous h) (C : ℝ) (hC : 0 ≤ C)
    (hbdd : ∀ a : {a : α // 0 < g a}, ‖h a‖ ≤ C) :
    Continuous (fun a => if ha : 0 < g a then g a • h ⟨a, ha⟩ else (0 : E)) := by
  rw [continuous_iff_continuousAt]
  intro a₀
  by_cases ha₀ : 0 < g a₀
  · have hopen : IsOpen {a : α | 0 < g a} := isOpen_lt continuous_const hg
    have hnhds : {a : α | 0 < g a} ∈ 𝓝 a₀ := hopen.mem_nhds ha₀
    let U := {a : α | 0 < g a}
    have hcontU : ContinuousOn (fun a => if ha : 0 < g a then g a • h ⟨a, ha⟩ else 0) U := by
      rw [continuousOn_iff_continuous_domRestrict]
      have heq : U.domRestrict (fun a => if ha : 0 < g a then g a • h ⟨a, ha⟩ else 0) =
          fun x : U => g x.1 • h x := by
        ext x
        have hx : 0 < g x.1 := x.2
        change (if ha : 0 < g x.1 then g x.1 • h ⟨x.1, ha⟩ else 0) = g x.1 • h x
        rw [dite_eq_left_of_eq_true (eq_true hx)]
        rfl
      rw [heq]
      exact (hg.comp continuous_subtype_val).smul hh
    exact hcontU.continuousAt hnhds
  · have hg_eq : g a₀ = 0 := le_antisymm (not_lt.mp ha₀) (hg0 a₀)
    rw [ContinuousAt, dite_eq_right_of_eq_false (eq_false ha₀), tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (g := fun a => g a * C) (fun _ => norm_nonneg _) (fun a => ?_) ?_
    · by_cases ha : 0 < g a
      · rw [dite_eq_left_of_eq_true (eq_true ha), norm_smul, Real.norm_of_nonneg (le_of_lt ha)]
        exact mul_le_mul_of_nonneg_left (hbdd ⟨a, ha⟩) (le_of_lt ha)
      · rw [dite_eq_right_of_eq_false (eq_false ha), norm_zero]
        exact mul_nonneg (hg0 a) hC
    · have h1 : Tendsto (fun a => g a * C) (𝓝 a₀) (𝓝 (g a₀ * C)) :=
        (hg.continuousAt.tendsto).mul tendsto_const_nhds
      simpa [hg_eq] using h1

/-! ## Helper predicates for `indPath` and `indPathJoin` -/

lemma mem_indPath_iff {t : ℕ} {x : Fin t → ℝ} :
    x ∈ indPath t ↔
      (∀ i, 0 ≤ x i) ∧ (∑ i : Fin t, x i = 1) ∧
        ∀ i j : Fin t, (SimpleGraph.pathGraph t).Adj i j → x i = 0 ∨ x j = 0 := by
  classical
  simp only [indPath, realization, indComplex, SimpleGraph.IsIndepSet, Set.Pairwise,
    Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hnn, hsum, _, hind⟩
    refine ⟨hnn, hsum, fun i j hadj => ?_⟩
    by_contra h
    push Not at h
    have hne : i ≠ j := hadj.ne
    exact hind h.1 h.2 hne hadj
  · rintro ⟨hnn, hsum, hind⟩
    refine ⟨hnn, hsum, ?_, fun i hi j hj _ hadj => ?_⟩
    · by_contra hne
      rw [Finset.not_nonempty_iff_eq_empty] at hne
      have hzero : ∀ i : Fin t, x i = 0 := fun i => by
        by_contra hxi
        have : i ∈ Finset.univ.filter (fun w => x w ≠ 0) := by simp [hxi]
        rw [hne] at this
        exact Finset.notMem_empty i this
      simp [hzero] at hsum
    · rcases hind i j hadj with h | h
      · exact hi h
      · exact hj h

lemma mem_indPathJoin_iff {a b : ℕ} {z : Fin a ⊕ Fin b → ℝ} :
    z ∈ indPathJoin a b ↔
      (∀ w, 0 ≤ z w) ∧ (∑ i : Fin a, z (Sum.inl i) + ∑ j : Fin b, z (Sum.inr j) = 1) ∧
        (∀ i₁ i₂ : Fin a, (SimpleGraph.pathGraph a).Adj i₁ i₂ →
          z (Sum.inl i₁) = 0 ∨ z (Sum.inl i₂) = 0) ∧
        (∀ j₁ j₂ : Fin b, (SimpleGraph.pathGraph b).Adj j₁ j₂ →
          z (Sum.inr j₁) = 0 ∨ z (Sum.inr j₂) = 0) := by
  classical
  simp only [indPathJoin, realization, indComplex, SimpleGraph.IsIndepSet, Set.Pairwise,
    Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
    Fintype.sum_sum_type]
  constructor
  · rintro ⟨hnn, hsum, _, hind⟩
    refine ⟨hnn, hsum, fun i₁ i₂ hadj => ?_, fun j₁ j₂ hadj => ?_⟩
    · by_contra h; push Not at h
      exact hind h.1 h.2 (by simp [hadj.ne]) (by simpa using hadj)
    · by_contra h; push Not at h
      exact hind h.1 h.2 (by simp [hadj.ne]) (by simpa using hadj)
  · rintro ⟨hnn, hsum, hindL, hindR⟩
    refine ⟨hnn, hsum, ?_, ?_⟩
    · by_contra hne
      rw [Finset.not_nonempty_iff_eq_empty] at hne
      have hzero : ∀ w : Fin a ⊕ Fin b, z w = 0 := fun w => by
        by_contra hzw
        have : w ∈ Finset.univ.filter (fun u => z u ≠ 0) := by simp [hzw]
        rw [hne] at this
        exact Finset.notMem_empty w this
      simp [hzero] at hsum
    · rintro (i₁ | j₁) h₁ (i₂ | j₂) h₂ _ hadj
      · rcases hindL i₁ i₂ (by simpa using hadj) with h | h
        · exact h₁ h
        · exact h₂ h
      · simp at hadj
      · simp at hadj
      · rcases hindR j₁ j₂ (by simpa using hadj) with h | h
        · exact h₁ h
        · exact h₂ h

lemma indPath_coord_le_one {t : ℕ} (x : indPath t) (i : Fin t) : x.1 i ≤ 1 := by
  have hx := mem_indPath_iff.mp x.2
  calc x.1 i ≤ ∑ k : Fin t, x.1 k :=
        Finset.single_le_sum (fun k _ => hx.1 k) (Finset.mem_univ i)
    _ = 1 := hx.2.1

lemma indPath_norm_le_one {t : ℕ} (x : indPath t) : ‖x.1‖ ≤ 1 := by
  rw [pi_norm_le_iff_of_nonneg zero_le_one]
  intro i
  rw [Real.norm_of_nonneg ((mem_indPath_iff.mp x.2).1 i)]
  exact indPath_coord_le_one x i

/-- Standard vertex `e_i` of `indPath t`. -/
def indPathVertex (t : ℕ) (i : Fin t) : indPath t :=
  ⟨fun k => if k = i then 1 else 0, by
    rw [mem_indPath_iff]
    refine ⟨fun k => by split_ifs <;> norm_num, ?_, fun a b hadj => ?_⟩
    · simp
    · by_cases ha : a = i
      · right; simp [show b ≠ i from fun hb => hadj.ne (ha.trans hb.symm)]
      · left; simp [ha]⟩

/-- Standard left vertex `e_{inl i}` of `indPathJoin a b`. -/
def indPathJoinInl (a b : ℕ) (i : Fin a) : indPathJoin a b :=
  ⟨fun w => match w with | Sum.inl k => if k = i then 1 else 0 | Sum.inr _ => 0, by
    rw [mem_indPathJoin_iff]
    refine ⟨fun w => by cases w <;> simp only [] <;> (try split_ifs) <;> norm_num, ?_, ?_, ?_⟩
    · simp
    · intro i₁ i₂ hadj
      by_cases h1 : i₁ = i
      · right; simp [show i₂ ≠ i from fun h2 => hadj.ne (h1.trans h2.symm)]
      · left; simp [h1]
    · intro j₁ j₂ _; left; rfl⟩

/-- Standard right vertex `e_{inr j}` of `indPathJoin a b`. -/
def indPathJoinInr (a b : ℕ) (j : Fin b) : indPathJoin a b :=
  ⟨fun w => match w with | Sum.inl _ => 0 | Sum.inr k => if k = j then 1 else 0, by
    rw [mem_indPathJoin_iff]
    refine ⟨fun w => by cases w <;> simp only [] <;> (try split_ifs) <;> norm_num, ?_, ?_, ?_⟩
    · simp
    · intro i₁ i₂ _; left; rfl
    · intro j₁ j₂ hadj
      by_cases h1 : j₁ = j
      · right; simp [show j₂ ≠ j from fun h2 => hadj.ne (h1.trans h2.symm)]
      · left; simp [h1]⟩

/-! ## Symmetry and degenerate-join homeomorphisms -/

/-- Reversal symmetry `Fin.rev` on `indPath t`, swapping `e_0` and `e_{t-1}`. -/
def indPathRevHomeo (t : ℕ) : indPath t ≃ₜ indPath t where
  toFun x := ⟨fun i => x.1 i.rev, by
    have hx := mem_indPath_iff.mp x.2
    rw [mem_indPath_iff]
    refine ⟨fun i => hx.1 i.rev, ?_, fun i j hadj => ?_⟩
    · simpa using (Equiv.sum_comp Fin.revPerm (fun k => x.1 k)).trans hx.2.1
    · apply hx.2.2 i.rev j.rev
      rw [SimpleGraph.pathGraph_adj] at hadj ⊢
      have hi := i.isLt; have hj := j.isLt
      simp only [Fin.val_rev]
      omega⟩
  invFun x := ⟨fun i => x.1 i.rev, by
    have hx := mem_indPath_iff.mp x.2
    rw [mem_indPath_iff]
    refine ⟨fun i => hx.1 i.rev, ?_, fun i j hadj => ?_⟩
    · simpa using (Equiv.sum_comp Fin.revPerm (fun k => x.1 k)).trans hx.2.1
    · apply hx.2.2 i.rev j.rev
      rw [SimpleGraph.pathGraph_adj] at hadj ⊢
      have hi := i.isLt; have hj := j.isLt
      simp only [Fin.val_rev]
      omega⟩
  left_inv x := by apply Subtype.ext; ext i; simp
  right_inv x := by apply Subtype.ext; ext i; simp
  continuous_toFun :=
    (continuous_pi fun i => (continuous_apply i.rev).comp continuous_subtype_val).subtype_mk _
  continuous_invFun :=
    (continuous_pi fun i => (continuous_apply i.rev).comp continuous_subtype_val).subtype_mk _

lemma indPathRevHomeo_vertex (t : ℕ) (i : Fin t) :
    indPathRevHomeo t (indPathVertex t i) = indPathVertex t i.rev := by
  apply Subtype.ext; ext k
  change (if k.rev = i then (1 : ℝ) else 0) = if k = i.rev then 1 else 0
  have : k.rev = i ↔ k = i.rev := ⟨fun h => by subst h; simp, fun h => by subst h; simp⟩
  simp [this]

/-- Commutativity homeomorphism `indPathJoin a b ≃ₜ indPathJoin b a`. -/
def indPathJoinCommHomeo (a b : ℕ) : indPathJoin a b ≃ₜ indPathJoin b a where
  toFun z := ⟨fun w => z.1 w.swap, by
    have hz := mem_indPathJoin_iff.mp z.2
    rw [mem_indPathJoin_iff]
    refine ⟨fun w => hz.1 w.swap, ?_, hz.2.2.2, hz.2.2.1⟩
    simp only [Sum.swap_inl, Sum.swap_inr]
    linarith [hz.2.1]⟩
  invFun z := ⟨fun w => z.1 w.swap, by
    have hz := mem_indPathJoin_iff.mp z.2
    rw [mem_indPathJoin_iff]
    refine ⟨fun w => hz.1 w.swap, ?_, hz.2.2.2, hz.2.2.1⟩
    simp only [Sum.swap_inl, Sum.swap_inr]
    linarith [hz.2.1]⟩
  left_inv z := by apply Subtype.ext; ext w; cases w <;> rfl
  right_inv z := by apply Subtype.ext; ext w; cases w <;> rfl
  continuous_toFun :=
    (continuous_pi fun w => (continuous_apply w.swap).comp continuous_subtype_val).subtype_mk _
  continuous_invFun :=
    (continuous_pi fun w => (continuous_apply w.swap).comp continuous_subtype_val).subtype_mk _

lemma indPathJoinCommHomeo_inl (a b : ℕ) (i : Fin a) :
    indPathJoinCommHomeo a b (indPathJoinInl a b i) = indPathJoinInr b a i := by
  apply Subtype.ext; ext w; cases w <;> rfl

lemma indPathJoinCommHomeo_inr (a b : ℕ) (j : Fin b) :
    indPathJoinCommHomeo a b (indPathJoinInr a b j) = indPathJoinInl b a j := by
  apply Subtype.ext; ext w; cases w <;> rfl

/-- Left reversal on `indPathJoin a b` (`Fin.rev` on `Fin a`, identity on `Fin b`). -/
def indPathJoinRevLeftHomeo (a b : ℕ) : indPathJoin a b ≃ₜ indPathJoin a b where
  toFun z := ⟨fun w => match w with | Sum.inl i => z.1 (Sum.inl i.rev) | Sum.inr j => z.1 (Sum.inr j), by
    have hz := mem_indPathJoin_iff.mp z.2
    rw [mem_indPathJoin_iff]
    refine ⟨fun w => by cases w <;> exact hz.1 _, ?_, fun i₁ i₂ hadj => ?_, hz.2.2.2⟩
    · have hsum : ∑ i : Fin a, z.1 (Sum.inl i.rev) = ∑ i : Fin a, z.1 (Sum.inl i) :=
        Equiv.sum_comp Fin.revPerm (fun k => z.1 (Sum.inl k))
      linarith [hz.2.1, hsum]
    · apply hz.2.2.1 i₁.rev i₂.rev
      rw [SimpleGraph.pathGraph_adj] at hadj ⊢
      have h1 := i₁.isLt; have h2 := i₂.isLt
      simp only [Fin.val_rev]; omega⟩
  invFun z := ⟨fun w => match w with | Sum.inl i => z.1 (Sum.inl i.rev) | Sum.inr j => z.1 (Sum.inr j), by
    have hz := mem_indPathJoin_iff.mp z.2
    rw [mem_indPathJoin_iff]
    refine ⟨fun w => by cases w <;> exact hz.1 _, ?_, fun i₁ i₂ hadj => ?_, hz.2.2.2⟩
    · have hsum : ∑ i : Fin a, z.1 (Sum.inl i.rev) = ∑ i : Fin a, z.1 (Sum.inl i) :=
        Equiv.sum_comp Fin.revPerm (fun k => z.1 (Sum.inl k))
      linarith [hz.2.1, hsum]
    · apply hz.2.2.1 i₁.rev i₂.rev
      rw [SimpleGraph.pathGraph_adj] at hadj ⊢
      have h1 := i₁.isLt; have h2 := i₂.isLt
      simp only [Fin.val_rev]; omega⟩
  left_inv z := by apply Subtype.ext; ext w; cases w <;> simp
  right_inv z := by apply Subtype.ext; ext w; cases w <;> simp
  continuous_toFun :=
    (continuous_pi fun w => by
      cases w with
      | inl i => exact (continuous_apply (Sum.inl i.rev)).comp continuous_subtype_val
      | inr j => exact (continuous_apply (Sum.inr j)).comp continuous_subtype_val).subtype_mk _
  continuous_invFun :=
    (continuous_pi fun w => by
      cases w with
      | inl i => exact (continuous_apply (Sum.inl i.rev)).comp continuous_subtype_val
      | inr j => exact (continuous_apply (Sum.inr j)).comp continuous_subtype_val).subtype_mk _

lemma indPathJoinRevLeftHomeo_inl (a b : ℕ) (i : Fin a) :
    indPathJoinRevLeftHomeo a b (indPathJoinInl a b i) = indPathJoinInl a b i.rev := by
  apply Subtype.ext; ext w; cases w with
  | inl k =>
    change (if k.rev = i then (1 : ℝ) else 0) = if k = i.rev then 1 else 0
    have : k.rev = i ↔ k = i.rev := ⟨fun h => by subst h; simp, fun h => by subst h; simp⟩
    simp [this]
  | inr _ => rfl

/-- Degenerate join `indPathJoin 0 b ≃ₜ indPath b`. -/
def indPathJoinZeroLeft (b : ℕ) : indPathJoin 0 b ≃ₜ indPath b where
  toFun z := ⟨fun j => z.1 (Sum.inr j), by
    have hz := mem_indPathJoin_iff.mp z.2
    rw [mem_indPath_iff]
    refine ⟨fun j => hz.1 (Sum.inr j), ?_, hz.2.2.2⟩
    simpa using hz.2.1⟩
  invFun y := ⟨fun w => match w with | Sum.inl i => Fin.elim0 i | Sum.inr j => y.1 j, by
    have hy := mem_indPath_iff.mp y.2
    rw [mem_indPathJoin_iff]
    refine ⟨fun w => by cases w with | inl i => exact Fin.elim0 i | inr j => exact hy.1 j, ?_, ?_, hy.2.2⟩
    · simpa using hy.2.1
    · intro i₁; exact Fin.elim0 i₁⟩
  left_inv z := by
    apply Subtype.ext; ext w; cases w with
    | inl i => exact Fin.elim0 i
    | inr j => rfl
  right_inv _ := rfl
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    exact continuous_pi fun j => (continuous_apply (Sum.inr j)).comp continuous_subtype_val
  continuous_invFun :=
    (continuous_pi fun w => by
      cases w with
      | inl i => exact Fin.elim0 i
      | inr j => exact (continuous_apply j).comp continuous_subtype_val).subtype_mk _

lemma indPathJoinZeroLeft_inr (b : ℕ) (j : Fin b) :
    indPathJoinZeroLeft b (indPathJoinInr 0 b j) = indPathVertex b j := by
  apply Subtype.ext; ext k; rfl

/-- Degenerate join `indPathJoin a 0 ≃ₜ indPath a`. -/
def indPathJoinZeroRight (a : ℕ) : indPathJoin a 0 ≃ₜ indPath a :=
  (indPathJoinCommHomeo a 0).trans (indPathJoinZeroLeft a)

lemma indPathJoinZeroRight_inl (a : ℕ) (i : Fin a) :
    indPathJoinZeroRight a (indPathJoinInl a 0 i) = indPathVertex a i := by
  simp [indPathJoinZeroRight, indPathJoinCommHomeo_inl, indPathJoinZeroLeft_inr]

/-! ## Base cases `t = 0, 1, 2, 3` -/

lemma indPath_zero_eq_empty : indPath 0 = ∅ := by
  ext x
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hx
  have h := (mem_indPath_iff.mp hx).2.1
  simp at h

def indPathOneHomeo : indPath 1 ≃ₜ Unit where
  toFun _ := ()
  invFun _ := indPathVertex 1 ⟨0, by omega⟩
  left_inv x := by
    apply Subtype.ext; ext i; fin_cases i
    have h := (mem_indPath_iff.mp x.2).2.1
    simpa [indPathVertex, Fin.sum_univ_one] using h.symm
  right_inv u := by cases u; rfl
  continuous_toFun := continuous_const
  continuous_invFun := continuous_const

def indPathOnePointed :
    PointedHomotopyEquiv (indPath 1) (indPathVertex 1 ⟨0, by omega⟩) Unit () :=
  PointedHomotopyEquiv.ofHomeomorphEq indPathOneHomeo rfl

def indPathTwoHomeo : indPath 2 ≃ₜ sphereS 0 where
  toFun x := ⟨EuclideanSpace.single (0 : Fin 1) (x.1 0 - x.1 1), by
    have hx := mem_indPath_iff.mp x.2
    have hsum : x.1 0 + x.1 1 = 1 := by simpa [Fin.sum_univ_two] using hx.2.1
    have hadj : x.1 0 = 0 ∨ x.1 1 = 0 := hx.2.2 0 1 (by simp [SimpleGraph.pathGraph_adj])
    have habs : |x.1 0 - x.1 1| = 1 := by
      rcases hadj with h0 | h1
      · have : x.1 1 = 1 := by linarith
        simp [h0, this]
      · have : x.1 0 = 1 := by linarith
        simp [h1, this]
    simp [sphereS, habs]⟩
  invFun v := ⟨![(1 + v.1 0) / 2, (1 - v.1 0) / 2], by
    have hv : ‖v.1‖ = 1 := by simpa [sphereS, Metric.mem_sphere, dist_zero_right] using v.2
    have hsq : (v.1 0) ^ 2 = 1 := by
      have := congrArg (fun r => r ^ 2) hv
      rw [EuclideanSpace.norm_sq_eq] at this
      simpa [Fin.sum_univ_one] using this
    rcases sq_eq_one_iff.mp hsq with h | h
    · rw [mem_indPath_iff]
      refine ⟨fun i => by fin_cases i <;> simp [h], ?_, fun i j hadj => ?_⟩
      · simp [Fin.sum_univ_two, h]
      · fin_cases i <;> fin_cases j <;> simp_all [SimpleGraph.pathGraph_adj]
    · rw [mem_indPath_iff]
      refine ⟨fun i => by fin_cases i <;> simp [h], ?_, fun i j hadj => ?_⟩
      · simp [Fin.sum_univ_two, h]
      · fin_cases i <;> fin_cases j <;> simp_all [SimpleGraph.pathGraph_adj]⟩
  left_inv x := by
    have hx := mem_indPath_iff.mp x.2
    have hsum : x.1 0 + x.1 1 = 1 := by simpa [Fin.sum_univ_two] using hx.2.1
    apply Subtype.ext; ext i; fin_cases i <;> simp <;> linarith
  right_inv v := by
    apply Subtype.ext; ext i; fin_cases i
    simp; ring
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    have heq : (fun x : indPath 2 => EuclideanSpace.single (0 : Fin 1) (x.1 0 - x.1 1)) =
        fun x => (x.1 0 - x.1 1) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := by
      ext x i; fin_cases i; simp
    rw [heq]
    exact (((continuous_apply (0 : Fin 2)).comp continuous_subtype_val).sub
      ((continuous_apply (1 : Fin 2)).comp continuous_subtype_val)).smul continuous_const
  continuous_invFun := by
    refine Continuous.subtype_mk ?_ _
    refine continuous_pi fun i => ?_
    fin_cases i
    · change Continuous fun v : sphereS 0 => (1 + v.1 0) / 2
      exact (continuous_const.add ((EuclideanSpace.proj (0 : Fin 1)).continuous.comp continuous_subtype_val)).div_const 2
    · change Continuous fun v : sphereS 0 => (1 - v.1 0) / 2
      exact (continuous_const.sub ((EuclideanSpace.proj (0 : Fin 1)).continuous.comp continuous_subtype_val)).div_const 2

def indPathTwoPointed :
    PointedHomotopyEquiv (indPath 2) (indPathVertex 2 ⟨0, by omega⟩) (sphereS 0) (sphereBasePos 0) :=
  PointedHomotopyEquiv.ofHomeomorphEq indPathTwoHomeo (by
    apply Subtype.ext; ext i; fin_cases i; simp [indPathTwoHomeo, indPathVertex, sphereBasePos])

def indPathThreePointed :
    PointedHomotopyEquiv (indPath 3) (indPathVertex 3 ⟨0, by omega⟩) (sphereS 0) (sphereBasePos 0) := by
  have hx1_cases : ∀ x : indPath 3, x.1 1 = 0 ∨ (x.1 0 = 0 ∧ x.1 1 = 1 ∧ x.1 2 = 0) := fun x => by
    have hx := mem_indPath_iff.mp x.2
    have hsum : x.1 0 + x.1 1 + x.1 2 = 1 := by
      simpa [Fin.sum_univ_three] using hx.2.1
    by_cases h1 : x.1 1 = 0
    · exact Or.inl h1
    · right
      have h0 : x.1 0 = 0 :=
        (hx.2.2 0 1 (by simp [SimpleGraph.pathGraph_adj])).resolve_right h1
      have h2 : x.1 2 = 0 :=
        (hx.2.2 1 2 (by simp [SimpleGraph.pathGraph_adj])).resolve_left h1
      exact ⟨h0, by linarith, h2⟩
  let toF : C(indPath 3, sphereS 0) :=
    ⟨fun x => ⟨EuclideanSpace.single (0 : Fin 1) (1 - 2 * x.1 1), by
      rcases hx1_cases x with h | ⟨_, h, _⟩
      · simp [sphereS, h]
      · simp [sphereS, h]; norm_num⟩,
      by
        refine Continuous.subtype_mk ?_ _
        have heq : (fun x : indPath 3 => EuclideanSpace.single (0 : Fin 1) (1 - 2 * x.1 1)) =
            fun x => (1 - 2 * x.1 1) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := by
          ext x i; fin_cases i; simp
        rw [heq]
        exact (continuous_const.sub (continuous_const.mul ((continuous_apply (1 : Fin 3)).comp continuous_subtype_val))).smul
          continuous_const⟩
  let invF : C(sphereS 0, indPath 3) :=
    ⟨fun v => ⟨![(1 + v.1 0) / 2, (1 - v.1 0) / 2, 0], by
      have hv : ‖v.1‖ = 1 := by simpa [sphereS, Metric.mem_sphere, dist_zero_right] using v.2
      have hsq : (v.1 0) ^ 2 = 1 := by
        have := congrArg (fun r => r ^ 2) hv
        rw [EuclideanSpace.norm_sq_eq] at this
        simpa [Fin.sum_univ_one] using this
      rw [mem_indPath_iff]
      rcases sq_eq_one_iff.mp hsq with h | h
      · refine ⟨fun i => by fin_cases i <;> simp [h], ?_, fun i j hadj => ?_⟩
        · simp [Fin.sum_univ_three, h]
        · fin_cases i <;> fin_cases j <;> simp_all [SimpleGraph.pathGraph_adj]
      · refine ⟨fun i => by fin_cases i <;> simp [h], ?_, fun i j hadj => ?_⟩
        · simp [Fin.sum_univ_three, h]
        · fin_cases i <;> fin_cases j <;> simp_all [SimpleGraph.pathGraph_adj]⟩,
      by
        refine Continuous.subtype_mk ?_ _
        refine continuous_pi fun i => ?_
        fin_cases i
        · change Continuous fun v : sphereS 0 => (1 + v.1 0) / 2
          exact (continuous_const.add ((EuclideanSpace.proj (0 : Fin 1)).continuous.comp continuous_subtype_val)).div_const 2
        · change Continuous fun v : sphereS 0 => (1 - v.1 0) / 2
          exact (continuous_const.sub ((EuclideanSpace.proj (0 : Fin 1)).continuous.comp continuous_subtype_val)).div_const 2
        · change Continuous fun _ : sphereS 0 => (0 : ℝ)
          exact continuous_const⟩
  have hcomp_right : toF.comp invF = ContinuousMap.id (sphereS 0) := by
    ext v i; fin_cases i
    change 1 - 2 * ((1 - v.1 0) / 2) = v.1 0
    ring
  refine {
    toFun := toF
    invFun := invF
    map_base := by
      apply Subtype.ext; ext i; fin_cases i
      simp [toF, indPathVertex, sphereBasePos]
    inv_base := by
      apply Subtype.ext; ext i; fin_cases i <;>
        simp [invF, indPathVertex, sphereBasePos]
    left_inv := {
      toFun := fun p => ⟨fun k => (1 - (p.1 : ℝ)) * (invF (toF p.2)).1 k + (p.1 : ℝ) * p.2.1 k, by
        have hx := mem_indPath_iff.mp p.2.2
        have hgf := mem_indPath_iff.mp (invF (toF p.2)).2
        have ht0 : 0 ≤ (p.1 : ℝ) := p.1.2.1
        have ht1 : 0 ≤ 1 - (p.1 : ℝ) := sub_nonneg.mpr p.1.2.2
        rw [mem_indPath_iff]
        refine ⟨fun k => add_nonneg (mul_nonneg ht1 (hgf.1 k)) (mul_nonneg ht0 (hx.1 k)), ?_, ?_⟩
        · rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hgf.2.1, hx.2.1]
          ring
        · intro i j hadj
          rcases hx1_cases p.2 with h1 | ⟨h0, h1, h2⟩
          · have hgf1 : (invF (toF p.2)).1 1 = 0 := by simp [invF, toF, h1]
            fin_cases i <;> fin_cases j <;> simp_all [SimpleGraph.pathGraph_adj]
          · have hgf0 : (invF (toF p.2)).1 0 = 0 := by simp [invF, toF, h1]; norm_num
            have hgf2 : (invF (toF p.2)).1 2 = 0 := by simp [invF, toF, h1]
            fin_cases i <;> fin_cases j <;> simp_all [SimpleGraph.pathGraph_adj]⟩
      continuous_toFun := by
        refine Continuous.subtype_mk ?_ _
        refine continuous_pi fun k => ?_
        exact ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
            ((continuous_apply k).comp (continuous_subtype_val.comp ((invF.comp toF).continuous.comp continuous_snd)))).add
          ((continuous_subtype_val.comp continuous_fst).mul
            ((continuous_apply k).comp (continuous_subtype_val.comp continuous_snd)))
      map_zero_left := fun x => by apply Subtype.ext; ext k; simp
      map_one_left := fun x => by apply Subtype.ext; ext k; simp
      prop' := fun t x hx => by
        rw [Set.mem_singleton_iff.mp hx]
        apply Subtype.ext; ext k
        have hfix : (invF (toF (indPathVertex 3 ⟨0, by omega⟩))).1 k = (indPathVertex 3 ⟨0, by omega⟩).1 k := by
          fin_cases k <;> simp [invF, toF, indPathVertex]
        change (1 - (t : ℝ)) * (invF (toF (indPathVertex 3 ⟨0, by omega⟩))).1 k +
          (t : ℝ) * (indPathVertex 3 ⟨0, by omega⟩).1 k = (invF (toF (indPathVertex 3 ⟨0, by omega⟩))).1 k
        rw [hfix]; ring
    }
    right_inv := by
      rw [hcomp_right]
      exact ContinuousMap.HomotopyRel.refl _ _
  }

/-! ## Inductive strong deformation retraction `indPath t ≃ₕ_* indPathJoin 2 (t - 3)` (`t ≥ 4`) -/

def indPathStepPointed (t : ℕ) (ht : 4 ≤ t) :
    PointedHomotopyEquiv
      (indPath t) (indPathVertex t ⟨0, by omega⟩)
      (indPathJoin 2 (t - 3)) (indPathJoinInr 2 (t - 3) ⟨0, by omega⟩) := by
  let idxA : Fin t := ⟨t - 3, by omega⟩
  let idxB : Fin t := ⟨t - 2, by omega⟩
  let idxC : Fin t := ⟨t - 1, by omega⟩
  let toFunRaw : (Fin t → ℝ) → (Fin 2 ⊕ Fin (t - 3) → ℝ) := fun x w =>
    match w with
    | Sum.inl ⟨0, _⟩ => x idxB
    | Sum.inl ⟨1, _⟩ => x idxC + x idxA
    | Sum.inr i => x ⟨i.1, by omega⟩
  let invFunRaw : (Fin 2 ⊕ Fin (t - 3) → ℝ) → (Fin t → ℝ) := fun y k =>
    if h : k.1 < t - 3 then y (Sum.inr ⟨k.1, h⟩)
    else if k.1 = t - 3 then 0
    else if k.1 = t - 2 then y (Sum.inl 0)
    else y (Sum.inl 1)
  have hsum_split : ∀ x : Fin t → ℝ,
      ∑ k : Fin t, x k = (∑ i : Fin (t - 3), x ⟨i.1, by omega⟩) + x idxA + x idxB + x idxC := by
    intro x
    have hsplit : ∀ m : ℕ, (hm : m ≤ t) →
        ∑ k : Fin t, (if k.1 < m then x k else 0) = ∑ i : Fin m, x ⟨i.1, by omega⟩ := by
      intro m hm
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Fin.sum_univ_castSucc]
        simp only [Fin.val_castSucc, Fin.val_last]
        rw [← ih (by omega)]
        have hstep : ∀ k : Fin t, (if k.1 < m + 1 then x k else 0) =
            (if k.1 < m then x k else 0) + (if k = ⟨m, by omega⟩ then x k else 0) := by
          intro k
          by_cases hlt : k.1 < m
          · have hne : k ≠ ⟨m, by omega⟩ := fun h => by
              have := congrArg Fin.val h; simp at this; omega
            simp [hlt, hne, show k.1 < m + 1 by omega]
          · by_cases heq : k = ⟨m, by omega⟩
            · simp [heq]
            · have hgt : ¬ k.1 < m + 1 := by
                have : k.1 ≠ m := fun h => heq (Fin.ext h)
                omega
              simp [hlt, heq, hgt]
        simp_rw [hstep, Finset.sum_add_distrib]
        simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hfull : ∑ k : Fin t, x k =
        (∑ k : Fin t, if k.1 < t - 3 then x k else 0) +
        (∑ k : Fin t, if k = idxA then x k else 0) +
        (∑ k : Fin t, if k = idxB then x k else 0) +
        (∑ k : Fin t, if k = idxC then x k else 0) := by
      simp only [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hk := k.isLt
      by_cases h1 : k.1 < t - 3
      · have ha : k ≠ idxA := fun h => by have := congrArg Fin.val h; simp [idxA] at this; omega
        have hb : k ≠ idxB := fun h => by have := congrArg Fin.val h; simp [idxB] at this; omega
        have hc : k ≠ idxC := fun h => by have := congrArg Fin.val h; simp [idxC] at this; omega
        simp [h1, ha, hb, hc]
      · by_cases h2 : k = idxA
        · have h1' : ¬ idxA.1 < t - 3 := by simp [idxA]
          have hb : idxA ≠ idxB := fun h => by have := congrArg Fin.val h; simp [idxA, idxB] at this; omega
          have hc : idxA ≠ idxC := fun h => by have := congrArg Fin.val h; simp [idxA, idxC] at this; omega
          rw [h2]; simp [h1', hb, hc]
        · by_cases h3 : k = idxB
          · have h1' : ¬ idxB.1 < t - 3 := by simp [idxB]; omega
            have ha : idxB ≠ idxA := fun h => by have := congrArg Fin.val h; simp [idxA, idxB] at this; omega
            have hc : idxB ≠ idxC := fun h => by have := congrArg Fin.val h; simp [idxB, idxC] at this; omega
            rw [h3]; simp [h1', ha, hc]
          · have h4 : k = idxC := by
              apply Fin.ext
              have ha : k.1 ≠ t - 3 := fun h => h2 (Fin.ext h)
              have hb : k.1 ≠ t - 2 := fun h => h3 (Fin.ext h)
              simp only [idxC]; omega
            have h1' : ¬ idxC.1 < t - 3 := by simp [idxC]; omega
            have ha : idxC ≠ idxA := fun h => by have := congrArg Fin.val h; simp [idxA, idxC] at this; omega
            have hb : idxC ≠ idxB := fun h => by have := congrArg Fin.val h; simp [idxB, idxC] at this; omega
            rw [h4]; simp [h1', ha, hb]
    rw [hfull, hsplit (t - 3) (by omega)]
    simp
  let toF : C(indPath t, indPathJoin 2 (t - 3)) :=
    ⟨fun x => ⟨toFunRaw x.1, by
      have hx := mem_indPath_iff.mp x.2
      rw [mem_indPathJoin_iff]
      refine ⟨?_, ?_, ?_, ?_⟩
      · rintro (i | j)
        · fin_cases i
          · exact hx.1 idxB
          · exact add_nonneg (hx.1 idxC) (hx.1 idxA)
        · exact hx.1 ⟨j.1, by omega⟩
      · have hs := hsum_split x.1
        simp only [Fin.sum_univ_two, toFunRaw]
        linarith [hx.2.1, hs]
      · intro i₁ i₂ hadj
        have hBC : x.1 idxB = 0 ∨ x.1 idxC = 0 :=
          hx.2.2 idxB idxC (by rw [SimpleGraph.pathGraph_adj]; left; simp [idxB, idxC]; omega)
        have hAB : x.1 idxA = 0 ∨ x.1 idxB = 0 :=
          hx.2.2 idxA idxB (by rw [SimpleGraph.pathGraph_adj]; left; simp [idxA, idxB]; omega)
        fin_cases i₁ <;> fin_cases i₂
        · simp at hadj
        · rcases hAB with hA | hB
          · rcases hBC with hB' | hC
            · left; exact hB'
            · right; change x.1 idxC + x.1 idxA = 0; linarith
          · left; exact hB
        · rcases hAB with hA | hB
          · rcases hBC with hB' | hC
            · right; exact hB'
            · left; change x.1 idxC + x.1 idxA = 0; linarith
          · right; exact hB
        · simp at hadj
      · intro j₁ j₂ hadj
        apply hx.2.2 ⟨j₁.1, by omega⟩ ⟨j₂.1, by omega⟩
        simpa [SimpleGraph.pathGraph_adj] using hadj⟩,
      by
        refine Continuous.subtype_mk ?_ _
        refine continuous_pi fun w => ?_
        rcases w with i | j
        · fin_cases i
          · exact (continuous_apply idxB).comp continuous_subtype_val
          · exact ((continuous_apply idxC).comp continuous_subtype_val).add
              ((continuous_apply idxA).comp continuous_subtype_val)
        · exact (continuous_apply (⟨j.1, by omega⟩ : Fin t)).comp continuous_subtype_val⟩
  let invF : C(indPathJoin 2 (t - 3), indPath t) :=
    ⟨fun y => ⟨invFunRaw y.1, by
      have hy := mem_indPathJoin_iff.mp y.2
      rw [mem_indPath_iff]
      refine ⟨?_, ?_, ?_⟩
      · intro k
        dsimp only [invFunRaw]
        split_ifs
        · exact hy.1 _
        · exact le_rfl
        · exact hy.1 _
        · exact hy.1 _
      · rw [hsum_split (invFunRaw y.1)]
        have h1 : ∀ i : Fin (t - 3), invFunRaw y.1 ⟨i.1, by omega⟩ = y.1 (Sum.inr i) := fun i => by
          simp [invFunRaw, i.isLt]
        have hA : invFunRaw y.1 idxA = 0 := by simp [invFunRaw, idxA]
        have hB : invFunRaw y.1 idxB = y.1 (Sum.inl 0) := by
          have hlt : ¬ (t - 2 < t - 3) := by omega
          have hne : t - 2 ≠ t - 3 := by omega
          simp [invFunRaw, idxB, hlt, hne]
        have hC : invFunRaw y.1 idxC = y.1 (Sum.inl 1) := by
          have hlt : ¬ (t - 1 < t - 3) := by omega
          have hne1 : t - 1 ≠ t - 3 := by omega
          have hne2 : t - 1 ≠ t - 2 := by omega
          simp [invFunRaw, idxC, hlt, hne1, hne2]
        simp_rw [h1]
        rw [hA, hB, hC]
        have hsum2 : ∑ i : Fin 2, y.1 (Sum.inl i) = y.1 (Sum.inl 0) + y.1 (Sum.inl 1) :=
          Fin.sum_univ_two _
        linarith [hy.2.1, hsum2]
      · intro k₁ k₂ hadj
        rw [SimpleGraph.pathGraph_adj] at hadj
        have hk1 := k₁.isLt; have hk2 := k₂.isLt
        by_cases h1 : k₁.1 < t - 3
        · by_cases h2 : k₂.1 < t - 3
          · simp only [invFunRaw, h1, h2, ↓reduceDIte]
            apply hy.2.2.2 ⟨k₁.1, h1⟩ ⟨k₂.1, h2⟩
            simpa [SimpleGraph.pathGraph_adj] using hadj
          · right
            have : k₂.1 = t - 3 := by omega
            simp [invFunRaw, this]
        · by_cases h1eq : k₁.1 = t - 3
          · left; simp [invFunRaw, h1eq]
          · by_cases h2eq : k₂.1 = t - 3
            · right
              have h2lt : ¬ k₂.1 < t - 3 := by omega
              dsimp only [invFunRaw]
              rw [dite_eq_right_of_eq_false (eq_false h2lt), ite_eq_left_iff.mpr (fun h => absurd h2eq h)]
            · have h01 : y.1 (Sum.inl 0) = 0 ∨ y.1 (Sum.inl 1) = 0 :=
                hy.2.2.1 0 1 (by simp [SimpleGraph.pathGraph_adj])
              have h2lt : ¬ k₂.1 < t - 3 := by omega
              by_cases h1B : k₁.1 = t - 2
              · have h2C : k₂.1 = t - 1 := by omega
                have h2neB : k₂.1 ≠ t - 2 := by omega
                have heq1 : invFunRaw y.1 k₁ = y.1 (Sum.inl 0) := by
                  dsimp only [invFunRaw]
                  rw [dite_eq_right_of_eq_false (eq_false h1),
                    ite_eq_right_iff.mpr (fun h => absurd h h1eq),
                    ite_eq_left_iff.mpr (fun h => absurd h1B h)]
                have heq2 : invFunRaw y.1 k₂ = y.1 (Sum.inl 1) := by
                  dsimp only [invFunRaw]
                  rw [dite_eq_right_of_eq_false (eq_false h2lt),
                    ite_eq_right_iff.mpr (fun h => absurd h h2eq),
                    ite_eq_right_iff.mpr (fun h => absurd h h2neB)]
                rw [heq1, heq2]; exact h01
              · have h1C : k₁.1 = t - 1 := by omega
                have h2B : k₂.1 = t - 2 := by omega
                have heq1 : invFunRaw y.1 k₁ = y.1 (Sum.inl 1) := by
                  dsimp only [invFunRaw]
                  rw [dite_eq_right_of_eq_false (eq_false h1),
                    ite_eq_right_iff.mpr (fun h => absurd h h1eq),
                    ite_eq_right_iff.mpr (fun h => absurd h h1B)]
                have heq2 : invFunRaw y.1 k₂ = y.1 (Sum.inl 0) := by
                  dsimp only [invFunRaw]
                  rw [dite_eq_right_of_eq_false (eq_false h2lt),
                    ite_eq_right_iff.mpr (fun h => absurd h h2eq),
                    ite_eq_left_iff.mpr (fun h => absurd h2B h)]
                rw [heq1, heq2]; exact h01.symm⟩,
      by
        refine Continuous.subtype_mk ?_ _
        refine continuous_pi fun k => ?_
        dsimp only [invFunRaw]
        split_ifs
        · exact (continuous_apply _).comp continuous_subtype_val
        · exact continuous_const
        · exact (continuous_apply _).comp continuous_subtype_val
        · exact (continuous_apply _).comp continuous_subtype_val⟩
  have hcomp_right : toF.comp invF = ContinuousMap.id (indPathJoin 2 (t - 3)) := by
    ext y w
    rcases w with i | j
    · fin_cases i
      · change invFunRaw y.1 idxB = y.1 (Sum.inl 0)
        have hlt : ¬ (t - 2 < t - 3) := by omega
        have hne : t - 2 ≠ t - 3 := by omega
        simp [invFunRaw, idxB, hlt, hne]
      · change invFunRaw y.1 idxC + invFunRaw y.1 idxA = y.1 (Sum.inl 1)
        have hltC : ¬ (t - 1 < t - 3) := by omega
        have hneC1 : t - 1 ≠ t - 3 := by omega
        have hneC2 : t - 1 ≠ t - 2 := by omega
        simp [invFunRaw, idxA, idxC, hltC, hneC1, hneC2]
    · change invFunRaw y.1 ⟨j.1, by omega⟩ = y.1 (Sum.inr j)
      simp [invFunRaw, j.isLt]
  have hmap_base : toF (indPathVertex t ⟨0, by omega⟩) = indPathJoinInr 2 (t - 3) ⟨0, by omega⟩ := by
    apply Subtype.ext; ext w
    rcases w with i | j
    · fin_cases i
      · change (indPathVertex t ⟨0, by omega⟩).1 idxB = 0
        simp [indPathVertex, idxB, Fin.ext_iff]; omega
      · change (indPathVertex t ⟨0, by omega⟩).1 idxC + (indPathVertex t ⟨0, by omega⟩).1 idxA = 0
        have hC : idxC ≠ ⟨0, by omega⟩ := by intro h; have := congrArg Fin.val h; simp [idxC] at this; omega
        have hA : idxA ≠ ⟨0, by omega⟩ := by intro h; have := congrArg Fin.val h; simp [idxA] at this; omega
        simp [indPathVertex, hC, hA]
    · change (if (⟨j.1, by omega⟩ : Fin t) = ⟨0, by omega⟩ then (1 : ℝ) else 0) =
        if j = ⟨0, by omega⟩ then 1 else 0
      have : (⟨j.1, by omega⟩ : Fin t) = ⟨0, by omega⟩ ↔ j = ⟨0, by omega⟩ := by
        simp [Fin.ext_iff]
      simp [this]
  have hinv_base : invF (indPathJoinInr 2 (t - 3) ⟨0, by omega⟩) = indPathVertex t ⟨0, by omega⟩ := by
    apply Subtype.ext; ext k
    change invFunRaw (indPathJoinInr 2 (t - 3) ⟨0, by omega⟩).1 k = (indPathVertex t ⟨0, by omega⟩).1 k
    dsimp only [invFunRaw]
    by_cases hlt : k.1 < t - 3
    · rw [dite_eq_left_of_eq_true (eq_true hlt)]
      change (if (⟨k.1, hlt⟩ : Fin (t - 3)) = ⟨0, by omega⟩ then (1 : ℝ) else 0) =
        if k = ⟨0, by omega⟩ then 1 else 0
      have : (⟨k.1, hlt⟩ : Fin (t - 3)) = ⟨0, by omega⟩ ↔ k = ⟨0, by omega⟩ := by
        simp [Fin.ext_iff]
      simp [this]
    · rw [dite_eq_right_of_eq_false (eq_false hlt)]
      have hk0 : k ≠ ⟨0, by omega⟩ := fun h => by
        have := congrArg Fin.val h; simp at this; omega
      split_ifs <;> simp [indPathVertex, hk0, indPathJoinInr]
  refine {
    toFun := toF
    invFun := invF
    map_base := hmap_base
    inv_base := hinv_base
    left_inv := {
      toFun := fun p => ⟨fun k => (1 - (p.1 : ℝ)) * (invF (toF p.2)).1 k + (p.1 : ℝ) * p.2.1 k, by
        have hx := mem_indPath_iff.mp p.2.2
        have hgf := mem_indPath_iff.mp (invF (toF p.2)).2
        have ht0 : 0 ≤ (p.1 : ℝ) := p.1.2.1
        have ht1 : 0 ≤ 1 - (p.1 : ℝ) := sub_nonneg.mpr p.1.2.2
        rw [mem_indPath_iff]
        refine ⟨fun k => add_nonneg (mul_nonneg ht1 (hgf.1 k)) (mul_nonneg ht0 (hx.1 k)), ?_, ?_⟩
        · rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hgf.2.1, hx.2.1]
          ring
        · have hcoord : ∀ k : Fin t, k ≠ idxC →
              (invF (toF p.2)).1 k = 0 ∨ (invF (toF p.2)).1 k = p.2.1 k := fun k hkC => by
            change invFunRaw (toFunRaw p.2.1) k = 0 ∨ invFunRaw (toFunRaw p.2.1) k = p.2.1 k
            dsimp only [invFunRaw]
            by_cases h1 : k.1 < t - 3
            · right; rw [dite_eq_left_of_eq_true (eq_true h1)]
            · rw [dite_eq_right_of_eq_false (eq_false h1)]
              by_cases h2 : k.1 = t - 3
              · left; simp [h2]
              · right
                have h3 : k.1 = t - 2 := by
                  have hk := k.isLt
                  have : k.1 ≠ t - 1 := fun h => hkC (Fin.ext h)
                  omega
                have hB : k = idxB := Fin.ext h3
                rw [ite_eq_right_iff.mpr (fun h => absurd h h2),
                  ite_eq_left_iff.mpr (fun h => absurd h3 h), hB]
          have hgf_C : (invF (toF p.2)).1 idxC = p.2.1 idxC + p.2.1 idxA := by
            change invFunRaw (toFunRaw p.2.1) idxC = p.2.1 idxC + p.2.1 idxA
            have hlt : ¬ (t - 1 < t - 3) := by omega
            have hne1 : t - 1 ≠ t - 3 := by omega
            have hne2 : t - 1 ≠ t - 2 := by omega
            simp [invFunRaw, idxC, hlt, hne1, hne2, toFunRaw]
          intro k₁ k₂ hadj
          by_cases h1C : k₁ = idxC
          · subst h1C
            have h2B : k₂ = idxB := by
              rw [SimpleGraph.pathGraph_adj] at hadj
              have := k₂.isLt; apply Fin.ext; simp [idxB, idxC] at hadj ⊢; omega
            subst h2B
            rcases hx.2.2 idxB idxC hadj.symm with hB0 | hC0
            · right
              rcases hcoord idxB (by intro h; have := congrArg Fin.val h; simp [idxB, idxC] at this; omega) with h | h <;>
                simp [h, hB0]
            · rcases hx.2.2 idxA idxB (by rw [SimpleGraph.pathGraph_adj]; left; simp [idxA, idxB]; omega) with hA0 | hB0
              · left; rw [hgf_C, hC0, hA0]; ring
              · right
                rcases hcoord idxB (by intro h; have := congrArg Fin.val h; simp [idxB, idxC] at this; omega) with h | h <;>
                  simp [h, hB0]
          · by_cases h2C : k₂ = idxC
            · subst h2C
              have h1B : k₁ = idxB := by
                rw [SimpleGraph.pathGraph_adj] at hadj
                have := k₁.isLt; apply Fin.ext; simp [idxB, idxC] at hadj ⊢; omega
              subst h1B
              rcases hx.2.2 idxB idxC hadj with hB0 | hC0
              · left
                rcases hcoord idxB h1C with h | h <;> simp [h, hB0]
              · rcases hx.2.2 idxA idxB (by rw [SimpleGraph.pathGraph_adj]; left; simp [idxA, idxB]; omega) with hA0 | hB0
                · right; rw [hgf_C, hC0, hA0]; ring
                · left
                  rcases hcoord idxB h1C with h | h <;> simp [h, hB0]
            · rcases hx.2.2 k₁ k₂ hadj with h10 | h20
              · left
                rcases hcoord k₁ h1C with h | h <;> simp [h, h10]
              · right
                rcases hcoord k₂ h2C with h | h <;> simp [h, h20]⟩
      continuous_toFun := by
        refine Continuous.subtype_mk ?_ _
        refine continuous_pi fun k => ?_
        exact ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
            ((continuous_apply k).comp (continuous_subtype_val.comp ((invF.comp toF).continuous.comp continuous_snd)))).add
          ((continuous_subtype_val.comp continuous_fst).mul
            ((continuous_apply k).comp (continuous_subtype_val.comp continuous_snd)))
      map_zero_left := fun x => by apply Subtype.ext; ext k; simp
      map_one_left := fun x => by apply Subtype.ext; ext k; simp
      prop' := fun s x hx => by
        rw [Set.mem_singleton_iff.mp hx]
        apply Subtype.ext; ext k
        have hfix : (invF (toF (indPathVertex t ⟨0, by omega⟩))).1 k =
            (indPathVertex t ⟨0, by omega⟩).1 k := by
          rw [hmap_base, hinv_base]
        change (1 - (s : ℝ)) * (invF (toF (indPathVertex t ⟨0, by omega⟩))).1 k +
          (s : ℝ) * (indPathVertex t ⟨0, by omega⟩).1 k = (invF (toF (indPathVertex t ⟨0, by omega⟩))).1 k
        rw [hfix]; ring
    }
    right_inv := by
      rw [hcomp_right]
      exact ContinuousMap.HomotopyRel.refl _ _
  }

/-! ## Join lemmas for `indPathJoin a b` (strictly pointed!) -/

/-- Left weight `s(z) = ∑ i, z (inl i)` of a point in `indPathJoin a b`. -/
def joinWeightL {a b : ℕ} (z : indPathJoin a b) : ℝ := ∑ i : Fin a, z.1 (Sum.inl i)

/-- Right weight `t(z) = ∑ j, z (inr j)` of a point in `indPathJoin a b`. -/
def joinWeightR {a b : ℕ} (z : indPathJoin a b) : ℝ := ∑ j : Fin b, z.1 (Sum.inr j)

lemma joinWeightL_nonneg {a b : ℕ} (z : indPathJoin a b) : 0 ≤ joinWeightL z :=
  Finset.sum_nonneg fun i _ => (mem_indPathJoin_iff.mp z.2).1 (Sum.inl i)

lemma joinWeightR_nonneg {a b : ℕ} (z : indPathJoin a b) : 0 ≤ joinWeightR z :=
  Finset.sum_nonneg fun j _ => (mem_indPathJoin_iff.mp z.2).1 (Sum.inr j)

lemma joinWeightL_add_joinWeightR {a b : ℕ} (z : indPathJoin a b) :
    joinWeightL z + joinWeightR z = 1 :=
  (mem_indPathJoin_iff.mp z.2).2.1

lemma continuous_joinWeightL (a b : ℕ) : Continuous (joinWeightL (a := a) (b := b)) :=
  continuous_finsetSum _ fun i _ => (continuous_apply (Sum.inl i)).comp continuous_subtype_val

lemma continuous_joinWeightR (a b : ℕ) : Continuous (joinWeightR (a := a) (b := b)) :=
  continuous_finsetSum _ fun j _ => (continuous_apply (Sum.inr j)).comp continuous_subtype_val

/-- Normalized left component `z_L / s(z) ∈ indPath a` whenever `joinWeightL z > 0`. -/
def joinNormL {a b : ℕ} (z : {z : indPathJoin a b // 0 < joinWeightL z}) : indPath a :=
  ⟨fun i => z.1.1 (Sum.inl i) / joinWeightL z.1, by
    have hz := mem_indPathJoin_iff.mp z.1.2
    have hs : 0 < joinWeightL z.1 := z.2
    rw [mem_indPath_iff]
    refine ⟨fun i => div_nonneg (hz.1 (Sum.inl i)) (le_of_lt hs), ?_, fun i₁ i₂ hadj => ?_⟩
    · rw [← Finset.sum_div]
      exact div_self (ne_of_gt hs)
    · rcases hz.2.2.1 i₁ i₂ hadj with h | h
      · left; simp [h]
      · right; simp [h]⟩

/-- Normalized right component `z_R / t(z) ∈ indPath b` whenever `joinWeightR z > 0`. -/
def joinNormR {a b : ℕ} (z : {z : indPathJoin a b // 0 < joinWeightR z}) : indPath b :=
  ⟨fun j => z.1.1 (Sum.inr j) / joinWeightR z.1, by
    have hz := mem_indPathJoin_iff.mp z.1.2
    have ht : 0 < joinWeightR z.1 := z.2
    rw [mem_indPath_iff]
    refine ⟨fun j => div_nonneg (hz.1 (Sum.inr j)) (le_of_lt ht), ?_, fun j₁ j₂ hadj => ?_⟩
    · rw [← Finset.sum_div]
      exact div_self (ne_of_gt ht)
    · rcases hz.2.2.2 j₁ j₂ hadj with h | h
      · left; simp [h]
      · right; simp [h]⟩

lemma continuous_joinNormL (a b : ℕ) : Continuous (joinNormL (a := a) (b := b)) := by
  refine Continuous.subtype_mk ?_ _
  refine continuous_pi fun i => Continuous.div
    ((continuous_apply (Sum.inl i)).comp (continuous_subtype_val.comp continuous_subtype_val))
    ((continuous_joinWeightL a b).comp continuous_subtype_val)
    (fun z => ne_of_gt z.2)

lemma continuous_joinNormR (a b : ℕ) : Continuous (joinNormR (a := a) (b := b)) := by
  refine Continuous.subtype_mk ?_ _
  refine continuous_pi fun j => Continuous.div
    ((continuous_apply (Sum.inr j)).comp (continuous_subtype_val.comp continuous_subtype_val))
    ((continuous_joinWeightR a b).comp continuous_subtype_val)
    (fun z => ne_of_gt z.2)

/-- Helper: concatenate two Euclidean vectors `(vR : ℝ^{db+1}, vL : ℝ^{da+1})` into `ℝ^{da+db+2}`. -/
def joinEuclid {da db : ℕ} (vR : EuclideanSpace ℝ (Fin (db + 1)))
    (vL : EuclideanSpace ℝ (Fin (da + 1))) : EuclideanSpace ℝ (Fin (da + db + 1 + 1)) :=
  WithLp.toLp 2 fun k =>
    if h : k.1 < db + 1 then vR ⟨k.1, h⟩ else vL ⟨k.1 - (db + 1), by omega⟩

def projEuclidR {da db : ℕ} (v : EuclideanSpace ℝ (Fin (da + db + 1 + 1))) :
    EuclideanSpace ℝ (Fin (db + 1)) :=
  WithLp.toLp 2 fun i => v ⟨i.1, by omega⟩

def projEuclidL {da db : ℕ} (v : EuclideanSpace ℝ (Fin (da + db + 1 + 1))) :
    EuclideanSpace ℝ (Fin (da + 1)) :=
  WithLp.toLp 2 fun i => v ⟨i.1 + (db + 1), by omega⟩

lemma continuous_joinEuclid (da db : ℕ) :
    Continuous (fun p : EuclideanSpace ℝ (Fin (db + 1)) × EuclideanSpace ℝ (Fin (da + 1)) =>
      joinEuclid p.1 p.2) := by
  refine (EuclideanSpace.equiv (Fin (da + db + 1 + 1)) ℝ).symm.continuous.comp (continuous_pi fun k => ?_)
  dsimp only [joinEuclid]
  split_ifs
  · exact (EuclideanSpace.proj _).continuous.comp continuous_fst
  · exact (EuclideanSpace.proj _).continuous.comp continuous_snd

lemma continuous_projEuclidR (da db : ℕ) :
    Continuous (projEuclidR (da := da) (db := db)) :=
  (EuclideanSpace.equiv (Fin (db + 1)) ℝ).symm.continuous.comp
    (continuous_pi fun i => (EuclideanSpace.proj (⟨i.1, by omega⟩ : Fin (da + db + 1 + 1))).continuous)

lemma continuous_projEuclidL (da db : ℕ) :
    Continuous (projEuclidL (da := da) (db := db)) :=
  (EuclideanSpace.equiv (Fin (da + 1)) ℝ).symm.continuous.comp
    (continuous_pi fun i => (EuclideanSpace.proj (⟨i.1 + (db + 1), by omega⟩ : Fin (da + db + 1 + 1))).continuous)

lemma projEuclidR_joinEuclid {da db : ℕ} (vR : EuclideanSpace ℝ (Fin (db + 1)))
    (vL : EuclideanSpace ℝ (Fin (da + 1))) : projEuclidR (joinEuclid vR vL) = vR := by
  ext i
  change (if h : i.1 < db + 1 then vR ⟨i.1, h⟩ else vL ⟨i.1 - (db + 1), by omega⟩) = vR i
  rw [dite_eq_left_of_eq_true (eq_true i.isLt)]

lemma projEuclidL_joinEuclid {da db : ℕ} (vR : EuclideanSpace ℝ (Fin (db + 1)))
    (vL : EuclideanSpace ℝ (Fin (da + 1))) : projEuclidL (joinEuclid vR vL) = vL := by
  ext i
  have hlt : ¬ (i.1 + (db + 1) < db + 1) := by omega
  change (if h : i.1 + (db + 1) < db + 1 then vR ⟨i.1 + (db + 1), h⟩ else vL ⟨i.1 + (db + 1) - (db + 1), by omega⟩) = vL i
  rw [dite_eq_right_of_eq_false (eq_false hlt)]
  exact congrArg (fun k => vL k) (Fin.ext (by simp))

lemma joinEuclid_proj {da db : ℕ} (v : EuclideanSpace ℝ (Fin (da + db + 1 + 1))) :
    joinEuclid (projEuclidR v) (projEuclidL v) = v := by
  ext k
  change (if h : k.1 < db + 1 then v ⟨k.1, by omega⟩ else v ⟨k.1 - (db + 1) + (db + 1), by omega⟩) = v k
  by_cases h : k.1 < db + 1
  · rw [dite_eq_left_of_eq_true (eq_true h)]
  · rw [dite_eq_right_of_eq_false (eq_false h)]
    exact congrArg (fun j => v j) (Fin.ext (by simp; omega))

lemma joinEuclid_norm_sq {da db : ℕ} (vR : EuclideanSpace ℝ (Fin (db + 1)))
    (vL : EuclideanSpace ℝ (Fin (da + 1))) :
    ‖joinEuclid vR vL‖ ^ 2 = ‖vR‖ ^ 2 + ‖vL‖ ^ 2 := by
  have hdim : (db + 1) + (da + 1) = da + db + 1 + 1 := by omega
  let e : Fin (db + 1) ⊕ Fin (da + 1) ≃ Fin (da + db + 1 + 1) :=
    finSumFinEquiv.trans (finCongr hdim)
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  rw [← Equiv.sum_comp e, Fintype.sum_sum_type]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    have hi : (e (Sum.inl i)).1 = i.1 := by simp [e]
    have hlt : (e (Sum.inl i)).1 < db + 1 := by rw [hi]; exact i.isLt
    have hval : (joinEuclid vR vL) (e (Sum.inl i)) = vR i := by
      change (if h : (e (Sum.inl i)).1 < db + 1 then vR ⟨(e (Sum.inl i)).1, h⟩ else _) = vR i
      rw [dite_eq_left_of_eq_true (eq_true hlt)]
      exact congrArg (fun j => vR j) (Fin.ext hi)
    rw [hval]
  · refine Finset.sum_congr rfl fun i _ => ?_
    have hi : (e (Sum.inr i)).1 = db + 1 + i.1 := by simp [e]
    have hlt : ¬ (e (Sum.inr i)).1 < db + 1 := by rw [hi]; omega
    have hval : (joinEuclid vR vL) (e (Sum.inr i)) = vL i := by
      change (if h : (e (Sum.inr i)).1 < db + 1 then _ else vL ⟨(e (Sum.inr i)).1 - (db + 1), by omega⟩) = vL i
      rw [dite_eq_right_of_eq_false (eq_false hlt)]
      exact congrArg (fun j => vL j) (Fin.ext (by simp [hi]))
    rw [hval]

lemma projEuclid_norm_sq_add {da db : ℕ} (v : EuclideanSpace ℝ (Fin (da + db + 1 + 1))) :
    ‖projEuclidR v‖ ^ 2 + ‖projEuclidL v‖ ^ 2 = ‖v‖ ^ 2 := by
  rw [← joinEuclid_norm_sq, joinEuclid_proj]

/-- Join of two spheres (strictly pointed at `indPathJoinInr a b ⟨0, hb⟩ ↔ sphereBasePos (da + db + 1)`). -/
def indPathJoinSpherePointed {a b da db : ℕ} (hb : 0 < b)
    (ea : indPath a ≃ₕ sphereS da)
    (eb : PointedHomotopyEquiv (indPath b) (indPathVertex b ⟨0, hb⟩) (sphereS db) (sphereBasePos db)) :
    PointedHomotopyEquiv
      (indPathJoin a b) (indPathJoinInr a b ⟨0, hb⟩)
      (sphereS (da + db + 1)) (sphereBasePos (da + db + 1)) := by
  let Ha_left := Classical.choice ea.left_inv
  let Ha_right := Classical.choice ea.right_inv
  -- Forward map `Φ : indPathJoin a b → sphereS (da + db + 1)`
  let fwdR : indPathJoin a b → EuclideanSpace ℝ (Fin (db + 1)) := fun z =>
    if h : 0 < Real.sqrt (joinWeightR z) then
      Real.sqrt (joinWeightR z) • (eb.toFun (joinNormR ⟨z, Real.sqrt_pos.mp h⟩)).1
    else 0
  let fwdL : indPathJoin a b → EuclideanSpace ℝ (Fin (da + 1)) := fun z =>
    if h : 0 < Real.sqrt (joinWeightL z) then
      Real.sqrt (joinWeightL z) • (ea.toFun (joinNormL ⟨z, Real.sqrt_pos.mp h⟩)).1
    else 0
  have hfwdR_cont : Continuous fwdR :=
    continuous_scale_of_bounded (fun z => Real.sqrt (joinWeightR z))
      (Real.continuous_sqrt.comp (continuous_joinWeightR a b)) (fun _ => Real.sqrt_nonneg _)
      (fun z => (eb.toFun (joinNormR ⟨z.1, Real.sqrt_pos.mp z.2⟩)).1)
      (continuous_subtype_val.comp (eb.toFun.continuous.comp
        ((continuous_joinNormR a b).comp (continuous_subtype_val.subtype_mk _))))
      1 zero_le_one (fun z => by
        have h := (eb.toFun (joinNormR ⟨z.1, Real.sqrt_pos.mp z.2⟩)).2
        simp only [sphereS, Metric.mem_sphere, dist_zero_right] at h; exact le_of_eq h)
  have hfwdL_cont : Continuous fwdL :=
    continuous_scale_of_bounded (fun z => Real.sqrt (joinWeightL z))
      (Real.continuous_sqrt.comp (continuous_joinWeightL a b)) (fun _ => Real.sqrt_nonneg _)
      (fun z => (ea.toFun (joinNormL ⟨z.1, Real.sqrt_pos.mp z.2⟩)).1)
      (continuous_subtype_val.comp (ea.toFun.continuous.comp
        ((continuous_joinNormL a b).comp (continuous_subtype_val.subtype_mk _))))
      1 zero_le_one (fun z => by
        have h := (ea.toFun (joinNormL ⟨z.1, Real.sqrt_pos.mp z.2⟩)).2
        simp only [sphereS, Metric.mem_sphere, dist_zero_right] at h; exact le_of_eq h)
  have hfwdR_norm_sq : ∀ z : indPathJoin a b, ‖fwdR z‖ ^ 2 = joinWeightR z := fun z => by
    dsimp only [fwdR]
    by_cases h : 0 < Real.sqrt (joinWeightR z)
    · rw [dite_eq_left_of_eq_true (eq_true h), norm_smul, Real.norm_of_nonneg (le_of_lt h)]
      have hn : ‖(eb.toFun (joinNormR ⟨z, Real.sqrt_pos.mp h⟩)).1‖ = 1 := by
        have h2 := (eb.toFun (joinNormR ⟨z, Real.sqrt_pos.mp h⟩)).2
        simp only [sphereS, Metric.mem_sphere, dist_zero_right] at h2; exact h2
      rw [hn, mul_one, Real.sq_sqrt (joinWeightR_nonneg z)]
    · rw [dite_eq_right_of_eq_false (eq_false h)]
      have h0 : joinWeightR z = 0 := by
        have hle := not_lt.mp h
        have hsq : Real.sqrt (joinWeightR z) = 0 := le_antisymm hle (Real.sqrt_nonneg _)
        exact (Real.sqrt_eq_zero (joinWeightR_nonneg z)).mp hsq
      simp [h0]
  have hfwdL_norm_sq : ∀ z : indPathJoin a b, ‖fwdL z‖ ^ 2 = joinWeightL z := fun z => by
    dsimp only [fwdL]
    by_cases h : 0 < Real.sqrt (joinWeightL z)
    · rw [dite_eq_left_of_eq_true (eq_true h), norm_smul, Real.norm_of_nonneg (le_of_lt h)]
      have hn : ‖(ea.toFun (joinNormL ⟨z, Real.sqrt_pos.mp h⟩)).1‖ = 1 := by
        have h2 := (ea.toFun (joinNormL ⟨z, Real.sqrt_pos.mp h⟩)).2
        simp only [sphereS, Metric.mem_sphere, dist_zero_right] at h2; exact h2
      rw [hn, mul_one, Real.sq_sqrt (joinWeightL_nonneg z)]
    · rw [dite_eq_right_of_eq_false (eq_false h)]
      have h0 : joinWeightL z = 0 := by
        have hle := not_lt.mp h
        have hsq : Real.sqrt (joinWeightL z) = 0 := le_antisymm hle (Real.sqrt_nonneg _)
        exact (Real.sqrt_eq_zero (joinWeightL_nonneg z)).mp hsq
      simp [h0]
  have htoF_mem : ∀ z : indPathJoin a b, joinEuclid (fwdR z) (fwdL z) ∈ sphereS (da + db + 1) := fun z => by
    have hsq : ‖joinEuclid (fwdR z) (fwdL z)‖ ^ 2 = 1 := by
      rw [joinEuclid_norm_sq, hfwdR_norm_sq, hfwdL_norm_sq]
      linarith [joinWeightL_add_joinWeightR z]
    have hn : ‖joinEuclid (fwdR z) (fwdL z)‖ = 1 := by
      have := congrArg Real.sqrt hsq
      simpa [Real.sqrt_sq (norm_nonneg _)] using this
    simp [sphereS, hn]
  let toF : C(indPathJoin a b, sphereS (da + db + 1)) :=
    ⟨fun z => ⟨joinEuclid (fwdR z) (fwdL z), htoF_mem z⟩,
      ((continuous_joinEuclid da db).comp (hfwdR_cont.prodMk hfwdL_cont)).subtype_mk htoF_mem⟩
  -- Backward map `Ψ : sphereS (da + db + 1) → indPathJoin a b`
  let normSphereR : {v : sphereS (da + db + 1) // 0 < ‖projEuclidR (da := da) (db := db) v.1‖ ^ 2} → sphereS db :=
    fun v => ⟨(‖projEuclidR (da := da) (db := db) v.1.1‖)⁻¹ • projEuclidR (da := da) (db := db) v.1.1, by
      have hp : 0 < ‖projEuclidR (da := da) (db := db) v.1.1‖ := by
        nlinarith [v.2, norm_nonneg (projEuclidR (da := da) (db := db) v.1.1)]
      simp [sphereS, norm_smul, inv_mul_cancel₀ (ne_of_gt hp)]⟩
  let normSphereL : {v : sphereS (da + db + 1) // 0 < ‖projEuclidL (da := da) (db := db) v.1‖ ^ 2} → sphereS da :=
    fun v => ⟨(‖projEuclidL (da := da) (db := db) v.1.1‖)⁻¹ • projEuclidL (da := da) (db := db) v.1.1, by
      have hp : 0 < ‖projEuclidL (da := da) (db := db) v.1.1‖ := by
        nlinarith [v.2, norm_nonneg (projEuclidL (da := da) (db := db) v.1.1)]
      simp [sphereS, norm_smul, inv_mul_cancel₀ (ne_of_gt hp)]⟩
  have hnormSphereR_cont : Continuous normSphereR := by
    refine Continuous.subtype_mk ?_ _
    exact Continuous.smul
      (Continuous.inv₀ (continuous_norm.comp ((continuous_projEuclidR da db).comp
        (continuous_subtype_val.comp continuous_subtype_val)))
        (fun v => by
          change ‖projEuclidR (da := da) (db := db) v.1.1‖ ≠ 0
          exact ne_of_gt (by nlinarith [v.2, norm_nonneg (projEuclidR (da := da) (db := db) v.1.1)])))
      ((continuous_projEuclidR da db).comp (continuous_subtype_val.comp continuous_subtype_val))
  have hnormSphereL_cont : Continuous normSphereL := by
    refine Continuous.subtype_mk ?_ _
    exact Continuous.smul
      (Continuous.inv₀ (continuous_norm.comp ((continuous_projEuclidL da db).comp
        (continuous_subtype_val.comp continuous_subtype_val)))
        (fun v => by
          change ‖projEuclidL (da := da) (db := db) v.1.1‖ ≠ 0
          exact ne_of_gt (by nlinarith [v.2, norm_nonneg (projEuclidL (da := da) (db := db) v.1.1)])))
      ((continuous_projEuclidL da db).comp (continuous_subtype_val.comp continuous_subtype_val))
  let invR : sphereS (da + db + 1) → (Fin b → ℝ) := fun v =>
    if h : 0 < ‖projEuclidR v.1‖ ^ 2 then
      (‖projEuclidR v.1‖ ^ 2) • (eb.invFun (normSphereR ⟨v, h⟩)).1
    else 0
  let invL : sphereS (da + db + 1) → (Fin a → ℝ) := fun v =>
    if h : 0 < ‖projEuclidL v.1‖ ^ 2 then
      (‖projEuclidL v.1‖ ^ 2) • (ea.invFun (normSphereL ⟨v, h⟩)).1
    else 0
  have hinvR_cont : Continuous invR :=
    continuous_scale_of_bounded (fun v : sphereS (da + db + 1) => ‖projEuclidR v.1‖ ^ 2)
      ((continuous_norm.comp ((continuous_projEuclidR da db).comp continuous_subtype_val)).pow 2)
      (fun _ => sq_nonneg _)
      (fun v => (eb.invFun (normSphereR v)).1)
      (continuous_subtype_val.comp (eb.invFun.continuous.comp hnormSphereR_cont))
      1 zero_le_one (fun v => indPath_norm_le_one _)
  have hinvL_cont : Continuous invL :=
    continuous_scale_of_bounded (fun v : sphereS (da + db + 1) => ‖projEuclidL v.1‖ ^ 2)
      ((continuous_norm.comp ((continuous_projEuclidL da db).comp continuous_subtype_val)).pow 2)
      (fun _ => sq_nonneg _)
      (fun v => (ea.invFun (normSphereL v)).1)
      (continuous_subtype_val.comp (ea.invFun.continuous.comp hnormSphereL_cont))
      1 zero_le_one (fun v => indPath_norm_le_one _)
  let invF : C(sphereS (da + db + 1), indPathJoin a b) :=
    ⟨fun v => ⟨fun w => match w with | Sum.inl i => invL v i | Sum.inr j => invR v j, by
      have hv : ‖v.1‖ = 1 := by simpa [sphereS, Metric.mem_sphere, dist_zero_right] using v.2
      rw [mem_indPathJoin_iff]
      refine ⟨?_, ?_, ?_, ?_⟩
      · rintro (i | j)
        · dsimp only [invL]; split_ifs with h
          · exact mul_nonneg (sq_nonneg _) ((mem_indPath_iff.mp (ea.invFun _).2).1 i)
          · exact le_rfl
        · dsimp only [invR]; split_ifs with h
          · exact mul_nonneg (sq_nonneg _) ((mem_indPath_iff.mp (eb.invFun _).2).1 j)
          · exact le_rfl
      · have hsumL : ∑ i : Fin a, invL v i = ‖projEuclidL v.1‖ ^ 2 := by
          dsimp only [invL]; split_ifs with h
          · simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
            rw [(mem_indPath_iff.mp (ea.invFun _).2).2.1, mul_one]
          · have : ‖projEuclidL v.1‖ ^ 2 = 0 := le_antisymm (not_lt.mp h) (sq_nonneg _)
            simp [this]
        have hsumR : ∑ j : Fin b, invR v j = ‖projEuclidR v.1‖ ^ 2 := by
          dsimp only [invR]; split_ifs with h
          · simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
            rw [(mem_indPath_iff.mp (eb.invFun _).2).2.1, mul_one]
          · have : ‖projEuclidR v.1‖ ^ 2 = 0 := le_antisymm (not_lt.mp h) (sq_nonneg _)
            simp [this]
        rw [hsumL, hsumR]
        have := projEuclid_norm_sq_add (da := da) (db := db) v.1
        rw [hv, one_pow] at this
        linarith
      · intro i₁ i₂ hadj
        dsimp only [invL]; split_ifs with h
        · rcases (mem_indPath_iff.mp (ea.invFun (normSphereL ⟨v, h⟩)).2).2.2 i₁ i₂ hadj with h0 | h0
          · left; rw [Pi.smul_apply, smul_eq_mul, h0, mul_zero]
          · right; rw [Pi.smul_apply, smul_eq_mul, h0, mul_zero]
        · left; rfl
      · intro j₁ j₂ hadj
        dsimp only [invR]; split_ifs with h
        · rcases (mem_indPath_iff.mp (eb.invFun (normSphereR ⟨v, h⟩)).2).2.2 j₁ j₂ hadj with h0 | h0
          · left; rw [Pi.smul_apply, smul_eq_mul, h0, mul_zero]
          · right; rw [Pi.smul_apply, smul_eq_mul, h0, mul_zero]
        · left; rfl⟩,
      by
        refine Continuous.subtype_mk ?_ _
        refine continuous_pi fun w => ?_
        cases w with
        | inl i => exact (continuous_apply i).comp hinvL_cont
        | inr j => exact (continuous_apply j).comp hinvR_cont⟩
  -- Basepoint checks
  have hmap_base : toF (indPathJoinInr a b ⟨0, hb⟩) = sphereBasePos (da + db + 1) := by
    have hR : joinWeightR (indPathJoinInr a b ⟨0, hb⟩) = 1 := by
      simp [joinWeightR, indPathJoinInr]
    have hL : joinWeightL (indPathJoinInr a b ⟨0, hb⟩) = 0 := by
      simp [joinWeightL, indPathJoinInr]
    have hnormR : joinNormR ⟨indPathJoinInr a b ⟨0, hb⟩, by rw [hR]; norm_num⟩ =
        indPathVertex b ⟨0, hb⟩ := by
      apply Subtype.ext; ext j
      change (indPathJoinInr a b ⟨0, hb⟩).1 (Sum.inr j) / joinWeightR (indPathJoinInr a b ⟨0, hb⟩) =
        (indPathVertex b ⟨0, hb⟩).1 j
      rw [hR, div_one]; rfl
    have hfwdR_eq : fwdR (indPathJoinInr a b ⟨0, hb⟩) = (sphereBasePos db).1 := by
      dsimp only [fwdR]
      have hpos : 0 < Real.sqrt (joinWeightR (indPathJoinInr a b ⟨0, hb⟩)) := by rw [hR]; norm_num
      rw [dite_eq_left_of_eq_true (eq_true hpos), hnormR, eb.map_base, hR, Real.sqrt_one, one_smul]
    have hfwdL_eq : fwdL (indPathJoinInr a b ⟨0, hb⟩) = 0 := by
      dsimp only [fwdL]
      have hnpos : ¬ 0 < Real.sqrt (joinWeightL (indPathJoinInr a b ⟨0, hb⟩)) := by rw [hL]; norm_num
      rw [dite_eq_right_of_eq_false (eq_false hnpos)]
    apply Subtype.ext; ext k
    change (joinEuclid (fwdR (indPathJoinInr a b ⟨0, hb⟩)) (fwdL (indPathJoinInr a b ⟨0, hb⟩))) k =
      (sphereBasePos (da + db + 1)).1 k
    rw [hfwdR_eq, hfwdL_eq]
    change (if h : k.1 < db + 1 then (sphereBasePos db).1 ⟨k.1, h⟩ else (0 : EuclideanSpace ℝ (Fin (da + 1))) ⟨k.1 - (db + 1), by omega⟩) =
      (sphereBasePos (da + db + 1)).1 k
    by_cases hk : k.1 < db + 1
    · rw [dite_eq_left_of_eq_true (eq_true hk)]
      by_cases hk0 : k.1 = 0
      · have hk_eq : k = 0 := Fin.ext hk0
        have hk_eq' : (⟨k.1, hk⟩ : Fin (db + 1)) = 0 := Fin.ext hk0
        rw [hk_eq', hk_eq]; simp [sphereBasePos]
      · have hk_ne : k ≠ 0 := fun h => hk0 (congrArg Fin.val h)
        have hk_ne' : (⟨k.1, hk⟩ : Fin (db + 1)) ≠ 0 := fun h => hk0 (congrArg Fin.val h)
        simp [sphereBasePos, hk_ne, hk_ne']
    · rw [dite_eq_right_of_eq_false (eq_false hk)]
      have hk_ne : k ≠ 0 := fun h => by subst h; simp at hk
      simp [sphereBasePos, hk_ne]
  have hinv_base : invF (sphereBasePos (da + db + 1)) = indPathJoinInr a b ⟨0, hb⟩ := by
    have hpR : projEuclidR (da := da) (db := db) (sphereBasePos (da + db + 1)).1 = (sphereBasePos db).1 := by
      ext i
      change (sphereBasePos (da + db + 1)).1 ⟨i.1, by omega⟩ = (sphereBasePos db).1 i
      by_cases hi : i.1 = 0
      · have h1 : (⟨i.1, by omega⟩ : Fin (da + db + 1 + 1)) = 0 := Fin.ext hi
        have h2 : i = 0 := Fin.ext hi
        rw [h1, h2]; simp [sphereBasePos]
      · have h1 : (⟨i.1, by omega⟩ : Fin (da + db + 1 + 1)) ≠ 0 := fun h => hi (congrArg Fin.val h)
        have h2 : i ≠ 0 := fun h => hi (congrArg Fin.val h)
        simp [sphereBasePos, h1, h2]
    have hpL : projEuclidL (da := da) (db := db) (sphereBasePos (da + db + 1)).1 = 0 := by
      ext i
      change (sphereBasePos (da + db + 1)).1 ⟨i.1 + (db + 1), by omega⟩ = 0
      have hne : (⟨i.1 + (db + 1), by omega⟩ : Fin (da + db + 1 + 1)) ≠ 0 := fun h => by
        have := congrArg Fin.val h; simp at this
      simp [sphereBasePos, hne]
    have hnR : ‖projEuclidR (da := da) (db := db) (sphereBasePos (da + db + 1)).1‖ = 1 := by
      rw [hpR]; simp [sphereBasePos]
    have hnL : ‖projEuclidL (da := da) (db := db) (sphereBasePos (da + db + 1)).1‖ = 0 := by
      rw [hpL]; simp
    apply Subtype.ext; ext w
    rcases w with i | j
    · change invL (sphereBasePos (da + db + 1)) i = 0
      dsimp only [invL]
      have hnpos : ¬ 0 < ‖projEuclidL (da := da) (db := db) (sphereBasePos (da + db + 1)).1‖ ^ 2 := by
        rw [hnL]; norm_num
      rw [dite_eq_right_of_eq_false (eq_false hnpos)]; rfl
    · change invR (sphereBasePos (da + db + 1)) j = (indPathJoinInr a b ⟨0, hb⟩).1 (Sum.inr j)
      dsimp only [invR]
      have hpos : 0 < ‖projEuclidR (da := da) (db := db) (sphereBasePos (da + db + 1)).1‖ ^ 2 := by
        rw [hnR]; norm_num
      rw [dite_eq_left_of_eq_true (eq_true hpos)]
      have hns : normSphereR ⟨sphereBasePos (da + db + 1), hpos⟩ = sphereBasePos db := by
        apply Subtype.ext
        change (‖projEuclidR (da := da) (db := db) (sphereBasePos (da + db + 1)).1‖)⁻¹ •
          projEuclidR (da := da) (db := db) (sphereBasePos (da + db + 1)).1 = (sphereBasePos db).1
        rw [hnR, hpR, inv_one, one_smul]
      rw [hns, eb.inv_base, hnR]
      simp [indPathVertex, indPathJoinInr]
  -- Left homotopy `invF ∘ toF ≃ id` rel `{e_{inr 0}}`
  let HL_part : unitInterval × indPathJoin a b → (Fin a → ℝ) := fun p =>
    if h : 0 < joinWeightL p.2 then
      joinWeightL p.2 • (Ha_left (p.1, joinNormL ⟨p.2, h⟩)).1
    else 0
  let HR_part : unitInterval × indPathJoin a b → (Fin b → ℝ) := fun p =>
    if h : 0 < joinWeightR p.2 then
      joinWeightR p.2 • (eb.left_inv (p.1, joinNormR ⟨p.2, h⟩)).1
    else 0
  have hHL_cont : Continuous HL_part :=
    continuous_scale_of_bounded (fun p : unitInterval × indPathJoin a b => joinWeightL p.2)
      ((continuous_joinWeightL a b).comp continuous_snd) (fun p => joinWeightL_nonneg p.2)
      (fun p => (Ha_left (p.1.1, joinNormL ⟨p.1.2, p.2⟩)).1)
      (continuous_subtype_val.comp (Ha_left.continuous.comp
        ((continuous_fst.comp continuous_subtype_val).prodMk
          ((continuous_joinNormL a b).comp ((continuous_snd.comp continuous_subtype_val).subtype_mk _)))))
      1 zero_le_one (fun _ => indPath_norm_le_one _)
  have hHR_cont : Continuous HR_part :=
    continuous_scale_of_bounded (fun p : unitInterval × indPathJoin a b => joinWeightR p.2)
      ((continuous_joinWeightR a b).comp continuous_snd) (fun p => joinWeightR_nonneg p.2)
      (fun p => (eb.left_inv (p.1.1, joinNormR ⟨p.1.2, p.2⟩)).1)
      (continuous_subtype_val.comp (eb.left_inv.continuous.comp
        ((continuous_fst.comp continuous_subtype_val).prodMk
          ((continuous_joinNormR a b).comp ((continuous_snd.comp continuous_subtype_val).subtype_mk _)))))
      1 zero_le_one (fun _ => indPath_norm_le_one _)
  -- Right homotopy `toF ∘ invF ≃ id` rel `{sphereBasePos}`
  let KR_part : unitInterval × sphereS (da + db + 1) → EuclideanSpace ℝ (Fin (db + 1)) := fun p =>
    if h : 0 < ‖projEuclidR p.2.1‖ then
      ‖projEuclidR p.2.1‖ • (eb.right_inv (p.1, normSphereR ⟨p.2, sq_pos_of_pos h⟩)).1
    else 0
  let KL_part : unitInterval × sphereS (da + db + 1) → EuclideanSpace ℝ (Fin (da + 1)) := fun p =>
    if h : 0 < ‖projEuclidL p.2.1‖ then
      ‖projEuclidL p.2.1‖ • (Ha_right (p.1, normSphereL ⟨p.2, sq_pos_of_pos h⟩)).1
    else 0
  have hKR_cont : Continuous KR_part :=
    continuous_scale_of_bounded (fun p : unitInterval × sphereS (da + db + 1) => ‖projEuclidR p.2.1‖)
      (continuous_norm.comp ((continuous_projEuclidR da db).comp (continuous_subtype_val.comp continuous_snd)))
      (fun _ => norm_nonneg _)
      (fun p => (eb.right_inv (p.1.1, normSphereR ⟨p.1.2, sq_pos_of_pos p.2⟩)).1)
      (continuous_subtype_val.comp (eb.right_inv.continuous.comp
        ((continuous_fst.comp continuous_subtype_val).prodMk
          (hnormSphereR_cont.comp ((continuous_snd.comp continuous_subtype_val).subtype_mk _)))))
      1 zero_le_one (fun p => by
        have h := (eb.right_inv (p.1.1, normSphereR ⟨p.1.2, sq_pos_of_pos p.2⟩)).2
        simp only [sphereS, Metric.mem_sphere, dist_zero_right] at h; exact le_of_eq h)
  have hKL_cont : Continuous KL_part :=
    continuous_scale_of_bounded (fun p : unitInterval × sphereS (da + db + 1) => ‖projEuclidL p.2.1‖)
      (continuous_norm.comp ((continuous_projEuclidL da db).comp (continuous_subtype_val.comp continuous_snd)))
      (fun _ => norm_nonneg _)
      (fun p => (Ha_right (p.1.1, normSphereL ⟨p.1.2, sq_pos_of_pos p.2⟩)).1)
      (continuous_subtype_val.comp (Ha_right.continuous.comp
        ((continuous_fst.comp continuous_subtype_val).prodMk
          (hnormSphereL_cont.comp ((continuous_snd.comp continuous_subtype_val).subtype_mk _)))))
      1 zero_le_one (fun p => by
        have h := (Ha_right (p.1.1, normSphereL ⟨p.1.2, sq_pos_of_pos p.2⟩)).2
        simp only [sphereS, Metric.mem_sphere, dist_zero_right] at h; exact le_of_eq h)
  refine {
    toFun := toF
    invFun := invF
    map_base := hmap_base
    inv_base := hinv_base
    left_inv := {
      toFun := fun p => ⟨fun w => match w with | Sum.inl i => HL_part p i | Sum.inr j => HR_part p j, by
        rw [mem_indPathJoin_iff]
        refine ⟨?_, ?_, ?_, ?_⟩
        · rintro (i | j)
          · dsimp only [HL_part]; split_ifs with h
            · exact mul_nonneg (le_of_lt h) ((mem_indPath_iff.mp (Ha_left _).2).1 i)
            · exact le_rfl
          · dsimp only [HR_part]; split_ifs with h
            · exact mul_nonneg (le_of_lt h) ((mem_indPath_iff.mp (eb.left_inv _).2).1 j)
            · exact le_rfl
        · have hsumL : ∑ i : Fin a, HL_part p i = joinWeightL p.2 := by
            dsimp only [HL_part]; split_ifs with h
            · simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
              rw [(mem_indPath_iff.mp (Ha_left _).2).2.1, mul_one]
            · have : joinWeightL p.2 = 0 := le_antisymm (not_lt.mp h) (joinWeightL_nonneg p.2)
              simp [this]
          have hsumR : ∑ j : Fin b, HR_part p j = joinWeightR p.2 := by
            dsimp only [HR_part]; split_ifs with h
            · simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
              rw [(mem_indPath_iff.mp (eb.left_inv _).2).2.1, mul_one]
            · have : joinWeightR p.2 = 0 := le_antisymm (not_lt.mp h) (joinWeightR_nonneg p.2)
              simp [this]
          rw [hsumL, hsumR, joinWeightL_add_joinWeightR]
        · intro i₁ i₂ hadj
          dsimp only [HL_part]; split_ifs with h
          · rcases (mem_indPath_iff.mp (Ha_left (p.1, joinNormL ⟨p.2, h⟩)).2).2.2 i₁ i₂ hadj with h0 | h0
            · left; rw [Pi.smul_apply, smul_eq_mul, h0, mul_zero]
            · right; rw [Pi.smul_apply, smul_eq_mul, h0, mul_zero]
          · left; rfl
        · intro j₁ j₂ hadj
          dsimp only [HR_part]; split_ifs with h
          · rcases (mem_indPath_iff.mp (eb.left_inv (p.1, joinNormR ⟨p.2, h⟩)).2).2.2 j₁ j₂ hadj with h0 | h0
            · left; rw [Pi.smul_apply, smul_eq_mul, h0, mul_zero]
            · right; rw [Pi.smul_apply, smul_eq_mul, h0, mul_zero]
          · left; rfl⟩
      continuous_toFun := by
        refine Continuous.subtype_mk ?_ _
        refine continuous_pi fun w => ?_
        cases w with
        | inl i => exact (continuous_apply i).comp hHL_cont
        | inr j => exact (continuous_apply j).comp hHR_cont
      map_zero_left := fun z => by
        apply Subtype.ext; ext w
        have hpL : projEuclidL (toF z).1 = fwdL z := projEuclidL_joinEuclid _ _
        have hpR : projEuclidR (toF z).1 = fwdR z := projEuclidR_joinEuclid _ _
        have hnL : ‖projEuclidL (toF z).1‖ ^ 2 = joinWeightL z := by rw [hpL, hfwdL_norm_sq]
        have hnR : ‖projEuclidR (toF z).1‖ ^ 2 = joinWeightR z := by rw [hpR, hfwdR_norm_sq]
        rcases w with i | j
        · change HL_part (0, z) i = invL (toF z) i
          dsimp only [HL_part, invL]
          by_cases h : 0 < joinWeightL z
          · have h' : 0 < ‖projEuclidL (toF z).1‖ ^ 2 := by rw [hnL]; exact h
            rw [dite_eq_left_of_eq_true (eq_true h), dite_eq_left_of_eq_true (eq_true h'),
              Ha_left.apply_zero]
            have hns : normSphereL ⟨toF z, h'⟩ = ea.toFun (joinNormL ⟨z, h⟩) := by
              apply Subtype.ext
              dsimp only [normSphereL]
              rw [hpL]
              dsimp only [fwdL]
              have hsq : 0 < Real.sqrt (joinWeightL z) := Real.sqrt_pos.mpr h
              rw [dite_eq_left_of_eq_true (eq_true hsq)]
              have hn_eq : ‖Real.sqrt (joinWeightL z) • (ea.toFun (joinNormL ⟨z, h⟩)).1‖ =
                  Real.sqrt (joinWeightL z) := by
                rw [norm_smul, Real.norm_of_nonneg (le_of_lt hsq)]
                have hn1 : ‖(ea.toFun (joinNormL ⟨z, h⟩)).1‖ = 1 := by
                  have h2 := (ea.toFun (joinNormL ⟨z, h⟩)).2
                  simp only [sphereS, Metric.mem_sphere, dist_zero_right] at h2; exact h2
                rw [hn1, mul_one]
              rw [hn_eq, inv_smul_smul₀ (ne_of_gt hsq)]
            rw [hns]
            exact congrArg₂ (· * ·) hnL.symm rfl
          · have h' : ¬ 0 < ‖projEuclidL (toF z).1‖ ^ 2 := by rw [hnL]; exact h
            rw [dite_eq_right_of_eq_false (eq_false h), dite_eq_right_of_eq_false (eq_false h')]
        · change HR_part (0, z) j = invR (toF z) j
          dsimp only [HR_part, invR]
          by_cases h : 0 < joinWeightR z
          · have h' : 0 < ‖projEuclidR (toF z).1‖ ^ 2 := by rw [hnR]; exact h
            rw [dite_eq_left_of_eq_true (eq_true h), dite_eq_left_of_eq_true (eq_true h'),
              eb.left_inv.apply_zero]
            have hns : normSphereR ⟨toF z, h'⟩ = eb.toFun (joinNormR ⟨z, h⟩) := by
              apply Subtype.ext
              dsimp only [normSphereR]
              rw [hpR]
              dsimp only [fwdR]
              have hsq : 0 < Real.sqrt (joinWeightR z) := Real.sqrt_pos.mpr h
              rw [dite_eq_left_of_eq_true (eq_true hsq)]
              have hn_eq : ‖Real.sqrt (joinWeightR z) • (eb.toFun (joinNormR ⟨z, h⟩)).1‖ =
                  Real.sqrt (joinWeightR z) := by
                rw [norm_smul, Real.norm_of_nonneg (le_of_lt hsq)]
                have hn1 : ‖(eb.toFun (joinNormR ⟨z, h⟩)).1‖ = 1 := by
                  have h2 := (eb.toFun (joinNormR ⟨z, h⟩)).2
                  simp only [sphereS, Metric.mem_sphere, dist_zero_right] at h2; exact h2
                rw [hn1, mul_one]
              rw [hn_eq, inv_smul_smul₀ (ne_of_gt hsq)]
            rw [hns]
            exact congrArg₂ (· * ·) hnR.symm rfl
          · have h' : ¬ 0 < ‖projEuclidR (toF z).1‖ ^ 2 := by rw [hnR]; exact h
            rw [dite_eq_right_of_eq_false (eq_false h), dite_eq_right_of_eq_false (eq_false h')]
      map_one_left := fun z => by
        apply Subtype.ext; ext w
        rcases w with i | j
        · change HL_part (1, z) i = z.1 (Sum.inl i)
          dsimp only [HL_part]
          by_cases h : 0 < joinWeightL z
          · rw [dite_eq_left_of_eq_true (eq_true h), Ha_left.apply_one]
            change joinWeightL z * (z.1 (Sum.inl i) / joinWeightL z) = z.1 (Sum.inl i)
            exact mul_div_cancel₀ _ (ne_of_gt h)
          · rw [dite_eq_right_of_eq_false (eq_false h)]
            have h0 : joinWeightL z = 0 := le_antisymm (not_lt.mp h) (joinWeightL_nonneg z)
            have hi0 : z.1 (Sum.inl i) = 0 := by
              have hle : z.1 (Sum.inl i) ≤ joinWeightL z :=
                Finset.single_le_sum (fun k _ => (mem_indPathJoin_iff.mp z.2).1 (Sum.inl k)) (Finset.mem_univ i)
              linarith [(mem_indPathJoin_iff.mp z.2).1 (Sum.inl i), h0, hle]
            exact hi0.symm
        · change HR_part (1, z) j = z.1 (Sum.inr j)
          dsimp only [HR_part]
          by_cases h : 0 < joinWeightR z
          · rw [dite_eq_left_of_eq_true (eq_true h), eb.left_inv.apply_one]
            change joinWeightR z * (z.1 (Sum.inr j) / joinWeightR z) = z.1 (Sum.inr j)
            exact mul_div_cancel₀ _ (ne_of_gt h)
          · rw [dite_eq_right_of_eq_false (eq_false h)]
            have h0 : joinWeightR z = 0 := le_antisymm (not_lt.mp h) (joinWeightR_nonneg z)
            have hj0 : z.1 (Sum.inr j) = 0 := by
              have hle : z.1 (Sum.inr j) ≤ joinWeightR z :=
                Finset.single_le_sum (fun k _ => (mem_indPathJoin_iff.mp z.2).1 (Sum.inr k)) (Finset.mem_univ j)
              linarith [(mem_indPathJoin_iff.mp z.2).1 (Sum.inr j), h0, hle]
            exact hj0.symm
      prop' := fun t z hz => by
        rw [Set.mem_singleton_iff.mp hz]
        have hR : joinWeightR (indPathJoinInr a b ⟨0, hb⟩) = 1 := by simp [joinWeightR, indPathJoinInr]
        have hL : joinWeightL (indPathJoinInr a b ⟨0, hb⟩) = 0 := by simp [joinWeightL, indPathJoinInr]
        have hnormR : joinNormR ⟨indPathJoinInr a b ⟨0, hb⟩, by rw [hR]; norm_num⟩ = indPathVertex b ⟨0, hb⟩ := by
          apply Subtype.ext; ext j
          change (indPathJoinInr a b ⟨0, hb⟩).1 (Sum.inr j) / joinWeightR (indPathJoinInr a b ⟨0, hb⟩) =
            (indPathVertex b ⟨0, hb⟩).1 j
          rw [hR, div_one]; rfl
        apply Subtype.ext; ext w
        rcases w with i | j
        · change HL_part (t, indPathJoinInr a b ⟨0, hb⟩) i = (invF (toF (indPathJoinInr a b ⟨0, hb⟩))).1 (Sum.inl i)
          rw [hmap_base, hinv_base]
          dsimp only [HL_part]
          have hnpos : ¬ 0 < joinWeightL (indPathJoinInr a b ⟨0, hb⟩) := by rw [hL]; norm_num
          rw [dite_eq_right_of_eq_false (eq_false hnpos)]; rfl
        · change HR_part (t, indPathJoinInr a b ⟨0, hb⟩) j = (invF (toF (indPathJoinInr a b ⟨0, hb⟩))).1 (Sum.inr j)
          rw [hmap_base, hinv_base]
          dsimp only [HR_part]
          have hpos : 0 < joinWeightR (indPathJoinInr a b ⟨0, hb⟩) := by rw [hR]; norm_num
          rw [dite_eq_left_of_eq_true (eq_true hpos), hnormR]
          have hprop : eb.left_inv (t, indPathVertex b ⟨0, hb⟩) =
              eb.invFun (eb.toFun (indPathVertex b ⟨0, hb⟩)) :=
            eb.left_inv.prop' t (indPathVertex b ⟨0, hb⟩) (Set.mem_singleton _)
          rw [hprop, eb.map_base, eb.inv_base, hR, one_smul]; rfl
    }
    right_inv :=
      let hK_mem : ∀ p : unitInterval × sphereS (da + db + 1),
          joinEuclid (KR_part p) (KL_part p) ∈ sphereS (da + db + 1) := fun p => by
        have hv : ‖p.2.1‖ = 1 := by
          have hp2 := p.2.2; simp only [sphereS, Metric.mem_sphere, dist_zero_right] at hp2; exact hp2
        have hKR_sq : ‖KR_part p‖ ^ 2 = ‖projEuclidR p.2.1‖ ^ 2 := by
          dsimp only [KR_part]
          by_cases h : 0 < ‖projEuclidR p.2.1‖
          · rw [dite_eq_left_of_eq_true (eq_true h), norm_smul, Real.norm_of_nonneg (le_of_lt h)]
            have hn1 : ‖(eb.right_inv (p.1, normSphereR ⟨p.2, sq_pos_of_pos h⟩)).1‖ = 1 := by
              have h2 := (eb.right_inv (p.1, normSphereR ⟨p.2, sq_pos_of_pos h⟩)).2
              simp only [sphereS, Metric.mem_sphere, dist_zero_right] at h2; exact h2
            rw [hn1, mul_one]
          · rw [dite_eq_right_of_eq_false (eq_false h)]
            have h0 : ‖projEuclidR p.2.1‖ = 0 := le_antisymm (not_lt.mp h) (norm_nonneg _)
            simp [h0]
        have hKL_sq : ‖KL_part p‖ ^ 2 = ‖projEuclidL p.2.1‖ ^ 2 := by
          dsimp only [KL_part]
          by_cases h : 0 < ‖projEuclidL p.2.1‖
          · rw [dite_eq_left_of_eq_true (eq_true h), norm_smul, Real.norm_of_nonneg (le_of_lt h)]
            have hn1 : ‖(Ha_right (p.1, normSphereL ⟨p.2, sq_pos_of_pos h⟩)).1‖ = 1 := by
              have h2 := (Ha_right (p.1, normSphereL ⟨p.2, sq_pos_of_pos h⟩)).2
              simp only [sphereS, Metric.mem_sphere, dist_zero_right] at h2; exact h2
            rw [hn1, mul_one]
          · rw [dite_eq_right_of_eq_false (eq_false h)]
            have h0 : ‖projEuclidL p.2.1‖ = 0 := le_antisymm (not_lt.mp h) (norm_nonneg _)
            simp [h0]
        have hsq : ‖joinEuclid (KR_part p) (KL_part p)‖ ^ 2 = 1 := by
          rw [joinEuclid_norm_sq, hKR_sq, hKL_sq, projEuclid_norm_sq_add, hv, one_pow]
        have hn : ‖joinEuclid (KR_part p) (KL_part p)‖ = 1 := by
          have := congrArg Real.sqrt hsq
          simpa [Real.sqrt_sq (norm_nonneg _)] using this
        simp [sphereS, hn]
      let Khom : ContinuousMap.Homotopy (toF.comp invF) (ContinuousMap.id _) := {
        toFun := fun p => ⟨joinEuclid (KR_part p) (KL_part p), hK_mem p⟩
        continuous_toFun := ((continuous_joinEuclid da db).comp (hKR_cont.prodMk hKL_cont)).subtype_mk hK_mem
        map_zero_left := fun v => by
          have hwR : joinWeightR (invF v) = ‖projEuclidR v.1‖ ^ 2 := by
            change ∑ j : Fin b, invR v j = ‖projEuclidR v.1‖ ^ 2
            dsimp only [invR]; split_ifs with h
            · simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
              rw [(mem_indPath_iff.mp (eb.invFun _).2).2.1, mul_one]
            · have : ‖projEuclidR v.1‖ ^ 2 = 0 := le_antisymm (not_lt.mp h) (sq_nonneg _)
              simp [this]
          have hwL : joinWeightL (invF v) = ‖projEuclidL v.1‖ ^ 2 := by
            change ∑ i : Fin a, invL v i = ‖projEuclidL v.1‖ ^ 2
            dsimp only [invL]; split_ifs with h
            · simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
              rw [(mem_indPath_iff.mp (ea.invFun _).2).2.1, mul_one]
            · have : ‖projEuclidL v.1‖ ^ 2 = 0 := le_antisymm (not_lt.mp h) (sq_nonneg _)
              simp [this]
          apply Subtype.ext
          change joinEuclid (KR_part (0, v)) (KL_part (0, v)) = joinEuclid (fwdR (invF v)) (fwdL (invF v))
          congr 1
          · dsimp only [KR_part, fwdR]
            have hsqR : Real.sqrt (joinWeightR (invF v)) = ‖projEuclidR v.1‖ := by
              rw [hwR, Real.sqrt_sq (norm_nonneg _)]
            by_cases h : 0 < ‖projEuclidR v.1‖
            · have h' : 0 < Real.sqrt (joinWeightR (invF v)) := by rw [hsqR]; exact h
              rw [dite_eq_left_of_eq_true (eq_true h), dite_eq_left_of_eq_true (eq_true h'),
                eb.right_inv.apply_zero]
              have hjn : joinNormR ⟨invF v, Real.sqrt_pos.mp h'⟩ = eb.invFun (normSphereR ⟨v, sq_pos_of_pos h⟩) := by
                apply Subtype.ext; ext j
                change invR v j / joinWeightR (invF v) = _
                rw [hwR]; dsimp only [invR]
                rw [dite_eq_left_of_eq_true (eq_true (sq_pos_of_pos h))]
                simp only [Pi.smul_apply, smul_eq_mul]
                exact mul_div_cancel_left₀ _ (ne_of_gt (sq_pos_of_pos h))
              rw [hjn]
              exact congrArg₂ HSMul.hSMul hsqR.symm rfl
            · have h' : ¬ 0 < Real.sqrt (joinWeightR (invF v)) := by rw [hsqR]; exact h
              rw [dite_eq_right_of_eq_false (eq_false h), dite_eq_right_of_eq_false (eq_false h')]
          · dsimp only [KL_part, fwdL]
            have hsqL : Real.sqrt (joinWeightL (invF v)) = ‖projEuclidL v.1‖ := by
              rw [hwL, Real.sqrt_sq (norm_nonneg _)]
            by_cases h : 0 < ‖projEuclidL v.1‖
            · have h' : 0 < Real.sqrt (joinWeightL (invF v)) := by rw [hsqL]; exact h
              rw [dite_eq_left_of_eq_true (eq_true h), dite_eq_left_of_eq_true (eq_true h'),
                Ha_right.apply_zero]
              have hjn : joinNormL ⟨invF v, Real.sqrt_pos.mp h'⟩ = ea.invFun (normSphereL ⟨v, sq_pos_of_pos h⟩) := by
                apply Subtype.ext; ext i
                change invL v i / joinWeightL (invF v) = _
                rw [hwL]; dsimp only [invL]
                rw [dite_eq_left_of_eq_true (eq_true (sq_pos_of_pos h))]
                simp only [Pi.smul_apply, smul_eq_mul]
                exact mul_div_cancel_left₀ _ (ne_of_gt (sq_pos_of_pos h))
              rw [hjn]
              exact congrArg₂ HSMul.hSMul hsqL.symm rfl
            · have h' : ¬ 0 < Real.sqrt (joinWeightL (invF v)) := by rw [hsqL]; exact h
              rw [dite_eq_right_of_eq_false (eq_false h), dite_eq_right_of_eq_false (eq_false h')]
        map_one_left := fun v => by
          apply Subtype.ext
          change joinEuclid (KR_part (1, v)) (KL_part (1, v)) = v.1
          rw [← joinEuclid_proj (da := da) (db := db) v.1]
          congr 1
          · dsimp only [KR_part]
            by_cases h : 0 < ‖projEuclidR v.1‖
            · rw [dite_eq_left_of_eq_true (eq_true h), eb.right_inv.apply_one]
              change ‖projEuclidR v.1‖ • ((‖projEuclidR v.1‖)⁻¹ • projEuclidR v.1) = projEuclidR v.1
              rw [smul_inv_smul₀ (ne_of_gt h)]
            · rw [dite_eq_right_of_eq_false (eq_false h)]
              exact (norm_eq_zero.mp (le_antisymm (not_lt.mp h) (norm_nonneg _))).symm
          · dsimp only [KL_part]
            by_cases h : 0 < ‖projEuclidL v.1‖
            · rw [dite_eq_left_of_eq_true (eq_true h), Ha_right.apply_one]
              change ‖projEuclidL v.1‖ • ((‖projEuclidL v.1‖)⁻¹ • projEuclidL v.1) = projEuclidL v.1
              rw [smul_inv_smul₀ (ne_of_gt h)]
            · rw [dite_eq_right_of_eq_false (eq_false h)]
              exact (norm_eq_zero.mp (le_antisymm (not_lt.mp h) (norm_nonneg _))).symm
      }
      {
        toHomotopy := Khom
        prop' := fun t v hv => by
          rw [Set.mem_singleton_iff.mp hv]
          have hpR : projEuclidR (da := da) (db := db) (sphereBasePos (da + db + 1)).1 = (sphereBasePos db).1 := by
            ext i
            change (sphereBasePos (da + db + 1)).1 ⟨i.1, by omega⟩ = (sphereBasePos db).1 i
            by_cases hi : i.1 = 0
            · have h1 : (⟨i.1, by omega⟩ : Fin (da + db + 1 + 1)) = 0 := Fin.ext hi
              have h2 : i = 0 := Fin.ext hi
              rw [h1, h2]; simp [sphereBasePos]
            · have h1 : (⟨i.1, by omega⟩ : Fin (da + db + 1 + 1)) ≠ 0 := fun h => hi (congrArg Fin.val h)
              have h2 : i ≠ 0 := fun h => hi (congrArg Fin.val h)
              simp [sphereBasePos, h1, h2]
          have hpL : projEuclidL (da := da) (db := db) (sphereBasePos (da + db + 1)).1 = 0 := by
            ext i
            change (sphereBasePos (da + db + 1)).1 ⟨i.1 + (db + 1), by omega⟩ = 0
            have hne : (⟨i.1 + (db + 1), by omega⟩ : Fin (da + db + 1 + 1)) ≠ 0 := fun h => by
              have := congrArg Fin.val h; simp at this
            simp [sphereBasePos, hne]
          have hnR : ‖projEuclidR (da := da) (db := db) (sphereBasePos (da + db + 1)).1‖ = 1 := by
            rw [hpR]; simp [sphereBasePos]
          have hnL : ‖projEuclidL (da := da) (db := db) (sphereBasePos (da + db + 1)).1‖ = 0 := by
            rw [hpL]; simp
          apply Subtype.ext
          change joinEuclid (KR_part (t, sphereBasePos (da + db + 1))) (KL_part (t, sphereBasePos (da + db + 1))) =
            (toF (invF (sphereBasePos (da + db + 1)))).1
          rw [hinv_base, hmap_base, ← joinEuclid_proj (da := da) (db := db) (sphereBasePos (da + db + 1)).1]
          congr 1
          · dsimp only [KR_part]
            have hpos : 0 < ‖projEuclidR (da := da) (db := db) (sphereBasePos (da + db + 1)).1‖ := by
              rw [hnR]; norm_num
            rw [dite_eq_left_of_eq_true (eq_true hpos)]
            have hns : normSphereR ⟨sphereBasePos (da + db + 1), sq_pos_of_pos hpos⟩ = sphereBasePos db := by
              apply Subtype.ext
              change (‖projEuclidR (da := da) (db := db) (sphereBasePos (da + db + 1)).1‖)⁻¹ •
                projEuclidR (da := da) (db := db) (sphereBasePos (da + db + 1)).1 = (sphereBasePos db).1
              rw [hnR, hpR, inv_one, one_smul]
            have hprop : eb.right_inv (t, sphereBasePos db) = eb.toFun (eb.invFun (sphereBasePos db)) :=
              eb.right_inv.prop' t (sphereBasePos db) (Set.mem_singleton _)
            rw [hns, hprop, eb.inv_base, eb.map_base, hnR, one_smul, hpR]
          · dsimp only [KL_part]
            have hnpos : ¬ 0 < ‖projEuclidL (da := da) (db := db) (sphereBasePos (da + db + 1)).1‖ := by
              rw [hnL]; norm_num
            rw [dite_eq_right_of_eq_false (eq_false hnpos), hpL]
      }
  }

/-- If `indPath b` is strictly pointed contractible to `e_0`, then `indPathJoin a b` is strictly
pointed contractible to `e_{inr 0}`. -/
def indPathJoinUnitOfRightPointed {a b : ℕ} (hb : 0 < b)
    (eb : PointedHomotopyEquiv (indPath b) (indPathVertex b ⟨0, hb⟩) Unit ()) :
    PointedHomotopyEquiv (indPathJoin a b) (indPathJoinInr a b ⟨0, hb⟩) Unit () := by
  let z₀ := indPathJoinInr a b ⟨0, hb⟩
  let y₀ := indPathVertex b ⟨0, hb⟩
  -- `eb.left_inv` goes from `const y₀` (at 0) to `id` (at 1) fixing `y₀`!
  have hbase_left : ∀ s : unitInterval, eb.left_inv (s, y₀) = y₀ := fun s => by
    have hp := eb.left_inv.prop' s y₀ (Set.mem_singleton y₀)
    simpa [eb.map_base, eb.inv_base] using hp
  have h0_left : ∀ y : indPath b, eb.left_inv (0, y) = y₀ := fun y => by
    have := eb.left_inv.apply_zero y
    change eb.left_inv (0, y) = eb.invFun (eb.toFun y) at this
    have hu : eb.toFun y = () := rfl
    rw [this, hu, eb.inv_base]
  -- Step 1 (`s ∈ [0, 1]`): `(s • z_L, ((1 - s) + s * t) • y₀)` from `z₀` (at 0) to `(z_L, t • y₀)` (at 1)
  let midMap : C(indPathJoin a b, indPathJoin a b) :=
    ⟨fun z => ⟨fun w => match w with
        | Sum.inl i => z.1 (Sum.inl i)
        | Sum.inr j => joinWeightR z * y₀.1 j, by
      have hz := mem_indPathJoin_iff.mp z.2
      have hy := mem_indPath_iff.mp y₀.2
      rw [mem_indPathJoin_iff]
      refine ⟨?_, ?_, hz.2.2.1, ?_⟩
      · rintro (i | j)
        · exact hz.1 (Sum.inl i)
        · exact mul_nonneg (joinWeightR_nonneg z) (hy.1 j)
      · rw [← Finset.mul_sum, hy.2.1, mul_one]
        exact hz.2.1
      · intro j₁ j₂ hadj
        rcases hy.2.2 j₁ j₂ hadj with h | h
        · left; simp [h]
        · right; simp [h]⟩,
      by
        refine Continuous.subtype_mk ?_ _
        refine continuous_pi fun w => ?_
        cases w with
        | inl i => exact (continuous_apply (Sum.inl i)).comp continuous_subtype_val
        | inr j => exact (continuous_joinWeightR a b).mul continuous_const⟩
  let H1 : ContinuousMap.HomotopyRel (ContinuousMap.const (indPathJoin a b) z₀) midMap {z₀} := {
    toFun := fun p => ⟨fun w => match w with
        | Sum.inl i => (p.1 : ℝ) * p.2.1 (Sum.inl i)
        | Sum.inr j => ((1 - (p.1 : ℝ)) + (p.1 : ℝ) * joinWeightR p.2) * y₀.1 j, by
      have hz := mem_indPathJoin_iff.mp p.2.2
      have hy := mem_indPath_iff.mp y₀.2
      have hs0 : 0 ≤ (p.1 : ℝ) := p.1.2.1
      have hs1 : 0 ≤ 1 - (p.1 : ℝ) := sub_nonneg.mpr p.1.2.2
      rw [mem_indPathJoin_iff]
      refine ⟨?_, ?_, ?_, ?_⟩
      · rintro (i | j)
        · exact mul_nonneg hs0 (hz.1 (Sum.inl i))
        · exact mul_nonneg (add_nonneg hs1 (mul_nonneg hs0 (joinWeightR_nonneg p.2))) (hy.1 j)
      · rw [← Finset.mul_sum, ← Finset.mul_sum, hy.2.1, mul_one]
        have := joinWeightL_add_joinWeightR p.2
        change (p.1 : ℝ) * joinWeightL p.2 + (1 - (p.1 : ℝ) + (p.1 : ℝ) * joinWeightR p.2) = 1
        nlinarith
      · intro i₁ i₂ hadj
        rcases hz.2.2.1 i₁ i₂ hadj with h | h
        · left; simp [h]
        · right; simp [h]
      · intro j₁ j₂ hadj
        rcases hy.2.2 j₁ j₂ hadj with h | h
        · left; simp [h]
        · right; simp [h]⟩
    continuous_toFun := by
      refine Continuous.subtype_mk ?_ _
      refine continuous_pi fun w => ?_
      cases w with
      | inl i =>
        exact (continuous_subtype_val.comp continuous_fst).mul
          ((continuous_apply (Sum.inl i)).comp (continuous_subtype_val.comp continuous_snd))
      | inr j =>
        exact (((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).add
          ((continuous_subtype_val.comp continuous_fst).mul
            ((continuous_joinWeightR a b).comp continuous_snd)))).mul continuous_const
    map_zero_left := fun z => by
      apply Subtype.ext; ext w; cases w with
      | inl i => simp [z₀, indPathJoinInr]
      | inr j => simp [z₀, y₀, indPathJoinInr, indPathVertex]
    map_one_left := fun z => by
      apply Subtype.ext; ext w; cases w with
      | inl i => simp [midMap]
      | inr j => simp [midMap]
    prop' := fun s z hz => by
      rw [Set.mem_singleton_iff.mp hz]
      have hR : joinWeightR z₀ = 1 := by simp [joinWeightR, z₀, indPathJoinInr]
      apply Subtype.ext; ext w; cases w with
      | inl i => simp [z₀, indPathJoinInr]
      | inr j =>
        change ((1 - (s : ℝ)) + (s : ℝ) * joinWeightR z₀) * y₀.1 j = z₀.1 (Sum.inr j)
        rw [hR]; simp [z₀, y₀, indPathJoinInr, indPathVertex]
  }
  -- Step 2 (`s ∈ [0, 1]`): `(z_L, t • eb.left_inv(s, z_R / t))` from `midMap` (at 0) to `id` (at 1)
  let H2_R : unitInterval × indPathJoin a b → (Fin b → ℝ) := fun p =>
    if h : 0 < joinWeightR p.2 then
      joinWeightR p.2 • (eb.left_inv (p.1, joinNormR ⟨p.2, h⟩)).1
    else 0
  have hH2R_cont : Continuous H2_R :=
    continuous_scale_of_bounded (fun p : unitInterval × indPathJoin a b => joinWeightR p.2)
      ((continuous_joinWeightR a b).comp continuous_snd) (fun p => joinWeightR_nonneg p.2)
      (fun p => (eb.left_inv (p.1.1, joinNormR ⟨p.1.2, p.2⟩)).1)
      (continuous_subtype_val.comp (eb.left_inv.continuous.comp
        ((continuous_fst.comp continuous_subtype_val).prodMk
          ((continuous_joinNormR a b).comp ((continuous_snd.comp continuous_subtype_val).subtype_mk _)))))
      1 zero_le_one (fun _ => indPath_norm_le_one _)
  let H2 : ContinuousMap.HomotopyRel midMap (ContinuousMap.id (indPathJoin a b)) {z₀} := {
    toFun := fun p => ⟨fun w => match w with | Sum.inl i => p.2.1 (Sum.inl i) | Sum.inr j => H2_R p j, by
      have hz := mem_indPathJoin_iff.mp p.2.2
      rw [mem_indPathJoin_iff]
      refine ⟨?_, ?_, hz.2.2.1, ?_⟩
      · rintro (i | j)
        · exact hz.1 (Sum.inl i)
        · dsimp only [H2_R]; split_ifs with h
          · exact mul_nonneg (le_of_lt h) ((mem_indPath_iff.mp (eb.left_inv _).2).1 j)
          · exact le_rfl
      · have hsumR : ∑ j : Fin b, H2_R p j = joinWeightR p.2 := by
          dsimp only [H2_R]; split_ifs with h
          · simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
            rw [(mem_indPath_iff.mp (eb.left_inv _).2).2.1, mul_one]
          · have : joinWeightR p.2 = 0 := le_antisymm (not_lt.mp h) (joinWeightR_nonneg p.2)
            simp [this]
        rw [hsumR]; exact hz.2.1
      · intro j₁ j₂ hadj
        dsimp only [H2_R]; split_ifs with h
        · rcases (mem_indPath_iff.mp (eb.left_inv (p.1, joinNormR ⟨p.2, h⟩)).2).2.2 j₁ j₂ hadj with h0 | h0
          · left; simp [h0]
          · right; simp [h0]
        · left; rfl⟩
    continuous_toFun := by
      refine Continuous.subtype_mk ?_ _
      refine continuous_pi fun w => ?_
      cases w with
      | inl i => exact (continuous_apply (Sum.inl i)).comp (continuous_subtype_val.comp continuous_snd)
      | inr j => exact (continuous_apply j).comp hH2R_cont
    map_zero_left := fun z => by
      apply Subtype.ext; ext w; cases w with
      | inl i => rfl
      | inr j =>
        change H2_R (0, z) j = joinWeightR z * y₀.1 j
        dsimp only [H2_R]
        by_cases h : 0 < joinWeightR z
        · rw [dite_eq_left_of_eq_true (eq_true h), h0_left]; rfl
        · rw [dite_eq_right_of_eq_false (eq_false h)]
          have h0 : joinWeightR z = 0 := le_antisymm (not_lt.mp h) (joinWeightR_nonneg z)
          simp [h0]
    map_one_left := fun z => by
      apply Subtype.ext; ext w; cases w with
      | inl i => rfl
      | inr j =>
        change H2_R (1, z) j = z.1 (Sum.inr j)
        dsimp only [H2_R]
        by_cases h : 0 < joinWeightR z
        · rw [dite_eq_left_of_eq_true (eq_true h), eb.left_inv.apply_one]
          change joinWeightR z * (z.1 (Sum.inr j) / joinWeightR z) = z.1 (Sum.inr j)
          exact mul_div_cancel₀ _ (ne_of_gt h)
        · rw [dite_eq_right_of_eq_false (eq_false h)]
          have h0 : joinWeightR z = 0 := le_antisymm (not_lt.mp h) (joinWeightR_nonneg z)
          have hj0 : z.1 (Sum.inr j) = 0 := by
            have hle : z.1 (Sum.inr j) ≤ joinWeightR z :=
              Finset.single_le_sum (fun k _ => (mem_indPathJoin_iff.mp z.2).1 (Sum.inr k)) (Finset.mem_univ j)
            linarith [(mem_indPathJoin_iff.mp z.2).1 (Sum.inr j), h0, hle]
          exact hj0.symm
    prop' := fun s z hz => by
      rw [Set.mem_singleton_iff.mp hz]
      have hR : joinWeightR z₀ = 1 := by simp [joinWeightR, z₀, indPathJoinInr]
      have hnormR : joinNormR ⟨z₀, by rw [hR]; norm_num⟩ = y₀ := by
        apply Subtype.ext; ext j
        change z₀.1 (Sum.inr j) / joinWeightR z₀ = y₀.1 j
        rw [hR, div_one]; rfl
      apply Subtype.ext; ext w; cases w with
      | inl i => rfl
      | inr j =>
        change H2_R (s, z₀) j = joinWeightR z₀ * y₀.1 j
        dsimp only [H2_R]
        have hpos : 0 < joinWeightR z₀ := by rw [hR]; norm_num
        rw [dite_eq_left_of_eq_true (eq_true hpos), hnormR, hbase_left s]; rfl
  }
  exact PointedHomotopyEquiv.ofPointedContraction (indPathJoin a b) z₀ (H1.trans H2)

/-- If `indPath a` is contractible (`ea : indPath a ≃ₕ Unit`), then `indPathJoin a b` (`0 < b`) is
strictly pointed contractible to `e_{inr 0}` via our explicit 3-step homotopy! -/
def indPathJoinUnitOfLeftPointed {a b : ℕ} (hb : 0 < b)
    (ea : indPath a ≃ₕ Unit) :
    PointedHomotopyEquiv (indPathJoin a b) (indPathJoinInr a b ⟨0, hb⟩) Unit () := by
  let z₀ := indPathJoinInr a b ⟨0, hb⟩
  let x₀ : indPath a := ea.invFun ()
  let j₀ : Fin b := ⟨0, hb⟩
  let Ha := Classical.choice ea.left_inv
  -- `Ha` goes from `const x₀` (at 0) to `id` (at 1) on `indPath a`
  have hHa0 : ∀ x : indPath a, Ha (0, x) = x₀ := fun x => by
    have := Ha.apply_zero x
    change Ha (0, x) = ea.invFun (ea.toFun x) at this
    have hu : ea.toFun x = () := rfl
    rw [this, hu]
  -- Three maps: `const z₀` --H1--> `edgeMap` --H2--> `midMap` --H3--> `id`
  -- `edgeMap z = ((1 - z(inr 0)) • x₀, z(inr 0) • e_0)`
  -- `midMap z  = (s • x₀, z_R)`
  let edgeMap : C(indPathJoin a b, indPathJoin a b) :=
    ⟨fun z => ⟨fun w => match w with
        | Sum.inl i => (1 - z.1 (Sum.inr j₀)) * x₀.1 i
        | Sum.inr j => if j = j₀ then z.1 (Sum.inr j₀) else 0, by
      have hz := mem_indPathJoin_iff.mp z.2
      have hx := mem_indPath_iff.mp x₀.2
      have hle1 : z.1 (Sum.inr j₀) ≤ 1 := by
        have h1 : z.1 (Sum.inr j₀) ≤ joinWeightR z :=
          Finset.single_le_sum (fun j _ => hz.1 (Sum.inr j)) (Finset.mem_univ j₀)
        linarith [joinWeightL_nonneg z, joinWeightL_add_joinWeightR z]
      rw [mem_indPathJoin_iff]
      refine ⟨?_, ?_, ?_, ?_⟩
      · rintro (i | j)
        · exact mul_nonneg (sub_nonneg.mpr hle1) (hx.1 i)
        · dsimp only; split_ifs
          · exact hz.1 (Sum.inr j₀)
          · exact le_rfl
      · rw [← Finset.mul_sum, hx.2.1, mul_one]
        simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        ring
      · intro i₁ i₂ hadj
        rcases hx.2.2 i₁ i₂ hadj with h | h
        · left; simp [h]
        · right; simp [h]
      · intro j₁ j₂ hadj
        by_cases h1 : j₁ = j₀
        · right; simp [show j₂ ≠ j₀ from fun h2 => hadj.ne (h1.trans h2.symm)]
        · left; simp [h1]⟩,
      by
        refine Continuous.subtype_mk ?_ _
        refine continuous_pi fun w => ?_
        cases w with
        | inl i => exact (continuous_const.sub ((continuous_apply (Sum.inr j₀)).comp continuous_subtype_val)).mul continuous_const
        | inr j =>
          dsimp only; split_ifs
          · exact (continuous_apply (Sum.inr j₀)).comp continuous_subtype_val
          · exact continuous_const⟩
  let midMap : C(indPathJoin a b, indPathJoin a b) :=
    ⟨fun z => ⟨fun w => match w with
        | Sum.inl i => joinWeightL z * x₀.1 i
        | Sum.inr j => z.1 (Sum.inr j), by
      have hz := mem_indPathJoin_iff.mp z.2
      have hx := mem_indPath_iff.mp x₀.2
      rw [mem_indPathJoin_iff]
      refine ⟨?_, ?_, ?_, hz.2.2.2⟩
      · rintro (i | j)
        · exact mul_nonneg (joinWeightL_nonneg z) (hx.1 i)
        · exact hz.1 (Sum.inr j)
      · rw [← Finset.mul_sum, hx.2.1, mul_one]
        exact hz.2.1
      · intro i₁ i₂ hadj
        rcases hx.2.2 i₁ i₂ hadj with h | h
        · left; simp [h]
        · right; simp [h]⟩,
      by
        refine Continuous.subtype_mk ?_ _
        refine continuous_pi fun w => ?_
        cases w with
        | inl i => exact (continuous_joinWeightL a b).mul continuous_const
        | inr j => exact (continuous_apply (Sum.inr j)).comp continuous_subtype_val⟩
  -- H1: `const z₀` → `edgeMap` rel `{z₀}`
  let H1 : ContinuousMap.HomotopyRel (ContinuousMap.const (indPathJoin a b) z₀) edgeMap {z₀} := {
    toFun := fun p => ⟨fun w => match w with
        | Sum.inl i => ((p.1 : ℝ) * (1 - p.2.1 (Sum.inr j₀))) * x₀.1 i
        | Sum.inr j => if j = j₀ then (1 - (p.1 : ℝ)) + (p.1 : ℝ) * p.2.1 (Sum.inr j₀) else 0, by
      have hz := mem_indPathJoin_iff.mp p.2.2
      have hx := mem_indPath_iff.mp x₀.2
      have hs0 : 0 ≤ (p.1 : ℝ) := p.1.2.1
      have hs1 : 0 ≤ 1 - (p.1 : ℝ) := sub_nonneg.mpr p.1.2.2
      have hle1 : p.2.1 (Sum.inr j₀) ≤ 1 := by
        have h1 : p.2.1 (Sum.inr j₀) ≤ joinWeightR p.2 :=
          Finset.single_le_sum (fun j _ => hz.1 (Sum.inr j)) (Finset.mem_univ j₀)
        linarith [joinWeightL_nonneg p.2, joinWeightL_add_joinWeightR p.2]
      rw [mem_indPathJoin_iff]
      refine ⟨?_, ?_, ?_, ?_⟩
      · rintro (i | j)
        · exact mul_nonneg (mul_nonneg hs0 (sub_nonneg.mpr hle1)) (hx.1 i)
        · dsimp only; split_ifs
          · exact add_nonneg hs1 (mul_nonneg hs0 (hz.1 (Sum.inr j₀)))
          · exact le_rfl
      · rw [← Finset.mul_sum, hx.2.1, mul_one]
        simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        ring
      · intro i₁ i₂ hadj
        rcases hx.2.2 i₁ i₂ hadj with h | h
        · left; simp [h]
        · right; simp [h]
      · intro j₁ j₂ hadj
        by_cases h1 : j₁ = j₀
        · right; simp [show j₂ ≠ j₀ from fun h2 => hadj.ne (h1.trans h2.symm)]
        · left; simp [h1]⟩
    continuous_toFun := by
      have hc1 : Continuous (fun p : unitInterval × indPathJoin a b => (p.1 : ℝ)) :=
        continuous_subtype_val.comp continuous_fst
      have hc2 : Continuous (fun p : unitInterval × indPathJoin a b => p.2.1 (Sum.inr j₀)) :=
        (continuous_apply (Sum.inr j₀)).comp (continuous_subtype_val.comp continuous_snd)
      refine Continuous.subtype_mk ?_ _
      refine continuous_pi fun w => ?_
      cases w with
      | inl i =>
        dsimp only
        exact (hc1.mul (continuous_const.sub hc2)).mul continuous_const
      | inr j =>
        dsimp only; split_ifs
        · exact (continuous_const.sub hc1).add (hc1.mul hc2)
        · exact continuous_const
    map_zero_left := fun z => by
      apply Subtype.ext; ext w; cases w with
      | inl i => simp [z₀, indPathJoinInr]
      | inr j =>
        change (if j = j₀ then (1 - 0) + 0 * z.1 (Sum.inr j₀) else (0 : ℝ)) =
          if j = j₀ then 1 else 0
        split_ifs <;> ring
    map_one_left := fun z => by
      apply Subtype.ext; ext w; cases w with
      | inl i => simp [edgeMap]
      | inr j =>
        change (if j = j₀ then (1 - 1) + 1 * z.1 (Sum.inr j₀) else (0 : ℝ)) =
          if j = j₀ then z.1 (Sum.inr j₀) else 0
        split_ifs <;> ring
    prop' := fun s z hz => by
      rw [Set.mem_singleton_iff.mp hz]
      apply Subtype.ext; ext w; cases w with
      | inl i =>
        change ((s : ℝ) * (1 - z₀.1 (Sum.inr j₀))) * x₀.1 i = z₀.1 (Sum.inl i)
        simp [z₀, j₀, indPathJoinInr]
      | inr j =>
        change (if j = j₀ then (1 - (s : ℝ)) + (s : ℝ) * z₀.1 (Sum.inr j₀) else 0) = z₀.1 (Sum.inr j)
        have h1 : z₀.1 (Sum.inr j₀) = 1 := by simp [z₀, j₀, indPathJoinInr]
        rw [h1]
        change (if j = j₀ then (1 - (s : ℝ)) + (s : ℝ) * 1 else 0) = if j = j₀ then 1 else 0
        split_ifs <;> ring
  }
  -- H2: `edgeMap` → `midMap` rel `{z₀}`
  let H2 : ContinuousMap.HomotopyRel edgeMap midMap {z₀} := {
    toFun := fun p => ⟨fun w => match w with
        | Sum.inl i => ((1 - (p.1 : ℝ)) * (1 - p.2.1 (Sum.inr j₀)) + (p.1 : ℝ) * joinWeightL p.2) * x₀.1 i
        | Sum.inr j => if j = j₀ then p.2.1 (Sum.inr j₀) else (p.1 : ℝ) * p.2.1 (Sum.inr j), by
      have hz := mem_indPathJoin_iff.mp p.2.2
      have hx := mem_indPath_iff.mp x₀.2
      have hs0 : 0 ≤ (p.1 : ℝ) := p.1.2.1
      have hs1 : 0 ≤ 1 - (p.1 : ℝ) := sub_nonneg.mpr p.1.2.2
      have hle1 : p.2.1 (Sum.inr j₀) ≤ 1 := by
        have h1 : p.2.1 (Sum.inr j₀) ≤ joinWeightR p.2 :=
          Finset.single_le_sum (fun j _ => hz.1 (Sum.inr j)) (Finset.mem_univ j₀)
        linarith [joinWeightL_nonneg p.2, joinWeightL_add_joinWeightR p.2]
      rw [mem_indPathJoin_iff]
      refine ⟨?_, ?_, ?_, ?_⟩
      · rintro (i | j)
        · exact mul_nonneg (add_nonneg (mul_nonneg hs1 (sub_nonneg.mpr hle1))
            (mul_nonneg hs0 (joinWeightL_nonneg p.2))) (hx.1 i)
        · dsimp only; split_ifs
          · exact hz.1 (Sum.inr j₀)
          · exact mul_nonneg hs0 (hz.1 (Sum.inr j))
      · rw [← Finset.mul_sum, hx.2.1, mul_one]
        have hsumR : ∑ j : Fin b, (if j = j₀ then p.2.1 (Sum.inr j₀) else (p.1 : ℝ) * p.2.1 (Sum.inr j)) =
            p.2.1 (Sum.inr j₀) + (p.1 : ℝ) * (joinWeightR p.2 - p.2.1 (Sum.inr j₀)) := by
          have hsplit : ∀ j : Fin b,
              (if j = j₀ then p.2.1 (Sum.inr j₀) else (p.1 : ℝ) * p.2.1 (Sum.inr j)) =
              (p.1 : ℝ) * p.2.1 (Sum.inr j) +
                (if j = j₀ then (1 - (p.1 : ℝ)) * p.2.1 (Sum.inr j₀) else 0) := by
            intro j; by_cases hj : j = j₀
            · subst hj; simp; ring
            · simp [hj]
          simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum]
          simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
          change (p.1 : ℝ) * joinWeightR p.2 + (1 - (p.1 : ℝ)) * p.2.1 (Sum.inr j₀) = _
          ring
        rw [hsumR]
        have := joinWeightL_add_joinWeightR p.2
        nlinarith
      · intro i₁ i₂ hadj
        rcases hx.2.2 i₁ i₂ hadj with h | h
        · left; simp [h]
        · right; simp [h]
      · intro j₁ j₂ hadj
        dsimp only
        rcases hz.2.2.2 j₁ j₂ hadj with h | h
        · left; split_ifs with h1
          · rw [← h1]; exact h
          · simp [h]
        · right; split_ifs with h2
          · rw [← h2]; exact h
          · simp [h]⟩
    continuous_toFun := by
      refine Continuous.subtype_mk ?_ _
      refine continuous_pi fun w => ?_
      cases w with
      | inl i =>
        exact (((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
          (continuous_const.sub ((continuous_apply (Sum.inr j₀)).comp
            (continuous_subtype_val.comp continuous_snd)))).add
          ((continuous_subtype_val.comp continuous_fst).mul
            ((continuous_joinWeightL a b).comp continuous_snd))).mul continuous_const
      | inr j =>
        dsimp only; split_ifs
        · exact (continuous_apply (Sum.inr j₀)).comp (continuous_subtype_val.comp continuous_snd)
        · exact (continuous_subtype_val.comp continuous_fst).mul
            ((continuous_apply (Sum.inr j)).comp (continuous_subtype_val.comp continuous_snd))
    map_zero_left := fun z => by
      apply Subtype.ext; ext w; cases w with
      | inl i => simp [edgeMap]
      | inr j =>
        change (if j = j₀ then z.1 (Sum.inr j₀) else 0 * z.1 (Sum.inr j)) =
          if j = j₀ then z.1 (Sum.inr j₀) else 0
        split_ifs <;> ring
    map_one_left := fun z => by
      apply Subtype.ext; ext w; cases w with
      | inl i => simp [midMap]
      | inr j =>
        change (if j = j₀ then z.1 (Sum.inr j₀) else 1 * z.1 (Sum.inr j)) = z.1 (Sum.inr j)
        split_ifs with h
        · rw [h]
        · ring
    prop' := fun s z hz => by
      rw [Set.mem_singleton_iff.mp hz]
      have hL : joinWeightL z₀ = 0 := by simp [joinWeightL, z₀, indPathJoinInr]
      have h1 : z₀.1 (Sum.inr j₀) = 1 := by simp [z₀, j₀, indPathJoinInr]
      apply Subtype.ext; ext w; cases w with
      | inl i =>
        change ((1 - (s : ℝ)) * (1 - z₀.1 (Sum.inr j₀)) + (s : ℝ) * joinWeightL z₀) * x₀.1 i =
          (1 - z₀.1 (Sum.inr j₀)) * x₀.1 i
        rw [hL, h1]; ring
      | inr j =>
        change (if j = j₀ then z₀.1 (Sum.inr j₀) else (s : ℝ) * z₀.1 (Sum.inr j)) =
          if j = j₀ then z₀.1 (Sum.inr j₀) else 0
        by_cases hj : j = j₀
        · simp [hj]
        · have hj0 : z₀.1 (Sum.inr j) = 0 := by
            change (if j = j₀ then (1 : ℝ) else 0) = 0
            exact ite_eq_right_iff.mpr (fun h => absurd h hj)
          simp [hj, hj0]
  }
  -- H3: `midMap` → `id` rel `{z₀}` via `(s • Ha(t, z_L/s), z_R)`
  let H3_L : unitInterval × indPathJoin a b → (Fin a → ℝ) := fun p =>
    if h : 0 < joinWeightL p.2 then
      joinWeightL p.2 • (Ha (p.1, joinNormL ⟨p.2, h⟩)).1
    else 0
  have hH3L_cont : Continuous H3_L :=
    continuous_scale_of_bounded (fun p : unitInterval × indPathJoin a b => joinWeightL p.2)
      ((continuous_joinWeightL a b).comp continuous_snd) (fun p => joinWeightL_nonneg p.2)
      (fun p => (Ha (p.1.1, joinNormL ⟨p.1.2, p.2⟩)).1)
      (continuous_subtype_val.comp (Ha.continuous.comp
        ((continuous_fst.comp continuous_subtype_val).prodMk
          ((continuous_joinNormL a b).comp ((continuous_snd.comp continuous_subtype_val).subtype_mk _)))))
      1 zero_le_one (fun _ => indPath_norm_le_one _)
  let H3 : ContinuousMap.HomotopyRel midMap (ContinuousMap.id (indPathJoin a b)) {z₀} := {
    toFun := fun p => ⟨fun w => match w with | Sum.inl i => H3_L p i | Sum.inr j => p.2.1 (Sum.inr j), by
      have hz := mem_indPathJoin_iff.mp p.2.2
      rw [mem_indPathJoin_iff]
      refine ⟨?_, ?_, ?_, hz.2.2.2⟩
      · rintro (i | j)
        · dsimp only [H3_L]; split_ifs with h
          · exact mul_nonneg (le_of_lt h) ((mem_indPath_iff.mp (Ha (p.1, joinNormL ⟨p.2, h⟩)).2).1 i)
          · exact le_rfl
        · exact hz.1 (Sum.inr j)
      · have hsumL : ∑ i : Fin a, H3_L p i = joinWeightL p.2 := by
          dsimp only [H3_L]; split_ifs with h
          · simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
            rw [(mem_indPath_iff.mp (Ha (p.1, joinNormL ⟨p.2, h⟩)).2).2.1, mul_one]
          · have : joinWeightL p.2 = 0 := le_antisymm (not_lt.mp h) (joinWeightL_nonneg p.2)
            simp [this]
        rw [hsumL]; exact hz.2.1
      · intro i₁ i₂ hadj
        dsimp only [H3_L]; split_ifs with h
        · rcases (mem_indPath_iff.mp (Ha (p.1, joinNormL ⟨p.2, h⟩)).2).2.2 i₁ i₂ hadj with h0 | h0
          · left; simp [h0]
          · right; simp [h0]
        · left; rfl⟩
    continuous_toFun := by
      refine Continuous.subtype_mk ?_ _
      refine continuous_pi fun w => ?_
      cases w with
      | inl i => exact (continuous_apply i).comp hH3L_cont
      | inr j => exact (continuous_apply (Sum.inr j)).comp (continuous_subtype_val.comp continuous_snd)
    map_zero_left := fun z => by
      apply Subtype.ext; ext w; cases w with
      | inl i =>
        change H3_L (0, z) i = joinWeightL z * x₀.1 i
        dsimp only [H3_L]
        by_cases h : 0 < joinWeightL z
        · rw [dite_eq_left_of_eq_true (eq_true h), hHa0]; rfl
        · rw [dite_eq_right_of_eq_false (eq_false h)]
          have h0 : joinWeightL z = 0 := le_antisymm (not_lt.mp h) (joinWeightL_nonneg z)
          simp [h0]
      | inr j => rfl
    map_one_left := fun z => by
      apply Subtype.ext; ext w; cases w with
      | inl i =>
        change H3_L (1, z) i = z.1 (Sum.inl i)
        dsimp only [H3_L]
        by_cases h : 0 < joinWeightL z
        · rw [dite_eq_left_of_eq_true (eq_true h), Ha.apply_one]
          change joinWeightL z * (z.1 (Sum.inl i) / joinWeightL z) = z.1 (Sum.inl i)
          exact mul_div_cancel₀ _ (ne_of_gt h)
        · rw [dite_eq_right_of_eq_false (eq_false h)]
          have h0 : joinWeightL z = 0 := le_antisymm (not_lt.mp h) (joinWeightL_nonneg z)
          have hi0 : z.1 (Sum.inl i) = 0 := by
            have hle : z.1 (Sum.inl i) ≤ joinWeightL z :=
              Finset.single_le_sum (fun k _ => (mem_indPathJoin_iff.mp z.2).1 (Sum.inl k)) (Finset.mem_univ i)
            linarith [(mem_indPathJoin_iff.mp z.2).1 (Sum.inl i), h0, hle]
          exact hi0.symm
      | inr j => rfl
    prop' := fun s z hz => by
      rw [Set.mem_singleton_iff.mp hz]
      have hL : joinWeightL z₀ = 0 := by simp [joinWeightL, z₀, indPathJoinInr]
      apply Subtype.ext; ext w; cases w with
      | inl i =>
        change H3_L (s, z₀) i = joinWeightL z₀ * x₀.1 i
        dsimp only [H3_L]
        have hnpos : ¬ 0 < joinWeightL z₀ := by rw [hL]; norm_num
        rw [dite_eq_right_of_eq_false (eq_false hnpos), hL, zero_mul]
        rfl
      | inr j => rfl
  }
  exact PointedHomotopyEquiv.ofPointedContraction (indPathJoin a b) z₀ ((H1.trans H2).trans H3)

/-! ## Strong induction: strictly pointed homotopy types of `indPath t` -/

lemma indPath_pointed_classification (t : ℕ) :
    (∀ h : t % 3 = 1,
      Nonempty (PointedHomotopyEquiv (indPath t) (indPathVertex t ⟨0, by omega⟩) Unit ())) ∧
    (∀ (_ : t % 3 = 0 ∨ t % 3 = 2) (h2 : 2 ≤ t),
      Nonempty (PointedHomotopyEquiv (indPath t) (indPathVertex t ⟨0, by omega⟩)
        (sphereS ((t + 1) / 3 - 1)) (sphereBasePos ((t + 1) / 3 - 1)))) := by
  induction t using Nat.strong_induction_on with
  | h t ih =>
    match t with
    | 0 =>
      constructor
      · intro h; omega
      · intro _ h; omega
    | 1 =>
      constructor
      · intro _; exact ⟨indPathOnePointed⟩
      · intro _ h; omega
    | 2 =>
      constructor
      · intro h; omega
      · intro _ _; exact ⟨indPathTwoPointed⟩
    | 3 =>
      constructor
      · intro h; omega
      · intro _ _; exact ⟨indPathThreePointed⟩
    | n + 4 =>
      have hstep := indPathStepPointed (n + 4) (by omega)
      have hih := ih (n + 1) (by omega)
      have hsub : n + 4 - 3 = n + 1 := by omega
      constructor
      · intro hmod
        have hmod' : (n + 1) % 3 = 1 := by omega
        obtain ⟨eb⟩ := hih.1 hmod'
        have ej := indPathJoinUnitOfRightPointed (a := 2) (hb := by omega) eb
        exact ⟨hstep.trans ej⟩
      · intro hmod _
        have hmod' : (n + 1) % 3 = 0 ∨ (n + 1) % 3 = 2 := by omega
        have hge2 : 2 ≤ n + 1 := by omega
        obtain ⟨eb⟩ := hih.2 hmod' hge2
        have hdim : 0 + ((n + 1 + 1) / 3 - 1) + 1 = (n + 4 + 1) / 3 - 1 := by omega
        have ej := indPathJoinSpherePointed (a := 2) (hb := by omega)
          indPathTwoPointed.toHomotopyEquiv eb
        have he := hstep.trans ej
        rw [← hdim]
        exact ⟨he⟩

/-- Strictly pointed homotopy type of `indPathJoin a b` at `e_{inr 0}` (`0 < b`). -/
lemma indPathJoin_pointed_inr0 (a b : ℕ) (hb : 0 < b) :
    ((a % 3 = 1 ∨ b % 3 = 1) →
      Nonempty (PointedHomotopyEquiv (indPathJoin a b) (indPathJoinInr a b ⟨0, hb⟩) Unit ())) ∧
    (a = 0 → b % 3 ≠ 1 → 2 ≤ b →
      Nonempty (PointedHomotopyEquiv (indPathJoin a b) (indPathJoinInr a b ⟨0, hb⟩)
        (sphereS ((b + 1) / 3 - 1)) (sphereBasePos ((b + 1) / 3 - 1)))) ∧
    (2 ≤ a → a % 3 ≠ 1 → b % 3 ≠ 1 → 2 ≤ b →
      Nonempty (PointedHomotopyEquiv (indPathJoin a b) (indPathJoinInr a b ⟨0, hb⟩)
        (sphereS (((a + 1) / 3 - 1) + ((b + 1) / 3 - 1) + 1))
        (sphereBasePos (((a + 1) / 3 - 1) + ((b + 1) / 3 - 1) + 1)))) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro (ha1 | hb1)
    · obtain ⟨ea⟩ := (indPath_pointed_classification a).1 ha1
      exact ⟨indPathJoinUnitOfLeftPointed hb ea.toHomotopyEquiv⟩
    · obtain ⟨eb⟩ := (indPath_pointed_classification b).1 hb1
      exact ⟨indPathJoinUnitOfRightPointed hb eb⟩
  · rintro rfl hb1 hb2
    have hmod : b % 3 = 0 ∨ b % 3 = 2 := by omega
    obtain ⟨eb⟩ := (indPath_pointed_classification b).2 hmod hb2
    exact ⟨(PointedHomotopyEquiv.ofHomeomorphEq (indPathJoinZeroLeft b)
      (indPathJoinZeroLeft_inr b ⟨0, hb⟩)).trans eb⟩
  · intro ha2 ha1 hb1 hb2
    have hmoda : a % 3 = 0 ∨ a % 3 = 2 := by omega
    have hmodb : b % 3 = 0 ∨ b % 3 = 2 := by omega
    obtain ⟨ea⟩ := (indPath_pointed_classification a).2 hmoda ha2
    obtain ⟨eb⟩ := (indPath_pointed_classification b).2 hmodb hb2
    exact ⟨indPathJoinSpherePointed hb ea.toHomotopyEquiv eb⟩

/-- Strictly pointed homotopy type of `indPathJoin a b` at `e_{inl (a - 1)}` (`0 < a`), obtained
from `indPathJoin_pointed_inr0` via reversal + commutativity! -/
lemma indPathJoin_pointed_inl_last (a b : ℕ) (ha : 0 < a) :
    ((a % 3 = 1 ∨ b % 3 = 1) →
      Nonempty (PointedHomotopyEquiv (indPathJoin a b) (indPathJoinInl a b ⟨a - 1, by omega⟩) Unit ())) ∧
    (b = 0 → a % 3 ≠ 1 → 2 ≤ a →
      Nonempty (PointedHomotopyEquiv (indPathJoin a b) (indPathJoinInl a b ⟨a - 1, by omega⟩)
        (sphereS ((a + 1) / 3 - 1)) (sphereBasePos ((a + 1) / 3 - 1)))) ∧
    (2 ≤ b → a % 3 ≠ 1 → b % 3 ≠ 1 → 2 ≤ a →
      Nonempty (PointedHomotopyEquiv (indPathJoin a b) (indPathJoinInl a b ⟨a - 1, by omega⟩)
        (sphereS (((b + 1) / 3 - 1) + ((a + 1) / 3 - 1) + 1))
        (sphereBasePos (((b + 1) / 3 - 1) + ((a + 1) / 3 - 1) + 1)))) := by
  let hswap : PointedHomotopyEquiv
      (indPathJoin a b) (indPathJoinInl a b ⟨a - 1, by omega⟩)
      (indPathJoin b a) (indPathJoinInr b a ⟨0, ha⟩) :=
    PointedHomotopyEquiv.ofHomeomorphEq
      ((indPathJoinRevLeftHomeo a b).trans (indPathJoinCommHomeo a b)) (by
        simp only [Homeomorph.trans_apply, indPathJoinRevLeftHomeo_inl, indPathJoinCommHomeo_inl]
        congr 1; apply Fin.ext; simp [Fin.val_rev]; omega)
  have hbase := indPathJoin_pointed_inr0 b a ha
  refine ⟨fun h => ?_, fun hb0 ha1 ha2 => ?_, fun hb2 ha1 hb1 ha2 => ?_⟩
  · obtain ⟨e⟩ := hbase.1 h.symm
    exact ⟨hswap.trans e⟩
  · obtain ⟨e⟩ := hbase.2.1 hb0 ha1 ha2
    exact ⟨hswap.trans e⟩
  · obtain ⟨e⟩ := hbase.2.2 hb2 hb1 ha1 ha2
    exact ⟨hswap.trans e⟩

end PartII

/-! ## Frozen Spec theorem `def_indPath_homotopy_type` -/

/-- Definition 13 (Lemma II.4.1): `Ind(P_0) = ∅`, `Ind(P_t) ≃ pt` for `t ≡ 1 (mod 3)` and
`Ind(P_t) ≃ S^{⌊(t+1)/3⌋ - 1}` for `t ≡ 0, 2 (mod 3)`, `t ≥ 2`. -/
theorem def_indPath_homotopy_type (t : ℕ) :
    indPath 0 = ∅ ∧
      (t % 3 = 1 → Nonempty (ContinuousMap.HomotopyEquiv (indPath t) Unit)) ∧
      ((t % 3 = 0 ∨ t % 3 = 2) → 2 ≤ t →
        Nonempty (ContinuousMap.HomotopyEquiv (indPath t) (sphereS ((t + 1) / 3 - 1)))) :=
  ⟨PartII.indPath_zero_eq_empty,
    fun h => (PartII.indPath_pointed_classification t).1 h |>.map PointedHomotopyEquiv.toHomotopyEquiv,
    fun hmod h2 => (PartII.indPath_pointed_classification t).2 hmod h2 |>.map PointedHomotopyEquiv.toHomotopyEquiv⟩

end MandelRobinsBoundingErrorAndExactness
