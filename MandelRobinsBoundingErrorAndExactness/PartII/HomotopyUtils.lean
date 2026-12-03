/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import MandelRobinsBoundingErrorAndExactness.Defs

set_option autoImplicit false

@[expose] public noncomputable section

namespace MandelRobinsBoundingErrorAndExactness.PartII

open Topology ContinuousMap Set

/-! ## Strictly pointed homotopy equivalences -/

/-- A homotopy equivalence between pointed spaces `(X, x₀)` and `(Y, y₀)` whose forward/backward
maps and both homotopies strictly preserve the basepoints. -/
structure PointedHomotopyEquiv
    (X : Type*) [TopologicalSpace X] (x₀ : X)
    (Y : Type*) [TopologicalSpace Y] (y₀ : Y) where
  toFun : C(X, Y)
  invFun : C(Y, X)
  map_base : toFun x₀ = y₀
  inv_base : invFun y₀ = x₀
  left_inv : ContinuousMap.HomotopyRel (invFun.comp toFun) (ContinuousMap.id X) {x₀}
  right_inv : ContinuousMap.HomotopyRel (toFun.comp invFun) (ContinuousMap.id Y) {y₀}

namespace PointedHomotopyEquiv

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
variable {x₀ : X} {y₀ : Y} {z₀ : Z}

def toHomotopyEquiv (e : PointedHomotopyEquiv X x₀ Y y₀) : X ≃ₕ Y where
  toFun := e.toFun
  invFun := e.invFun
  left_inv := ⟨e.left_inv.toHomotopy⟩
  right_inv := ⟨e.right_inv.toHomotopy⟩

def refl (X : Type*) [TopologicalSpace X] (x₀ : X) : PointedHomotopyEquiv X x₀ X x₀ where
  toFun := ContinuousMap.id X
  invFun := ContinuousMap.id X
  map_base := rfl
  inv_base := rfl
  left_inv := ContinuousMap.HomotopyRel.refl (ContinuousMap.id X) {x₀}
  right_inv := ContinuousMap.HomotopyRel.refl (ContinuousMap.id X) {x₀}

def symm (e : PointedHomotopyEquiv X x₀ Y y₀) : PointedHomotopyEquiv Y y₀ X x₀ where
  toFun := e.invFun
  invFun := e.toFun
  map_base := e.inv_base
  inv_base := e.map_base
  left_inv := e.right_inv
  right_inv := e.left_inv

def ofHomeomorph (h : X ≃ₜ Y) (x₀ : X) : PointedHomotopyEquiv X x₀ Y (h x₀) where
  toFun := (h : C(X, Y))
  invFun := (h.symm : C(Y, X))
  map_base := rfl
  inv_base := h.symm_apply_apply x₀
  left_inv := by
    have hcomp : (h.symm : C(Y, X)).comp (h : C(X, Y)) = ContinuousMap.id X := by
      ext x; exact h.symm_apply_apply x
    rw [hcomp]
    exact ContinuousMap.HomotopyRel.refl _ _
  right_inv := by
    have hcomp : (h : C(X, Y)).comp (h.symm : C(Y, X)) = ContinuousMap.id Y := by
      ext y; exact h.apply_symm_apply y
    rw [hcomp]
    exact ContinuousMap.HomotopyRel.refl _ _

def ofHomeomorphEq (h : X ≃ₜ Y) {x₀ : X} {y₀ : Y} (hy : h x₀ = y₀) :
    PointedHomotopyEquiv X x₀ Y y₀ := by
  subst hy
  exact ofHomeomorph h x₀

/-- Whisker a `HomotopyRel` on the left by a continuous map. -/
def whiskerLeftHomotopyRel {A B C : Type*} [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace C] {f g : C(A, B)} {S : Set A}
    (H : ContinuousMap.HomotopyRel f g S) (k : C(B, C)) :
    ContinuousMap.HomotopyRel (k.comp f) (k.comp g) S where
  toFun p := k (H p)
  continuous_toFun := k.continuous.comp H.continuous
  map_zero_left x := congrArg k (H.map_zero_left x)
  map_one_left x := congrArg k (H.map_one_left x)
  prop' t x hx := congrArg k (H.prop' t x hx)

/-- Whisker a `HomotopyRel` on the right by a continuous map sending `S'` into `S`. -/
def whiskerRightHomotopyRel {A B C : Type*} [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace C] {f g : C(B, C)} {S : Set B} (S' : Set A)
    (H : ContinuousMap.HomotopyRel f g S) (k : C(A, B)) (hk : ∀ a ∈ S', k a ∈ S) :
    ContinuousMap.HomotopyRel (f.comp k) (g.comp k) S' where
  toFun p := H (p.1, k p.2)
  continuous_toFun := H.continuous.comp (continuous_fst.prodMk (k.continuous.comp continuous_snd))
  map_zero_left x := H.map_zero_left (k x)
  map_one_left x := H.map_one_left (k x)
  prop' t x hx := H.prop' t (k x) (hk x hx)

def trans (e₁ : PointedHomotopyEquiv X x₀ Y y₀) (e₂ : PointedHomotopyEquiv Y y₀ Z z₀) :
    PointedHomotopyEquiv X x₀ Z z₀ where
  toFun := e₂.toFun.comp e₁.toFun
  invFun := e₁.invFun.comp e₂.invFun
  map_base := by simp [e₁.map_base, e₂.map_base]
  inv_base := by simp [e₂.inv_base, e₁.inv_base]
  left_inv := by
    have h1 :
        ContinuousMap.HomotopyRel
          ((e₁.invFun.comp e₂.invFun).comp (e₂.toFun.comp e₁.toFun))
          (e₁.invFun.comp e₁.toFun) {x₀} := by
      have hmid := whiskerRightHomotopyRel {x₀} (whiskerLeftHomotopyRel e₂.left_inv e₁.invFun)
        e₁.toFun (fun x hx => by
          rw [Set.mem_singleton_iff] at hx ⊢
          rw [hx, e₁.map_base])
      convert hmid using 1 <;> ext x <;> rfl
    exact h1.trans e₁.left_inv
  right_inv := by
    have h1 :
        ContinuousMap.HomotopyRel
          ((e₂.toFun.comp e₁.toFun).comp (e₁.invFun.comp e₂.invFun))
          (e₂.toFun.comp e₂.invFun) {z₀} := by
      have hmid := whiskerRightHomotopyRel {z₀} (whiskerLeftHomotopyRel e₁.right_inv e₂.toFun)
        e₂.invFun (fun z hz => by
          rw [Set.mem_singleton_iff] at hz ⊢
          rw [hz, e₂.inv_base])
      convert hmid using 1 <;> ext z <;> rfl
    exact h1.trans e₂.right_inv

/-- Any space strictly pointed-contractible to `x₀` is strictly pointed homotopy equivalent to `Unit`. -/
def ofPointedContraction (X : Type*) [TopologicalSpace X] (x₀ : X)
    (H : ContinuousMap.HomotopyRel (ContinuousMap.const X x₀) (ContinuousMap.id X) {x₀}) :
    PointedHomotopyEquiv X x₀ Unit () where
  toFun := ContinuousMap.const X ()
  invFun := ContinuousMap.const Unit x₀
  map_base := rfl
  inv_base := rfl
  left_inv := H
  right_inv := by
    have h : (ContinuousMap.const X ()).comp (ContinuousMap.const Unit x₀) = ContinuousMap.id Unit := by
      ext u
    rw [h]
    exact ContinuousMap.HomotopyRel.refl _ _

end PointedHomotopyEquiv

/-! ## Concrete one-point wedge inside `X × Y` -/

/-- The one-point wedge `(X, x₀) ∨ (Y, y₀)` realized as the closed subspace
`{(x, y) ∈ X × Y | x = x₀ ∨ y = y₀}`. -/
abbrev PointedWedge (X : Type*) [TopologicalSpace X] (x₀ : X)
    (Y : Type*) [TopologicalSpace Y] (y₀ : Y) : Type _ :=
  {p : X × Y // p.1 = x₀ ∨ p.2 = y₀}

namespace PointedWedge

variable {X Y X' Y' Z : Type*}
variable [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace X'] [TopologicalSpace Y']
variable [TopologicalSpace Z]
variable {x₀ : X} {y₀ : Y} {x₀' : X'} {y₀' : Y'}

def base (x₀ : X) (y₀ : Y) : PointedWedge X x₀ Y y₀ :=
  ⟨(x₀, y₀), Or.inl rfl⟩

def inl (x : X) : PointedWedge X x₀ Y y₀ :=
  ⟨(x, y₀), Or.inr rfl⟩

def inr (y : Y) : PointedWedge X x₀ Y y₀ :=
  ⟨(x₀, y), Or.inl rfl⟩

lemma continuous_inl : Continuous (inl (x₀ := x₀) (y₀ := y₀)) :=
  (continuous_id.prodMk continuous_const).subtype_mk _

lemma continuous_inr : Continuous (inr (x₀ := x₀) (y₀ := y₀)) :=
  (continuous_const.prodMk continuous_id).subtype_mk _

/-- Functorial map on `PointedWedge` from pointed continuous maps. -/
def map (f : C(X, X')) (hf : f x₀ = x₀') (g : C(Y, Y')) (hg : g y₀ = y₀') :
    C(PointedWedge X x₀ Y y₀, PointedWedge X' x₀' Y' y₀') where
  toFun p := ⟨(f p.1.1, g p.1.2), by
    rcases p.2 with h | h
    · exact Or.inl (by rw [h, hf])
    · exact Or.inr (by rw [h, hg])⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    exact (f.continuous.comp (continuous_fst.comp continuous_subtype_val)).prodMk
      (g.continuous.comp (continuous_snd.comp continuous_subtype_val))

/-- Functorial `HomotopyEquiv` on `PointedWedge` from strictly pointed homotopy equivalences. -/
def homotopyEquiv
    (e₁ : PointedHomotopyEquiv X x₀ X' x₀')
    (e₂ : PointedHomotopyEquiv Y y₀ Y' y₀') :
    PointedWedge X x₀ Y y₀ ≃ₕ PointedWedge X' x₀' Y' y₀' where
  toFun := PointedWedge.map e₁.toFun e₁.map_base e₂.toFun e₂.map_base
  invFun := PointedWedge.map e₁.invFun e₁.inv_base e₂.invFun e₂.inv_base
  left_inv := by
    refine ⟨{
      toFun := fun p => ⟨(e₁.left_inv (p.1, p.2.1.1), e₂.left_inv (p.1, p.2.1.2)), by
        rcases p.2.2 with h | h
        · left
          have hp := e₁.left_inv.prop' p.1 x₀ (Set.mem_singleton x₀)
          simpa [h, e₁.map_base, e₁.inv_base] using hp
        · right
          have hp := e₂.left_inv.prop' p.1 y₀ (Set.mem_singleton y₀)
          simpa [h, e₂.map_base, e₂.inv_base] using hp⟩
      continuous_toFun :=
        ((e₁.left_inv.continuous.comp
            (continuous_fst.prodMk (continuous_fst.comp (continuous_subtype_val.comp continuous_snd)))).prodMk
          (e₂.left_inv.continuous.comp
            (continuous_fst.prodMk (continuous_snd.comp (continuous_subtype_val.comp continuous_snd))))).subtype_mk _
      map_zero_left := fun p => by
        apply Subtype.ext; apply Prod.ext
        · exact e₁.left_inv.map_zero_left p.1.1
        · exact e₂.left_inv.map_zero_left p.1.2
      map_one_left := fun p => by
        apply Subtype.ext; apply Prod.ext
        · exact e₁.left_inv.map_one_left p.1.1
        · exact e₂.left_inv.map_one_left p.1.2
    }⟩
  right_inv := by
    refine ⟨{
      toFun := fun p => ⟨(e₁.right_inv (p.1, p.2.1.1), e₂.right_inv (p.1, p.2.1.2)), by
        rcases p.2.2 with h | h
        · left
          have hp := e₁.right_inv.prop' p.1 x₀' (Set.mem_singleton x₀')
          simpa [h, e₁.map_base, e₁.inv_base] using hp
        · right
          have hp := e₂.right_inv.prop' p.1 y₀' (Set.mem_singleton y₀')
          simpa [h, e₂.map_base, e₂.inv_base] using hp⟩
      continuous_toFun :=
        ((e₁.right_inv.continuous.comp
            (continuous_fst.prodMk (continuous_fst.comp (continuous_subtype_val.comp continuous_snd)))).prodMk
          (e₂.right_inv.continuous.comp
            (continuous_fst.prodMk (continuous_snd.comp (continuous_subtype_val.comp continuous_snd))))).subtype_mk _
      map_zero_left := fun p => by
        apply Subtype.ext; apply Prod.ext
        · exact e₁.right_inv.map_zero_left p.1.1
        · exact e₂.right_inv.map_zero_left p.1.2
      map_one_left := fun p => by
        apply Subtype.ext; apply Prod.ext
        · exact e₁.right_inv.map_one_left p.1.1
        · exact e₂.right_inv.map_one_left p.1.2
    }⟩

/-- Pasting lemma for continuous maps out of `PointedWedge X x₀ Y y₀` when `X` and `Y` are T1. -/
def lift [T1Space X] [T1Space Y] (f : C(X, Z)) (g : C(Y, Z)) (hfg : f x₀ = g y₀) :
    C(PointedWedge X x₀ Y y₀, Z) where
  toFun p := open Classical in if p.1.1 = x₀ then g p.1.2 else f p.1.1
  continuous_toFun := by
    classical
    let A : Set (PointedWedge X x₀ Y y₀) := {p | p.1.1 = x₀}
    let B : Set (PointedWedge X x₀ Y y₀) := {p | p.1.2 = y₀}
    have hA : IsClosed A := isClosed_singleton.preimage (continuous_fst.comp continuous_subtype_val)
    have hB : IsClosed B := isClosed_singleton.preimage (continuous_snd.comp continuous_subtype_val)
    rw [continuous_iff_isClosed]
    intro s hs
    have h1 : (fun p : PointedWedge X x₀ Y y₀ => if p.1.1 = x₀ then g p.1.2 else f p.1.1) ⁻¹' s =
        (A ∩ (fun p : PointedWedge X x₀ Y y₀ => g p.1.2) ⁻¹' s) ∪
        (B ∩ (fun p : PointedWedge X x₀ Y y₀ => f p.1.1) ⁻¹' s) := by
      ext p
      simp only [Set.mem_preimage, Set.mem_union, Set.mem_inter_iff, A, B, Set.mem_ofPred_eq]
      by_cases hx : p.1.1 = x₀
      · simp only [hx, ↓reduceIte, true_and]
        constructor
        · intro h; exact Or.inl h
        · rintro (h | ⟨hy, hf⟩)
          · exact h
          · rw [hy, ← hfg]; exact hf
      · have hy : p.1.2 = y₀ := p.2.resolve_left hx
        simp [hx, hy]
    rw [h1]
    exact (hA.inter (hs.preimage (g.continuous.comp (continuous_snd.comp continuous_subtype_val)))).union
      (hB.inter (hs.preimage (f.continuous.comp (continuous_fst.comp continuous_subtype_val))))

@[simp]
lemma lift_inl [T1Space X] [T1Space Y] (f : C(X, Z)) (g : C(Y, Z)) (hfg : f x₀ = g y₀) (x : X) :
    lift f g hfg (inl x) = f x := by
  classical
  change (if x = x₀ then g y₀ else f x) = f x
  split_ifs with h
  · rw [h, hfg]
  · rfl

@[simp]
lemma lift_inr [T1Space X] [T1Space Y] (f : C(X, Z)) (g : C(Y, Z)) (hfg : f x₀ = g y₀) (y : Y) :
    lift f g hfg (inr y) = g y := by
  classical
  change (if x₀ = x₀ then g y else f x₀) = g y
  simp

def wedgeUnitRight (X : Type*) [TopologicalSpace X] (x₀ : X) :
    PointedWedge X x₀ Unit () ≃ₜ X where
  toFun p := p.1.1
  invFun x := ⟨(x, ()), Or.inr rfl⟩
  left_inv p := by
    apply Subtype.ext; apply Prod.ext
    · rfl
    · cases p.1.2; rfl
  right_inv _ := rfl
  continuous_toFun := continuous_fst.comp continuous_subtype_val
  continuous_invFun := (continuous_id.prodMk continuous_const).subtype_mk _

def wedgeUnitLeft (Y : Type*) [TopologicalSpace Y] (y₀ : Y) :
    PointedWedge Unit () Y y₀ ≃ₜ Y where
  toFun p := p.1.2
  invFun y := ⟨((), y), Or.inl rfl⟩
  left_inv p := by
    apply Subtype.ext; apply Prod.ext
    · cases p.1.1; rfl
    · rfl
  right_inv _ := rfl
  continuous_toFun := continuous_snd.comp continuous_subtype_val
  continuous_invFun := (continuous_const.prodMk continuous_id).subtype_mk _

def wedgeFin2 : PointedWedge (Fin 2) 0 (Fin 2) 0 ≃ₜ Fin 3 := by
  haveI : DiscreteTopology (PointedWedge (Fin 2) 0 (Fin 2) 0) :=
    inferInstanceAs (DiscreteTopology {p : Fin 2 × Fin 2 // p.1 = 0 ∨ p.2 = 0})
  exact {
    toFun := fun p =>
      if p.1.1 = 1 then 1
      else if p.1.2 = 1 then 2
      else 0
    invFun := fun k =>
      match k with
      | ⟨0, _⟩ => ⟨(0, 0), Or.inl rfl⟩
      | ⟨1, _⟩ => ⟨(1, 0), Or.inr rfl⟩
      | ⟨2, _⟩ => ⟨(0, 1), Or.inl rfl⟩
    left_inv := fun p => by
      rcases p with ⟨⟨a, b⟩, hab⟩
      fin_cases a <;> fin_cases b
      · rfl
      · rfl
      · rfl
      · simp at hab
    right_inv := fun k => by
      fin_cases k <;> rfl
    continuous_toFun := continuous_of_discreteTopology
    continuous_invFun := continuous_of_discreteTopology
  }

end PointedWedge

/-! ## `sphereS` and `wedgeS` basic geometry & homeomorphisms -/

def sphereBasePos (d : ℕ) : sphereS d :=
  ⟨EuclideanSpace.single (0 : Fin (d + 1)) (1 : ℝ), by
    simp [sphereS]⟩

def sphereBaseNeg (d : ℕ) : sphereS d :=
  ⟨-EuclideanSpace.single (0 : Fin (d + 1)) (1 : ℝ), by
    simp [sphereS]⟩

lemma sphereS_zero_homeomorph_fin2 : Nonempty (sphereS 0 ≃ₜ Fin 2) := by
  refine ⟨{
    toFun := fun x => if 0 ≤ x.1 0 then 0 else 1
    invFun := fun k => if k = 0 then sphereBasePos 0 else sphereBaseNeg 0
    left_inv := fun x => by
      have hx : ‖x.1‖ = 1 := by simpa [sphereS, Metric.mem_sphere, dist_zero_right] using x.2
      have hsq : (x.1 0) ^ 2 = 1 := by
        have := congrArg (fun r => r ^ 2) hx
        rw [EuclideanSpace.norm_sq_eq] at this
        simpa [Fin.sum_univ_one] using this
      have hcases : x.1 0 = 1 ∨ x.1 0 = -1 := sq_eq_one_iff.mp hsq
      apply Subtype.ext; ext i; fin_cases i
      rcases hcases with h | h <;> simp [h, sphereBasePos, sphereBaseNeg]
    right_inv := fun k => by
      fin_cases k <;> simp [sphereBasePos, sphereBaseNeg]
    continuous_toFun := by
      have hopen : ∀ k : Fin 2, IsOpen ((fun x : sphereS 0 => if 0 ≤ x.1 0 then (0 : Fin 2) else 1) ⁻¹' {k}) := by
        intro k
        fin_cases k
        · change IsOpen ((fun x : sphereS 0 => if 0 ≤ x.1 0 then (0 : Fin 2) else 1) ⁻¹' {(0 : Fin 2)})
          have heq : (fun x : sphereS 0 => if 0 ≤ x.1 0 then (0 : Fin 2) else 1) ⁻¹' {(0 : Fin 2)} =
              {x : sphereS 0 | 0 < x.1 0} := by
            ext x
            have hx : ‖x.1‖ = 1 := by simpa [sphereS, Metric.mem_sphere, dist_zero_right] using x.2
            have hsq : (x.1 0) ^ 2 = 1 := by
              have := congrArg (fun r => r ^ 2) hx
              rw [EuclideanSpace.norm_sq_eq] at this
              simpa [Fin.sum_univ_one] using this
            rcases sq_eq_one_iff.mp hsq with h | h <;> simp [h]
          rw [heq]
          exact isOpen_lt continuous_const ((EuclideanSpace.proj (0 : Fin 1)).continuous.comp continuous_subtype_val)
        · change IsOpen ((fun x : sphereS 0 => if 0 ≤ x.1 0 then (0 : Fin 2) else 1) ⁻¹' {(1 : Fin 2)})
          have heq : (fun x : sphereS 0 => if 0 ≤ x.1 0 then (0 : Fin 2) else 1) ⁻¹' {(1 : Fin 2)} =
              {x : sphereS 0 | x.1 0 < 0} := by
            ext x
            have hx : ‖x.1‖ = 1 := by simpa [sphereS, Metric.mem_sphere, dist_zero_right] using x.2
            have hsq : (x.1 0) ^ 2 = 1 := by
              have := congrArg (fun r => r ^ 2) hx
              rw [EuclideanSpace.norm_sq_eq] at this
              simpa [Fin.sum_univ_one] using this
            rcases sq_eq_one_iff.mp hsq with h | h <;> simp [h]
          rw [heq]
          exact isOpen_lt ((EuclideanSpace.proj (0 : Fin 1)).continuous.comp continuous_subtype_val) continuous_const
      rw [continuous_discrete_rng]
      exact hopen
    continuous_invFun := continuous_of_discreteTopology
  }⟩

def sphereSZeroHomeoFin2 : sphereS 0 ≃ₜ Fin 2 :=
  Classical.choice sphereS_zero_homeomorph_fin2

/-- Negation on `sphereS d` is a homeomorphism swapping `sphereBasePos d` and `sphereBaseNeg d`. -/
def sphereNegHomeo (d : ℕ) : sphereS d ≃ₜ sphereS d where
  toFun x := ⟨-x.1, by simpa [sphereS, Metric.mem_sphere, dist_zero_right] using x.2⟩
  invFun x := ⟨-x.1, by simpa [sphereS, Metric.mem_sphere, dist_zero_right] using x.2⟩
  left_inv x := Subtype.ext (neg_neg x.1)
  right_inv x := Subtype.ext (neg_neg x.1)
  continuous_toFun := continuous_subtype_val.neg.subtype_mk _
  continuous_invFun := continuous_subtype_val.neg.subtype_mk _

/-- For any two points `p, q ∈ sphereS d`, there is a homeomorphism `sphereS d ≃ₜ sphereS d`
sending `p` to `q` (via Householder reflection across `p - q`). -/
def spherePointHomeo (d : ℕ) (p q : sphereS d) :
    {h : sphereS d ≃ₜ sphereS d // h p = q} := by
  classical
  by_cases hpq : p = q
  · exact ⟨Homeomorph.refl _, hpq⟩
  · let u : EuclideanSpace ℝ (Fin (d + 1)) := p.1 - q.1
    have hu0 : u ≠ 0 := sub_ne_zero.mpr (fun h => hpq (Subtype.ext h))
    have hu_norm_sq : ‖u‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hu0)
    have hp1 : ‖p.1‖ = 1 := by simpa [sphereS, Metric.mem_sphere, dist_zero_right] using p.2
    have hq1 : ‖q.1‖ = 1 := by simpa [sphereS, Metric.mem_sphere, dist_zero_right] using q.2
    let refl : EuclideanSpace ℝ (Fin (d + 1)) → EuclideanSpace ℝ (Fin (d + 1)) :=
      fun x => x - ((2 * @inner ℝ _ _ x u) / (‖u‖ ^ 2)) • u
    have hrefl_norm : ∀ x, ‖refl x‖ = ‖x‖ := fun x => by
      have hinner_uu : @inner ℝ _ _ u u = ‖u‖ ^ 2 := real_inner_self_eq_norm_sq u
      have hsq : ‖refl x‖ ^ 2 = ‖x‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
        simp only [refl, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
          RCLike.conj_to_real, hinner_uu, real_inner_comm u x]
        field_simp [hu_norm_sq]
        ring
      have h1 := congrArg Real.sqrt hsq
      simpa [Real.sqrt_sq (norm_nonneg _)] using h1
    have hrefl_mem : ∀ x : sphereS d, refl x.1 ∈ sphereS d := fun x => by
      have hx : ‖x.1‖ = 1 := by simpa [sphereS, Metric.mem_sphere, dist_zero_right] using x.2
      simp [sphereS, hrefl_norm, hx]
    have hrefl_inv : ∀ x, refl (refl x) = x := fun x => by
      have hinner_uu : @inner ℝ _ _ u u = ‖u‖ ^ 2 := real_inner_self_eq_norm_sq u
      simp only [refl, inner_sub_left, inner_smul_left, RCLike.conj_to_real, hinner_uu]
      have hcoeff :
          (2 * (@inner ℝ _ _ x u - 2 * @inner ℝ _ _ x u / ‖u‖ ^ 2 * ‖u‖ ^ 2)) / ‖u‖ ^ 2 =
            -(2 * @inner ℝ _ _ x u / ‖u‖ ^ 2) := by
        field_simp [hu_norm_sq]
        ring
      rw [hcoeff, neg_smul, sub_neg_eq_add, sub_add_cancel]
    have hrefl_p : refl p.1 = q.1 := by
      have h2pu : 2 * @inner ℝ _ _ p.1 u = ‖u‖ ^ 2 := by
        have h1 : ‖u‖ ^ 2 = ‖p.1‖ ^ 2 - 2 * @inner ℝ _ _ p.1 q.1 + ‖q.1‖ ^ 2 := by
          simpa [u] using norm_sub_sq_real p.1 q.1
        rw [hp1, hq1] at h1
        have h2 : @inner ℝ _ _ p.1 u = ‖p.1‖ ^ 2 - @inner ℝ _ _ p.1 q.1 := by
          simp [u, inner_sub_right]
        rw [hp1] at h2
        linarith
      simp only [refl, h2pu, div_self hu_norm_sq, one_smul, u, sub_sub_cancel]
    have hcont : Continuous refl := by
      dsimp only [refl]
      fun_prop
    let h : sphereS d ≃ₜ sphereS d := {
      toFun := fun x => ⟨refl x.1, hrefl_mem x⟩
      invFun := fun x => ⟨refl x.1, hrefl_mem x⟩
      left_inv := fun x => Subtype.ext (hrefl_inv x.1)
      right_inv := fun x => Subtype.ext (hrefl_inv x.1)
      continuous_toFun := (hcont.comp continuous_subtype_val).subtype_mk hrefl_mem
      continuous_invFun := (hcont.comp continuous_subtype_val).subtype_mk hrefl_mem
    }
    exact ⟨h, Subtype.ext hrefl_p⟩

/-- Explicit homeomorphism between the concrete one-point wedge of two `sphereS d`s and `wedgeS d`. -/
def pointedWedgeSphereHomeo (d : ℕ) :
    PointedWedge (sphereS d) (sphereBaseNeg d) (sphereS d) (sphereBasePos d) ≃ₜ wedgeS d := by
  classical
  let e0 : EuclideanSpace ℝ (Fin (d + 1)) := EuclideanSpace.single (0 : Fin (d + 1)) (1 : ℝ)
  have he0 : ‖e0‖ = 1 := by simp [e0]
  have hmem_fwd : ∀ p : PointedWedge (sphereS d) (sphereBaseNeg d) (sphereS d) (sphereBasePos d),
      p.1.1.1 + p.1.2.1 ∈ wedgeS d := by
    intro p
    rcases p.2 with h | h
    · right
      have hx : p.1.1.1 = -e0 := congrArg Subtype.val h
      have hy : ‖p.1.2.1‖ = 1 := by
        have hp2 := p.1.2.2; simp only [sphereS, Metric.mem_sphere, dist_zero_right] at hp2; exact hp2
      simp only [Metric.mem_sphere, dist_eq_norm, hx, e0]
      have : -EuclideanSpace.single (0 : Fin (d + 1)) (1 : ℝ) + p.1.2.1 -
          -EuclideanSpace.single (0 : Fin (d + 1)) (1 : ℝ) = p.1.2.1 := by abel
      rw [this, hy]
    · left
      have hy : p.1.2.1 = e0 := congrArg Subtype.val h
      have hx : ‖p.1.1.1‖ = 1 := by
        have hp1 := p.1.1.2; simp only [sphereS, Metric.mem_sphere, dist_zero_right] at hp1; exact hp1
      simp only [Metric.mem_sphere, dist_eq_norm, hy, e0]
      have : p.1.1.1 + EuclideanSpace.single (0 : Fin (d + 1)) (1 : ℝ) -
          EuclideanSpace.single (0 : Fin (d + 1)) (1 : ℝ) = p.1.1.1 := by abel
      rw [this, hx]
  have hinter : ∀ v : EuclideanSpace ℝ (Fin (d + 1)),
      v ∈ Metric.sphere e0 1 → v ∈ Metric.sphere (-e0) 1 → v = 0 := by
    intro v h1 h2
    have hn1 : ‖v - e0‖ = 1 := by simpa [Metric.mem_sphere, dist_eq_norm] using h1
    have hn2 : ‖v + e0‖ = 1 := by
      have : v - (-e0) = v + e0 := sub_neg_eq_add v e0
      simpa [Metric.mem_sphere, dist_eq_norm, this] using h2
    have hpar := parallelogram_law_with_norm ℝ v e0
    have hsq : ‖v‖ ^ 2 = 0 := by
      have h1sq : ‖v - e0‖ * ‖v - e0‖ = 1 := by rw [hn1, mul_one]
      have h2sq : ‖v + e0‖ * ‖v + e0‖ = 1 := by rw [hn2, mul_one]
      have he0sq : ‖e0‖ * ‖e0‖ = 1 := by rw [he0, mul_one]
      nlinarith
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  let invFunRaw : wedgeS d → PointedWedge (sphereS d) (sphereBaseNeg d) (sphereS d) (sphereBasePos d) :=
    fun v =>
      if hv : v.1 ∈ Metric.sphere e0 1 then
        ⟨(⟨v.1 - e0, by simpa [sphereS, Metric.mem_sphere, dist_eq_norm] using hv⟩, sphereBasePos d),
          Or.inr rfl⟩
      else
        have hv2 : v.1 ∈ Metric.sphere (-e0) 1 := v.2.resolve_left hv
        ⟨(sphereBaseNeg d, ⟨v.1 + e0, by
            have : v.1 - (-e0) = v.1 + e0 := sub_neg_eq_add v.1 e0
            simpa [sphereS, Metric.mem_sphere, dist_eq_norm, this] using hv2⟩),
          Or.inl rfl⟩
  have hinv_cont : Continuous invFunRaw := by
    let S1 : Set (wedgeS d) := {v | v.1 ∈ Metric.sphere e0 1}
    let S2 : Set (wedgeS d) := {v | v.1 ∈ Metric.sphere (-e0) 1}
    have hS1 : IsClosed S1 := Metric.isClosed_sphere.preimage continuous_subtype_val
    have hS2 : IsClosed S2 := Metric.isClosed_sphere.preimage continuous_subtype_val
    have hf1_mem : ∀ v : S1, v.1.1 - e0 ∈ sphereS d := fun v => by
      have hv : ‖v.1.1 - e0‖ = 1 := by
        have h : v.1.1 ∈ Metric.sphere e0 1 := v.2
        simpa [Metric.mem_sphere, dist_eq_norm] using h
      simp [sphereS, hv]
    have hf2_mem : ∀ v : S2, v.1.1 + e0 ∈ sphereS d := fun v => by
      have hv : ‖v.1.1 + e0‖ = 1 := by
        have h : v.1.1 ∈ Metric.sphere (-e0) 1 := v.2
        have : v.1.1 - (-e0) = v.1.1 + e0 := sub_neg_eq_add v.1.1 e0
        simpa [Metric.mem_sphere, dist_eq_norm, this] using h
      simp [sphereS, hv]
    let f1 : C(S1, PointedWedge (sphereS d) (sphereBaseNeg d) (sphereS d) (sphereBasePos d)) :=
      ⟨fun v => ⟨(⟨v.1.1 - e0, hf1_mem v⟩, sphereBasePos d), Or.inr rfl⟩,
        by
          refine Continuous.subtype_mk ?_ _
          refine Continuous.prodMk ?_ continuous_const
          exact ((continuous_subtype_val.comp continuous_subtype_val).sub continuous_const).subtype_mk hf1_mem⟩
    let f2 : C(S2, PointedWedge (sphereS d) (sphereBaseNeg d) (sphereS d) (sphereBasePos d)) :=
      ⟨fun v => ⟨(sphereBaseNeg d, ⟨v.1.1 + e0, hf2_mem v⟩), Or.inl rfl⟩,
        by
          refine Continuous.subtype_mk ?_ _
          refine Continuous.prodMk continuous_const ?_
          exact ((continuous_subtype_val.comp continuous_subtype_val).add continuous_const).subtype_mk hf2_mem⟩
    rw [continuous_iff_isClosed]
    intro s hs
    have hpre : invFunRaw ⁻¹' s =
        (Subtype.val '' (f1 ⁻¹' s)) ∪ (Subtype.val '' (f2 ⁻¹' s)) := by
      ext v
      simp only [Set.mem_preimage, Set.mem_union, Set.mem_image]
      constructor
      · intro hv
        by_cases h1 : v.1 ∈ Metric.sphere e0 1
        · left; refine ⟨⟨v, h1⟩, ?_, rfl⟩
          dsimp only [invFunRaw] at hv
          rw [dite_eq_left_of_eq_true (eq_true h1)] at hv
          exact hv
        · right
          have h2 : v.1 ∈ Metric.sphere (-e0) 1 := v.2.resolve_left h1
          refine ⟨⟨v, h2⟩, ?_, rfl⟩
          dsimp only [invFunRaw] at hv
          rw [dite_eq_right_of_eq_false (eq_false h1)] at hv
          exact hv
      · rintro (⟨⟨w, hw⟩, hws, rfl⟩ | ⟨⟨w, hw⟩, hws, rfl⟩)
        · have h1 : w.1 ∈ Metric.sphere e0 1 := hw
          dsimp only [invFunRaw]
          rw [dite_eq_left_of_eq_true (eq_true h1)]
          exact hws
        · have h2 : w.1 ∈ Metric.sphere (-e0) 1 := hw
          by_cases h1 : w.1 ∈ Metric.sphere e0 1
          · have hw0 : w.1 = 0 := hinter w.1 h1 h2
            have heq : invFunRaw w = f2 ⟨w, hw⟩ := by
              dsimp only [invFunRaw, f2]
              rw [dite_eq_left_of_eq_true (eq_true h1)]
              apply Subtype.ext; apply Prod.ext
              · apply Subtype.ext
                change w.1 - e0 = (sphereBaseNeg d).1
                rw [hw0, zero_sub]; rfl
              · apply Subtype.ext
                change (sphereBasePos d).1 = w.1 + e0
                rw [hw0, zero_add]; rfl
            rw [heq]; exact hws
          · dsimp only [invFunRaw]
            rw [dite_eq_right_of_eq_false (eq_false h1)]
            exact hws
    rw [hpre]
    have hc1 : IsClosed (Subtype.val '' (f1 ⁻¹' s)) :=
      hS1.isClosedEmbedding_subtypeVal.isClosedMap _ (hs.preimage f1.continuous)
    have hc2 : IsClosed (Subtype.val '' (f2 ⁻¹' s)) :=
      hS2.isClosedEmbedding_subtypeVal.isClosedMap _ (hs.preimage f2.continuous)
    exact hc1.union hc2
  exact {
    toFun := fun p => ⟨p.1.1.1 + p.1.2.1, hmem_fwd p⟩
    invFun := invFunRaw
    left_inv := fun p => by
      rcases p with ⟨⟨x, y⟩, hxy⟩
      rcases hxy with hx | hy
      · have hx' : x = sphereBaseNeg d := hx
        have hy_norm : ‖y.1‖ = 1 := by simpa [sphereS, Metric.mem_sphere, dist_zero_right] using y.2
        by_cases h1 : x.1 + y.1 ∈ Metric.sphere e0 1
        · have h2 : x.1 + y.1 ∈ Metric.sphere (-e0) 1 := by
            simp only [Metric.mem_sphere, dist_eq_norm, hx', sphereBaseNeg, e0]
            have : -EuclideanSpace.single (0 : Fin (d + 1)) (1 : ℝ) + y.1 -
                -EuclideanSpace.single (0 : Fin (d + 1)) (1 : ℝ) = y.1 := by abel
            rw [this, hy_norm]
          have h0 : x.1 + y.1 = 0 := hinter _ h1 h2
          have hy_eq : y.1 = e0 := by
            have : -e0 + y.1 = 0 := by simpa [hx', sphereBaseNeg, e0] using h0
            have := congrArg (fun z => e0 + z) this
            simpa using this
          apply Subtype.ext; apply Prod.ext
          · apply Subtype.ext
            dsimp only [invFunRaw]
            rw [dite_eq_left_of_eq_true (eq_true h1)]
            change (x.1 + y.1) - e0 = x.1
            rw [h0, zero_sub, hx']; rfl
          · apply Subtype.ext
            dsimp only [invFunRaw]
            rw [dite_eq_left_of_eq_true (eq_true h1)]
            simp only [sphereBasePos, hy_eq, e0]
        · apply Subtype.ext; apply Prod.ext
          · apply Subtype.ext
            dsimp only [invFunRaw]
            rw [dite_eq_right_of_eq_false (eq_false h1)]
            simp only [hx']
          · apply Subtype.ext
            dsimp only [invFunRaw]
            rw [dite_eq_right_of_eq_false (eq_false h1)]
            simp only [hx', sphereBaseNeg, e0]
            abel
      · have hy' : y = sphereBasePos d := hy
        have hx_norm : ‖x.1‖ = 1 := by simpa [sphereS, Metric.mem_sphere, dist_zero_right] using x.2
        have h1 : x.1 + y.1 ∈ Metric.sphere e0 1 := by
          simp only [Metric.mem_sphere, dist_eq_norm, hy', sphereBasePos, e0]
          have : x.1 + EuclideanSpace.single (0 : Fin (d + 1)) (1 : ℝ) -
              EuclideanSpace.single (0 : Fin (d + 1)) (1 : ℝ) = x.1 := by abel
          rw [this, hx_norm]
        apply Subtype.ext; apply Prod.ext
        · apply Subtype.ext
          dsimp only [invFunRaw]
          rw [dite_eq_left_of_eq_true (eq_true h1)]
          simp only [hy', sphereBasePos, e0]
          abel
        · apply Subtype.ext
          dsimp only [invFunRaw]
          rw [dite_eq_left_of_eq_true (eq_true h1)]
          simp only [hy']
    right_inv := fun v => by
      apply Subtype.ext
      change (invFunRaw v).1.1.1 + (invFunRaw v).1.2.1 = v.1
      by_cases h1 : v.1 ∈ Metric.sphere e0 1
      · simp only [invFunRaw, h1, ↓reduceDIte, sphereBasePos, e0]
        abel
      · simp only [invFunRaw, h1, ↓reduceDIte, sphereBaseNeg, e0]
        abel
    continuous_toFun :=
      ((continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)).add
        (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val))).subtype_mk _
    continuous_invFun := hinv_cont
  }

/-! ## Connectedness, path-connectedness, and components -/

lemma isPathConnected_sphereS (d : ℕ) (hd : 1 ≤ d) : IsPathConnected (sphereS d) := by
  have hrank : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin (d + 1))) := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    exact_mod_cast (by omega : 1 < d + 1)
  exact isPathConnected_sphere hrank (0 : EuclideanSpace ℝ (Fin (d + 1))) (by norm_num : (0 : ℝ) ≤ 1)

lemma isPathConnected_wedgeS (d : ℕ) (hd : 1 ≤ d) : IsPathConnected (wedgeS d) := by
  have hrank : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin (d + 1))) := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    exact_mod_cast (by omega : 1 < d + 1)
  have h1 : IsPathConnected (Metric.sphere (EuclideanSpace.single (0 : Fin (d + 1)) (1 : ℝ)) 1) :=
    isPathConnected_sphere hrank _ (by norm_num)
  have h2 : IsPathConnected (Metric.sphere (-EuclideanSpace.single (0 : Fin (d + 1)) (1 : ℝ)) 1) :=
    isPathConnected_sphere hrank _ (by norm_num)
  have h0_1 : (0 : EuclideanSpace ℝ (Fin (d + 1))) ∈
      Metric.sphere (EuclideanSpace.single (0 : Fin (d + 1)) (1 : ℝ)) 1 := by
    simp
  have h0_2 : (0 : EuclideanSpace ℝ (Fin (d + 1))) ∈
      Metric.sphere (-EuclideanSpace.single (0 : Fin (d + 1)) (1 : ℝ)) 1 := by
    simp
  refine ⟨0, Or.inl h0_1, fun y hy => ?_⟩
  rcases hy with hy1 | hy2
  · exact (h1.joinedIn 0 h0_1 y hy1).mono Set.subset_union_left
  · exact (h2.joinedIn 0 h0_2 y hy2).mono Set.subset_union_right

lemma homotopyEquiv_pathConnectedSpace {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₕ Y) [PathConnectedSpace Y] : PathConnectedSpace X := by
  refine pathConnectedSpace_iff_univ.mpr ?_
  refine ⟨e.invFun (Classical.arbitrary Y), Set.mem_univ _, fun x _ => ?_⟩
  obtain ⟨H⟩ := e.left_inv
  have h1 : Joined (e.invFun (e.toFun x)) x :=
    ⟨{ toFun := fun t => H (t, x)
       continuous_toFun := H.continuous.comp (continuous_id.prodMk continuous_const)
       source' := H.map_zero_left x
       target' := H.map_one_left x }⟩
  have h2 : Joined (e.invFun (Classical.arbitrary Y)) (e.invFun (e.toFun x)) :=
    (PathConnectedSpace.joined (Classical.arbitrary Y) (e.toFun x)).map e.invFun.continuous
  exact joinedIn_univ.mpr (h2.trans h1)

lemma homotopyEquiv_isPathConnected_of_set {E F : Type*} [TopologicalSpace E] [TopologicalSpace F]
    {s : Set E} {t : Set F} (e : s ≃ₕ t) (ht : IsPathConnected t) : IsPathConnected s := by
  have : PathConnectedSpace t := isPathConnected_iff_pathConnectedSpace.mp ht
  have : PathConnectedSpace s := homotopyEquiv_pathConnectedSpace e
  exact isPathConnected_iff_pathConnectedSpace.mpr this

lemma homotopyEquiv_isPathConnected_of_type {E Y : Type*} [TopologicalSpace E] [TopologicalSpace Y]
    {s : Set E} (e : s ≃ₕ Y) [PathConnectedSpace Y] : IsPathConnected s := by
  have : PathConnectedSpace s := homotopyEquiv_pathConnectedSpace e
  exact isPathConnected_iff_pathConnectedSpace.mpr this

lemma homotopyEquiv_empty_iff {E : Type*} [TopologicalSpace E] {s : Set E}
    {Y : Type*} [TopologicalSpace Y] (e : s ≃ₕ Y) : s = ∅ ↔ IsEmpty Y := by
  constructor
  · intro hs
    refine ⟨fun y => ?_⟩
    have hx : (e.invFun y).1 ∈ (∅ : Set E) := hs ▸ (e.invFun y).2
    exact hx
  · intro hY
    by_contra hs
    obtain ⟨x, hx⟩ := Set.nonempty_iff_ne_empty.mpr hs
    exact hY.false (e.toFun ⟨x, hx⟩)

/-- A continuous map from a connected set into a discrete space is constant on that set. -/
lemma eq_of_continuousOn_discrete {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [DiscreteTopology Y] {s : Set X} (hs : IsPreconnected s) {f : X → Y}
    (hf : ContinuousOn f s) {a b : X} (ha : a ∈ s) (hb : b ∈ s) : f a = f b := by
  have himg : IsPreconnected (f '' s) := hs.image f hf
  have hfa : f a ∈ f '' s := ⟨a, ha, rfl⟩
  have hfb : f b ∈ f '' s := ⟨b, hb, rfl⟩
  have hsub := isPreconnected_iff_subset_of_disjoint_closed.mp himg
    {f a} {f a}ᶜ (isClosed_discrete _) (isClosed_discrete _)
    (by simp) (by simp)
  rcases hsub with h | h
  · exact (Set.mem_singleton_iff.mp (h hfb)).symm
  · exact absurd (h hfa) (by simp)

/-- If a subset `s ⊆ E` is homotopy equivalent to a discrete finite space `Fin k`, then `s` has
exactly `k` connected components, and every connected component of `s` is contractible. -/
lemma homotopyEquiv_fin_components {E : Type*} [TopologicalSpace E] {s : Set E} {k : ℕ}
    (e : s ≃ₕ Fin k) :
    numComponents s = (k : ℕ∞) ∧
      ∀ c ∈ s, ContractibleSpace (connectedComponentIn s c) := by
  obtain ⟨H_left⟩ := e.left_inv
  obtain ⟨H_right⟩ := e.right_inv
  have hfg : ∀ i : Fin k, e.toFun (e.invFun i) = i := fun i => by
    have hc : Continuous (fun t : unitInterval => H_right (t, i)) :=
      H_right.continuous.comp (continuous_id.prodMk continuous_const)
    have h01 := eq_of_continuousOn_discrete isPreconnected_univ hc.continuousOn
      (Set.mem_univ (0 : unitInterval)) (Set.mem_univ (1 : unitInterval))
    simpa [H_right.apply_zero, H_right.apply_one] using h01
  have hH_fiber : ∀ (t : unitInterval) (x : s), e.toFun (H_left (t, x)) = e.toFun x := fun t x => by
    have hc : Continuous (fun τ : unitInterval => e.toFun (H_left (τ, x))) :=
      e.toFun.continuous.comp (H_left.continuous.comp (continuous_id.prodMk continuous_const))
    have ht1 := eq_of_continuousOn_discrete isPreconnected_univ hc.continuousOn
      (Set.mem_univ t) (Set.mem_univ (1 : unitInterval))
    simpa [H_left.apply_one] using ht1
  -- Each fiber `F i = {c ∈ s | e.toFun ⟨c, hc⟩ = i}` is contractible and equals `connectedComponentIn s c`
  let F : Fin k → Set E := fun i => {c | ∃ hc : c ∈ s, e.toFun ⟨c, hc⟩ = i}
  have hF_sub : ∀ i, F i ⊆ s := fun i c ⟨hc, _⟩ => hc
  have hF_contr : ∀ i, ContractibleSpace (F i) := fun i => by
    rw [contractible_iff_id_nullhomotopic]
    refine ⟨⟨(e.invFun i).1, ⟨(e.invFun i).2, hfg i⟩⟩, ⟨{
      toFun := fun p =>
        let x : s := ⟨p.2.1, p.2.2.1⟩
        ⟨(H_left (unitInterval.symm p.1, x)).1, (H_left (unitInterval.symm p.1, x)).2, by
          rw [hH_fiber, p.2.2.2]⟩
      continuous_toFun := by
        refine Continuous.subtype_mk ?_ _
        refine continuous_subtype_val.comp (H_left.continuous.comp ?_)
        refine (unitInterval.continuous_symm.comp continuous_fst).prodMk ?_
        exact (continuous_subtype_val.comp continuous_snd).subtype_mk _
      map_zero_left := fun y => by
        apply Subtype.ext
        show (H_left (unitInterval.symm 0, ⟨y.1, y.2.1⟩)).1 = y.1
        rw [unitInterval.symm_zero, H_left.apply_one]
        rfl
      map_one_left := fun y => by
        apply Subtype.ext
        show (H_left (unitInterval.symm 1, ⟨y.1, y.2.1⟩)).1 = (e.invFun i).1
        rw [unitInterval.symm_one, H_left.apply_zero]
        change (e.invFun (e.toFun ⟨y.1, y.2.1⟩)).1 = (e.invFun i).1
        rw [y.2.2]
    }⟩⟩
  have hF_eq_cc : ∀ (c : E) (hc : c ∈ s), connectedComponentIn s c = F (e.toFun ⟨c, hc⟩) := by
    intro c hc
    let i := e.toFun ⟨c, hc⟩
    have hcF : c ∈ F i := ⟨hc, rfl⟩
    have : ContractibleSpace (F i) := hF_contr i
    have hconn : IsConnected (F i) :=
      (isPathConnected_iff_pathConnectedSpace.mpr inferInstance).isConnected
    apply Set.Subset.antisymm
    · intro x hx
      have hxs : x ∈ s := connectedComponentIn_subset s c hx
      refine ⟨hxs, ?_⟩
      let cc : Set s := Subtype.val ⁻¹' connectedComponentIn s c
      have hcc_pre : IsPreconnected cc := by
        have himg : Subtype.val '' cc = connectedComponentIn s c := by
          ext y; simp only [cc, Set.mem_image, Set.mem_preimage, Subtype.exists]
          exact ⟨fun ⟨z, _, hz, heq⟩ => heq ▸ hz,
            fun hy => ⟨y, connectedComponentIn_subset s c hy, hy, rfl⟩⟩
        have hcc_sub : IsPreconnected (connectedComponentIn s c) := isPreconnected_connectedComponentIn
        exact (Topology.IsInducing.subtypeVal.isPreconnected_image (s := cc)).mp (himg.symm ▸ hcc_sub)
      exact (eq_of_continuousOn_discrete hcc_pre e.toFun.continuous.continuousOn
        (mem_connectedComponentIn hc) hx).symm
    · exact hconn.isPreconnected.subset_connectedComponentIn hcF (hF_sub i)
  constructor
  · have himg : connectedComponentIn s '' s = Set.range F := by
      ext t
      constructor
      · rintro ⟨c, hc, rfl⟩
        exact ⟨e.toFun ⟨c, hc⟩, (hF_eq_cc c hc).symm⟩
      · rintro ⟨i, rfl⟩
        exact ⟨(e.invFun i).1, (e.invFun i).2, by
          rw [hF_eq_cc (e.invFun i).1 (e.invFun i).2]
          congr 1
          exact hfg i⟩
    rw [numComponents, himg]
    have hF_inj : Function.Injective F := fun i j hij => by
      have hi : (e.invFun i).1 ∈ F i := ⟨(e.invFun i).2, hfg i⟩
      rw [hij] at hi
      have := hi.2
      rw [hfg i] at this
      exact this
    rw [← Set.image_univ, hF_inj.injOn.encard_image, Set.encard_univ, ENat.card_eq_coe_natCard,
      Nat.card_fin]
  · intro c hc
    rw [hF_eq_cc c hc]
    exact hF_contr (e.toFun ⟨c, hc⟩)

lemma not_isConnected_of_homotopyEquiv_fin {E : Type*} [TopologicalSpace E] {s : Set E} {k : ℕ}
    (hk : 2 ≤ k) (e : s ≃ₕ Fin k) : ¬ IsConnected s := by
  intro hconn
  have hcomp := (homotopyEquiv_fin_components e).1
  obtain ⟨c, hc⟩ := hconn.nonempty
  have hcc : ∀ x ∈ s, connectedComponentIn s x = s := fun x hx =>
    Set.Subset.antisymm (connectedComponentIn_subset s x)
      (hconn.isPreconnected.subset_connectedComponentIn hx Set.Subset.rfl)
  have himg : connectedComponentIn s '' s = {s} := by
    ext t
    simp only [Set.mem_image, Set.mem_singleton_iff]
    exact ⟨fun ⟨x, hx, hxt⟩ => hxt ▸ hcc x hx, fun ht => ⟨c, hc, ht ▸ hcc c hc⟩⟩
  rw [numComponents, himg, Set.encard_singleton] at hcomp
  have hk1 : (1 : ℕ) = k := Nat.cast_injective hcomp
  omega

lemma not_isPathConnected_of_homotopyEquiv_fin {E : Type*} [TopologicalSpace E] {s : Set E} {k : ℕ}
    (hk : 2 ≤ k) (e : s ≃ₕ Fin k) : ¬ IsPathConnected s :=
  fun hp => not_isConnected_of_homotopyEquiv_fin hk e hp.isConnected

end MandelRobinsBoundingErrorAndExactness.PartII
