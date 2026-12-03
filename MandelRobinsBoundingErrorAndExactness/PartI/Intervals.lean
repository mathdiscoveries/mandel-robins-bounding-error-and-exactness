/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import MandelRobinsBoundingErrorAndExactness.PartI.BE

set_option autoImplicit false

/-! Part I, Theorem I.2 (Problem 10):
- `thm_I_2_upper`: `I(p)` has at most `m + 1` closed connected components, `I⁺(p)` has at most `m`
- `thm_I_2_small`: for `n ∈ {2, 3}`, every `p ∈ T(n) \ {0}` has `2` components of `I(p)` and `1` of `I⁺(p)`
- `thm_I_2_sharp`: attainment of `m + 1` and `m` components for every `n ≥ 2`, including in `T(n) ∩ ℤ[x]`. -/

@[expose] public noncomputable section

namespace MandelRobinsBoundingErrorAndExactness

open Polynomial Real Filter Topology
open scoped Classical

/-! ## Section 1: Basic properties of `circleSet n p` and `thm_I_2_small` -/

lemma circleRooted_neg_iff (f : ℝ[X]) : CircleRooted (-f) ↔ CircleRooted f := by
  constructor <;> intro h z hz <;> apply h z <;> simpa [map_neg] using hz

lemma pencil_neg_alpha (n : ℕ) (p : ℝ[X]) (α : ℝ) :
    pencil n p (-α) = -pencil n (-p) α := by
  unfold pencil; rw [map_neg]; ring

lemma mem_circleSet_neg_iff (n : ℕ) (p : ℝ[X]) (α : ℝ) :
    -α ∈ circleSet n p ↔ α ∈ circleSet n (-p) := by
  unfold circleSet
  simp only [Set.mem_ofPred_eq]
  rw [pencil_neg_alpha, circleRooted_neg_iff]

lemma zero_notMem_circleSet {n : ℕ} {p : ℝ[X]} (hp : p ∈ Tspace n) :
    (0 : ℝ) ∉ circleSet n p := by
  intro hcr
  have hpen0 : pencil n p 0 = p := by unfold pencil; simp
  rw [circleSet, Set.mem_ofPred_eq, hpen0] at hcr
  have h0_root : aeval (0 : ℂ) p = 0 := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_at_zero, hp.1 0 (Or.inl rfl), map_zero]
  have hnorm := hcr 0 h0_root
  simp at hnorm

lemma abs_lower_bound_of_mem_circleSet {n : ℕ} (hn : 2 ≤ n) {p : ℝ[X]} (hp : p ∈ Tspace n)
    (hp0 : p ≠ 0) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ α ∈ circleSet n p, δ ≤ |α| := by
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := pos_lower_bound_of_circleRooted hn hp hp0
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := pos_lower_bound_of_circleRooted hn (Tspace_neg hp) (neg_ne_zero.mpr hp0)
  refine ⟨min δ₁ δ₂, lt_min hδ₁_pos hδ₂_pos, fun α hα => ?_⟩
  rcases lt_trichotomy α 0 with hneg | rfl | hpos
  · rw [abs_of_neg hneg]
    have hmem : -α ∈ circleSet n (-p) := by
      have : -(-α) ∈ circleSet n p := by simpa using hα
      exact (mem_circleSet_neg_iff n p (-α)).mp this
    exact le_trans (min_le_right _ _) (hδ₂ (-α) (by linarith) hmem)
  · exact absurd hα (zero_notMem_circleSet hp)
  · rw [abs_of_pos hpos]
    exact le_trans (min_le_left _ _) (hδ₁ α hpos hα)

lemma isClosed_circleSet {n : ℕ} (hn : 2 ≤ n) {p : ℝ[X]} (hp : p ∈ Tspace n) (hp0 : p ≠ 0) :
    IsClosed (circleSet n p) := by
  obtain ⟨δ, hδ_pos, hδ⟩ := abs_lower_bound_of_mem_circleSet hn hp hp0
  rw [← isSeqClosed_iff_isClosed]
  intro αseq α hmem hlim
  have hα_abs : δ ≤ |α| :=
    ge_of_tendsto' (continuous_abs.continuousAt.tendsto.comp hlim) fun k => hδ (αseq k) (hmem k)
  have hα_ne : α ≠ 0 := by intro h0; rw [h0, abs_zero] at hα_abs; linarith
  have hseq_ne : ∀ k, αseq k ≠ 0 := fun k h0 => by
    have := hδ (αseq k) (hmem k); rw [h0, abs_zero] at this; linarith
  exact circleRooted_pencil_of_tendsto hn hp hα_ne hseq_ne hlim hmem

lemma isClosed_connectedComponentIn_of_isClosed {s : Set ℝ} (hs : IsClosed s) {x : ℝ} :
    IsClosed (connectedComponentIn s x) := by
  by_cases hx : x ∈ s
  · have hcl : closure (connectedComponentIn s x) ⊆ s :=
      closure_minimal (connectedComponentIn_subset s x) hs
    have hconn : IsConnected (closure (connectedComponentIn s x)) :=
      (isConnected_connectedComponentIn_iff.mpr hx).closure
    have hsub : closure (connectedComponentIn s x) ⊆ connectedComponentIn s x :=
      hconn.isPreconnected.subset_connectedComponentIn (subset_closure (mem_connectedComponentIn hx)) hcl
    exact isClosed_of_closure_subset hsub
  · rw [connectedComponentIn_eq_empty hx]
    exact isClosed_empty

/-- For any `p ∈ T(n) \ {0}`, `I(p)` contains `(-∞, -cn(-p)]` and `[cn(p), +∞)`. -/
lemma Ici_cn_subset_circleSet {n : ℕ} (hn : 2 ≤ n) {p : ℝ[X]} (hp : p ∈ Tspace n) (hp0 : p ≠ 0) :
    Set.Ici (cn n p) ⊆ circleSet n p :=
  fun _ hα => circleRooted_pencil_of_ge_cn hn hp hp0 hα

lemma Iic_neg_cn_subset_circleSet {n : ℕ} (hn : 2 ≤ n) {p : ℝ[X]} (hp : p ∈ Tspace n) (hp0 : p ≠ 0) :
    Set.Iic (-cn n (-p)) ⊆ circleSet n p := by
  intro α hα
  have hmem : -α ∈ circleSet n (-p) :=
    circleRooted_pencil_of_ge_cn hn (Tspace_neg hp) (neg_ne_zero.mpr hp0) (by linarith [Set.mem_Iic.mp hα])
  have := (mem_circleSet_neg_iff n p (-α)).mpr hmem
  simpa using this

/-- Helper: if `S = (-∞, a] ∪ [b, +∞)` with `a < b`, then `numComponents S = 2` and
if `a < 0 < b` then `numComponents (S ∩ (0, ∞)) = 1`. -/
lemma numComponents_two_rays {a b : ℝ} (hab : a < b) :
    numComponents (Set.Iic a ∪ Set.Ici b) = 2 := by
  set S : Set ℝ := Set.Iic a ∪ Set.Ici b
  have hca : ∀ x ∈ Set.Iic a, connectedComponentIn S x = Set.Iic a := by
    intro x hx
    apply le_antisymm
    · have hsub : connectedComponentIn S x ⊆ Set.Iio b := by
        intro y hy
        by_contra hge
        have hge' : b ≤ y := not_lt.mp hge
        have hxS : x ∈ S := Or.inl hx
        have hconn := (isConnected_connectedComponentIn_iff.mpr hxS).isPreconnected
        have hmid_mem : (a + b) / 2 ∈ connectedComponentIn S x := by
          have hIcc := hconn.Icc_subset (mem_connectedComponentIn hxS) hy
          exact hIcc ⟨by linarith [Set.mem_Iic.mp hx], by linarith⟩
        have hmid_S := connectedComponentIn_subset S x hmid_mem
        rcases hmid_S with h1 | h2
        · linarith [Set.mem_Iic.mp h1]
        · linarith [Set.mem_Ici.mp h2]
      intro y hy
      rcases connectedComponentIn_subset S x hy with h1 | h2
      · exact h1
      · exfalso; linarith [Set.mem_Iio.mp (hsub hy), Set.mem_Ici.mp h2]
    · exact isPreconnected_Iic.subset_connectedComponentIn hx Set.subset_union_left
  have hcb : ∀ x ∈ Set.Ici b, connectedComponentIn S x = Set.Ici b := by
    intro x hx
    apply le_antisymm
    · have hsub : connectedComponentIn S x ⊆ Set.Ioi a := by
        intro y hy
        by_contra hle
        have hle' : y ≤ a := not_lt.mp hle
        have hxS : x ∈ S := Or.inr hx
        have hconn := (isConnected_connectedComponentIn_iff.mpr hxS).isPreconnected
        have hmid_mem : (a + b) / 2 ∈ connectedComponentIn S x := by
          have hIcc := hconn.Icc_subset hy (mem_connectedComponentIn hxS)
          exact hIcc ⟨by linarith, by linarith [Set.mem_Ici.mp hx]⟩
        have hmid_S := connectedComponentIn_subset S x hmid_mem
        rcases hmid_S with h1 | h2
        · linarith [Set.mem_Iic.mp h1]
        · linarith [Set.mem_Ici.mp h2]
      intro y hy
      rcases connectedComponentIn_subset S x hy with h1 | h2
      · exfalso; linarith [Set.mem_Ioi.mp (hsub hy), Set.mem_Iic.mp h1]
      · exact h2
    · exact isPreconnected_Ici.subset_connectedComponentIn hx Set.subset_union_right
  have himg : connectedComponentIn S '' S = {Set.Iic a, Set.Ici b} := by
    ext C
    simp only [Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨x, hx | hx, rfl⟩
      · exact Or.inl (hca x hx)
      · exact Or.inr (hcb x hx)
    · rintro (rfl | rfl)
      · exact ⟨a, Or.inl le_rfl, hca a le_rfl⟩
      · exact ⟨b, Or.inr le_rfl, hcb b le_rfl⟩
  unfold numComponents
  rw [himg, Set.encard_pair]
  intro heq
  have ha_mem : a ∈ Set.Ici b := by rw [← heq]; exact le_rfl
  linarith [Set.mem_Ici.mp ha_mem]

lemma numComponents_Ici (b : ℝ) : numComponents (Set.Ici b) = 1 := by
  have himg : connectedComponentIn (Set.Ici b) '' Set.Ici b = {Set.Ici b} := by
    ext C; simp only [Set.mem_image, Set.mem_singleton_iff]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact le_antisymm (connectedComponentIn_subset _ _)
        (isPreconnected_Ici.subset_connectedComponentIn hx Set.Subset.rfl)
    · rintro rfl
      exact ⟨b, le_rfl, le_antisymm (connectedComponentIn_subset _ _)
        (isPreconnected_Ici.subset_connectedComponentIn le_rfl Set.Subset.rfl)⟩
  unfold numComponents
  rw [himg, Set.encard_singleton]

/-- Theorem I.2, item 2: for `n ∈ {2, 3}` every `p ∈ T(n) \ {0}` has `2` components of `I(p)`
and `1` of `I⁺(p)`. -/
theorem thm_I_2_small (n : ℕ) (hn : n = 2 ∨ n = 3) (p : ℝ[X]) (hp : p ∈ Tspace n) (hp0 : p ≠ 0) :
    numComponents (circleSet n p) = 2 ∧ numComponents (circleSet n p ∩ Set.Ioi 0) = 1 := by
  have hn2 : 2 ≤ n := by omega
  have hm1 : n / 2 = 1 := by omega
  -- For m = 1, P_α(u) = α * 2 * (u - t_0) + c_0 has degree 1, so its unique root is u(α) = t_0 - c_0/(2α)!
  set c0 : ℝ := (cosPoly n p).coeff 0
  have hcos_eq : cosPoly n p = C c0 := by
    have hlt := cosPoly_natDegree_lt hn2 p
    rw [hm1] at hlt
    exact Polynomial.eq_C_of_natDegree_eq_zero (by omega)
  have hc0_ne : c0 ≠ 0 := by
    intro h0; apply hp0
    exact (cosPoly_eq_zero_iff hn2 hp).mp (by rw [hcos_eq, h0, map_zero])
  set t0 : ℝ := tNode0 n ⟨0, by omega⟩
  have ht0_Ioo : -1 < t0 ∧ t0 < 1 := tNode0_mem_Ioo hn2 ⟨0, by omega⟩
  have h2pow : (2 : ℝ) ^ (n / 2) = 2 := by rw [hm1, pow_one]
  have hDn_eq : Dn n = C 2 * (X - C t0) := by
    unfold Dn
    have huniv : (Finset.univ : Finset (Fin (n / 2))) = {⟨0, by omega⟩} := by
      ext i; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]; ext; omega
    rw [huniv, Finset.prod_singleton, h2pow]
  -- CircleRooted (pencil n p α) (for α ≠ 0) ↔ t0 - c0 / (2 * α) ∈ [-1, 1]!
  have hcr_iff : ∀ α : ℝ, α ≠ 0 →
      (α ∈ circleSet n p ↔ -1 ≤ t0 - c0 / (2 * α) ∧ t0 - c0 / (2 * α) ≤ 1) := by
    intro α hα
    unfold circleSet; simp only [Set.mem_ofPred_eq]
    rw [circleRooted_pencil_iff hn2 hp hα]
    constructor
    · rintro ⟨u, hu, hfac⟩
      have hu0 : u ⟨0, by omega⟩ = t0 - c0 / (2 * α) := by
        have hEv := congr_arg (fun q : ℝ[X] => q.eval (u ⟨0, by omega⟩)) hfac
        rw [hDn_eq, hcos_eq] at hEv
        have huniv : (Finset.univ : Finset (Fin (n / 2))) = {⟨0, by omega⟩} := by
          ext i; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]; ext; omega
        rw [huniv, Finset.prod_singleton] at hEv
        simp only [eval_add, eval_mul, eval_sub, eval_X, eval_C, sub_self, mul_zero] at hEv
        field_simp; linarith
      rw [← hu0]; exact hu ⟨0, by omega⟩
    · intro hIcc
      refine ⟨fun _ => t0 - c0 / (2 * α), fun _ => hIcc, ?_⟩
      have huniv : (Finset.univ : Finset (Fin (n / 2))) = {⟨0, by omega⟩} := by
        ext i; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]; ext; omega
      rw [hDn_eq, hcos_eq, huniv, Finset.prod_singleton, h2pow]
      dsimp only
      have hC_eq : C (α * 2) * C (t0 - c0 / (2 * α)) = C (α * 2 * t0 - c0) := by
        rw [← map_mul]; congr 1; field_simp
      conv_rhs => rw [mul_sub, hC_eq]
      rw [map_sub, map_mul, map_mul, map_mul]
      ring
  -- Explicitly characterize circleSet n p = (-∞, a] ∪ [b, +∞) with a < 0 < b!
  rcases lt_or_gt_of_ne hc0_ne with hc0_neg | hc0_pos
  · -- c0 < 0: set a = c0 / (2*(t0 + 1)) < 0 and b = -c0 / (2*(1 - t0)) > 0!
    set a : ℝ := c0 / (2 * (t0 + 1))
    set b : ℝ := -c0 / (2 * (1 - t0))
    have ha_neg : a < 0 := div_neg_of_neg_of_pos hc0_neg (by linarith [ht0_Ioo.1])
    have hb_pos : 0 < b := div_pos (by linarith) (by linarith [ht0_Ioo.2])
    have hset : circleSet n p = Set.Iic a ∪ Set.Ici b := by
      ext α; simp only [Set.mem_union, Set.mem_Iic, Set.mem_Ici]
      by_cases hα0 : α = 0
      · subst hα0; exact ⟨fun h => absurd h (zero_notMem_circleSet hp),
          fun h => by rcases h with h | h <;> linarith⟩
      · rw [hcr_iff α hα0]
        rcases lt_or_gt_of_ne hα0 with hneg | hpos
        · have h1 : t0 - c0 / (2 * α) ≤ 1 := by
            have : 0 < c0 / (2 * α) := div_pos_of_neg_of_neg hc0_neg (by linarith)
            linarith [ht0_Ioo.2]
          constructor
          · rintro ⟨hlo, _⟩
            left; dsimp only [a]
            rw [le_div_iff₀ (by linarith [ht0_Ioo.1])]
            have h2 : c0 / (2 * α) ≤ t0 + 1 := by linarith
            have h3 := (div_le_iff_of_neg (by linarith : 2 * α < 0)).mp h2
            linarith
          · rintro (hle | hge)
            · refine ⟨?_, h1⟩
              dsimp only [a] at hle
              have h2 := (le_div_iff₀ (by linarith [ht0_Ioo.1])).mp hle
              have h3 : c0 / (2 * α) ≤ t0 + 1 := (div_le_iff_of_neg (by linarith : 2 * α < 0)).mpr (by linarith)
              linarith
            · linarith
        · have h1 : -1 ≤ t0 - c0 / (2 * α) := by
            have : c0 / (2 * α) < 0 := div_neg_of_neg_of_pos hc0_neg (by linarith)
            linarith [ht0_Ioo.1]
          constructor
          · rintro ⟨_, hhi⟩
            right; dsimp only [b]
            rw [div_le_iff₀ (by linarith [ht0_Ioo.2])]
            have h2 : -(1 - t0) ≤ c0 / (2 * α) := by linarith
            have h3 := (le_div_iff₀ (by linarith : 0 < 2 * α)).mp h2
            linarith
          · rintro (hle | hge)
            · linarith
            · refine ⟨h1, ?_⟩
              dsimp only [b] at hge
              have h2 := (div_le_iff₀ (by linarith [ht0_Ioo.2])).mp hge
              have h3 : -(1 - t0) ≤ c0 / (2 * α) := (le_div_iff₀ (by linarith : 0 < 2 * α)).mpr (by linarith)
              linarith
    have hpos_set : circleSet n p ∩ Set.Ioi 0 = Set.Ici b := by
      rw [hset]; ext α; simp only [Set.mem_inter_iff, Set.mem_union, Set.mem_Iic, Set.mem_Ici, Set.mem_Ioi]
      constructor
      · rintro ⟨h1 | h2, hpos⟩ <;> linarith
      · intro hge; exact ⟨Or.inr hge, lt_of_lt_of_le hb_pos hge⟩
    rw [hpos_set, hset]
    exact ⟨numComponents_two_rays (by linarith), numComponents_Ici b⟩
  · -- c0 > 0: set a = -c0 / (2*(1 - t0)) < 0 and b = c0 / (2*(t0 + 1)) > 0!
    set a : ℝ := -c0 / (2 * (1 - t0))
    set b : ℝ := c0 / (2 * (t0 + 1))
    have ha_neg : a < 0 := div_neg_of_neg_of_pos (by linarith) (by linarith [ht0_Ioo.2])
    have hb_pos : 0 < b := div_pos hc0_pos (by linarith [ht0_Ioo.1])
    have hset : circleSet n p = Set.Iic a ∪ Set.Ici b := by
      ext α; simp only [Set.mem_union, Set.mem_Iic, Set.mem_Ici]
      by_cases hα0 : α = 0
      · subst hα0; exact ⟨fun h => absurd h (zero_notMem_circleSet hp),
          fun h => by rcases h with h | h <;> linarith⟩
      · rw [hcr_iff α hα0]
        rcases lt_or_gt_of_ne hα0 with hneg | hpos
        · have h1 : -1 ≤ t0 - c0 / (2 * α) := by
            have : c0 / (2 * α) < 0 := div_neg_of_pos_of_neg hc0_pos (by linarith)
            linarith [ht0_Ioo.1]
          constructor
          · rintro ⟨_, hhi⟩
            left; dsimp only [a]
            rw [le_div_iff₀ (by linarith [ht0_Ioo.2])]
            have h2 : -(1 - t0) ≤ c0 / (2 * α) := by linarith
            have h3 := (le_div_iff_of_neg (by linarith : 2 * α < 0)).mp h2
            linarith
          · rintro (hle | hge)
            · refine ⟨h1, ?_⟩
              dsimp only [a] at hle
              have h2 := (le_div_iff₀ (by linarith [ht0_Ioo.2])).mp hle
              have h3 : -(1 - t0) ≤ c0 / (2 * α) := (le_div_iff_of_neg (by linarith : 2 * α < 0)).mpr (by linarith)
              linarith
            · linarith
        · have h1 : t0 - c0 / (2 * α) ≤ 1 := by
            have : 0 < c0 / (2 * α) := div_pos hc0_pos (by linarith)
            linarith [ht0_Ioo.2]
          constructor
          · rintro ⟨hlo, _⟩
            right; dsimp only [b]
            rw [div_le_iff₀ (by linarith [ht0_Ioo.1])]
            have h2 : c0 / (2 * α) ≤ t0 + 1 := by linarith
            have h3 := (div_le_iff₀ (by linarith : 0 < 2 * α)).mp h2
            linarith
          · rintro (hle | hge)
            · linarith
            · refine ⟨?_, h1⟩
              dsimp only [b] at hge
              have h2 := (div_le_iff₀ (by linarith [ht0_Ioo.1])).mp hge
              have h3 : c0 / (2 * α) ≤ t0 + 1 := (div_le_iff₀ (by linarith : 0 < 2 * α)).mpr (by linarith)
              linarith
    have hpos_set : circleSet n p ∩ Set.Ioi 0 = Set.Ici b := by
      rw [hset]; ext α; simp only [Set.mem_inter_iff, Set.mem_union, Set.mem_Iic, Set.mem_Ici, Set.mem_Ioi]
      constructor
      · rintro ⟨h1 | h2, hpos⟩ <;> linarith
      · intro hge; exact ⟨Or.inr hge, lt_of_lt_of_le hb_pos hge⟩
    rw [hpos_set, hset]
    exact ⟨numComponents_two_rays (by linarith), numComponents_Ici b⟩

/-! ## Section 2: `thm_I_2_upper` via Wronskian Multiplicity and Pure IVT -/

/-- Pure algebraic Wronskian multiplicity identity: if `P = α D + Q` has a root `u₀` of
multiplicity `k ≥ 1` where `D(u₀) ≠ 0`, then `W = Q' D - Q D'` has `rootMultiplicity u₀ W = k - 1`. -/
lemma wronskian_rootMultiplicity {D Q : ℝ[X]} {α u₀ : ℝ}
    (hP_ne : C α * D + Q ≠ 0) (_hW_ne : derivative Q * D - Q * derivative D ≠ 0)
    (hD_ne : D.eval u₀ ≠ 0) (hP_root : (C α * D + Q).eval u₀ = 0) :
    (derivative Q * D - Q * derivative D).rootMultiplicity u₀ =
      (C α * D + Q).rootMultiplicity u₀ - 1 := by
  set P : ℝ[X] := C α * D + Q
  set W : ℝ[X] := derivative Q * D - Q * derivative D
  set k : ℕ := P.rootMultiplicity u₀
  have hk_pos : 1 ≤ k :=
    Nat.succ_le_of_lt ((Polynomial.rootMultiplicity_pos hP_ne).mpr hP_root)
  have hW_eq : W = derivative P * D - P * derivative D := by
    dsimp only [W, P]
    rw [derivative_add, derivative_C_mul]; ring
  obtain ⟨G, hPG, hG_ne⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd P hP_ne u₀
  have hG_eval : G.eval u₀ ≠ 0 := by
    intro h0; exact hG_ne (Polynomial.dvd_iff_isRoot.mpr h0)
  have hdP : derivative P =
      C (k : ℝ) * (X - C u₀) ^ (k - 1) * G + (X - C u₀) ^ k * derivative G := by
    conv_lhs => rw [hPG]
    rw [derivative_mul, derivative_pow, derivative_sub, derivative_X, derivative_C, sub_zero, mul_one]
  have hpow_split : (X - C u₀ : ℝ[X]) ^ k = (X - C u₀) ^ (k - 1) * (X - C u₀) := by
    have : k = (k - 1) + 1 := by omega
    conv_lhs => rw [this]
    rw [pow_succ]
  set H : ℝ[X] := C (k : ℝ) * G * D + (X - C u₀) * (derivative G * D - G * derivative D)
  have hW_fac : W = (X - C u₀) ^ (k - 1) * H := by
    rw [hW_eq, hdP]
    conv_lhs => rw [hPG]
    rw [hpow_split]
    dsimp only [H]; ring
  have hH_eval : H.eval u₀ ≠ 0 := by
    dsimp only [H]
    simp only [eval_add, eval_mul, eval_sub, eval_X, eval_C, sub_self, zero_mul, add_zero]
    have hk_r : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    exact mul_ne_zero (mul_ne_zero hk_r hG_eval) hD_ne
  have hH_ne : H ≠ 0 := by intro h0; apply hH_eval; rw [h0, eval_zero]
  have hH_not_dvd : ¬ (X - C u₀) ∣ H := fun hdvd => hH_eval (Polynomial.dvd_iff_isRoot.mp hdvd)
  have hmult_H : H.rootMultiplicity u₀ = 0 :=
    Polynomial.rootMultiplicity_eq_zero_iff.mpr (fun h => absurd h hH_eval)
  rw [hW_fac, Polynomial.rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ (X_sub_C_ne_zero u₀)) hH_ne),
      Polynomial.rootMultiplicity_X_sub_C_pow, hmult_H, add_zero]

/-- Reduced coprime factorization `(Dh, Qh)` of `(Dn n, cosPoly n p)` for `p ∈ Tspace n \ {0}`. -/
lemma exists_reduced_coprime_pencil {n : ℕ} (hn : 2 ≤ n) {p : ℝ[X]} (hp : p ∈ Tspace n) (hp0 : p ≠ 0) :
    ∃ (d : ℕ) (Dh Qh : ℝ[X]),
      1 ≤ d ∧ d ≤ n / 2 ∧
      Dh.Monic ∧ Dh.natDegree = d ∧ Qh ≠ 0 ∧ Qh.natDegree < d ∧
      (∀ u : ℝ, Dh.eval u = 0 → Qh.eval u ≠ 0) ∧
      (derivative Qh * Dh - Qh * derivative Dh ≠ 0) ∧
      (derivative Qh * Dh - Qh * derivative Dh).natDegree ≤ 2 * d - 2 ∧
      ∀ α : ℝ, α ≠ 0 →
        (α ∈ circleSet n p ↔
          (C α * Dh + Qh).roots.card = d ∧ ∀ u ∈ (C α * Dh + Qh).roots, -1 ≤ u ∧ u ≤ 1) := by
  let m : ℕ := n / 2
  have hm1 : 1 ≤ m := by omega
  set S : Finset (Fin m) := Finset.univ.filter (fun i : Fin m => (cosPoly n p).eval (tNode0 n i) ≠ 0)
  set d : ℕ := S.card
  set emb : Fin d ↪o Fin m := S.orderEmbOfFin rfl
  set τ : Fin d → ℝ := fun k => tNode0 n (emb k)
  set g : ℝ[X] := ∏ i ∈ Sᶜ, (X - C (tNode0 n i))
  set Dh : ℝ[X] := ∏ k : Fin d, (X - C (τ k))
  have hDh_monic : Dh.Monic := Polynomial.monic_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)
  have hDh_deg : Dh.natDegree = d := by
    dsimp only [Dh]
    rw [Polynomial.natDegree_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)]
    simp
  have hg_monic : g.Monic := Polynomial.monic_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)
  have hg_deg : g.natDegree = m - d := by
    dsimp only [g]
    rw [Polynomial.natDegree_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)]
    simp only [natDegree_X_sub_C, Finset.sum_const, smul_eq_mul, mul_one, Finset.card_compl,
      Fintype.card_fin]
    rfl
  have hDn_fac : Dn n = C ((2 : ℝ) ^ m) * g * Dh := by
    unfold Dn
    have hprod_S : ∏ i ∈ S, (X - C (tNode0 n i) : ℝ[X]) = Dh := by
      dsimp only [Dh, τ]
      rw [← Finset.prod_image (f := fun i => (X - C (tNode0 n i) : ℝ[X]))
        (fun a _ b _ hab => emb.injective hab)]
      congr 1
      ext i; simp only [Finset.mem_image, Finset.mem_univ, true_and]
      exact ⟨fun hi => ⟨S.orderIsoOfFin rfl |>.symm ⟨i, hi⟩, by
        change (S.orderIsoOfFin rfl ((S.orderIsoOfFin rfl).symm ⟨i, hi⟩) : Fin m) = i
        simp⟩, by rintro ⟨k, rfl⟩; exact Finset.orderEmbOfFin_mem S rfl k⟩
    rw [mul_assoc, ← hprod_S, Finset.prod_compl_mul_prod S]
  have hg_dvd_cos : g ∣ cosPoly n p := by
    apply Finset.prod_dvd_of_coprime
    · intro a _ b _ hab
      exact Polynomial.isCoprime_X_sub_C_of_isUnit_sub
        (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr ((tNode0_strictMono hn).injective.ne hab)))
    · intro i hi
      have hnotS : i ∉ S := Finset.mem_compl.mp hi
      have h0 : (cosPoly n p).eval (tNode0 n i) = 0 := by
        by_contra hne; exact hnotS (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩)
      exact Polynomial.dvd_iff_isRoot.mpr h0
  rcases hg_dvd_cos with ⟨q1, hq1⟩
  have h2m_ne : ((2 : ℝ) ^ m) ≠ 0 := pow_ne_zero m two_ne_zero
  set Qh : ℝ[X] := C (((2 : ℝ) ^ m)⁻¹) * q1
  have hcos_fac : cosPoly n p = C ((2 : ℝ) ^ m) * g * Qh := by
    dsimp only [Qh]
    calc cosPoly n p = g * q1 := hq1
      _ = (C ((2 : ℝ) ^ m) * C (((2 : ℝ) ^ m)⁻¹)) * (g * q1) := by
          rw [← map_mul, mul_inv_cancel₀ h2m_ne, map_one, one_mul]
      _ = C ((2 : ℝ) ^ m) * g * (C (((2 : ℝ) ^ m)⁻¹) * q1) := by ring
  have hQh_ne : Qh ≠ 0 := by
    intro h0; apply hp0
    exact (cosPoly_eq_zero_iff hn hp).mp (by rw [hcos_fac, h0, mul_zero])
  have hdm : d ≤ m := by
    calc S.card ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_le_univ S
      _ = m := by simp
  have hQh_deg : Qh.natDegree < d := by
    have hlt := cosPoly_natDegree_lt hn p
    have hdeg_eq : (cosPoly n p).natDegree = (m - d) + Qh.natDegree := by
      have hCg : (C ((2 : ℝ) ^ m) * g).natDegree = m - d := by
        rw [Polynomial.natDegree_C_mul h2m_ne, hg_deg]
      have hCg_ne : C ((2 : ℝ) ^ m) * g ≠ 0 :=
        mul_ne_zero (by rw [ne_eq, C_eq_zero]; exact h2m_ne) hg_monic.ne_zero
      rw [hcos_fac, Polynomial.natDegree_mul hCg_ne hQh_ne, hCg]
    omega
  have hd1 : 1 ≤ d := by omega
  have hcop : ∀ u : ℝ, Dh.eval u = 0 → Qh.eval u ≠ 0 := by
    intro u hu hQu
    dsimp only [Dh] at hu
    rw [eval_prod_X_sub_C, Finset.prod_eq_zero_iff] at hu
    rcases hu with ⟨k, _, hk⟩
    have hu_eq : u = τ k := sub_eq_zero.mp hk
    have hmemS : emb k ∈ S := Finset.orderEmbOfFin_mem S rfl k
    have hne : (cosPoly n p).eval (τ k) ≠ 0 := (Finset.mem_filter.mp hmemS).2
    apply hne
    rw [hcos_fac, eval_mul, ← hu_eq, hQu, mul_zero]
  set W : ℝ[X] := derivative Qh * Dh - Qh * derivative Dh
  have hW_ne : W ≠ 0 := by
    intro hW0
    have heq : derivative Qh * Dh = Qh * derivative Dh := sub_eq_zero.mp hW0
    set k0 : Fin d := ⟨0, hd1⟩
    have hEv := congr_arg (fun f : ℝ[X] => f.eval (τ k0)) heq
    have hDh0 : Dh.eval (τ k0) = 0 := by
      dsimp only [Dh]; rw [eval_prod_X_sub_C]
      exact Finset.prod_eq_zero (Finset.mem_univ k0) (sub_self _)
    rw [eval_mul, hDh0, mul_zero, eval_mul] at hEv
    have hQh_ne0 : Qh.eval (τ k0) ≠ 0 := hcop (τ k0) hDh0
    have hdDh0 : (derivative Dh).eval (τ k0) = 0 :=
      (mul_eq_zero.mp hEv.symm).resolve_left hQh_ne0
    have hderiv_Dh : (derivative Dh).eval (τ k0) = ∏ j ∈ Finset.univ.erase k0, (τ k0 - τ j) := by
      have hfac : Dh = (X - C (τ k0)) * ∏ j ∈ Finset.univ.erase k0, (X - C (τ j)) := by
        dsimp only [Dh]
        exact (Finset.mul_prod_erase Finset.univ (fun j : Fin d => (X - C (τ j) : ℝ[X]))
          (Finset.mem_univ k0)).symm
      rw [hfac, derivative_mul, derivative_sub, derivative_X, derivative_C, sub_zero,
          eval_add, eval_mul, eval_one, one_mul, eval_mul, eval_sub, eval_X, eval_C,
          sub_self, zero_mul, add_zero, eval_prod]
      simp only [eval_sub, eval_X, eval_C]
    rw [hderiv_Dh] at hdDh0
    rw [Finset.prod_eq_zero_iff] at hdDh0
    rcases hdDh0 with ⟨j, hj, hsub⟩
    have hj_ne : j ≠ k0 := (Finset.mem_erase.mp hj).1
    have hτ_strict : StrictMono τ := fun a b hab => (tNode0_strictMono hn) (emb.strictMono hab)
    exact hj_ne (hτ_strict.injective (sub_eq_zero.mp hsub).symm)
  have hW_deg : W.natDegree ≤ 2 * d - 2 := by
    dsimp only [W]
    have h1 : (derivative Qh * Dh).natDegree ≤ 2 * d - 2 := by
      by_cases hd1_eq : d = 1
      · have hQh0 : Qh.natDegree = 0 := by omega
        have hQhC : Qh = C (Qh.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hQh0
        rw [hQhC, derivative_C, zero_mul, natDegree_zero]
        exact Nat.zero_le _
      · have ha : (derivative Qh).natDegree ≤ d - 2 := by
          have := Polynomial.natDegree_derivative_le Qh; omega
        have hb := Polynomial.natDegree_mul_le (p := derivative Qh) (q := Dh)
        rw [hDh_deg] at hb; omega
    have h2 : (Qh * derivative Dh).natDegree ≤ 2 * d - 2 := by
      have ha : (derivative Dh).natDegree ≤ d - 1 := by
        have := Polynomial.natDegree_derivative_le Dh; rw [hDh_deg] at this; omega
      have hb := Polynomial.natDegree_mul_le (p := Qh) (q := derivative Dh)
      omega
    exact le_trans (Polynomial.natDegree_sub_le _ _) (max_le h1 h2)
  refine ⟨d, Dh, Qh, hd1, hdm, hDh_monic, hDh_deg, hQh_ne, hQh_deg, hcop, hW_ne, hW_deg, ?_⟩
  intro α hα
  set Ph : ℝ[X] := C α * Dh + Qh
  have hCαDh_deg : (C α * Dh).natDegree = d := by rw [Polynomial.natDegree_C_mul hα, hDh_deg]
  have hPh_deg : Ph.natDegree = d := by
    dsimp only [Ph]
    rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (by rw [hCαDh_deg]; exact hQh_deg), hCαDh_deg]
  have hPh_lc : Ph.leadingCoeff = α := by
    dsimp only [Ph]
    rw [add_comm, Polynomial.leadingCoeff_add_of_degree_lt
        (Polynomial.degree_lt_degree (by rw [hCαDh_deg]; exact hQh_deg)),
        leadingCoeff_mul, leadingCoeff_C, hDh_monic.leadingCoeff, mul_one]
  have hPh_ne : Ph ≠ 0 := by intro h0; rw [h0, leadingCoeff_zero] at hPh_lc; exact hα hPh_lc.symm
  have hfull_fac : C α * Dn n + cosPoly n p = C ((2 : ℝ) ^ m) * g * Ph := by
    rw [hDn_fac, hcos_fac]; dsimp only [Ph]; ring
  have hg_roots : g.roots = (Sᶜ.val).map (tNode0 n) := by
    dsimp only [g]
    rw [Polynomial.roots_prod _ _ hg_monic.ne_zero]
    simp only [Polynomial.roots_X_sub_C, Multiset.bind_singleton]
  have hCg_ne : C ((2 : ℝ) ^ m) * g ≠ 0 :=
    mul_ne_zero (by rw [ne_eq, C_eq_zero]; exact h2m_ne) hg_monic.ne_zero
  unfold circleSet; simp only [Set.mem_ofPred_eq]
  rw [circleRooted_pencil_iff hn hp hα]
  constructor
  · rintro ⟨u, hu_Icc, hfac⟩
    have hroots_eq : (C α * Dn n + cosPoly n p).roots =
        (Finset.univ.val : Multiset (Fin m)).map u := by
      rw [hfac, Polynomial.roots_C_mul _ (mul_ne_zero hα h2m_ne),
          Polynomial.roots_prod _ _ (Finset.prod_ne_zero_iff.mpr fun _ _ => X_sub_C_ne_zero _)]
      simp only [Polynomial.roots_X_sub_C, Multiset.bind_singleton]
    have hroots_split : (C α * Dn n + cosPoly n p).roots = g.roots + Ph.roots := by
      rw [hfull_fac, Polynomial.roots_mul (mul_ne_zero hCg_ne hPh_ne),
          Polynomial.roots_C_mul _ h2m_ne]
    have hcard_full : (C α * Dn n + cosPoly n p).roots.card = m := by
      rw [hroots_eq, Multiset.card_map]; simp [m]
    have hcard_g : g.roots.card = m - d := by
      rw [hg_roots, Multiset.card_map]
      change Sᶜ.card = m - d
      rw [Finset.card_compl, Fintype.card_fin]
    have hcard_Ph : Ph.roots.card = d := by
      rw [hroots_split, Multiset.card_add, hcard_g] at hcard_full; omega
    refine ⟨hcard_Ph, fun r hr => ?_⟩
    have hr_full : r ∈ (C α * Dn n + cosPoly n p).roots := by
      rw [hroots_split]; exact Multiset.mem_add.mpr (Or.inr hr)
    rw [hroots_eq, Multiset.mem_map] at hr_full
    rcases hr_full with ⟨i, _, rfl⟩
    exact hu_Icc i
  · rintro ⟨hcard_Ph, hPh_Icc⟩
    have hPh_prod : Ph = C α * (Ph.roots.map fun r => X - C r).prod := by
      have h := Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C (p := Ph)
        (by rw [hcard_Ph, hPh_deg])
      rw [hPh_lc] at h
      exact h.symm
    have hfull_prod : C α * Dn n + cosPoly n p =
        C (α * (2 : ℝ) ^ m) * ((g.roots + Ph.roots).map fun r => X - C r).prod := by
      have hg_prod : (g.roots.map fun r => X - C r).prod = g := by
        rw [hg_roots, Multiset.map_map]; rfl
      rw [Multiset.map_add, Multiset.prod_add, hg_prod]
      conv_lhs => rw [hfull_fac, hPh_prod]
      rw [map_mul]; ring
    set R := g.roots + Ph.roots
    have hR_card : R.card = m := by
      have hg_card : g.roots.card = m - d := by
        rw [hg_roots, Multiset.card_map]
        change Sᶜ.card = m - d
        rw [Finset.card_compl, Fintype.card_fin]
      dsimp only [R]; rw [Multiset.card_add, hg_card, hcard_Ph]; omega
    let l : List ℝ := R.toList
    have hl : (l : Multiset ℝ) = R := Multiset.coe_toList R
    have hl_len : l.length = m := by
      dsimp only [l]; rw [Multiset.length_toList, hR_card]
    let u : Fin m → ℝ := fun i => l.get ⟨i.1, by omega⟩
    have hu_Icc : ∀ i : Fin m, -1 ≤ u i ∧ u i ≤ 1 := by
      intro i
      have hmem : u i ∈ R := by
        rw [← hl, Multiset.mem_coe]; exact List.get_mem l ⟨i.1, by omega⟩
      rcases Multiset.mem_add.mp hmem with hg_m | hPh_m
      · rw [hg_roots, Multiset.mem_map] at hg_m
        rcases hg_m with ⟨j, _, hj_eq⟩
        rw [← hj_eq]
        have h := tNode0_mem_Ioo hn j
        exact ⟨le_of_lt h.1, le_of_lt h.2⟩
      · exact hPh_Icc (u i) hPh_m
    refine ⟨u, hu_Icc, ?_⟩
    rw [hfull_prod]
    congr 1
    have hms : R = (Finset.univ.val : Multiset (Fin m)).map u := by
      rw [← hl]
      have hlist : l = List.ofFn u := by
        apply List.ext_getElem (by simp [hl_len])
        intro k hk1 hk2; simp [u]
      rw [hlist]
      have hfin : (Finset.univ.val : Multiset (Fin m)) = (List.finRange m : Multiset (Fin m)) := rfl
      rw [hfin, Multiset.map_coe, List.ofFn_eq_map]
    rw [hms, Multiset.map_map]; rfl

/-- Local one-sided root-loss predicates for `Ph α = C α * Dh + Qh` at a root `u₀ ∈ [-1, 1]`
with `Dh(u₀) ≠ 0` and `α₀ = -Qh(u₀)/Dh(u₀)`. -/
def losesRight (Dh Qh : ℝ[X]) (u₀ : ℝ) : Prop :=
  Dh.eval u₀ ≠ 0 ∧ u₀ ∈ Set.Icc (-1 : ℝ) 1 ∧
  let α₀ := -Qh.eval u₀ / Dh.eval u₀
  ∀ δ₀ : ℝ, 0 < δ₀ → ∃ δ ∈ Set.Ioo 0 δ₀, ∀ ε : ℝ, 0 < ε →
    ∃ α ∈ Set.Ioo α₀ (α₀ + ε),
      Multiset.countP (fun x : ℝ => x ∈ Set.Icc (max (-1) (u₀ - δ)) (min 1 (u₀ + δ)))
        (C α * Dh + Qh).roots < (C α₀ * Dh + Qh).rootMultiplicity u₀

def losesLeft (Dh Qh : ℝ[X]) (u₀ : ℝ) : Prop :=
  Dh.eval u₀ ≠ 0 ∧ u₀ ∈ Set.Icc (-1 : ℝ) 1 ∧
  let α₀ := -Qh.eval u₀ / Dh.eval u₀
  ∀ δ₀ : ℝ, 0 < δ₀ → ∃ δ ∈ Set.Ioo 0 δ₀, ∀ ε : ℝ, 0 < ε →
    ∃ α ∈ Set.Ioo (α₀ - ε) α₀,
      Multiset.countP (fun x : ℝ => x ∈ Set.Icc (max (-1) (u₀ - δ)) (min 1 (u₀ + δ)))
        (C α * Dh + Qh).roots < (C α₀ * Dh + Qh).rootMultiplicity u₀

private lemma countP_ge_one_of_sign_change {P : ℝ[X]} {a b : ℝ} (lo hi : ℝ)
    (hlo : lo ≤ a) (hab : a < b) (hhi : b ≤ hi) (hprod_neg : P.eval a * P.eval b < 0) :
    1 ≤ Multiset.countP (fun x : ℝ => x ∈ Set.Icc lo hi) P.roots := by
  have hP_ne : P ≠ 0 := by
    intro h0; rw [h0, eval_zero, zero_mul] at hprod_neg; linarith
  obtain ⟨r, hr_Ioo, hr_zero⟩ : ∃ r ∈ Set.Ioo a b, P.eval r = 0 := by
    have hcont : ContinuousOn (fun x => P.eval x) (Set.Icc a b) := P.continuous.continuousOn
    rcases lt_or_gt_of_ne (left_ne_zero_of_mul (ne_of_lt hprod_neg)) with ha_neg | ha_pos
    · exact intermediate_value_Ioo (le_of_lt hab) hcont ⟨ha_neg, by nlinarith⟩
    · exact intermediate_value_Ioo' (le_of_lt hab) hcont ⟨by nlinarith, ha_pos⟩
  have hr_in : r ∈ P.roots := (Polynomial.mem_roots hP_ne).mpr hr_zero
  have hr_J : r ∈ Set.Icc lo hi := ⟨by linarith [hr_Ioo.1], by linarith [hr_Ioo.2]⟩
  exact Nat.succ_le_of_lt (Multiset.countP_pos.mpr ⟨r, hr_in, hr_J⟩)

private lemma countP_ge_two_of_two_sign_changes {P : ℝ[X]} {a b c : ℝ} (lo hi : ℝ)
    (hlo : lo ≤ a) (hab : a < b) (hbc : b < c) (hhi : c ≤ hi)
    (h1 : P.eval a * P.eval b < 0) (h2 : P.eval b * P.eval c < 0) :
    2 ≤ Multiset.countP (fun x : ℝ => x ∈ Set.Icc lo hi) P.roots := by
  have hP_ne : P ≠ 0 := by
    intro h0; rw [h0, eval_zero, zero_mul] at h1; linarith
  obtain ⟨r₁, hr₁_Ioo, hr₁_zero⟩ : ∃ r ∈ Set.Ioo a b, P.eval r = 0 := by
    have hcont : ContinuousOn (fun x => P.eval x) (Set.Icc a b) := P.continuous.continuousOn
    rcases lt_or_gt_of_ne (left_ne_zero_of_mul (ne_of_lt h1)) with ha_neg | ha_pos
    · exact intermediate_value_Ioo (le_of_lt hab) hcont ⟨ha_neg, by nlinarith⟩
    · exact intermediate_value_Ioo' (le_of_lt hab) hcont ⟨by nlinarith, ha_pos⟩
  obtain ⟨r₂, hr₂_Ioo, hr₂_zero⟩ : ∃ r ∈ Set.Ioo b c, P.eval r = 0 := by
    have hcont : ContinuousOn (fun x => P.eval x) (Set.Icc b c) := P.continuous.continuousOn
    rcases lt_or_gt_of_ne (left_ne_zero_of_mul (ne_of_lt h2)) with hb_neg | hb_pos
    · exact intermediate_value_Ioo (le_of_lt hbc) hcont ⟨hb_neg, by nlinarith⟩
    · exact intermediate_value_Ioo' (le_of_lt hbc) hcont ⟨by nlinarith, hb_pos⟩
  have hr_ne : r₁ ≠ r₂ := ne_of_lt (lt_trans hr₁_Ioo.2 hr₂_Ioo.1)
  set F : Multiset ℝ := Multiset.filter (fun x : ℝ => x ∈ Set.Icc lo hi) P.roots
  have hmem1 : r₁ ∈ F := Multiset.mem_filter.mpr ⟨(Polynomial.mem_roots hP_ne).mpr hr₁_zero,
    ⟨by linarith [hr₁_Ioo.1], by linarith [hr₁_Ioo.2]⟩⟩
  have hmem2 : r₂ ∈ F := Multiset.mem_filter.mpr ⟨(Polynomial.mem_roots hP_ne).mpr hr₂_zero,
    ⟨by linarith [hr₂_Ioo.1], by linarith [hr₂_Ioo.2]⟩⟩
  have hsub : ({r₁, r₂} : Finset ℝ) ⊆ F.toFinset := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx2
    · exact Multiset.mem_toFinset.mpr hmem1
    · rw [Finset.mem_singleton.mp hx2]; exact Multiset.mem_toFinset.mpr hmem2
  rw [Multiset.countP_eq_card_filter]
  calc 2 = ({r₁, r₂} : Finset ℝ).card := (Finset.card_pair hr_ne).symm
    _ ≤ F.toFinset.card := Finset.card_le_card hsub
    _ ≤ F.card := Multiset.toFinset_card_le F

private lemma eval_perturb_same_sign {Dh Qh : ℝ[X]} {α₀ α x : ℝ}
    (hPx_ne : (C α₀ * Dh + Qh).eval x ≠ 0)
    (hlt : |α - α₀| < |(C α₀ * Dh + Qh).eval x| / (|Dh.eval x| + 1)) :
    0 < (C α * Dh + Qh).eval x * (C α₀ * Dh + Qh).eval x := by
  set P₀ : ℝ[X] := C α₀ * Dh + Qh
  have hP_eq : C α * Dh + Qh = P₀ + C (α - α₀) * Dh := by dsimp only [P₀]; rw [map_sub]; ring
  rw [hP_eq, eval_add, eval_mul, eval_C]
  have hden_pos : 0 < |Dh.eval x| + 1 := by linarith [abs_nonneg (Dh.eval x)]
  have hstep : |(α - α₀) * Dh.eval x| < |P₀.eval x| := by
    rw [abs_mul]
    calc |α - α₀| * |Dh.eval x|
        < (|P₀.eval x| / (|Dh.eval x| + 1)) * (|Dh.eval x| + 1) := by
          have hdiv_pos : 0 < |P₀.eval x| / (|Dh.eval x| + 1) := div_pos (abs_pos.mpr hPx_ne) hden_pos
          nlinarith [abs_nonneg (Dh.eval x)]
      _ = |P₀.eval x| := div_mul_cancel₀ _ (ne_of_gt hden_pos)
  have h1 := neg_abs_le ((α - α₀) * Dh.eval x * P₀.eval x)
  rw [abs_mul] at h1
  have h2 : |(α - α₀) * Dh.eval x| * |P₀.eval x| < |P₀.eval x| * |P₀.eval x| :=
    mul_lt_mul_of_pos_right hstep (abs_pos.mpr hPx_ne)
  rw [← sq, sq_abs] at h2
  nlinarith

private lemma mul_neg_of_mul_neg_of_mul_pos {a b c : ℝ} (h1 : a * b < 0) (h2 : 0 < c * b) :
    a * c < 0 := by
  have hb_ne : b ≠ 0 := right_ne_zero_of_mul (ne_of_lt h1)
  have hb_sq : 0 < b * b := mul_self_pos.mpr hb_ne
  have hprod : (a * c) * (b * b) = (a * b) * (c * b) := by ring
  have hneg : (a * b) * (c * b) < 0 := mul_neg_of_neg_of_pos h1 h2
  nlinarith

private lemma local_loss_bdry_k1 {Dh Qh G : ℝ[X]} {u₀ δ₁ : ℝ}
    (hD_ne : Dh.eval u₀ ≠ 0) (hbdry : u₀ = -1 ∨ u₀ = 1)
    (hPG : C (-Qh.eval u₀ / Dh.eval u₀) * Dh + Qh = (X - C u₀) ^ 1 * G)
    (hG_ne : G.eval u₀ ≠ 0) (hδ₁_pos : 0 < δ₁)
    (hδ₁_G : ∀ x : ℝ, |x - u₀| ≤ δ₁ → 0 < G.eval x * G.eval u₀) :
    ¬ (losesLeft Dh Qh u₀ ∧ losesRight Dh Qh u₀) := by
  rintro ⟨hL, hR⟩
  set α₀ : ℝ := -Qh.eval u₀ / Dh.eval u₀
  set P₀ : ℝ[X] := C α₀ * Dh + Qh
  have hP₀_root : P₀.eval u₀ = 0 := by
    dsimp only [P₀, α₀]; simp only [eval_add, eval_mul, eval_C]; field_simp; ring
  have hP₀_mult1 : P₀.rootMultiplicity u₀ = 1 := by
    have hG_not_dvd : ¬ (X - C u₀) ∣ G := fun hd => hG_ne (Polynomial.dvd_iff_isRoot.mp hd)
    have hG_ne0 : G ≠ 0 := fun h0 => hG_ne (by rw [h0, eval_zero])
    rw [hPG, Polynomial.rootMultiplicity_mul (mul_ne_zero (pow_ne_zero 1 (X_sub_C_ne_zero u₀)) hG_ne0),
        Polynomial.rootMultiplicity_X_sub_C_pow,
        Polynomial.rootMultiplicity_eq_zero_iff.mpr (fun h => absurd h hG_ne), add_zero]
  set δ₀ : ℝ := min δ₁ 1
  have hδ₀_pos : 0 < δ₀ := lt_min hδ₁_pos zero_lt_one
  have hP_eval_u0 : ∀ α : ℝ, (C α * Dh + Qh).eval u₀ = (α - α₀) * Dh.eval u₀ := by
    intro α
    have hP_eq : C α * Dh + Qh = P₀ + C (α - α₀) * Dh := by dsimp only [P₀]; rw [map_sub]; ring
    rw [hP_eq, eval_add, hP₀_root, zero_add, eval_mul, eval_C]
  rcases hbdry with rfl | rfl
  · -- u₀ = -1: interior neighbor is -1 + δ; P₀(-1 + δ) = δ * G(-1 + δ)
    have hcheck_side : ∀ (hside : ∀ δ₀' > 0, ∃ δ ∈ Set.Ioo 0 δ₀', ∀ ε > 0,
        ∃ α : ℝ, |α - α₀| < ε ∧ (α - α₀) * (Dh.eval (-1) * G.eval (-1)) < 0 ∧
          Multiset.countP (fun x : ℝ => x ∈ Set.Icc (max (-1) (-1 - δ)) (min 1 (-1 + δ)))
            (C α * Dh + Qh).roots < 1), False := by
      intro hside
      obtain ⟨δ, hδ_Ioo, hδ_S⟩ := hside δ₀ hδ₀_pos
      have hδ_le_δ1 : δ ≤ δ₁ := le_trans (le_of_lt hδ_Ioo.2) (min_le_left _ _)
      have hδ_le_1 : δ ≤ 1 := le_trans (le_of_lt hδ_Ioo.2) (min_le_right _ _)
      have hG_same : 0 < G.eval (-1 + δ) * G.eval (-1) := hδ₁_G (-1 + δ) (by
        rw [show -1 + δ - -1 = δ by ring, abs_of_pos hδ_Ioo.1]; exact hδ_le_δ1)
      have hP₀_val : P₀.eval (-1 + δ) = δ * G.eval (-1 + δ) := by
        rw [hPG, pow_one, eval_mul, eval_sub, eval_X, eval_C]; ring
      have hP₀_ne : P₀.eval (-1 + δ) ≠ 0 := by
        rw [hP₀_val]; exact mul_ne_zero (ne_of_gt hδ_Ioo.1) (left_ne_zero_of_mul (ne_of_gt hG_same))
      set ε : ℝ := |P₀.eval (-1 + δ)| / (|Dh.eval (-1 + δ)| + 1)
      have hε_pos : 0 < ε := div_pos (abs_pos.mpr hP₀_ne) (by linarith [abs_nonneg (Dh.eval (-1 + δ))])
      obtain ⟨α, hα_dist, hα_opp, hα_lt⟩ := hδ_S ε hε_pos
      have hP_pt : 0 < (C α * Dh + Qh).eval (-1 + δ) * P₀.eval (-1 + δ) :=
        eval_perturb_same_sign hP₀_ne hα_dist
      have h1 : (C α * Dh + Qh).eval (-1) * P₀.eval (-1 + δ) < 0 := by
        rw [hP_eval_u0 α, hP₀_val]
        have hG_sq : 0 < G.eval (-1) * G.eval (-1) := mul_self_pos.mpr hG_ne
        have hprod : ((α - α₀) * Dh.eval (-1) * (δ * G.eval (-1 + δ))) * (G.eval (-1) * G.eval (-1)) =
            δ * ((α - α₀) * (Dh.eval (-1) * G.eval (-1))) * (G.eval (-1 + δ) * G.eval (-1)) := by ring
        have hneg : δ * ((α - α₀) * (Dh.eval (-1) * G.eval (-1))) * (G.eval (-1 + δ) * G.eval (-1)) < 0 :=
          mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hδ_Ioo.1 hα_opp) hG_same
        nlinarith
      have hsign_prod : (C α * Dh + Qh).eval (-1) * (C α * Dh + Qh).eval (-1 + δ) < 0 :=
        mul_neg_of_mul_neg_of_mul_pos h1 hP_pt
      have hge1 := countP_ge_one_of_sign_change (max (-1) (-1 - δ)) (min 1 (-1 + δ))
        (by simp; linarith [hδ_Ioo.1]) (by linarith [hδ_Ioo.1]) (by simp; linarith) hsign_prod
      omega
    rcases lt_or_gt_of_ne (mul_ne_zero hD_ne hG_ne) with hneg | hpos
    · exact hcheck_side fun δ₀' hδ₀' => by
        obtain ⟨δ, hδ, h⟩ := hR.2.2 δ₀' hδ₀'
        exact ⟨δ, hδ, fun ε hε => let ⟨α, hα, hlt⟩ := h ε hε;
          ⟨α, by rw [abs_of_pos (by linarith [hα.1])]; linarith [hα.2],
           mul_neg_of_pos_of_neg (by linarith [hα.1]) hneg, by rwa [← hP₀_mult1]⟩⟩
    · exact hcheck_side fun δ₀' hδ₀' => by
        obtain ⟨δ, hδ, h⟩ := hL.2.2 δ₀' hδ₀'
        exact ⟨δ, hδ, fun ε hε => let ⟨α, hα, hlt⟩ := h ε hε;
          ⟨α, by rw [abs_of_neg (by linarith [hα.2])]; linarith [hα.1],
           mul_neg_of_neg_of_pos (by linarith [hα.2]) hpos, by rwa [← hP₀_mult1]⟩⟩
  · -- u₀ = 1: interior neighbor is 1 - δ; P₀(1 - δ) = -δ * G(1 - δ)
    have hcheck_side : ∀ (hside : ∀ δ₀' > 0, ∃ δ ∈ Set.Ioo 0 δ₀', ∀ ε > 0,
        ∃ α : ℝ, |α - α₀| < ε ∧ (α - α₀) * (Dh.eval 1 * G.eval 1) > 0 ∧
          Multiset.countP (fun x : ℝ => x ∈ Set.Icc (max (-1) (1 - δ)) (min 1 (1 + δ)))
            (C α * Dh + Qh).roots < 1), False := by
      intro hside
      obtain ⟨δ, hδ_Ioo, hδ_S⟩ := hside δ₀ hδ₀_pos
      have hδ_le_δ1 : δ ≤ δ₁ := le_trans (le_of_lt hδ_Ioo.2) (min_le_left _ _)
      have hδ_le_1 : δ ≤ 1 := le_trans (le_of_lt hδ_Ioo.2) (min_le_right _ _)
      have hG_same : 0 < G.eval (1 - δ) * G.eval 1 := hδ₁_G (1 - δ) (by
        rw [show 1 - δ - 1 = -δ by ring, abs_neg, abs_of_pos hδ_Ioo.1]; exact hδ_le_δ1)
      have hP₀_val : P₀.eval (1 - δ) = -δ * G.eval (1 - δ) := by
        rw [hPG, pow_one, eval_mul, eval_sub, eval_X, eval_C]; ring
      have hP₀_ne : P₀.eval (1 - δ) ≠ 0 := by
        rw [hP₀_val]; exact mul_ne_zero (by linarith [hδ_Ioo.1]) (left_ne_zero_of_mul (ne_of_gt hG_same))
      set ε : ℝ := |P₀.eval (1 - δ)| / (|Dh.eval (1 - δ)| + 1)
      have hε_pos : 0 < ε := div_pos (abs_pos.mpr hP₀_ne) (by linarith [abs_nonneg (Dh.eval (1 - δ))])
      obtain ⟨α, hα_dist, hα_pos, hα_lt⟩ := hδ_S ε hε_pos
      have hP_pt : 0 < (C α * Dh + Qh).eval (1 - δ) * P₀.eval (1 - δ) :=
        eval_perturb_same_sign hP₀_ne hα_dist
      have h1 : (C α * Dh + Qh).eval 1 * P₀.eval (1 - δ) < 0 := by
        rw [hP_eval_u0 α, hP₀_val]
        have hG_sq : 0 < G.eval 1 * G.eval 1 := mul_self_pos.mpr hG_ne
        have hprod : ((α - α₀) * Dh.eval 1 * (-δ * G.eval (1 - δ))) * (G.eval 1 * G.eval 1) =
            -(δ * ((α - α₀) * (Dh.eval 1 * G.eval 1)) * (G.eval (1 - δ) * G.eval 1)) := by ring
        have hpos' : 0 < δ * ((α - α₀) * (Dh.eval 1 * G.eval 1)) * (G.eval (1 - δ) * G.eval 1) :=
          mul_pos (mul_pos hδ_Ioo.1 hα_pos) hG_same
        nlinarith
      have hsign_prod : (C α * Dh + Qh).eval (1 - δ) * (C α * Dh + Qh).eval 1 < 0 := by
        rw [mul_comm]; exact mul_neg_of_mul_neg_of_mul_pos h1 hP_pt
      have hge1 := countP_ge_one_of_sign_change (max (-1) (1 - δ)) (min 1 (1 + δ))
        (by simp; linarith) (by linarith [hδ_Ioo.1]) (by simp; linarith [hδ_Ioo.1]) hsign_prod
      omega
    rcases lt_or_gt_of_ne (mul_ne_zero hD_ne hG_ne) with hneg | hpos
    · exact hcheck_side fun δ₀' hδ₀' => by
        obtain ⟨δ, hδ, h⟩ := hL.2.2 δ₀' hδ₀'
        exact ⟨δ, hδ, fun ε hε => let ⟨α, hα, hlt⟩ := h ε hε;
          ⟨α, by rw [abs_of_neg (by linarith [hα.2])]; linarith [hα.1],
           mul_pos_of_neg_of_neg (by linarith [hα.2]) hneg, by rwa [← hP₀_mult1]⟩⟩
    · exact hcheck_side fun δ₀' hδ₀' => by
        obtain ⟨δ, hδ, h⟩ := hR.2.2 δ₀' hδ₀'
        exact ⟨δ, hδ, fun ε hε => let ⟨α, hα, hlt⟩ := h ε hε;
          ⟨α, by rw [abs_of_pos (by linarith [hα.1])]; linarith [hα.2],
           mul_pos (by linarith [hα.1]) hpos, by rwa [← hP₀_mult1]⟩⟩

private lemma local_loss_interior_k1 {Dh Qh G : ℝ[X]} {u₀ δ₁ : ℝ}
    (hu₀_Ioo : -1 < u₀ ∧ u₀ < 1)
    (hPG : C (-Qh.eval u₀ / Dh.eval u₀) * Dh + Qh = (X - C u₀) ^ 1 * G)
    (hG_ne : G.eval u₀ ≠ 0) (hδ₁_pos : 0 < δ₁)
    (hδ₁_G : ∀ x : ℝ, |x - u₀| ≤ δ₁ → 0 < G.eval x * G.eval u₀) :
    ¬ losesLeft Dh Qh u₀ ∧ ¬ losesRight Dh Qh u₀ := by
  set α₀ : ℝ := -Qh.eval u₀ / Dh.eval u₀
  set P₀ : ℝ[X] := C α₀ * Dh + Qh
  have hP₀_mult1 : P₀.rootMultiplicity u₀ = 1 := by
    have hG_ne0 : G ≠ 0 := fun h0 => hG_ne (by rw [h0, eval_zero])
    rw [hPG, Polynomial.rootMultiplicity_mul (mul_ne_zero (pow_ne_zero 1 (X_sub_C_ne_zero u₀)) hG_ne0),
        Polynomial.rootMultiplicity_X_sub_C_pow,
        Polynomial.rootMultiplicity_eq_zero_iff.mpr (fun h => absurd h hG_ne), add_zero]
  set δ₀ : ℝ := min δ₁ (min (u₀ + 1) (1 - u₀))
  have hδ₀_pos : 0 < δ₀ := lt_min hδ₁_pos (lt_min (by linarith) (by linarith))
  have hnot_side : ∀ (hside : ∀ δ₀' > 0, ∃ δ ∈ Set.Ioo 0 δ₀', ∀ ε > 0,
      ∃ α : ℝ, |α - α₀| < ε ∧
        Multiset.countP (fun x : ℝ => x ∈ Set.Icc (max (-1) (u₀ - δ)) (min 1 (u₀ + δ)))
          (C α * Dh + Qh).roots < 1), False := by
    intro hside
    obtain ⟨δ, hδ_Ioo, hδ_S⟩ := hside δ₀ hδ₀_pos
    have hδ_le_δ1 : δ ≤ δ₁ := le_trans (le_of_lt hδ_Ioo.2) (min_le_left _ _)
    have hδ_le_lo : -1 ≤ u₀ - δ := by
      have := le_trans (le_of_lt hδ_Ioo.2) (le_trans (min_le_right _ _) (min_le_left _ _)); linarith
    have hδ_le_hi : u₀ + δ ≤ 1 := by
      have := le_trans (le_of_lt hδ_Ioo.2) (le_trans (min_le_right _ _) (min_le_right _ _)); linarith
    have hG_lo : 0 < G.eval (u₀ - δ) * G.eval u₀ := hδ₁_G (u₀ - δ) (by
      rw [show u₀ - δ - u₀ = -δ by ring, abs_neg, abs_of_pos hδ_Ioo.1]; exact hδ_le_δ1)
    have hG_hi : 0 < G.eval (u₀ + δ) * G.eval u₀ := hδ₁_G (u₀ + δ) (by
      rw [show u₀ + δ - u₀ = δ by ring, abs_of_pos hδ_Ioo.1]; exact hδ_le_δ1)
    have hP₀_lo : P₀.eval (u₀ - δ) = -δ * G.eval (u₀ - δ) := by
      rw [hPG, pow_one, eval_mul, eval_sub, eval_X, eval_C]; ring
    have hP₀_hi : P₀.eval (u₀ + δ) = δ * G.eval (u₀ + δ) := by
      rw [hPG, pow_one, eval_mul, eval_sub, eval_X, eval_C]; ring
    have hP₀_lo_ne : P₀.eval (u₀ - δ) ≠ 0 := by
      rw [hP₀_lo]; exact mul_ne_zero (by linarith [hδ_Ioo.1]) (left_ne_zero_of_mul (ne_of_gt hG_lo))
    have hP₀_hi_ne : P₀.eval (u₀ + δ) ≠ 0 := by
      rw [hP₀_hi]; exact mul_ne_zero (ne_of_gt hδ_Ioo.1) (left_ne_zero_of_mul (ne_of_gt hG_hi))
    set ε : ℝ := min (|P₀.eval (u₀ - δ)| / (|Dh.eval (u₀ - δ)| + 1))
                     (|P₀.eval (u₀ + δ)| / (|Dh.eval (u₀ + δ)| + 1))
    have hε_pos : 0 < ε := lt_min
      (div_pos (abs_pos.mpr hP₀_lo_ne) (by linarith [abs_nonneg (Dh.eval (u₀ - δ))]))
      (div_pos (abs_pos.mpr hP₀_hi_ne) (by linarith [abs_nonneg (Dh.eval (u₀ + δ))]))
    obtain ⟨α, hα_dist, hα_lt⟩ := hδ_S ε hε_pos
    have hs_lo := eval_perturb_same_sign hP₀_lo_ne (lt_of_lt_of_le hα_dist (min_le_left _ _))
    have hs_hi := eval_perturb_same_sign hP₀_hi_ne (lt_of_lt_of_le hα_dist (min_le_right _ _))
    have hP₀_opp : P₀.eval (u₀ - δ) * P₀.eval (u₀ + δ) < 0 := by
      rw [hP₀_lo, hP₀_hi]
      have hG_sq : 0 < G.eval u₀ * G.eval u₀ := mul_self_pos.mpr hG_ne
      have hprod : (-δ * G.eval (u₀ - δ) * (δ * G.eval (u₀ + δ))) * (G.eval u₀ * G.eval u₀) =
          -(δ * δ * (G.eval (u₀ - δ) * G.eval u₀) * (G.eval (u₀ + δ) * G.eval u₀)) := by ring
      have hpos : 0 < δ * δ * (G.eval (u₀ - δ) * G.eval u₀) * (G.eval (u₀ + δ) * G.eval u₀) :=
        mul_pos (mul_pos (mul_pos hδ_Ioo.1 hδ_Ioo.1) hG_lo) hG_hi
      nlinarith
    have hP_opp : (C α * Dh + Qh).eval (u₀ - δ) * (C α * Dh + Qh).eval (u₀ + δ) < 0 := by
      have h1 : (C α * Dh + Qh).eval (u₀ - δ) * P₀.eval (u₀ + δ) < 0 := by
        rw [mul_comm] at hP₀_opp
        rw [mul_comm]
        exact mul_neg_of_mul_neg_of_mul_pos hP₀_opp hs_lo
      exact mul_neg_of_mul_neg_of_mul_pos h1 hs_hi
    have hge1 := countP_ge_one_of_sign_change (max (-1) (u₀ - δ)) (min 1 (u₀ + δ))
      (by simp [hδ_le_lo]) (by linarith [hδ_Ioo.1]) (by simp [hδ_le_hi]) hP_opp
    omega
  refine ⟨fun hL => hnot_side fun δ₀' hδ₀' => ?_, fun hR => hnot_side fun δ₀' hδ₀' => ?_⟩
  · obtain ⟨δ, hδ, h⟩ := hL.2.2 δ₀' hδ₀'
    exact ⟨δ, hδ, fun ε hε => let ⟨α, hα, hlt⟩ := h ε hε;
      ⟨α, by rw [abs_of_neg (by linarith [hα.2])]; linarith [hα.1], by rwa [← hP₀_mult1]⟩⟩
  · obtain ⟨δ, hδ, h⟩ := hR.2.2 δ₀' hδ₀'
    exact ⟨δ, hδ, fun ε hε => let ⟨α, hα, hlt⟩ := h ε hε;
      ⟨α, by rw [abs_of_pos (by linarith [hα.1])]; linarith [hα.2], by rwa [← hP₀_mult1]⟩⟩

private lemma local_loss_interior_k2 {Dh Qh G : ℝ[X]} {u₀ δ₁ : ℝ}
    (hD_ne : Dh.eval u₀ ≠ 0) (hu₀_Ioo : -1 < u₀ ∧ u₀ < 1)
    (hPG : C (-Qh.eval u₀ / Dh.eval u₀) * Dh + Qh = (X - C u₀) ^ 2 * G)
    (hG_ne : G.eval u₀ ≠ 0) (hδ₁_pos : 0 < δ₁)
    (hδ₁_G : ∀ x : ℝ, |x - u₀| ≤ δ₁ → 0 < G.eval x * G.eval u₀) :
    ¬ (losesLeft Dh Qh u₀ ∧ losesRight Dh Qh u₀) := by
  rintro ⟨hL, hR⟩
  set α₀ : ℝ := -Qh.eval u₀ / Dh.eval u₀
  set P₀ : ℝ[X] := C α₀ * Dh + Qh
  have hP₀_root : P₀.eval u₀ = 0 := by
    dsimp only [P₀, α₀]; simp only [eval_add, eval_mul, eval_C]; field_simp; ring
  have hP₀_mult2 : P₀.rootMultiplicity u₀ = 2 := by
    have hG_ne0 : G ≠ 0 := fun h0 => hG_ne (by rw [h0, eval_zero])
    rw [hPG, Polynomial.rootMultiplicity_mul (mul_ne_zero (pow_ne_zero 2 (X_sub_C_ne_zero u₀)) hG_ne0),
        Polynomial.rootMultiplicity_X_sub_C_pow,
        Polynomial.rootMultiplicity_eq_zero_iff.mpr (fun h => absurd h hG_ne), add_zero]
  set δ₀ : ℝ := min δ₁ (min (u₀ + 1) (1 - u₀))
  have hδ₀_pos : 0 < δ₀ := lt_min hδ₁_pos (lt_min (by linarith) (by linarith))
  have hcontra_of_opp : ∀ (hside : ∀ δ₀' > 0, ∃ δ ∈ Set.Ioo 0 δ₀', ∀ ε > 0,
      ∃ α : ℝ, |α - α₀| < ε ∧ (α - α₀) * (Dh.eval u₀ * G.eval u₀) < 0 ∧
        Multiset.countP (fun x : ℝ => x ∈ Set.Icc (max (-1) (u₀ - δ)) (min 1 (u₀ + δ)))
          (C α * Dh + Qh).roots < 2), False := by
    intro hside
    obtain ⟨δ, hδ_Ioo, hδ_S⟩ := hside δ₀ hδ₀_pos
    have hδ_le_δ1 : δ ≤ δ₁ := le_trans (le_of_lt hδ_Ioo.2) (min_le_left _ _)
    have hδ_le_lo : -1 ≤ u₀ - δ := by
      have := le_trans (le_of_lt hδ_Ioo.2) (le_trans (min_le_right _ _) (min_le_left _ _)); linarith
    have hδ_le_hi : u₀ + δ ≤ 1 := by
      have := le_trans (le_of_lt hδ_Ioo.2) (le_trans (min_le_right _ _) (min_le_right _ _)); linarith
    have hG_lo : 0 < G.eval (u₀ - δ) * G.eval u₀ := hδ₁_G (u₀ - δ) (by
      rw [show u₀ - δ - u₀ = -δ by ring, abs_neg, abs_of_pos hδ_Ioo.1]; exact hδ_le_δ1)
    have hG_hi : 0 < G.eval (u₀ + δ) * G.eval u₀ := hδ₁_G (u₀ + δ) (by
      rw [show u₀ + δ - u₀ = δ by ring, abs_of_pos hδ_Ioo.1]; exact hδ_le_δ1)
    have hP₀_lo : P₀.eval (u₀ - δ) = δ ^ 2 * G.eval (u₀ - δ) := by
      rw [hPG, eval_mul, eval_pow, eval_sub, eval_X, eval_C]; ring
    have hP₀_hi : P₀.eval (u₀ + δ) = δ ^ 2 * G.eval (u₀ + δ) := by
      rw [hPG, eval_mul, eval_pow, eval_sub, eval_X, eval_C]; ring
    have hP₀_lo_ne : P₀.eval (u₀ - δ) ≠ 0 := by
      rw [hP₀_lo]; exact mul_ne_zero (pow_ne_zero 2 (ne_of_gt hδ_Ioo.1))
        (left_ne_zero_of_mul (ne_of_gt hG_lo))
    have hP₀_hi_ne : P₀.eval (u₀ + δ) ≠ 0 := by
      rw [hP₀_hi]; exact mul_ne_zero (pow_ne_zero 2 (ne_of_gt hδ_Ioo.1))
        (left_ne_zero_of_mul (ne_of_gt hG_hi))
    set ε : ℝ := min (|P₀.eval (u₀ - δ)| / (|Dh.eval (u₀ - δ)| + 1))
                     (|P₀.eval (u₀ + δ)| / (|Dh.eval (u₀ + δ)| + 1))
    have hε_pos : 0 < ε := lt_min
      (div_pos (abs_pos.mpr hP₀_lo_ne) (by linarith [abs_nonneg (Dh.eval (u₀ - δ))]))
      (div_pos (abs_pos.mpr hP₀_hi_ne) (by linarith [abs_nonneg (Dh.eval (u₀ + δ))]))
    obtain ⟨α, hα_dist, hα_opp, hα_lt⟩ := hδ_S ε hε_pos
    have hP_u0 : (C α * Dh + Qh).eval u₀ = (α - α₀) * Dh.eval u₀ := by
      have hP_eq : C α * Dh + Qh = P₀ + C (α - α₀) * Dh := by dsimp only [P₀]; rw [map_sub]; ring
      rw [hP_eq, eval_add, hP₀_root, zero_add, eval_mul, eval_C]
    have hs_lo := eval_perturb_same_sign hP₀_lo_ne (lt_of_lt_of_le hα_dist (min_le_left _ _))
    have hs_hi := eval_perturb_same_sign hP₀_hi_ne (lt_of_lt_of_le hα_dist (min_le_right _ _))
    have hG_sq : 0 < G.eval u₀ * G.eval u₀ := mul_self_pos.mpr hG_ne
    have hchg_lo : (C α * Dh + Qh).eval (u₀ - δ) * (C α * Dh + Qh).eval u₀ < 0 := by
      have h1 : (C α * Dh + Qh).eval u₀ * P₀.eval (u₀ - δ) < 0 := by
        rw [hP₀_lo, hP_u0]
        have hprod : (((α - α₀) * Dh.eval u₀) * (δ ^ 2 * G.eval (u₀ - δ))) * (G.eval u₀ * G.eval u₀) =
            δ ^ 2 * ((α - α₀) * (Dh.eval u₀ * G.eval u₀)) * (G.eval (u₀ - δ) * G.eval u₀) := by ring
        have hneg : δ ^ 2 * ((α - α₀) * (Dh.eval u₀ * G.eval u₀)) * (G.eval (u₀ - δ) * G.eval u₀) < 0 :=
          mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (sq_pos_of_pos hδ_Ioo.1) hα_opp) hG_lo
        nlinarith
      rw [mul_comm]; exact mul_neg_of_mul_neg_of_mul_pos h1 hs_lo
    have hchg_hi : (C α * Dh + Qh).eval u₀ * (C α * Dh + Qh).eval (u₀ + δ) < 0 := by
      have h1 : (C α * Dh + Qh).eval u₀ * P₀.eval (u₀ + δ) < 0 := by
        rw [hP₀_hi, hP_u0]
        have hprod : (((α - α₀) * Dh.eval u₀) * (δ ^ 2 * G.eval (u₀ + δ))) * (G.eval u₀ * G.eval u₀) =
            δ ^ 2 * ((α - α₀) * (Dh.eval u₀ * G.eval u₀)) * (G.eval (u₀ + δ) * G.eval u₀) := by ring
        have hneg : δ ^ 2 * ((α - α₀) * (Dh.eval u₀ * G.eval u₀)) * (G.eval (u₀ + δ) * G.eval u₀) < 0 :=
          mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (sq_pos_of_pos hδ_Ioo.1) hα_opp) hG_hi
        nlinarith
      exact mul_neg_of_mul_neg_of_mul_pos h1 hs_hi
    have hge2 := countP_ge_two_of_two_sign_changes (max (-1) (u₀ - δ)) (min 1 (u₀ + δ))
      (by simp [hδ_le_lo]) (by linarith [hδ_Ioo.1]) (by linarith [hδ_Ioo.1])
      (by simp [hδ_le_hi]) hchg_lo hchg_hi
    omega
  rcases lt_or_gt_of_ne (mul_ne_zero hD_ne hG_ne) with hneg | hpos
  · exact hcontra_of_opp fun δ₀' hδ₀' => by
      obtain ⟨δ, hδ, h⟩ := hR.2.2 δ₀' hδ₀'
      exact ⟨δ, hδ, fun ε hε => let ⟨α, hα, hlt⟩ := h ε hε;
        ⟨α, by rw [abs_of_pos (by linarith [hα.1])]; linarith [hα.2],
         mul_neg_of_pos_of_neg (by linarith [hα.1]) hneg, by rwa [← hP₀_mult2]⟩⟩
  · exact hcontra_of_opp fun δ₀' hδ₀' => by
      obtain ⟨δ, hδ, h⟩ := hL.2.2 δ₀' hδ₀'
      exact ⟨δ, hδ, fun ε hε => let ⟨α, hα, hlt⟩ := h ε hε;
        ⟨α, by rw [abs_of_neg (by linarith [hα.2])]; linarith [hα.1],
         mul_neg_of_neg_of_pos (by linarith [hα.2]) hpos, by rwa [← hP₀_mult2]⟩⟩

/-- Pure-IVT local bound at every `u₀ ∈ [-1, 1]` with `Dh(u₀) ≠ 0` and `α₀ ≠ 0`:
`(if losesLeft u₀ then 1 else 0) + (if losesRight u₀ then 1 else 0) ≤
  W.rootMultiplicity u₀ + (if u₀ = -1 ∨ u₀ = 1 then 1 else 0)`. -/
lemma local_loss_le_wronskian {Dh Qh : ℝ[X]}
    (hW_ne : derivative Qh * Dh - Qh * derivative Dh ≠ 0)
    {u₀ : ℝ} (hD_ne : Dh.eval u₀ ≠ 0) (hu₀_Icc : u₀ ∈ Set.Icc (-1 : ℝ) 1)
    (hP_ne : C (-Qh.eval u₀ / Dh.eval u₀) * Dh + Qh ≠ 0) :
    (if losesLeft Dh Qh u₀ then 1 else 0) + (if losesRight Dh Qh u₀ then 1 else 0) ≤
      (derivative Qh * Dh - Qh * derivative Dh).rootMultiplicity u₀ +
        (if u₀ = -1 ∨ u₀ = 1 then 1 else 0) := by
  set α₀ : ℝ := -Qh.eval u₀ / Dh.eval u₀
  set P₀ : ℝ[X] := C α₀ * Dh + Qh
  have hP₀_root : P₀.eval u₀ = 0 := by
    dsimp only [P₀, α₀]; simp only [eval_add, eval_mul, eval_C]; field_simp; ring
  have hW_mult : (derivative Qh * Dh - Qh * derivative Dh).rootMultiplicity u₀ =
      P₀.rootMultiplicity u₀ - 1 :=
    wronskian_rootMultiplicity hP_ne hW_ne hD_ne hP₀_root
  set k : ℕ := P₀.rootMultiplicity u₀
  have hk_pos : 1 ≤ k := Nat.succ_le_of_lt ((Polynomial.rootMultiplicity_pos hP_ne).mpr hP₀_root)
  rw [hW_mult]
  obtain ⟨G, hPG, hG_not_dvd⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd P₀ hP_ne u₀
  have hG_ne : G.eval u₀ ≠ 0 := fun h0 => hG_not_dvd (Polynomial.dvd_iff_isRoot.mpr h0)
  obtain ⟨δ₁, hδ₁_pos, hδ₁_G⟩ : ∃ δ₁ : ℝ, 0 < δ₁ ∧
      ∀ x : ℝ, |x - u₀| ≤ δ₁ → 0 < G.eval x * G.eval u₀ := by
    have hcont : ContinuousAt (fun x => G.eval x * G.eval u₀) u₀ :=
      (G.continuous.continuousAt).mul continuousAt_const
    have hpos0 : 0 < G.eval u₀ * G.eval u₀ := mul_self_pos.mpr hG_ne
    have hev := hcont.eventually (lt_mem_nhds hpos0)
    rw [Metric.eventually_nhds_iff] at hev
    rcases hev with ⟨r, hr_pos, hr⟩
    refine ⟨r / 2, by linarith, fun x hx => hr ?_⟩
    rw [Real.dist_eq]; linarith
  by_cases hbdry : u₀ = -1 ∨ u₀ = 1
  · simp only [hbdry, ↓reduceIte]
    by_cases hk1 : k = 1
    · have hPG1 : C (-Qh.eval u₀ / Dh.eval u₀) * Dh + Qh = (X - C u₀) ^ 1 * G := by
        change P₀ = (X - C u₀) ^ k * G at hPG; rw [hk1] at hPG; exact hPG
      have hnot := local_loss_bdry_k1 hD_ne hbdry hPG1 hG_ne hδ₁_pos hδ₁_G
      by_cases hL : losesLeft Dh Qh u₀
      · have hR : ¬ losesRight Dh Qh u₀ := fun h => hnot ⟨hL, h⟩
        simp [hL, hR]
      · simp only [hL, ↓reduceIte, zero_add]
        split_ifs <;> omega
    · split_ifs <;> omega
  · simp only [hbdry, ↓reduceIte, add_zero]
    have hu₀_Ioo : -1 < u₀ ∧ u₀ < 1 := by
      push Not at hbdry
      exact ⟨lt_of_le_of_ne hu₀_Icc.1 (Ne.symm hbdry.1), lt_of_le_of_ne hu₀_Icc.2 hbdry.2⟩
    by_cases hk1 : k = 1
    · have hPG1 : C (-Qh.eval u₀ / Dh.eval u₀) * Dh + Qh = (X - C u₀) ^ 1 * G := by
        change P₀ = (X - C u₀) ^ k * G at hPG; rw [hk1] at hPG; exact hPG
      have ⟨hnotL, hnotR⟩ := local_loss_interior_k1 hu₀_Ioo hPG1 hG_ne hδ₁_pos hδ₁_G
      simp [hnotL, hnotR]
    · by_cases hk2 : k = 2
      · have hPG2 : C (-Qh.eval u₀ / Dh.eval u₀) * Dh + Qh = (X - C u₀) ^ 2 * G := by
          change P₀ = (X - C u₀) ^ k * G at hPG; rw [hk2] at hPG; exact hPG
        have hnot := local_loss_interior_k2 hD_ne hu₀_Ioo hPG2 hG_ne hδ₁_pos hδ₁_G
        by_cases hL : losesLeft Dh Qh u₀
        · have hR : ¬ losesRight Dh Qh u₀ := fun h => hnot ⟨hL, h⟩
          simp [hL, hR, hk2]
        · simp only [hL, ↓reduceIte, zero_add]
          split_ifs <;> omega
      · split_ifs <;> omega

private lemma multiset_countP_mono {α : Type*} {p q : α → Prop} [DecidablePred p] [DecidablePred q]
    (h : ∀ x, p x → q x) (m : Multiset α) :
    Multiset.countP p m ≤ Multiset.countP q m := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    simp only [Multiset.countP_cons]
    by_cases hp : p a
    · simp only [hp, h a hp, ↓reduceIte]; omega
    · simp only [hp, ↓reduceIte]; split_ifs <;> omega

/-- Global jump witness: if `α₀ ∈ circleSet n p` (`α₀ ≠ 0`) is a right endpoint (meaning
every `(α₀, α₀ + ε)` meets `(circleSet n p)ᶜ`), then some root `u₀ ∈ [-1, 1]` of `Ph α₀`
satisfies `losesRight Dh Qh u₀` and `-Qh(u₀)/Dh(u₀) = α₀`. Symmetrically for left endpoints! -/
lemma exists_losesRight_of_right_gap {n d : ℕ} {p Dh Qh : ℝ[X]}
    (hDh_deg : Dh.natDegree = d) (hQh_deg : Qh.natDegree < d)
    (hcop : ∀ u : ℝ, Dh.eval u = 0 → Qh.eval u ≠ 0)
    (hiff : ∀ α : ℝ, α ≠ 0 →
      (α ∈ circleSet n p ↔
        (C α * Dh + Qh).roots.card = d ∧ ∀ u ∈ (C α * Dh + Qh).roots, -1 ≤ u ∧ u ≤ 1))
    {α₀ : ℝ} (hα₀_ne : α₀ ≠ 0) (hα₀_mem : α₀ ∈ circleSet n p)
    (hgap : ∀ ε : ℝ, 0 < ε → ∃ α ∈ Set.Ioo α₀ (α₀ + ε), α ∉ circleSet n p) :
    ∃ u₀ : ℝ, losesRight Dh Qh u₀ ∧ -Qh.eval u₀ / Dh.eval u₀ = α₀ := by
  obtain ⟨hcard0, hIcc0⟩ := (hiff α₀ hα₀_ne).mp hα₀_mem
  set U : Finset ℝ := (C α₀ * Dh + Qh).roots.toFinset
  have hU_props : ∀ u ∈ U, Dh.eval u ≠ 0 ∧ u ∈ Set.Icc (-1 : ℝ) 1 ∧ -Qh.eval u / Dh.eval u = α₀ := by
    intro u hu
    have hmem : u ∈ (C α₀ * Dh + Qh).roots := Multiset.mem_toFinset.mp hu
    have hP_ne : C α₀ * Dh + Qh ≠ 0 := by
      intro h0; rw [h0, Polynomial.roots_zero] at hmem; exact absurd hmem (Multiset.notMem_zero u)
    have hroot : (C α₀ * Dh + Qh).eval u = 0 := (Polynomial.mem_roots hP_ne).mp hmem
    simp only [eval_add, eval_mul, eval_C] at hroot
    have hD_ne : Dh.eval u ≠ 0 := by
      intro h0; rw [h0, mul_zero, zero_add] at hroot; exact hcop u h0 hroot
    refine ⟨hD_ne, hIcc0 u hmem, ?_⟩
    rw [div_eq_iff hD_ne]; linarith
  by_contra hno
  push Not at hno
  set pairs := (U ×ˢ U).filter (fun xy => xy.1 ≠ xy.2)
  set δ₀ : ℝ := if h : pairs.Nonempty then (pairs.inf' h (fun xy => |xy.1 - xy.2|)) / 3 else 1
  have hδ₀_pos : 0 < δ₀ := by
    dsimp only [δ₀]
    split_ifs with hne
    · apply div_pos _ (by norm_num)
      rw [Finset.lt_inf'_iff]
      intro xy hxy
      exact abs_pos.mpr (sub_ne_zero.mpr (Finset.mem_filter.mp hxy).2)
    · exact zero_lt_one
  have hδ₀_sep : ∀ u ∈ U, ∀ v ∈ U, u ≠ v → 2 * δ₀ < |u - v| := by
    intro u hu v hv huv
    have hmem : (u, v) ∈ pairs := Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hu, hv⟩, huv⟩
    have hne : pairs.Nonempty := ⟨(u, v), hmem⟩
    have hle : pairs.inf' hne (fun xy => |xy.1 - xy.2|) ≤ |u - v| :=
      Finset.inf'_le (fun xy => |xy.1 - xy.2|) hmem
    have hpos : 0 < pairs.inf' hne (fun xy => |xy.1 - xy.2|) := by
      rw [Finset.lt_inf'_iff]; intro xy hxy; exact abs_pos.mpr (sub_ne_zero.mpr (Finset.mem_filter.mp hxy).2)
    dsimp only [δ₀]; simp only [hne, ↓reduceDIte]; linarith
  have hgood : ∀ u ∈ U, ∃ ε : ℝ, 0 < ε ∧ ∀ α ∈ Set.Ioo α₀ (α₀ + ε),
      (C α₀ * Dh + Qh).rootMultiplicity u ≤
        Multiset.countP (fun x : ℝ => x ∈ Set.Icc (max (-1) (u - δ₀)) (min 1 (u + δ₀)))
          (C α * Dh + Qh).roots := by
    intro u hu
    have hup := hU_props u hu
    have hnot : ¬ losesRight Dh Qh u := fun h => hno u h hup.2.2
    have hnot' : ¬ ∀ δ₀' : ℝ, 0 < δ₀' → ∃ δ ∈ Set.Ioo 0 δ₀', ∀ ε : ℝ, 0 < ε →
        ∃ α ∈ Set.Ioo α₀ (α₀ + ε),
          Multiset.countP (fun x : ℝ => x ∈ Set.Icc (max (-1) (u - δ)) (min 1 (u + δ)))
            (C α * Dh + Qh).roots < (C α₀ * Dh + Qh).rootMultiplicity u := by
      intro hforall
      apply hnot
      refine ⟨hup.1, hup.2.1, ?_⟩
      change ∀ δ₀' : ℝ, 0 < δ₀' → ∃ δ ∈ Set.Ioo 0 δ₀', ∀ ε : ℝ, 0 < ε →
        ∃ α ∈ Set.Ioo (-Qh.eval u / Dh.eval u) (-Qh.eval u / Dh.eval u + ε),
          Multiset.countP (fun x : ℝ => x ∈ Set.Icc (max (-1) (u - δ)) (min 1 (u + δ)))
            (C α * Dh + Qh).roots < (C (-Qh.eval u / Dh.eval u) * Dh + Qh).rootMultiplicity u
      simpa only [hup.2.2] using hforall
    push Not at hnot'
    obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := hnot'
    set δ : ℝ := min (δ₀ / 2) (δ₁ / 2)
    have hδ_pos : 0 < δ := lt_min (by linarith) (by linarith)
    have hδ_lt1 : δ < δ₁ := lt_of_le_of_lt (min_le_right _ _) (by linarith)
    have hδ_le0 : δ ≤ δ₀ := le_trans (min_le_left _ _) (by linarith)
    obtain ⟨ε, hε_pos, hε⟩ := hδ₁ δ ⟨hδ_pos, hδ_lt1⟩
    refine ⟨ε, hε_pos, fun α hα => ?_⟩
    have h1 := hε α hα
    refine le_trans h1 (multiset_countP_mono (fun x hx => ?_) _)
    exact ⟨le_trans (max_le_max_left (-1) (by linarith)) hx.1,
           le_trans hx.2 (min_le_min_left 1 (by linarith))⟩
  choose εf hεf_pos hεf using fun u : U => hgood u.1 u.2
  set ε : ℝ := min (|α₀| / 2)
    (if h : (Finset.univ : Finset U).Nonempty then Finset.univ.inf' h εf else 1)
  have hε_pos : 0 < ε := by
    refine lt_min (div_pos (abs_pos.mpr hα₀_ne) (by norm_num)) ?_
    split_ifs with hne
    · rw [Finset.lt_inf'_iff]; intro u _; exact hεf_pos u
    · exact zero_lt_one
  obtain ⟨α, hα_Ioo, hα_not⟩ := hgap ε hε_pos
  have hα_ne : α ≠ 0 := by
    have hdist : |α - α₀| < |α₀| / 2 := by
      rw [abs_of_pos (by linarith [hα_Ioo.1])]
      exact lt_of_lt_of_le (by linarith [hα_Ioo.2]) (min_le_left _ _)
    intro h0; rw [h0, zero_sub, abs_neg] at hdist; linarith [abs_pos.mpr hα₀_ne]
  let J : ℝ → Set ℝ := fun u => Set.Icc (max (-1) (u - δ₀)) (min 1 (u + δ₀))
  have hJ_disj : ∀ u ∈ U, ∀ v ∈ U, u ≠ v → Disjoint (J u) (J v) := by
    intro u hu v hv huv
    rw [Set.disjoint_left]
    intro x hxu hxv
    have hsep := hδ₀_sep u hu v hv huv
    have hx1 : |x - u| ≤ δ₀ := abs_le.mpr
      ⟨by linarith [le_of_max_le_right hxu.1], by linarith [le_trans hxu.2 (min_le_right _ _)]⟩
    have hx2 : |x - v| ≤ δ₀ := abs_le.mpr
      ⟨by linarith [le_of_max_le_right hxv.1], by linarith [le_trans hxv.2 (min_le_right _ _)]⟩
    have htri : |u - v| ≤ |x - u| + |x - v| := by
      have : u - v = (x - v) - (x - u) := by ring
      rw [this]; linarith [abs_sub (x - v) (x - u)]
    linarith
  have hsum_le : ∑ u ∈ U, Multiset.countP (fun x : ℝ => x ∈ J u) (C α * Dh + Qh).roots ≤
      Multiset.countP (fun x : ℝ => -1 ≤ x ∧ x ≤ 1) (C α * Dh + Qh).roots := by
    have hgen : ∀ (s : Finset ℝ), s ⊆ U →
        ∑ u ∈ s, Multiset.countP (fun x : ℝ => x ∈ J u) (C α * Dh + Qh).roots ≤
          Multiset.countP (fun x : ℝ => ∃ u ∈ s, x ∈ J u) (C α * Dh + Qh).roots := by
      intro s
      induction s using Finset.induction_on with
      | empty => intro _; simp
      | insert a s ha ih =>
        intro hs
        rw [Finset.sum_insert ha]
        have hs' : s ⊆ U := fun x hx => hs (Finset.mem_insert_of_mem hx)
        have haU : a ∈ U := hs (Finset.mem_insert_self a s)
        have hdisj : ∀ x : ℝ, ¬ (x ∈ J a ∧ ∃ u ∈ s, x ∈ J u) := by
          rintro x ⟨hxa, u, hus, hxu⟩
          exact Set.disjoint_left.mp (hJ_disj a haU u (hs' hus) (fun heq => ha (heq ▸ hus))) hxa hxu
        have hsplit : Multiset.countP (fun x : ℝ => ∃ u ∈ insert a s, x ∈ J u) (C α * Dh + Qh).roots =
            Multiset.countP (fun x : ℝ => x ∈ J a) (C α * Dh + Qh).roots +
            Multiset.countP (fun x : ℝ => ∃ u ∈ s, x ∈ J u) (C α * Dh + Qh).roots := by
          have haux : ∀ m : Multiset ℝ,
              Multiset.countP (fun x : ℝ => ∃ u ∈ insert a s, x ∈ J u) m =
              Multiset.countP (fun x : ℝ => x ∈ J a) m +
              Multiset.countP (fun x : ℝ => ∃ u ∈ s, x ∈ J u) m := by
            intro m
            induction m using Multiset.induction_on with
            | empty => simp
            | cons x m ihm =>
              simp only [Multiset.countP_cons, ihm]
              by_cases hxa : x ∈ J a
              · have hnot : ¬ (∃ u ∈ s, x ∈ J u) := fun h => hdisj x ⟨hxa, h⟩
                have hins : ∃ u ∈ insert a s, x ∈ J u := ⟨a, Finset.mem_insert_self a s, hxa⟩
                simp only [hins, hxa, hnot, ↓reduceIte]; omega
              · by_cases hxs : ∃ u ∈ s, x ∈ J u
                · have hins : ∃ u ∈ insert a s, x ∈ J u :=
                    let ⟨u, hus, hxu⟩ := hxs; ⟨u, Finset.mem_insert_of_mem hus, hxu⟩
                  simp only [hins, hxa, hxs, ↓reduceIte]; omega
                · have hnotins : ¬ (∃ u ∈ insert a s, x ∈ J u) := by
                    rintro ⟨u, hu, hxu⟩
                    rcases Finset.mem_insert.mp hu with rfl | hus
                    · exact hxa hxu
                    · exact hxs ⟨u, hus, hxu⟩
                  simp only [hnotins, hxa, hxs, ↓reduceIte]; omega
          exact haux _
        rw [hsplit]
        exact Nat.add_le_add_left (ih hs') _
    refine le_trans (hgen U Finset.Subset.rfl) (multiset_countP_mono (fun x hx => ?_) _)
    rcases hx with ⟨u, _, hxu⟩
    exact ⟨le_trans (le_max_left (-1) _) hxu.1, le_trans hxu.2 (min_le_left 1 _)⟩
  have hsum_ge : d ≤ ∑ u ∈ U, Multiset.countP (fun x : ℝ => x ∈ J u) (C α * Dh + Qh).roots := by
    have hd_sum : d = ∑ u ∈ U, (C α₀ * Dh + Qh).rootMultiplicity u := by
      rw [← hcard0]
      have h1 : (C α₀ * Dh + Qh).roots.card =
          ∑ u ∈ U, Multiset.count u (C α₀ * Dh + Qh).roots := by
        simpa [U] using (Multiset.toFinset_sum_count_eq (C α₀ * Dh + Qh).roots).symm
      rw [h1]
      refine Finset.sum_congr rfl fun u _ => Polynomial.count_roots (C α₀ * Dh + Qh)
    rw [hd_sum]
    refine Finset.sum_le_sum fun u hu => ?_
    have hε_le : ε ≤ εf ⟨u, hu⟩ := by
      have hne : (Finset.univ : Finset U).Nonempty := ⟨⟨u, hu⟩, Finset.mem_univ _⟩
      exact le_trans (min_le_right _ _) (by
        simp only [hne, ↓reduceDIte]; exact Finset.inf'_le εf (Finset.mem_univ _))
    exact hεf ⟨u, hu⟩ α ⟨hα_Ioo.1, lt_of_lt_of_le hα_Ioo.2 (by linarith)⟩
  have hCαDh_deg : (C α * Dh).natDegree = d := by rw [Polynomial.natDegree_C_mul hα_ne, hDh_deg]
  have hPh_deg : (C α * Dh + Qh).natDegree = d := by
    rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (by rw [hCαDh_deg]; exact hQh_deg), hCαDh_deg]
  have hcard_le : (C α * Dh + Qh).roots.card ≤ d := by
    rw [← hPh_deg]; exact Polynomial.card_roots' _
  have hcount_le : Multiset.countP (fun x : ℝ => -1 ≤ x ∧ x ≤ 1) (C α * Dh + Qh).roots ≤
      (C α * Dh + Qh).roots.card := Multiset.countP_le_card _ _
  have hcard_eq : (C α * Dh + Qh).roots.card = d := by omega
  have hcount_eq : Multiset.countP (fun x : ℝ => -1 ≤ x ∧ x ≤ 1) (C α * Dh + Qh).roots =
      (C α * Dh + Qh).roots.card := by omega
  have hall_Icc : ∀ r ∈ (C α * Dh + Qh).roots, -1 ≤ r ∧ r ≤ 1 :=
    (Multiset.countP_eq_card.mp hcount_eq)
  exact hα_not ((hiff α hα_ne).mpr ⟨hcard_eq, hall_Icc⟩)

lemma exists_losesLeft_of_left_gap {n d : ℕ} {p Dh Qh : ℝ[X]}
    (hDh_deg : Dh.natDegree = d) (hQh_deg : Qh.natDegree < d)
    (hcop : ∀ u : ℝ, Dh.eval u = 0 → Qh.eval u ≠ 0)
    (hiff : ∀ α : ℝ, α ≠ 0 →
      (α ∈ circleSet n p ↔
        (C α * Dh + Qh).roots.card = d ∧ ∀ u ∈ (C α * Dh + Qh).roots, -1 ≤ u ∧ u ≤ 1))
    {α₀ : ℝ} (hα₀_ne : α₀ ≠ 0) (hα₀_mem : α₀ ∈ circleSet n p)
    (hgap : ∀ ε : ℝ, 0 < ε → ∃ α ∈ Set.Ioo (α₀ - ε) α₀, α ∉ circleSet n p) :
    ∃ u₀ : ℝ, losesLeft Dh Qh u₀ ∧ -Qh.eval u₀ / Dh.eval u₀ = α₀ := by
  have hiff_neg : ∀ α : ℝ, α ≠ 0 →
      (α ∈ circleSet n (-p) ↔
        (C α * Dh + (-Qh)).roots.card = d ∧ ∀ u ∈ (C α * Dh + (-Qh)).roots, -1 ≤ u ∧ u ≤ 1) := by
    intro α hα
    rw [← mem_circleSet_neg_iff, hiff (-α) (neg_ne_zero.mpr hα)]
    have hneg : C (-α) * Dh + Qh = -(C α * Dh + (-Qh)) := by rw [map_neg]; ring
    rw [hneg, Polynomial.roots_neg]
  have hcop_neg : ∀ u : ℝ, Dh.eval u = 0 → (-Qh).eval u ≠ 0 := fun u hu => by
    rw [eval_neg, neg_ne_zero]; exact hcop u hu
  have hQh_neg_deg : (-Qh).natDegree < d := by rwa [Polynomial.natDegree_neg]
  have hmem_neg : -α₀ ∈ circleSet n (-p) := by
    rw [← mem_circleSet_neg_iff, neg_neg]; exact hα₀_mem
  have hgap_neg : ∀ ε : ℝ, 0 < ε → ∃ α ∈ Set.Ioo (-α₀) (-α₀ + ε), α ∉ circleSet n (-p) := by
    intro ε hε
    obtain ⟨β, hβ, hβ_not⟩ := hgap ε hε
    refine ⟨-β, ⟨by linarith [hβ.2], by linarith [hβ.1]⟩, fun h => hβ_not ?_⟩
    have := (mem_circleSet_neg_iff n p (-β)).mpr h
    simpa using this
  obtain ⟨u₀, hR, heq⟩ := exists_losesRight_of_right_gap hDh_deg hQh_neg_deg hcop_neg hiff_neg
    (neg_ne_zero.mpr hα₀_ne) hmem_neg hgap_neg
  have heq' : -Qh.eval u₀ / Dh.eval u₀ = α₀ := by
    rw [eval_neg, neg_neg] at heq
    have : -(-Qh.eval u₀ / Dh.eval u₀) = -α₀ := by rw [neg_div, neg_neg]; exact heq
    linarith
  refine ⟨u₀, ⟨hR.1, hR.2.1, fun δ₀ hδ₀ => ?_⟩, heq'⟩
  obtain ⟨δ, hδ, h⟩ := hR.2.2 δ₀ hδ₀
  refine ⟨δ, hδ, fun ε hε => ?_⟩
  obtain ⟨β, hβ, hlt⟩ := h ε hε
  rw [heq] at hβ hlt
  have hneg_P : C (-β) * Dh + Qh = -(C β * Dh + (-Qh)) := by rw [map_neg]; ring
  have hneg_P0 : C (-α₀) * Dh + (-Qh) = -(C α₀ * Dh + Qh) := by rw [map_neg]; ring
  have hrm_neg : (-(C α₀ * Dh + Qh)).rootMultiplicity u₀ = (C α₀ * Dh + Qh).rootMultiplicity u₀ := by
    rw [← Polynomial.count_roots, Polynomial.roots_neg, Polynomial.count_roots]
  refine ⟨-β, ⟨by linarith [hβ.2], by linarith [hβ.1]⟩, ?_⟩
  rw [heq', hneg_P, Polynomial.roots_neg]
  rw [hneg_P0, hrm_neg] at hlt
  exact hlt

private lemma exists_maximal_gap_between {S : Set ℝ} (hS : IsClosed S) {x₁ x₂ : ℝ}
    (h1 : x₁ ∈ S) (h2 : x₂ ∈ S) (hlt : x₁ < x₂)
    (hdiff : connectedComponentIn S x₁ ≠ connectedComponentIn S x₂) :
    ∃ a b : ℝ, x₁ ≤ a ∧ a < b ∧ b ≤ x₂ ∧ a ∈ S ∧ b ∈ S ∧
      (∀ ε : ℝ, 0 < ε → ∃ α ∈ Set.Ioo a (a + ε), α ∉ S) ∧
      (∀ ε : ℝ, 0 < ε → ∃ α ∈ Set.Ioo (b - ε) b, α ∉ S) := by
  obtain ⟨g, hg_Ioo, hg_not⟩ : ∃ g ∈ Set.Ioo x₁ x₂, g ∉ S := by
    by_contra hall
    push Not at hall
    have hIcc_sub : Set.Icc x₁ x₂ ⊆ S := by
      intro y hy
      rcases eq_or_lt_of_le hy.1 with rfl | hy1
      · exact h1
      · rcases eq_or_lt_of_le hy.2 with rfl | hy2
        · exact h2
        · exact hall y ⟨hy1, hy2⟩
    have hsub := isPreconnected_Icc.subset_connectedComponentIn
      (Set.left_mem_Icc.mpr (le_of_lt hlt)) hIcc_sub
    have hmem2 : x₂ ∈ connectedComponentIn S x₁ := hsub (Set.right_mem_Icc.mpr (le_of_lt hlt))
    exact hdiff (connectedComponentIn_eq hmem2)
  set A : Set ℝ := S ∩ Set.Iic g
  set B : Set ℝ := S ∩ Set.Ici g
  have hA_ne : A.Nonempty := ⟨x₁, h1, le_of_lt hg_Ioo.1⟩
  have hA_bdd : BddAbove A := ⟨g, fun _ hy => hy.2⟩
  have hB_ne : B.Nonempty := ⟨x₂, h2, le_of_lt hg_Ioo.2⟩
  have hB_bdd : BddBelow B := ⟨g, fun _ hy => hy.2⟩
  set a : ℝ := sSup A
  set b : ℝ := sInf B
  have ha_mem : a ∈ A := (hS.inter isClosed_Iic).csSup_mem hA_ne hA_bdd
  have hb_mem : b ∈ B := (hS.inter isClosed_Ici).csInf_mem hB_ne hB_bdd
  have ha_lt_g : a < g := lt_of_le_of_ne ha_mem.2 fun heq => hg_not (heq ▸ ha_mem.1)
  have hg_lt_b : g < b := lt_of_le_of_ne hb_mem.2 fun heq => hg_not (heq.symm ▸ hb_mem.1)
  refine ⟨a, b, le_csSup hA_bdd ⟨h1, le_of_lt hg_Ioo.1⟩, lt_trans ha_lt_g hg_lt_b,
    csInf_le hB_bdd ⟨h2, le_of_lt hg_Ioo.2⟩, ha_mem.1, hb_mem.1, ?_, ?_⟩
  · intro ε hε
    set α : ℝ := min g (a + ε / 2)
    refine ⟨α, ⟨lt_min ha_lt_g (by linarith), lt_of_le_of_lt (min_le_right _ _) (by linarith)⟩, fun h => ?_⟩
    have hle := le_csSup hA_bdd ⟨h, min_le_left _ _⟩
    have hgt : a < α := lt_min ha_lt_g (by linarith)
    linarith
  · intro ε hε
    set α : ℝ := max g (b - ε / 2)
    refine ⟨α, ⟨lt_of_lt_of_le (by linarith) (le_max_right _ _), max_lt hg_lt_b (by linarith)⟩, fun h => ?_⟩
    have hge := csInf_le hB_bdd ⟨h, le_max_left _ _⟩
    have hlt' : α < b := max_lt hg_lt_b (by linarith)
    linarith

private lemma exists_finset_subset_card_eq_of_le_encard {α : Type*} {s : Set α} {k : ℕ}
    (hge : (k : ℕ∞) ≤ s.encard) :
    ∃ T : Finset α, (T : Set α) ⊆ s ∧ T.card = k := by
  by_cases hfin : s.Finite
  · have hle : k ≤ hfin.toFinset.card := by
      have heq : s.encard = (hfin.toFinset.card : ℕ∞) := by
        rw [← Set.encard_coe_eq_coe_finsetCard, Set.Finite.coe_toFinset]
      rw [heq] at hge
      exact Nat.cast_le.mp hge
    obtain ⟨T, hT_sub, hT_card⟩ := Finset.exists_subset_card_eq hle
    exact ⟨T, fun x hx => hfin.mem_toFinset.mp (hT_sub hx), hT_card⟩
  · obtain ⟨T, hT_sub, hT_card⟩ := (Set.Infinite.exists_subset_card_eq hfin k)
    exact ⟨T, hT_sub, hT_card⟩

/-- Theorem I.2, item 1: `I(p)` is a union of at most `m + 1` pairwise disjoint closed
intervals (its connected components), and `I⁺(p)` has at most `m` connected components. -/
theorem thm_I_2_upper (n : ℕ) (hn : 2 ≤ n) (p : ℝ[X]) (hp : p ∈ Tspace n) (hp0 : p ≠ 0) :
    numComponents (circleSet n p) ≤ ((n / 2 + 1 : ℕ) : ℕ∞) ∧
      (∀ α ∈ circleSet n p, IsClosed (connectedComponentIn (circleSet n p) α)) ∧
      numComponents (circleSet n p ∩ Set.Ioi 0) ≤ ((n / 2 : ℕ) : ℕ∞) := by
  let m : ℕ := n / 2
  have hclosed : IsClosed (circleSet n p) := isClosed_circleSet hn hp hp0
  have hcomp_closed : ∀ α ∈ circleSet n p, IsClosed (connectedComponentIn (circleSet n p) α) :=
    fun _ _ => isClosed_connectedComponentIn_of_isClosed hclosed
  obtain ⟨d, Dh, Qh, hd1, hdm, hDh_monic, hDh_deg, hQh_ne, hQh_deg, hcop, hW_ne, hW_deg, hiff⟩ :=
    exists_reduced_coprime_pencil hn hp hp0
  have hupper : numComponents (circleSet n p) ≤ ((m + 1 : ℕ) : ℕ∞) := by
    by_contra hgt
    push Not at hgt
    unfold numComponents at hgt
    have hge : ((m + 2 : ℕ) : ℕ∞) ≤ (connectedComponentIn (circleSet n p) '' circleSet n p).encard := by
      have h1 : ((m + 1 : ℕ) : ℕ∞) + 1 = ((m + 2 : ℕ) : ℕ∞) := by norm_cast
      rw [← h1]
      exact Order.add_one_le_of_lt hgt
    obtain ⟨T, hT_sub, hT_card⟩ := exists_finset_subset_card_eq_of_le_encard hge
    have hrep : ∀ C ∈ T, ∃ x ∈ circleSet n p, connectedComponentIn (circleSet n p) x = C :=
      fun C hC => hT_sub hC
    choose rep hrep_mem hrep_comp using fun C : T => hrep C.1 C.2
    have hrep_inj : Function.Injective rep := by
      intro C₁ C₂ hEq
      apply Subtype.ext
      rw [← hrep_comp C₁, ← hrep_comp C₂, hEq]
    set X : Finset ℝ := Finset.univ.image rep
    have hX_card : X.card = m + 2 := by
      rw [Finset.card_image_of_injective _ hrep_inj, Finset.card_univ, Fintype.card_coe, hT_card]
    let x : Fin (m + 2) → ℝ := fun i => X.orderEmbOfFin hX_card i
    have hx_strict : StrictMono x := (X.orderEmbOfFin hX_card).strictMono
    have hx_mem : ∀ i : Fin (m + 2), x i ∈ circleSet n p := by
      intro i
      have hmemX : x i ∈ X := Finset.orderEmbOfFin_mem X hX_card i
      rcases Finset.mem_image.mp hmemX with ⟨C, _, hC⟩
      rw [← hC]; exact hrep_mem C
    have hx_diff_comp : ∀ i j : Fin (m + 2), i ≠ j →
        connectedComponentIn (circleSet n p) (x i) ≠ connectedComponentIn (circleSet n p) (x j) := by
      intro i j hij hEq
      have hmem_i : x i ∈ X := Finset.orderEmbOfFin_mem X hX_card i
      have hmem_j : x j ∈ X := Finset.orderEmbOfFin_mem X hX_card j
      rcases Finset.mem_image.mp hmem_i with ⟨C₁, _, hC₁⟩
      rcases Finset.mem_image.mp hmem_j with ⟨C₂, _, hC₂⟩
      rw [← hC₁, ← hC₂, hrep_comp C₁, hrep_comp C₂] at hEq
      have hC_eq : C₁ = C₂ := Subtype.ext hEq
      rw [hC_eq, hC₂] at hC₁
      exact hij (hx_strict.injective hC₁.symm)
    have hgap_exists : ∀ j : Fin (m + 1), ∃ a b : ℝ,
        x ⟨j.1, by omega⟩ ≤ a ∧ a < b ∧ b ≤ x ⟨j.1 + 1, by omega⟩ ∧
        a ∈ circleSet n p ∧ b ∈ circleSet n p ∧
        (∀ ε : ℝ, 0 < ε → ∃ α ∈ Set.Ioo a (a + ε), α ∉ circleSet n p) ∧
        (∀ ε : ℝ, 0 < ε → ∃ α ∈ Set.Ioo (b - ε) b, α ∉ circleSet n p) := fun j =>
      exists_maximal_gap_between hclosed (hx_mem ⟨j.1, by omega⟩) (hx_mem ⟨j.1 + 1, by omega⟩)
        (hx_strict (Fin.mk_lt_mk.mpr (by omega)))
        (hx_diff_comp ⟨j.1, by omega⟩ ⟨j.1 + 1, by omega⟩ (by intro h; have := congr_arg Fin.val h; dsimp at this; omega))
    choose a b ha_ge hab hb_le ha_mem hb_mem ha_gap hb_gap using hgap_exists
    have ha_strict : StrictMono a := fun i j hij => by
      have h1 : x ⟨i.1 + 1, by omega⟩ ≤ x ⟨j.1, by omega⟩ :=
        hx_strict.monotone (Fin.mk_le_mk.mpr (by omega))
      linarith [hab i, hb_le i, ha_ge j]
    have hb_strict : StrictMono b := fun i j hij => by
      have h1 : x ⟨i.1 + 1, by omega⟩ ≤ x ⟨j.1, by omega⟩ :=
        hx_strict.monotone (Fin.mk_le_mk.mpr (by omega))
      linarith [hb_le i, ha_ge j, hab j]
    have ha_ne0 : ∀ j : Fin (m + 1), a j ≠ 0 := fun j h0 => zero_notMem_circleSet hp (h0 ▸ ha_mem j)
    have hb_ne0 : ∀ j : Fin (m + 1), b j ≠ 0 := fun j h0 => zero_notMem_circleSet hp (h0 ▸ hb_mem j)
    choose uR huR_loss huR_val using fun j : Fin (m + 1) =>
      exists_losesRight_of_right_gap hDh_deg hQh_deg hcop hiff (ha_ne0 j) (ha_mem j) (ha_gap j)
    choose uL huL_loss huL_val using fun j : Fin (m + 1) =>
      exists_losesLeft_of_left_gap hDh_deg hQh_deg hcop hiff (hb_ne0 j) (hb_mem j) (hb_gap j)
    have huR_inj : Function.Injective uR := fun i j hEq =>
      ha_strict.injective (by rw [← huR_val i, ← huR_val j, hEq])
    have huL_inj : Function.Injective uL := fun i j hEq =>
      hb_strict.injective (by rw [← huL_val i, ← huL_val j, hEq])
    set FR : Finset ℝ := Finset.univ.image uR
    set FL : Finset ℝ := Finset.univ.image uL
    set F : Finset ℝ := FR ∪ FL
    have hcard_R : FR.card = m + 1 := by
      rw [Finset.card_image_of_injective _ huR_inj, Finset.card_univ, Fintype.card_fin]
    have hcard_L : FL.card = m + 1 := by
      rw [Finset.card_image_of_injective _ huL_inj, Finset.card_univ, Fintype.card_fin]
    set W : ℝ[X] := derivative Qh * Dh - Qh * derivative Dh
    have h2m2_le : 2 * (m + 1) ≤
        ∑ u ∈ F, (W.rootMultiplicity u + if u = -1 ∨ u = 1 then 1 else 0) := by
      have h1 : 2 * (m + 1) = ∑ u ∈ F, ((if u ∈ FL then 1 else 0) + (if u ∈ FR then 1 else 0)) := by
        rw [Finset.sum_add_distrib, Finset.sum_boole, Finset.sum_boole,
            Finset.filter_mem_eq_inter, Finset.filter_mem_eq_inter]
        have hFL_sub : F ∩ FL = FL := Finset.inter_eq_right.mpr Finset.subset_union_right
        have hFR_sub : F ∩ FR = FR := Finset.inter_eq_right.mpr Finset.subset_union_left
        rw [hFL_sub, hFR_sub, hcard_L, hcard_R]; simp only [Nat.cast_id]; omega
      rw [h1]
      refine Finset.sum_le_sum fun u hu => ?_
      have hu_prop : Dh.eval u ≠ 0 ∧ u ∈ Set.Icc (-1 : ℝ) 1 ∧
          C (-Qh.eval u / Dh.eval u) * Dh + Qh ≠ 0 := by
        have hP_ne_of_ne : ∀ α : ℝ, α ≠ 0 → C α * Dh + Qh ≠ 0 := by
          intro α hα h0
          have h1' : (C α * Dh).natDegree = d := by rw [Polynomial.natDegree_C_mul hα, hDh_deg]
          have hlc : (C α * Dh + Qh).leadingCoeff = α := by
            rw [add_comm, Polynomial.leadingCoeff_add_of_degree_lt
                (Polynomial.degree_lt_degree (by rw [h1']; exact hQh_deg)),
                leadingCoeff_mul, leadingCoeff_C, hDh_monic.leadingCoeff, mul_one]
          rw [h0, leadingCoeff_zero] at hlc; exact hα hlc.symm
        rcases Finset.mem_union.mp hu with hR_m | hL_m
        · rcases Finset.mem_image.mp hR_m with ⟨j, _, rfl⟩
          exact ⟨(huR_loss j).1, (huR_loss j).2.1, hP_ne_of_ne _ (by rw [huR_val j]; exact ha_ne0 j)⟩
        · rcases Finset.mem_image.mp hL_m with ⟨j, _, rfl⟩
          exact ⟨(huL_loss j).1, (huL_loss j).2.1, hP_ne_of_ne _ (by rw [huL_val j]; exact hb_ne0 j)⟩
      have hloc := local_loss_le_wronskian hW_ne hu_prop.1 hu_prop.2.1 hu_prop.2.2
      have hleL : (if u ∈ FL then 1 else 0) ≤ (if losesLeft Dh Qh u then 1 else 0) := by
        split_ifs with h1 h2
        · exact le_rfl
        · rcases Finset.mem_image.mp h1 with ⟨j, _, rfl⟩; exact absurd (huL_loss j) h2
        · exact Nat.zero_le _
        · exact le_rfl
      have hleR : (if u ∈ FR then 1 else 0) ≤ (if losesRight Dh Qh u then 1 else 0) := by
        split_ifs with h1 h2
        · exact le_rfl
        · rcases Finset.mem_image.mp h1 with ⟨j, _, rfl⟩; exact absurd (huR_loss j) h2
        · exact Nat.zero_le _
        · exact le_rfl
      exact le_trans (Nat.add_le_add hleL hleR) hloc
    have hsum_W : ∑ u ∈ F, W.rootMultiplicity u ≤ W.natDegree := by
      have h1 : ∑ u ∈ F, W.rootMultiplicity u = ∑ u ∈ F, Multiset.count u W.roots :=
        Finset.sum_congr rfl fun u _ => (Polynomial.count_roots W).symm
      rw [h1]
      have h2 : ∑ u ∈ F, Multiset.count u W.roots ≤ ∑ u ∈ W.roots.toFinset, Multiset.count u W.roots := by
        calc ∑ u ∈ F, Multiset.count u W.roots
            = ∑ u ∈ F ∩ W.roots.toFinset, Multiset.count u W.roots := by
              symm; apply Finset.sum_subset Finset.inter_subset_left
              intro u hu hnot
              have hnot_r : u ∉ W.roots := fun hr => hnot (Finset.mem_inter.mpr ⟨hu, Multiset.mem_toFinset.mpr hr⟩)
              exact Multiset.count_eq_zero.mpr hnot_r
          _ ≤ ∑ u ∈ W.roots.toFinset, Multiset.count u W.roots :=
              Finset.sum_le_sum_of_subset Finset.inter_subset_right
      rw [Multiset.toFinset_sum_count_eq W.roots] at h2
      exact le_trans h2 (Polynomial.card_roots' W)
    have hsum_bdry : ∑ u ∈ F, (if u = -1 ∨ u = 1 then 1 else 0) ≤ 2 := by
      rw [Finset.sum_boole]
      have hsub : F.filter (fun u : ℝ => u = -1 ∨ u = 1) ⊆ ({-1, 1} : Finset ℝ) := by
        intro u hu
        simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hu ⊢
        exact hu.2
      exact le_trans (Finset.card_le_card hsub) Finset.card_le_two
    rw [Finset.sum_add_distrib] at h2m2_le
    omega
  have hpos_upper : numComponents (circleSet n p ∩ Set.Ioi 0) ≤ ((m : ℕ) : ℕ∞) := by
    set S := circleSet n p
    set Spos := S ∩ Set.Ioi 0
    have hcomp_eq : ∀ x ∈ Spos, connectedComponentIn Spos x = connectedComponentIn S x := by
      intro x hx
      apply le_antisymm
      · exact connectedComponentIn_mono x Set.inter_subset_left
      · have hsub_pos : connectedComponentIn S x ⊆ Set.Ioi 0 := by
          intro y hy
          by_contra hle
          have hle' : y ≤ 0 := not_lt.mp hle
          have hconn := (isConnected_connectedComponentIn_iff.mpr hx.1).isPreconnected
          have h0_mem : (0 : ℝ) ∈ connectedComponentIn S x :=
            (hconn.Icc_subset hy (mem_connectedComponentIn hx.1)) ⟨hle', le_of_lt hx.2⟩
          exact zero_notMem_circleSet hp (connectedComponentIn_subset S x h0_mem)
        exact (isConnected_connectedComponentIn_iff.mpr hx.1).isPreconnected.subset_connectedComponentIn
          (mem_connectedComponentIn hx.1) (fun y hy => ⟨connectedComponentIn_subset S x hy, hsub_pos hy⟩)
    set cNeg := connectedComponentIn S (-cn n (-p))
    have hcNeg_mem : cNeg ∈ connectedComponentIn S '' S :=
      ⟨-cn n (-p), Iic_neg_cn_subset_circleSet hn hp hp0 le_rfl, rfl⟩
    have hcNeg_not : cNeg ∉ connectedComponentIn Spos '' Spos := by
      rintro ⟨x, hx, heq⟩
      have hneg_pos : 0 < cn n (-p) := cn_pos_of_ne_zero hn (Tspace_neg hp) (neg_ne_zero.mpr hp0)
      have hmem : -cn n (-p) ∈ connectedComponentIn Spos x := by
        rw [heq]; exact mem_connectedComponentIn (Iic_neg_cn_subset_circleSet hn hp hp0 le_rfl)
      have hpos := (connectedComponentIn_subset Spos x hmem).2
      linarith [Set.mem_Ioi.mp hpos]
    have hsub : insert cNeg (connectedComponentIn Spos '' Spos) ⊆ connectedComponentIn S '' S := by
      intro C hC
      rcases Set.mem_insert_iff.mp hC with rfl | ⟨x, hx, rfl⟩
      · exact hcNeg_mem
      · exact ⟨x, hx.1, (hcomp_eq x hx).symm⟩
    have hcard_le : (connectedComponentIn Spos '' Spos).encard + 1 ≤
        (connectedComponentIn S '' S).encard := by
      rw [← Set.encard_insert_of_notMem hcNeg_not]
      exact Set.encard_le_encard hsub
    have hle : numComponents Spos + 1 ≤ ((m + 1 : ℕ) : ℕ∞) := le_trans hcard_le hupper
    have h1 : ((m + 1 : ℕ) : ℕ∞) = ((m : ℕ) : ℕ∞) + 1 := by norm_cast
    rw [h1] at hle
    exact ENat.add_le_add_iff_right (by simp) |>.mp hle
  exact ⟨hupper, hcomp_closed, hpos_upper⟩

/-! ## Section 3: Sharpness and integer-coefficient witnesses (`thm_I_2_sharp`) -/

private lemma numComponents_homeomorph_image (e : ℝ ≃ₜ ℝ) (S : Set ℝ) :
    numComponents (e '' S) = numComponents S := by
  have hcomp : ∀ x ∈ S, connectedComponentIn (e '' S) (e x) = e '' connectedComponentIn S x := by
    intro x hx
    have hex : e x ∈ e '' S := Set.mem_image_of_mem e hx
    apply le_antisymm
    · have hsub_pre : e.symm '' connectedComponentIn (e '' S) (e x) ⊆ connectedComponentIn S x := by
        have hconn : IsPreconnected (e.symm '' connectedComponentIn (e '' S) (e x)) :=
          (isConnected_connectedComponentIn_iff.mpr hex).isPreconnected.image
            e.symm e.symm.continuous.continuousOn
        apply hconn.subset_connectedComponentIn
        · exact ⟨e x, mem_connectedComponentIn hex, e.symm_apply_apply x⟩
        · rintro _ ⟨y, hy, rfl⟩
          rcases connectedComponentIn_subset (e '' S) (e x) hy with ⟨z, hz, rfl⟩
          simpa using hz
      intro y hy
      refine ⟨e.symm y, hsub_pre ⟨y, hy, rfl⟩, e.apply_symm_apply y⟩
    · have hconn : IsPreconnected (e '' connectedComponentIn S x) :=
        (isConnected_connectedComponentIn_iff.mpr hx).isPreconnected.image
          e e.continuous.continuousOn
      exact hconn.subset_connectedComponentIn
        ⟨x, mem_connectedComponentIn hx, rfl⟩
        (Set.image_mono (connectedComponentIn_subset S x))
  have himg : connectedComponentIn (e '' S) '' (e '' S) =
      (fun C : Set ℝ => e '' C) '' (connectedComponentIn S '' S) := by
    ext C
    simp only [Set.mem_image]
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨connectedComponentIn S x, ⟨x, hx, rfl⟩, (hcomp x hx).symm⟩
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨e x, ⟨x, hx, rfl⟩, hcomp x hx⟩
  unfold numComponents
  rw [himg]
  exact Set.InjOn.encard_image fun C₁ _ C₂ _ h => e.injective.image_injective h

private lemma circleSet_C_mul_pos {n : ℕ} {p : ℝ[X]} {c : ℝ} (hc : 0 < c) :
    circleSet n (C c * p) = (fun x => c * x) '' circleSet n p := by
  have hc_ne : c ≠ 0 := ne_of_gt hc
  ext α
  simp only [circleSet, Set.mem_ofPred_eq, Set.mem_image]
  constructor
  · intro hcr
    refine ⟨α / c, ?_, mul_div_cancel₀ α hc_ne⟩
    intro z hz
    apply hcr z
    have hpen : pencil n (C c * p) α = C c * pencil n p (α / c) := by
      unfold pencil
      conv_rhs => rw [mul_add, ← mul_assoc, ← map_mul, mul_div_cancel₀ α hc_ne]
    rw [hpen, map_mul, hz, mul_zero]
  · rintro ⟨β, hcr, rfl⟩ z hz
    apply hcr z
    have hpen : pencil n (C c * p) (c * β) = C c * pencil n p β := by
      unfold pencil; rw [map_mul]; ring
    rw [hpen, map_mul, aeval_C] at hz
    have hc_c : (algebraMap ℝ ℂ) c ≠ 0 := by
      rw [ne_eq, map_eq_zero_iff (algebraMap ℝ ℂ) (algebraMap ℝ ℂ).injective]; exact hc_ne
    exact (mul_eq_zero.mp hz).resolve_left hc_c

private lemma numComponents_circleSet_C_mul_pos {n : ℕ} {p : ℝ[X]} {c : ℝ} (hc : 0 < c) :
    numComponents (circleSet n (C c * p)) = numComponents (circleSet n p) ∧
    numComponents (circleSet n (C c * p) ∩ Set.Ioi 0) = numComponents (circleSet n p ∩ Set.Ioi 0) := by
  let e : ℝ ≃ₜ ℝ := Homeomorph.mulLeft₀ c (ne_of_gt hc)
  have he_apply : ∀ x : ℝ, e x = c * x := fun _ => rfl
  have hS : circleSet n (C c * p) = e '' circleSet n p := circleSet_C_mul_pos hc
  have hSpos : circleSet n (C c * p) ∩ Set.Ioi 0 = e '' (circleSet n p ∩ Set.Ioi 0) := by
    rw [hS]
    ext y
    simp only [Set.mem_inter_iff, Set.mem_image, Set.mem_Ioi, he_apply]
    constructor
    · rintro ⟨⟨x, hx, rfl⟩, hpos⟩
      exact ⟨x, ⟨hx, pos_of_mul_pos_right hpos (le_of_lt hc)⟩, rfl⟩
    · rintro ⟨x, ⟨hx, hx_pos⟩, rfl⟩
      exact ⟨⟨x, hx, rfl⟩, mul_pos hc hx_pos⟩
  exact ⟨by rw [hS]; exact numComponents_homeomorph_image e _,
         by rw [hSpos]; exact numComponents_homeomorph_image e _⟩

/-- Alternating `k + 1` members of `S` separated by `k` non-members force `numComponents S ≥ k + 1`. -/
private lemma numComponents_ge_of_alternating {S : Set ℝ} {k : ℕ}
    (a : Fin (k + 1) → ℝ) (b : Fin k → ℝ)
    (ha : ∀ i, a i ∈ S) (hb : ∀ j, b j ∉ S)
    (hord : ∀ j : Fin k, a j.castSucc < b j ∧ b j < a j.succ) :
    ((k + 1 : ℕ) : ℕ∞) ≤ numComponents S := by
  have ha_mono : StrictMono a :=
    Fin.strictMono_iff_lt_succ.mpr fun j => lt_trans (hord j).1 (hord j).2
  have hcontra : ∀ i₁ i₂ : Fin (k + 1), i₁ < i₂ →
      connectedComponentIn S (a i₁) = connectedComponentIn S (a i₂) → False := by
    intro i₁ i₂ hlt heq
    let j : Fin k := ⟨i₁.1, by omega⟩
    have hj1 : a i₁ < b j := (hord j).1
    have hj2 : b j < a i₂ := by
      have hle : j.succ ≤ i₂ := Fin.mk_le_mk.mpr (by omega)
      exact lt_of_lt_of_le (hord j).2 (ha_mono.monotone hle)
    have hconn := (isConnected_connectedComponentIn_iff.mpr (ha i₁)).isPreconnected
    have hi2_mem : a i₂ ∈ connectedComponentIn S (a i₁) := by
      rw [heq]; exact mem_connectedComponentIn (ha i₂)
    have hb_mem : b j ∈ connectedComponentIn S (a i₁) :=
      hconn.Icc_subset (mem_connectedComponentIn (ha i₁)) hi2_mem ⟨le_of_lt hj1, le_of_lt hj2⟩
    exact hb j (connectedComponentIn_subset S (a i₁) hb_mem)
  have hinj : Function.Injective (fun i : Fin (k + 1) => connectedComponentIn S (a i)) := by
    intro i₁ i₂ heq
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact hcontra i₁ i₂ hlt heq
    · exact hcontra i₂ i₁ hlt heq.symm
  have hsub : Set.range (fun i : Fin (k + 1) => connectedComponentIn S (a i)) ⊆
      connectedComponentIn S '' S := by
    rintro _ ⟨i, rfl⟩
    exact ⟨a i, ha i, rfl⟩
  have hcard : (Set.range (fun i : Fin (k + 1) => connectedComponentIn S (a i))).encard =
      ((k + 1 : ℕ) : ℕ∞) := by
    rw [← Set.image_univ, Set.InjOn.encard_image (fun x _ y _ h => hinj h),
        Set.encard_univ, ENat.card_eq_coe_natCard, Nat.card_fin]
  rw [← hcard]
  exact Set.encard_le_encard hsub

/-- If `C α * Dn n + Q` (`deg Q < m`, `α ≠ 0`) has `m` pairwise-disjoint sign-change intervals
inside `[-1, 1]`, then `α ∈ circleSet n (liftTspace n Q)`. -/
private lemma mem_circleSet_of_sign_changes {n : ℕ} (hn : 2 ≤ n)
    {Q : ℝ[X]} (hQ_deg : Q.natDegree < n / 2) {α : ℝ} (hα : α ≠ 0)
    (L R : Fin (n / 2) → ℝ)
    (hLR : ∀ i, -1 ≤ L i ∧ L i < R i ∧ R i ≤ 1)
    (hdisj : ∀ i j : Fin (n / 2), i < j → R i ≤ L j)
    (hsign : ∀ i, (C α * Dn n + Q).eval (L i) * (C α * Dn n + Q).eval (R i) < 0) :
    α ∈ circleSet n (liftTspace n Q) := by
  let m := n / 2
  set P : ℝ[X] := C α * Dn n + Q
  have hp_mem : liftTspace n Q ∈ Tspace n := liftTspace_mem hn hQ_deg
  have hcosP : cosPoly n (liftTspace n Q) = Q := cosPoly_unique hn hp_mem hQ_deg rfl
  have hroot_ex : ∀ i : Fin m, ∃ u ∈ Set.Ioo (L i) (R i), P.eval u = 0 := by
    intro i
    have hcont : ContinuousOn (fun x => P.eval x) (Set.Icc (L i) (R i)) := P.continuous.continuousOn
    have hle := le_of_lt (hLR i).2.1
    rcases lt_or_gt_of_ne (left_ne_zero_of_mul (ne_of_lt (hsign i))) with hL_neg | hL_pos
    · have hR_pos : 0 < P.eval (R i) := by nlinarith [hsign i]
      have h0_mem : (0 : ℝ) ∈ Set.Ioo (P.eval (L i)) (P.eval (R i)) := ⟨hL_neg, hR_pos⟩
      have hsub := intermediate_value_Ioo hle hcont
      rcases hsub h0_mem with ⟨u, hu, hev⟩
      exact ⟨u, hu, hev⟩
    · have hR_neg : P.eval (R i) < 0 := by nlinarith [hsign i]
      have h0_mem : (0 : ℝ) ∈ Set.Ioo (P.eval (R i)) (P.eval (L i)) := ⟨hR_neg, hL_pos⟩
      have hsub := intermediate_value_Ioo' hle hcont
      rcases hsub h0_mem with ⟨u, hu, hev⟩
      exact ⟨u, hu, hev⟩
  choose u hu_Ioo hu_root using hroot_ex
  have hu_strict : StrictMono u := fun i j hij =>
    lt_trans (hu_Ioo i).2 (lt_of_le_of_lt (hdisj i j hij) (hu_Ioo j).1)
  have hu_Icc : ∀ i, -1 ≤ u i ∧ u i ≤ 1 := fun i =>
    ⟨le_trans (hLR i).1 (le_of_lt (hu_Ioo i).1), le_trans (le_of_lt (hu_Ioo i).2) (hLR i).2.2⟩
  have hCαDn_deg : (C α * Dn n).natDegree = m := by rw [natDegree_C_mul hα, Dn_natDegree hn]
  have hP_deg : P.natDegree = m := by
    dsimp only [P]
    rw [natDegree_add_eq_left_of_natDegree_lt (by rw [hCαDn_deg]; exact hQ_deg), hCαDn_deg]
  have hP_lc : P.leadingCoeff = α * (2 : ℝ) ^ m := by
    dsimp only [P]
    rw [add_comm, leadingCoeff_add_of_degree_lt (degree_lt_degree (by rw [hCαDn_deg]; exact hQ_deg)),
        leadingCoeff_mul, leadingCoeff_C, Dn_leadingCoeff hn]
  have hP_ne : P ≠ 0 := by
    intro h0
    have hlc : P.leadingCoeff = 0 := by rw [h0, leadingCoeff_zero]
    rw [hP_lc] at hlc
    exact mul_ne_zero hα (pow_ne_zero _ two_ne_zero) hlc
  -- Each `(X - C (u i))` divides `P`, and they are pairwise coprime so their product divides `P`.
  have hdvd_prod : ∀ s : Finset (Fin m), (∏ i ∈ s, (X - C (u i) : ℝ[X])) ∣ P := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.prod_insert ha]
      have ha_dvd : (X - C (u a)) ∣ P := Polynomial.dvd_iff_isRoot.mpr (hu_root a)
      have hcop : IsCoprime (X - C (u a) : ℝ[X]) (∏ i ∈ s, (X - C (u i))) := by
        apply IsCoprime.prod_right
        intro b hb
        have hne : u a ≠ u b := fun heq => ha (hu_strict.injective heq ▸ hb)
        exact Polynomial.isCoprime_X_sub_C_of_isUnit_sub (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hne))
      exact hcop.mul_dvd ha_dvd ih
  rcases hdvd_prod Finset.univ with ⟨q, hq⟩
  set prodLin : ℝ[X] := ∏ i : Fin m, (X - C (u i))
  have hprod_monic : prodLin.Monic :=
    Polynomial.monic_prod_of_monic _ _ fun i _ => Polynomial.monic_X_sub_C (u i)
  have hprod_deg : prodLin.natDegree = m := by
    rw [Polynomial.natDegree_prod_of_monic _ _ fun i _ => Polynomial.monic_X_sub_C (u i)]
    simp
  have hq_ne : q ≠ 0 := fun h0 => hP_ne (by rw [hq, h0, mul_zero])
  have hq_deg : q.natDegree = 0 := by
    have hmul_deg := Polynomial.natDegree_mul hprod_monic.ne_zero hq_ne
    rw [← hq, hP_deg, hprod_deg] at hmul_deg
    omega
  have hq_eq : q = C (α * (2 : ℝ) ^ m) := by
    have hqC := Polynomial.eq_C_of_natDegree_eq_zero hq_deg
    have hlc : P.leadingCoeff = q.coeff 0 := by
      conv_lhs => rw [hq, hqC]
      rw [Polynomial.leadingCoeff_mul, hprod_monic.leadingCoeff, one_mul,
          Polynomial.leadingCoeff_C]
    rw [hqC, ← hlc, hP_lc]
  have hfac : C α * Dn n + cosPoly n (liftTspace n Q) =
      C (α * (2 : ℝ) ^ m) * ∏ i : Fin m, (X - C (u i)) := by
    rw [hcosP]
    show P = C (α * (2 : ℝ) ^ m) * prodLin
    rw [hq, hq_eq, mul_comm]
  exact (circleRooted_pencil_iff hn hp_mem hα).mpr ⟨u, hu_Icc, hfac⟩

/-- Sign-change witness is an open condition in the coefficients of `Q` (`deg Q < m`). -/
private lemma mem_circleSet_open_of_sign_changes {n : ℕ} (hn : 2 ≤ n)
    {Q : ℝ[X]} (hQ_deg : Q.natDegree < n / 2) {α : ℝ} (hα : α ≠ 0)
    (L R : Fin (n / 2) → ℝ)
    (hLR : ∀ i, -1 ≤ L i ∧ L i < R i ∧ R i ≤ 1)
    (hdisj : ∀ i j : Fin (n / 2), i < j → R i ≤ L j)
    (hsign : ∀ i, (C α * Dn n + Q).eval (L i) * (C α * Dn n + Q).eval (R i) < 0) :
    ∃ η : ℝ, 0 < η ∧ ∀ Q' : ℝ[X], Q'.natDegree < n / 2 →
      (∀ j < n / 2, |Q'.coeff j - Q.coeff j| < η) →
      α ∈ circleSet n (liftTspace n Q') := by
  let m := n / 2
  have hm_pos : 0 < m := by omega
  set P : ℝ[X] := C α * Dn n + Q
  have hval_pos : ∀ i : Fin m, 0 < min (|P.eval (L i)|) (|P.eval (R i)|) := fun i =>
    lt_min (abs_pos.mpr (left_ne_zero_of_mul (ne_of_lt (hsign i))))
           (abs_pos.mpr (right_ne_zero_of_mul (ne_of_lt (hsign i))))
  have huniv : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, hm_pos⟩, Finset.mem_univ _⟩
  set M : ℝ := Finset.inf' Finset.univ huniv (fun i => min (|P.eval (L i)|) (|P.eval (R i)|))
  have hM_pos : 0 < M := (Finset.lt_inf'_iff huniv).mpr fun i _ => hval_pos i
  set η : ℝ := M / (2 * (m : ℝ))
  have hη_pos : 0 < η := div_pos hM_pos (by positivity)
  refine ⟨η, hη_pos, fun Q' hQ'_deg hclose => ?_⟩
  apply mem_circleSet_of_sign_changes hn hQ'_deg hα L R hLR hdisj
  intro i
  have heval_diff : ∀ x ∈ Set.Icc (-1 : ℝ) 1,
      |(C α * Dn n + Q').eval x - P.eval x| < M := by
    intro x hx
    have hsub : (C α * Dn n + Q').eval x - P.eval x = (Q' - Q).eval x := by
      dsimp only [P]; simp only [eval_add, eval_sub]; ring
    rw [hsub]
    have hdeg_sub : (Q' - Q).natDegree < m :=
      lt_of_le_of_lt (natDegree_sub_le _ _) (max_lt hQ'_deg hQ_deg)
    have hev : (Q' - Q).eval x = ∑ j ∈ Finset.range m, (Q'.coeff j - Q.coeff j) * x ^ j := by
      rw [Polynomial.eval_eq_sum_range' hdeg_sub]
      refine Finset.sum_congr rfl fun j _ => by rw [coeff_sub]
    rw [hev]
    have hx_abs : |x| ≤ 1 := abs_le.mpr hx
    calc |∑ j ∈ Finset.range m, (Q'.coeff j - Q.coeff j) * x ^ j|
        ≤ ∑ j ∈ Finset.range m, |(Q'.coeff j - Q.coeff j) * x ^ j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ Finset.range m, η := by
          apply Finset.sum_le_sum
          intro j hj
          rw [abs_mul, abs_pow]
          have h1 : |Q'.coeff j - Q.coeff j| ≤ η := le_of_lt (hclose j (Finset.mem_range.mp hj))
          have h2 : |x| ^ j ≤ 1 := pow_le_one₀ (abs_nonneg x) hx_abs
          nlinarith [abs_nonneg (Q'.coeff j - Q.coeff j)]
      _ = (m : ℝ) * η := by simp [nsmul_eq_mul]
      _ = M / 2 := by
          dsimp only [η]; have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          field_simp
      _ < M := by linarith
  have hM_le_L : M ≤ |P.eval (L i)| :=
    le_trans (Finset.inf'_le _ (Finset.mem_univ i)) (min_le_left _ _)
  have hM_le_R : M ≤ |P.eval (R i)| :=
    le_trans (Finset.inf'_le _ (Finset.mem_univ i)) (min_le_right _ _)
  have hdL := heval_diff (L i) ⟨(hLR i).1, le_trans (le_of_lt (hLR i).2.1) (hLR i).2.2⟩
  have hdR := heval_diff (R i) ⟨le_trans (hLR i).1 (le_of_lt (hLR i).2.1), (hLR i).2.2⟩
  have hsame_sign : ∀ a b : ℝ, |b - a| < |a| → (0 < a → 0 < b) ∧ (a < 0 → b < 0) := by
    intro a b hab
    constructor
    · intro ha; rw [abs_of_pos ha] at hab; linarith [(abs_lt.mp hab).1]
    · intro ha; rw [abs_of_neg ha] at hab; linarith [(abs_lt.mp hab).2]
  have hsL := hsame_sign (P.eval (L i)) ((C α * Dn n + Q').eval (L i)) (lt_of_lt_of_le hdL hM_le_L)
  have hsR := hsame_sign (P.eval (R i)) ((C α * Dn n + Q').eval (R i)) (lt_of_lt_of_le hdR hM_le_R)
  rcases lt_or_gt_of_ne (left_ne_zero_of_mul (ne_of_lt (hsign i))) with hL_neg | hL_pos
  · have hR_pos : 0 < P.eval (R i) := by nlinarith [hsign i]
    exact mul_neg_of_neg_of_pos (hsL.2 hL_neg) (hsR.1 hR_pos)
  · have hR_neg : P.eval (R i) < 0 := by nlinarith [hsign i]
    exact mul_neg_of_pos_of_neg (hsL.1 hL_pos) (hsR.2 hR_neg)

/-- Non-membership `α ∉ circleSet n (liftTspace n Q)` (`α ≠ 0`) is open in the coefficients of `Q`. -/
private lemma notMem_circleSet_open {n : ℕ} (hn : 2 ≤ n)
    {Q : ℝ[X]} (hQ_deg : Q.natDegree < n / 2) {α : ℝ} (hα : α ≠ 0)
    (hnot : α ∉ circleSet n (liftTspace n Q)) :
    ∃ η : ℝ, 0 < η ∧ ∀ Q' : ℝ[X], Q'.natDegree < n / 2 →
      (∀ j < n / 2, |Q'.coeff j - Q.coeff j| < η) →
      α ∉ circleSet n (liftTspace n Q') := by
  by_contra hall
  push Not at hall
  have hseq_ex : ∀ r : ℕ, ∃ Q' : ℝ[X], Q'.natDegree < n / 2 ∧
      (∀ j < n / 2, |Q'.coeff j - Q.coeff j| < (1 : ℝ) / ((r : ℝ) + 1)) ∧
      α ∈ circleSet n (liftTspace n Q') :=
    fun r => hall (1 / ((r : ℝ) + 1)) (by positivity)
  choose Qseq hQseq_deg hQseq_close hQseq_mem using hseq_ex
  have hfac_ex : ∀ r : ℕ, ∃ u : Fin (n / 2) → ℝ, (∀ i, u i ∈ Set.Icc (-1 : ℝ) 1) ∧
      C α * Dn n + Qseq r = C (α * (2 : ℝ) ^ (n / 2)) * ∏ i : Fin (n / 2), (X - C (u i)) := by
    intro r
    have hmem_T : liftTspace n (Qseq r) ∈ Tspace n := liftTspace_mem hn (hQseq_deg r)
    have hcos : cosPoly n (liftTspace n (Qseq r)) = Qseq r :=
      cosPoly_unique hn hmem_T (hQseq_deg r) rfl
    obtain ⟨u, hu, hfac⟩ := (circleRooted_pencil_iff hn hmem_T hα).mp (hQseq_mem r)
    rw [hcos] at hfac
    exact ⟨u, hu, hfac⟩
  choose useq hu_mem hfac using hfac_ex
  have hlim : ∀ j : ℕ, Tendsto (fun r => (C α * Dn n + Qseq r).coeff j) atTop
      (𝓝 ((C α * Dn n + Q).coeff j)) := by
    intro j
    simp only [coeff_add, coeff_C_mul]
    refine tendsto_const_nhds.add ?_
    by_cases hj : j < n / 2
    · rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
      refine ⟨N, fun r hr => ?_⟩
      rw [Real.dist_eq]
      have hr1 : (1 : ℝ) / ((r : ℝ) + 1) < ε := by
        have hN_le : (N : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
        rw [div_lt_iff₀ (by positivity)]
        have h1 : 1 / ε < (r : ℝ) + 1 := by linarith
        have := (div_lt_iff₀ hε).mp h1
        linarith
      exact lt_trans (hQseq_close r j hj) hr1
    · have h0 : ∀ r, (Qseq r).coeff j = 0 := fun r =>
        Polynomial.coeff_eq_zero_of_natDegree_lt (by have := hQseq_deg r; omega)
      have hQ0 : Q.coeff j = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      simp only [h0, hQ0]
      exact tendsto_const_nhds
  obtain ⟨u, hu, hfac_lim⟩ :=
    exists_root_tuple_limit isCompact_Icc hu_mem hfac tendsto_const_nhds hlim
  have hmem_T : liftTspace n Q ∈ Tspace n := liftTspace_mem hn hQ_deg
  have hcos : cosPoly n (liftTspace n Q) = Q := cosPoly_unique hn hmem_T hQ_deg rfl
  rw [← hcos] at hfac_lim
  exact hnot ((circleRooted_pencil_iff hn hmem_T hα).mpr ⟨u, hu, hfac_lim⟩)

private def liftEvenQ (m : ℕ) (Q : ℚ[X]) : ℚ[X] :=
  ∑ k ∈ Finset.range (m + 1), C (Q.coeff k / (2 : ℚ) ^ k) * (X ^ (m - k) * (X ^ 2 + 1) ^ k)

private def liftTspaceQ (n : ℕ) (Q : ℚ[X]) : ℚ[X] :=
  (X + 1) ^ (n % 2) * liftEvenQ (n / 2) Q

private lemma liftTspace_map_rat (n : ℕ) (Qrat : ℚ[X]) :
    liftTspace n (Qrat.map (algebraMap ℚ ℝ)) = (liftTspaceQ n Qrat).map (algebraMap ℚ ℝ) := by
  unfold liftTspace liftTspaceQ liftEven liftEvenQ
  simp only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_add, Polynomial.map_sum,
    Polynomial.map_C, Polynomial.map_X, Polynomial.map_one, Polynomial.coeff_map, map_div₀, map_pow,
    map_ofNat]

private lemma exists_pos_nat_mul_int_coeffs (P : ℚ[X]) :
    ∃ N : ℕ, 0 < N ∧ ∀ j : ℕ, ∃ z : ℤ, (C (N : ℝ) * P.map (algebraMap ℚ ℝ)).coeff j = z := by
  let N : ℕ := ∏ j ∈ Finset.range (P.natDegree + 1), (P.coeff j).den
  have hN_pos : 0 < N := Finset.prod_pos fun j _ => (P.coeff j).pos
  refine ⟨N, hN_pos, fun j => ?_⟩
  rw [coeff_C_mul, Polynomial.coeff_map]
  by_cases hj : j ≤ P.natDegree
  · have hdvd : (P.coeff j).den ∣ N :=
      Finset.dvd_prod_of_mem (fun k => (P.coeff k).den) (Finset.mem_range.mpr (by omega))
    rcases hdvd with ⟨k, hk⟩
    refine ⟨(k : ℤ) * (P.coeff j).num, ?_⟩
    have hq : ((N : ℚ) * P.coeff j) = (((k : ℤ) * (P.coeff j).num : ℤ) : ℚ) := by
      rw [hk, Nat.cast_mul, mul_comm ((P.coeff j).den : ℚ) (k : ℚ), mul_assoc,
          Rat.den_mul_eq_num]
      push_cast; ring
    have hcast := congr_arg (algebraMap ℚ ℝ) hq
    simpa only [map_mul, map_natCast, map_intCast] using hcast
  · have h0 : P.coeff j = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    rw [h0, map_zero, mul_zero]
    exact ⟨0, by simp⟩

/-! ### Explicit `R_ε` / `Q_ε` construction for `n ≥ 4` -/

private def tExt (n : ℕ) (k : Fin (n / 2 + 2)) : ℝ :=
  if k.1 = 0 then -1
  else if hm : k.1 - 1 < n / 2 then tNode0 n ⟨k.1 - 1, hm⟩
  else 1

private lemma tExt_strictMono {n : ℕ} (hn : 2 ≤ n) : StrictMono (tExt n) := by
  rw [Fin.strictMono_iff_lt_succ]
  intro k
  unfold tExt
  by_cases hk0 : k.1 = 0
  · have hm : 0 < n / 2 := by omega
    simp only [Fin.val_castSucc, Fin.val_succ, hk0, ↓reduceIte,
      show (0 : ℕ) + 1 ≠ 0 by omega, show (0 : ℕ) + 1 - 1 < n / 2 by omega, ↓reduceDIte]
    exact (tNode0_mem_Ioo hn ⟨0, hm⟩).1
  · have hkm1 : k.1 - 1 < n / 2 := by omega
    simp only [Fin.val_castSucc, Fin.val_succ, hk0, hkm1, ↓reduceIte, ↓reduceDIte,
      show k.1 + 1 ≠ 0 by omega]
    by_cases hkm2 : k.1 < n / 2
    · simp only [show k.1 + 1 - 1 < n / 2 by omega, ↓reduceDIte]
      exact tNode0_strictMono hn (Fin.mk_lt_mk.mpr (by omega))
    · simp only [show ¬ k.1 + 1 - 1 < n / 2 by omega, ↓reduceDIte]
      exact (tNode0_mem_Ioo hn ⟨k.1 - 1, hkm1⟩).2

private def sharpDelta (n : ℕ) : ℝ :=
  Finset.inf' Finset.univ Finset.univ_nonempty
    (fun k : Fin (n / 2 + 1) => tExt n k.succ - tExt n k.castSucc)

private lemma sharpDelta_pos {n : ℕ} (hn : 2 ≤ n) : 0 < sharpDelta n := by
  unfold sharpDelta
  rw [Finset.lt_inf'_iff]
  intro k _
  exact sub_pos.mpr (tExt_strictMono hn Fin.castSucc_lt_succ)

private lemma sharpDelta_le_gap {n : ℕ} (k : Fin (n / 2 + 1)) :
    sharpDelta n ≤ tExt n k.succ - tExt n k.castSucc :=
  Finset.inf'_le _ (Finset.mem_univ k)

private lemma fin_sum_sub_castSucc {k : ℕ} (f : Fin (k + 1) → ℝ) :
    ∑ i : Fin k, (f i.succ - f i.castSucc) = f (Fin.last k) - f 0 := by
  induction k with
  | zero => simp [Fin.last]
  | succ k ih =>
    have hcs : ∀ i : Fin k, i.castSucc.succ = i.succ.castSucc := fun i => by ext; rfl
    rw [Fin.sum_univ_castSucc]
    simp only [hcs]
    rw [ih (fun i => f i.castSucc)]
    have h0 : (0 : Fin (k + 1)).castSucc = (0 : Fin (k + 2)) := rfl
    have hsucc : (Fin.last k : Fin (k + 1)).succ = Fin.last (k + 1) := by ext; simp [Fin.last]
    rw [h0, hsucc]; ring

private lemma sharpDelta_lt_one {n : ℕ} (hn : 4 ≤ n) : sharpDelta n < 1 := by
  let m := n / 2
  have hm : 2 ≤ m := by omega
  have hsum_le : ((m + 1 : ℕ) : ℝ) * sharpDelta n ≤
      ∑ k : Fin (m + 1), (tExt n k.succ - tExt n k.castSucc) := by
    calc ((m + 1 : ℕ) : ℝ) * sharpDelta n
        = ∑ _k : Fin (m + 1), sharpDelta n := by simp [nsmul_eq_mul]
      _ ≤ ∑ k : Fin (m + 1), (tExt n k.succ - tExt n k.castSucc) :=
          Finset.sum_le_sum fun k _ => sharpDelta_le_gap k
  have htele : ∑ k : Fin (m + 1), (tExt n k.succ - tExt n k.castSucc) = 2 := by
    rw [fin_sum_sub_castSucc (tExt n)]
    have hlast : tExt n (Fin.last (m + 1)) = 1 := by
      unfold tExt; simp [Fin.last, m]
    have hzero : tExt n 0 = -1 := by
      unfold tExt; simp
    rw [hlast, hzero]; ring
  rw [htele] at hsum_le
  have hm3 : (3 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by
    exact_mod_cast (show 3 ≤ m + 1 by omega)
  have hpos := sharpDelta_pos (by omega : 2 ≤ n)
  nlinarith

private lemma sharpDelta_le_first {n : ℕ} (hn : 2 ≤ n) :
    sharpDelta n ≤ tNode0 n ⟨0, by omega⟩ + 1 := by
  have h := sharpDelta_le_gap (n := n) ⟨0, by omega⟩
  have h1 : tExt n (⟨0, by omega⟩ : Fin (n / 2 + 1)).succ = tNode0 n ⟨0, by omega⟩ := by
    unfold tExt; simp [Fin.succ, show 0 < n / 2 by omega]
  have h0 : tExt n (⟨0, by omega⟩ : Fin (n / 2 + 1)).castSucc = -1 := by
    unfold tExt; simp [Fin.castSucc]
  rw [h1, h0] at h; linarith

private lemma sharpDelta_le_last {n : ℕ} (hn : 2 ≤ n) :
    sharpDelta n ≤ 1 - tNode0 n ⟨n / 2 - 1, by omega⟩ := by
  have h := sharpDelta_le_gap (n := n) ⟨n / 2, by omega⟩
  have h1 : tExt n (⟨n / 2, by omega⟩ : Fin (n / 2 + 1)).succ = 1 := by
    unfold tExt; simp [Fin.succ]
  have h0 : tExt n (⟨n / 2, by omega⟩ : Fin (n / 2 + 1)).castSucc = tNode0 n ⟨n / 2 - 1, by omega⟩ := by
    unfold tExt
    have hne : n / 2 ≠ 0 := by omega
    have hlt : n / 2 - 1 < n / 2 := by omega
    simp only [Fin.castSucc_mk, hne, hlt, ↓reduceIte, ↓reduceDIte]
  rw [h1, h0] at h; exact h

private lemma sharpDelta_le_sub {n : ℕ} (hn : 2 ≤ n) {i j : Fin (n / 2)} (hij : i < j) :
    sharpDelta n ≤ tNode0 n j - tNode0 n i := by
  have hi1 : i.1 + 1 < n / 2 := by omega
  have hgap := sharpDelta_le_gap (n := n) ⟨i.1 + 1, by omega⟩
  have h1 : tExt n (⟨i.1 + 1, by omega⟩ : Fin (n / 2 + 1)).succ = tNode0 n ⟨i.1 + 1, hi1⟩ := by
    unfold tExt
    simp only [Fin.succ_mk, show i.1 + 1 + 1 ≠ 0 by omega, show i.1 + 1 + 1 - 1 < n / 2 by omega, ↓reduceDIte]
    congr 1
  have h0 : tExt n (⟨i.1 + 1, by omega⟩ : Fin (n / 2 + 1)).castSucc = tNode0 n i := by
    unfold tExt
    simp only [Fin.castSucc_mk, show i.1 + 1 ≠ 0 by omega, show i.1 + 1 - 1 < n / 2 by omega, ↓reduceDIte]
    congr 1
  rw [h1, h0] at hgap
  have hle : tNode0 n ⟨i.1 + 1, hi1⟩ ≤ tNode0 n j :=
    (tNode0_strictMono hn).monotone (Fin.mk_le_mk.mpr (by omega))
  linarith

private def sharpEps (n : ℕ) : ℝ :=
  sharpDelta n ^ 4 / (300 * ((n / 2 : ℕ) : ℝ) ^ 2)

private lemma sharpEps_pos {n : ℕ} (hn : 4 ≤ n) : 0 < sharpEps n := by
  unfold sharpEps
  have hδ := sharpDelta_pos (by omega : 2 ≤ n)
  have hm : (0 : ℝ) < (n / 2 : ℕ) := by exact_mod_cast (show 0 < n / 2 by omega)
  positivity

private def sharpQ (n : ℕ) (ε : ℝ) : ℝ[X] :=
  let m := n / 2
  C (-(2 : ℝ) ^ m) *
      (∏ i ∈ (Finset.univ : Finset (Fin m)).filter (fun i => i.1 ≠ 0), (X - C (tNode0 n i))) +
    C ((2 : ℝ) ^ m * ε) *
      ∑ j ∈ (Finset.univ : Finset (Fin m)).filter (fun j => j.1 ≠ 0),
        ∏ i ∈ (Finset.univ : Finset (Fin m)).erase j, (X - C (tNode0 n i))

private lemma sharpQ_natDegree_lt {n : ℕ} (hn : 4 ≤ n) (ε : ℝ) :
    (sharpQ n ε).natDegree < n / 2 := by
  let m := n / 2
  have hm : 2 ≤ m := by omega
  have hprod_deg : ∀ s : Finset (Fin m), s.card < m →
      (∏ i ∈ s, (X - C (tNode0 n i) : ℝ[X])).natDegree < m := by
    intro s hs
    rw [Polynomial.natDegree_prod_of_monic _ _ fun i _ => Polynomial.monic_X_sub_C _]
    simp [hs]
  have hcard_filt : ((Finset.univ : Finset (Fin m)).filter (fun i => i.1 ≠ 0)).card < m := by
    have hnot : (⟨0, by omega⟩ : Fin m) ∉ (Finset.univ : Finset (Fin m)).filter (fun i => i.1 ≠ 0) := by
      simp
    have hss : (Finset.univ : Finset (Fin m)).filter (fun i => i.1 ≠ 0) ⊂ Finset.univ :=
      Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, fun heq => hnot (by rw [heq]; exact Finset.mem_univ _)⟩
    simpa [Fintype.card_fin] using Finset.card_lt_card hss
  have hdeg1 : (C (-(2 : ℝ) ^ m) *
      ∏ i ∈ (Finset.univ : Finset (Fin m)).filter (fun i => i.1 ≠ 0), (X - C (tNode0 n i))).natDegree < m :=
    lt_of_le_of_lt (Polynomial.natDegree_C_mul_le _ _) (hprod_deg _ hcard_filt)
  have hdeg2 : (C ((2 : ℝ) ^ m * ε) *
      ∑ j ∈ (Finset.univ : Finset (Fin m)).filter (fun j => j.1 ≠ 0),
        ∏ i ∈ (Finset.univ : Finset (Fin m)).erase j, (X - C (tNode0 n i))).natDegree < m := by
    apply lt_of_le_of_lt (Polynomial.natDegree_C_mul_le _ _)
    apply lt_of_le_of_lt (Polynomial.natDegree_sum_le _ _)
    rw [Finset.fold_max_lt]
    refine ⟨by omega, fun j _ => ?_⟩
    apply hprod_deg
    rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin]
    omega
  unfold sharpQ
  exact lt_of_le_of_lt (natDegree_add_le _ _) (max_lt hdeg1 hdeg2)

private lemma sharpQ_eval_tNode0_ne_zero {n : ℕ} (hn : 4 ≤ n) {ε : ℝ} (hε : 0 < ε)
    (l : Fin (n / 2)) : (sharpQ n ε).eval (tNode0 n l) ≠ 0 := by
  let m := n / 2
  have hn2 : 2 ≤ n := by omega
  unfold sharpQ
  simp only [eval_add, eval_mul, eval_C, eval_finsetSum, eval_prod, eval_sub, eval_X]
  by_cases hl0 : l.1 = 0
  · have hsum0 : ∑ j ∈ (Finset.univ : Finset (Fin m)).filter (fun j => j.1 ≠ 0),
        ∏ i ∈ (Finset.univ : Finset (Fin m)).erase j, (tNode0 n l - tNode0 n i) = 0 := by
      apply Finset.sum_eq_zero
      intro j hj
      have hj0 : j.1 ≠ 0 := (Finset.mem_filter.mp hj).2
      have hlj : l ≠ j := fun heq => hj0 (heq ▸ hl0)
      exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hlj, Finset.mem_univ l⟩) (sub_self _)
    rw [hsum0, mul_zero, add_zero]
    refine mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero _ two_ne_zero)) ?_
    rw [Finset.prod_ne_zero_iff]
    intro i hi
    have hi0 : i.1 ≠ 0 := (Finset.mem_filter.mp hi).2
    exact sub_ne_zero.mpr fun heq => hi0 (by have := (tNode0_strictMono hn2).injective heq; rw [← this, hl0])
  · have hprod0 : ∏ i ∈ (Finset.univ : Finset (Fin m)).filter (fun i => i.1 ≠ 0),
        (tNode0 n l - tNode0 n i) = 0 :=
      Finset.prod_eq_zero (Finset.mem_filter.mpr ⟨Finset.mem_univ l, hl0⟩) (sub_self _)
    have hsum_single : ∑ j ∈ (Finset.univ : Finset (Fin m)).filter (fun j => j.1 ≠ 0),
        ∏ i ∈ (Finset.univ : Finset (Fin m)).erase j, (tNode0 n l - tNode0 n i) =
        ∏ i ∈ (Finset.univ : Finset (Fin m)).erase l, (tNode0 n l - tNode0 n i) := by
      rw [Finset.sum_eq_single l]
      · intro j _ hjl
        exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨Ne.symm hjl, Finset.mem_univ l⟩) (sub_self _)
      · intro hnot; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ l, hl0⟩) hnot
    rw [hprod0, mul_zero, zero_add, hsum_single]
    refine mul_ne_zero (mul_ne_zero (pow_ne_zero _ two_ne_zero) (ne_of_gt hε)) ?_
    rw [Finset.prod_ne_zero_iff]
    intro i hi
    have hil : i ≠ l := (Finset.mem_erase.mp hi).1
    exact sub_ne_zero.mpr fun heq => hil ((tNode0_strictMono hn2).injective heq).symm

private def sharpR (n : ℕ) (ε : ℝ) (u : ℝ) : ℝ :=
  if h : 0 < n / 2 then
    1 / (u - tNode0 n ⟨0, h⟩) -
      ε * ∑ i ∈ (Finset.univ : Finset (Fin (n / 2))).filter (fun i => i.1 ≠ 0),
        1 / (u - tNode0 n i)
  else 0

private def sharpRDeriv (n : ℕ) (ε : ℝ) (u : ℝ) : ℝ :=
  if h : 0 < n / 2 then
    -(1 / (u - tNode0 n ⟨0, h⟩) ^ 2) +
      ε * ∑ i ∈ (Finset.univ : Finset (Fin (n / 2))).filter (fun i => i.1 ≠ 0),
        1 / (u - tNode0 n i) ^ 2
  else 0

private lemma eval_pencil_sharpQ_eq {n : ℕ} (hn : 4 ≤ n) (ε α u : ℝ)
    (hu : ∀ i : Fin (n / 2), u ≠ tNode0 n i) :
    (C α * Dn n + sharpQ n ε).eval u = (Dn n).eval u * (α - sharpR n ε u) := by
  let m := n / 2
  have hm : 0 < n / 2 := by omega
  have hne : ∀ i : Fin m, u - tNode0 n i ≠ 0 := fun i => sub_ne_zero.mpr (hu i)
  have hDn : (Dn n).eval u = (2 : ℝ) ^ m * ∏ i : Fin m, (u - tNode0 n i) := by
    unfold Dn; simp [eval_prod, m]
  have hprod_erase : ∀ j : Fin m,
      ∏ i ∈ (Finset.univ : Finset (Fin m)).erase j, (u - tNode0 n i) =
        (∏ i : Fin m, (u - tNode0 n i)) * (1 / (u - tNode0 n j)) := by
    intro j
    have hsplit := Finset.mul_prod_erase Finset.univ (fun i : Fin m => u - tNode0 n i) (Finset.mem_univ j)
    have hne_j := hne j
    rw [← hsplit]; field_simp
  have hfilt_eq : (Finset.univ : Finset (Fin m)).filter (fun i => i.1 ≠ 0) =
      (Finset.univ : Finset (Fin m)).erase ⟨0, hm⟩ := by
    ext i; simp [Fin.ext_iff]
  have hQ_eval : (sharpQ n ε).eval u = -(Dn n).eval u * sharpR n ε u := by
    unfold sharpQ sharpR
    simp only [hm, ↓reduceDIte, eval_add, eval_mul, eval_C, eval_finsetSum, eval_prod, eval_sub, eval_X]
    rw [hfilt_eq, hprod_erase ⟨0, hm⟩]
    have hsum_rew : ∑ j ∈ (Finset.univ : Finset (Fin m)).erase ⟨0, hm⟩,
        ∏ i ∈ (Finset.univ : Finset (Fin m)).erase j, (u - tNode0 n i) =
        (∏ i : Fin m, (u - tNode0 n i)) *
          ∑ j ∈ (Finset.univ : Finset (Fin m)).erase ⟨0, hm⟩, (1 / (u - tNode0 n j)) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => hprod_erase j
    rw [hsum_rew, hDn]
    ring
  simp only [eval_add, eval_mul, eval_C]
  rw [hQ_eval]; ring

private lemma hasDerivAt_sharpR {n : ℕ} (hn : 4 ≤ n) (ε u : ℝ)
    (hu : ∀ i : Fin (n / 2), u ≠ tNode0 n i) :
    HasDerivAt (sharpR n ε) (sharpRDeriv n ε u) u := by
  let m := n / 2
  have hm : 0 < n / 2 := by omega
  have hfun : sharpR n ε = fun x =>
      1 / (x - tNode0 n ⟨0, hm⟩) -
        ε * ∑ i ∈ (Finset.univ : Finset (Fin m)).filter (fun i => i.1 ≠ 0),
          1 / (x - tNode0 n i) := by
    ext x; unfold sharpR; simp only [hm, ↓reduceDIte]; rfl
  have hderiv_val : sharpRDeriv n ε u =
      -(1 / (u - tNode0 n ⟨0, hm⟩) ^ 2) -
        ε * ∑ i ∈ (Finset.univ : Finset (Fin m)).filter (fun i => i.1 ≠ 0),
          -(1 / (u - tNode0 n i) ^ 2) := by
    unfold sharpRDeriv
    simp only [hm, ↓reduceDIte, Finset.sum_neg_distrib]
    ring
  rw [hfun, hderiv_val]
  have hterm : ∀ i : Fin m,
      HasDerivAt (fun x : ℝ => 1 / (x - tNode0 n i)) (-(1 / (u - tNode0 n i) ^ 2)) u := by
    intro i
    have h1 : HasDerivAt (fun x : ℝ => (x - tNode0 n i)⁻¹)
        (-(1 : ℝ) / (u - tNode0 n i) ^ 2) u :=
      ((hasDerivAt_id u).sub_const (tNode0 n i)).inv (sub_ne_zero.mpr (hu i))
    have hrew : (fun x : ℝ => 1 / (x - tNode0 n i)) = fun x => (x - tNode0 n i)⁻¹ := by
      ext x; exact one_div _
    rw [hrew]; rw [neg_div] at h1; exact h1
  have hsum : HasDerivAt
      (fun x : ℝ => ∑ i ∈ (Finset.univ : Finset (Fin m)).filter (fun i => i.1 ≠ 0),
        1 / (x - tNode0 n i))
      (∑ i ∈ (Finset.univ : Finset (Fin m)).filter (fun i => i.1 ≠ 0),
        -(1 / (u - tNode0 n i) ^ 2)) u := by
    simpa using HasDerivAt.fun_sum fun i (_ : i ∈ (Finset.univ : Finset (Fin m)).filter (fun i => i.1 ≠ 0)) => hterm i
  exact (hterm ⟨0, hm⟩).sub (hsum.const_mul ε)

private lemma Dn_eval_mul_pos_of_same_gap {n : ℕ} (_hn : 2 ≤ n)
    {a b : ℝ} (hord : ∀ i : Fin (n / 2), (tNode0 n i < a ∧ tNode0 n i < b) ∨ (a < tNode0 n i ∧ b < tNode0 n i)) :
    0 < (Dn n).eval a * (Dn n).eval b := by
  unfold Dn
  simp only [eval_mul, eval_C, eval_prod, eval_sub, eval_X]
  have hrew : (2 : ℝ) ^ (n / 2) * (∏ i : Fin (n / 2), (a - tNode0 n i)) *
      ((2 : ℝ) ^ (n / 2) * (∏ i : Fin (n / 2), (b - tNode0 n i))) =
      ((2 : ℝ) ^ (n / 2)) ^ 2 * ∏ i : Fin (n / 2), ((a - tNode0 n i) * (b - tNode0 n i)) := by
    rw [Finset.prod_mul_distrib]; ring
  rw [hrew]
  apply mul_pos (by positivity)
  apply Finset.prod_pos
  intro i _
  rcases hord i with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact mul_pos (by linarith) (by linarith)
  · exact mul_pos_of_neg_of_neg (by linarith) (by linarith)

/-- Helper: right endpoint of the `k`-th gap (`t_{k+1}` if `k + 1 < m`, else `1`). -/
private def sharpRight (n : ℕ) (k : Fin (n / 2)) : ℝ :=
  if h : k.1 + 1 < n / 2 then tNode0 n ⟨k.1 + 1, h⟩ else 1

private lemma sharpDelta_le_sharpRight_sub {n : ℕ} (hn : 2 ≤ n) (k : Fin (n / 2)) :
    sharpDelta n ≤ sharpRight n k - tNode0 n k := by
  unfold sharpRight
  split_ifs with h
  · exact sharpDelta_le_sub hn (Fin.mk_lt_mk.mpr (by omega))
  · have hlast : k = ⟨n / 2 - 1, by omega⟩ := by ext; dsimp; omega
    rw [hlast]; exact sharpDelta_le_last hn

private lemma sharpRight_le_one {n : ℕ} (hn : 2 ≤ n) (k : Fin (n / 2)) :
    sharpRight n k ≤ 1 := by
  unfold sharpRight
  split_ifs with h
  · exact le_of_lt (tNode0_mem_Ioo hn _).2
  · exact le_rfl

private lemma disj_of_adj {m : ℕ} (L R : Fin m → ℝ) (hLR : ∀ i, L i < R i)
    (hadj : ∀ (i : Fin m) (hi : i.1 + 1 < m), R i ≤ L ⟨i.1 + 1, hi⟩) :
    ∀ i j : Fin m, i < j → R i ≤ L j := by
  intro i j hij
  have hstep : ∀ d : ℕ, ∀ i : Fin m, ∀ h : i.1 + d + 1 < m, R i ≤ L ⟨i.1 + d + 1, h⟩ := by
    intro d
    induction d with
    | zero => intro i h; exact hadj i h
    | succ d ih =>
      intro i h
      have h1 := ih i (by omega)
      have h2 := hLR ⟨i.1 + d + 1, by omega⟩
      have h3 := hadj ⟨i.1 + d + 1, by omega⟩ (by dsimp; omega)
      have heq : (⟨i.1 + d + 1 + 1, by omega⟩ : Fin m) = ⟨i.1 + (d + 1) + 1, h⟩ := by
        ext; dsimp; omega
      rw [heq] at h3
      linarith
  have h1 := hstep (j.1 - i.1 - 1) i (by omega)
  have hj_eq : (⟨i.1 + (j.1 - i.1 - 1) + 1, by omega⟩ : Fin m) = j := by ext; dsimp; omega
  rwa [hj_eq] at h1

private lemma sharp_claimA_case1 {n : ℕ} (hn : 4 ≤ n) (k : Fin (n / 2)) (hk : 1 ≤ k.1)
    (hkm : k.1 + 1 < n / 2) {s α : ℝ} (hs_pos : 0 < s) (hs_le8 : s ≤ sharpDelta n / 8)
    (hα_def : α = 1 / ((tNode0 n k + sharpRight n k) / 2 - tNode0 n ⟨0, by omega⟩))
    (hnear_right : ∀ j : Fin (n / 2), 1 ≤ j.1 → sharpR n (sharpEps n) (tNode0 n j + s) < α)
    (hnear_left : ∀ j : Fin (n / 2), 2 ≤ j.1 → α < sharpR n (sharpEps n) (tNode0 n j - s))
    (hsum_eps_bound : ∀ u : ℝ, (∀ i : Fin (n / 2), sharpDelta n / 4 ≤ |u - tNode0 n i|) →
      |sharpEps n * ∑ i ∈ (Finset.univ : Finset (Fin (n / 2))).filter (fun i => i.1 ≠ 0),
        1 / (u - tNode0 n i)| < sharpDelta n / 16)
    (hxMinus_gt : α < sharpR n (sharpEps n) (tNode0 n k + sharpDelta n / 4))
    (hgap_sign : ∀ (a b : ℝ),
      (∀ i : Fin (n / 2), (tNode0 n i < a ∧ tNode0 n i < b) ∨ (a < tNode0 n i ∧ b < tNode0 n i)) →
      (α - sharpR n (sharpEps n) a) * (α - sharpR n (sharpEps n) b) < 0 →
      (C α * Dn n + sharpQ n (sharpEps n)).eval a * (C α * Dn n + sharpQ n (sharpEps n)).eval b < 0)
    (hsame_gap_sub : ∀ (j : Fin (n / 2)) (a b : ℝ), tNode0 n j < a → a < b → b ≤ sharpRight n j →
      (b = 1 ∨ b < sharpRight n j) →
      ∀ i : Fin (n / 2), (tNode0 n i < a ∧ tNode0 n i < b) ∨ (a < tNode0 n i ∧ b < tNode0 n i)) :
    ∃ L R : Fin (n / 2) → ℝ,
      (∀ i, -1 ≤ L i ∧ L i < R i ∧ R i ≤ 1) ∧
      (∀ i j : Fin (n / 2), i < j → R i ≤ L j) ∧
      (∀ i, (C α * Dn n + sharpQ n (sharpEps n)).eval (L i) *
            (C α * Dn n + sharpQ n (sharpEps n)).eval (R i) < 0) := by
  let m := n / 2
  have hn2 : 2 ≤ n := by omega
  have hm0 : 0 < n / 2 := by omega
  let δ := sharpDelta n
  let ε := sharpEps n
  have hδ_pos : 0 < δ := sharpDelta_pos hn2
  set t0 := tNode0 n ⟨0, hm0⟩
  set tNext := tNode0 n ⟨k.1 + 1, hkm⟩
  set c_k := (tNode0 n k + sharpRight n k) / 2
  have hsr_k : sharpRight n k = tNext := by unfold sharpRight; simp only [hkm, ↓reduceDIte]; rfl
  set xMinus := tNode0 n k + δ / 4
  set xPlus := tNext - δ / 4
  have hck_gt_t0 : 0 < c_k - t0 := by
    have h1 := sharpDelta_le_sharpRight_sub hn2 k
    have h2 := tNode0_strictMono hn2 (show (⟨0, hm0⟩ : Fin m) < k from Fin.mk_lt_mk.mpr (by omega))
    dsimp only [c_k, t0]; linarith
  have hxPlus_lt : sharpR n ε xPlus < α := by
    have hgap_k : δ ≤ tNext - tNode0 n k := by rw [← hsr_k]; exact sharpDelta_le_sharpRight_sub hn2 k
    have hx_gt_ck : δ / 4 ≤ xPlus - c_k := by dsimp only [c_k, xPlus]; rw [hsr_k]; linarith
    have hx_gt_t0 : 0 < xPlus - t0 := by
      have := sharpDelta_le_sub hn2 (show (⟨0, hm0⟩ : Fin m) < ⟨k.1 + 1, hkm⟩ from Fin.mk_lt_mk.mpr (by omega))
      dsimp only [xPlus, tNext, t0]; linarith
    have hx_lt2 : xPlus - t0 < 2 := by
      have h1 := (tNode0_mem_Ioo hn2 ⟨0, hm0⟩).1
      have h2 := (tNode0_mem_Ioo hn2 ⟨k.1 + 1, hkm⟩).2
      dsimp only [t0, xPlus, tNext]; linarith
    have hck_lt2 : c_k - t0 < 2 := by
      have h1 := (tNode0_mem_Ioo hn2 ⟨0, hm0⟩).1
      have h2 := (tNode0_mem_Ioo hn2 k).2
      have h3 := sharpRight_le_one hn2 k
      dsimp only [c_k, t0]; linarith
    have hdiff_gt : δ / 16 < α - 1 / (xPlus - t0) := by
      have heq : α - 1 / (xPlus - t0) = (xPlus - c_k) / ((xPlus - t0) * (c_k - t0)) := by
        rw [hα_def]; field_simp; ring
      rw [heq, div_lt_div_iff₀ (by norm_num) (mul_pos hx_gt_t0 hck_gt_t0)]
      have hprod_lt4 : (xPlus - t0) * (c_k - t0) < 4 := by nlinarith
      nlinarith
    have hdist : ∀ i : Fin m, δ / 4 ≤ |xPlus - tNode0 n i| := by
      intro i
      rcases lt_trichotomy i ⟨k.1 + 1, hkm⟩ with hlt | rfl | hgt
      · have := sharpDelta_le_sub hn2 hlt
        rw [abs_of_pos (by dsimp only [xPlus, tNext]; linarith)]; dsimp only [xPlus, tNext]; linarith
      · rw [abs_of_neg (by dsimp only [xPlus, tNext]; linarith)]; dsimp only [xPlus, tNext]; linarith
      · have := sharpDelta_le_sub hn2 hgt
        rw [abs_of_neg (by dsimp only [xPlus, tNext]; linarith)]; dsimp only [xPlus, tNext]; linarith
    have hsum_b := hsum_eps_bound xPlus hdist
    unfold sharpR; simp only [hm0, ↓reduceDIte]
    linarith [(abs_lt.mp hsum_b).1]
  let L : Fin m → ℝ := fun i =>
    if h1 : i.1 + 1 < k.1 then tNode0 n ⟨i.1 + 1, by omega⟩ + s
    else if h2 : i.1 + 1 = k.1 then tNode0 n k + s
    else if h3 : i.1 = k.1 then xMinus
    else if h4 : i.1 = k.1 + 1 then xPlus
    else tNode0 n ⟨i.1 - 1, by omega⟩ + s
  let R : Fin m → ℝ := fun i =>
    if h1 : i.1 + 1 < k.1 then tNode0 n ⟨i.1 + 2, by omega⟩ - s
    else if h2 : i.1 + 1 = k.1 then xMinus
    else if h3 : i.1 = k.1 then xPlus
    else if h4 : i.1 = k.1 + 1 then tNext - s
    else tNode0 n i - s
  have hLR : ∀ i : Fin m, -1 ≤ L i ∧ L i < R i ∧ R i ≤ 1 := by
    intro i
    dsimp only [L, R]
    split_ifs with h1 h2 h3 h4
    · have hg := sharpDelta_le_sub hn2 (show (⟨i.1 + 1, by omega⟩ : Fin m) < ⟨i.1 + 2, by omega⟩ from Fin.mk_lt_mk.mpr (by omega))
      have hlo := (tNode0_mem_Ioo hn2 ⟨i.1 + 1, by omega⟩).1
      have hhi := (tNode0_mem_Ioo hn2 ⟨i.1 + 2, by omega⟩).2
      exact ⟨by linarith, by linarith, by linarith⟩
    · have hlo := (tNode0_mem_Ioo hn2 k).1
      have hhi := (tNode0_mem_Ioo hn2 ⟨k.1 + 1, hkm⟩).2
      have hg := sharpDelta_le_sub hn2 (show k < ⟨k.1 + 1, hkm⟩ from Fin.mk_lt_mk.mpr (by omega))
      dsimp only [xMinus]; exact ⟨by linarith, by linarith, by linarith⟩
    · have hlo := (tNode0_mem_Ioo hn2 k).1
      have hhi := (tNode0_mem_Ioo hn2 ⟨k.1 + 1, hkm⟩).2
      have hg := sharpDelta_le_sub hn2 (show k < ⟨k.1 + 1, hkm⟩ from Fin.mk_lt_mk.mpr (by omega))
      dsimp only [xMinus, xPlus, tNext]; exact ⟨by linarith, by linarith, by linarith⟩
    · have hlo := (tNode0_mem_Ioo hn2 k).1
      have hhi := (tNode0_mem_Ioo hn2 ⟨k.1 + 1, hkm⟩).2
      have hg := sharpDelta_le_sub hn2 (show k < ⟨k.1 + 1, hkm⟩ from Fin.mk_lt_mk.mpr (by omega))
      dsimp only [xPlus, tNext]; exact ⟨by linarith, by linarith, by linarith⟩
    · have hg := sharpDelta_le_sub hn2 (show (⟨i.1 - 1, by omega⟩ : Fin m) < i from Fin.mk_lt_mk.mpr (by omega))
      have hlo := (tNode0_mem_Ioo hn2 ⟨i.1 - 1, by omega⟩).1
      have hhi := (tNode0_mem_Ioo hn2 i).2
      exact ⟨by linarith, by linarith, by linarith⟩
  have hadj : ∀ (i : Fin m) (hi : i.1 + 1 < m), R i ≤ L ⟨i.1 + 1, hi⟩ := by
    intro i hi
    dsimp only [L, R]
    by_cases h1 : i.1 + 1 < k.1
    · rw [dite_eq_left h1]
      by_cases h1' : i.1 + 1 + 1 < k.1
      · rw [dite_eq_left h1']
        have heq : (⟨i.1 + 2, by omega⟩ : Fin m) = ⟨i.1 + 1 + 1, by omega⟩ := Fin.ext rfl
        rw [heq]; linarith
      · rw [dite_eq_right h1', dite_eq_left (show i.1 + 1 + 1 = k.1 by omega)]
        have heq : (⟨i.1 + 2, by omega⟩ : Fin m) = k := Fin.ext (by dsimp; omega)
        rw [heq]; linarith
    · by_cases h2 : i.1 + 1 = k.1
      · rw [dite_eq_right h1, dite_eq_left h2, dite_eq_right (by omega), dite_eq_right (by omega),
          dite_eq_left (by omega)]
      · by_cases h3 : i.1 = k.1
        · rw [dite_eq_right h1, dite_eq_right h2, dite_eq_left h3, dite_eq_right (by omega),
            dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_left (by omega)]
        · by_cases h4 : i.1 = k.1 + 1
          · rw [dite_eq_right h1, dite_eq_right h2, dite_eq_right h3, dite_eq_left h4,
              dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega),
              dite_eq_right (by omega)]
            have heq : (⟨i.1 + 1 - 1, by omega⟩ : Fin m) = ⟨k.1 + 1, hkm⟩ := Fin.ext (by dsimp; omega)
            rw [heq]; dsimp only [tNext]; linarith
          · rw [dite_eq_right h1, dite_eq_right h2, dite_eq_right h3, dite_eq_right h4,
              dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega),
              dite_eq_right (by omega)]
            have heq : (⟨i.1 + 1 - 1, by omega⟩ : Fin m) = i := Fin.ext rfl
            rw [heq]; linarith
  refine ⟨L, R, hLR, disj_of_adj L R (fun i => (hLR i).2.1) hadj, fun i => ?_⟩
  dsimp only [L, R]
  split_ifs with h1 h2 h3 h4
  · apply hgap_sign
    · apply hsame_gap_sub ⟨i.1 + 1, by omega⟩
      · linarith
      · have := sharpDelta_le_sub hn2 (show (⟨i.1 + 1, by omega⟩ : Fin m) < ⟨i.1 + 2, by omega⟩ from Fin.mk_lt_mk.mpr (by omega))
        linarith
      · unfold sharpRight; rw [dite_eq_left (show i.1 + 1 + 1 < n / 2 by omega)]
        have heq : (⟨i.1 + 2, by omega⟩ : Fin m) = ⟨i.1 + 1 + 1, by omega⟩ := Fin.ext rfl
        rw [heq]; linarith
      · right; unfold sharpRight; rw [dite_eq_left (show i.1 + 1 + 1 < n / 2 by omega)]
        have heq : (⟨i.1 + 2, by omega⟩ : Fin m) = ⟨i.1 + 1 + 1, by omega⟩ := Fin.ext rfl
        rw [heq]; linarith
    · exact mul_neg_of_pos_of_neg (by linarith [hnear_right ⟨i.1 + 1, by omega⟩ (by dsimp; omega)])
        (by linarith [hnear_left ⟨i.1 + 2, by omega⟩ (by dsimp; omega)])
  · apply hgap_sign
    · apply hsame_gap_sub k
      · linarith
      · dsimp only [xMinus]; linarith
      · rw [hsr_k]; have := sharpDelta_le_sub hn2 (show k < ⟨k.1 + 1, hkm⟩ from Fin.mk_lt_mk.mpr (by omega))
        dsimp only [xMinus, tNext]; linarith
      · right; rw [hsr_k]; have := sharpDelta_le_sub hn2 (show k < ⟨k.1 + 1, hkm⟩ from Fin.mk_lt_mk.mpr (by omega))
        dsimp only [xMinus, tNext]; linarith
    · exact mul_neg_of_pos_of_neg (by linarith [hnear_right k hk]) (by linarith [hxMinus_gt])
  · apply hgap_sign
    · apply hsame_gap_sub k
      · dsimp only [xMinus]; linarith
      · have := sharpDelta_le_sub hn2 (show k < ⟨k.1 + 1, hkm⟩ from Fin.mk_lt_mk.mpr (by omega))
        dsimp only [xMinus, xPlus, tNext]; linarith
      · rw [hsr_k]; dsimp only [xPlus, tNext]; linarith
      · right; rw [hsr_k]; dsimp only [xPlus, tNext]; linarith
    · exact mul_neg_of_neg_of_pos (by linarith [hxMinus_gt]) (by linarith [hxPlus_lt])
  · apply hgap_sign
    · apply hsame_gap_sub k
      · have := sharpDelta_le_sub hn2 (show k < ⟨k.1 + 1, hkm⟩ from Fin.mk_lt_mk.mpr (by omega))
        dsimp only [xPlus, tNext]; linarith
      · dsimp only [xPlus]; linarith
      · rw [hsr_k]; linarith
      · right; rw [hsr_k]; linarith
    · exact mul_neg_of_pos_of_neg (by linarith [hxPlus_lt])
        (by linarith [hnear_left ⟨k.1 + 1, hkm⟩ (by dsimp; omega)])
  · apply hgap_sign
    · apply hsame_gap_sub ⟨i.1 - 1, by omega⟩
      · linarith
      · have := sharpDelta_le_sub hn2 (show (⟨i.1 - 1, by omega⟩ : Fin m) < i from Fin.mk_lt_mk.mpr (by omega))
        linarith
      · unfold sharpRight; rw [dite_eq_left (show i.1 - 1 + 1 < n / 2 by omega)]
        have heq : (⟨i.1 - 1 + 1, by omega⟩ : Fin m) = i := Fin.ext (by dsimp; omega)
        rw [heq]; linarith
      · right; unfold sharpRight; rw [dite_eq_left (show i.1 - 1 + 1 < n / 2 by omega)]
        have heq : (⟨i.1 - 1 + 1, by omega⟩ : Fin m) = i := Fin.ext (by dsimp; omega)
        rw [heq]; linarith
    · exact mul_neg_of_pos_of_neg (by linarith [hnear_right ⟨i.1 - 1, by omega⟩ (by dsimp; omega)])
        (by linarith [hnear_left i (by omega)])

private lemma sharp_claimA_case2 {n : ℕ} (hn : 4 ≤ n) (k : Fin (n / 2)) (hk : 1 ≤ k.1)
    (hkm : ¬ k.1 + 1 < n / 2) {s α : ℝ} (hs_pos : 0 < s) (hs_le8 : s ≤ sharpDelta n / 8)
    (hα_def : α = 1 / ((tNode0 n k + sharpRight n k) / 2 - tNode0 n ⟨0, by omega⟩))
    (hnear_right : ∀ j : Fin (n / 2), 1 ≤ j.1 → sharpR n (sharpEps n) (tNode0 n j + s) < α)
    (hnear_left : ∀ j : Fin (n / 2), 2 ≤ j.1 → α < sharpR n (sharpEps n) (tNode0 n j - s))
    (hxMinus_gt : α < sharpR n (sharpEps n) (tNode0 n k + sharpDelta n / 4))
    (hgap_sign : ∀ (a b : ℝ),
      (∀ i : Fin (n / 2), (tNode0 n i < a ∧ tNode0 n i < b) ∨ (a < tNode0 n i ∧ b < tNode0 n i)) →
      (α - sharpR n (sharpEps n) a) * (α - sharpR n (sharpEps n) b) < 0 →
      (C α * Dn n + sharpQ n (sharpEps n)).eval a * (C α * Dn n + sharpQ n (sharpEps n)).eval b < 0)
    (hsame_gap_sub : ∀ (j : Fin (n / 2)) (a b : ℝ), tNode0 n j < a → a < b → b ≤ sharpRight n j →
      (b = 1 ∨ b < sharpRight n j) →
      ∀ i : Fin (n / 2), (tNode0 n i < a ∧ tNode0 n i < b) ∨ (a < tNode0 n i ∧ b < tNode0 n i)) :
    ∃ L R : Fin (n / 2) → ℝ,
      (∀ i, -1 ≤ L i ∧ L i < R i ∧ R i ≤ 1) ∧
      (∀ i j : Fin (n / 2), i < j → R i ≤ L j) ∧
      (∀ i, (C α * Dn n + sharpQ n (sharpEps n)).eval (L i) *
            (C α * Dn n + sharpQ n (sharpEps n)).eval (R i) < 0) := by
  let m := n / 2
  have hn2 : 2 ≤ n := by omega
  have hm0 : 0 < n / 2 := by omega
  let δ := sharpDelta n
  let ε := sharpEps n
  have hδ_pos : 0 < δ := sharpDelta_pos hn2
  have hε_pos : 0 < ε := sharpEps_pos hn
  set t0 := tNode0 n ⟨0, hm0⟩
  set xMinus := tNode0 n k + δ / 4
  have hk_eq : k.1 = m - 1 := by omega
  have hsr_k : sharpRight n k = 1 := by unfold sharpRight; simp only [hkm, ↓reduceDIte]
  have hR1_lt : sharpR n ε 1 < α := by
    unfold sharpR; simp only [hm0, ↓reduceDIte]
    have h1_gt : 1 / (1 - t0) < α := by
      rw [hα_def, hsr_k]
      have htk_gt_t0 : t0 < tNode0 n k := tNode0_strictMono hn2 (Fin.mk_lt_mk.mpr (by omega))
      have htk_lt1 : tNode0 n k < 1 := (tNode0_mem_Ioo hn2 k).2
      exact one_div_lt_one_div_of_lt (by linarith) (by linarith)
    have hsum_pos : 0 < ∑ i ∈ (Finset.univ : Finset (Fin m)).filter (fun i => i.1 ≠ 0),
        1 / (1 - tNode0 n i) := by
      apply Finset.sum_pos
      · intro i _
        exact div_pos one_pos (by linarith [(tNode0_mem_Ioo hn2 i).2])
      · exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, by omega⟩⟩
    nlinarith
  let L : Fin m → ℝ := fun i =>
    if h1 : i.1 + 2 < m then tNode0 n ⟨i.1 + 1, by omega⟩ + s
    else if h2 : i.1 + 2 = m then tNode0 n k + s
    else xMinus
  let R : Fin m → ℝ := fun i =>
    if h1 : i.1 + 2 < m then tNode0 n ⟨i.1 + 2, by omega⟩ - s
    else if h2 : i.1 + 2 = m then xMinus
    else 1
  have hLR : ∀ i : Fin m, -1 ≤ L i ∧ L i < R i ∧ R i ≤ 1 := by
    intro i
    dsimp only [L, R]
    split_ifs with h1 h2
    · have hg := sharpDelta_le_sub hn2 (show (⟨i.1 + 1, by omega⟩ : Fin m) < ⟨i.1 + 2, by omega⟩ from Fin.mk_lt_mk.mpr (by omega))
      have hlo := (tNode0_mem_Ioo hn2 ⟨i.1 + 1, by omega⟩).1
      have hhi := (tNode0_mem_Ioo hn2 ⟨i.1 + 2, by omega⟩).2
      exact ⟨by linarith, by linarith, by linarith⟩
    · have hlo := (tNode0_mem_Ioo hn2 k).1
      have hg : δ ≤ 1 - tNode0 n k := by rw [← hsr_k]; exact sharpDelta_le_sharpRight_sub hn2 k
      dsimp only [xMinus]; exact ⟨by linarith, by linarith, by linarith⟩
    · have hlo := (tNode0_mem_Ioo hn2 k).1
      have hg : δ ≤ 1 - tNode0 n k := by rw [← hsr_k]; exact sharpDelta_le_sharpRight_sub hn2 k
      dsimp only [xMinus]; exact ⟨by linarith, by linarith, le_rfl⟩
  have hadj : ∀ (i : Fin m) (hi : i.1 + 1 < m), R i ≤ L ⟨i.1 + 1, hi⟩ := by
    intro i hi
    dsimp only [L, R]
    by_cases h1 : i.1 + 2 < m
    · rw [dite_eq_left h1]
      by_cases h1' : i.1 + 1 + 2 < m
      · rw [dite_eq_left h1']
        have heq : (⟨i.1 + 2, by omega⟩ : Fin m) = ⟨i.1 + 1 + 1, by omega⟩ := Fin.ext rfl
        rw [heq]; linarith
      · rw [dite_eq_right h1', dite_eq_left (show i.1 + 1 + 2 = m by omega)]
        have heq : (⟨i.1 + 2, by omega⟩ : Fin m) = k := Fin.ext (by dsimp; omega)
        rw [heq]; linarith
    · rw [dite_eq_right h1, dite_eq_left (show i.1 + 2 = m by omega),
        dite_eq_right (by omega), dite_eq_right (by omega)]
  refine ⟨L, R, hLR, disj_of_adj L R (fun i => (hLR i).2.1) hadj, fun i => ?_⟩
  dsimp only [L, R]
  split_ifs with h1 h2
  · apply hgap_sign
    · apply hsame_gap_sub ⟨i.1 + 1, by omega⟩
      · linarith
      · have := sharpDelta_le_sub hn2 (show (⟨i.1 + 1, by omega⟩ : Fin m) < ⟨i.1 + 2, by omega⟩ from Fin.mk_lt_mk.mpr (by omega))
        linarith
      · unfold sharpRight; rw [dite_eq_left (show i.1 + 1 + 1 < n / 2 by omega)]
        have heq : (⟨i.1 + 2, by omega⟩ : Fin m) = ⟨i.1 + 1 + 1, by omega⟩ := Fin.ext rfl
        rw [heq]; linarith
      · right; unfold sharpRight; rw [dite_eq_left (show i.1 + 1 + 1 < n / 2 by omega)]
        have heq : (⟨i.1 + 2, by omega⟩ : Fin m) = ⟨i.1 + 1 + 1, by omega⟩ := Fin.ext rfl
        rw [heq]; linarith
    · exact mul_neg_of_pos_of_neg (by linarith [hnear_right ⟨i.1 + 1, by omega⟩ (by dsimp; omega)])
        (by linarith [hnear_left ⟨i.1 + 2, by omega⟩ (by dsimp; omega)])
  · apply hgap_sign
    · apply hsame_gap_sub k
      · linarith
      · dsimp only [xMinus]; linarith
      · rw [hsr_k]; have : δ ≤ 1 - tNode0 n k := by rw [← hsr_k]; exact sharpDelta_le_sharpRight_sub hn2 k
        dsimp only [xMinus]; linarith
      · right; rw [hsr_k]; have : δ ≤ 1 - tNode0 n k := by rw [← hsr_k]; exact sharpDelta_le_sharpRight_sub hn2 k
        dsimp only [xMinus]; linarith
    · exact mul_neg_of_pos_of_neg (by linarith [hnear_right k hk]) (by linarith [hxMinus_gt])
  · apply hgap_sign
    · apply hsame_gap_sub k
      · dsimp only [xMinus]; linarith
      · have : δ ≤ 1 - tNode0 n k := by rw [← hsr_k]; exact sharpDelta_le_sharpRight_sub hn2 k
        dsimp only [xMinus]; linarith
      · rw [hsr_k]
      · left; rfl
    · exact mul_neg_of_neg_of_pos (by linarith [hxMinus_gt]) (by linarith [hR1_lt])

/-- Claim A: for every `k` with `1 ≤ k < m`, `α_k^{in} = 1 / (c_k - t_0)` admits `m`
pairwise-disjoint sign-change intervals inside `[-1, 1]` for `C α * Dn n + sharpQ n (sharpEps n)`. -/
private lemma sharp_claimA {n : ℕ} (hn : 4 ≤ n) (k : Fin (n / 2)) (hk : 1 ≤ k.1) :
    let m := n / 2
    let c_k := (tNode0 n k + sharpRight n k) / 2
    let α := 1 / (c_k - tNode0 n ⟨0, by omega⟩)
    ∃ L R : Fin m → ℝ,
      (∀ i, -1 ≤ L i ∧ L i < R i ∧ R i ≤ 1) ∧
      (∀ i j : Fin m, i < j → R i ≤ L j) ∧
      (∀ i, (C α * Dn n + sharpQ n (sharpEps n)).eval (L i) *
            (C α * Dn n + sharpQ n (sharpEps n)).eval (R i) < 0) := by
  let m := n / 2
  have hn2 : 2 ≤ n := by omega
  have hm : 2 ≤ m := by omega
  have hm0 : 0 < n / 2 := by omega
  let δ := sharpDelta n
  let ε := sharpEps n
  have hδ_pos : 0 < δ := sharpDelta_pos hn2
  have hδ_lt1 : δ < 1 := sharpDelta_lt_one hn
  have hε_pos : 0 < ε := sharpEps_pos hn
  set t0 := tNode0 n ⟨0, hm0⟩
  set c_k := (tNode0 n k + sharpRight n k) / 2
  have hck_gt_tk : tNode0 n k < c_k := by
    dsimp only [c_k]; linarith [sharpDelta_le_sharpRight_sub hn2 k]
  have htk_gt_t0 : t0 < tNode0 n k := tNode0_strictMono hn2 (Fin.mk_lt_mk.mpr (by omega))
  have hck_gt_t0 : t0 < c_k := lt_trans htk_gt_t0 hck_gt_tk
  have hck_le1 : c_k < 1 := by
    dsimp only [c_k]
    have h1 := (tNode0_mem_Ioo hn2 k).2
    have h2 := sharpRight_le_one hn2 k
    linarith
  set α := 1 / (c_k - t0)
  have hα_pos : 0 < α := div_pos one_pos (by linarith)
  set M_pole : ℝ := 1 / δ + 2 * (m : ℝ) * ε / δ + α + 1
  have hM_pos : 0 < M_pole := by positivity
  set s : ℝ := min (δ / 8) (ε / (2 * M_pole))
  have hs_pos : 0 < s := lt_min (by linarith) (div_pos hε_pos (by positivity))
  have hs_le8 : s ≤ δ / 8 := min_le_left _ _
  have hs_le_eps : s ≤ ε / (2 * M_pole) := min_le_right _ _
  have heps_div_s : M_pole < ε / s := by
    rw [lt_div_iff₀ hs_pos]
    have h1 : s * (2 * M_pole) ≤ ε := (le_div_iff₀ (by positivity)).mp hs_le_eps
    nlinarith
  have hnear_right : ∀ j : Fin m, 1 ≤ j.1 → sharpR n ε (tNode0 n j + s) < α := by
    intro j hj
    set u := tNode0 n j + s
    have hu_gt_t0 : δ ≤ u - t0 := by
      have h1 := sharpDelta_le_sub hn2 (show (⟨0, hm0⟩ : Fin m) < j from Fin.mk_lt_mk.mpr (by omega))
      dsimp only [u, t0]; linarith
    have hterm0 : 1 / (u - t0) ≤ 1 / δ := one_div_le_one_div_of_le hδ_pos hu_gt_t0
    have hsum_lb : 1 / s - 2 * (m : ℝ) / δ ≤
        ∑ i ∈ (Finset.univ : Finset (Fin m)).filter (fun i => i.1 ≠ 0), 1 / (u - tNode0 n i) := by
      have hj_mem : j ∈ (Finset.univ : Finset (Fin m)).filter (fun i => i.1 ≠ 0) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ j, by omega⟩
      rw [← Finset.add_sum_erase _ _ hj_mem]
      have hself : 1 / (u - tNode0 n j) = 1 / s := by dsimp only [u]; ring_nf
      rw [hself]
      have hrest : -(2 * (m : ℝ) / δ) ≤
          ∑ i ∈ ((Finset.univ : Finset (Fin m)).filter (fun i => i.1 ≠ 0)).erase j, 1 / (u - tNode0 n i) := by
        have hterm_ge : ∀ i ∈ ((Finset.univ : Finset (Fin m)).filter (fun i => i.1 ≠ 0)).erase j,
            -(2 / δ) ≤ 1 / (u - tNode0 n i) := by
          intro i hi
          have hij : i ≠ j := (Finset.mem_erase.mp hi).1
          rcases lt_or_gt_of_ne hij with hlt | hgt
          · have hpos : 0 < u - tNode0 n i := by
              have := tNode0_strictMono hn2 hlt; dsimp only [u]; linarith
            have : 0 < 1 / (u - tNode0 n i) := div_pos one_pos hpos
            have : 0 < 2 / δ := by positivity
            linarith
          · have hdist : δ / 2 ≤ tNode0 n i - u := by
              have := sharpDelta_le_sub hn2 hgt; dsimp only [u]; linarith
            have h1 : 1 / (tNode0 n i - u) ≤ 2 / δ := by
              have h2 := one_div_le_one_div_of_le (by linarith : 0 < δ / 2) hdist
              have : 1 / (δ / 2) = 2 / δ := by field_simp
              linarith
            have hneg : 1 / (u - tNode0 n i) = -(1 / (tNode0 n i - u)) := by
              have : u - tNode0 n i = -(tNode0 n i - u) := by ring
              rw [this, div_neg]
            linarith
        have hle1 := Finset.sum_le_sum hterm_ge
        rw [Finset.sum_const, nsmul_eq_mul] at hle1
        have hcard_le : ((((Finset.univ : Finset (Fin m)).filter (fun i => i.1 ≠ 0)).erase j).card : ℝ) ≤ m := by
          exact_mod_cast (le_trans (Finset.card_le_univ _) (by simp [Fintype.card_fin]))
        have : -(2 * (m : ℝ) / δ) ≤
            ((((Finset.univ : Finset (Fin m)).filter (fun i => i.1 ≠ 0)).erase j).card : ℝ) * -(2 / δ) := by
          have : 0 ≤ 2 / δ := by positivity
          have hmul_eq : 2 * (m : ℝ) / δ = (m : ℝ) * (2 / δ) := by ring
          nlinarith
        linarith
      linarith
    unfold sharpR
    simp only [hm0, ↓reduceDIte]
    have hmul := mul_le_mul_of_nonneg_left hsum_lb (le_of_lt hε_pos)
    have hrew1 : ε * (1 / s - 2 * (m : ℝ) / δ) = ε / s - 2 * (m : ℝ) * ε / δ := by ring
    rw [hrew1] at hmul
    dsimp only [M_pole] at heps_div_s
    linarith
  have hnear_left : ∀ j : Fin m, 2 ≤ j.1 → α < sharpR n ε (tNode0 n j - s) := by
    intro j hj
    set u := tNode0 n j - s
    have hu_gt_t0 : 0 < u - t0 := by
      have h1 := sharpDelta_le_sub hn2 (show (⟨0, hm0⟩ : Fin m) < j from Fin.mk_lt_mk.mpr (by omega))
      dsimp only [u, t0]; linarith
    have hterm0 : 0 < 1 / (u - t0) := div_pos one_pos hu_gt_t0
    have hsum_ub : ∑ i ∈ (Finset.univ : Finset (Fin m)).filter (fun i => i.1 ≠ 0), 1 / (u - tNode0 n i) ≤
        -(1 / s) + 2 * (m : ℝ) / δ := by
      have hj_mem : j ∈ (Finset.univ : Finset (Fin m)).filter (fun i => i.1 ≠ 0) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ j, by omega⟩
      rw [← Finset.add_sum_erase _ _ hj_mem]
      have hself : 1 / (u - tNode0 n j) = -(1 / s) := by
        dsimp only [u]; rw [show tNode0 n j - s - tNode0 n j = -s by ring, div_neg]
      rw [hself]
      have hrest : ∑ i ∈ ((Finset.univ : Finset (Fin m)).filter (fun i => i.1 ≠ 0)).erase j, 1 / (u - tNode0 n i) ≤
          2 * (m : ℝ) / δ := by
        have hterm_le : ∀ i ∈ ((Finset.univ : Finset (Fin m)).filter (fun i => i.1 ≠ 0)).erase j,
            1 / (u - tNode0 n i) ≤ 2 / δ := by
          intro i hi
          have hij : i ≠ j := (Finset.mem_erase.mp hi).1
          rcases lt_or_gt_of_ne hij with hlt | hgt
          · have hdist : δ / 2 ≤ u - tNode0 n i := by
              have := sharpDelta_le_sub hn2 hlt; dsimp only [u]; linarith
            have h2 := one_div_le_one_div_of_le (by linarith : 0 < δ / 2) hdist
            have : 1 / (δ / 2) = 2 / δ := by field_simp
            linarith
          · have hneg : u - tNode0 n i < 0 := by
              have := tNode0_strictMono hn2 hgt; dsimp only [u]; linarith
            have : 1 / (u - tNode0 n i) < 0 := div_neg_of_pos_of_neg one_pos hneg
            have : 0 < 2 / δ := by positivity
            linarith
        have hle1 := Finset.sum_le_sum hterm_le
        rw [Finset.sum_const, nsmul_eq_mul] at hle1
        have hcard_le : ((((Finset.univ : Finset (Fin m)).filter (fun i => i.1 ≠ 0)).erase j).card : ℝ) ≤ m := by
          exact_mod_cast (le_trans (Finset.card_le_univ _) (by simp [Fintype.card_fin]))
        have : ((((Finset.univ : Finset (Fin m)).filter (fun i => i.1 ≠ 0)).erase j).card : ℝ) * (2 / δ) ≤
            2 * (m : ℝ) / δ := by
          have : 0 ≤ 2 / δ := by positivity
          have hmul_eq : 2 * (m : ℝ) / δ = (m : ℝ) * (2 / δ) := by ring
          nlinarith
        linarith
      linarith
    unfold sharpR
    simp only [hm0, ↓reduceDIte]
    have hmul := mul_le_mul_of_nonneg_left hsum_ub (le_of_lt hε_pos)
    have hrew1 : ε * (-(1 / s) + 2 * (m : ℝ) / δ) = -(ε / s) + 2 * (m : ℝ) * ε / δ := by ring
    rw [hrew1] at hmul
    dsimp only [M_pole] at heps_div_s
    have h1d_pos : 0 < 1 / δ := by positivity
    linarith
  have hsum_eps_bound : ∀ u : ℝ, (∀ i : Fin m, δ / 4 ≤ |u - tNode0 n i|) →
      |ε * ∑ i ∈ (Finset.univ : Finset (Fin m)).filter (fun i => i.1 ≠ 0), 1 / (u - tNode0 n i)| < δ / 16 := by
    intro u hu
    rw [abs_mul, abs_of_pos hε_pos]
    have hsum_abs : |∑ i ∈ (Finset.univ : Finset (Fin m)).filter (fun i => i.1 ≠ 0), 1 / (u - tNode0 n i)| ≤
        (m : ℝ) * (4 / δ) := by
      calc |∑ i ∈ (Finset.univ : Finset (Fin m)).filter (fun i => i.1 ≠ 0), 1 / (u - tNode0 n i)|
          ≤ ∑ i ∈ (Finset.univ : Finset (Fin m)).filter (fun i => i.1 ≠ 0), |1 / (u - tNode0 n i)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i ∈ (Finset.univ : Finset (Fin m)).filter (fun i => i.1 ≠ 0), (4 / δ) := by
            apply Finset.sum_le_sum
            intro i _
            rw [abs_div, abs_one]
            have h1 := one_div_le_one_div_of_le (by linarith : 0 < δ / 4) (hu i)
            have : 1 / (δ / 4) = 4 / δ := by field_simp
            linarith
        _ ≤ (m : ℝ) * (4 / δ) := by
            rw [Finset.sum_const, nsmul_eq_mul]
            have hcard : (((Finset.univ : Finset (Fin m)).filter (fun i => i.1 ≠ 0)).card : ℝ) ≤ m := by
              exact_mod_cast (le_trans (Finset.card_le_univ _) (by simp [Fintype.card_fin]))
            exact mul_le_mul_of_nonneg_right hcard (by positivity)
    have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm0
    have hm_ge2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
    have hprod_lt : ε * ((m : ℝ) * (4 / δ)) < δ / 16 := by
      dsimp only [ε, sharpEps]
      have hrew : δ ^ 4 / (300 * (m : ℝ) ^ 2) * ((m : ℝ) * (4 / δ)) = 4 * δ ^ 3 / (300 * (m : ℝ)) := by
        field_simp
      rw [hrew, div_lt_div_iff₀ (by positivity) (by norm_num)]
      have hδ2 : δ ^ 2 < 1 := by nlinarith
      nlinarith
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hsum_abs (le_of_lt hε_pos)) hprod_lt
  set xMinus := tNode0 n k + δ / 4
  have hxMinus_gt : α < sharpR n ε xMinus := by
    have hgap_k := sharpDelta_le_sharpRight_sub hn2 k
    have hx_lt_ck : δ / 4 ≤ c_k - xMinus := by dsimp only [c_k, xMinus]; linarith
    have hx_gt_t0 : 0 < xMinus - t0 := by dsimp only [xMinus]; linarith
    have hx_lt2 : xMinus - t0 < 2 := by
      have h1 := (tNode0_mem_Ioo hn2 ⟨0, hm0⟩).1
      have h2 := sharpRight_le_one hn2 k
      dsimp only [t0, xMinus]; linarith
    have hck_lt2 : c_k - t0 < 2 := by
      have h1 := (tNode0_mem_Ioo hn2 ⟨0, hm0⟩).1
      dsimp only [t0]; linarith
    have hdiff_gt : δ / 16 < 1 / (xMinus - t0) - α := by
      have heq : 1 / (xMinus - t0) - α = (c_k - xMinus) / ((xMinus - t0) * (c_k - t0)) := by
        dsimp only [α]; field_simp; ring
      rw [heq, div_lt_div_iff₀ (by norm_num) (mul_pos hx_gt_t0 (by linarith))]
      have hprod_lt4 : (xMinus - t0) * (c_k - t0) < 4 := by nlinarith
      nlinarith
    have hdist : ∀ i : Fin m, δ / 4 ≤ |xMinus - tNode0 n i| := by
      intro i
      rcases lt_trichotomy i k with hlt | rfl | hgt
      · have := sharpDelta_le_sub hn2 hlt
        rw [abs_of_pos (by dsimp only [xMinus]; linarith)]; dsimp only [xMinus]; linarith
      · rw [abs_of_pos (by dsimp only [xMinus]; linarith)]; dsimp only [xMinus]; linarith
      · have := sharpDelta_le_sub hn2 hgt
        rw [abs_of_neg (by dsimp only [xMinus]; linarith)]; dsimp only [xMinus]; linarith
    have hsum_b := hsum_eps_bound xMinus hdist
    unfold sharpR; simp only [hm0, ↓reduceDIte]
    linarith [(abs_lt.mp hsum_b).2]
  have hgap_sign : ∀ (a b : ℝ),
      (∀ i : Fin m, (tNode0 n i < a ∧ tNode0 n i < b) ∨ (a < tNode0 n i ∧ b < tNode0 n i)) →
      (α - sharpR n ε a) * (α - sharpR n ε b) < 0 →
      (C α * Dn n + sharpQ n ε).eval a * (C α * Dn n + sharpQ n ε).eval b < 0 := by
    intro a b hord hsgn
    have ha_ne : ∀ i : Fin m, a ≠ tNode0 n i := fun i => by rcases hord i with ⟨h, _⟩ | ⟨h, _⟩ <;> linarith
    have hb_ne : ∀ i : Fin m, b ≠ tNode0 n i := fun i => by rcases hord i with ⟨_, h⟩ | ⟨_, h⟩ <;> linarith
    rw [eval_pencil_sharpQ_eq hn ε α a ha_ne, eval_pencil_sharpQ_eq hn ε α b hb_ne]
    have hrew : (Dn n).eval a * (α - sharpR n ε a) * ((Dn n).eval b * (α - sharpR n ε b)) =
        ((Dn n).eval a * (Dn n).eval b) * ((α - sharpR n ε a) * (α - sharpR n ε b)) := by ring
    rw [hrew]
    exact mul_neg_of_pos_of_neg (Dn_eval_mul_pos_of_same_gap hn2 hord) hsgn
  have hsame_gap_sub : ∀ (j : Fin m) (a b : ℝ), tNode0 n j < a → a < b → b ≤ sharpRight n j →
      (b = 1 ∨ b < sharpRight n j) →
      ∀ i : Fin m, (tNode0 n i < a ∧ tNode0 n i < b) ∨ (a < tNode0 n i ∧ b < tNode0 n i) := by
    intro j a b ha hab hb hb_or i
    rcases le_or_gt i j with hle | hgt
    · left
      have ht : tNode0 n i ≤ tNode0 n j := (tNode0_strictMono hn2).monotone hle
      exact ⟨by linarith, by linarith⟩
    · right
      have hj1 : j.1 + 1 < n / 2 := by omega
      have hsr : sharpRight n j = tNode0 n ⟨j.1 + 1, hj1⟩ := by
        unfold sharpRight; rw [dite_eq_left hj1]
      have hsr_lt1 : sharpRight n j < 1 := by rw [hsr]; exact (tNode0_mem_Ioo hn2 _).2
      have hb_lt : b < sharpRight n j := by
        rcases hb_or with rfl | hlt
        · linarith
        · exact hlt
      have hle : sharpRight n j ≤ tNode0 n i := by
        rw [hsr]; exact (tNode0_strictMono hn2).monotone (Fin.mk_le_mk.mpr (by omega))
      exact ⟨by linarith, by linarith⟩
  by_cases hkm : k.1 + 1 < m
  · exact sharp_claimA_case1 hn k hk hkm hs_pos hs_le8 rfl
      hnear_right hnear_left hsum_eps_bound hxMinus_gt hgap_sign hsame_gap_sub
  · exact sharp_claimA_case2 hn k hk hkm hs_pos hs_le8 rfl
      hnear_right hnear_left hxMinus_gt hgap_sign hsame_gap_sub

private lemma amgm_quarter_eps {x ε : ℝ} (hx : 0 < x) (hε : 0 < ε) :
    Real.sqrt ε ≤ x / 4 + ε / x := by
  have hsq0 : 0 ≤ (Real.sqrt (x / 4) - Real.sqrt (ε / x)) ^ 2 := sq_nonneg _
  have h1 : Real.sqrt (x / 4) ^ 2 = x / 4 := Real.sq_sqrt (by positivity)
  have h2 : Real.sqrt (ε / x) ^ 2 = ε / x := Real.sq_sqrt (by positivity)
  have hmul_sq : Real.sqrt (x / 4) * Real.sqrt (ε / x) = Real.sqrt ε / 2 := by
    rw [← Real.sqrt_mul (by positivity)]
    have hcancel : x / 4 * (ε / x) = ε / 4 := by
      have hne := ne_of_gt hx; field_simp
    rw [hcancel, Real.sqrt_div (le_of_lt hε), show (4 : ℝ) = 2 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
  nlinarith

private lemma sharp_claimB_locate_left {n : ℕ} (hn : 4 ≤ n) (k r : Fin (n / 2))
    (hrk : r.1 < k.1) (hr_lt_m1 : r.1 + 1 < n / 2) {u : ℝ}
    (ht0_lt_u : tNode0 n ⟨0, by omega⟩ < u) (_hr_lt_u : tNode0 n r < u)
    (hu_lt_r1 : u < tNode0 n ⟨r.1 + 1, hr_lt_m1⟩)
    (hprod4 : (u - tNode0 n ⟨0, by omega⟩) * (tNode0 n k - tNode0 n ⟨0, by omega⟩) < 4)
    (hm_eps_div_ρ : ((n / 2 : ℕ) : ℝ) * sharpEps n / ((sharpDelta n / 2) * Real.sqrt (sharpEps n)) < sharpDelta n / 8)
    (h2m_eps_div_δ : 2 * ((n / 2 : ℕ) : ℝ) * sharpEps n / sharpDelta n < Real.sqrt (sharpEps n))
    (hR_eq : sharpR n (sharpEps n) u = 1 / (tNode0 n k - tNode0 n ⟨0, by omega⟩)) :
    u ≤ tNode0 n r + (sharpDelta n / 2) * Real.sqrt (sharpEps n) := by
  let m := n / 2
  have hn2 : 2 ≤ n := by omega
  have hm0 : 0 < n / 2 := by omega
  let δ := sharpDelta n
  let ε := sharpEps n
  let ρ := (δ / 2) * Real.sqrt ε
  have hδ_pos : 0 < δ := sharpDelta_pos hn2
  have hε_pos : 0 < ε := sharpEps_pos hn
  have hρ_pos : 0 < ρ := mul_pos (by linarith) (Real.sqrt_pos.mpr hε_pos)
  set t0 := tNode0 n ⟨0, hm0⟩
  set α := 1 / (tNode0 n k - t0)
  have htk_gt_t0 : 0 < tNode0 n k - t0 :=
    sub_pos.mpr (tNode0_strictMono hn2 (Fin.mk_lt_mk.mpr (by omega)))
  by_contra hgt_strip; push Not at hgt_strip
  have hneg_bound : ∀ D : ℝ, 0 < D → D ≤ u - tNode0 n r →
      ∑ i ∈ (Finset.univ : Finset (Fin m)).filter (fun i => i.1 ≠ 0 ∧ i.1 ≤ r.1), 1 / (u - tNode0 n i) ≤
        (m : ℝ) / D := by
    intro D hD hDle
    calc ∑ i ∈ (Finset.univ : Finset (Fin m)).filter (fun i => i.1 ≠ 0 ∧ i.1 ≤ r.1), 1 / (u - tNode0 n i)
        ≤ ∑ _i ∈ (Finset.univ : Finset (Fin m)).filter (fun i => i.1 ≠ 0 ∧ i.1 ≤ r.1), (1 / D) := by
          apply Finset.sum_le_sum; intro i hi
          have hir : i.1 ≤ r.1 := (Finset.mem_filter.mp hi).2.2
          have hle : tNode0 n i ≤ tNode0 n r := (tNode0_strictMono hn2).monotone (Fin.mk_le_mk.mpr hir)
          exact one_div_le_one_div_of_le hD (by linarith)
      _ ≤ (m : ℝ) / D := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]
          have hc : (((Finset.univ : Finset (Fin m)).filter (fun i => i.1 ≠ 0 ∧ i.1 ≤ r.1)).card : ℝ) ≤ m := by
            exact_mod_cast (le_trans (Finset.card_le_univ _) (by simp [Fintype.card_fin]))
          exact div_le_div_of_nonneg_right hc (le_of_lt hD)
  have hsplit_sum : ∑ i ∈ (Finset.univ : Finset (Fin m)).filter (fun i => i.1 ≠ 0), 1 / (u - tNode0 n i) =
      (∑ i ∈ (Finset.univ : Finset (Fin m)).filter (fun i => i.1 ≠ 0 ∧ i.1 ≤ r.1), 1 / (u - tNode0 n i)) +
      (∑ i ∈ (Finset.univ : Finset (Fin m)).filter (fun i => i.1 ≠ 0 ∧ ¬ i.1 ≤ r.1), 1 / (u - tNode0 n i)) := by
    rw [← Finset.sum_filter_add_sum_filter_not _ (fun i : Fin m => i.1 ≤ r.1)]
    simp only [Finset.filter_filter]
  have hgt_r_neg : ∀ i ∈ (Finset.univ : Finset (Fin m)).filter (fun i => i.1 ≠ 0 ∧ ¬ i.1 ≤ r.1),
      1 / (u - tNode0 n i) ≤ 0 := by
    intro i hi
    have hgt : r.1 + 1 ≤ i.1 := by have := (Finset.mem_filter.mp hi).2.2; omega
    have hle : tNode0 n ⟨r.1 + 1, hr_lt_m1⟩ ≤ tNode0 n i :=
      (tNode0_strictMono hn2).monotone (Fin.mk_le_mk.mpr hgt)
    exact le_of_lt (div_neg_of_pos_of_neg one_pos (by linarith))
  have hdiff_eq : 1 / (u - t0) - α = (tNode0 n k - u) / ((u - t0) * (tNode0 n k - t0)) := by
    dsimp only [α]; field_simp; ring
  by_cases hgap_half : δ / 2 ≤ tNode0 n k - u
  · have hdiff_ge : δ / 8 < 1 / (u - t0) - α := by
      rw [hdiff_eq, div_lt_div_iff₀ (by norm_num) (mul_pos (by linarith) htk_gt_t0)]
      nlinarith
    have hneg_le := hneg_bound ρ hρ_pos (le_of_lt (by dsimp only [ρ, δ, ε]; linarith))
    have hpos_le0 : ∑ i ∈ (Finset.univ : Finset (Fin m)).filter (fun i => i.1 ≠ 0 ∧ ¬ i.1 ≤ r.1),
        1 / (u - tNode0 n i) ≤ 0 := Finset.sum_nonpos hgt_r_neg
    unfold sharpR at hR_eq; simp only [hm0, ↓reduceDIte] at hR_eq
    rw [hsplit_sum] at hR_eq
    have hmul : ε * ((m : ℝ) / ρ) = (m : ℝ) * ε / ρ := by ring
    nlinarith
  · push Not at hgap_half
    have hrk1 : r.1 + 1 = k.1 := by
      by_contra hne
      have hlt2 : (⟨r.1 + 1, hr_lt_m1⟩ : Fin m) < k := Fin.mk_lt_mk.mpr (by omega)
      have := sharpDelta_le_sub hn2 hlt2
      linarith
    have htk_gt_u : 0 < tNode0 n k - u := by
      have heq : (⟨r.1 + 1, hr_lt_m1⟩ : Fin m) = k := by ext; exact hrk1
      rw [← heq]; linarith
    have hu_sub_tr : δ / 2 ≤ u - tNode0 n r := by
      have := sharpDelta_le_sub hn2 (show r < k from Fin.mk_lt_mk.mpr hrk)
      linarith
    have hneg_le := hneg_bound (δ / 2) (by linarith) hu_sub_tr
    have hk_mem : k ∈ (Finset.univ : Finset (Fin m)).filter (fun i => i.1 ≠ 0 ∧ ¬ i.1 ≤ r.1) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ k, ⟨by omega, by omega⟩⟩
    have hpos_le : ∑ i ∈ (Finset.univ : Finset (Fin m)).filter (fun i => i.1 ≠ 0 ∧ ¬ i.1 ≤ r.1),
        1 / (u - tNode0 n i) ≤ -(1 / (tNode0 n k - u)) := by
      rw [← Finset.add_sum_erase _ _ hk_mem]
      have hrest : ∑ i ∈ ((Finset.univ : Finset (Fin m)).filter (fun i => i.1 ≠ 0 ∧ ¬ i.1 ≤ r.1)).erase k,
          1 / (u - tNode0 n i) ≤ 0 :=
        Finset.sum_nonpos fun i hi => hgt_r_neg i (Finset.mem_of_mem_erase hi)
      have hk_val : 1 / (u - tNode0 n k) = -(1 / (tNode0 n k - u)) := by
        rw [show u - tNode0 n k = -(tNode0 n k - u) by ring, div_neg]
      linarith
    have hamgm := amgm_quarter_eps htk_gt_u hε_pos
    have hdiff_gt_div4 : (tNode0 n k - u) / 4 < 1 / (u - t0) - α := by
      rw [hdiff_eq, div_lt_div_iff₀ (by norm_num) (mul_pos (by linarith) htk_gt_t0)]
      nlinarith
    have hmul_neg : ε * ((m : ℝ) / (δ / 2)) = 2 * (m : ℝ) * ε / δ := by field_simp
    unfold sharpR at hR_eq; simp only [hm0, ↓reduceDIte] at hR_eq
    rw [hsplit_sum] at hR_eq
    have hε_pos_term : ε * (1 / (tNode0 n k - u)) = ε / (tNode0 n k - u) := by ring
    nlinarith

private lemma sharp_claimB_locate_right {n : ℕ} (hn : 4 ≤ n) (k r : Fin (n / 2)) (hk : 1 ≤ k.1)
    (hkr : ¬ r.1 < k.1) (hr_lt_m1 : r.1 + 1 < n / 2) {u : ℝ}
    (ht0_lt_u : tNode0 n ⟨0, by omega⟩ < u) (hr_lt_u : tNode0 n r < u)
    (_hu_lt_r1 : u < tNode0 n ⟨r.1 + 1, hr_lt_m1⟩)
    (hprod4 : (u - tNode0 n ⟨0, by omega⟩) * (tNode0 n k - tNode0 n ⟨0, by omega⟩) < 4)
    (hm_eps_div_ρ : ((n / 2 : ℕ) : ℝ) * sharpEps n / ((sharpDelta n / 2) * Real.sqrt (sharpEps n)) < sharpDelta n / 8)
    (h2m_eps_div_δ : 2 * ((n / 2 : ℕ) : ℝ) * sharpEps n / sharpDelta n < Real.sqrt (sharpEps n))
    (hR_eq : sharpR n (sharpEps n) u = 1 / (tNode0 n k - tNode0 n ⟨0, by omega⟩)) :
    tNode0 n ⟨r.1 + 1, hr_lt_m1⟩ - (sharpDelta n / 2) * Real.sqrt (sharpEps n) ≤ u := by
  let m := n / 2
  have hn2 : 2 ≤ n := by omega
  have hm0 : 0 < n / 2 := by omega
  let δ := sharpDelta n
  let ε := sharpEps n
  let ρ := (δ / 2) * Real.sqrt ε
  have hδ_pos : 0 < δ := sharpDelta_pos hn2
  have hε_pos : 0 < ε := sharpEps_pos hn
  have hρ_pos : 0 < ρ := mul_pos (by linarith) (Real.sqrt_pos.mpr hε_pos)
  set t0 := tNode0 n ⟨0, hm0⟩
  set α := 1 / (tNode0 n k - t0)
  have htk_gt_t0 : 0 < tNode0 n k - t0 :=
    sub_pos.mpr (tNode0_strictMono hn2 (Fin.mk_lt_mk.mpr (by omega)))
  by_contra hlt_strip; push Not at hlt_strip
  have hpos_bound : ∀ D : ℝ, 0 < D → D ≤ tNode0 n ⟨r.1 + 1, hr_lt_m1⟩ - u →
      ∑ i ∈ (Finset.univ : Finset (Fin m)).filter (fun i => i.1 ≠ 0 ∧ ¬ i.1 ≤ r.1), 1 / (tNode0 n i - u) ≤
        (m : ℝ) / D := by
    intro D hD hDle
    calc ∑ i ∈ (Finset.univ : Finset (Fin m)).filter (fun i => i.1 ≠ 0 ∧ ¬ i.1 ≤ r.1), 1 / (tNode0 n i - u)
        ≤ ∑ _i ∈ (Finset.univ : Finset (Fin m)).filter (fun i => i.1 ≠ 0 ∧ ¬ i.1 ≤ r.1), (1 / D) := by
          apply Finset.sum_le_sum; intro i hi
          have hir : r.1 + 1 ≤ i.1 := by have := (Finset.mem_filter.mp hi).2.2; omega
          have hle : tNode0 n ⟨r.1 + 1, hr_lt_m1⟩ ≤ tNode0 n i :=
            (tNode0_strictMono hn2).monotone (Fin.mk_le_mk.mpr hir)
          exact one_div_le_one_div_of_le hD (by linarith)
      _ ≤ (m : ℝ) / D := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]
          have hc : (((Finset.univ : Finset (Fin m)).filter (fun i => i.1 ≠ 0 ∧ ¬ i.1 ≤ r.1)).card : ℝ) ≤ m := by
            exact_mod_cast (le_trans (Finset.card_le_univ _) (by simp [Fintype.card_fin]))
          exact div_le_div_of_nonneg_right hc (le_of_lt hD)
  have hsplit_sum : ∑ i ∈ (Finset.univ : Finset (Fin m)).filter (fun i => i.1 ≠ 0), 1 / (u - tNode0 n i) =
      (∑ i ∈ (Finset.univ : Finset (Fin m)).filter (fun i => i.1 ≠ 0 ∧ i.1 ≤ r.1), 1 / (u - tNode0 n i)) -
      (∑ i ∈ (Finset.univ : Finset (Fin m)).filter (fun i => i.1 ≠ 0 ∧ ¬ i.1 ≤ r.1), 1 / (tNode0 n i - u)) := by
    rw [← Finset.sum_filter_add_sum_filter_not _ (fun i : Fin m => i.1 ≤ r.1)]
    simp only [Finset.filter_filter]
    rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [show u - tNode0 n i = -(tNode0 n i - u) by ring, div_neg]
  have hle_r_pos : ∀ i ∈ (Finset.univ : Finset (Fin m)).filter (fun i => i.1 ≠ 0 ∧ i.1 ≤ r.1),
      0 ≤ 1 / (u - tNode0 n i) := by
    intro i hi
    have hir : i.1 ≤ r.1 := (Finset.mem_filter.mp hi).2.2
    have hle : tNode0 n i ≤ tNode0 n r := (tNode0_strictMono hn2).monotone (Fin.mk_le_mk.mpr hir)
    exact le_of_lt (div_pos one_pos (by linarith))
  have hdiff_eq : α - 1 / (u - t0) = (u - tNode0 n k) / ((u - t0) * (tNode0 n k - t0)) := by
    dsimp only [α]; field_simp; ring
  by_cases hgap_half : δ / 2 ≤ u - tNode0 n k
  · have hdiff_ge : δ / 8 < α - 1 / (u - t0) := by
      rw [hdiff_eq, div_lt_div_iff₀ (by norm_num) (mul_pos (by linarith) htk_gt_t0)]
      nlinarith
    have hpos_le := hpos_bound ρ hρ_pos (le_of_lt (by dsimp only [ρ, δ, ε]; linarith))
    have hneg_ge0 : 0 ≤ ∑ i ∈ (Finset.univ : Finset (Fin m)).filter (fun i => i.1 ≠ 0 ∧ i.1 ≤ r.1),
        1 / (u - tNode0 n i) := Finset.sum_nonneg hle_r_pos
    unfold sharpR at hR_eq; simp only [hm0, ↓reduceDIte] at hR_eq
    rw [hsplit_sum] at hR_eq
    have hmul : ε * ((m : ℝ) / ρ) = (m : ℝ) * ε / ρ := by ring
    nlinarith
  · push Not at hgap_half
    have hrk_eq : r = k := by
      ext; by_contra hne
      have hlt2 : k < r := Fin.mk_lt_mk.mpr (by omega)
      have := sharpDelta_le_sub hn2 hlt2
      linarith
    have hu_gt_tk : 0 < u - tNode0 n k := by rw [← hrk_eq]; linarith
    have hr1_sub_u : δ / 2 ≤ tNode0 n ⟨r.1 + 1, hr_lt_m1⟩ - u := by
      have := sharpDelta_le_sub hn2 (show r < ⟨r.1 + 1, hr_lt_m1⟩ from Fin.mk_lt_mk.mpr (by omega))
      have htk_eq : tNode0 n r = tNode0 n k := congr_arg (tNode0 n) hrk_eq
      linarith
    have hpos_le := hpos_bound (δ / 2) (by linarith) hr1_sub_u
    have hk_mem : k ∈ (Finset.univ : Finset (Fin m)).filter (fun i => i.1 ≠ 0 ∧ i.1 ≤ r.1) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ k, ⟨by omega, by omega⟩⟩
    have hneg_ge : 1 / (u - tNode0 n k) ≤
        ∑ i ∈ (Finset.univ : Finset (Fin m)).filter (fun i => i.1 ≠ 0 ∧ i.1 ≤ r.1),
          1 / (u - tNode0 n i) := by
      rw [← Finset.add_sum_erase _ _ hk_mem]
      have hrest : 0 ≤ ∑ i ∈ ((Finset.univ : Finset (Fin m)).filter (fun i => i.1 ≠ 0 ∧ i.1 ≤ r.1)).erase k,
          1 / (u - tNode0 n i) :=
        Finset.sum_nonneg fun i hi => hle_r_pos i (Finset.mem_of_mem_erase hi)
      linarith
    have hamgm := amgm_quarter_eps hu_gt_tk hε_pos
    have hdiff_gt_div4 : (u - tNode0 n k) / 4 < α - 1 / (u - t0) := by
      rw [hdiff_eq, div_lt_div_iff₀ (by norm_num) (mul_pos (by linarith) htk_gt_t0)]
      nlinarith
    have hmul_pos : ε * ((m : ℝ) / (δ / 2)) = 2 * (m : ℝ) * ε / δ := by field_simp
    unfold sharpR at hR_eq; simp only [hm0, ↓reduceDIte] at hR_eq
    rw [hsplit_sum] at hR_eq
    have hε_neg_term : ε * (1 / (u - tNode0 n k)) = ε / (u - tNode0 n k) := by ring
    nlinarith

/-- Helper for Claim B: every root `u ∈ [-1, 1]` of `sharpR n ε u = α_k^{out}` lies in one of the
`m - 2` pole strips `strip k j` (`j : Fin (m - 2)`), where `sharpRDeriv n ε u > 0`. -/
private lemma sharp_claimB_locate {n : ℕ} (hn : 4 ≤ n) (k : Fin (n / 2)) (hk : 1 ≤ k.1)
    {u : ℝ} (hu_Icc : -1 ≤ u ∧ u ≤ 1) (hu_ne : ∀ i : Fin (n / 2), u ≠ tNode0 n i)
    (hR_eq : sharpR n (sharpEps n) u = 1 / (tNode0 n k - tNode0 n ⟨0, by omega⟩)) :
    let m := n / 2
    let δ := sharpDelta n
    let ε := sharpEps n
    let ρ := (δ / 2) * Real.sqrt ε
    ∃ j : Fin (m - 2),
      ((j.1 + 1 < k.1 ∧ tNode0 n ⟨j.1 + 1, by omega⟩ < u ∧ u ≤ tNode0 n ⟨j.1 + 1, by omega⟩ + ρ) ∨
       (k.1 ≤ j.1 + 1 ∧ tNode0 n ⟨j.1 + 2, by omega⟩ - ρ ≤ u ∧ u < tNode0 n ⟨j.1 + 2, by omega⟩)) := by
  let m := n / 2
  have hn2 : 2 ≤ n := by omega
  have hm : 2 ≤ m := by omega
  have hm0 : 0 < n / 2 := by omega
  let δ := sharpDelta n
  let ε := sharpEps n
  set ρ := (δ / 2) * Real.sqrt ε
  have hδ_pos : 0 < δ := sharpDelta_pos hn2
  have hδ_lt1 : δ < 1 := sharpDelta_lt_one hn
  have hε_pos : 0 < ε := sharpEps_pos hn
  have hsq_pos : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε_pos
  have hρ_pos : 0 < ρ := by positivity
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm0
  have hm_ge2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hsq_eq : Real.sqrt ε = δ ^ 2 / (Real.sqrt 300 * (m : ℝ)) := by
    dsimp only [ε, sharpEps]
    rw [Real.sqrt_div (by positivity), Real.sqrt_mul (by positivity),
        show δ ^ 4 = (δ ^ 2) ^ 2 by ring, Real.sqrt_sq (by positivity),
        Real.sqrt_sq (le_of_lt hm_pos)]
  have hρ_lt_d4 : ρ < δ / 4 := by
    have h1 : Real.sqrt ε < 1 / 2 := by
      rw [Real.sqrt_lt' (by norm_num)]
      dsimp only [ε, sharpEps]
      rw [div_lt_iff₀ (by positivity)]
      have hδ4 : δ ^ 4 < 1 := by
        have h2 : δ ^ 2 < 1 := by nlinarith
        nlinarith
      nlinarith
    dsimp only [ρ]; nlinarith
  have hm_sq_lt : 2 * (m : ℝ) * Real.sqrt ε / δ < δ / 8 := by
    rw [hsq_eq]
    have hrew : 2 * (m : ℝ) * (δ ^ 2 / (Real.sqrt 300 * (m : ℝ))) / δ = 2 * δ / Real.sqrt 300 := by
      have h300 : Real.sqrt 300 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
      field_simp
    rw [hrew, div_lt_div_iff₀ (Real.sqrt_pos.mpr (by norm_num)) (by norm_num)]
    have h16 : (16 : ℝ) < Real.sqrt 300 := by
      rw [Real.lt_sqrt (by norm_num)]; norm_num
    nlinarith
  have hm_eps_div_ρ : (m : ℝ) * ε / ρ < δ / 8 := by
    have hrew : (m : ℝ) * ε / ρ = 2 * (m : ℝ) * Real.sqrt ε / δ := by
      dsimp only [ρ]
      have hsq2 : Real.sqrt ε * Real.sqrt ε = ε := Real.mul_self_sqrt (le_of_lt hε_pos)
      field_simp
      nlinarith
    rw [hrew]; exact hm_sq_lt
  have h2m_eps_div_δ : 2 * (m : ℝ) * ε / δ < Real.sqrt ε := by
    have h1 : 2 * (m : ℝ) * ε / δ = (2 * (m : ℝ) * Real.sqrt ε / δ) * Real.sqrt ε := by
      have hsq2 : Real.sqrt ε * Real.sqrt ε = ε := Real.mul_self_sqrt (le_of_lt hε_pos)
      field_simp; nlinarith
    rw [h1]
    have : 2 * (m : ℝ) * Real.sqrt ε / δ < 1 := by linarith
    nlinarith
  set t0 := tNode0 n ⟨0, hm0⟩
  set α := 1 / (tNode0 n k - t0)
  have htk_gt_t0 : 0 < tNode0 n k - t0 :=
    sub_pos.mpr (tNode0_strictMono hn2 (Fin.mk_lt_mk.mpr (by omega)))
  have hα_pos : 0 < α := div_pos one_pos htk_gt_t0
  have hnot_lt_t0 : ¬ u < t0 := by
    intro hlt
    have h1 : 1 / (u - t0) < -(1 / 2) := by
      have ht0_u : 0 < t0 - u := by linarith
      have ht0_u_lt2 : t0 - u < 2 := by linarith [(tNode0_mem_Ioo hn2 ⟨0, hm0⟩).2, hu_Icc.1]
      have hdiv : 1 / 2 < 1 / (t0 - u) := one_div_lt_one_div_of_lt ht0_u ht0_u_lt2
      have hneg : 1 / (u - t0) = -(1 / (t0 - u)) := by
        rw [show u - t0 = -(t0 - u) by ring, div_neg]
      linarith
    have hsum_ub : -(ε * ∑ i ∈ (Finset.univ : Finset (Fin m)).filter (fun i => i.1 ≠ 0), 1 / (u - tNode0 n i)) ≤
        (m : ℝ) * ε / δ := by
      have hneg_sum : -(∑ i ∈ (Finset.univ : Finset (Fin m)).filter (fun i => i.1 ≠ 0), 1 / (u - tNode0 n i)) =
          ∑ i ∈ (Finset.univ : Finset (Fin m)).filter (fun i => i.1 ≠ 0), 1 / (tNode0 n i - u) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [show u - tNode0 n i = -(tNode0 n i - u) by ring, div_neg, neg_neg]
      rw [← mul_neg, hneg_sum]
      have hle1 : ∑ i ∈ (Finset.univ : Finset (Fin m)).filter (fun i => i.1 ≠ 0), 1 / (tNode0 n i - u) ≤
          (m : ℝ) / δ := by
        calc ∑ i ∈ (Finset.univ : Finset (Fin m)).filter (fun i => i.1 ≠ 0), 1 / (tNode0 n i - u)
            ≤ ∑ _i ∈ (Finset.univ : Finset (Fin m)).filter (fun i => i.1 ≠ 0), (1 / δ) := by
              apply Finset.sum_le_sum; intro i hi
              have hi0 : i.1 ≠ 0 := (Finset.mem_filter.mp hi).2
              have hgap := sharpDelta_le_sub hn2 (show (⟨0, hm0⟩ : Fin m) < i from Fin.mk_lt_mk.mpr (by omega))
              exact one_div_le_one_div_of_le hδ_pos (by dsimp only [t0] at hlt; linarith)
          _ ≤ (m : ℝ) / δ := by
              rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]
              have hc : (((Finset.univ : Finset (Fin m)).filter (fun i => i.1 ≠ 0)).card : ℝ) ≤ m := by
                exact_mod_cast (le_trans (Finset.card_le_univ _) (by simp [Fintype.card_fin]))
              exact div_le_div_of_nonneg_right hc (le_of_lt hδ_pos)
      have hmul := mul_le_mul_of_nonneg_left hle1 (le_of_lt hε_pos)
      have hrew : ε * ((m : ℝ) / δ) = (m : ℝ) * ε / δ := by ring
      linarith
    have hme_lt : (m : ℝ) * ε / δ < 1 / 2 := by
      have : (m : ℝ) * ε / δ < (m : ℝ) * ε / ρ := by
        apply div_lt_div_of_pos_left (by positivity) hρ_pos; linarith
      linarith
    unfold sharpR at hR_eq; simp only [hm0, ↓reduceDIte] at hR_eq
    linarith
  have ht0_lt_u : t0 < u := lt_of_le_of_ne (le_of_not_gt hnot_lt_t0) (hu_ne ⟨0, hm0⟩).symm
  have hnot_lt_t1 : ¬ u < tNode0 n ⟨1, by omega⟩ := by
    intro hlt
    have hterm0 : α < 1 / (u - t0) := by
      have ht1_le : tNode0 n ⟨1, by omega⟩ ≤ tNode0 n k :=
        (tNode0_strictMono hn2).monotone (Fin.mk_le_mk.mpr (by omega))
      exact one_div_lt_one_div_of_lt (by linarith) (by linarith)
    have hsum_neg : ∑ i ∈ (Finset.univ : Finset (Fin m)).filter (fun i => i.1 ≠ 0), 1 / (u - tNode0 n i) < 0 := by
      apply Finset.sum_neg
      · intro i hi
        have hi0 : i.1 ≠ 0 := (Finset.mem_filter.mp hi).2
        have hle : tNode0 n ⟨1, by omega⟩ ≤ tNode0 n i :=
          (tNode0_strictMono hn2).monotone (Fin.mk_le_mk.mpr (by omega))
        exact div_neg_of_pos_of_neg one_pos (by linarith)
      · exact ⟨⟨1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩⟩
    unfold sharpR at hR_eq; simp only [hm0, ↓reduceDIte] at hR_eq
    nlinarith
  have ht1_lt_u : tNode0 n ⟨1, by omega⟩ < u :=
    lt_of_le_of_ne (le_of_not_gt hnot_lt_t1) (hu_ne ⟨1, by omega⟩).symm
  have hnot_gt_tm : ¬ tNode0 n ⟨m - 1, by omega⟩ < u := by
    intro hgt
    have hterm0 : 1 / (u - t0) < α := by
      have htk_le : tNode0 n k ≤ tNode0 n ⟨m - 1, by omega⟩ :=
        (tNode0_strictMono hn2).monotone (Fin.mk_le_mk.mpr (by omega))
      exact one_div_lt_one_div_of_lt htk_gt_t0 (by linarith)
    have hsum_pos : 0 < ∑ i ∈ (Finset.univ : Finset (Fin m)).filter (fun i => i.1 ≠ 0), 1 / (u - tNode0 n i) := by
      apply Finset.sum_pos
      · intro i _
        have hle : tNode0 n i ≤ tNode0 n ⟨m - 1, by omega⟩ :=
          (tNode0_strictMono hn2).monotone (Fin.mk_le_mk.mpr (by omega))
        exact div_pos one_pos (by linarith)
      · exact ⟨⟨1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩⟩
    unfold sharpR at hR_eq; simp only [hm0, ↓reduceDIte] at hR_eq
    nlinarith
  have hu_lt_tm : u < tNode0 n ⟨m - 1, by omega⟩ :=
    lt_of_le_of_ne (le_of_not_gt hnot_gt_tm) (hu_ne ⟨m - 1, by omega⟩)
  have hm3 : 3 ≤ m := by
    by_contra hlt; push Not at hlt
    have heq : (⟨1, by omega⟩ : Fin m) = ⟨m - 1, by omega⟩ := by ext; dsimp; omega
    rw [heq] at ht1_lt_u; linarith
  set Slt : Finset (Fin m) := Finset.univ.filter (fun i => tNode0 n i < u)
  have hSlt_ne : Slt.Nonempty := ⟨⟨1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht1_lt_u⟩⟩
  set r : Fin m := Slt.max' hSlt_ne
  have hr_lt_u : tNode0 n r < u := (Finset.mem_filter.mp (Finset.max'_mem Slt hSlt_ne)).2
  have hr_ge1 : 1 ≤ r.1 := by
    have hle := Finset.le_max' Slt ⟨1, by omega⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht1_lt_u⟩)
    exact hle
  have hr_lt_m1 : r.1 + 1 < m := by
    by_contra hge
    have heq : r = ⟨m - 1, by omega⟩ := by ext; dsimp; omega
    rw [heq] at hr_lt_u; linarith
  have hu_lt_r1 : u < tNode0 n ⟨r.1 + 1, hr_lt_m1⟩ := by
    have hnot : ¬ tNode0 n ⟨r.1 + 1, hr_lt_m1⟩ < u := by
      intro hlt
      have hle := Finset.le_max' Slt ⟨r.1 + 1, hr_lt_m1⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)
      have : r.1 + 1 ≤ r.1 := hle
      omega
    exact lt_of_le_of_ne (le_of_not_gt hnot) (hu_ne ⟨r.1 + 1, hr_lt_m1⟩)
  refine ⟨⟨r.1 - 1, by omega⟩, ?_⟩
  have hidx1 : (⟨(r.1 - 1) + 1, by omega⟩ : Fin m) = r := by ext; dsimp; omega
  have hidx2 : (⟨(r.1 - 1) + 2, by omega⟩ : Fin m) = ⟨r.1 + 1, hr_lt_m1⟩ := by ext; dsimp; omega
  have hu_t0_lt2 : u - t0 < 2 := by linarith [(tNode0_mem_Ioo hn2 ⟨0, hm0⟩).1, hu_Icc.2]
  have htk_t0_lt2 : tNode0 n k - t0 < 2 := by
    linarith [(tNode0_mem_Ioo hn2 ⟨0, hm0⟩).1, (tNode0_mem_Ioo hn2 k).2]
  have hprod4 : (u - t0) * (tNode0 n k - t0) < 4 := by nlinarith
  by_cases hrk : r.1 < k.1
  · left
    refine ⟨by dsimp; omega, by rw [hidx1]; exact hr_lt_u, ?_⟩
    rw [hidx1]
    exact sharp_claimB_locate_left hn k r hrk hr_lt_m1 ht0_lt_u hr_lt_u hu_lt_r1
      hprod4 hm_eps_div_ρ h2m_eps_div_δ hR_eq
  · right
    refine ⟨by dsimp; omega, ?_, by rw [hidx2]; exact hu_lt_r1⟩
    rw [hidx2]
    exact sharp_claimB_locate_right hn k r hk hrk hr_lt_m1 ht0_lt_u hr_lt_u hu_lt_r1
      hprod4 hm_eps_div_ρ h2m_eps_div_δ hR_eq

/-- Claim B: for every `k` with `1 ≤ k < m`, `α_k^{out} = 1 / (t_k - t_0) ∉ circleSet n (liftTspace n Q_ε)`. -/
private lemma sharp_claimB {n : ℕ} (hn : 4 ≤ n) (k : Fin (n / 2)) (hk : 1 ≤ k.1) :
    (1 / (tNode0 n k - tNode0 n ⟨0, by omega⟩)) ∉ circleSet n (liftTspace n (sharpQ n (sharpEps n))) := by
  let m := n / 2
  have hn2 : 2 ≤ n := by omega
  have hm : 2 ≤ m := by omega
  have hm0 : 0 < n / 2 := by omega
  let δ := sharpDelta n
  let ε := sharpEps n
  set ρ := (δ / 2) * Real.sqrt ε
  have hδ_pos : 0 < δ := sharpDelta_pos hn2
  have hδ_lt1 : δ < 1 := sharpDelta_lt_one hn
  have hε_pos : 0 < ε := sharpEps_pos hn
  have hsq_pos : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε_pos
  have hρ_pos : 0 < ρ := by positivity
  have hρ_lt_d4 : ρ < δ / 4 := by
    have h1 : Real.sqrt ε < 1 / 2 := by
      rw [Real.sqrt_lt' (by norm_num)]
      dsimp only [ε, sharpEps]
      rw [div_lt_iff₀ (by positivity)]
      have hδ4 : δ ^ 4 < 1 := by
        have h2 : δ ^ 2 < 1 := by nlinarith
        nlinarith
      have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
      nlinarith
    dsimp only [ρ]; nlinarith
  set t0 := tNode0 n ⟨0, hm0⟩
  set α := 1 / (tNode0 n k - t0)
  have htk_gt_t0 : 0 < tNode0 n k - t0 :=
    sub_pos.mpr (tNode0_strictMono hn2 (Fin.mk_lt_mk.mpr (by omega)))
  have hα_ne : α ≠ 0 := ne_of_gt (div_pos one_pos htk_gt_t0)
  intro hmem
  change α ∈ circleSet n (liftTspace n (sharpQ n ε)) at hmem
  have hp_mem : liftTspace n (sharpQ n ε) ∈ Tspace n := liftTspace_mem hn2 (sharpQ_natDegree_lt hn ε)
  have hcos : cosPoly n (liftTspace n (sharpQ n ε)) = sharpQ n ε :=
    cosPoly_unique hn2 hp_mem (sharpQ_natDegree_lt hn ε) rfl
  obtain ⟨u, hu_Icc, hfac⟩ := (circleRooted_pencil_iff hn2 hp_mem hα_ne).mp hmem
  rw [hcos] at hfac
  set P : ℝ[X] := C α * Dn n + sharpQ n ε
  have hP_eval : ∀ i : Fin m, P.eval (u i) = 0 := by
    intro i; rw [hfac, eval_mul, eval_prod_X_sub_C]
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (sub_self _), mul_zero]
  have hu_ne : ∀ (i : Fin m) (l : Fin m), u i ≠ tNode0 n l := by
    intro i l heq
    have h0 := hP_eval i
    rw [heq] at h0
    have hDn0 : (Dn n).eval (tNode0 n l) = 0 := by
      unfold Dn; simp only [eval_mul, eval_C, eval_prod, eval_sub, eval_X]
      rw [Finset.prod_eq_zero (Finset.mem_univ l) (sub_self _), mul_zero]
    dsimp only [P] at h0
    simp only [eval_add, eval_mul, eval_C, hDn0, mul_zero, zero_add] at h0
    exact sharpQ_eval_tNode0_ne_zero hn hε_pos l h0
  have hDn_ne : ∀ i : Fin m, (Dn n).eval (u i) ≠ 0 := by
    intro i
    unfold Dn; simp only [eval_mul, eval_C, eval_prod, eval_sub, eval_X]
    refine mul_ne_zero (pow_ne_zero _ two_ne_zero) ?_
    rw [Finset.prod_ne_zero_iff]
    exact fun l _ => sub_ne_zero.mpr (hu_ne i l)
  have hu_R_eq : ∀ i : Fin m, sharpR n ε (u i) = α := by
    intro i
    have h0 := hP_eval i
    rw [eval_pencil_sharpQ_eq hn ε α (u i) (hu_ne i)] at h0
    have := (mul_eq_zero.mp h0).resolve_left (hDn_ne i)
    linarith
  -- Locate each root `u i` in a pole strip indexed by `stripIdx i : Fin (m - 2)`:
  have hloc : ∀ i : Fin m, ∃ j : Fin (m - 2),
      ((j.1 + 1 < k.1 ∧ tNode0 n ⟨j.1 + 1, by omega⟩ < u i ∧ u i ≤ tNode0 n ⟨j.1 + 1, by omega⟩ + ρ) ∨
       (k.1 ≤ j.1 + 1 ∧ tNode0 n ⟨j.1 + 2, by omega⟩ - ρ ≤ u i ∧ u i < tNode0 n ⟨j.1 + 2, by omega⟩)) :=
    fun i => sharp_claimB_locate hn k hk (hu_Icc i) (hu_ne i) (hu_R_eq i)
  choose stripIdx hstrip using hloc
  -- Helper: on any pole strip, `sharpRDeriv n ε x > 0` (and `x ≠ tNode0 n l` for all `l`)!
  have hstrip_deriv_pos : ∀ (j : Fin (m - 2)) (x : ℝ),
      ((j.1 + 1 < k.1 ∧ tNode0 n ⟨j.1 + 1, by omega⟩ < x ∧ x ≤ tNode0 n ⟨j.1 + 1, by omega⟩ + ρ) ∨
       (k.1 ≤ j.1 + 1 ∧ tNode0 n ⟨j.1 + 2, by omega⟩ - ρ ≤ x ∧ x < tNode0 n ⟨j.1 + 2, by omega⟩)) →
      (∀ l : Fin m, x ≠ tNode0 n l) ∧ 0 < sharpRDeriv n ε x := by
    intro j x hx
    have hne_all : ∀ l : Fin m, x ≠ tNode0 n l := by
      intro l
      rcases hx with ⟨_, h1, h2⟩ | ⟨_, h1, h2⟩
      · rcases le_or_gt l ⟨j.1 + 1, by omega⟩ with hle | hgt
        · have := (tNode0_strictMono hn2).monotone hle; linarith
        · have := sharpDelta_le_sub hn2 hgt; linarith
      · rcases lt_or_ge l ⟨j.1 + 2, by omega⟩ with hlt | hge
        · have := sharpDelta_le_sub hn2 hlt; linarith
        · have := (tNode0_strictMono hn2).monotone hge; linarith
    refine ⟨hne_all, ?_⟩
    -- Either `x` is within `ρ` of `p := ⟨j.1 + 1, _⟩` or `p := ⟨j.1 + 2, _⟩`, both with `p.1 ≥ 1`!
    have hex_pole : ∃ p : Fin m, p.1 ≠ 0 ∧ |x - tNode0 n p| ≤ ρ ∧ δ ≤ x - t0 := by
      have hj2 := j.2
      rcases hx with ⟨_, h1, h2⟩ | ⟨_, h1, h2⟩
      · refine ⟨⟨j.1 + 1, by omega⟩, by dsimp; omega, ?_, ?_⟩
        · rw [abs_of_pos (by linarith)]; linarith
        · have := sharpDelta_le_sub hn2 (show (⟨0, hm0⟩ : Fin m) < ⟨j.1 + 1, by omega⟩ from Fin.mk_lt_mk.mpr (by omega))
          dsimp only [t0]; linarith
      · refine ⟨⟨j.1 + 2, by omega⟩, by dsimp; omega, ?_, ?_⟩
        · rw [abs_of_neg (by linarith)]; linarith
        · have := sharpDelta_le_sub hn2 (show (⟨0, hm0⟩ : Fin m) < ⟨j.1 + 1, by omega⟩ from Fin.mk_lt_mk.mpr (by omega))
          have h2' := sharpDelta_le_sub hn2 (show (⟨j.1 + 1, by omega⟩ : Fin m) < ⟨j.1 + 2, by omega⟩ from Fin.mk_lt_mk.mpr (by omega))
          dsimp only [t0]; linarith
    rcases hex_pole with ⟨p, hp0, hdist_p, hdist_0⟩
    unfold sharpRDeriv; simp only [hm0, ↓reduceDIte]
    have hterm0 : 1 / (x - t0) ^ 2 ≤ 1 / δ ^ 2 :=
      one_div_le_one_div_of_le (sq_pos_of_pos hδ_pos) (sq_le_sq' (by linarith) hdist_0)
    have hsum_ge : 1 / ρ ^ 2 ≤
        ∑ i ∈ (Finset.univ : Finset (Fin m)).filter (fun i => i.1 ≠ 0), 1 / (x - tNode0 n i) ^ 2 := by
      have hp_mem' : p ∈ (Finset.univ : Finset (Fin m)).filter (fun i => i.1 ≠ 0) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ p, hp0⟩
      have h1 : 1 / (x - tNode0 n p) ^ 2 ≤
          ∑ i ∈ (Finset.univ : Finset (Fin m)).filter (fun i => i.1 ≠ 0), 1 / (x - tNode0 n i) ^ 2 :=
        Finset.single_le_sum (f := fun i : Fin m => 1 / (x - tNode0 n i) ^ 2)
          (fun i _ => by positivity) hp_mem'
      have h2 : 1 / ρ ^ 2 ≤ 1 / (x - tNode0 n p) ^ 2 := by
        rw [← sq_abs (x - tNode0 n p)]
        exact one_div_le_one_div_of_le (sq_pos_of_pos (abs_pos.mpr (sub_ne_zero.mpr (hne_all p))))
          (sq_le_sq' (by linarith [abs_nonneg (x - tNode0 n p)]) hdist_p)
      exact le_trans h2 h1
    have heps_ρ2 : ε * (1 / ρ ^ 2) = 4 / δ ^ 2 := by
      dsimp only [ρ]
      rw [mul_pow, Real.sq_sqrt (le_of_lt hε_pos)]
      have hε_ne := ne_of_gt hε_pos
      have hδ_ne := ne_of_gt hδ_pos
      field_simp; ring
    have hmul := mul_le_mul_of_nonneg_left hsum_ge (le_of_lt hε_pos)
    have h3_pos : 0 < 3 / δ ^ 2 := by positivity
    have hsub : 4 / δ ^ 2 - 1 / δ ^ 2 = 3 / δ ^ 2 := by ring
    dsimp only [t0] at hterm0
    linarith
  -- Show `stripIdx : Fin m → Fin (m - 2)` is INJECTIVE!
  have hcontra_lt : ∀ i₁ i₂ : Fin m, stripIdx i₁ = stripIdx i₂ → u i₁ < u i₂ → False := by
    intro i₁ i₂ heq hlt_u
    set j := stripIdx i₁
    have hs1 := hstrip i₁
    have hs2 := heq ▸ hstrip i₂
    have hin_strip : ∀ x ∈ Set.Icc (u i₁) (u i₂),
        ((j.1 + 1 < k.1 ∧ tNode0 n ⟨j.1 + 1, by omega⟩ < x ∧ x ≤ tNode0 n ⟨j.1 + 1, by omega⟩ + ρ) ∨
         (k.1 ≤ j.1 + 1 ∧ tNode0 n ⟨j.1 + 2, by omega⟩ - ρ ≤ x ∧ x < tNode0 n ⟨j.1 + 2, by omega⟩)) := by
      intro x hx
      rcases hs1 with ⟨hjk, h1a, h1b⟩ | ⟨hjk, h1a, h1b⟩
      · rcases hs2 with ⟨_, h2a, h2b⟩ | ⟨hjk', _, _⟩
        · exact Or.inl ⟨hjk, lt_of_lt_of_le h1a hx.1, le_trans hx.2 h2b⟩
        · omega
      · rcases hs2 with ⟨hjk', _, _⟩ | ⟨_, h2a, h2b⟩
        · omega
        · exact Or.inr ⟨hjk, le_trans h1a hx.1, lt_of_le_of_lt hx.2 h2b⟩
    have hcont : ContinuousOn (sharpR n ε) (Set.Icc (u i₁) (u i₂)) := fun x hx =>
      (hasDerivAt_sharpR hn ε x (hstrip_deriv_pos j x (hin_strip x hx)).1).continuousAt.continuousWithinAt
    have hderiv : ∀ x ∈ Set.Ioo (u i₁) (u i₂), HasDerivAt (sharpR n ε) (sharpRDeriv n ε x) x :=
      fun x hx => hasDerivAt_sharpR hn ε x (hstrip_deriv_pos j x (hin_strip x ⟨le_of_lt hx.1, le_of_lt hx.2⟩)).1
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (sharpR n ε) (sharpRDeriv n ε) hlt_u hcont hderiv
    have hc_pos := (hstrip_deriv_pos j c (hin_strip c ⟨le_of_lt hc.1, le_of_lt hc.2⟩)).2
    rw [hu_R_eq i₁, hu_R_eq i₂, sub_self, zero_div] at hslope
    linarith
  have hinj : Function.Injective stripIdx := by
    intro i₁ i₂ heq
    by_contra hne_idx
    set j := stripIdx i₁
    have hs1 := hstrip i₁
    -- First show `u i₁ = u i₂` by MVT (`exists_hasDerivAt_eq_slope`) on `[min, max]` inside strip `j`!
    have hu_eq : u i₁ = u i₂ := by
      by_contra hne_u
      rcases lt_or_gt_of_ne hne_u with hlt_u | hlt_u
      · exact hcontra_lt i₁ i₂ heq hlt_u
      · exact hcontra_lt i₂ i₁ heq.symm hlt_u
    -- Now `u i₁ = u i₂` with `i₁ ≠ i₂` implies `(derivative P).eval (u i₁) = 0`, contradicting `sharpRDeriv > 0`!
    have hP_deriv_zero : (Polynomial.derivative P).eval (u i₁) = 0 := by
      have hprod_split : ∏ i : Fin m, (X - C (u i) : ℝ[X]) =
          (X - C (u i₁)) * ((X - C (u i₁)) *
            ∏ i ∈ (Finset.univ.erase i₁).erase i₂, (X - C (u i))) := by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₁)]
        have hi2_mem : i₂ ∈ (Finset.univ : Finset (Fin m)).erase i₁ :=
          Finset.mem_erase.mpr ⟨Ne.symm hne_idx, Finset.mem_univ i₂⟩
        rw [← Finset.mul_prod_erase _ _ hi2_mem, hu_eq]
      have hP_eq : P = (X - C (u i₁)) ^ 2 *
          (C (α * (2 : ℝ) ^ m) * ∏ i ∈ (Finset.univ.erase i₁).erase i₂, (X - C (u i))) := by
        rw [hfac, hprod_split]; ring
      rw [hP_eq, Polynomial.derivative_mul, Polynomial.derivative_pow]
      simp
    -- Compute `(derivative P).eval (u i₁) = -(Dn n).eval (u i₁) * sharpRDeriv n ε (u i₁) ≠ 0`!
    have hP_deriv_eq : (Polynomial.derivative P).eval (u i₁) =
        -(Dn n).eval (u i₁) * sharpRDeriv n ε (u i₁) := by
      have h1 : HasDerivAt (fun x : ℝ => P.eval x) ((Polynomial.derivative P).eval (u i₁)) (u i₁) :=
        P.hasDerivAt (u i₁)
      have h2_loc : (fun x : ℝ => P.eval x) =ᶠ[𝓝 (u i₁)]
          (fun x : ℝ => (Dn n).eval x * (α - sharpR n ε x)) := by
        have hopen : IsOpen {x : ℝ | ∀ l : Fin m, x ≠ tNode0 n l} := by
          have : {x : ℝ | ∀ l : Fin m, x ≠ tNode0 n l} = ⋂ l : Fin m, {tNode0 n l}ᶜ := by
            ext x; simp
          rw [this]
          exact isOpen_iInter_of_finite fun l => isClosed_singleton.isOpen_compl
        filter_upwards [hopen.mem_nhds (hu_ne i₁)] with x hx
        exact eval_pencil_sharpQ_eq hn ε α x hx
      have h2_rhs : HasDerivAt (fun x : ℝ => (Dn n).eval x * (α - sharpR n ε x))
          ((Polynomial.derivative (Dn n)).eval (u i₁) * (α - sharpR n ε (u i₁)) +
            (Dn n).eval (u i₁) * (0 - sharpRDeriv n ε (u i₁))) (u i₁) :=
        ((Dn n).hasDerivAt (u i₁)).mul ((hasDerivAt_const (u i₁) α).sub (hasDerivAt_sharpR hn ε (u i₁) (hu_ne i₁)))
      have h2 := h2_rhs.congr_of_eventuallyEq h2_loc
      have heq_d := h1.unique h2
      rw [hu_R_eq i₁, sub_self, mul_zero, zero_add, zero_sub] at heq_d
      linarith
    have hder_pos := (hstrip_deriv_pos j (u i₁) hs1).2
    have hne0 : -(Dn n).eval (u i₁) * sharpRDeriv n ε (u i₁) ≠ 0 :=
      mul_ne_zero (neg_ne_zero.mpr (hDn_ne i₁)) (ne_of_gt hder_pos)
    rw [hP_deriv_eq] at hP_deriv_zero
    exact hne0 hP_deriv_zero
  have hcard := Fintype.card_le_of_injective stripIdx hinj
  simp only [Fintype.card_fin] at hcard
  omega

/-- For `n ≥ 4`, produce an explicit integer-coefficient witness `p ∈ T(n) ∩ ℤ[X] \ {0}`
with `numComponents (circleSet n p) = m + 1` and `numComponents (circleSet n p ∩ Ioi 0) = m`. -/
private lemma exists_int_witness_ge_four {n : ℕ} (hn : 4 ≤ n) :
    ∃ p ∈ Tspace n, p ≠ 0 ∧ (∀ j : ℕ, ∃ z : ℤ, p.coeff j = z) ∧
      numComponents (circleSet n p) = ((n / 2 + 1 : ℕ) : ℕ∞) ∧
      numComponents (circleSet n p ∩ Set.Ioi 0) = ((n / 2 : ℕ) : ℕ∞) := by
  let m := n / 2
  have hn2 : 2 ≤ n := by omega
  have hm : 2 ≤ m := by omega
  have hm0 : 0 < m := by omega
  set Q := sharpQ n (sharpEps n)
  have hQ_deg : Q.natDegree < m := sharpQ_natDegree_lt hn (sharpEps n)
  have hQ_ne : Q ≠ 0 := fun h0 => by
    have := sharpQ_eval_tNode0_ne_zero hn (sharpEps_pos hn) ⟨0, hm0⟩
    change Q.eval (tNode0 n ⟨0, hm0⟩) ≠ 0 at this
    rw [h0, eval_zero] at this; exact this rfl
  set t0 := tNode0 n ⟨0, hm0⟩
  -- For each `k : Fin m` with `1 ≤ k.1`: open neighborhood for `α_k^{in} ∈ I(Q')` and `α_k^{out} ∉ I(Q')`
  let αIn : Fin m → ℝ := fun k => 1 / ((tNode0 n k + sharpRight n k) / 2 - t0)
  let αOut : Fin m → ℝ := fun k => 1 / (tNode0 n k - t0)
  have hαIn_open : ∀ k : Fin m, 1 ≤ k.1 →
      ∃ η : ℝ, 0 < η ∧ ∀ Q' : ℝ[X], Q'.natDegree < m →
        (∀ j < m, |Q'.coeff j - Q.coeff j| < η) →
        αIn k ∈ circleSet n (liftTspace n Q') := by
    intro k hk
    obtain ⟨L, R, hLR, hdisj, hsign⟩ := sharp_claimA hn k hk
    have hα_pos : 0 < αIn k := by
      dsimp only [αIn]
      have h1 := sharpDelta_le_sharpRight_sub hn2 k
      have h2 := tNode0_strictMono hn2 (show (⟨0, hm0⟩ : Fin m) < k from Fin.mk_lt_mk.mpr (by omega))
      have hδ := sharpDelta_pos hn2
      exact div_pos one_pos (by dsimp only [t0]; linarith)
    exact mem_circleSet_open_of_sign_changes hn2 hQ_deg (ne_of_gt hα_pos) L R hLR hdisj hsign
  have hαOut_open : ∀ k : Fin m, 1 ≤ k.1 →
      ∃ η : ℝ, 0 < η ∧ ∀ Q' : ℝ[X], Q'.natDegree < m →
        (∀ j < m, |Q'.coeff j - Q.coeff j| < η) →
        αOut k ∉ circleSet n (liftTspace n Q') := by
    intro k hk
    have hα_pos : 0 < αOut k := by
      dsimp only [αOut]
      have h2 := tNode0_strictMono hn2 (show (⟨0, hm0⟩ : Fin m) < k from Fin.mk_lt_mk.mpr (by omega))
      exact div_pos one_pos (by dsimp only [t0]; linarith)
    exact notMem_circleSet_open hn2 hQ_deg (ne_of_gt hα_pos) (sharp_claimB hn k hk)
  -- Also an open neighborhood ensuring `Q' ≠ 0`:
  have hnz_idx : ∃ j0 < m, Q.coeff j0 ≠ 0 := by
    by_contra hall; push Not at hall
    apply hQ_ne; ext j
    by_cases hj : j < m
    · exact hall j hj
    · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  rcases hnz_idx with ⟨j0, hj0_lt, hQj0_ne⟩
  -- Take one common `η > 0` working for all `k` (`1 ≤ k < m`) and `|Q'.coeff j0 - Q.coeff j0| < |Q.coeff j0|`:
  let idxSet : Finset (Fin m) := Finset.univ.filter (fun k => 1 ≤ k.1)
  have hidx_ne : idxSet.Nonempty := ⟨⟨1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩⟩
  have hη_each : ∀ k : Fin m, ∃ η : ℝ, 0 < η ∧
      (1 ≤ k.1 → ∀ Q' : ℝ[X], Q'.natDegree < m → (∀ j < m, |Q'.coeff j - Q.coeff j| < η) →
        αIn k ∈ circleSet n (liftTspace n Q') ∧ αOut k ∉ circleSet n (liftTspace n Q')) := by
    intro k
    by_cases hk : 1 ≤ k.1
    · obtain ⟨η1, hη1, h1⟩ := hαIn_open k hk
      obtain ⟨η2, hη2, h2⟩ := hαOut_open k hk
      exact ⟨min η1 η2, lt_min hη1 hη2, fun _ Q' hdeg hcl =>
        ⟨h1 Q' hdeg fun j hj => lt_of_lt_of_le (hcl j hj) (min_le_left _ _),
         h2 Q' hdeg fun j hj => lt_of_lt_of_le (hcl j hj) (min_le_right _ _)⟩⟩
    · exact ⟨1, one_pos, fun h => absurd h hk⟩
  choose ηf hηf_pos hηf_prop using hη_each
  set η : ℝ := min (|Q.coeff j0|) (Finset.inf' idxSet hidx_ne ηf)
  have hη_pos : 0 < η := lt_min (abs_pos.mpr hQj0_ne)
    ((Finset.lt_inf'_iff hidx_ne).mpr fun k _ => hηf_pos k)
  -- Pick rational polynomial `Qrat : ℚ[X]` of degree `< m` with `|Qrat.coeff j - Q.coeff j| < η`!
  have hrat_coeff : ∀ j : Fin m, ∃ q : ℚ, |(q : ℝ) - Q.coeff j.1| < η := by
    intro j
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show Q.coeff j.1 - η < Q.coeff j.1 + η by linarith)
    exact ⟨q, abs_lt.mpr ⟨by linarith, by linarith⟩⟩
  choose qcoeff hqcoeff using hrat_coeff
  let Qrat : ℚ[X] := ∑ j : Fin m, C (qcoeff j) * X ^ j.1
  let Q' : ℝ[X] := Qrat.map (algebraMap ℚ ℝ)
  have hQ'_coeff : ∀ j : ℕ, Q'.coeff j = if h : j < m then (qcoeff ⟨j, h⟩ : ℝ) else 0 := by
    intro j
    dsimp only [Q', Qrat]
    rw [Polynomial.coeff_map, Polynomial.finsetSum_coeff]
    simp only [coeff_C_mul, coeff_X_pow]
    by_cases hj : j < m
    · simp only [hj, ↓reduceDIte]
      rw [Finset.sum_eq_single ⟨j, hj⟩]
      · simp
      · intro b _ hb
        have hne : b.1 ≠ j := fun h => hb (Fin.ext h)
        simp [Ne.symm hne]
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
    · simp only [hj, ↓reduceDIte]
      have h0 : ∑ x : Fin m, qcoeff x * (if j = x.1 then 1 else 0) = 0 := by
        apply Finset.sum_eq_zero; intro b _
        have hne : j ≠ b.1 := fun h => hj (h ▸ b.2)
        simp [hne]
      rw [h0, map_zero]
  have hQ'_deg : Q'.natDegree < m := by
    dsimp only [Q', Qrat]
    rw [Polynomial.map_sum]
    apply lt_of_le_of_lt (Polynomial.natDegree_sum_le _ _)
    rw [Finset.fold_max_lt]
    refine ⟨hm0, fun j _ => ?_⟩
    dsimp only [Function.comp_apply]
    rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X]
    exact lt_of_le_of_lt (Polynomial.natDegree_C_mul_le _ _)
      (by rw [Polynomial.natDegree_X_pow]; exact j.2)
  have hQ'_close : ∀ j < m, |Q'.coeff j - Q.coeff j| < η := by
    intro j hj
    rw [hQ'_coeff]; simp only [hj, ↓reduceDIte]
    exact hqcoeff ⟨j, hj⟩
  have hQ'_ne : Q' ≠ 0 := by
    intro h0
    have hcl := hQ'_close j0 hj0_lt
    rw [h0, coeff_zero, zero_sub, abs_neg] at hcl
    have : η ≤ |Q.coeff j0| := min_le_left _ _
    linarith
  set p' : ℝ[X] := liftTspace n Q'
  have hp'_mem : p' ∈ Tspace n := liftTspace_mem hn2 hQ'_deg
  have hp'_ne : p' ≠ 0 := fun h0 => hQ'_ne (eq_zero_of_liftTspace_eq_zero (le_of_lt hQ'_deg) h0)
  -- Every `k` (`1 ≤ k < m`) has `αIn k ∈ circleSet n p'` and `αOut k ∉ circleSet n p'`!
  have hp'_in : ∀ k : Fin m, 1 ≤ k.1 → αIn k ∈ circleSet n p' := by
    intro k hk
    have hle : η ≤ ηf k := le_trans (min_le_right _ _)
      (Finset.inf'_le _ (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩))
    exact (hηf_prop k hk Q' hQ'_deg fun j hj => lt_of_lt_of_le (hQ'_close j hj) hle).1
  have hp'_out : ∀ k : Fin m, 1 ≤ k.1 → αOut k ∉ circleSet n p' := by
    intro k hk
    have hle : η ≤ ηf k := le_trans (min_le_right _ _)
      (Finset.inf'_le _ (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩))
    exact (hηf_prop k hk Q' hQ'_deg fun j hj => lt_of_lt_of_le (hQ'_close j hj) hle).2
  -- Build the `m` positive "in" points and `m - 1` positive "out" points in strictly increasing order!
  set αHi : ℝ := max (αOut ⟨1, by omega⟩ + 1) (cn n p' + 1)
  have hαHi_in : αHi ∈ circleSet n p' :=
    Ici_cn_subset_circleSet hn2 hp'_mem hp'_ne (le_trans (by linarith) (le_max_right _ _))
  have hαHi_gt : αOut ⟨1, by omega⟩ < αHi := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  -- Ordering of `αIn` and `αOut`: as `k` decreases from `m - 1` down to `1`, they strictly increase!
  have hαIn_pos : ∀ k : Fin m, 1 ≤ k.1 → 0 < αIn k := by
    intro k hk
    dsimp only [αIn]
    have h1 := sharpDelta_le_sharpRight_sub hn2 k
    have h2 := tNode0_strictMono hn2 (show (⟨0, hm0⟩ : Fin m) < k from Fin.mk_lt_mk.mpr (by omega))
    have hδ := sharpDelta_pos hn2
    exact div_pos one_pos (by dsimp only [t0]; linarith)
  have hαIn_lt_Out : ∀ k : Fin m, 1 ≤ k.1 → αIn k < αOut k := by
    intro k hk
    dsimp only [αIn, αOut]
    have h1 := sharpDelta_le_sharpRight_sub hn2 k
    have h2 := tNode0_strictMono hn2 (show (⟨0, hm0⟩ : Fin m) < k from Fin.mk_lt_mk.mpr (by omega))
    have hδ := sharpDelta_pos hn2
    exact one_div_lt_one_div_of_lt (by dsimp only [t0]; linarith) (by dsimp only [t0]; linarith)
  have hαOut_lt_In_prev : ∀ (k : Fin m) (hk : 2 ≤ k.1), αOut k < αIn ⟨k.1 - 1, by omega⟩ := by
    intro k hk
    dsimp only [αIn, αOut]
    have hsr : sharpRight n ⟨k.1 - 1, by omega⟩ = tNode0 n k := by
      unfold sharpRight
      rw [dite_eq_left (show k.1 - 1 + 1 < n / 2 by omega)]
      congr 1; exact Fin.ext (by dsimp; omega)
    rw [hsr]
    have h1 := tNode0_strictMono hn2 (show (⟨k.1 - 1, by omega⟩ : Fin m) < k from Fin.mk_lt_mk.mpr (by omega))
    have h2 := tNode0_strictMono hn2 (show (⟨0, hm0⟩ : Fin m) < ⟨k.1 - 1, by omega⟩ from Fin.mk_lt_mk.mpr (by omega))
    exact one_div_lt_one_div_of_lt (by dsimp only [t0]; linarith) (by dsimp only [t0]; linarith)
  -- First: `m ≤ numComponents (circleSet n p' ∩ Ioi 0)`
  have hpos_ge : ((m : ℕ) : ℕ∞) ≤ numComponents (circleSet n p' ∩ Set.Ioi 0) := by
    let aPos : Fin ((m - 1) + 1) → ℝ := fun i =>
      if h : i.1 < m - 1 then αIn ⟨m - 1 - i.1, by omega⟩ else αHi
    let bPos : Fin (m - 1) → ℝ := fun j => αOut ⟨m - 1 - j.1, by omega⟩
    have hle := numComponents_ge_of_alternating (S := circleSet n p' ∩ Set.Ioi 0) aPos bPos
      (fun i => by
        dsimp only [aPos]
        split_ifs with h
        · exact ⟨hp'_in ⟨m - 1 - i.1, by omega⟩ (by dsimp; omega),
            hαIn_pos ⟨m - 1 - i.1, by omega⟩ (by dsimp; omega)⟩
        · have hcn_pos : 0 < cn n p' := cn_pos_of_ne_zero hn2 hp'_mem hp'_ne
          exact ⟨hαHi_in, lt_of_lt_of_le (by linarith) (le_max_right _ _)⟩)
      (fun j hmem => hp'_out ⟨m - 1 - j.1, by omega⟩ (by dsimp; omega) hmem.1)
      (fun j => by
        dsimp only [aPos, bPos]
        have hj_lt : j.1 < m - 1 := j.2
        simp only [Fin.val_castSucc, hj_lt, ↓reduceDIte]
        refine ⟨hαIn_lt_Out ⟨m - 1 - j.1, by omega⟩ (by dsimp; omega), ?_⟩
        by_cases hj1 : j.1 + 1 < m - 1
        · simp only [Fin.val_succ, hj1, ↓reduceDIte]
          have h := hαOut_lt_In_prev ⟨m - 1 - j.1, by omega⟩ (by dsimp; omega)
          have heq : (⟨m - 1 - j.1 - 1, by omega⟩ : Fin m) = ⟨m - 1 - (j.1 + 1), by omega⟩ := by
            ext; dsimp; omega
          rwa [heq] at h
        · simp only [Fin.val_succ, hj1, ↓reduceDIte]
          have heq : (⟨m - 1 - j.1, by omega⟩ : Fin m) = ⟨1, by omega⟩ := by ext; dsimp; omega
          rw [heq]; exact hαHi_gt)
    have hmeq : (m - 1) + 1 = m := by omega
    rwa [hmeq] at hle
  -- Second: `m + 1 ≤ numComponents (circleSet n p')`
  have hall_ge : ((m + 1 : ℕ) : ℕ∞) ≤ numComponents (circleSet n p') := by
    set αLo : ℝ := -cn n (-p') - 1
    have hαLo_in : αLo ∈ circleSet n p' :=
      Iic_neg_cn_subset_circleSet hn2 hp'_mem hp'_ne (Set.mem_Iic.mpr (by dsimp only [αLo]; linarith))
    have hαLo_neg : αLo < 0 := by
      have := cn_pos_of_ne_zero hn2 (Tspace_neg hp'_mem) (neg_ne_zero.mpr hp'_ne)
      linarith
    let aAll : Fin (m + 1) → ℝ := fun i =>
      if h0 : i.1 = 0 then αLo
      else if h1 : i.1 < m then αIn ⟨m - i.1, by omega⟩
      else αHi
    let bAll : Fin m → ℝ := fun j =>
      if h0 : j.1 = 0 then 0 else αOut ⟨m - j.1, by omega⟩
    exact numComponents_ge_of_alternating (S := circleSet n p') aAll bAll
      (fun i => by
        dsimp only [aAll]
        split_ifs with h0 h1
        · exact hαLo_in
        · exact hp'_in ⟨m - i.1, by omega⟩ (by dsimp; omega)
        · exact hαHi_in)
      (fun j => by
        dsimp only [bAll]
        split_ifs with h0
        · exact zero_notMem_circleSet hp'_mem
        · exact hp'_out ⟨m - j.1, by omega⟩ (by dsimp; omega))
      (fun j => by
        dsimp only [aAll, bAll]
        by_cases hj0 : j.1 = 0
        · simp only [Fin.val_castSucc, Fin.val_succ, hj0, ↓reduceDIte,
            show (0 : ℕ) + 1 ≠ 0 by omega, show (0 : ℕ) + 1 < m by omega]
          exact ⟨hαLo_neg, hαIn_pos ⟨m - (0 + 1), by omega⟩ (by dsimp; omega)⟩
        · simp only [Fin.val_castSucc, Fin.val_succ, hj0, j.2, ↓reduceDIte,
            show j.1 + 1 ≠ 0 by omega]
          refine ⟨hαIn_lt_Out ⟨m - j.1, by omega⟩ (by dsimp; omega), ?_⟩
          by_cases hj1 : j.1 + 1 < m
          · simp only [hj1, ↓reduceDIte]
            have h := hαOut_lt_In_prev ⟨m - j.1, by omega⟩ (by dsimp; omega)
            have heq : (⟨m - j.1 - 1, by omega⟩ : Fin m) = ⟨m - (j.1 + 1), by omega⟩ := by
              ext; dsimp; omega
            rwa [heq] at h
          · simp only [hj1, ↓reduceDIte]
            have heq : (⟨m - j.1, by omega⟩ : Fin m) = ⟨1, by omega⟩ := by ext; dsimp; omega
            rw [heq]; exact hαHi_gt)
  -- Combine with `thm_I_2_upper` to get EXACT equalities for `p'`, then clear denominators!
  have hup := thm_I_2_upper n hn2 p' hp'_mem hp'_ne
  have heq_all : numComponents (circleSet n p') = ((m + 1 : ℕ) : ℕ∞) := le_antisymm hup.1 hall_ge
  have heq_pos : numComponents (circleSet n p' ∩ Set.Ioi 0) = ((m : ℕ) : ℕ∞) := le_antisymm hup.2.2 hpos_ge
  -- Clear denominators of `p' = (liftTspaceQ n Qrat).map (algebraMap ℚ ℝ)`:
  obtain ⟨N, hN_pos, hN_int⟩ := exists_pos_nat_mul_int_coeffs (liftTspaceQ n Qrat)
  have hN_rpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN_pos
  have hp'_rat : p' = (liftTspaceQ n Qrat).map (algebraMap ℚ ℝ) := liftTspace_map_rat n Qrat
  refine ⟨C (N : ℝ) * p', Tspace_C_mul (N : ℝ) hp'_mem,
    mul_ne_zero (by rw [ne_eq, C_eq_zero]; exact ne_of_gt hN_rpos) hp'_ne,
    fun j => by rw [hp'_rat]; exact hN_int j, ?_, ?_⟩
  · rw [(numComponents_circleSet_C_mul_pos hN_rpos).1, heq_all]
  · rw [(numComponents_circleSet_C_mul_pos hN_rpos).2, heq_pos]

/-- Theorem I.2, item 2: some `p ∈ T(n) \ {0}` has exactly `m + 1` components of `I(p)` and
`m` of `I⁺(p)`, and such a `p` can be chosen in `T(n) ∩ ℤ[x]`. -/
theorem thm_I_2_sharp (n : ℕ) (hn : 2 ≤ n) :
    (∃ p ∈ Tspace n, p ≠ 0 ∧ numComponents (circleSet n p) = ((n / 2 + 1 : ℕ) : ℕ∞) ∧
      numComponents (circleSet n p ∩ Set.Ioi 0) = ((n / 2 : ℕ) : ℕ∞)) ∧
    ∃ p ∈ Tspace n, p ≠ 0 ∧ (∀ j : ℕ, ∃ z : ℤ, p.coeff j = z) ∧
      numComponents (circleSet n p) = ((n / 2 + 1 : ℕ) : ℕ∞) ∧
      numComponents (circleSet n p ∩ Set.Ioi 0) = ((n / 2 : ℕ) : ℕ∞) := by
  have hint : ∃ p ∈ Tspace n, p ≠ 0 ∧ (∀ j : ℕ, ∃ z : ℤ, p.coeff j = z) ∧
      numComponents (circleSet n p) = ((n / 2 + 1 : ℕ) : ℕ∞) ∧
      numComponents (circleSet n p ∩ Set.Ioi 0) = ((n / 2 : ℕ) : ℕ∞) := by
    by_cases hn2 : n = 2
    · subst hn2
      have hX_T : (X : ℝ[X]) ∈ Tspace 2 := by
        refine ⟨fun j hj => ?_, fun j hj1 hj2 => ?_⟩
        · rw [coeff_X]; rcases hj with rfl | hge
          · simp
          · simp [show 1 ≠ j by omega]
        · have hj_eq : j = 1 := by omega
          subst hj_eq; simp
      have hsm := thm_I_2_small 2 (Or.inl rfl) X hX_T X_ne_zero
      refine ⟨X, hX_T, X_ne_zero, fun j => ?_, hsm.1, hsm.2⟩
      rw [coeff_X]; split_ifs
      · exact ⟨1, by simp⟩
      · exact ⟨0, by simp⟩
    · by_cases hn3 : n = 3
      · subst hn3
        set p : ℝ[X] := X + X ^ 2
        have hp_T : p ∈ Tspace 3 := by
          refine ⟨fun j hj => ?_, fun j hj1 hj2 => ?_⟩
          · dsimp only [p]; rw [coeff_add, coeff_X, coeff_X_pow]
            rcases hj with rfl | hge
            · simp
            · simp [show 1 ≠ j by omega, show j ≠ 2 by omega]
          · dsimp only [p]
            have hj_or : j = 1 ∨ j = 2 := by omega
            rcases hj_or with rfl | rfl <;> simp [coeff_add, coeff_X, coeff_X_pow]
        have hp_ne : p ≠ 0 := by
          intro h0; have := congr_arg (fun f : ℝ[X] => f.coeff 1) h0
          dsimp only [p] at this; simp [coeff_add, coeff_X, coeff_X_pow] at this
        have hsm := thm_I_2_small 3 (Or.inr rfl) p hp_T hp_ne
        refine ⟨p, hp_T, hp_ne, fun j => ?_, hsm.1, hsm.2⟩
        dsimp only [p]; rw [coeff_add, coeff_X, coeff_X_pow]
        split_ifs
        · exact ⟨2, by norm_num⟩
        · exact ⟨1, by norm_num⟩
        · exact ⟨1, by norm_num⟩
        · exact ⟨0, by norm_num⟩
      · exact exists_int_witness_ge_four (by omega)
  rcases hint with ⟨p, hp, hp0, hint_c, hall, hpos⟩
  exact ⟨⟨p, hp, hp0, hall, hpos⟩, ⟨p, hp, hp0, hint_c, hall, hpos⟩⟩

end MandelRobinsBoundingErrorAndExactness
