/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib

set_option autoImplicit false

/-! Frozen statements for answers to five open problems of Mandel and Robins, *Dragging the
roots of a polynomial to the unit circle* (arXiv:1908.03208v3): Problems 1, 2, 4, 8 and 10, in
the real class `T(n)` of trim palindromic polynomials of darga `n`.

The definitions follow the source document's Definitions section, items 1 to 16. A polynomial
in `T(n)` is a real polynomial `∑_{j=1}^{n-1} p_j x^j` with `p_j = p_{n-j}`; topological
statements about subsets of `T(n)` are made in the `σ`-basis coordinates `T(n) ≅ ℝ^m`,
`m = ⌊n/2⌋`. The interlace number `il` is the maximum of the interlace functionals
`I_r(p) = -½ p(θ_n^r)`, `0 ≤ r ≤ m`; the circle number `cn` is the infimum of the `β > 0` beyond
which the pencil `α(x^n + 1) + p` is circle-rooted; `be = il / cn - 1` and `BE(n)` is the
supremum of `be` on `T(n) \ {0}`. Part II works with the fan of interlace certificates, the
cube `B_m` and its parametrization `Φ`, and the independence complexes `Ind(P_t)` of path
graphs, realized geometrically; Part III with the trimmed gcd polynomials `tgcd_n^(k)`, Jordan's
totient, the cotangent sums `H_n^(k)` and the sector quantities `δ_r`.

Every theorem below renders one claim of the source document (Part I: Theorems I.1, I.2 and
Corollaries I.1 to I.3; Part II: Theorems II.1 to II.4 and Corollary II.4.1; Part III: Theorems
III.1 to III.4; and the claims made inside the Definitions section), with exactly the
hypotheses the document states. -/

@[expose] public noncomputable section

namespace MandelRobinsBoundingErrorAndExactness

open Polynomial Real Filter Topology

/-! ## Definitions 1 to 5: darga, `T(n)`, the `σ`-basis, the pencil, roots of unity -/

/-- Definition 1: the darga `dg(p) = r + s` of `p = a_r x^r + ⋯ + a_s x^s`, `a_r, a_s ≠ 0`. -/
def darga (p : ℝ[X]) : ℕ := p.natTrailingDegree + p.natDegree

/-- Definition 2: `T(n) = {∑_{j=1}^{n-1} p_j x^j : p_j = p_{n-j} (1 ≤ j ≤ n - 1)}`. -/
def Tspace (n : ℕ) : Set ℝ[X] :=
  {p | (∀ j : ℕ, (j = 0 ∨ n ≤ j) → p.coeff j = 0) ∧
    ∀ j : ℕ, 1 ≤ j → j < n → p.coeff j = p.coeff (n - j)}

/-- Definition 2: the `σ`-basis element `σ_{n,j}(x) = x^j + x^{n-j}`. -/
def sigmaBasis (n j : ℕ) : ℝ[X] := X ^ j + X ^ (n - j)

/-- Definition 2: `p = ∑_{j=1}^m p̃_j σ_{n,j}`, `m = ⌊n/2⌋`; the coordinate `c i` is `p̃_{i+1}`. -/
def ofCoeffs (n : ℕ) (c : Fin (n / 2) → ℝ) : ℝ[X] :=
  ∑ i : Fin (n / 2), C (c i) * sigmaBasis n (i.1 + 1)

/-- Definition 3: the pencil `p_α(x) = α(x^n + 1) + p(x)`. -/
def pencil (n : ℕ) (p : ℝ[X]) (α : ℝ) : ℝ[X] := C α * (X ^ n + 1) + p

/-- Definition 4: `θ_n = e^{2πi/n}`. -/
def theta (n : ℕ) : ℂ := Complex.exp (2 * (π : ℂ) * Complex.I / (n : ℂ))

/-- Definition 4: `U_n = {θ_n^r : 0 ≤ r < n}`, all `n`-th roots of unity. -/
def unityRoots (n : ℕ) : Set ℂ := {z | ∃ r : ℕ, r < n ∧ z = theta n ^ r}

/-- Definition 4: `V_n = {θ_n^r : 0 ≤ r ≤ m}`. -/
def upperRoots (n : ℕ) : Set ℂ := {z | ∃ r : ℕ, r ≤ n / 2 ∧ z = theta n ^ r}

/-- Definition 4: the cosine node `v_r = cos(2πr/n)`. -/
def cosNode (n r : ℕ) : ℝ := Real.cos (2 * π * r / n)

/-- Definition 5: all complex roots lie on the unit circle `|z| = 1`. -/
def CircleRooted (f : ℝ[X]) : Prop := ∀ z : ℂ, aeval z f = 0 → ‖z‖ = 1

/-! ## Definitions 6 to 9: interlace functionals, `il`, `cn`, `be`, `BE`, exactness -/

/-- Definition 6: the interlace functional `I_r(p) = -½ p(θ_n^r)` (real for `p ∈ T(n)`). -/
def interlaceFun (n r : ℕ) (p : ℝ[X]) : ℝ := -(1 / 2) * (aeval (theta n ^ r) p).re

/-- Definition 6: the interlace number `il(p) = max_{0 ≤ r ≤ m} I_r(p)`. -/
def il (n : ℕ) (p : ℝ[X]) : ℝ :=
  (Finset.range (n / 2 + 1)).sup' Finset.nonempty_range_add_one (fun r => interlaceFun n r p)

/-- Definition 6 (M-R's sectors): the open angular sector between the half-lines through
`θ_n^r` and `θ_n^{r+1}`. -/
def sector (n r : ℕ) : Set ℂ :=
  {z | ∃ t : ℝ, 0 < t ∧ ∃ φ ∈ Set.Ioo (2 * π * r / n) (2 * π * (r + 1) / n),
    z = (t : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)}

open scoped Classical in
/-- Definition 6 (M-R): `f` strictly angle-interlaces `U_n`: it has one root (counted with
multiplicity) in each of the `n` open sectors cut out by the half-lines through `U_n`. -/
def StrictlyAngleInterlaces (n : ℕ) (f : ℝ[X]) : Prop :=
  f ≠ 0 ∧ ∀ r : ℕ, r < n →
    Multiset.countP (fun z => z ∈ sector n r) (f.map (algebraMap ℝ ℂ)).roots = 1

/-- Definition 7: `ω` is an interlace certificate of `p`: `ω ∈ U_n` and `-½ p(ω) = il(p)`. -/
def IsInterlaceCert (n : ℕ) (p : ℝ[X]) (ω : ℂ) : Prop :=
  ω ∈ unityRoots n ∧ -(1 / 2) * aeval ω p = ((il n p : ℝ) : ℂ)

/-- Definition 8: `cn(p) = inf {β > 0 : p_α is circle-rooted for all α ≥ β}`. -/
def cn (n : ℕ) (p : ℝ[X]) : ℝ :=
  sInf {β : ℝ | 0 < β ∧ ∀ α : ℝ, β ≤ α → CircleRooted (pencil n p α)}

/-- Definition 8: the bounding error `be(p) = il(p) / cn(p) - 1`. -/
def be (n : ℕ) (p : ℝ[X]) : ℝ := il n p / cn n p - 1

/-- Definition 8: the values `{be(p) : p ∈ T(n) \ {0}}`. -/
def beSet (n : ℕ) : Set ℝ := {b | ∃ p ∈ Tspace n, p ≠ 0 ∧ be n p = b}

/-- Definition 8: `BE(n) = sup {be(p) : p ∈ T(n) \ {0}}`. -/
def BE (n : ℕ) : ℝ := sSup (beSet n)

/-- Definition 8: `E(n) = {p ∈ T(n) : cn(p) = il(p)}`, the exact polynomials. -/
def exactSet (n : ℕ) : Set ℝ[X] := {p | p ∈ Tspace n ∧ cn n p = il n p}

/-- Definition 9: `I(p) = {α ∈ ℝ : p_α is circle-rooted}`. -/
def circleSet (n : ℕ) (p : ℝ[X]) : Set ℝ := {α | CircleRooted (pencil n p α)}

/-- The number of connected components of a subset (`⊤` when there are infinitely many). -/
def numComponents {Y : Type*} [TopologicalSpace Y] (s : Set Y) : ℕ∞ :=
  (connectedComponentIn s '' s).encard

/-- Theorem I.1: `S_n(x) = ∑_{j=1}^{n-1} sin(jπ/n) x^j`. -/
def sinePoly (n : ℕ) : ℝ[X] := ∑ j ∈ Finset.Ioo 0 n, C (Real.sin (j * π / n)) * X ^ j

/-- Corollary I.2: `T_cop(n) = {p ∈ T(n) \ {0} : gcd(p(x), (x^n + 1)/(x + 1)^{n mod 2}) = 1}`. -/
def coprimeSet (n : ℕ) : Set ℝ[X] :=
  {p | p ∈ Tspace n ∧ p ≠ 0 ∧ gcd p ((X ^ n + 1) / (X + 1) ^ (n % 2)) = 1}

/-- A polynomial with rational coefficients (`p ∈ ℚ[x]`). -/
def IsRatPoly (p : ℝ[X]) : Prop := ∀ j : ℕ, ∃ q : ℚ, p.coeff j = q

/-! ## Definitions 10 to 12: the fan of interlace certificates, `H_r`, the cube and `Φ` -/

/-- Definition 10: `Î* = {p ∈ T(n) : il(p) ≤ 1}`. -/
def Istar (n : ℕ) : Set ℝ[X] := {p | p ∈ Tspace n ∧ il n p ≤ 1}

/-- `∂Î*`, the boundary of `Î*` in `T(n) ≅ ℝ^m` (`σ`-coordinates). -/
def IstarBdry (n : ℕ) : Set ℝ[X] := ofCoeffs n '' frontier (ofCoeffs n ⁻¹' Istar n)

/-- Definition 10: the cone `C_j = {p ∈ T(n) : I_j(p) = il(p)}`. -/
def certCone (n j : ℕ) : Set ℝ[X] := {p | p ∈ Tspace n ∧ interlaceFun n j p = il n p}

/-- Definition 10: `C_{n/2}`, the cone at `r = n/2` for even `n`, and `∅` for odd `n`. -/
def certConeHalf (n : ℕ) : Set ℝ[X] := {p | Even n ∧ p ∈ certCone n (n / 2)}

/-- Definition 10: the face `F_A = ⋂_{r ∈ A} C_r`. -/
def foicFace (n : ℕ) (A : Finset ℕ) : Set ℝ[X] := {p | p ∈ Tspace n ∧ ∀ r ∈ A, p ∈ certCone n r}

/-- `F` is a face `F_A` of the fan, `A ⊆ {0, …, m}` nonempty. -/
def IsFoicFace (n : ℕ) (F : Set ℝ[X]) : Prop :=
  ∃ A : Finset ℕ, A.Nonempty ∧ A ⊆ Finset.range (n / 2 + 1) ∧ F = foicFace n A

/-- `F` contains a nonzero rational exact polynomial. -/
def HasRatExact (n : ℕ) (F : Set ℝ[X]) : Prop :=
  ∃ p ∈ F, p ≠ 0 ∧ IsRatPoly p ∧ p ∈ exactSet n

/-- A minimal face of the fan (under inclusion) containing a nonzero rational exact polynomial. -/
def IsMinRatExactFace (n : ℕ) (F : Set ℝ[X]) : Prop :=
  IsFoicFace n F ∧ HasRatExact n F ∧
    ∀ F' : Set ℝ[X], IsFoicFace n F' → F' ⊆ F → HasRatExact n F' → F' = F

/-- Definition 11: `H_r = {∑ p̃_j σ_{n,j} : ∑_j p̃_j (n - 2j) sin(2πrj/n) = 0}`. -/
def hyperplaneH (n r : ℕ) : Set ℝ[X] :=
  {p | ∃ c : Fin (n / 2) → ℝ, p = ofCoeffs n c ∧
    ∑ i : Fin (n / 2), c i * ((n : ℝ) - 2 * ((i.1 : ℝ) + 1)) *
      Real.sin (2 * π * r * ((i.1 : ℝ) + 1) / n) = 0}

/-- Definition 12: `B_m = ∏_{k=1}^m [v_{m-k+1}, v_{m-k}]`; coordinate `u i` is `u_{i+1}`. -/
def cubeB (n : ℕ) : Set (Fin (n / 2) → ℝ) :=
  {u | ∀ i : Fin (n / 2), cosNode n (n / 2 - i.1) ≤ u i ∧ u i ≤ cosNode n (n / 2 - i.1 - 1)}

/-- Definition 12: `Φ(u) = (x + 1)^{n mod 2} ∏_{k=1}^m (x^2 - 2u_k x + 1) - (x^n + 1)`. -/
def Phi (n : ℕ) (u : Fin (n / 2) → ℝ) : ℝ[X] :=
  (X + 1) ^ (n % 2) * ∏ i : Fin (n / 2), (X ^ 2 - C (2 * u i) * X + 1) - (X ^ n + 1)

/-- Definition 12: the face `F_m = {u_m = 1}` of `B_m`. -/
def faceFm (n : ℕ) : Set (Fin (n / 2) → ℝ) :=
  {u | u ∈ cubeB n ∧ ∃ i : Fin (n / 2), i.1 + 1 = n / 2 ∧ u i = 1}

/-- Definition 12: the face `F_0 = {u_1 = -1}` of `B_m`. -/
def faceF0 (n : ℕ) : Set (Fin (n / 2) → ℝ) :=
  {u | u ∈ cubeB n ∧ ∃ i : Fin (n / 2), i.1 = 0 ∧ u i = -1}

/-- Definition 12: the ridge `R_k = {u_k = u_{k+1} = v_{m-k}}` of `B_m`, `1 ≤ k ≤ m - 1`. -/
def ridgeR (n k : ℕ) : Set (Fin (n / 2) → ℝ) :=
  {u | u ∈ cubeB n ∧ ∀ i : Fin (n / 2), (i.1 + 1 = k ∨ i.1 = k) → u i = cosNode n (n / 2 - k)}

/-- `E(n) \ {0}` in the `σ`-coordinates. -/
def exactPunct (n : ℕ) : Set (Fin (n / 2) → ℝ) := ofCoeffs n ⁻¹' (exactSet n \ {0})

/-- `E(n) ∩ C_j \ {0}` in the `σ`-coordinates. -/
def exactConePunct (n j : ℕ) : Set (Fin (n / 2) → ℝ) :=
  ofCoeffs n ⁻¹' ((exactSet n ∩ certCone n j) \ {0})

/-! ## Definition 13: independence complexes of paths, spheres, joins and wedges -/

open scoped Classical in
/-- The geometric realization of a finite abstract simplicial complex with faces `K` on the
vertex set `V`: the points of the standard simplex in `V → ℝ` whose support is a face. -/
def realization (V : Type*) [Fintype V] (K : Finset V → Prop) : Set (V → ℝ) :=
  {x | (∀ w : V, 0 ≤ x w) ∧ ∑ w : V, x w = 1 ∧ K (Finset.univ.filter fun w => x w ≠ 0)}

/-- The independence complex `Ind(G)`: its faces are the nonempty independent sets of `G`. -/
def indComplex {V : Type*} (G : SimpleGraph V) (s : Finset V) : Prop :=
  s.Nonempty ∧ G.IsIndepSet (s : Set V)

/-- Definition 13: `Ind(P_t)`, `P_t` the path graph on `t` vertices, realized (`Ind(P_0) = ∅`). -/
def indPath (t : ℕ) : Set (Fin t → ℝ) :=
  realization (Fin t) (indComplex (SimpleGraph.pathGraph t))

/-- Definition 13: the join `Ind(P_a) * Ind(P_b)`, realized as the independence complex of the
disjoint union `P_a ⊔ P_b` (the simplicial join; `X * ∅ = X`). -/
def indPathJoin (a b : ℕ) : Set (Fin a ⊕ Fin b → ℝ) :=
  realization (Fin a ⊕ Fin b)
    (indComplex (SimpleGraph.sum (SimpleGraph.pathGraph a) (SimpleGraph.pathGraph b)))

/-- The sphere `S^d ⊂ ℝ^{d+1}`. -/
def sphereS (d : ℕ) : Set (EuclideanSpace ℝ (Fin (d + 1))) := Metric.sphere 0 1

/-- The wedge `S^d ∨ S^d`: two unit spheres in `ℝ^{d+1}` touching at the origin. -/
def wedgeS (d : ℕ) : Set (EuclideanSpace ℝ (Fin (d + 1))) :=
  Metric.sphere (EuclideanSpace.single 0 1) 1 ∪ Metric.sphere (-EuclideanSpace.single 0 1) 1

/-- Theorem II.3(a): `N(n) = n/2 + 1` for even `n` and `(n - 1)/2` for odd `n`. -/
def numN (n : ℕ) : ℕ := if Even n then n / 2 + 1 else (n - 1) / 2

/-- Theorem II.3(b): `L = k - 1` (`n` even) or `k - 2` (`n` odd), with `k = m - j`. -/
def numL (n j : ℕ) : ℤ := if Even n then ((n / 2 - j : ℕ) : ℤ) - 1 else ((n / 2 - j : ℕ) : ℤ) - 2

/-- Theorem II.3(b): the wedge case `j ≡ 1`, `L ≡ 0 (mod 3)`, `d = (j - 1 + L)/3 ≥ 1`. -/
def WedgeCase (n j : ℕ) : Prop :=
  1 ≤ j ∧ j < n / 2 ∧ j % 3 = 1 ∧ numL n j % 3 = 0 ∧ 1 ≤ ((j : ℤ) - 1 + numL n j) / 3

/-- Theorem II.3(b): the dimension `d = (j - 1 + L)/3` of the wedge case. -/
def wedgeDim (n j : ℕ) : ℕ := (((j : ℤ) - 1 + numL n j) / 3).toNat

/-- Theorem II.3(b): the `11` pairs `(n, j)` where `E(n) ∩ C_j \ {0}` is not path-connected. -/
def badPairs : Finset (ℕ × ℕ) :=
  {(3, 1), (4, 1), (5, 1), (6, 1), (6, 2), (7, 1), (7, 2), (7, 3), (9, 1), (9, 2), (9, 4)}

/-- Theorem II.3(c): `p = aσ_{6,1} + bσ_{6,2} + c x^3`. -/
def poly6 (a b c : ℝ) : ℝ[X] := C a * (X ^ 5 + X) + C b * (X ^ 4 + X ^ 2) + C c * X ^ 3

/-- Theorem II.3(c): the triangle `Δ = {3a + b ≥ -4, b ≤ 2, a ≤ b}`. -/
def triangle6 : Set (ℝ × ℝ) := {x | -4 ≤ 3 * x.1 + x.2 ∧ x.2 ≤ 2 ∧ x.1 ≤ x.2}

/-- Theorem II.3(c): the tripod, the edges `I_0 = 1` and `I_3 = 1` of `Δ` and the segment
`2a + b = 0` from `(-1, 2)` to `(0, 0)`. -/
def tripod6 : Set (ℝ × ℝ) :=
  segment ℝ ((-2 : ℝ), (2 : ℝ)) ((-1 : ℝ), (-1 : ℝ)) ∪
    segment ℝ ((-1 : ℝ), (-1 : ℝ)) ((2 : ℝ), (2 : ℝ)) ∪
    segment ℝ ((-1 : ℝ), (2 : ℝ)) ((0 : ℝ), (0 : ℝ))

/-! ## Theorem II.4(b): the explicit families -/

/-- The `r`, `1 ≤ r ≤ m - 1`, for which `θ_n^r` has multiplicative order `d`. -/
def orderSet (n d : ℕ) : Finset ℕ := (Finset.Ico 1 (n / 2)).filter fun r => n / Nat.gcd n r = d

/-- The slots taken by the double factors: `u_{m-r} = u_{m-r+1} = v_r` (zero-based
`m - r - 1`, `m - r`). -/
def takenSlots (n d : ℕ) : Finset ℕ := (orderSet n d).biUnion fun r => {n / 2 - r - 1, n / 2 - r}

/-- A point of the family: `Φ_d(x)^2` put into `p_1(x)` and arbitrary rational
`u_i ∈ (v_{m-i+1}, v_{m-i})` on the remaining slots. -/
def IsFamilyPoint (n d : ℕ) (u : Fin (n / 2) → ℝ) : Prop :=
  (∀ r ∈ orderSet n d, ∀ i : Fin (n / 2), (i.1 + r + 1 = n / 2 ∨ i.1 + r = n / 2) →
    u i = cosNode n r) ∧
  ∀ i : Fin (n / 2), i.1 ∉ takenSlots n d →
    (∃ q : ℚ, u i = q) ∧ cosNode n (n / 2 - i.1) < u i ∧ u i < cosNode n (n / 2 - i.1 - 1)

/-- Theorem II.4(b): `p(x) = -(x^7 + x) + 3(x^5 + x^3) + 5x^4`. -/
def poly8 : ℝ[X] := -(X ^ 7 + X) + C 3 * (X ^ 5 + X ^ 3) + C 5 * X ^ 4

/-! ## Definitions 15 and 16: trimmed gcd polynomials and cotangent sums -/

/-- Definition 15: `gcd_n^(k)(x) = ∑_{j=0}^n gcd(n, j)^k x^j`. -/
def gcdPoly (n k : ℕ) : ℝ[X] := ∑ j ∈ Finset.range (n + 1), C ((Nat.gcd n j : ℝ) ^ k) * X ^ j

/-- Definition 15: `trim` at darga `n` keeps the coefficients of `x^1, …, x^{n-1}`. -/
def trimPoly (n : ℕ) (f : ℝ[X]) : ℝ[X] := ∑ j ∈ Finset.Ioo 0 n, C (f.coeff j) * X ^ j

/-- Definition 15: `tgcd_n^(k) = trim(gcd_n^(k))`. -/
def tgcd (n k : ℕ) : ℝ[X] := trimPoly n (gcdPoly n k)

/-- Definition 15: Jordan's totient `J_k(n) = n^k ∏_{prime q ∣ n} (1 - q^{-k})`. -/
def jordan (k n : ℕ) : ℝ := (n : ℝ) ^ k * ∏ q ∈ n.primeFactors, (1 - ((q : ℝ) ^ k)⁻¹)

/-- Definition 16: `H_n^(k)(θ) = ∑_{d ∣ n, d < n} J_k(d) cot(dθ/2)`. -/
def cotSum (n k : ℕ) (θ : ℝ) : ℝ := ∑ d ∈ n.properDivisors, jordan k d * Real.cot (d * θ / 2)

/-- Definition 16: `P_α(θ) = e^{-inθ/2} p_α(e^{iθ})`, `p_α = α(x^n + 1) + tgcd_n^(k)` (real). -/
def pencilTrig (n k : ℕ) (α θ : ℝ) : ℝ :=
  (Complex.exp (-((n : ℂ) * (θ : ℂ) / 2) * Complex.I) *
    aeval (Complex.exp ((θ : ℂ) * Complex.I)) (pencil n (tgcd n k) α)).re

/-- Definition 16: `δ_r = ½ sup_{u ∈ (-π/2, π/2)} (-1)^r P_{il_n^(k)}((2πr + 2u)/n) / cos u`,
in `[0, +∞]`. -/
def deltaR (n k r : ℕ) : EReal :=
  ⨆ u ∈ Set.Ioo (-(π / 2)) (π / 2),
    (((1 / 2) * ((-1 : ℝ) ^ r * pencilTrig n k (il n (tgcd n k)) ((2 * π * r + 2 * u) / n) /
      Real.cos u) : ℝ) : EReal)

/-- Theorem III.2(iii):
`δ_4 = ½ max_{u ∈ (-π/2, 0]} tan(u)(8/(3π + u) - cot((π - u)/4) - tan(u/2))`. -/
def deltaFour : ℝ :=
  (1 / 2) * sSup ((fun u : ℝ => Real.tan u * (8 / (3 * π + u) - Real.cot ((π - u) / 4) -
    Real.tan (u / 2))) '' Set.Ioc (-(π / 2)) 0)

/-- Theorem III.2(iii): `c_4 = δ_4 / (1 - δ_4)`. -/
def cFour : ℝ := deltaFour / (1 - deltaFour)

/-! ## Claims made in the Definitions section -/

/-- Definition 2: `T(n)` is the set of trim palindromic polynomials of darga `n`, with `0`. -/
theorem def_Tspace_trim_palindromic (n : ℕ) (hn : 2 ≤ n) (p : ℝ[X]) :
    p ∈ Tspace n ↔ p = 0 ∨ (darga p = n ∧ (∀ j : ℕ, j ≤ n → p.coeff j = p.coeff (n - j)) ∧
      p.coeff 0 = 0 ∧ p.coeff n = 0) := by
  sorry

/-- Definition 2: `T(n) ≅ ℝ^m`, `p = ∑ p̃_j σ_{n,j}` uniquely, and `σ_{n,m} = 2x^m` for
`n = 2m`. -/
theorem def_Tspace_sigma_basis (n : ℕ) (hn : 2 ≤ n) :
    Set.BijOn (ofCoeffs n) Set.univ (Tspace n) ∧
      (Even n → sigmaBasis n (n / 2) = C 2 * X ^ (n / 2)) := by
  sorry

/-- Definition 4 & 12: `V_n = U_n ∩ {Im z ≥ 0}`, `1 = v_0 > v_1 > ⋯ > v_m ≥ -1`, `v_m = -1`
iff `n` is even, and `B_m ⊂ [-1, 1]^m`. -/
theorem def_roots_nodes (n : ℕ) (hn : 2 ≤ n) :
    upperRoots n = unityRoots n ∩ {z : ℂ | 0 ≤ z.im} ∧ cosNode n 0 = 1 ∧
      (∀ r : ℕ, r < n / 2 → cosNode n (r + 1) < cosNode n r) ∧ -1 ≤ cosNode n (n / 2) ∧
      (cosNode n (n / 2) = -1 ↔ Even n) ∧
      cubeB n ⊆ {u | ∀ i : Fin (n / 2), -1 ≤ u i ∧ u i ≤ 1} := by
  sorry

/-- Definition 5: for `α ≠ 0`, `p_α` has degree `n`. -/
theorem def_pencil_degree (n : ℕ) (hn : 2 ≤ n) (p : ℝ[X]) (hp : p ∈ Tspace n) (α : ℝ)
    (hα : α ≠ 0) : (pencil n p α).natDegree = n := by
  sorry

/-- Definition 6: `I_r(p)` is real for `p ∈ T(n)`, and
`il(p) = ½ max_{ω ∈ U_n} (-p(ω))`. -/
theorem def_il_unity (n : ℕ) (hn : 2 ≤ n) (p : ℝ[X]) (hp : p ∈ Tspace n) :
    (∀ r : ℕ, (aeval (theta n ^ r) p).im = 0) ∧
      IsGreatest {x : ℝ | ∃ ω ∈ unityRoots n, x = (1 / 2) * (-(aeval ω p).re)} (il n p) := by
  sorry

/-- Definition 6 (M-R Theorem 4.2, the interlace formula): for `p ≠ 0`, `il(p)` is
`inf {α > 0 : p_α strictly angle-interlaces U_n}`. -/
theorem def_il_interlace_formula (n : ℕ) (hn : 2 ≤ n) (p : ℝ[X]) (hp : p ∈ Tspace n)
    (hp0 : p ≠ 0) :
    IsGLB {α : ℝ | 0 < α ∧ StrictlyAngleInterlaces n (pencil n p α)} (il n p) := by
  sorry

/-- Definition 8: `cn(0) = 0 = il(0)`, `0 < cn(p) ≤ il(p)` and `be(p) ≥ 0` for `p ≠ 0`, and
`E(n)` is a cone containing `0`. -/
theorem def_cn_il_be (n : ℕ) (hn : 2 ≤ n) :
    cn n 0 = 0 ∧ il n 0 = 0 ∧
      (∀ p ∈ Tspace n, p ≠ 0 → 0 < cn n p ∧ cn n p ≤ il n p ∧ 0 ≤ be n p) ∧
      (0 : ℝ[X]) ∈ exactSet n ∧ ∀ p ∈ exactSet n, ∀ c : ℝ, 0 < c → C c * p ∈ exactSet n := by
  sorry

/-- Definition 13 (Lemma II.4.1): `Ind(P_0) = ∅`, `Ind(P_t) ≃ pt` for `t ≡ 1 (mod 3)` and
`Ind(P_t) ≃ S^{⌊(t+1)/3⌋ - 1}` for `t ≡ 0, 2 (mod 3)`, `t ≥ 2`. -/
theorem def_indPath_homotopy_type (t : ℕ) :
    indPath 0 = ∅ ∧
      (t % 3 = 1 → Nonempty (ContinuousMap.HomotopyEquiv (indPath t) Unit)) ∧
      ((t % 3 = 0 ∨ t % 3 = 2) → 2 ≤ t →
        Nonempty (ContinuousMap.HomotopyEquiv (indPath t) (sphereS ((t + 1) / 3 - 1)))) := by
  sorry

/-- Definition 15: `tgcd_n^(k) = ∑_{j=1}^{n-1} gcd(n, j)^k x^j ∈ T(n) ∩ ℤ[x]`, and
`J_1 = φ`. -/
theorem def_tgcd (n k : ℕ) (hn : 2 ≤ n) :
    tgcd n k = ∑ j ∈ Finset.Ioo 0 n, C ((Nat.gcd n j : ℝ) ^ k) * X ^ j ∧ tgcd n k ∈ Tspace n ∧
      (∀ j : ℕ, ∃ z : ℤ, (tgcd n k).coeff j = z) ∧ ∀ m : ℕ, jordan 1 m = (m.totient : ℝ) := by
  sorry

/-- Definition 16: `P_α(θ)` is real, and `δ_r ∈ [0, +∞]`. -/
theorem def_pencilTrig_delta (n k : ℕ) (hn : 3 ≤ n) (hk : 1 ≤ k) :
    (∀ α θ : ℝ, (Complex.exp (-((n : ℂ) * (θ : ℂ) / 2) * Complex.I) *
      aeval (Complex.exp ((θ : ℂ) * Complex.I)) (pencil n (tgcd n k) α)).im = 0) ∧
      ∀ r : ℕ, r < n → 0 ≤ deltaR n k r := by
  sorry

/-! ## Part I: Problems 2 and 10 -/

/-- Theorem I.1: for `n ≥ 3`,
`BE(n) = (1 + cos(2π/n))/(cos(π/n) - cos(2π/n)) = cos²(π/n)/(sin(3π/(2n)) sin(π/(2n)))`,
and the supremum is attained. -/
theorem thm_I_1_value (n : ℕ) (hn : 3 ≤ n) :
    BE n = (1 + Real.cos (2 * π / n)) / (Real.cos (π / n) - Real.cos (2 * π / n)) ∧
      BE n = Real.cos (π / n) ^ 2 / (Real.sin (3 * π / (2 * n)) * Real.sin (π / (2 * n))) ∧
      IsGreatest (beSet n) (BE n) := by
  sorry

/-- Theorem I.1: `S_n ∈ T(n) \ {0}` attains `BE(n)`, with `cn(S_n) = ½ tan(π/(2n))` and
`il(S_n) = sin(π/n)/(2(cos(π/n) - cos(2π/n)))`. -/
theorem thm_I_1_attained (n : ℕ) (hn : 3 ≤ n) :
    sinePoly n ∈ Tspace n ∧ sinePoly n ≠ 0 ∧ be n (sinePoly n) = BE n ∧
      IsGreatest (beSet n) (BE n) ∧
      cn n (sinePoly n) = (1 / 2) * Real.tan (π / (2 * n)) ∧
      il n (sinePoly n) = Real.sin (π / n) / (2 * (Real.cos (π / n) - Real.cos (2 * π / n))) := by
  sorry

/-- Theorem I.1: up to a positive scalar, the maximizers of `be` on `T(n) \ {0}` are exactly
`S_n(x)` for odd `n ≥ 3`, and `S_n(x)` and `S_n(-x)` for even `n ≥ 4`. -/
theorem thm_I_1_maximizers (n : ℕ) (hn : 3 ≤ n) (p : ℝ[X]) (hp : p ∈ Tspace n) (hp0 : p ≠ 0) :
    be n p = BE n ↔ ∃ c : ℝ, 0 < c ∧
      (p = C c * sinePoly n ∨ (Even n ∧ p = C c * (sinePoly n).comp (-X))) := by
  sorry

/-- Theorem I.1: `BE(n) = 4n²/(3π²) - 7/9 + O(1/n²)` as `n → ∞`. -/
theorem thm_I_1_asymptotic :
    Asymptotics.IsBigO atTop (fun n : ℕ => BE n - (4 / (3 * π ^ 2) * (n : ℝ) ^ 2 - 7 / 9))
      (fun n : ℕ => ((n : ℝ) ^ 2)⁻¹) := by
  sorry

/-- Theorem I.1: `BE(2) = 0`. -/
theorem thm_I_1_two : IsLUB (beSet 2) 0 ∧ BE 2 = 0 := by
  sorry

/-- Theorem I.1: `BE(n)` grows quadratically in `n`, so it is not close to linear. -/
theorem thm_I_1_growth :
    Asymptotics.IsTheta atTop (fun n : ℕ => BE n) (fun n : ℕ => (n : ℝ) ^ 2) ∧
      ¬ Asymptotics.IsBigO atTop (fun n : ℕ => BE n) (fun n : ℕ => (n : ℝ)) := by
  sorry

/-- Corollary I.1, `n = 4`: `BE(4) = √2` is attained by `p = √2(x³ + x) + 2x² = 2S_4(x)`, with
`gcd(p, x⁴ + 1) = x² + √2x + 1`, `cn(p) = √2 - 1`, `il(p) = 1` and `be(p) = √2`. -/
theorem cor_I_1_four :
    BE 4 = Real.sqrt 2 ∧ IsGreatest (beSet 4) (Real.sqrt 2) ∧
      C (Real.sqrt 2) * (X ^ 3 + X) + C 2 * X ^ 2 = C 2 * sinePoly 4 ∧
      C (Real.sqrt 2) * (X ^ 3 + X) + C 2 * X ^ 2 ∈ Tspace 4 ∧
      gcd (C (Real.sqrt 2) * (X ^ 3 + X) + C 2 * X ^ 2) (X ^ 4 + 1) =
        X ^ 2 + C (Real.sqrt 2) * X + 1 ∧
      cn 4 (C (Real.sqrt 2) * (X ^ 3 + X) + C 2 * X ^ 2) = Real.sqrt 2 - 1 ∧
      il 4 (C (Real.sqrt 2) * (X ^ 3 + X) + C 2 * X ^ 2) = 1 ∧
      be 4 (C (Real.sqrt 2) * (X ^ 3 + X) + C 2 * X ^ 2) = Real.sqrt 2 := by
  sorry

/-- Corollary I.1, `n = 5`: `BE(5) = (3 + √5)/2` is attained by
`p = ((√5 - 1)/2)(x⁴ + x) + (x³ + x²)`, a positive multiple of `S_5(x)`, with
`gcd(p, x⁵ + 1) = (x + 1)(x² + ((√5 - 1)/2)x + 1)`, `cn(p) = (3√5 - 5)/10`,
`il(p) = (√5 - 1)/2` and `be(p) = (3 + √5)/2`. -/
theorem cor_I_1_five :
    BE 5 = (3 + Real.sqrt 5) / 2 ∧ IsGreatest (beSet 5) ((3 + Real.sqrt 5) / 2) ∧
      (∃ c : ℝ, 0 < c ∧
        C ((Real.sqrt 5 - 1) / 2) * (X ^ 4 + X) + (X ^ 3 + X ^ 2) = C c * sinePoly 5) ∧
      C ((Real.sqrt 5 - 1) / 2) * (X ^ 4 + X) + (X ^ 3 + X ^ 2) ∈ Tspace 5 ∧
      gcd (C ((Real.sqrt 5 - 1) / 2) * (X ^ 4 + X) + (X ^ 3 + X ^ 2)) (X ^ 5 + 1) =
        (X + 1) * (X ^ 2 + C ((Real.sqrt 5 - 1) / 2) * X + 1) ∧
      cn 5 (C ((Real.sqrt 5 - 1) / 2) * (X ^ 4 + X) + (X ^ 3 + X ^ 2)) =
        (3 * Real.sqrt 5 - 5) / 10 ∧
      il 5 (C ((Real.sqrt 5 - 1) / 2) * (X ^ 4 + X) + (X ^ 3 + X ^ 2)) = (Real.sqrt 5 - 1) / 2 ∧
      be 5 (C ((Real.sqrt 5 - 1) / 2) * (X ^ 4 + X) + (X ^ 3 + X ^ 2)) =
        (3 + Real.sqrt 5) / 2 := by
  sorry

/-- Corollary I.2: for `n ≥ 4`, `be(p) < BE(n)` on `T_cop(n)`, and
`sup_{p ∈ T_cop(n)} be(p) = BE(n)`. -/
theorem cor_I_2 (n : ℕ) (hn : 4 ≤ n) :
    (∀ p ∈ coprimeSet n, be n p < BE n) ∧ IsLUB (be n '' coprimeSet n) (BE n) := by
  sorry

/-- Corollary I.3: `BE(n) < BE(n + 1)` for every `n ≥ 2`. -/
theorem cor_I_3 (n : ℕ) (hn : 2 ≤ n) : BE n < BE (n + 1) := by
  sorry

/-- Theorem I.2, item 1: `I(p)` is a union of at most `m + 1` pairwise disjoint closed
intervals (its connected components), and `I⁺(p)` has at most `m` connected components. -/
theorem thm_I_2_upper (n : ℕ) (hn : 2 ≤ n) (p : ℝ[X]) (hp : p ∈ Tspace n) (hp0 : p ≠ 0) :
    numComponents (circleSet n p) ≤ ((n / 2 + 1 : ℕ) : ℕ∞) ∧
      (∀ α ∈ circleSet n p, IsClosed (connectedComponentIn (circleSet n p) α)) ∧
      numComponents (circleSet n p ∩ Set.Ioi 0) ≤ ((n / 2 : ℕ) : ℕ∞) := by
  sorry

/-- Theorem I.2, item 2: some `p ∈ T(n) \ {0}` has exactly `m + 1` components of `I(p)` and
`m` of `I⁺(p)`, and such a `p` can be chosen in `T(n) ∩ ℤ[x]`. -/
theorem thm_I_2_sharp (n : ℕ) (hn : 2 ≤ n) :
    (∃ p ∈ Tspace n, p ≠ 0 ∧ numComponents (circleSet n p) = ((n / 2 + 1 : ℕ) : ℕ∞) ∧
      numComponents (circleSet n p ∩ Set.Ioi 0) = ((n / 2 : ℕ) : ℕ∞)) ∧
    ∃ p ∈ Tspace n, p ≠ 0 ∧ (∀ j : ℕ, ∃ z : ℤ, p.coeff j = z) ∧
      numComponents (circleSet n p) = ((n / 2 + 1 : ℕ) : ℕ∞) ∧
      numComponents (circleSet n p ∩ Set.Ioi 0) = ((n / 2 : ℕ) : ℕ∞) := by
  sorry

/-- Theorem I.2, item 2: for `n ∈ {2, 3}` every `p ∈ T(n) \ {0}` has `2` components of `I(p)`
and `1` of `I⁺(p)`. -/
theorem thm_I_2_small (n : ℕ) (hn : n = 2 ∨ n = 3) (p : ℝ[X]) (hp : p ∈ Tspace n)
    (hp0 : p ≠ 0) :
    numComponents (circleSet n p) = 2 ∧ numComponents (circleSet n p ∩ Set.Ioi 0) = 1 := by
  sorry

/-! ## Part II: Problems 1 and 4, and the non-exactness half of Problem 8 -/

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
  sorry

/-- Theorem II.2(a): `p ∈ T(n) \ {0}` is exact iff some interlace certificate `ω ∈ U_n` is a
double root of `p_{il(p)}`; every multiple root of `p_{il(p)}` lies in `U_n`, is an interlace
certificate, and has multiplicity exactly `2`. -/
theorem thm_II_2_a (n : ℕ) (hn : 2 ≤ n) (p : ℝ[X]) (hp : p ∈ Tspace n) (hp0 : p ≠ 0) :
    (p ∈ exactSet n ↔ ∃ ω : ℂ, IsInterlaceCert n p ω ∧
      rootMultiplicity ω ((pencil n p (il n p)).map (algebraMap ℝ ℂ)) = 2) ∧
    ∀ z : ℂ, 2 ≤ rootMultiplicity z ((pencil n p (il n p)).map (algebraMap ℝ ℂ)) →
      z ∈ unityRoots n ∧ IsInterlaceCert n p z ∧
        rootMultiplicity z ((pencil n p (il n p)).map (algebraMap ℝ ℂ)) = 2 := by
  sorry

/-- Theorem II.2(a), remark on M-R p. 39: `E(n) ∩ C_j` is the union of the pieces
`C_j ∩ C_0`, `C_j ∩ C_{n/2}` and `C_j ∩ C_r ∩ H_r` (`1 ≤ r ≤ m - 1`), every nonzero point of
which carries a double interlace certificate. -/
theorem thm_II_2_a_cones (n : ℕ) (hn : 2 ≤ n) (j : ℕ) (_hj : j ≤ n / 2) :
    exactSet n ∩ certCone n j = (certCone n j ∩ certCone n 0) ∪ (certCone n j ∩ certConeHalf n) ∪
      (⋃ r ∈ Finset.Ico 1 (n / 2), (certCone n j ∩ certCone n r ∩ hyperplaneH n r)) ∧
    ∀ p ∈ exactSet n ∩ certCone n j, p ≠ 0 → ∃ ω : ℂ, IsInterlaceCert n p ω ∧
      rootMultiplicity ω ((pencil n p (il n p)).map (algebraMap ℝ ℂ)) = 2 := by
  sorry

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
  sorry

/-- Theorem II.3(a): `E(n) \ {0} ≃ Ind(P_{N(n)})`, that is `≃ pt` if `N(n) ≡ 1 (mod 3)` and
`≃ S^{⌊(N(n)+1)/3⌋ - 1}` otherwise. -/
theorem thm_II_3_a (n : ℕ) (hn : 2 ≤ n) :
    Nonempty (ContinuousMap.HomotopyEquiv (exactPunct n) (indPath (numN n))) ∧
      (numN n % 3 = 1 → Nonempty (ContinuousMap.HomotopyEquiv (exactPunct n) Unit)) ∧
      (numN n % 3 ≠ 1 →
        Nonempty
          (ContinuousMap.HomotopyEquiv (exactPunct n) (sphereS ((numN n + 1) / 3 - 1)))) := by
  sorry

/-- Theorem II.3(a): `E(n) \ {0}` is path-connected for `n ∈ {3, 6}` and every `n ≥ 8`, and it
is disconnected (homotopy type `S^0`, two contractible components) iff `n ∈ {2, 4, 5, 7}`. -/
theorem thm_II_3_a_connected (n : ℕ) (hn : 2 ≤ n) :
    ((n = 3 ∨ n = 6 ∨ 8 ≤ n) → IsPathConnected (exactPunct n)) ∧
      (¬ IsConnected (exactPunct n) ↔ n ∈ ({2, 4, 5, 7} : Finset ℕ)) ∧
      (n ∈ ({2, 4, 5, 7} : Finset ℕ) →
        Nonempty (ContinuousMap.HomotopyEquiv (exactPunct n) (sphereS 0)) ∧
        numComponents (exactPunct n) = 2 ∧
        ∀ c ∈ exactPunct n, ContractibleSpace (connectedComponentIn (exactPunct n) c)) := by
  sorry

/-- Theorem II.3(b): `C_0 \ {0}`, and for even `n` also `C_m \ {0}`, are contained in `E(n)` and
contractible. -/
theorem thm_II_3_b_boundary_cones (n : ℕ) (hn : 2 ≤ n) :
    certCone n 0 \ {0} ⊆ exactSet n ∧
      ContractibleSpace (ofCoeffs n ⁻¹' (certCone n 0 \ {0})) ∧
      (Even n → certCone n (n / 2) \ {0} ⊆ exactSet n ∧
        ContractibleSpace (ofCoeffs n ⁻¹' (certCone n (n / 2) \ {0}))) := by
  sorry

/-- Theorem II.3(b): for odd `n = 2m + 1` and `j = m`, `E(n) ∩ C_m \ {0} ≃ Ind(P_{m-1})`. -/
theorem thm_II_3_b_odd_last (n : ℕ) (hn : 2 ≤ n) (hodd : Odd n) :
    Nonempty (ContinuousMap.HomotopyEquiv (exactConePunct n (n / 2)) (indPath (n / 2 - 1))) := by
  sorry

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
  sorry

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
      Nonempty (ContinuousMap.HomotopyEquiv (exactConePunct n j) (wedgeS (wedgeDim n j)))) := by
  sorry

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
        ContractibleSpace (connectedComponentIn (exactConePunct nj.1 nj.2) c) := by
  sorry

/-- Theorem II.3(c): for `n = 6`, `p = aσ_{6,1} + bσ_{6,2} + cx³` lies in `C_1 ∩ ∂Î*` iff
`c = 2 + a - b` and `(a, b) ∈ Δ`; there `p_1(x) = (x² - x + 1) q_4(x)` with
`q_4(e^{iθ}) = e^{2iθ} Q_2(cos θ)`, and `Disc_u(Q_2) = 4[(a - 1)² + 4(2 - b)]`. -/
theorem thm_II_3_c_param :
    (∀ a b c : ℝ, poly6 a b c ∈ certCone 6 1 ∩ IstarBdry 6 ↔ c = 2 + a - b ∧ (a, b) ∈ triangle6) ∧
    ∀ a b : ℝ, (a, b) ∈ triangle6 →
      (∃ q4 : ℝ[X], pencil 6 (poly6 a b (2 + a - b)) 1 = (X ^ 2 - X + 1) * q4 ∧
        ∀ θ : ℝ, aeval (Complex.exp ((θ : ℂ) * Complex.I)) q4 =
          Complex.exp (2 * (θ : ℂ) * Complex.I) *
            (((4 * Real.cos θ ^ 2 + 2 * (a + 1) * Real.cos θ + (a + b - 2)) : ℝ) : ℂ)) ∧
      discrim 4 (2 * (a + 1)) (a + b - 2) = 4 * ((a - 1) ^ 2 + 4 * (2 - b)) := by
  sorry

/-- Theorem II.3(c): `E(6) ∩ C_1 ∩ ∂Î*` is the union of the tripod and the isolated rational
point `(a, b, c) = (1, 2, 1)`, `p(x) = x⁵ + 2x⁴ + x³ + 2x² + x`; `E(6) ∩ C_2 ∩ ∂Î*` is its image
under `p(x) ↦ p(-x)`. -/
theorem thm_II_3_c_set :
    {ab : ℝ × ℝ | poly6 ab.1 ab.2 (2 + ab.1 - ab.2) ∈ exactSet 6 ∩ certCone 6 1 ∩ IstarBdry 6} =
      tripod6 ∪ {((1 : ℝ), (2 : ℝ))} ∧
    ((1 : ℝ), (2 : ℝ)) ∉ closure tripod6 ∧
    poly6 1 2 1 = X ^ 5 + C 2 * X ^ 4 + X ^ 3 + C 2 * X ^ 2 + X ∧
    (fun p : ℝ[X] => p.comp (-X)) '' (exactSet 6 ∩ certCone 6 1 ∩ IstarBdry 6) =
      exactSet 6 ∩ certCone 6 2 ∩ IstarBdry 6 := by
  sorry

/-- Theorem II.4(a): for every odd prime `q`, `E(q) ∩ ℚ[x] = C_0 ∩ ℚ[x]`; for `1 ≤ r ≤ m`, no
`C_0 ∩ C_r` contains a nonzero rational polynomial; `F_{0} = C_0` is the unique minimal face
containing a nonzero rational exact polynomial. -/
theorem thm_II_4_a (q : ℕ) (hq : q.Prime) (hodd : Odd q) :
    exactSet q ∩ {p | IsRatPoly p} = certCone q 0 ∩ {p | IsRatPoly p} ∧
      (∀ r : ℕ, 1 ≤ r → r ≤ q / 2 → ∀ p ∈ certCone q 0 ∩ certCone q r, IsRatPoly p → p = 0) ∧
      ∀ F : Set ℝ[X], IsMinRatExactFace q F ↔ F = certCone q 0 := by
  sorry

/-- Theorem II.4(b): interlace-rational exact polynomials in `(T(n) ∩ ℚ[x]) \ (C_0 ∪ C_{n/2})`
exist iff `n ≥ 4` is composite. -/
theorem thm_II_4_b_exist (n : ℕ) (hn : 2 ≤ n) :
    (∃ p ∈ Tspace n, IsRatPoly p ∧ p ∉ certCone n 0 ∪ certConeHalf n ∧ p ∈ exactSet n ∧
      ∃ q : ℚ, il n p = q) ↔ 4 ≤ n ∧ ¬ n.Prime := by
  sorry

/-- Theorem II.4(b): for `d ∣ n`, `d ≥ 3`, an interlace-rational exact `p ∈ E(n) ∩ ℚ[x]` with
`il(p) = 1` whose `p_1` has a double root of multiplicative order `d` exists iff `2 ∣ n`, or
`2 ∤ n` and `3 ≤ d < n`. -/
theorem thm_II_4_b_order (n : ℕ) (hn : 2 ≤ n) (d : ℕ) (hd : d ∣ n) (hd3 : 3 ≤ d) :
    (∃ p ∈ Tspace n, IsRatPoly p ∧ p ∈ exactSet n ∧ il n p = 1 ∧
      ∃ ζ : ℂ, IsPrimitiveRoot ζ d ∧
        rootMultiplicity ζ ((pencil n p 1).map (algebraMap ℝ ℂ)) = 2) ↔
      (Even n ∨ (Odd n ∧ d < n)) := by
  sorry

/-- Theorem II.4(b): for `n = 4`, the ray `ℚ_{>0} x²` consists of interlace-rational exact
polynomials outside `C_0 ∪ C_2`. -/
theorem thm_II_4_b_four (c : ℚ) (hc : 0 < c) :
    C (c : ℝ) * X ^ 2 ∈ Tspace 4 ∧ IsRatPoly (C (c : ℝ) * X ^ 2) ∧
      C (c : ℝ) * X ^ 2 ∈ exactSet 4 ∧ (∃ q : ℚ, il 4 (C (c : ℝ) * X ^ 2) = q) ∧
      C (c : ℝ) * X ^ 2 ∉ certCone 4 0 ∪ certConeHalf 4 := by
  sorry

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
  sorry

/-- Theorem II.4(b): the choice `d = n = 2^a` (`n = 4, 8, 16, …`) gives `m - φ(d) = 0`, a single
rational ray. -/
theorem thm_II_4_b_single_ray (a : ℕ) (ha : 2 ≤ a) :
    2 ^ a / 2 - (2 ^ a).totient = 0 ∧ (2 ^ a).totient = 2 ^ a / 2 ∧
    ∃ p ∈ Tspace (2 ^ a), IsRatPoly p ∧ p ∈ exactSet (2 ^ a) ∧ il (2 ^ a) p = 1 ∧
      p ∉ certCone (2 ^ a) 0 ∪ certConeHalf (2 ^ a) ∧
      (cyclotomic (2 ^ a) ℝ) ^ 2 ∣ pencil (2 ^ a) p 1 ∧
      ∀ p' ∈ Tspace (2 ^ a), IsRatPoly p' → p' ∈ exactSet (2 ^ a) → il (2 ^ a) p' = 1 →
        (cyclotomic (2 ^ a) ℝ) ^ 2 ∣ pencil (2 ^ a) p' 1 → p' = p := by
  sorry

/-- Theorem II.4(b): `p(x) = -(x⁷ + x) + 3(x⁵ + x³) + 5x⁴ ∈ E(8) ∩ ℤ[x]` lies outside
`C_0 ∪ C_4`, with `il(p) = cn(p) = 5/2 + 2√2 ∉ ℚ`. -/
theorem thm_II_4_b_eight :
    poly8 ∈ Tspace 8 ∧ (∀ j : ℕ, ∃ z : ℤ, poly8.coeff j = z) ∧ poly8 ∈ exactSet 8 ∧
      il 8 poly8 = 5 / 2 + 2 * Real.sqrt 2 ∧ cn 8 poly8 = 5 / 2 + 2 * Real.sqrt 2 ∧
      (¬ ∃ q : ℚ, 5 / 2 + 2 * Real.sqrt 2 = q) ∧ poly8 ∉ certCone 8 0 ∪ certConeHalf 8 := by
  sorry

/-- Theorem II.4(c): every connected component of `E(n) \ {0}` contains a rational (in fact an
interlace-rational) polynomial iff `n ∉ {5, 7}`. -/
theorem thm_II_4_c (n : ℕ) (hn : 2 ≤ n) :
    ((∀ c ∈ exactPunct n, ∃ c' ∈ connectedComponentIn (exactPunct n) c,
      IsRatPoly (ofCoeffs n c')) ↔ n ∉ ({5, 7} : Finset ℕ)) ∧
    (n ∉ ({5, 7} : Finset ℕ) → ∀ c ∈ exactPunct n, ∃ c' ∈ connectedComponentIn (exactPunct n) c,
      IsRatPoly (ofCoeffs n c') ∧ ∃ q : ℚ, il n (ofCoeffs n c') = q) := by
  sorry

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
  sorry

/-- Corollary II.4.1: for `n ≥ 3` and `k ≥ 1`, `tgcd_n^(k)` is not exact:
`cn(tgcd_n^(k)) < il(tgcd_n^(k))`, equivalently `be(tgcd_n^(k)) > 0`. -/
theorem cor_II_4_1 (n k : ℕ) (hn : 3 ≤ n) (hk : 1 ≤ k) :
    cn n (tgcd n k) < il n (tgcd n k) ∧ 0 < be n (tgcd n k) ∧ tgcd n k ∉ exactSet n := by
  sorry

/-- Corollary II.4.1: at `n = 2`, `tgcd_2^(k)(x) = x` is exact; `tgcd_n^(0)` is the geometric
polynomial `∑_{j=1}^{n-1} x^j`. -/
theorem cor_II_4_1_edges (k : ℕ) :
    tgcd 2 k = X ∧ tgcd 2 k ∈ exactSet 2 ∧
      ∀ n : ℕ, tgcd n 0 = ∑ j ∈ Finset.Ioo 0 n, (X : ℝ[X]) ^ j := by
  sorry

/-! ## Part III: Problem 8 for the trimmed gcd polynomials -/

/-- Theorem III.1(a): the cotangent identity off the grid, the values on the grid, the
interlace number `il(tgcd_n^(k)) = (n^k - J_k(n))/2`, and the interlace certificates of
`tgcd_n^(k)` are exactly the primitive `n`-th roots of unity. -/
theorem thm_III_1_a (n k : ℕ) (hn : 3 ≤ n) (hk : 1 ≤ k) :
    (∀ α θ : ℝ, (∀ z : ℤ, θ ≠ 2 * π * z / n) →
      pencilTrig n k α θ = 2 * (α - il n (tgcd n k)) * Real.cos (n * θ / 2) +
        Real.sin (n * θ / 2) * cotSum n k θ) ∧
    (∀ α : ℝ, ∀ r : ℤ, (-1 : ℝ) ^ r * pencilTrig n k α (2 * π * r / n) =
      2 * (α - il n (tgcd n k)) +
        ∑ c ∈ (Int.gcd r n).divisors.filter (fun c => 1 < c), (c : ℝ) * jordan k (n / c)) ∧
    il n (tgcd n k) = ((n : ℝ) ^ k - jordan k n) / 2 ∧
    ∀ ω : ℂ, IsInterlaceCert n (tgcd n k) ω ↔ IsPrimitiveRoot ω n := by
  sorry

/-- Theorem III.1(b): `1/n ≤ cn(tgcd_n^(k)) ≤ il_n^(k) - min_{0 ≤ r ≤ n-1} δ_r`, and
`min_r δ_r < ∞`. -/
theorem thm_III_1_b (n k : ℕ) (hn : 3 ≤ n) (hk : 1 ≤ k) :
    (1 / n : ℝ) ≤ cn n (tgcd n k) ∧
      ((cn n (tgcd n k) : ℝ) : EReal) ≤
        ((il n (tgcd n k) : ℝ) : EReal) - (⨅ r : Fin n, deltaR n k r) ∧
      (⨅ r : Fin n, deltaR n k r) < ⊤ := by
  sorry

/-- Theorem III.1(c): if `δ_{r*} = min_r δ_r`, `gcd(r*, n) = 1` and
`H((2πr* - π)/n) > 0 > H((2πr* + π)/n)`, then the supremum defining `2δ_{r*}` is attained at
an interior point of `(-π/2, π/2)`; `α_c = il_n^(k) - δ_{r*} ≥ 1/n`; `p_{α_c}` has a root on
`𝕋` of even multiplicity at least `2`; `p_α` is not circle-rooted on some `(α_c - ε, α_c)`;
hence `cn(tgcd_n^(k)) = il_n^(k) - δ_{r*}`. -/
theorem thm_III_1_c (n k : ℕ) (hn : 3 ≤ n) (hk : 1 ≤ k) (r : ℕ) (hr : r < n)
    (hmin : deltaR n k r = ⨅ r' : Fin n, deltaR n k r') (hcop : Nat.Coprime r n)
    (hpos : 0 < cotSum n k ((2 * π * r - π) / n)) (hneg : cotSum n k ((2 * π * r + π) / n) < 0) :
    (∃ u ∈ Set.Ioo (-(π / 2)) (π / 2),
      (((1 / 2) * ((-1 : ℝ) ^ r * pencilTrig n k (il n (tgcd n k)) ((2 * π * r + 2 * u) / n) /
        Real.cos u) : ℝ) : EReal) = deltaR n k r) ∧
    deltaR n k r ≠ ⊤ ∧ deltaR n k r ≠ ⊥ ∧
    ∃ αc : ℝ, αc = il n (tgcd n k) - (deltaR n k r).toReal ∧ (1 / n : ℝ) ≤ αc ∧
      (∃ z : ℂ, ‖z‖ = 1 ∧ 2 ≤ rootMultiplicity z ((pencil n (tgcd n k) αc).map (algebraMap ℝ ℂ)) ∧
        Even (rootMultiplicity z ((pencil n (tgcd n k) αc).map (algebraMap ℝ ℂ)))) ∧
      (∃ ε : ℝ, 0 < ε ∧ ∀ α ∈ Set.Ioo (αc - ε) αc, ¬ CircleRooted (pencil n (tgcd n k) α)) ∧
      cn n (tgcd n k) = αc := by
  sorry

/-- Theorem III.2(i): for every prime `p ≥ 17`, `be(tgcd_{4p}) > 0.00094 > 1/1100`. -/
theorem thm_III_2_i (p : ℕ) (hp : p.Prime) (h17 : 17 ≤ p) :
    (94 / 100000 : ℝ) < be (4 * p) (tgcd (4 * p) 1) ∧ (1 / 1100 : ℝ) < 94 / 100000 := by
  sorry

/-- Theorem III.2(ii): for each `p ∈ {3, 5, 7, 11, 13}`, `be(tgcd_{4p}) > 0.00184`. -/
theorem thm_III_2_ii (p : ℕ) (hp : p ∈ ({3, 5, 7, 11, 13} : Finset ℕ)) :
    (184 / 100000 : ℝ) < be (4 * p) (tgcd (4 * p) 1) := by
  sorry

/-- Theorem III.2(ii): the threshold `0.00184` is false at `p = 17` and `p = 19`. -/
theorem thm_III_2_ii_fails :
    be (4 * 17) (tgcd (4 * 17) 1) ≤ 184 / 100000 ∧
      be (4 * 19) (tgcd (4 * 19) 1) ≤ 184 / 100000 := by
  sorry

/-- Theorem III.2, (i) with (ii): `be(tgcd_{4p}) > 0.00094` for every prime `p ≥ 3`. -/
theorem thm_III_2_i_ii (p : ℕ) (hp : p.Prime) (h3 : 3 ≤ p) :
    (94 / 100000 : ℝ) < be (4 * p) (tgcd (4 * p) 1) := by
  sorry

/-- Theorem III.2(iii): `δ_4` is a maximum, `be(tgcd_{4p}) → c_4 > 0` as `p → ∞` through
primes, `δ_4 < 0.0031`, and `c_4 ≈ 0.00265056`, `δ_4 ≈ 0.00264356` (to `8` decimal places). -/
theorem thm_III_2_iii :
    IsGreatest ((fun u : ℝ => Real.tan u * (8 / (3 * π + u) - Real.cot ((π - u) / 4) -
      Real.tan (u / 2))) '' Set.Ioc (-(π / 2)) 0) (2 * deltaFour) ∧
      Tendsto (fun p : ℕ => be (4 * p) (tgcd (4 * p) 1)) (atTop ⊓ 𝓟 {p : ℕ | p.Prime}) (𝓝 cFour) ∧
      0 < cFour ∧ deltaFour < 31 / 10000 ∧
      |cFour - 265056 / 100000000| ≤ 5 / 1000000000 ∧
      |deltaFour - 264356 / 100000000| ≤ 5 / 1000000000 := by
  sorry

/-- Theorem III.2(iv): for every prime `3 ≤ p ≤ 31`, `be(tgcd_{4p}) > 0.0017`. -/
theorem thm_III_2_iv (p : ℕ) (hp : p.Prime) (h3 : 3 ≤ p) (h31 : p ≤ 31) :
    (17 / 10000 : ℝ) < be (4 * p) (tgcd (4 * p) 1) := by
  sorry

/-- Theorem III.2, consequence: `lim sup_{n → ∞} be(tgcd_n) ≥ c_4 > 0`, so for `k = 1` neither
`be(tgcd_n) = O(1/n)` nor `be(tgcd_n) → 0`. -/
theorem thm_III_2_limsup :
    (∀ ε : ℝ, 0 < ε → ∃ᶠ n in atTop, cFour - ε < be n (tgcd n 1)) ∧ 0 < cFour ∧
      ¬ Asymptotics.IsBigO atTop (fun n : ℕ => be n (tgcd n 1)) (fun n : ℕ => (1 : ℝ) / n) ∧
      ¬ Tendsto (fun n : ℕ => be n (tgcd n 1)) atTop (𝓝 0) := by
  sorry

/-- Theorem III.3: for every `k ≥ 2` and `m ≥ 2`, `be(tgcd_{2^m}^(k)) > 0.015 · 4^{-k} > 0`. -/
theorem thm_III_3 (k m : ℕ) (hk : 2 ≤ k) (hm : 2 ≤ m) :
    (15 / 1000 : ℝ) * ((4 : ℝ) ^ k)⁻¹ < be (2 ^ m) (tgcd (2 ^ m) k) ∧
      (0 : ℝ) < 15 / 1000 * ((4 : ℝ) ^ k)⁻¹ := by
  sorry

/-- Theorem III.3 with Theorem III.2: `lim sup_{n → ∞} be(tgcd_n^(k)) > 0` for every `k ≥ 1`. -/
theorem thm_III_3_limsup (k : ℕ) (hk : 1 ≤ k) :
    ∃ c : ℝ, 0 < c ∧ ∃ᶠ n in atTop, c < be n (tgcd n k) := by
  sorry

/-- Theorem III.4: as `p → ∞` through primes, with `n = 2p`,
`be(tgcd_{2p}) = 2π²/(9p⁴) + O(p^{-5}) = 32π²/(9n⁴) + O(n^{-5})`. -/
theorem thm_III_4 :
    Asymptotics.IsBigO (atTop ⊓ 𝓟 {p : ℕ | p.Prime})
        (fun p : ℕ => be (2 * p) (tgcd (2 * p) 1) - 2 * π ^ 2 / (9 * (p : ℝ) ^ 4))
        (fun p : ℕ => ((p : ℝ) ^ 5)⁻¹) ∧
      Asymptotics.IsBigO (atTop ⊓ 𝓟 {p : ℕ | p.Prime})
        (fun p : ℕ => be (2 * p) (tgcd (2 * p) 1) - 32 * π ^ 2 / (9 * ((2 * p : ℕ) : ℝ) ^ 4))
        (fun p : ℕ => (((2 * p : ℕ) : ℝ) ^ 5)⁻¹) := by
  sorry

/-- Part III on Problem 8: the gcd polynomials are never exact for `n ≥ 3`, `k ≥ 1` (but are
exact at `n = 2`), and `be(tgcd_n^(k)) = O(1/n)` fails for every `k ≥ 1`. -/
theorem problem8_negative :
    (∀ n k : ℕ, 3 ≤ n → 1 ≤ k → tgcd n k ∉ exactSet n) ∧ (∀ k : ℕ, tgcd 2 k ∈ exactSet 2) ∧
      ∀ k : ℕ, 1 ≤ k →
        ¬ Asymptotics.IsBigO atTop (fun n : ℕ => be n (tgcd n k)) (fun n : ℕ => (1 : ℝ) / n) := by
  sorry

end MandelRobinsBoundingErrorAndExactness
