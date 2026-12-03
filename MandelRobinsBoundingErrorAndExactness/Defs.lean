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

end MandelRobinsBoundingErrorAndExactness
