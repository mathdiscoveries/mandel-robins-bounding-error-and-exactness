# Frozen statement: mandel-robins-bounding-error-and-exactness

## Answers to five open problems from Mandel-Robins (arXiv:1908.03208v3)

Frozen 2026-12-01. Changes are logged at the foot of this file. This file is the
statement only: proofs are in `proof.md`. It merges three independently checked
statements (Problems 2 and 10; Problems 1 and 4, and the non-exactness half of
Problem 8; Problem 8), with the wording repairs of three dated addenda and of six
independent audits.

**Labels.** Every claim is labelled by its Part (I, II, III) and its number in the
source proof: Part I carries Theorems I.1–I.2 and Corollaries I.1–I.3, Part II
carries Theorems II.1–II.4 and Corollary II.4.1, Part III carries Theorems
III.1–III.4. `proof.md` uses the same labels. Inside a Part, "Part 1", "Part (a)"
and "Step 1" refer to pieces of one proof, not to the Parts I–III of this object.

---

## Definitions

All polynomials have real coefficients. Throughout, $n \ge 2$ is an integer (the
*darga*), $m := \lfloor n/2 \rfloor$, except in Theorem III.3, where $m$ is the
exponent in $n = 2^m$ (as in its proof). References "M-R" are to A. Mandel and
S. Robins, *Dragging the roots of a polynomial to the unit circle*,
`arXiv:1908.03208v3` (19 Sep 2019).

1. **Darga, trim, palindromic.** For a nonzero polynomial
   $p(x) = a_r x^r + \dots + a_s x^s$ ($a_r, a_s \ne 0$), its darga is
   $\operatorname{dg}(p) := r + s$. It is *palindromic* if $p_j = p_{n-j}$ for all
   $j$ (with $n = \operatorname{dg}(p)$), and *trim* if $p_0 = p_n = 0$.
2. **The space $T(n)$** (real case only). 
   $T(n) := \{p(x) = \sum_{j=1}^{n-1} p_j x^j \in \mathbb{R}[x] : p_j = p_{n-j}\ (1 \le j \le n-1)\}$,
   the trim palindromic polynomials of darga $n$ together with $0$;
   $T(n) \cong \mathbb{R}^m$. Its $\sigma$-basis is
   $\sigma_{n,j}(x) := x^j + x^{n-j}$ ($1 \le j \le m$; $\sigma_{n,m}(x) = 2x^m$
   when $n = 2m$), and $p = \sum_{j=1}^m \tilde p_j \sigma_{n,j}$ uniquely. The
   complex self-inversive class $CT(n)$ of M-R is not treated anywhere in this
   object.
3. **Pencil.** For $p \in T(n)$ and $\alpha \in \mathbb{R}$,
   $p_\alpha(x) := \alpha(x^n + 1) + p(x)$.
4. **Roots of unity.** $\theta_n := e^{2\pi i/n}$,
   $U_n := \{\theta_n^r : 0 \le r < n\}$ (all $n$-th roots of unity),
   $V_n := \{\theta_n^r : 0 \le r \le m\} = U_n \cap \{\operatorname{Im} z \ge 0\}$,
   and the cosine nodes $v_r := \cos(2\pi r/n)$ ($0 \le r \le m$), so that
   $1 = v_0 > v_1 > \dots > v_m \ge -1$, with $v_m = -1$ iff $n$ is even.
5. **Circle-rooted.** A polynomial is circle-rooted if all its complex roots lie on
   $\mathbb{T} = \{z \in \mathbb{C} : |z| = 1\}$ (for $\alpha \ne 0$, $p_\alpha$ has
   degree $n$).
6. **Interlace functionals and interlace number.** For $p \in T(n)$ and
   $0 \le r \le m$, $I_r(p) := -\tfrac12 p(\theta_n^r)$ (a real number, since $p$
   is palindromic), and
   $$\operatorname{il}(p) := \max_{0 \le r \le m} I_r(p) = \tfrac12 \max_{\omega \in U_n}\bigl(-p(\omega)\bigr).$$
   For $p \ne 0$ this equals the M-R definition
   $\inf\{\alpha > 0 : p_\alpha \text{ strictly angle-interlaces } U_n\}$ (M-R
   pp. 6, 15, 17, 30, 57; interlace formula, M-R Theorem 4.2).
7. **Interlace certificates (convention).** An *interlace certificate* of
   $p \in T(n)$ is any $\omega \in U_n$ with $-\tfrac12 p(\omega) = \operatorname{il}(p)$.
   This object keeps full conjugate pairs in $U_n$; M-R restrict certificates to
   $V_n$ by conjugation symmetry. Under the $U_n$ convention the multiplicity
   statement of Theorem II.2(a) is exact as stated.
8. **Circle number, bounding error, exactness.**
   $\operatorname{cn}(p) := \inf\{\beta > 0 : p_\alpha \text{ is circle-rooted for all } \alpha \ge \beta\}$
   (M-R p. 30; $\operatorname{cn}(0) = 0 = \operatorname{il}(0)$, and
   $0 < \operatorname{cn}(p) \le \operatorname{il}(p)$ for $p \ne 0$). For
   $p \in T(n) \setminus \{0\}$,
   $$\operatorname{be}(p) := \frac{\operatorname{il}(p)}{\operatorname{cn}(p)} - 1 \ \ge 0, \qquad \mathrm{BE}(n) := \sup\{\operatorname{be}(p) : p \in T(n) \setminus \{0\}\}$$
   (M-R Section 7, pp. 39–40). $p$ is *exact* if $\operatorname{cn}(p) = \operatorname{il}(p)$;
   $E(n) := \{p \in T(n) : \operatorname{cn}(p) = \operatorname{il}(p)\}$ (a cone
   containing $0$).
9. **Circle-rooted parameter sets** (Part I). For $p \in T(n) \setminus \{0\}$,
   $I(p) := \{\alpha \in \mathbb{R} : p_\alpha \text{ is circle-rooted}\}$ and
   $I^+(p) := I(p) \cap (0, +\infty)$. (Unrelated to the functionals $I_r$.)
10. **Fan of interlace certificates (FOIC)** (Part II). 
    $\hat I^* := \{p \in T(n) : \operatorname{il}(p) \le 1\}$;
    $C_j := \{p \in T(n) : I_j(p) = \operatorname{il}(p)\}$ for $0 \le j \le m$, with
    the convention $C_{n/2} := \emptyset$ for odd $n$ (M-R p. 24); for nonempty
    $A \subseteq \{0, \dots, m\}$, $F_A := \bigcap_{r \in A} C_r$.
11. **Hyperplanes $H_r$** (Part II; M-R Theorem 7.5(c)). For $1 \le r < n/2$,
    $H_r := \{p = \sum_{j=1}^m \tilde p_j \sigma_{n,j} \in T(n) : \sum_{j=1}^m \tilde p_j (n - 2j)\sin(2\pi r j/n) = 0\}$.
12. **Cube and parametrization** (Part II). 
    $\mathcal{B}_m := \prod_{k=1}^m [v_{m-k+1}, v_{m-k}] \subset [-1,1]^m$ and
    $\Phi(u_1, \dots, u_m) := (x+1)^{n \bmod 2}\prod_{k=1}^m (x^2 - 2u_k x + 1) - (x^n + 1)$.
    On $\mathcal{B}_m$: $F_m := \{u_m = 1\}$, $F_0 := \{u_1 = -1\}$ (used for even
    $n$), and $R_k := \{u_k = u_{k+1} = v_{m-k}\}$ for $1 \le k \le m-1$.
13. **Independence complexes** (Part II). $\operatorname{Ind}(P_t)$ is the
    independence complex of the path graph on $t \ge 0$ vertices
    ($\operatorname{Ind}(P_0) = \emptyset = S^{-1}$);
    $\operatorname{Ind}(P_t) \simeq \mathrm{pt}$ if $t \equiv 1 \pmod 3$ and
    $\simeq S^{\lfloor (t+1)/3 \rfloor - 1}$ if $t \equiv 0, 2 \pmod 3$, $t \ge 2$
    (proved as Lemma II.4.1 in `proof.md`). $*$ is the topological join.
14. **Rational notions** (Part II). A polynomial in $T(n) \cap \mathbb{Q}[x]$ is
    *interlace-rational* if moreover $\operatorname{il}(p) \in \mathbb{Q}$.
15. **Trimmed gcd polynomials** (M-R Section 9.1, pp. 47–48, following
    Dilcher–Robins [14]). For integers $n \ge 2$, $k \ge 0$,
    $\gcd_n^{(k)}(x) := \sum_{j=0}^{n} \gcd(n,j)^k x^j$ and
    $$\operatorname{tgcd}_n^{(k)}(x) := \operatorname{trim}\bigl(\gcd_n^{(k)}(x)\bigr) = \sum_{j=1}^{n-1} \gcd(n,j)^k x^j \in T(n) \cap \mathbb{Z}[x],$$
    $\operatorname{tgcd}_n := \operatorname{tgcd}_n^{(1)}$. Jordan's totient is
    $J_k(n) := n^k \prod_{\text{prime } q \mid n}(1 - q^{-k})$ ($J_1 = \varphi$), and
    $\operatorname{il}_n^{(k)} := \operatorname{il}(\operatorname{tgcd}_n^{(k)})$.
16. **Cotangent sums** (Part III). For $n \ge 3$, $k \ge 1$, with
    $p_\alpha = \alpha(x^n + 1) + \operatorname{tgcd}_n^{(k)}$:
    $$H_n^{(k)}(\theta) := \sum_{d \mid n,\ d < n} J_k(d)\cot\!\Bigl(\frac{d\theta}{2}\Bigr), \qquad P_\alpha(\theta) := e^{-in\theta/2}\,p_\alpha(e^{i\theta}),$$
    and for $r \in \{0, \dots, n-1\}$
    $$\delta_r := \frac12 \sup_{u \in (-\pi/2, \pi/2)} \frac{(-1)^r P_{\operatorname{il}_n^{(k)}}\bigl((2\pi r + 2u)/n\bigr)}{\cos u} \in [0, +\infty].$$
    (`proof.md` Part III also writes $H_r(u) := H_n^{(k)}((2\pi r + 2u)/n)$; that
    function is unrelated to the hyperplanes $H_r$ of Part II.)

---

## Printed source text (verbatim, M-R `arXiv:1908.03208v3`)

- **Problem 1 (p. 56):** *"What is the geometry (maybe just the topology) of the
  set of exact polynomials, for each darga $\ge 6$? Is it connected? In
  particular, what happens within each $C_j$, where the exact polynomials fall
  into distinct components; can these polynomials be parameterized?"*
- **Problem 2 (p. 56):** *"What about the growth of $\mathrm{BE}(n)$? We have
  shown a linear lower bound, and the construction used for it is intuitively
  (for us) best possible, but we have no proof of that. In Section 8 we have
  shown that $\mathrm{BE}(4)$ and $\mathrm{BE}(5)$ are not attained by any
  polynomial. Does this happen for all larger values of $n$?"*
- **Problem 3 (p. 56; context for Problem 4, not treated):** *"What are the
  minimal faces of the FOIC that contain rational points? Most rays clearly do
  not (except in darga 6). On the other hand, Section 9.2 gives several examples
  of faces that do. Are there interlace rational polynomials in those minimal
  faces?"*
- **Problem 4 (p. 56):** *"We repeat the same question as above, but for exact
  polynomials. Outside of the polyhedral cones $C_0$ and $C_{n/2}$ in the FOIC,
  what do exact rational polynomials look like? In Example 7.1, we present a
  family of exact rational polynomials. Does every component of the set of exact
  polynomial contain a rational point? Are there interlace rational exact
  polynomials?"*
- **Problem 8 (p. 57):** *"The gcd polynomials empirically share the following
  properties: they are never exact, but their bounding error is $O(1/n)$ for
  darga $n$. In particular, this includes the geometric polynomials of prime
  darga, for which this is a known fact (Example 7.4). Is it always true?"*
- **Problem 10 (p. 57):** *"Is there a family polynomials $p$ for which the set
  of values $\alpha$ for which $p_\alpha$ is circle rooted fall into increasingly
  many disjoint intervals?"* (In the source $\alpha > 0$. The problem is
  introduced as "already hinted at in Example 6.3", M-R pp. 36–37.)
- **Section 9.1 remark (p. 48):** *"We have no idea on how to express
  $\operatorname{cn}(\operatorname{tgcd}_n(x))$, but experiments suggest that
  $\operatorname{be}(\operatorname{tgcd}_n(x))$ is always positive, and goes to
  $0$ with $n$."*
- **Section 7 remark (p. 39):** *"Given the examples we have seen so far, one
  would think that a trim polynomial $p$ is exact only if some interlace cert is a
  double root of $p_{\operatorname{il}(p)}(x)$. However, this cannot be true, as
  Theorem 7.4 implies that the set of exact polynomials in some $C_j$'s is not
  contained in a hyperplane."*
- **Section 7 remarks (p. 40):** *"indeed, $\mathrm{BE}(4)$ and $\mathrm{BE}(5)$
  are not attained by any polynomial"*; *"neither do we know if $\mathrm{BE}(n)$
  is increasing"*; *"Most likely, the very rough upper bound is wrong, and the
  true growth is close to the proven lower bound."*

---

## Part I. Problems 2 and 10

**Theorem I.1 (Exact value, attainment and uniqueness of $\mathrm{BE}(n)$; Problem 2).**
For every integer $n \ge 3$,
$$\mathrm{BE}(n) = \frac{1 + \cos(2\pi/n)}{\cos(\pi/n) - \cos(2\pi/n)} = \frac{\cos^2(\pi/n)}{\sin\!\left(\frac{3\pi}{2n}\right)\sin\!\left(\frac{\pi}{2n}\right)} = \frac{4}{3\pi^2}\,n^2 - \frac{7}{9} + O\!\left(\frac{1}{n^2}\right) \quad (n \to \infty),$$
and $\mathrm{BE}(2) = 0$. For every $n \ge 3$ the supremum $\mathrm{BE}(n)$ is
attained by
$$S_n(x) := \sum_{j=1}^{n-1} \sin\!\left(\frac{j\pi}{n}\right) x^j \in T(n) \setminus \{0\},$$
with $\operatorname{cn}(S_n) = \frac12\tan\!\left(\frac{\pi}{2n}\right)$ and
$\operatorname{il}(S_n) = \frac{\sin(\pi/n)}{2(\cos(\pi/n) - \cos(2\pi/n))}$. Up to
multiplication by a positive scalar, the maximizers of $\operatorname{be}$ on
$T(n) \setminus \{0\}$ are exactly:
- $S_n(x)$ alone, for every odd $n \ge 3$;
- $S_n(x)$ and $S_n(-x)$, for every even $n \ge 4$.

So $\mathrm{BE}(n)$ grows quadratically in $n$; the authors' expectation printed
on p. 40 (and p. 56) that the growth is close to linear does not hold.

**Corollary I.1 (Attainment at $n = 4$ and $n = 5$).** The values
$\mathrm{BE}(4) = \sqrt2$ and $\mathrm{BE}(5) = \frac{3+\sqrt5}{2}$ (determined by
Mandel and Robins in M-R Sections 8.3–8.4) are attained:
- at $n = 4$, $p(x) = \sqrt2(x^3 + x) + 2x^2 = 2S_4(x)$ has
  $\gcd(p(x), x^4 + 1) = x^2 + \sqrt2 x + 1$, $\operatorname{cn}(p) = \sqrt2 - 1$,
  $\operatorname{il}(p) = 1$ and $\operatorname{be}(p) = \sqrt2 = \mathrm{BE}(4)$;
- at $n = 5$, $p(x) = \frac{\sqrt5 - 1}{2}(x^4 + x) + (x^3 + x^2)$, a positive
  multiple of $S_5(x)$, has
  $\gcd(p(x), x^5 + 1) = (x+1)\bigl(x^2 + \frac{\sqrt5-1}{2}x + 1\bigr)$,
  $\operatorname{cn}(p) = \frac{3\sqrt5 - 5}{10}$,
  $\operatorname{il}(p) = \frac{\sqrt5-1}{2}$ and
  $\operatorname{be}(p) = \frac{3+\sqrt5}{2} = \mathrm{BE}(5)$.

This differs from M-R Sections 8.3–8.4, which state that $\mathrm{BE}(4)$ and
$\mathrm{BE}(5)$ are not attained, because there the quadratic factor of
$\gcd(p(x), x^n + 1)$ was not divided out before M-R Theorem 6.13 was applied;
M-R Theorem 6.13 itself is stated correctly (it divides by $\gcd(p, x^n + 1)$),
the slip is in its application on the rays $b = \pm\sqrt2$ (Section 8.3) and
$b = (\sqrt5 - 1)/2$ (Section 8.4), and the "not attained" sentences on p. 40 and
in Problem 2 inherit it.

**Corollary I.2 (Coprime supremum; non-attainment on the coprime set for $n \ge 4$).**
Let
$T_{\mathrm{cop}}(n) := \{p \in T(n) \setminus \{0\} : \gcd\bigl(p(x), (x^n + 1)/(x+1)^{n \bmod 2}\bigr) = 1\}$.
For every integer $n \ge 4$: $\operatorname{be}(p) < \mathrm{BE}(n)$ for every
$p \in T_{\mathrm{cop}}(n)$, and
$\sup_{p \in T_{\mathrm{cop}}(n)} \operatorname{be}(p) = \mathrm{BE}(n)$.

**Corollary I.3 (Strict monotonicity).** $\mathrm{BE}(n) < \mathrm{BE}(n+1)$ for
every integer $n \ge 2$.

**Theorem I.2 (Number of circle-rooted intervals; Problem 10).** Let $n \ge 2$ and
$m = \lfloor n/2 \rfloor$.
1. For every $p \in T(n) \setminus \{0\}$, the set $I(p)$ is a union of at most
   $m + 1$ pairwise disjoint closed intervals (its connected components), and
   $I^+(p)$ has at most $m$ connected components.
2. For every $n \ge 2$ there is $p \in T(n) \setminus \{0\}$ for which $I(p)$ has
   exactly $m + 1$ and $I^+(p)$ exactly $m$ connected components: the explicit
   polynomial $p^{(n,\varepsilon)}$ of `proof.md` Part I, Section 4, Part 2 (for
   $n \in \{2, 3\}$ every $p \in T(n) \setminus \{0\}$ works). For every
   $n \ge 2$ such a $p$ can also be chosen in $T(n) \cap \mathbb{Z}[x]$.

So the bound of item 1 is sharp, matched by the polynomials of item 2 for every
$n \ge 2$. In particular the number of disjoint intervals of $\alpha > 0$ on which
$p_\alpha$ is circle-rooted can be $\lfloor n/2 \rfloor$, which is unbounded in
$n$: Problem 10 has an affirmative answer. (The integer case is proved as an
existence statement; explicit integer witnesses for $2 \le n \le 8$, verified
exactly by independent checks, are listed in `proof.md`.)

---

## Part II. Problems 1 and 4, and the non-exactness half of Problem 8

Real $T(n)$ only; $n \ge 2$, $m = \lfloor n/2 \rfloor$.

**Theorem II.1 (Global cubical homeomorphism).** For every $n \ge 2$, $\Phi$ maps
$\mathcal{B}_m$ into $T(n)$, and $\Phi|_{\mathcal{B}_m} : \mathcal{B}_m \to \hat I^*$
is a homeomorphism onto $\hat I^*$ taking $\partial\mathcal{B}_m$ onto
$\partial\hat I^* = \{p \in T(n) : \operatorname{il}(p) = 1\}$. For
$\mathbf u \in \mathcal{B}_m$: $I_0(\Phi(\mathbf u)) = 1$ iff $u_m = 1$;
$I_m(\Phi(\mathbf u)) = 1$ iff $u_1 = v_m$; and for $1 \le r \le m-1$,
$I_r(\Phi(\mathbf u)) = 1$ iff $u_{m-r} = v_r$ or $u_{m-r+1} = v_r$.

**Theorem II.2 (Exactness and double interlace certificates; polyhedral decomposition).**
Let $n \ge 2$ and $p \in T(n) \setminus \{0\}$. Certificates are taken in $U_n$
(Definition 7).
- (a) $p$ is exact if and only if at least one interlace certificate
  $\omega \in U_n$ of $p$ is a double root of $p_{\operatorname{il}(p)}(x)$.
  Moreover every multiple root of $p_{\operatorname{il}(p)}(x)$ lies in $U_n$, is
  an interlace certificate of $p$, and has multiplicity exactly $2$.
  This bears on the M-R Section 7 remark on p. 39 (quoted above): its premise is
  true, its inference is not, since $E(n) \cap C_j$ is not contained in a single
  hyperplane $H_j$ only because it is a union of several hyperplane pieces
  ($C_j \cap C_0$, $C_j \cap C_{n/2}$, and $C_j \cap C_r \cap H_r$ for several
  $r$), every point of which carries a double interlace certificate.
- (b) $E(n) = C_0 \cup C_{n/2} \cup \bigcup_{r=1}^{m-1}(C_r \cap H_r)$, and
  $C_m \cap H_m = \{0\}$ for every odd $n$. Under $\Phi^{-1}$,
  $E(n) \cap \partial\hat I^*$ is the cubical subcomplex
  $F_m \cup (F_0 \text{ if } 2 \mid n) \cup \bigcup_{k=1}^{m-1} R_k$ of
  $\partial\mathcal{B}_m$, with $\Phi(F_m) = C_0 \cap \partial\hat I^*$,
  $\Phi(F_0) = C_m \cap \partial\hat I^*$ ($n$ even) and
  $\Phi(R_{m-r}) = C_r \cap H_r \cap \partial\hat I^*$ ($1 \le r \le m-1$).

**Theorem II.3 (Homotopy types and connectedness; Problem 1).**
- (a) Let $N(n) := n/2 + 1$ for even $n$ and $N(n) := (n-1)/2$ for odd $n$. For
  every $n \ge 2$, $E(n) \setminus \{0\} \simeq \operatorname{Ind}(P_{N(n)})$,
  that is $\simeq \mathrm{pt}$ if $N(n) \equiv 1 \pmod 3$ and
  $\simeq S^{\lfloor (N(n)+1)/3 \rfloor - 1}$ otherwise. Hence
  $E(n) \setminus \{0\}$ is path-connected for $n \in \{3, 6\}$ and for every
  $n \ge 8$, and it is disconnected (homotopy type $S^0$, two contractible
  components) if and only if $n \in \{2, 4, 5, 7\}$.
- (b) Per cone, for $0 \le j \le m$:
  - $C_0 \setminus \{0\}$, and for even $n$ also $C_m \setminus \{0\}$, are
    contained in $E(n)$ and contractible;
  - for odd $n = 2m+1$ and $j = m$:
    $E(n) \cap C_m \setminus \{0\} \simeq \operatorname{Ind}(P_{m-1})$;
  - for $1 \le j \le m-1$, with $k := m - j$ and $L := k - 1$ ($n$ even) or
    $L := k - 2$ ($n$ odd): $E(n) \cap C_j \cap \partial\hat I^*$ is homeomorphic
    to $X_A \cup_{R_k} X_B$ with
    $X_A \simeq \operatorname{Ind}(P_{\max(0,L)}) * \operatorname{Ind}(P_{j+1})$,
    $X_B \simeq \operatorname{Ind}(P_{L+2}) * \operatorname{Ind}(P_{j-1})$, glued
    along the contractible set $X_A \cap X_B = R_k$.

  Consequently every $E(n) \cap C_j \setminus \{0\}$ is empty (only at
  $(n, j) = (3, 1)$), or has the homotopy type of a point, of a sphere $S^d$
  ($d \ge 1$), of a wedge $S^d \vee S^d$ ($d \ge 1$; this occurs iff
  $j \equiv 1$ and $L \equiv 0 \pmod 3$, with $d = (j - 1 + L)/3 \ge 1$), or of
  $2$ or $3$ contractible components. $E(n) \cap C_j \setminus \{0\}$ is
  path-connected for every $0 \le j \le m$ if and only if $n \in \{2, 8\}$ or
  $n \ge 10$. Over all $n \ge 2$ and $0 \le j \le m$ the pairs $(n, j)$ where it
  is not path-connected are exactly these $11$: $(3,1)$ (empty); $(4,1)$ and
  $(7,1)$ ($3$ components); $(5,1), (6,1), (6,2), (7,2), (7,3), (9,1), (9,2), (9,4)$
  ($2$ components).
- (c) (M-R Section 8.5, $n = 6$, cone $C_1$.) Write
  $p = a\sigma_{6,1} + b\sigma_{6,2} + c x^3$. On $C_1 \cap \partial\hat I^*$ one
  has $c = 2 + a - b$ and $(a, b)$ ranges over the triangle
  $\Delta = \{3a + b \ge -4,\ b \le 2,\ a \le b\}$; there
  $p_1(x) = (x^2 - x + 1)\,q_4(x)$ with
  $q_4(e^{i\theta}) = e^{2i\theta}Q_2(\cos\theta)$,
  $Q_2(u) = 4u^2 + 2(a+1)u + (a + b - 2)$ and
  $\operatorname{Disc}_u(Q_2) = 4[(a-1)^2 + 4(2-b)]$. Hence
  $E(6) \cap C_1 \cap \partial\hat I^*$ is the union of (i) a tripod made of three
  straight segments (the edges $I_0 = 1$ and $I_3 = 1$ of $\Delta$ and the segment
  $2a + b = 0$ from $(-1, 2)$ to $(0, 0)$; a tree with a single branch point at
  $(0, 0)$, whose arm through $(-1, -1)$ bends at that triangle vertex) and (ii)
  the isolated rational point $(a, b, c) = (1, 2, 1)$, that is
  $p(x) = x^5 + 2x^4 + x^3 + 2x^2 + x$. $E(6) \cap C_2 \cap \partial\hat I^*$ is
  its image under $p(x) \mapsto p(-x)$.

**Theorem II.4 (Rational exact polynomials; Problem 4).**
- (a) For every odd prime $n = q$: $E(q) \cap \mathbb{Q}[x] = C_0 \cap \mathbb{Q}[x]$,
  so there is no nonzero rational exact polynomial outside $C_0$ (interlace-rational
  or not). Moreover, for $1 \le r \le m$, no proper FOIC subface $C_0 \cap C_r$
  contains a nonzero rational polynomial, so $F_{\{0\}} = C_0$ is the unique
  minimal FOIC face containing a nonzero rational exact polynomial. (This second
  statement is a direct specialization of the Problem 3 classification of minimal
  rational FOIC faces credited to `the-omega-institute/trureturing#19886`, a
  GitHub pull request, not a refereed reference; its bibliographic status is
  `[to check]`.)
- (b) For $n \ge 2$: interlace-rational exact polynomials in
  $(T(n) \cap \mathbb{Q}[x]) \setminus (C_0 \cup C_{n/2})$ exist if and only if
  $n \ge 4$ is composite. For $d \mid n$ with $d \ge 3$, there exists an
  interlace-rational exact $p \in E(n) \cap \mathbb{Q}[x]$ with
  $\operatorname{il}(p) = 1$ whose $p_1(x)$ has a double root of multiplicative
  order $d$ if and only if either $2 \mid n$ (any such $d$) or $2 \nmid n$ and
  $3 \le d < n$. Explicit families: for $n = 4$ the ray $\mathbb{Q}_{>0}\,x^2$; for
  composite $n \ge 6$, putting $\Phi_\ell(x)^2$ ($\ell$ an odd prime dividing $n$)
  or $(x^2+1)^2$ (if $4 \mid n$) into $p_1(x)$ and choosing arbitrary rational
  $u_i \in (v_{m-i+1}, v_{m-i})$ on the remaining slots gives families of rays of
  interlace-rational exact polynomials outside $C_0 \cup C_{n/2}$ with
  $m - \varphi(d) \ge 1$ free rational parameters for these choices ($d = 4$ with
  $4 \mid n$, $n \ge 8$; $d = \ell$ with $n \ge 6$). The choice
  $d = n = 2^a$ ($n = 4, 8, 16, \dots$) gives $m - \varphi(d) = 0$, a single
  rational ray. Non-interlace-rational exact integer polynomials outside
  $C_0 \cup C_{n/2}$ also exist on composite $n$, for example
  $p(x) = -(x^7 + x) + 3(x^5 + x^3) + 5x^4 \in E(8) \cap \mathbb{Z}[x]$ with
  $\operatorname{il}(p) = \operatorname{cn}(p) = \frac52 + 2\sqrt2 \notin \mathbb{Q}$.
  
  Context: M-R Example 7.2 already gives interlace-rational exact polynomials
  outside $C_0 \cup C_{n/2}$ for dargas $n = 2q$, $q$ odd (stated there for
  $q \ge 5$; an independent check observed that it also works for $q = 3$),
  that is for $n \equiv 2 \pmod 4$, $n \ge 6$. Theorem II.4(b) extends this to the
  full statement above. Problem 4 cites "Example 7.1", which is irrational; the
  rational family is Example 7.2, so the reference reads as a printing slip.
- (c) For $n \ge 2$: every connected component of $E(n) \setminus \{0\}$ contains
  a rational (in fact interlace-rational) polynomial if and only if
  $n \notin \{5, 7\}$. For $n = 5$ and $n = 7$ the component disjoint from $C_0$,
  namely $(C_1 \cap H_1) \setminus \{0\}$, contains no rational polynomial.

**Corollary II.4.1 (Non-exactness of the trimmed gcd polynomials; half of Problem 8).**
For every integer $n \ge 3$ and every integer $k \ge 1$,
$\operatorname{tgcd}_n^{(k)}$ is not exact:
$\operatorname{cn}(\operatorname{tgcd}_n^{(k)}) < \operatorname{il}(\operatorname{tgcd}_n^{(k)})$,
equivalently $\operatorname{be}(\operatorname{tgcd}_n^{(k)}) > 0$. (At $n = 2$,
$\operatorname{tgcd}_2^{(k)}(x) = x$ is exact; for $k = 0$ the polynomial
$\operatorname{tgcd}_n^{(0)}$ is the geometric polynomial of M-R Example 7.4.)
This is the only place in this object where the non-exactness of
$\operatorname{tgcd}_n^{(k)}$ is claimed; Part III cites it.

---

## Part III. Problem 8 (trimmed gcd polynomials)

Problem 8 says "the gcd polynomials". Bounding error and exactness are defined in
M-R only for trim polynomials, so Problem 8 is read as a statement about
$\operatorname{tgcd}_n^{(k)} = \operatorname{trim}(\gcd_n^{(k)})$ at darga $n$.
Problem 8 does not fix $k$; the Section 9.1 remark is about $k = 1$. Below
$n \ge 3$ and $k \ge 1$ are integers unless stated otherwise.

**Theorem III.1 (Cotangent identity and sector formula for $\operatorname{cn}$).**
Let $n \ge 3$ and $k \ge 1$.
- (a) For every $\alpha \in \mathbb{R}$ and every
  $\theta \in \mathbb{R} \setminus \frac{2\pi}{n}\mathbb{Z}$,
  $$P_\alpha(\theta) = 2\bigl(\alpha - \operatorname{il}_n^{(k)}\bigr)\cos\!\Bigl(\frac{n\theta}{2}\Bigr) + \sin\!\Bigl(\frac{n\theta}{2}\Bigr) H_n^{(k)}(\theta),$$
  and for every $r \in \mathbb{Z}$, at $\theta = 2\pi r/n$,
  $$(-1)^r P_\alpha(2\pi r/n) = 2\bigl(\alpha - \operatorname{il}_n^{(k)}\bigr) + \sum_{c \mid \gcd(r,n),\ c > 1} c\,J_k(n/c).$$
  In particular
  $\operatorname{il}(\operatorname{tgcd}_n^{(k)}) = \frac{n^k - J_k(n)}{2}$ (M-R
  Eq. (16)), and the interlace certificates of $\operatorname{tgcd}_n^{(k)}$ are
  exactly the primitive $n$-th roots of unity.
- (b) $\displaystyle \frac1n \le \operatorname{cn}(\operatorname{tgcd}_n^{(k)}) \le \operatorname{il}_n^{(k)} - \min_{0 \le r \le n-1}\delta_r$,
  with no further hypothesis (and $\min_r \delta_r < \infty$).
- (c) Suppose $r^* \in \{0, \dots, n-1\}$ satisfies
  $\delta_{r^*} = \min_{0 \le r \le n-1}\delta_r$, $\gcd(r^*, n) = 1$ and
  $H_n^{(k)}\bigl((2\pi r^* - \pi)/n\bigr) > 0 > H_n^{(k)}\bigl((2\pi r^* + \pi)/n\bigr)$.
  Then the supremum defining $2\delta_{r^*}$ is attained at an interior point of
  $(-\pi/2, \pi/2)$; with
  $\alpha_c := \operatorname{il}_n^{(k)} - \delta_{r^*} \ (\ge 1/n > 0)$, the
  polynomial $p_{\alpha_c}$ has a root on $\mathbb{T}$ of even multiplicity at
  least $2$, and there is $\varepsilon > 0$ such that $p_\alpha$ is not
  circle-rooted for every $\alpha \in (\alpha_c - \varepsilon, \alpha_c)$. Hence
  $\operatorname{cn}(\operatorname{tgcd}_n^{(k)}) = \operatorname{il}_n^{(k)} - \delta_{r^*}$.

**Non-exactness (cited, not claimed again).** Corollary II.4.1 gives
$\operatorname{cn}(\operatorname{tgcd}_n^{(k)}) < \operatorname{il}_n^{(k)}$, that
is $\operatorname{be}(\operatorname{tgcd}_n^{(k)}) > 0$, for every $n \ge 3$ and
$k \ge 1$. `proof.md` records, as Remark III.1.1, an independent proof of the same
fact from Theorem III.1.

**Theorem III.2 ($k = 1$ along $n = 4p$).**
- (i) For every prime $p \ge 17$,
  $\operatorname{be}(\operatorname{tgcd}_{4p}) > 0.00094 > \frac{1}{1100}$.
- (ii) For each $p \in \{3, 5, 7, 11, 13\}$,
  $\operatorname{be}(\operatorname{tgcd}_{4p}) > 0.00184$. This finite part rests
  on exact certificates (rational test points with exact sign checks, and integer
  Sturm counts), not on floating-point root finding; see `proof.md` Part III,
  Section 4, Step 1′. With (i): $\operatorname{be}(\operatorname{tgcd}_{4p}) > 0.00094$
  for every prime $p \ge 3$. (The threshold $0.00184$ is claimed only for
  $p \le 13$; it is certified false at $p = 17$ and $p = 19$.)
- (iii) As $p \to \infty$ through primes,
  $$\lim_{p \to \infty}\operatorname{be}(\operatorname{tgcd}_{4p}) = c_4 := \frac{\delta_4}{1 - \delta_4} \approx 0.00265056 > 0, \qquad \delta_4 := \frac12 \max_{u \in (-\pi/2, 0]} \tan(u)\Bigl(\frac{8}{3\pi + u} - \cot\Bigl(\frac{\pi - u}{4}\Bigr) - \tan\Bigl(\frac u2\Bigr)\Bigr) \approx 0.00264356,$$
  with the elementary bound $\delta_4 < 0.0031$.
- (iv) For every prime $3 \le p \le 31$,
  $\operatorname{be}(\operatorname{tgcd}_{4p}) > 0.0017$ (exact certificates,
  `proof.md` Part III, Section 4, Step 1′).

Hence $\limsup_{n \to \infty}\operatorname{be}(\operatorname{tgcd}_n) \ge c_4 > 0$:
for $k = 1$, neither $\operatorname{be}(\operatorname{tgcd}_n) = O(1/n)$ nor
$\operatorname{be}(\operatorname{tgcd}_n) \to 0$ (the Section 9.1 expectation)
holds.

**Theorem III.3 ($k \ge 2$ along $n = 2^m$).** For every integer $k \ge 2$ and every
integer $m \ge 2$ (here $m$ is the exponent, $n = 2^m$),
$$\operatorname{be}\bigl(\operatorname{tgcd}_{2^m}^{(k)}\bigr) > 0.015 \cdot 4^{-k} > 0.$$
With Theorem III.2: $\limsup_{n \to \infty}\operatorname{be}(\operatorname{tgcd}_n^{(k)}) > 0$
for every exponent $k \ge 1$.

**Theorem III.4 ($k = 1$ along $n = 2p$).** As $p \to \infty$ through primes, with
$n = 2p$,
$$\operatorname{be}(\operatorname{tgcd}_{2p}) = \frac{2\pi^2}{9p^4} + O(p^{-5}) = \frac{32\pi^2}{9n^4} + O(n^{-5}).$$

**What Part III says about Problem 8.** Problem 8 asks whether the gcd polynomials
are never exact and have bounding error $O(1/n)$. The never-exact property holds for
every $n \ge 3$ and every $k \ge 1$ (Corollary II.4.1) and fails at $n = 2$. The
$O(1/n)$ property fails for every exponent $k \ge 1$ (Theorems III.2 and III.3).
These results therefore answer Problem 8 in the negative, for every exponent
$k \ge 1$. The negative answer is a subsequence ($\limsup$) statement, along
$n = 4p$ for $k = 1$ and along $n = 2^m$ for $k \ge 2$; no lower bound for every
$n$ is asserted. The asymptotic constants in Theorem III.2(iii) and Theorem III.4 are
not effective (no explicit $p_0$ is claimed).

---

## Scope (what is not claimed)

- The complex self-inversive class $CT(n)$: nothing here is claimed for it.
- Problem 3 (minimal rational faces of the full FOIC) is not treated; see the
  `[to check]` credit in Theorem II.4(a).
- The classification of all minimal FOIC faces containing nonzero rational exact
  polynomials on composite $n$ (maximal realizable unions of double-root order
  classes, and non-interlace-rational faces) remains open; Theorem II.4(b) covers
  single order classes $d$ only.
- Problems 5, 6, 7 and 9 of M-R are not treated.
- Theorem III.1(c) is conditional and is not claimed for sectors violating its
  hypotheses (for example at odd prime $n$).
- No explicit threshold $p_0$ is claimed in Theorems III.2(iii) and III.4. That
  $r^* = 3$ minimizes $\delta_r$ along $n = 4p$ is proved only for sufficiently
  large $p$; independent checks verified it numerically for $7 \le p \le 250$,
  and that range is not claimed.
- The limit $c_6 \approx 0.00370$ along $n = 6p$ is an empirical observation, not
  a claim; so are all floating-point ranges quoted in `proof.md`.
- The behaviour of $\operatorname{be}(\operatorname{tgcd}_n^{(k)})$ along sequences
  other than those in Theorems III.2–III.4 is not claimed.
- Results of M-R used as given (not re-proved here): the interlace formula
  (Theorem 4.2), Propositions 3.1(c), 3.4, 6.1 and 7.6, Theorem 6.13, Theorem
  7.5(c) (the hyperplanes $H_r$), Section 8.1 ($\mathrm{BE}(2) = 0$, also derived
  in `proof.md`), and Examples 6.3, 7.1, 7.2 and 7.4; Eq. (16) is re-derived in
  `proof.md`. M-R Theorem 6.7 is used only by the independent checks' exact values of
  $\operatorname{cn}$, not by any proof or certificate. External citations marked
  `[to check]` in `proof.md` (Kozlov 1999, Björner 1995, Hatcher, Dilcher–Robins
  2015, trureturing#19886) were not read.

---

## Change log

- 2026-12-01: composed from three independently checked statements; no later changes.
- 2026-12-02: internal provenance wording removed (file names, commit references,
  review-process labels); no statement changed.
