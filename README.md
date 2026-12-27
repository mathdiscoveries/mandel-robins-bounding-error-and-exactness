# Mandel-Robins bounding error, exactness, and topology of real trim palindromic and trimmed gcd polynomials (Problems 1, 2, 4, 8, and 10)

Lean 4 + Mathlib formalization packaged for the Palomar Registry.

- **Author / Maintainer:** Tyler B. Hughes
- **Companion page:** https://mathdiscoveries.org/results/mandel-robins-bounding-error-and-exactness
- **Repository:** https://github.com/mathdiscoveries/mandel-robins-bounding-error-and-exactness
- **License:** Apache-2.0

## Build and Check

```bash
lake build
```

`Challenge.lean`, `Spec.lean`, and internal specification-template files hold statement placeholders only, while `Solution.lean` and all proof files in the audited `MandelRobinsBoundingErrorAndExactness/` library contain zero `sorry` (`0 sorryAx` in `axioms.out`), zero `native_decide`, and standard axioms only (`propext`, `Quot.sound`, `Classical.choice`). Local axiom checking in `MandelRobinsBoundingErrorAndExactness/Verify.lean` verifies 656 declarations across the library. Palomar Comparator checks `Solution.lean` against `Challenge.lean` after submission.

## Prior Work and Antecedents

- **Arnaldo Mandel and Sinai Robins**, *"Dragging the roots of a polynomial to the unit circle"* (`https://arxiv.org/abs/1908.03208`) — Source of the problem and of the definitions used in this formalization (distinct from the companion paper presenting the proof). This package also formalizes Theorem 4.2 of this source, the interlace formula, as the compared theorem `def_il_interlace_formula` (Definition 6 of the companion paper). Definitions of darga, real trim palindromic space T(n), sigma-basis, pencil p_alpha, interlace number il(p) (Theorem 4.2), circle number cn(p), bounding error be(p) and BE(n), exact locus E(n).
- **Dmitry N. Kozlov**, *"Complexes of directed trees"* (`https://doi.org/10.1006/jcta.1999.2984`, J. Combin. Theory Ser. A 88(1), 1999, 112–122; Zbl 0934.05041) — Classical originator of the homotopy classification of path independence complexes `Ind(P_t) = L_t^2` (Lemma 18), reproved from first principles here in `def_indPath_homotopy_type` as a supporting building block (distinct from the companion paper's applications to Mandel–Robins exactness loci `E(n) \ {0}` and per-cone slices; prior-work searches logged alongside the companion paper did not find those applications, and their novelty remains undetermined). The publisher JCTA PDF at `10.1006/jcta.1999.2984` is paywalled/HTTP 403-gated and was not read directly; verified via Engström `arXiv:math/0508148` (p. 8 & Ref. [12]) and Kozlov `arXiv:math/0210045` (Section 1.1), both read in full on 2026-12-11.
- **Alexander Engström**, *"Complexes of Directed Trees and Independence Complexes"* (`https://arxiv.org/abs/math/0508148`, 8 August 2005; open-access PDF read in full on 2026-12-11) — Section 3, Corollary 3.8 (pp. 6–10) proves the exact suspension recurrence `L_t^2 = Ind(P_t) ≃ Σ L_{t-3}^2` and credits D. N. Kozlov (JCTA 88 (1999), 112–122, Ref. [12]) for the `k = 2` calculation. The compared theorem `def_indPath_homotopy_type` proves the resulting classification from first principles. The recurrence is a step of its proof, `indPathStepPointed` for `t ≥ 4`, with the suspension realized as the join of `Ind(P_2)` and `Ind(P_{t-3})`.
- **Karl Dilcher and Sinai Robins**, *"Zeros and irreducibility of polynomials with gcd powers as coefficients"* (`https://doi.org/10.1007/s11139-014-9579-2`, Ramanujan J. 36(1–2), 2015, 227–236) — Studies the polynomials `∑_{j=0}^n gcd(n,j)^k x^j`, whose trimmed versions are the `tgcd_n^(k)` of this package. Mandel and Robins (arXiv:1908.03208v3, Section 9.1, p. 47) quote its Proposition 1, which gives the value `n^k + tgcd_n^(k)(e^(2πim/n)) = ∑_{d | gcd(m,n)} d J_k(n/d)` for every integer m, with J_k Jordan's totient. For n >= 3 and k >= 1, the compared theorem `thm_III_1_a` contains this formula in an equivalent form (its second and third clauses together) and proves it. The full text is paywalled and was not read; the statement is taken from the quotation by Mandel and Robins.
- **Allen Hatcher**, *"Algebraic Topology"* (`https://pi.math.cornell.edu/~hatcher/AT/`, Cambridge University Press, Cambridge, 2002) — Used in the written proof of Theorem II.3 in the companion paper (Section 4.2): Proposition 0.17 (p. 15), Proposition 0.19 (p. 16) and Corollary 4G.3 (p. 459, Nerve Theorem). Read in part: Chapter 0, pp. 15–16, and Section 4G, p. 459, from the author's open-access PDFs on 2026-12-02. The Lean proofs of Theorem II.3(a) and (b) do not cite it: they prove the nerve and gluing steps independently, in `cubicalNerveEquiv`, `cubicalNervePointed` and `cubicalCollarGluing`.

## Provenance and Review Status

Generated and checked by AI systems. No human mathematician has yet refereed the proof. Independent mechanical Lean checking and automated editorial review take place in the Palomar submission pipeline after this package is submitted.

Note: `READER_CHECKSUMS.json` maps each shipped file whose bytes differ from the audited source file to the copy supplied here: `reader_sha256` is the digest of the shipped file in this repository, and `source_sha256` is the digest of the source file before reader-copy edits. A Lean file whose comments changed after the audit, with its Lean code unchanged, also carries its digest at the audit.
