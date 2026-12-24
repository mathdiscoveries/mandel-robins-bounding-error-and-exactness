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

- **Arnaldo Mandel and Sinai Robins**, *"Dragging the roots of a polynomial to the unit circle"* (`https://arxiv.org/abs/1908.03208`) — Background source that poses the problem or supplies definitions used in this formalization (distinct from the companion paper presenting the proof). Definitions of darga, real trim palindromic space T(n), sigma-basis, pencil p_alpha, interlace number il(p) (Theorem 4.2), circle number cn(p), bounding error be(p) and BE(n), exact locus E(n).
- **Dmitry N. Kozlov**, *"Complexes of directed trees"* (`https://doi.org/10.1006/jcta.1999.2984`, J. Combin. Theory Ser. A 88(1), 1999, 112–122; Zbl 0934.05041) — Classical originator of the homotopy classification of path independence complexes `Ind(P_t) = L_t^2` (Lemma 18), reproved from first principles here in `def_indPath_homotopy_type` as a supporting building block (distinct from the companion paper's applications to Mandel–Robins exactness loci `E(n) \ {0}` and per-cone slices; prior-work searches logged alongside the companion paper did not find those applications, and their novelty remains undetermined). The publisher JCTA PDF at `10.1006/jcta.1999.2984` is paywalled/HTTP 403-gated and was not read directly; verified via Engström `arXiv:math/0508148` (p. 8 & Ref. [12]) and Kozlov `arXiv:math/0210045` (Section 1.1), both read in full on 2026-12-11.
- **Alexander Engström**, *"Complexes of Directed Trees and Independence Complexes"* (`https://arxiv.org/abs/math/0508148`, 8 August 2005; open-access PDF read in full on 2026-12-11) — Section 3, Corollary 3.8 (pp. 6–10) proves the exact suspension recurrence `L_t^2 = Ind(P_t) ≃ Σ L_{t-3}^2` and credits D. N. Kozlov (JCTA 88 (1999), 112–122, Ref. [12]) for the `k = 2` calculation; reproved from first principles here in `def_indPath_homotopy_type`.

## Provenance and Review Status

Generated and checked by AI systems. No human mathematician has yet refereed the proof. Independent mechanical Lean checking and automated editorial review take place in the Palomar submission pipeline after this package is submitted.

Note: Checksums printed in the paper or companion dossier identify the audited source files as of that document's build. `READER_CHECKSUMS.json` maps each shipped file whose bytes differ from those digests to the copy supplied here: `reader_sha256` is the digest of the shipped file in this repository, `source_sha256` is the pre-export source digest before reader-copy edits, and `dossier_sha256` records the pre-edit dossier digest for Lean files whose comments changed after the dossier was built while their Lean code stayed identical. Verification receipts and fidelity manifests (`receipt.json`, `fidelity.json`) are reissued on recertification and do not carry `dossier_sha256` entries in `READER_CHECKSUMS.json` (and appear there only when reader-copy sanitization modifies them), so their digests can differ from the printed ones.
