# Formalization Scope & Barrier Record (`mandel-robins-bounding-error-and-exactness`)

## Formalization Status: 0 Formalization Barriers Remain (`61/61` Compared Theorems Pure-Kernel)

All **61 of 61 compared theorems** (`656` audited declarations in `MandelRobinsBoundingErrorAndExactness/Verify.lean`) are proved unconditionally in pure-kernel Lean 4 + Mathlib with **0 formalization barriers remaining**:
- `Challenge.lean`, `Spec.lean`, and internal specification-template files hold statement placeholders only; `Solution.lean` and all proof files contain zero `sorry` (`0 sorryAx` in `axioms.out`).
- Zero `native_decide`, zero custom axioms, and zero external hypotheses; standard axioms `{propext, Classical.choice, Quot.sound}` only.

## Unformalized Remarks Outside the Tracked Claims

- **`p = 23` Sturm failure remark:** The `p = 23` Sturm failure noted in companion prose is an unformalized computational remark outside the 52 numbered claims of the paper and the 61 compared Lean theorems (the 52 claims and nine foundational properties).

## Prior-Work Attribution Boundary

- **Path independence complexes (`Ind(P_t) = L_t^2`, Lemma 18):** `def_indPath_homotopy_type` proves the homotopy classification from first principles in pure-kernel Lean 4 without external axioms, crediting **D. N. Kozlov** (1999, `https://doi.org/10.1006/jcta.1999.2984`, classical originator; paywalled/HTTP 403-gated, verified via Engström `arXiv:math/0508148` p. 8 and Kozlov `arXiv:math/0210045` Section 1.1) and **A. Engström** (2005, `https://arxiv.org/abs/math/0508148`, open-access PDF read in full on 2026-12-11, Section 3 Corollary 3.8).
- **Mandel and Robins (2019):** `https://arxiv.org/abs/1908.03208` poses Problems 1, 2, 4, 8, and 10 and supplies the background definitions (`T(n)`, `il`, `cn`, `be`, `BE(n)`, `E(n)`).

Generated and checked by AI systems. No human mathematician has yet refereed the proof.
