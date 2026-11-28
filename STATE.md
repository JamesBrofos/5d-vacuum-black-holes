# Study state

**Updated 15:40 UTC on 28 November 2026.** The general single-horizon study and the Section 2 boundary-metric formalization are complete on `main`. [General report](REPORT-2026-11-28-general.md) · [Earlier report](REPORT-2026-11-28-two-spin.md) · [Results](RESULTS.md)

## Section 2 boundary metric

Lean now derives all four native residue signs and every ordinary balance equation from the normalized spectral data, open-rod determinant formula and signature, continuous vanishing at the endpoints, and the published unit-axis slope equations at ordinary corners. A second entry point derives those slope equations from limiting polar metric components on the two incident axes. The global spacetime-to-boundary reduction and horizon topology classification remain published inputs. [Boundary proof](notes/geometric-data-index.md) · [Polar metric theorem](lean/BlackLens/RegularMetricIndex.lean)

## General single-horizon theorem

From the original signed, symmetric, normalized rod data and ordinary balance, Lean proves that the absolute determinant of the two primitive horizon-adjacent vectors is at most one. Both spins, the number of finite axis rods and their distribution about the nondegenerate horizon are arbitrary. The proof gives the stronger unbalanced estimate \(p^2\le\rho_R/\rho_L\), a common positive determinant-one form and a lower bound \(\tanh(\log(p)/k)\) on the greatest absolute relative residue mismatch for \(p\ge2\) and \(k>0\) finite axes. The geometric corollary uses published results on the orbit space, the necessity of the spectral data, corner regularity and horizon topology. Lean results are provisional: awaiting user review. [Statement and sources](notes/general-conjecture.md) · [Proof](notes/general-index-theorem.md) · [Lean theorem](lean/BlackLens/GeneralSingleHorizon.lean)

## Completed assignments

| Specialist | Result |
|---|---|
| A | Original Gram identities for both exterior principal minors. Four rational six-/seven-rod examples test genuine local balance and full open-rod signs. Independent reconstruction verified all four. |
| B | Arbitrary two-sided native transfers, every ordinary corner product, the positive pole measures and the strictly decreasing pressures. The local square-root law is in Lean on both sides. |
| C | Native horizon interpolation, signed inverse poles, common positive form and determinant estimate. The numerical counterexample survey completed 3,672 nonextreme trials on 18 lens diagrams. No candidate met the discovery rule. |
| Director | Integrated the two estimates, established the unbalanced and integral theorems, quantitative gap and norm bound. Added original-data ring and Myers–Perry witnesses, mixed-side index-two/three number-field controls, and the Lean equivalence of regular-parameter and cleared symmetry. |

The full library built in 3,436 jobs and the independent five-rod reconstruction passed. Fresh reviews checked the component proofs, their integration, the Lean statement and the published geometry-to-data implications. The branch contains the raw index theorem at `11d972e` and the both-side local pressure laws at `bd89f87`. [Corner products](notes/general-corner-products.md) · [Exact lens tests](notes/general-mixed-controls.md) · [Counterexample survey](notes/general-search.md)

## Handoff

The study commits are merged into local `main`. A [review manuscript](black-lens-summary.pdf) replaces the one-page abstract and presents the two estimates, geometric hypotheses, examples, and a map to the Lean declarations. Its [LaTeX source](black-lens-summary.tex) includes all four figures.

The result excludes regular lens-space horizons of index at least two in the stated framework. Degenerate horizons and the topology of the domain of outer communication at indices zero and one remain outside the conclusion. For independent review, start with the exterior principal-minor bounds and the horizon determinant bound in the integrated proof, then check the source-to-data implications in the statement. The four-rod exclusion and all five-rod orderings remain in the earlier report. Fixed-family six-rod work ended at the redirect.
