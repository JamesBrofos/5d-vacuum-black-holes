# Study state

**Updated 16:11 UTC on 28 November 2026.** The referee manuscript and the conditional geometric corollary are on `referee-geometric-inputs`, branched from local `main` at `343ff34`. [Manuscript](black-lens-summary.pdf) · [Published inputs](notes/trust-boundary.md) · [General report](REPORT-2026-11-28-general.md)

## Current scope

The four fields of `PublishedGeometricInputs` specify the ordered Weyl rods, spectral boundary solution, smooth ordinary corners and horizon-topology dictionary for one section and one Gram matrix. The checked implication excludes all coprime lens presentations of that section with index at least two. It assumes the regular, positive-mass, asymptotically flat stationary biaxial vacuum class with one connected nondegenerate horizon. [Lean interface and corollary](lean/BlackLens/PublishedGeometricInputs.lean)

The global spacetime-to-rod reduction is a published input. Work on the spacetime formalization stopped after the initial [metric and section definitions](notes/spacetime-target.md) and [lens-space controls](notes/horizon-lens-quotient.md) on `main`. There is no active assignment to extend those modules.

## Section 2 boundary metric

Lean now derives all four native residue signs and every ordinary balance equation from the normalized spectral data, open-rod determinant formula and signature, continuous vanishing at the endpoints, and the published unit-axis slope equations at ordinary corners. A second entry point derives those slope equations from limiting polar metric components on the two incident axes. The global spacetime-to-boundary reduction and horizon topology classification remain published inputs. [Boundary proof](notes/geometric-data-index.md) · [Polar metric theorem](lean/BlackLens/RegularMetricIndex.lean)

## General single-horizon theorem

From the original signed, symmetric, normalized rod data and ordinary balance, Lean proves that the absolute determinant of the two primitive horizon-adjacent vectors is at most one. Both spins, the number of finite axis rods and their distribution about the nondegenerate horizon are arbitrary. The proof gives the stronger unbalanced estimate \(p^2\le\rho_R/\rho_L\), a common positive determinant-one form and a lower bound \(\tanh(\log(p)/k)\) on the greatest absolute relative residue mismatch for \(p\ge2\) and \(k>0\) finite axes. The geometric corollary uses published results on the orbit space, the necessity of the spectral data, corner regularity and horizon topology. Lean results are provisional: awaiting user review. [Statement and sources](notes/general-conjecture.md) · [Proof](notes/general-index-theorem.md) · [Lean theorem](lean/BlackLens/GeneralSingleHorizon.lean)

## Handoff

For review, start with the left and right exterior principal minors in Section 3 and the horizon determinant comparison in Section 4. Section 5 explains the stronger four-rod and five-rod estimates. Appendix B gives the replay commands, the four geometric inputs and the AI-use disclosure. Independent human review of the argument and of the correspondence with the published results is pending. The spherical and ring examples give balanced controls at indices one and zero. Degenerate and multiple horizons are outside this result.
