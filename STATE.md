# Study state

**Updated 16:26 UTC on 28 November 2026.** The referee manuscript and the conditional geometric corollary are on `referee-geometric-inputs`, branched from local `main` at `343ff34`. [Manuscript](black-lens-summary.pdf) · [Published inputs](notes/trust-boundary.md) · [General report](REPORT-2026-11-28-general.md)

## Current scope

The four fields of `PublishedGeometricInputs` specify the ordered Weyl rods, spectral boundary solution, smooth ordinary corners and horizon-topology dictionary for one section and one Gram matrix. The checked implication excludes all coprime lens presentations of that section with index at least two. It assumes the regular, positive-mass, asymptotically flat stationary biaxial vacuum class with one connected nondegenerate horizon. [Lean interface and corollary](lean/BlackLens/PublishedGeometricInputs.lean)

The global spacetime-to-rod reduction is a published input. Work on the spacetime formalization stopped after the initial [metric and section definitions](notes/spacetime-target.md) and [lens-space controls](notes/horizon-lens-quotient.md) on `main`. There is no active assignment to extend those modules.

## Section 2 boundary metric

Lean now derives all four native residue signs and every ordinary balance equation from the normalized spectral data, open-rod determinant formula and signature, continuous vanishing at the endpoints, and the published unit-axis slope equations at ordinary corners. A second entry point derives those slope equations from limiting polar metric components on the two incident axes. The global spacetime-to-boundary reduction and horizon topology classification remain published inputs. [Boundary proof](notes/geometric-data-index.md) · [Polar metric theorem](lean/BlackLens/RegularMetricIndex.lean)

## General single-horizon theorem

From the original signed, symmetric, normalized rod data and ordinary balance, Lean proves that the absolute determinant of the two primitive horizon-adjacent vectors is at most one. Both spins, the number of finite axis rods and their distribution about the nondegenerate horizon are arbitrary. The proof gives the stronger unbalanced estimate \(p^2\le\rho_R/\rho_L\), a common positive determinant-one form and a lower bound \(\tanh(\log(p)/k)\) on the greatest absolute relative residue mismatch for \(p\ge2\) and \(k>0\) finite axes. The geometric corollary uses published results on the orbit space, the necessity of the spectral data, corner regularity and horizon topology. Lean results are provisional: awaiting user review. [Statement and sources](notes/general-conjecture.md) · [Proof](notes/general-index-theorem.md) · [Lean theorem](lean/BlackLens/GeneralSingleHorizon.lean)

## Referee checks

Both the static Tangherlini hole and a balanced rotating ring supply all four fields of the published interface. Lean verifies their explicit Gram blocks, whole-rod signatures, horizon images, topology dictionaries and ordinary-corner slopes. The ring has index zero and slopes of opposite sign at its single ordinary corner. Its Lean Gram function uses a radial extension of the physical boundary values. Exact substitution in Harmark’s metric checks all four boundary matrices. [Full Lean instances](lean/BlackLens/PublishedExampleWitnesses.lean) · [Sphere](notes/published-sphere-example.md) · [Ring](notes/published-ring-example.md)

The two normalized exterior terms agree identically before balance. The full Gram determinant in two orders proves the identity. The worked static four-rod example of index two gives equal margins of one quarter and horizon product 21/4. [Proof and controls](notes/general-exterior-equality.md)

## Handoff

The manuscript, README and citation audit are ready for independent human review. Begin with §§3–4 for the inequalities and Appendix B for the assumptions and the scope of the explicit witnesses. The audit gives the source locators and the complete Khuri–Weinstein–Yamada L(9,7) rod list. Degenerate and multiple horizons fall outside the geometric exclusion. [Citation audit](notes/citation-audit.md) · [Verification commands](README.md)
