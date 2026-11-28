# Study state

**Updated 15:55 UTC on 28 November 2026.** The first spacetime formalization step and the original single-horizon index study are on local `main`. [Outer spacetime statement](notes/spacetime-target.md) · [General report](REPORT-2026-11-28-general.md) · [Results](RESULTS.md)

## Full spacetime formalization

The first step defines a five-dimensional smooth Lorentzian vacuum metric, a flat end and stationary biaxial action, causal reachability, and a candidate embedded section on the regular future boundary. Minkowski space realizes the vacuum equation and the end/action definitions. [Vacuum proof](notes/spacetime-vacuum.md) · [Causal definitions](lean/BlackLens/SpacetimeCausality.lean) · [Physical structures](lean/BlackLens/SpacetimeHorizonSection.lean)

The same intrinsic section predicate admits the sphere, ring and every coprime lens quotient. At index at least two the quotient is not simply connected and fails the no-lens conclusion. These controls test topology before taking the field equations and boundary conditions into account. [Lens model and tests](notes/horizon-lens-quotient.md)

Next step: formalize the exterior slice, its manifold boundary, the once-per-generator condition on the regular future portion, and nondegeneracy. Check the scope against the published hypotheses and known spacetime examples. The global orbit-space theorem, mass normalization, spectral reduction and identification of the actual section topology remain open in Lean.

## Section 2 boundary metric

Lean now derives all four native residue signs and every ordinary balance equation from the normalized spectral data, open-rod determinant formula and signature, continuous vanishing at the endpoints, and the published unit-axis slope equations at ordinary corners. A second entry point derives those slope equations from limiting polar metric components on the two incident axes. The global spacetime-to-boundary reduction and horizon topology classification remain published inputs. [Boundary proof](notes/geometric-data-index.md) · [Polar metric theorem](lean/BlackLens/RegularMetricIndex.lean)

## General single-horizon theorem

From the original signed, symmetric, normalized rod data and ordinary balance, Lean proves that the absolute determinant of the two primitive horizon-adjacent vectors is at most one. Both spins, the number of finite axis rods and their distribution about the nondegenerate horizon are arbitrary. The proof gives the stronger unbalanced estimate \(p^2\le\rho_R/\rho_L\), a common positive determinant-one form and a lower bound \(\tanh(\log(p)/k)\) on the greatest absolute relative residue mismatch for \(p\ge2\) and \(k>0\) finite axes. The geometric corollary uses published results on the orbit space, the necessity of the spectral data, corner regularity and horizon topology. Lean results are provisional: awaiting user review. [Statement and sources](notes/general-conjecture.md) · [Proof](notes/general-index-theorem.md) · [Lean theorem](lean/BlackLens/GeneralSingleHorizon.lean)

## Handoff

The study commits are merged into local `main`. A [review manuscript](black-lens-summary.pdf) replaces the one-page abstract and presents the two estimates, geometric hypotheses, examples, and a map to the Lean declarations. Its [LaTeX source](black-lens-summary.tex) includes all four figures.

The result excludes regular lens-space horizons of index at least two in the stated framework. Degenerate horizons and the topology of the domain of outer communication at indices zero and one remain outside the conclusion. For independent review, start with the exterior principal-minor bounds and the horizon determinant bound in the integrated proof, then check the source-to-data implications in the statement. The four-rod exclusion and all five-rod orderings remain in the earlier report. Fixed-family six-rod work ended at the redirect.
