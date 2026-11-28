# Overnight report · 28 November 2026

**No candidate regular five-rod solution appeared.** Either corner can balance individually. Whether rotation can balance both on the same solution remains open.

| Task | Result and status |
| --- | --- |
| 1. Four-rod bound | **Lean.** For every endpoint-admissible point with \(\lvert n\rvert\ge3\), including the exceptional chart, \(C/[\lambda_D(\lambda_H+\lambda_D)]>2\). The sequence approaching 2 remains exact computation outside Lean. |
| 2. Main-chart identity | **Lean and exact computation.** The square in \(1+r(n^2/F-1)\) comes from rescaling the second angular equation. At the balanced ring, \(r=4/3\), \(F=0\), and the two corner residues cancel. Substituting \(n=0\) in the quotient would incorrectly give \(-1/3\). [Derivation](notes/identity.md) |
| 3. Four-rod reduction | **Lean.** The 2020 transfer matrices give all six residues, (27) from finite gauge matching, and (26) from the two asymptotic charges. Open-rod signature and endpoint determinant degeneration imply all six strict signs. **Exact computation** recovers (25). The rod solution and smooth-corner derivative matching remain geometric inputs from 2020. [Reduction](notes/four-rod-reduction.md) |
| 4. Five rods | **Lean.** Static data cannot balance both corners at \(n=1,2\). **Exact computation.** Both single-rod collapses recover the four-rod system. A static \(n=3\) point balances the inner corner with outer gap in \((3,4)\). A rotating \(n=1\) point balances the outer corner with inner gap in \((152,153)\). Both pass the signature tests on every open rod. [Static obstruction](notes/five-rod-static.md) · [Rotating certificate](notes/five-rod-rotating-corner.md) |

**Numerical search.** Across six windings, 3,272 samples passed the rod tests. Of 432 simultaneous-balance searches, 50 runs reached both equalities to tolerance. An endpoint sign excluded 34 and a nonpositive horizon length excluded 16. **Next step.** Use full spectral symmetry to bound the remaining corner gap on the locus where the first vanishes. An exact counterexample shows that rod signatures alone cannot prove the proposed conditional inequality. [Search](notes/five-rod-search.md) · [Conditional identity](notes/five-rod-corners.md)

**Verification and accounting.** All new main Lean statements are provisional, awaiting user review. The full build passed with only the three standard axioms in the main proofs. Per-task token counts for tasks 1–4 were unavailable from the permitted workspace and session interfaces. Actual consumption against the 150M ceiling could not be verified.

**Local branch** `overnight-2026-11-27` from `5797d98`. Setup `ae88692`. Tasks 1–2 `714ec45 f0bd4ce`. Task 3 `9425ecc f5b1c46 86e3687 984b435 65cb61c`. Task 4 `81d14df e8f9120 85b4dd0`. The closing commit contains this report, state and log.
