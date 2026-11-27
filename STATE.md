# Study state

**Last updated** 15:03 UTC on November 27, 2026. Step 3 and the three-residue strengthening are complete.

## Outcome

For every nonzero integer n, equations (26)–(27), positive λ_H and λ_D, and the three axis signs r_L⁺ < 0, r_D⁻ > 0 and r_R⁻ > 0 imply C > 0. Lean proves this as `balance_pos_of_three_residues` with each sign explicit and excludes C = 0 in `no_balance_of_three_residues`. The original six-sign conjectures follow as corollaries. Both angular momenta are free. [Main theorems](lean/BlackLens/Nonexistence.lean), [statement and geometric scope](notes/statement.md).

Under the global hypotheses of Lucietti and Tomlinson this excludes regular asymptotically flat, stationary, biaxisymmetric five-dimensional vacuum black holes with the specified four rods and nondegenerate L(n,1) horizon. The implication from the spacetime to the algebraic conditions is taken from the 2020 and 2021 papers and was independently reviewed. A magnetic field changes the field equations. At n = 0 Lean checks an admissible balanced black ring with C = 0. No candidate with C = 0 appeared for n ≠ 0.

## Steps and assignments

| Step | Completed result | Allocation |
| --- | --- | --- |
| 0 | Six finite-endpoint residues derived and checked. The [residue note](notes/residues.md) records the transition discrepancy in 2021 (12) and the missing n² λ_D in (56). | 2 days, $5k |
| 1 | Three [special cases](RESULTS.md) formalized for all n ≠ 0. The first theorem gives an admissible static n = 1, t = 2 point with C = 14/3. | 2 days, $5k |
| 2 | For arbitrary spins at n = 1, Lean proves C > λ_D(λ_H + λ_D). The infimum of C is zero at the extremal corner. The [scan](notes/exploration-n1.md) gave its smallest sampled C = 1.21657221825 × 10⁻⁵ at (j₁,j₂,λ_D) = (1,0,0.002). | 1 week, $15k |
| 3 | Reflection proves n = −1; the n = 2 certificate extends to every nonzero integer. Reconstructed both coordinate charts, proved the sharp constants on the endpoint-admissible set, and checked the citing literature. | $25k |

The [uniform proof](notes/all-rods.md) gives the multiplier, polynomial cofactors and a reconstruction using three parameters and one polynomial of degree at most two. Lean checks the forward coordinate bridge and both sign arguments. The [necessary conditions](notes/statement.md) suffice for nonexistence. Both sides of the reconstruction were checked with exact polynomial arithmetic.

For ρ = C/[λ_D(λ_H+λ_D)], the sharp lower constants on the endpoint-admissible set are 3/2 at |n|=1, 8/3 at |n|=2, and 2 at |n|≥3. The static family approaches the first two at infinite λ_D. On the exceptional fiber at |n|≥3, an explicit admissible sequence approaches 2. The [spin scans](notes/length-ratio-scan.md) tracked the generic chart; the [exceptional chart](notes/exceptions-nonzero.md) changes the infimum at n = 3 and 10. A rational n=3 witness fails matrix symmetry (16). These sharpness statements refer to the algebraic predicate.

The [literature review](notes/literature-four-rods.md) screened all 12 INSPIRE citing records and searched arXiv. The analytic four-rod S³ result for unrestricted spins and its quantitative bound appear new, subject to indexing limits.

## Verification and budget

The full `./check.sh` passed. The main results use only `propext`, `Classical.choice` and `Quot.sound`. All specialist assignments and independent reviews ended. No open step remains in the approved route.

Per-step token counts through 14:34 UTC, with each step starting at the user’s approval: Step 0 17,602,006, Step 1 16,679,812, Step 2 36,631,857, Step 3 15,538,894. Total 86,452,569, including 84,863,232 cached input. Step 2 includes work recorded after the 14:15 snapshot. The $50k allocation and $25k Step 3 share are budgets. Local records give no billed charges.

The three-residue follow-up used 4,653,834 tokens through 15:03 UTC, bringing the recorded study total to 91,353,100. Usage since the prior snapshot includes the closing messages of Step 3.
