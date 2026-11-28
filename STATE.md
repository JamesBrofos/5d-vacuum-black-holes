# Study state

**Updated 10:58 UTC on 28 November 2026.** The original four-rod study and the [overnight brief](briefs/2026-11-27-overnight.md) are complete. The joint-balance run is active on `joint-balance-2026-11-28` until 20:58:05 UTC or the budget threshold. The overnight work is on `overnight-2026-11-27`, based on `main` at `5797d98`. [Morning report](REPORT-2026-11-28-overnight.md) · [Result register](RESULTS.md)

## Four rods

**Lean.** For each integer \(n\ne0\), the moduli equations (26)–(27), positive lengths, and \(r_L^+<0,r_D^->0,r_R^->0\) imply \(C>0\) for unrestricted spins. The geometric corollary excludes a regular, asymptotically flat, stationary, biaxisymmetric vacuum solution with the specified four rods and a nondegenerate horizon. Smooth-corner derivative matching and the general rod solution are geometric inputs from Lucietti and Tomlinson. [Nonexistence.lean](lean/BlackLens/Nonexistence.lean) · [Geometric scope](notes/statement.md)

**Lean, provisional: awaiting user review.** The common-endpoint matrices give all six residues. Finite gauge matching and the asymptotic charge limits give (27) and (26). Open-rod signature and degeneration of the endpoint determinants imply all six strict residue signs. Lean checks the static \(n=1,t=2\) example and the balanced \(n=0\) ring, including the open semi-infinite rods. The asymptotic substitution (25) is derived by exact matrix arithmetic. [Reduction](notes/four-rod-reduction.md) · [Endpoint signs](notes/four-rod-endpoint-signs.md)

**Lean, provisional: awaiting user review.** For \(\rho=C/[\lambda_D(\lambda_H+\lambda_D)]\) and \(|n|\ge3\), the strict bound \(\rho>2\) now covers both charts. The infima \(3/2,8/3,2\) for \(|n|=1,2,\ge3\) follow using exact limiting families outside Lean. The exceptional \(n=3\) rational witness meets the algebraic signs and fails matrix symmetry. At the ring \(F=0\) and \(\rho=0\). [Exceptional bound](notes/exceptional-bound.md) · [Main-chart identity](notes/identity.md)

Earlier steps established the static and singly spinning cases, the \(n=1\) certificate and reflection, and the general certificate. The \(n=1\) scan minimum was \(1.21657221825\times10^{-5}\) at \((j_1,j_2,\lambda_D)=(1,0,0.002)\). The literature review screened 12 citing records. [Scan](notes/exploration-n1.md) · [Literature](notes/literature-four-rods.md)

## Five rods

**Exact computation.** For finite vectors \((n,1),(n-1,1)\), both single-rod collapses recover a four-rod system. Distinct static and rotating solutions of the five-rod boundary equations satisfy full signature and balance one corner. The other gap is strictly positive in each case. **Lean, provisional: awaiting user review.** Positive-length static gauge data cannot satisfy both corner conditions at \(n=1,2\). [System](notes/five-rod-system.md) · [Static proof](notes/five-rod-static.md) · [Rotating certificate](notes/five-rod-rotating-corner.md)

**Numerical.** No joint-balance candidate passed the length and endpoint tests in 432 targeted solves. General rotating five-rod nonexistence is open. The next mathematical target is to use the full matrix equations in the conditional corner identity. [Scan](notes/five-rod-search.md) · [Identity](notes/five-rod-corners.md)

## Verification and budget

The complete build passed. New main statements use only `propext`, `Classical.choice` and `Quot.sound`. The earlier approved steps used 17,602,006, 16,679,812, 36,631,857 and 15,538,894 recorded tokens respectively (86,452,569 total). The three-residue follow-up snapshot reached 91,353,100. Historic allocations totalled $50k, with no billed charges available. The overnight per-task counters and charges were unavailable from the permitted workspace and session interfaces. The four task allocations were 10M, 10M, 50M and 70M tokens under the 150M overall ceiling.

## Assignments

| Task | Assignment |
| --- | --- |
| A | Exact eliminant and negative-N example complete; fresh review before Lean |
| B | Both surfaces at n = −3 through 4; following n=1 near-candidates toward an extremal collapse |
| D | Completed, primary rod comparisons in [literature note](notes/five-rod-literature.md) |
| C | Exact general corner products, finite E-collapse separation; fresh review |
| E | E1 reduction awaiting review; E2 split system and cubic-field examples complete; E3 other single-spin windings |

[Active brief](briefs/2026-11-28-joint-balance.md) · [Current report](REPORT-2026-11-28.md)
