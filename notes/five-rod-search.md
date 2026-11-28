# Searching for simultaneous five-rod balance

**Numerical.** At \(n=-2,-1,0,1,2,3\), all 3,272 accepted spin continuation samples passed the twelve spectral symmetry conditions, eight endpoint signs and floating-point determinant tests throughout the five open rods. In 432 searches imposing both corner conditions, 50 runs returned both equalities and spectral symmetry to tolerance. Of those, 34 violated an endpoint sign with positive horizon length and 16 failed the positive horizon length test. No regular candidate appeared. These are counts of solver runs. The ranges sampled and initial branches do not exhaust the moduli space. [Search script](https://github.com/JamesBrofos/5d-vacuum-black-holes/blob/research-record/scripts/five_rod_search.py) · [Five-rod equations](five-rod-system.md)

For reporting, define the relative gap at the corner joining \(a,b\) by \(b_{ab}=B_{ab}/(\lvert r_a^+\rvert+\lvert r_b^-\rvert)\), with \(B_{ab}=-(r_a^++r_b^-)\). In this table the first two ranges are for the initial spin continuation. The last two columns report independent solver attempts imposing both balances at the same time.

| \(n\) | Continuation attempts | Accepted | \(b_{DE}\) range | \(b_{ER}\) range | Two-balance roots / attempts | Positive horizon, wrong sign |
|---:|---:|---:|---:|---:|---:|---:|
| −2 | 636 | 508 | [−0.314, −0.148] | [0.874, 0.921] | 2/72 | 2 |
| −1 | 714 | 570 | [−0.482, 0.044] | [0.746, 0.888] | 22/72 | 18 |
| 0 | 634 | 496 | [−0.738, 0.596] | [0.475, 0.861] | 9/72 | 9 |
| 1 | 682 | 540 | [−0.372, 0.998] | [0.017, 0.853] | 8/72 | 2 |
| 2 | 640 | 512 | [0.080, 0.806] | [0.476, 0.871] | 8/72 | 3 |
| 3 | 806 | 646 | [−0.187, 0.542] | [0.749, 0.960] | 1/72 | 0 |

The search fixes positive finite lengths, solving for two velocities and four finite Ernst potentials. At nine length pairs, ranging from 0.12 to 6 in each length, it finds static seeds by nonlinear least squares with several initial guesses. Three additional seeds from the [exact static family](five-rod-static.md) were supplied at each of \(n=2,3\), with coincident length pairs merged. From each endpoint-admissible static seed it follows sixteen evenly spaced directions in the \((j_1,j_2)\) plane. A failed step triggers a solver using all symmetry equations, and failure of both solvers ends that ray. Acceptance requires positive lengths, spectral symmetry residual at most \(10^{-8}\) in maximum absolute norm and strict endpoint signs. The separately computed whole-rod signature test uses the cubic of the [corner note](five-rod-corners.md), subdividing its Bernstein coefficients when necessary. It uses floating point with a relative margin \(10^{-12}\) on each tested coefficient set.

For simultaneous balance, the solver varies both spins, both velocities and all four finite-rod potentials, holding both positive lengths fixed. Initial points come from the smallest observed relative gaps, a seeded random selection of accepted samples, perturbations and independent random starts. The fourteen raw residuals are the twelve symmetry coefficients and \(B_{DE},B_{ER}\), with acceptance threshold \(10^{-8}\). Any positive-length, endpoint-admissible point with symmetry to tolerance and *either* both raw gaps or both relative gaps within \(10^{-8}\) triggers a stop. The algorithm does not discard such a candidate merely because its open-rod test is pending.

For example, a rejected \(n=2\) two-balance root at \((d,e)=(0.2,1)\) gave the eight residues \((4.21716,-0.25109,-0.83860,14.08456,0.05572,-0.05572,-0.58941,0.58941)\) in the order \((L^+,H^-,H^+,D^-,D^+,E^-,E^+,R^-)\). Both raw gaps were below \(6\times10^{-15}\); four endpoint signs failed. The full spin continuation prints representative states, all eight residues, both gaps and the spectral symmetry norm for each winding. [Reproduction](https://github.com/JamesBrofos/5d-vacuum-black-holes/blob/research-record/scripts/five_rod_search.py)

## A rotating solution of the outer corner equation

A separate search started near the four-rod balanced ring at \(n=1\), with \(d=0.01\), \(e=9/7\), \(j_2=0\). Changing \(j_1\) from 1.145 to 1.160 changed \(B_{ER}\) from approximately \(+0.005845\) to \(-0.005986\), with strict endpoint and open-rod determinant signs at both points. Solving the outer balance and gauge equations at \(j_1\simeq1.152451642013\) gave
\[
 (r_L^+,r_H^-,r_H^+,r_D^-,r_D^+,r_E^-,r_E^+,r_R^-)
 \simeq (-0.124365,-0.367628,0.5,156.164828,-152.683431,0.165375,-0.665540,0.665540).
\]
The twelve symmetry residuals were below \(9\times10^{-14}\), \(\lvert B_{ER}\rvert<4\times10^{-16}\), and \(B_{DE}\simeq152.518\). Continuing on this outer-balance equation in both finite lengths and the second spin yielded a further 528 accepted sample evaluations. The smallest observed \(\lvert b_{DE}\rvert\) was about 0.5992, at \((d,e,j_1,j_2)\simeq(0.056,0.05,0.941639,-0.07)\) with \(B_{DE}\simeq4.45055\). The anchor now has a separate [rational interval proof](five-rod-rotating-corner.md) that the outer gap vanishes and the inner gap exceeds 152. The other continuation samples satisfy the outer equation to the stated numerical tolerance. The separate [exact static example](five-rod-corners.md) has the other corner equation zero at \(n=3\). [Outer-balance continuation](https://github.com/JamesBrofos/5d-vacuum-black-holes/blob/research-record/scripts/five_rod_ring_corner.py)
