# The single-horizon index theorem · 28 November 2026

**Lean, provisional: awaiting user review.** For a single nondegenerate horizon, signed symmetric normalized rod data with every ordinary axis corner balanced satisfy \(p=|\det(v_H^-,v_H^+)|\le1\). The theorem allows arbitrary primitive axial vectors, both angular momenta, and any finite number of rods on either side. Together with the published geometry-to-data and horizon-topology results, this excludes regular \(L(p,q)\) horizons with \(p\ge2\) in the five-dimensional asymptotically flat, stationary, biaxisymmetric vacuum class specified in the statement. [Precise hypotheses and geometric inputs](notes/general-conjecture.md) · [End-to-end Lean theorem](lean/BlackLens/GeneralSingleHorizon.lean)

**Proof.** On each side let \(\rho_L,\rho_R\) be the product of the upper-to-lower residue magnitude ratios at ordinary corners, in physical left-to-right order. Principal minors of the two exterior Gram matrices bound the endpoint residues. On the horizon, interpolation gives one positive determinant-one form for the two independent neighboring axial vectors. Each squared norm is at most \(\sqrt{\rho_R/\rho_L}\). For parallel neighbors rescaling along their common line gives the same bound. Consequently
\[
               p^2\le\rho_R/\rho_L .
\]
Full balance sets both products to one. For \(k>0\) finite axes and \(p\ge2\), at least one absolute normalized residue mismatch is at least \(\tanh(\log(p)/k)\). The four-rod winding term is \(p^2=n^2\), and the split five-rod quadratic-form bound is the corresponding two-vector bound at \(k=2\). An initial mixed-minor estimate diverged on Myers–Perry near extremality. Adding the exterior time rows and using the horizon determinant gives the uniform bound. [Integrated proof](notes/general-index-theorem.md) · [Exterior induction](notes/general-index-form.md) · [Horizon form](notes/general-horizon-form.md)

**Corner law and exact controls.** At an ordinary corner at distance \(s\) from the horizon, the product of the two positive doubled residue magnitudes is \(\det(v_i,v_{i+1})^2P(s)\), with \(P(s)\ge 1+1/s\) strictly decreasing outwards on each side. At a locally balanced admissible corner both magnitudes are \(\sqrt{P(s)}\). Rational six- and seven-rod examples have individual balanced corners. One seven-rod example gives successive equal pairs of magnitudes \(2\) and \(3/2\). Separate, non-coordinate mixed-side controls at indices two and three satisfy both unbalanced inequalities by exact number-field arithmetic. The balanced index-zero black ring passes the original system, and rotating Myers–Perry attains equality at index one. [Corner products](notes/general-corner-products.md) · [Rational controls](notes/general-balanced-corner-controls.md) · [Mixed lens controls](notes/general-mixed-controls.md)

**Numerical counterexample search.** All 3,672 trials on 18 six- and seven-rod diagrams completed, with sampled indices \(2,3,4,5,7,8,13\) and \(\lambda_H\ge0.08\). No trial triggered the discovery rule. The smallest observed maximum absolute relative gap was 0.5247341820 for six rods and 0.5875897933 for seven, both at index two. All 981 signed two-spin stage records passed numerical tests over every open rod. Independent Sturm checks on rationalized coordinates confirmed the open-rod signs at all 18 diagram minima. Of 14,688 fits, 3,812 reached their iteration limit. [Search protocol, individual diagrams and reproduction](notes/general-search.md)

**Verification and review.** The full Lean build passed in 3,436 jobs. All six main statements and both local balance laws use only `propext`, `Classical.choice` and `Quot.sound`. The independent five-rod reconstruction passed. Fresh reviews checked the proof, the exported theorem and the physical assumptions. For user review, start with inequalities (2) and (3) in the proof and the geometric corollary in the statement. [Two inequalities](notes/general-index-theorem.md) · [Source assumptions](notes/general-conjecture.md) · [Local balance in Lean](lean/BlackLens/GeneralCornerPressureProduct.lean)

**Commits.** Branch `two-spin-2026-11-28` contains the preceding item at `d6218f2`, the general statement at `68ed488`, reviewed proof at `d5835fc`, numerical survey at `02d4db5`, end-to-end Lean theorem at `11d972e`, geometric source check at `fb9a81a`, partial-balance controls at `8ad670b` and local pressure laws at `bd89f87`. The redirected queue finished before the 22:05:01 UTC stop time. [Earlier run](REPORT-2026-11-28-two-spin.md) · [Research log](log/2026-11-28.md)

| Task | Wall time | Uncached input | Output | Total including cached input |
|---|---:|---:|---:|---:|
| Direction, integrated proof and reviews | 41m 00s | 592,521 | 151,528 | 48,849,265 |
| Exterior Gram estimates | 34m 09s | 202,721 | 108,867 | 28,260,388 |
| Horizon interpolation | 25m 54s | 314,738 | 66,373 | 15,149,239 |
| General transfers and corner pressures | 40m 35s | 233,000 | 118,101 | 25,359,741 |
| Numerical survey and replay | 27m 35s | 98,965 | 33,206 | 5,553,483 |
| Additional exact corner controls and review | 3m 05s | 54,412 | 11,892 | 2,174,336 |
| **General work through 14:23:09 UTC** | **41m 09s elapsed** | **1,496,357** | **489,967** | **125,346,452** |

Task times span each group’s first and last recorded usage events and overlap. The counts start at the 13:42 UTC redirect. [Repository usage counter](scripts/token_usage.py)
