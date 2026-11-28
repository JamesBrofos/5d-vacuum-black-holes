# Strict local minima of the remaining six-rod balance equation

On the primitive ring layout \(L,H,L,(1,1),L,R\) there are two strict local minima of the remaining relative gap at \(h=1/25\), one on each surface of [simultaneous two-corner balance](ring-partial-balances.md). The finite lengths and spin ratio are allowed to vary. These minima have positive remaining gap and strict native signature on every open rod.

| Exact balanced corners | Remaining relative gap | Remaining raw gap | \(d g/d\log h\) on the stationary branch |
|---|---:|---:|---:|
| 1, 2 | 0.3335777107919721 | 2.542185353933607 | 0.123659911984330 |
| 1, 3 | 0.4303718293530547 | 4.244270737246754 | 0.210471746731353 |

Each displayed number is within \(10^{-15}\) of the exact value. The constrained Hessian has two positive eigenvalues. Along each local stationary branch, decreasing the horizon length from \(h=1/25\) decreases the minimum. No positive global lower bound on a full branch follows from these examples.

## Proof by interval contraction

At fixed \(h\), take 12 variables \(z\) consisting of eight native unknowns, three finite lengths and the spin ratio. For better conditioning the checker uses affine coordinates centered at the numerical seed and scales each variable by its magnitude, with a floor of \(10^{-4}\). Let \(M(z)\) be the column of eight lower gauges followed by the two selected relative gaps, and \(g(z)\) the remaining relative gap. At signed data a relative gap is a smooth rational expression in the native residue pair; its denominator is the strictly positive sum of the two magnitudes. In both examples the local graph parameters are the middle length and spin ratio. Denote these two free columns by \(u\) and the ten dependent columns by \(v\). Put
\[
  V=\begin{pmatrix}-M_v^{-1}M_u\\ I_2\end{pmatrix},\quad
  \lambda=g_v M_v^{-1},\quad
  H=\nabla^2g-\sum_i\lambda_i\nabla^2M_i.
\]
Here the coordinates have been reordered as \((v,u)\). The stationarity equations are \(g_z V=0\) together with \(M=0\). Since \(M_z V=0\) identically wherever \(M_v\) is invertible and the free rows of \(V\) are constant, differentiating yields \(D(g_z V)[w]=w^THV\). The Hessian on the surface at a stationary point is therefore \(V^THV\). The Jacobian of the augmented system has top block \(M_z\) and bottom block \(V^T H\). These formulas require only first and second derivatives of the original native equations.

The checker uses 640-bit interval jets. For each of the two tangent columns \(t\), polarization extracts \(e_i^T Ht\) from the second Taylor coefficients in the three directions \(e_i+t,e_i,t\), holding \(\lambda\) fixed while forming \(H\). In a radius-\(10^{-56}\) cube in normalized coordinates, interval inversion and a contraction test prove existence and uniqueness of an exact root of all 12 equations. The determinant of \(M_v\) stays nonzero, and the positive first diagonal entry and positive determinant of the restricted 2-by-2 Hessian establish each strict minimum. The two raw gaps left over in the table are undoubled LT residue differences. The branch derivative in the table is \(h(g_h-\lambda M_h)\); all terms containing parameter motion cancel at a constrained stationary point. [Stationarity and interval checker](../scripts/ring_partial_critical.py)

Run `uv run python scripts/ring_partial_surface_search.py --iterations 35` to generate the two seeds. Then run `uv run python scripts/ring_partial_critical.py --key '0-0-one3-fixed horizon-fixed-relative'` and change the leading zero to one for corners 1 and 3. The full raw-or-relative discovery screen runs on real Newton and line-search trials. A pair of exactly balanced corners is a partial solution; the third gap in the table rules out full balance at each certified point. [Surface descent](../scripts/ring_partial_surface_search.py) · [Surface data](../data/ring-partial-surface-search.json)

The 16 projected descents used four starting enclosures, raw and relative objectives, and fixed and variable horizon length. They made 43,830 monitored evaluations, accepted 537 descent steps, and detected no sign reversal of the remaining gap. On the first two seeds the free-horizon relative descents reduced the remaining gaps to about 0.04324 and 0.05225; their raw gaps were 2.80125 and 2.89966. At those two endpoints, \((s/h,S/h)\) is (0.61651, 0.63482) and (0.62109, 0.64458), respectively. Both satisfy the [uniform raw-defect estimate](ring-terminal-raw-bound.md). At the final, separately certified stationary points described below, both ratios are close to 1/3. The strict local minima at fixed \(h\) are compatible with lower relative gaps after changing the horizon length.

For a sequence of individually certified stationary points vary \(h\), predict the positive lengths and native jumps and apply the same augmented interval contraction at each accepted step. Every step certifies an isolated root with a positive constrained Hessian and checks every open rod. Certification at isolated parameter values does not enclose the full interval between two neighboring values. Run the critical checker on either key with `--path-end 0.000001 --cap 570`. [Pair 1, 2](../data/ring-critical-path-12.json) · [Pair 1, 3](../data/ring-critical-path-13.json)

At exactly \(h=10^{-6}\) both paths reach certified strict minima, after 286 and 288 isolated enclosures respectively, including the starting value. The remaining relative gaps are 0.0021621606963427573 and 0.0021649712531002152. The remaining raw gaps are 3.7416217754201254 and 3.7497329285937838, respectively. At the final points a radius of \(10^{-72}\) in normalized coordinates was used to keep the full spectral-skew enclosure sharp.
