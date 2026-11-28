# Independent review of the seven-rod projection gap

**Accepted as a hand proof with exact rational and interval checks.** Assume mass-normalized signed LT data with positive lengths, primitive integral generators, unimodular ordinary junctions, and balance at all four ordinary corners. Orient the smaller exterior pivot to the left and take the diagram \(L,R,(1,1),(2,1),H,(2,1),R\), with \(\sigma=j_1>0>j_2\). Let \(X,B\) be the distance-weighted exterior time masses at the lower and upper horizon endpoints and \(T\) the common positive determinant in the two balanced horizon radicals. Then
\[
 \frac{|2j_1+j_2|}{\sqrt T}\ \ge\ \max(X,B)\ >\ \frac{\sigma^2}{1024}.
\]
The lower bound holds for every positive rod length. A lower bound on the raw projection that persists as \(T\to0\) would require additional information. The use of a single later ordinary node \(t\) on the left and a single ordinary node on the right restricts the conclusion to this placement. [Proposed proof](ring-seven-projection-gap.md) · [Diagram reduction](ring-singleton-first-time.md)

### The signs at the horizon

Use \(s,t,d,Y,Z,z,\tau,m,\rho,k,K,a,a_d,w\) and \(\delta=(2j_1+j_2)/\sigma\) as defined in the proposed proof. At pole \(i\), write \(e_{V,i}\) for the signed spin contribution on row \(V\) divided by \(\sigma\). Put \(e_A=e_{A,d}\) and \(e_C=e_{C,d}\) for \(A=R\) and \(C=(1,1)\). The \(C\) and \(A\) spins and the native affine row identity from LT (106) give
\[
 \begin{aligned}
 K&=1-\delta+e_C, & Ky&=\rho+e_A-1,\\
 e_{L,t}&=-aK+(z+aw)Ky, &
 e_{L,d}&=a_d e_C-(z+a_dw)e_A.
 \end{aligned}
\]
Here \(e_{C,t}=-K\), \(y=A_t/C_t\), and the two earlier \(L\) contributions are \(-m\) and \(-z\rho\). Substituting in \(\delta-2=-m-z\rho+e_{L,t}+e_{L,d}\) recovers exactly the term \((a_d-a)(e_C-we_A)\) in (1). In particular its sign can change with the signed data. [Affine row relation](ring-split-six-kernel.md) · [Spin moments](ring-finite-axis-spin.md)

Let \(\varepsilon=1/32\) and suppose \(X,B\le\varepsilon^2\sigma^2\). The two exterior bounds give \(\sigma<1\), \(T\le1\) and \(X+hC_L\le h+E_L\le1\). Thus the left radical implies \(|\delta|\le\varepsilon\). The repeated \(A,R\) costs give \(|e_A|\le\varepsilon\) and \(|R_*-1|\le\varepsilon\). On row \(C\), write \(G=P(1-z)^2+r\). The two positive earlier time weights give \(G<4(1+Pb^2+r\tau^2)\) and \(hG<4(E_0+E_s)<4\). Hence the minimizing shift has magnitude below two and
\[
 |e_C| \le \big(\sqrt{XhG}+2X\big)/\sigma <2\varepsilon+2\varepsilon^2 .
\]
These are sufficient for \(1-4\varepsilon<K<1+4\varepsilon\) and for the claimed upper bound on \(m\) in (1), since \(w<1/2\) and \(0<a_d-a<1-a\). In particular \(K>0\), so the mixed reading at \(t\) is nonzero and division by \(k\) is valid. [Repeated-generator costs](ring-singleton-first-time.md) · [Balanced radicals](ring-split-repeated-axis.md)

### The scalar reduction

The two opposite ordinary pressures retain \((Y-t)^2r'^2/(\sigma R_*\alpha)>(l_t+h)/(l_t+W)\) and \(W^2q^2/(\sigma k)>W/(l_t+W)\). The first two bounds on \(k,\rho\) then use only positive denominators, \((1-\varepsilon)(1+7\varepsilon)^3>(1+4\varepsilon)^4\), and \((19/10-\varepsilon)^2>(1+7\varepsilon)^2+(1+4\varepsilon)^2\). Both strict comparisons hold in rational arithmetic. At all \(\rho\le29/10,\ 1/2\le z\le1\), one has \(2-z+4\varepsilon\ge(1-z)\rho\), which justifies taking the smallest allowed \(a\) for the turn estimate.

For \(u=l/d\) and \(v=l_t/l\), \(a=u(1-v)/(1-uv)\) increases in \(u\) and decreases in \(v\) throughout \(0<u,v<1\). In the distance \(\xi\) from the horizon, the pressure makes \(\xi p(\xi)\) increase and \(\xi(p(\xi)^2-1)\) decrease. These facts and the three-row inequality yield (2). The lower bound \(g(2-x)-1\) uses \(h<d\), \(s<d\), and \(0<g<1\). The upper bound \(k\rho/(zK^2)\) on \(l_t/l\) uses \(\tau>z>0\). For values at least one the trivial lower bound on \(a\) suffices. [Three-row bound](ring-finite-axis-spin.md) · [Corner pressures](general-corner-products.md)

Pressure (3) is monotone in all the endpoints chosen by the original checker. In particular its two factors can be written as
\[
 \left[b+\frac{F\alpha+\rho z+k}{m}\right]
 \left[bx+\frac{F\alpha^2 b^2}{m\alpha+Fb/(1+x)}\right],\qquad F=1-\varepsilon .
\]
Each increases with \(b,\alpha,x\) and decreases with \(m\) in the positive domain, with a constant factor counted as nondecreasing. Before replacing the measured \(R_*\) by \(F\), the variable part of the pressure bracket is a positive multiple of \(R_*/[m\alpha(1+x)+R_*b]\), increasing in \(R_*\). The right side \(1-x^2\) decreases with \(x\).

The independent third-moment substitution gives \(j_2^2-j_1^2=1-h-2(U+B)+\mu_L-eU\) with \(U=\sigma R_*\alpha\) and \(\mu_L\ge0\). Substituting \(h+eU<W\), \(W=R_*\sigma/(q\alpha)\), \(q>7\), \(1/\sigma>M+R_*\alpha\) into the positive-root inequality gives
\[
 M^2<3+5\varepsilon+2\varepsilon^2+(R_*\alpha)^2+R_*^2/7+
           R_* M/(7\alpha).
\]
This implies (4) with \(R_*\le1+\varepsilon,\ \alpha>1\). The original integer square-root rounding is outward, including at perfect squares. Its five starting intervals contain every case under the small-horizon-mass assumption. [Exterior third moment](ring-exterior-third-moment.md)

### Independent arithmetic and controls

The original checker discarded 12,791 terminal boxes at maximum depth 37. A separate rational computation brackets the positive root in \(m\) by eight bisections directly in the quadratic (4), rounds \(\sqrt{1-x_{\rm upper}}\) downward to a multiple of \(1/4096\), and uses split weights \((6,9,3,5,4)\). It discarded **11,558 terminal boxes at maximum depth 36**. Closed halves share their boundary on each split, and the sum of their dyadic relative volumes is exactly one. Both strict inequalities are tested with their correct boundary cases. [Independent checker](https://github.com/JamesBrofos/5d-vacuum-black-holes/blob/research-record/scripts/ring_seven_projection_gap_review.py)

On three separate signed gauge roots in \(1/2<z<\tau<1\), the checker builds the LT (106) transitions explicitly at seven negative spectral values. It interpolates each pairing multiplied by the six-pole denominator and extracts residues at every node. This reproduces both off-balance horizon radicals with their **distinct** measured determinants, the signed contribution at each horizon node, the unshifted and minimized \(C\) budget, and the third moment. On the negative and positive sheets the signed horizon correction in (1) lies respectively between \(-0.000849\) and \(-0.000848\), and between \(0.0000001478\) and \(0.0000001479\). At the exactly fixed ratio \(-2\), the two radicals force \(X=B=0\), even though both exterior spins are nonzero and the first two jumps are inside the required window. All four ordinary gaps are separated from zero there. This witnesses failure of the proposed strict conclusion when full balance is removed.

Both exact balanced four-rod controls have one ordinary node. The \(22/91\) rational six-rod control is fully balanced and has \(X=B=j_1=j_2=0\). Its first internal ordinary determinant has squared magnitude \((22/91)^4\). Thus it fails the unit-determinant pressure assumption used at the ordinary nodes, and the strict mass gap fails on it. The existing Lean controls exhibit a signed split ring on the physical lattice and both balanced four-rod families. The signed controls on the specific seven-rod turn are interval computations. [Native split witness](../lean/VacuumBlackHoles/SplitRingNativeWitness.lean) · [Four-rod witnesses](../lean/VacuumBlackHoles/TwoSpinRingWitness.lean) · [Nonprimitive witness](../lean/VacuumBlackHoles/RingRealFrameWitness.lean)

Reproduce in the project root with `uv run python scripts/ring_seven_projection_gap.py` and `uv run python scripts/ring_seven_projection_gap_review.py`.
