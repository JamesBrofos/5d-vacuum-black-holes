# Independent review of the positive span bound

**Independently reviewed hand proof.** In mass-normalized variables there is a single positive lower bound for the total finite span of a signed primitive split ring satisfying the three selected corner balances, when the smaller-pivot side has at least two finite axes. The bound applies as the number, lengths and integer directions of the rods vary. The argument gives no numerical value for the span bound. It also confirms the separate quantitative bound \(E_R>10^{-9}\) proposed in the mass-floor review. [Span argument](ring-split-uniform-span.md) · [Mass-floor proposal](ring-split-small-mass-floor-review.md) · [Independent exact and interval checks](https://github.com/JamesBrofos/5d-vacuum-black-holes/blob/research-record/scripts/ring_split_uniform_span_review.py)

## The two spin readings

Use the submitted notation, in which \(d,Y\) are the horizon endpoints, \(s\) ends the first finite axis \(A=R\), and the exterior nodes are \(0,Z\). For this calculation let \(A_i,R_i\) denote the **signed diagonal residues** of the native angular rows at node \(i\) in doubled spectral coordinates. The two physical generators agree after orientation. Their mixed entry has a single residue, equal to one at zero. There the residue of the squared difference is \((P-1)^2/P\). At \(s\) the upper \(A\) residue is \(-r\), at \(Z\) the lower \(R\) residue is \(q\), and at \(Y\) both diagonal residues are nonnegative. Both residues at \(d\) carry zero weight. The zeroth and first return moments from LT (2020), (106) and (119), give the exact identity
\[
\begin{split}
\sum_{Y\le w<Z}(w-d)R_w={}&d(P-1)^2/P-lr-Wq
 -\sum_{s<i<d}(d-i)(-A_i)+\sum_{s\le i<d}(d-i)R_i\\
&-h A_Y+\sum_{Y<w\le Z}(w-d)(-A_w).
\end{split}
\]
The two positive sums on the right are at most \(l\) and \(W(P-1)\) by the exterior and finite-axis angular norms. The separate \(-h A_Y\) term has the sign required here. The tail on the left includes the \(R\) reading at \(Y\). At every retained pole, its mixed pairing with right time is a product on the same lower column. Removing the terminal pole from the signed right spin moment therefore gives a Cauchy bound for \((j_1-Wq\alpha)^2\), with factors the displayed tail and \(M-U\). This proof includes zero time readings without choosing signs for their square roots. [Return moments](ring-split-lattice-moments.md) · [Both angular norms](../lean/VacuumBlackHoles/RingReturnAngularBudgets.lean)

The other reading of \(j_1\) uses the upper columns at \(s\le i\le d\). Write \(a_i\) for the left time weights, \(E_i=(Y-i)a_i\), and \(V=E-E_0\). Applying the finite-axis Gram bound before replacing any travel distance gives
\[
j_1^2\le (P-1)\left[\frac{V^2}{1+P\beta^2}
       +\sum_{s\le i\le d}(Y-i)E_i\right].
\]
Replacing the sum by \((Y-s)V\) adds exactly \(\sum_{s\le i\le d}(i-s)E_i\) inside brackets. In particular the lower-horizon atom is present. [Finite-axis Gram proof](ring-finite-axis-spin.md)

## A sequence with varying lists

If there were no uniform bound one could choose, for each positive integer \(n\), a balanced datum with \(0<Z_n<1/n\). All subsequent subsequences concern scalar masses, ratios, or normalized pivots. The argument never chooses a common list of directions or passes a limit through a sum of varying length.

The mass identity gives \(E+M=1-h\). Both exterior pivots diverge by their bare pressures. The smaller-side time reading satisfies \(1-1/P\le\beta^2<1\), so the shifted-time estimate gives \(\lvert j_2\rvert-E\to0\). Each second time moment is between zero and \(Z\) times its mass. The common third-moment slack tends to zero, and hence \(\lvert j_1\rvert-M\to0\). Orient \(j_1>0\) on each datum. The uniform mass floor and \(\lvert M-\alpha j_1\rvert\le\sqrt{eM}\) then give \(\alpha\to1\). The previously proved spin order gives \(M\le1/2\) in the limit. All these inputs require at most the three selected smooth corner balances. [Third moment](ring-exterior-third-moment.md) · [Shifted-time estimate](ring-split-spin-cancellation.md) · [Spin order](ring-split-spin-order.md) · [Three-corner proof](ring-split-first-time.md)

The ratios \(u,t,\eta,\lambda\) lie in the closed unit interval after passage to a subsequence. The quantities \(p,L_*,K\) are bounded by the first pressure, monotonicity of distance times its square root, and the terminal mass, respectively. In the limit \(M\ge10^{-60}>0\), \(E=1-M\), \(U=K\), and \(E_0=(1+\eta u)p\). The outer pressure bounds give \(M/(1+u)\le p^2\le M\), so \(p>0\).

For a right atom at \(w=d+d\rho\), its contributions to the second and first reduced pressures have ratio \(t(1+\rho)/(t+\rho)\). Its difference from the value at \(Z\) is
\[
 \frac{t(1-t)(u-\rho)}{(t+\rho)(t+u)}\ge0 .
\]
This comparison is applied on each positive-length datum. The resulting inequality \(L_*^2\ge (1+u)\lambda p^2\) is continuous on all limiting ratios, including \(t=u=0\). The identity \(t(1-\lambda)=u\lambda\) also survives there.

The first angular computation gives \(0\le B=(1+u)p-L_*-K\) and \((M-K)^2\le(M-K)B\). If \(M=K\) the former inequality suffices. Otherwise divide by \(M-K>0\). Both give \(M\le(1+u)p-L_*\). In the second angular computation, the factor
\[
 (P-1)(Y-s)+(P-1)\frac{E-E_0}{1+P\beta^2}
 \longrightarrow (t+\eta u)p+1-M-(1+\eta u)p.
\]
Both factors are nonnegative, so replacing \(E-E_0\) by \(1-M-p\) gives the submitted (3).

For the right terminal pressure put \(b=1-\lambda\), \(c=u/(1+u)\), so \(b\ge c\). Each left mass other than the one at zero has coefficient at least \(b\), and the one at zero has coefficient \(c\). Hence \((1-\eta)M^2\ge b(E-p)+cp-\eta u(b-c)p\) and \(M^2\ge cE\). Since \(u(b-c)\le c\) and \(p\le E\), the \(\eta\) term gives \(M^2\ge b(E-p)+cp\). All comparisons allow \(1-\eta,u,t,1-\lambda\) to vanish. This includes the case in which the horizon fills the right reach, and the case in which both \(l/d\) and \(W/d\) vanish.

## Independent scalar contradiction

Write \(y=\sqrt M>0\) and \(D=1-M-p\ge0\). The two pressure bounds and the return give
\[
 u\le\frac{M^2}{1-M-M^2},\qquad
 \sqrt{(1+u)\lambda}\le1+u-y,\qquad
 M^2\ge(1-\lambda)D,\qquad M^2\le D(D+tp).
\]
For \(M\le3/10\) one has \(u\le2M^2\), \(y<11/20\), and \(y^3<33/200\). Squaring the nonnegative sides of the second inequality gives
\[
 1-\lambda\ge 2y-u-\frac{y^2}{1+u}
 \ge y(2-y-2y^3)>\frac{11}{10}y .
\]
The bound \(p\le y\) gives \(D>3/20\). It follows that \(y^4>(33/200)y\), contradicting \(y^3<33/200\).

For \(3/10\le M\le1/2\), the lower bound on \(p^2\) gives
\[
 4(1-M)(p^2-1/4)
 \ge (1-2M)(2M^2+3M-1)\ge0 .
\]
It is strict for \(M<1/2\). If \(M\ge1/3\), then \(M^2\le D(1-M)\) implies \(p\le(1-2M)/(1-M)\le1/2\). At \(M=1/2\) this upper bound is zero. It remains to take \(3/10\le M\le1/3\). Now \(u\le1/5\), \(1/2<p<3/5\), and \(\sqrt\lambda\le1+u-y<7/10\). Thus \(\lambda<1/2\), so \(t\le u\le1/5\) by the undivided ratio identity. We get \(D<1/5\), hence \(M^2<(1/5)(1/5+3/25)=8/125<9/100\), a contradiction. This proves the scalar exclusion over the whole closed range of ratios. If the mass floor is removed, the limiting tuple \(M=p=L_*=K=u=0,\ \lambda=1,\ t=1/2\) obeys the original undivided inequalities.

## The proposed stronger mass floor

Suppose \(0<M\le10^{-9}\). This paragraph uses \(D=\tau^2-z^2\), \(a=s/d\), \(x=1/P\), \(Q=1/(P-1)\), and \(g_0=YP\), as in the mass-floor note. Its reviewed native inequalities give \(E>49/50\), \(W<M/7\), \(d<1\), \(D>x^2\), \(Q<2x\), and \(\lvert j_1\rvert<2M\). The estimate \((Y/E)-d<(9/7)M/E\) and the squared selector bound give \(D<d+(3/2+12/E+16M/E^2)M<d+14M\). The first pressure and \(D>Q-x\) give \(d^3<Mp(p+15d)<34M\). Thus \(d<1/300\), \(p<3/50\), \(g_0<3/25\). The linear third moment gives \(j_2^2>1-4M\), hence \(\lvert j_2\rvert-\lvert j_1\rvert>99/100\). The mixed first-turn estimate yields
\[
 a<\frac{3/25+7/20}{99/100}<1/2.
\]
Consequently \(Y-s>Y/2\). In the selector estimate, use \(\sqrt{E(E+Y)}\le E+Y/2\) and \(\lvert\tau\rvert-\lvert z\rvert>D/2\) to obtain \(E\sqrt D<12M\). Thus \(x<13M\). The terminal pressure gives \(u<3M^2\).

It follows that \(d=px<M\), \(p^2<(2+M)M<9M/4\) and \(g_0<2p<3\sqrt M<10^{-4}\). A second use of the mixed estimate gives \(a<1/90\). The first two pressures give
\[
 \frac{p-L_*}{a}\le(2d+1)x+\frac{M}{p}\frac{u}{t}
 <(13+32M)M<14M ,
\]
using \(t>1/2\) and \(M/p\le\sqrt{(1+u)M}<1\). Also \(L_*^2\ge tM/(t+u)>(49/50)^2M\). The absolute spin contribution at \(s\) thus exceeds \((49/100)\sqrt M\), whereas \(\lvert j_1\rvert<(1/100)\sqrt M\). Its squared discrepancy exceeds \((48/100)^2M\). The \(Y\)-weighted return bounds the same square by \(p-L_*+up<(14/90+6M)M\), which is strictly smaller throughout this interval. This checks the proposed stronger floor against the reviewed native inequalities.

## Controls

The independent checker interpolates the original LT matrices at regular spectral points and tests the two spin moments, the separate weighted squares at the upper horizon endpoint, and the three pressure decompositions. It covers the winding-two seven-rod configuration at all three signs of the projected spin and both eight-rod placements in the brief. With a singleton opposite list only its horizon term survives in the right Cauchy comparison, giving equality. With two opposite axes the right Cauchy slack lies between \(0.0019846544\) and \(0.0019846545\). With four left axes both intervening ordinary time masses are positive and reversing both spins preserves the angular costs. In the static ten-rod control the diagonal LT transitions give right tail \(4301000/7404831\) with both time masses zero. The \(22/91\) real-frame witness has zero right time mass and squared ordinary determinant \((22/91)^4\).

Both spin sectors of the balanced four-rod ring admit vanishing span. In LT (2020), (262), (266)–(270), put \(z_0=\omega_1^2\in(0,1)\). The singly spinning family has \(Z=(1-z_0)/(z_0(2-z_0))\). On the interior family \(t_{\rm LT}=2\) one has \(\omega_2^2=2/(1+z_0)\), \(j_1,j_2>0\) for the positive velocity signs, and \(Z=(1-z_0^2)/(z_0(2+z_0))\). Both spans tend to zero as \(z_0\to1\). Each configuration has just one ordinary corner. [Exact balanced family](../scripts/ring_family.py) · [Signed long-list Lean control](../lean/VacuumBlackHoles/RingSplitLongWitness.lean) · [Balanced two-spin Lean control](../lean/VacuumBlackHoles/TwoSpinRingWitness.lean)
