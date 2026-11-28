# No six-rod split single-horizon ring balances

**Independently reviewed hand proof with exact and interval controls.** In the mass-normalized signed native single-horizon system, take positive rod lengths, primitive angular generators in the asymptotically flat period basis and unit determinant at every ordinary junction. If there are three finite axes, with at least one on each side of the horizon, and the two horizon-adjacent directions are parallel, the three ordinary corners cannot all balance. Both spins and the positive horizon length are unrestricted. This completes the six-rod split diagram; the separate one-sided classification also covers six rods.

Orient the singleton to the right. Earlier results exclude a horizon generator parallel to either exterior, all singly spinning split rings and projected momentum zero on the remaining six-rod diagram. Smoothness with the singleton, the exterior ordering and a change of angular signs then leave \(L,A=R,D=(b,1),H,E=(b,1),R\) with \(b>0\). The [diagonal argument](ring-split-diagonal-exclusion.md) excludes \(b=1\); for \(b\ge2\) the [three-axis angular kernel](ring-split-six-kernel.md) gives \(|z|\ge1\), where \(z=f_1^A/s\) in the integral complement \(L\) on \(A\). What follows excludes that entire range on either spin sheet and at either sign of the spatial jump. [Coordinate horizons](ring-split-spin-cancellation.md) · [Zero projected momentum](ring-split-projected-zero.md) · [One-sided classification](ring-one-sided-classification.md)

## The native spin readings and the two pressures

Use the four lengths \(s,l,h,e>0\), horizon endpoints \(d=s+l,Y=d+h\) and distances \(W=e+h, Z=d+W\). Let \(P,r,q\) be the common doubled corner magnitudes at \(0,s,Z\). Write \(E_0,V,X\) for the left exterior time masses at \(0,s,d\), and \(B,U\) for the right ones at \(Y,Z\). Put
\[
 u=|Wq\alpha|,\quad v=|(l+h)r\tau|,\quad
 \xi=\sqrt B,\quad \eta=\sqrt X,\quad \lambda=\frac l{l+W}.
\]
Here \(\alpha=-f_0^R\) and \(\tau=f_0^A-f_0^L z\). The exterior bounds imply \(\alpha^2>1\), and the interior Schur inequality gives \(\tau^2>z^2\ge1\). Hence \(U=Wq\alpha^2>u\), \(V=(l+h)r\tau^2>v\). In particular \(0<u+v<1\) and \(E_0<1-u-v\). The horizon radicals give \(B,X>0\) on this nonzero projected-momentum chart. [Interior time value](ring-split-interior-time.md) · [Native time masses](ring-split-time-reconstruction.md)

The two inner pressures give
\[
 [(l+h)r]^2>B+\lambda U,\qquad (Wq)^2>X+(1-\lambda)V.
\]
For example the first pressure is \(l(r^2-1)=1+B/(l+h)+U/(l+W)\); multiply by \((l+h)^2/l\) and reduce each positive coefficient. The right pressure retains the two nodes at \(d,s\) in the same way. Thus
\[
 0<\xi<v,\qquad 0<\eta<u,\qquad
 v(v^2-\xi^2)+u(u^2-\eta^2)>uv.                                 \tag{1}
\]
Indeed \(v^2>B+\lambda u,\ u^2>X+(1-\lambda)v\). Multiply the first inequality by \(v\), the second by \(u\), and add. [Both measured pressure comparisons](ring-split-affine-time.md)

Apply the [weighted angular moment](ring-split-lattice-moments.md) to the repeated physical generator on \(A,R\). At the lower and upper horizon nodes, respectively, its four spin costs include
\[
 \frac{(j_1-(l+h)r\tau)^2}{X}<Y P(1-1/P)^2,qquad
 \frac{(j_1-Wq\alpha)^2}{B}<d P(1-1/P)^2.
\]
The remaining terms discarded here are nonnegative. In particular \(r-z^2/r>0\) by the right angular moment and \(q-c^2/q>0\) by the remote Schur bound. The larger right side is strictly less than \(E_0=YP(f_0^L)^2\), since \((f_0^L)^2\ge1-1/P> (1-1/P)^2\). By the triangle inequality and \(E_0<1-u-v\) we obtain
\[
        (v-u)^2<(1-u-v)(\xi+\eta)^2 .                              \tag{2}
\]
Taking absolute values in \(u,v\) is legitimate even if the two signed readings have opposite signs. The construction uses the second left ordinary node to isolate \((l+h)r\tau\), the single right ordinary node to isolate \(Wq\alpha\), and the repeated exterior generator to control both by the *same* spin component \(j_1\).

## The scalar contradiction

The inequalities (1)–(2) are symmetric under \((u,v,\xi,\eta)\mapsto(v,u,\eta,\xi)\). If \(u=v\), (1) would give \(2u>1\). Thus orient \(v>u\), set \(a=u/v\in(0,1)\), \(S=u+v\), and put \(D=v^3+u^3-uv>0\). Condition (1) requires
\[
 v\xi^2+u\eta^2<D,\qquad 0<\eta<u .
\]
We show that every point in this part of the ellipse has \(\sqrt{1-S}(\xi+\eta)\le v-u\), contradicting (2).

First ignore the cap \(\eta\le u\). Cauchy gives \((\xi+\eta)^2\le D(1/u+1/v)\). Substituting \(a,S\), the desired inequality for this maximum becomes
\[
 aS(1-a)^2-(1-S)(1+a)^2[S(1-a+a^2)-a]\ge0 .
\]
As a quadratic in \(1-S\) its leading coefficient is positive and its discriminant is
\[
 (1-a)^2(a^3-2a^2-2a-1)(a^3+2a^2+2a-1).
\]
For \(3/8\le a<1\) the first cubic is negative and the second is positive by monotonicity from \(3/8\). This covers these ratios without the cap. For \(a\le3/8\), if the unrestricted ellipse maximum has \(\eta\le u\), its equality condition is \(\xi=a\eta\). Thus its sum is at most \((1+a)u<v-u\), since \(a(1+a)<1-a\). If the maximizer lies above the cap, the maximum under the cap occurs at \(\eta=u\): on the positive ellipse the linear sum increases up to its unique uncapped maximum. Its other component there is \(c=\sqrt{v^2-u}\), and it suffices to treat this endpoint.

Set \(T=v+c,\ L=v-c\), so \(u=TL\). The required deficit is
\[
 F=(v-u)^2-(1-u-v)(u+c)^2=u(1-2T)+(v+u)(u+c)^2 .
\]
It is nonnegative if \(T\le1/2\). For \(T>1/2\), set \(q_*=L(2T-1)/T>0\). Direct expansion gives
\[
 8F/T^2=[T+L(2T+1)](1+q_*)^2-8q_* .
\]
Writing \(k=2T-1\), the bracket is \([(1+q_*)k+2q_*/k+1+3q_*]/2\), at least \((\sqrt{1+q_*}+\sqrt{2q_*})^2/2\). It remains to show \((1+q_*)^{3/2}/\sqrt{q_*}+\sqrt2(1+q_*)>4\). The first summand is at least \(3\sqrt3/2\) because \(4(1+q_*)^3-27q_*=(q_*+4)(2q_*-1)^2\), and \(3\sqrt3/2+\sqrt2>4\). This proves the contradiction at the cap and completes the classification.

The [exact checker](https://github.com/JamesBrofos/5d-vacuum-black-holes/blob/research-record/scripts/ring_split_six_classification.py) verifies the factorizations and the rational comparisons, and independently certifies the capped polynomial on two rectangles in \((v,c/v)\) with nonnegative Bernstein coefficients. It checks both original pressures and all four spin costs on interval-certified rotating winding-one and winding-two controls with unequal native magnitudes, and replays the two signed balanced four-rod rings. Those examples have one ordinary node and lack the pair of finite axes used in (1)–(2).

The independent review rederived the four native costs, both pressure comparisons and both branches of the constrained scalar maximum. A separate decision over the real closed field verifies directly that (1) and (2) have no common positive solution. [Primitive signed multi-axis Lean control](../lean/VacuumBlackHoles/PrimitiveRingChainWitness.lean) · [Doubly spinning balanced Lean control](../lean/VacuumBlackHoles/TwoSpinRingWitness.lean)
