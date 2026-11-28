# Joint balance forces an index at most one across the split horizon

**Exact original-matrix argument, independently reviewed.** In the order \(L,D,H,E,R\) with adjacent-to-horizon vectors \(v_D=(1,a),v_E=(b,1)\), all signed symmetric joint-balance data satisfy \(|1-ab|\le1\). This excludes every nondegenerate split lens with both angular momenta unrestricted. Together with the [primitive-vector outer obstruction](axis-corner-unimodular.md), this excludes every asymptotically flat, smooth-axis, single-horizon vacuum black lens in the paper's biaxisymmetric framework with exactly two finite axis rods. [Split time and spatial moments](five-rod-split-energy.md) · [Symbolic and numerical checks](https://github.com/JamesBrofos/5d-vacuum-black-holes/blob/research-record/scripts/five_rod_split_lattice.py)

Assume the positive lengths, strict signs and lower gauges of that note. On joint balance write \(P=\ell=s, Q=u=q\). The two corner-product formulas give \(P,Q>1\), even at slope zero. Set \(l=P-1,k=Q-1,z=(c_L-c_R)/Z\) and \(\Delta=lk-z^2\). The variables \(P,Q\) here denote positive doubled residues. The notation \(D_+,R_-,H_+,\beta,\alpha,Y,W,Z\) is as in the energy argument.

## A second evaluation of the time row

In the left exterior frame pair the row time minus \(\beta\) times the L axis with itself, and call this rational function \(g(y)\). Its value at infinity is 1 and its first inverse-power coefficient is \(1-\beta^2\). It is regular at 0. In the three-row Gram matrix of the [split corner](five-rod-split-one-spin.md), this is the first diagonal. The change of frame has determinant \(1/y\) and the original symmetric matrix has determinant −1. At zero the residue is \(\operatorname{diag}(0,-\ell,s)\). The first-row mixed entries are regular, as is the L/D mixed entry by the adjacent-axis transfer formula. Comparing the coefficient of \(y^{-2}\) in the determinant gives \(g(0)=1/(\ell s)\).

At \(d,Y,Z\) the projected upper columns have entries \(f,-1-fJ/h,-\beta/q\) respectively, with residue multipliers \(-D_+,H_+,-q\). Thus
\[
 g(y)=1-\frac{D_+ f^2}{y-d}+\frac{H_+(1+fJ/h)^2}{y-Y}-\frac{\beta^2}{q(y-Z)}.
\]
Eliminate the horizon square between \(g(0)\) and the coefficient at infinity. Reflection supplies the second identity:
\[
 1-(1-e/(Zq))\beta^2=Y[1-1/(\ell s)]+hD_+f^2/d,\qquad
 1-(1-d/(Zs))\alpha^2=W[1-1/(qu)]+hR_-g_0^2/e,
\]
where \(g_0=f_0^E\). The right sides are positive. As \(e/Z,d/Z<1\), joint balance and \(P,Q>1\) imply
\[
 \beta^2<1+1/k,\qquad \alpha^2<1+1/l. \tag{1}
\]

## The two horizon vectors in a positive quadratic form

Let \(T=P+a^2-1-(a+z)^2/Q\). Equation (3) of the energy note and its nonnegative spatial Schur complement give
\[
 T\ge0,\qquad (1+P\beta^2)\Delta=PQ T .
\]
For the sign, the uneliminated two middle poles are one positive square and one negative square. Their time entry is strictly negative. Restriction to its orthogonal complement in that quadratic form has nonnegative sign. In particular \(\Delta\ge0\). If \(\Delta=0\), then \(QT=l+ka^2-2az=(\sqrt l-a\,\operatorname{sgn}(z)\sqrt k)^2=0\); reflection gives \(k+lb^2-2bz=0\). Since \(l,k>0\), these imply \(ab=1\).

Suppose then \(\Delta>0\), and put \(N=\left(\begin{smallmatrix}l&z\\z&k\end{smallmatrix}\right)>0\). In this coordinate order the same identity and its reflection give
\[
 (a,1)N^{-1}(a,1)^T=\beta^2-1+1/P,\qquad
 (1,b)N^{-1}(1,b)^T=\alpha^2-1+1/Q .
\]
Indeed \(QT=\Delta+ka^2-2az+l\). The two vectors have determinant \(ab-1\). By (1) and \(1/P<1/l,1/Q<1/k\), each squared norm is strictly below \(1/l+1/k\).

For any vector \((x,1)\) under this threshold, completing the square gives
\[
 1/k+(x-z/k)^2/(l-z^2/k)<1/l+1/k,
 \qquad |x-z/k|<1 .
\]
Likewise a vector \((1,y)\) under the threshold has \(|y-z/l|<1\). If both \(|a|,|b|\ge2\), these inequalities force both \(|z/k|>1\) and \(|z/l|>1\), contrary to \(z^2<lk\). If \(|b|=1\), multiply \((1,b)\) by \(b\) to obtain \((b,1)\) with the same norm. The two first coordinates \(a,b\) are then less than 2 apart, so \(|ab-1|=|a-b|\le1\) by integrality. The case \(|a|=1\) follows by reflection. A zero slope gives index one directly.

## Rod orders and controls

For smooth axis corners in an asymptotically flat five-rod diagram there are three locations for the single finite horizon. The split case above handles the middle one. The other two are reversals. Place both finite axes after the horizon and orient the last one as \((m,1)\), using its smooth corner with \((1,0)\). If \(m\ne0\), the primitive-vector outer obstruction excludes this balance. If \(m=0\), the last rod is \((0,1)\), so the preceding finite rod must have first component of absolute value one by smoothness. Its determinant with the left exterior \((0,1)\) is then also one. The standard horizon rod determinant gives lens index greater than one precisely in the lens cases under discussion. This uses the geometric rod correspondence of the 2020 paper.

The positive-length static split data \((a,b)=(1,-1)\) in the energy note have horizon index two and fail both balances. The three rational original-matrix controls check the two new time identities, and all 1,099 stored split solutions pass the numerical checks. For the arithmetic control \(l=k=2,z=1,a=b=0\), both squared norms are \(2/3<1/l+1/k\) and the horizon index is one. The winding-zero balanced ring after deleting one finite rod controls the requirement on the number of rods. The signed rotating zero-slope split example with one exactly balanced corner checks that a single equality here does not suffice.

For either same-side ordering the [original matrix theorem](../lean/VacuumBlackHoles/SameSidePairLens.lean) derives the terminal residue ratio and horizon index one under terminal balance, with arbitrary unimodular inner frame. The two same-side orientations and the [opposite-side theorem](../lean/VacuumBlackHoles/SplitLatticeMatrices.lean) cover all three positions of a single horizon.
