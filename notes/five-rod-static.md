# Static data for the five-rod family

Use the order \(I_L,I_H,I_D,I_E,I_R\) and finite vectors \((n,1),(n-1,1)\). Write \(d=\lambda_D,e=\lambda_E\). In this static sector both angular momenta, both angular velocities and both time components of the finite Ernst potentials vanish. Write \(f=f_1^D,g=f_1^E\). Equation (25) in this scaling gives \(h=1\). At a regular corner the two adjacent axis residues sum to zero, by the derivative matching in 2020 Appendix B.1 (287) with both conical constants equal to one.

## An exactly unbalanced family

For \(n\ge2\) put \(N=n(n-1)\), take \(0<t<\sqrt N\) and set
\[
 e=\frac{t}{N-t^2},\quad d=te,\quad f=-d/n,\quad g=0.
\]
Equivalently \(d(d+1)=Ne^2\), with \(t=d/e\). The finite lower gauges and the twelve symmetry coefficients vanish. In order along the axis, the eight endpoint residues are
\[
 -\frac{N}{2(N+t)},\ -\tfrac12,\ \tfrac12,\ \frac{n^2(t+1)}{2t},\
 -\frac n{2t},\ \frac{n-1}{2t},\ -\frac{N+t}{2t},\ \frac{1}{2(t+1)} .
\]
All eight have the required signs. The negatives of the corner sums are \(1/(2t)\) and \([N(t+1)+t^2]/[2t(t+1)]\). Both are positive. These identities follow by substitution into the general five-rod matrix products. The [exact check](https://github.com/JamesBrofos/5d-vacuum-black-holes/blob/research-record/scripts/five_rod_static.py) also verifies the open-rod signature on all five intervals at \(n=2,t=1\). There the eight residues are \((-1/3,-1/2,1/2,4,-1,1/2,-3/2,1/4)\).

On the slice \(n=2,d=e=1\), the static lower gauges give the reduced Gröbner equations
\[
 g=-24f^3-78f^2-51f-9,\qquad (2f+1)(6f^3+27f^2+33f+7)=0.
\]
All four real branches satisfy matrix symmetry. Rational Sturm counts isolate the three cubic roots and certify a violated axis sign on each. Only the rational branch \(f=-1/2,g=0\) survives the endpoint signs.

## Obstruction on the entire static sector at \(n=2\)

**Statement for review.** For any \(d,e>0\) and real \(f,g\) at \(n=2\) in this static sector, the two lower finite-rod gauge conditions imply that at least one of the two corner sums is nonzero. This is an obstruction to static balance with these five rods. It imposes no sign or symmetry hypothesis and makes no assertion about doubly spinning solutions.

Using \(u=f/d\), \(v=g/d\), \(y=e/d\), the two gauge numerators and two corner sums, after clearing nonzero length factors, give four polynomials. In order, their simultaneous vanishing reads
\[
\begin{aligned}
0={}&d[6u^2v+6u^2+4uvy+12uv+2uy^2+8uy+8u+4vy+6v+2y^2+4y+2]+uv+u+v,\\
0={}&d[-6u^2v-4uvy-8uv-2uy^2-2vy-2v-y^2]-uv,\\
0={}&d[6u^2+6uv+4uy+8u+4vy+5v+2y^2+2y+2]+u+v,\\
0={}&d[-6u^2+2uv-2uy-8u-vy+v+y^2+y-2]-u+y .
\end{aligned}
\]
The lexicographic Gröbner basis in the order \(v,u,d,y\) contains, up to a positive rational factor,
\[
 y^2(81y^8+1413y^7+12429y^6+25818y^5+23871y^4+11530y^3+2944y^2+348y+9).
\]
This cannot vanish for \(y>0\). The four matrix numerators can therefore have no simultaneous zero on positive lengths. The static family above gives a gauge-consistent interior witness. As a control, if the hypothesis \(y>0\) is removed, the four cleared equations hold at \((d,y,u,v)=(2/3,0,-1/4,0)\). The second finite rod has collapsed there and the two-corner balance test is no longer defined. A distinct geometric control is the balanced rotating \(n=0\) ring in the single-rod collapse, as checked by the general matrix script. The winding used in the four displayed polynomials is fixed at two.

For the matrix statement, use the spatial \(2\times2\) blocks, since static time data decouple. Write \(x=2k\), \(z_i=(0,1,1+d,1+d+e)_i\) in this coordinate. On an axis with basis \(L\), scalar jump \(b\) and \(s=x-z_i\), use \(X=L[[-1,b],[0,s]]L^{-1}\) and \(sX^{-1}=L[[-s,b],[0,1]]L^{-1}\). On the horizon the two spatial matrices are \(-I,-sI\). With all transfers cleared, the adapted numerator is the product of the same left inverse and transposed right factors as in the four-rod case, with spatial asymptotic matrix \(\operatorname{diag}(1,-1)\). The common denominator is \(\prod_i(x-z_i)\). The two lower off-diagonal numerator entries and the two sums of diagonal numerators at the corners are respectively \(d^2P_1,-d^2(1+d)P_2,d(1+d)P_3,-d(1+d+dy)P_4\), where \(P_i\) are the displayed polynomials. The positive lengths make cancellation legitimate. This formulation also covers any gauge-consistent physical solution, for which the finite diagonal has a genuine simple pole.

One certificate for the elimination uses elementary linear algebra. At fixed \(u,y\), each \(P_i\) is linear in \((dv,d,v,1)\). The determinant of the four coefficient rows vanishes, giving a cubic in \(u\) after removing \(-y\). The signed minors of the first three rows are proportional to \((dv,d,v,1)\) in the sense of the cleared Cramer identities; even when all minors vanish, their relation \(M_0M_3-M_1M_2=0\) holds. Removing \(u^2y^2\) gives a quartic. The cubic excludes \(u=0\) for \(y>0\). Three polynomial pseudo-divisions of the quartic and cubic give the positive octic above multiplied by strictly positive factors. No division by a minor, no assumption on root multiplicity, and no numerical root isolation enters the obstruction.

## The spherical case at winding one

**Statement for review.** The same obstruction holds at \(n=1\) with finite vectors \((1,1),(0,1)\). Denote the four normalized gauge and corner numerators by \(P_1,\ldots,P_4\), multiplying the two gauge entries and two negative corner sums by \(1+y,y,2dy,2dy(1+y)\), respectively (gauge entries use the doubled spectral coordinate). Direct multiplication of the static spatial transfer matrices gives
\[
 P_1+P_2+P_4=(2d+1)(v+y).
\]
Thus simultaneous balance and gauge matching require \(v=-y\). On that hyperplane one has
\[
 P_2=y[(2d+1)u+d],\qquad P_3+P_4=-3dy(u+1).
\]
Since \(d,y>0\), the second identity gives \(u=-1\); the first then gives \(-y(d+1)=0\), a contradiction. This is an elementary obstruction coupling the two corners. The same spatial blocks as above apply with the two rod windings changed.

The rational data \(d=1/7,e=2/21,f=0,g=-1/21\) satisfy both gauges at \(n=1\) and thus witness the stated hypotheses. They violate two additional endpoint signs, which are unused here. The cleared \(n=1\) equations vanish at \((d,y,u,v)=(1,0,-1/3,0)\), where the corner test has degenerated. Neither the \(n=1\) winding nor staticity applies to the rotating four-rod balanced-ring control at \(n=0\).

The [elimination script](https://github.com/JamesBrofos/5d-vacuum-black-holes/blob/research-record/scripts/five_rod_static_elimination.py) also computes the fixed-winding Gröbner bases for each of the six numerically surveyed windings, directly from the two gauge and two corner entries. At \(n=-2,-1,1,2,3\) the univariate eliminant is \(y^2\) times a polynomial with strictly positive coefficients of degrees \(10,6,0,8,6\), respectively. At \(n=0\) the positive-length branch instead requires \(y^4-2y^3+4y^2-3y-1=0\). A Sturm count gives \(y>1\), and reduction in this algebraic field gives \(r_D^+=(y^3+4y-1)/6>0\), violating the upper finite-axis sign. These are exact static obstructions. The rotating balanced ring remains available at the zero-length boundary.

**Formal scope.** Lean proves the two static implications at \(n=1,2\) directly for the cleared spatial matrix products. The positive-length witness and a collapsed-data control accompany each. The other fixed windings and the rational unbalanced family are exact symbolic results. [FiveRodStatic.lean](https://github.com/JamesBrofos/5d-vacuum-black-holes/blob/research-record/lean/BlackLens/FiveRodStatic.lean)
