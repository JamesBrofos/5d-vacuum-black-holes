# Exterior time potential on optimal-rate approaches

**Exact algebra and asymptotic argument, independently reviewed.** For all windings in the same-side five-rod family define \(\ell_L=-2r_L^+\), \(p=-2r_D^+, q=-2r_E^+\), \(b=f_0^L\) and \(z=f_1^E/e\). At positive lengths with the original spectral symmetry and signed endpoints,
\[
             \frac{\ell_L}{1+\ell_L b^2}+\frac{z^2}{p}+\frac1q=1 . \tag{1}
\]
This refines the [left time minor](five-rod-left-spin-bound.md). No bound on the second velocity is necessary in the [sharp winding-one theorem](five-rod-one-sharp-rate.md). At a specified nonzero finite limiting velocity the sharp constant for the entire bounded-velocity class is strictly improved as a lower bound. [Exact check](https://github.com/JamesBrofos/5d-vacuum-black-holes/blob/research-record/scripts/five_rod_left_axis_moment.py)

In the canonical L frame the first column of the symmetric matrix comes directly from \(Qe_0\) in (106), (119), (143)–(147). With \(c_L=f_1^L\), it equals
\[
 \left(1+\frac{1+j_2 b/y}{y-h},\quad
 -\frac{j_1}{y-h}+\frac{c_Lj_2}{y(y-h)},\quad
 \frac{j_2}{y(y-h)}\right)^T.
\]
Indeed all spatial finite transfers fix the time column. At zero the residue is \(-\ell_L(b,c_L,1)^{\otimes2}\), and \(j_2=h\ell_L b\). The positive horizon residue has time-time entry \(1+\ell_Lb^2\) and time-L entry \(\ell_L b\). Its rank one makes its L-L entry \((\ell_L b)^2/(1+\ell_Lb^2)\).

At \(Y=h+d\) the row factor of the upper D pole is \(D T_E(Y)X_R(Y-Z)\), where \(D=R+E\) and \(E=(n-1,1)\) in spatial indices. After the E transfer the spatial row is \(R+zE\). Its final L component after the exterior factor is \(-z\). Thus the original rank-one left residue, which also equals \(-p v_Dv_D^T\) for the transported upper D column, gives \(p(v_D)_L=z\) in this convention. At \(Z\) the analogous row has final component −1, so \(q(v_E)_L=1\). The L-L inverse-linear coefficient at infinity is −1. Summing all four residues in that entry gives (1). The identity and the corresponding time rows are independently testable using only regular transfers at the other poles. The checker includes signed static winding-zero and rotating winding-one controls, and checks the stored surface data numerically.

Consider a winding-one extremal approach with both gaps \(O(\sqrt h)\), vanishing finite jumps and \(j_1,\omega_1\to1,j_2\to0\). Even without assuming a velocity bound, the three-axis contraction gives \(z^2\le(u-e/S)/(q-e/S)=1+o(1)\) whenever both gaps tend to zero. As \(p,q\to\infty\), (1) yields \(1/\ell_L+b^2\to1\), so the velocity becomes bounded. The sharp-rate theorem therefore applies. An independent check of the pressure compactification gives the same conclusion. In the earlier compactification the first use of bounded velocity was \(\gamma\to0\), which follows from \(\gamma=1-h-j_1\omega_1-j_2(f_0^D+f_0^E)\). The other use was that \(I=\beta/\delta^2\) stays bounded. Instead \(\beta=\gamma+j_2(f_0^D+f_0^E)\); both \(\gamma\) and \(j_2\) are \(O(\delta^2)\) by the pressure formula and the left time skew. The proof then gives \(z\to1/2,p,q\to\infty\) and, after taking a subsequence, \(H=h/d\to H_0>0,\ \ell=[1+d+\gamma/(h+d)]^{-1}\to\ell_0>0\). Thus \(\gamma/h\) stays bounded. Equation (1) implies \(\ell_L/(1+\ell_L b^2)\to1\); since \(\ell_L b^2=\gamma/h\), it follows that \(\ell_L\) stays bounded and away from zero. Consequently \(\limsup|\omega_2|<1\). Any sequence for which the second velocity approaches or exceeds either endpoint in absolute value has \(g/\sqrt h\to\infty\), provided its limiting inferior of \(|\omega_2|\) is at least one.

For a subsequential limiting velocity \(v\) take \(c=1-v^2\in(0,1]\). Then \(\ell_L\to1/c,\ j_2/h\to v/c\), and
\[
  \ell_0=\frac{(1+H_0)c}{H_0+c},\qquad
  \lim\frac{b_{DE}+b_{ER}}{\sqrt h}
  =\frac{5(2+H_0+\ell_0)}{8\sqrt{H_0\ell_0}} .
\]
To obtain a velocity-dependent lower bound on either balance surface, minimize this expression over \(H_0>0\), or take half its minimum for the free maximum gap. Its square after removing the factor \(25/64\) is
\[
  L(H,c)=\frac{[H^2+2(1+c)H+3c]^2}{cH(1+H)(H+c)} .
\]
It diverges at zero and infinity, and its unique minimum is at the positive root of \(H^4-6cH^2-4c(1+c)H-3c^2=0\) by differentiation and the single sign change. Equivalently the minimizer is \(H=t^2-1\), where \(1<t\le2\) and \(c=(t-1)^3(t+1)/(2t-1)\). There \(\ell=(t-1)^2\) and the complementary lower bound is \(5(t^2-t+1)/[4\sqrt{(t-1)^3(t+1)}]\). For every \(H>0\) this expression is strictly decreasing in \(c\), as direct differentiation shows. At \(c=1\) the minimizing \(H=3\) recovers the sharp constant \(5\sqrt3/4\). At every nonzero prescribed \(v\) satisfying \(|v|<1\) the minimum strictly exceeds this value. Sharpness of that stronger stratum-specific bound would additionally require an attaining family at the given velocity. At winding zero the [known inner-balanced family](five-rod-zero-extremal.md) has rate 2 and violates the winding-one bound even at zero limiting second velocity. The real [winding-one Lean witness](../lean/VacuumBlackHoles/FiveRodSliceWitness.lean) checks the signed interior matrices; the exact analytic signed families realize the limiting zero-velocity stratum.

For a real nonvacuity witness at winding zero set all time and rotation data zero and take \((d,e,x,t)=(1/6,1/2,-1/12,1/6)\). Its original matrix is spectrally symmetric with six vanishing lower gauges, lengths \(h=1,d,e>0\) and residues \((-12/35,-1/2,1/2,3/2,-7/6,3/2,-15/8,1/3)\). With common denominator \(D=y(y-1)(y-7/6)(y-5/3)\) the five axial or horizon diagonal numerators are, respectively,
\[
 -(y-1)^2(3y-4)/3,\quad (3y-5)(6y-7)/18,\quad
 -y^2(3y-4)/3,\quad-y(24y-25)/12,\quad y(y-1)(3y-4)/3 .
\]
The diagonal is positive on each of its four open axis intervals and negative on the open horizon interval, exactly the determinant signs in (17)–(18) since the physical determinant is its negative reciprocal.
