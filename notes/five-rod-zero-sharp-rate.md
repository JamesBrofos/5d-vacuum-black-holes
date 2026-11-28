# Sharp winding-zero relative gap at double collapse

**Exact algebra and analytic branch, independently reviewed.** Suppose \(n=0\), all lengths and four finite jumps tend to zero, \(j_1,\omega_1\to1,j_2\to0\), and the data are signed, symmetric and lower-gauged. Let \(g=\max(|b_{DE}|,|b_{ER}|)\). Then \(\liminf g/\sqrt h\ge\sqrt3\), and on the inner-balanced surface \(\liminf b_{ER}/\sqrt h\ge\sqrt3\). Both bounds are sharp even if both momenta must be nonzero. The bound permits unbounded second velocity initially. No outer-balanced surface exists at this winding at positive lengths. [Global outer Gram theorem](five-rod-winding-gap.md) · [Direct six spatial contractions](five-rod-joint-identity.md) · [Exact check and sharp example](https://github.com/JamesBrofos/5d-vacuum-black-holes/blob/research-record/scripts/five_rod_zero_sharp_rate.py)

## Necessary length scales

Write \(p=-2r_D^+, r=2r_E^-,q=-2r_E^+,u=2r_R^-\), \(S=d+e,Y=h+d,Z=h+S\), \(x=f_1^D,t=f_1^E,z=t/e\), \(W=j_1\omega_1\), \(\alpha=j_2\omega_1,\beta=j_2\omega_2,\tau=j_2/j_1\), and \(\gamma=j_2 f_0^L\). The mass relation gives \(\beta=1-h-W\to0\), and \(\gamma=\beta-j_2(f_0^D+f_0^E)\to0\), with \(\gamma\ge0\) by the first time skew. Only sequences with \(g=O(\sqrt h)\) can affect either sharp constant. Then \(q/u, p/r=1+O(\sqrt h)\), and the two products are \(pr=P(d),qu=P(S)\).

Put \(v_R^2=1-(f_0^R)^2\). The outer determinant at \(m=-1\) gives
\[
 1+O(\sqrt h)=q/u\ge 1/u+1/(1-u v_R^2),
 \qquad v_R^2\ge Z/(1+S),\quad 0<u v_R^2<1 .
\]
Hence \(1/u=O(\sqrt h)\) and \(uZ=O(\sqrt h)\). We get \(u\asymp1/\sqrt h,\ Z=O(h)\), where the first upper bound uses \(Z\ge h\). As \(P(S)\ge1/S\), also \(S\asymp h\). The pressure formula \(P(S)=1+(1+\gamma/Z)/S\) now gives \(\gamma=O(h)\). The left-axis bound gives \(|j_2|\le2h/3\) when \(|f_0^L|\le1/2\) and \(|j_2|\le2\gamma\) otherwise, so \(j_2=O(h)\), \(\beta=\gamma+o(h)\). Pass to a subsequence such that \(S/h\to M>0\) and \(\gamma/h\to T\ge0\), both finite. In particular
\[
      u\sqrt h,\ q\sqrt h\ \longrightarrow\
      \eta=\sqrt{[1+T/(1+M)]/M}.
\]

Use the three axial rows of the [winding-one proof](five-rod-one-axes.md) at winding zero. The change is their coefficient at infinity, which is \((0,-1,1)^{\otimes2}-(1,1,0)^{\otimes2}\). The pole kernels at \(0,h\) and their mixed contraction give
\[
 S(u-qz^2)\ge e(1-2z).
\]
Indeed the mixed contraction equals \(dY[p-r(1-z)^2]+e^2(1-2z)-SZ(u-qz^2)=0\). Subtract \(d/Y\) times this equality from the nonpositive contraction with the kernel at \(h\) on both sides. Since \(q/u\to1\) and \(u\to\infty\), the monic quadratic bound gives \(|z|\le1+o(1)\).

At winding zero the spatial row in the outer gauge is \(\nu=(1-z,[ez+(1-z)x]/S)\). Its pairing with the first horizon column gives
\[
 Zu=(1-z)[Z+W+\alpha x/S]+\alpha ez/S .
\]
Here \(\alpha=O(h),\ x\to0\). Consequently \(z\to1\) and \((1-z)/\sqrt h\to(1+M)\eta\). For \(\xi=j_1 U\), with \(U\) defined in the corner formula, the remaining outer skew gives
\[
 (\nu_1+\tau\nu_2)\xi/Z=\nu_1(-e-x-\alpha)+\nu_2(Z+\beta),\qquad
 \nu_1+\tau\nu_2=Z(u-\nu_1)/W\asymp\sqrt h.
\]
The numerator is \(O(h+\sqrt h\,|x|)\), so \(\xi/Z=O(\sqrt h+|x|)=o(1)\).

For the lower D gauge the second row of \(M(h)\) is \((S\alpha/h,h+\beta-\tau\xi/h)\). Its components are respectively \(O(h)\) and \(h(1+T+o(1))\). The normalized row testing the lower D residue is \(d^{-1}[D-(e-t)E/S]\), with \(D=(0,1), E=(-1,1)\). Since \((e-t)/S=O(\sqrt h)\), the [lower D contraction](five-rod-small-second-spin.md) gives \(2r_D^-d/h\to1+T\). Its exact cofactor relation reads
\[
 x/d=-t/(d+t)-S\alpha/[(d+t)h(2r_D^-)] .
\]
Here \((d+t)/S\to1\), \(d\le S=O(h)\), and \(2r_D^-\) stays bounded away from zero. Thus \(x/d=O(1)\). The lower E gauge gives \(zYr=Y+W+\alpha x/d\to1\). This and the pressure give \(d=O(h^2)\), hence \(hr\to1\) and more precisely \(d/h^2\to1+T\).

## The remaining gap

Let \(A\) denote the three-row coefficient at infinity minus the two finite-corner residues. The remaining two poles have rank at most one each, so \(\det A=0\). In winding zero its entries obey
\[
 A_{11}=p-1+q(1-z)^2,\quad A_{12}=q(1-z)-1,\quad A_{13}=0,
 \qquad A_{22}=q-r,\quad A_{23}=rz-1,\quad A_{33}=1-u-rz^2
\]
in one-based indices. We have \(A_{11}\asymp1/h,\ A_{12}=O(1),\ A_{33}=O(1/h)\). Therefore its final two-by-two determinant \(D_2=A_{12}^2 A_{33}/A_{11}=O(1)\). An exact expansion gives
\[
 D_2/r=u-q+q(1-z)(1+z)+2z-1+[q(1-u)-1]/r .
\]
Its limit is zero. This determines twice the raw balance gap \(q-u\to1+(1+2M)\eta^2\), and
\[
 \frac{b_{ER}}{\sqrt h}\to\frac{1+(1+2M)\eta^2}{2\eta}
 \ \ge\ \frac{1+3M}{2\sqrt M}\ \ge\sqrt3 .
\]
The first expression increases for \(\eta\ge1/\sqrt M\). Equality throughout requires \(M=1/3,T=0\). This proves the two asserted bounds after taking subsequences.

## Signed attaining branch

Use the [winding-zero chart](five-rod-zero-extremal.md) with \(e=\varepsilon^2, h=3\varepsilon^2\), \(j_2=0,\omega_1=(1-3\varepsilon^2)/j_1,\omega_2=v\varepsilon^2\), and the same remaining jump and momentum formulas. In the sixth symmetry equation take coefficient four multiplying \((S_{1,12}-j S_{1,02})/h^2\). It cancels the first two powers in the same way as coefficient two in the equal-length chart, and on the other five zero sets it isolates \(-S_{3,12}/(hd)\). The seventh equation is inner balance. At the rational centre \((v,c,U,V,F,G,b)=(-1,3/2,-45/2,5/2,81,4,9)\) the normalized Jacobian determinant is −5038848. All seven denominators are nonzero. The analytic implicit branch has four nonzero diagonal pivots, all eight signed endpoint residues and twenty strictly positive signed Bernstein coefficients on the five open rods. The outer residues begin at \(-1/(2\varepsilon),1/(2\varepsilon)\); the raw gap tends to 3, hence \(b_{ER}/\sqrt h\to\sqrt3\). At each fixed sufficiently small positive \(\varepsilon\), the seven independent equations persist when \(j_2\) varies and \(\omega_1=(1-h-j_2\omega_2)/j_1\). Choosing sufficiently small nonzero \(j_2\) of either sign preserves the signatures, the coordinate limits and the relative gap divided by \(\sqrt h\) to within \(\varepsilon\).

The known winding-one outer-balanced branch has \(b_{ER}=0\); its inner-balanced branch has \(d/h\) bounded away from zero, whereas every competing winding-zero sequence forces \(d/h\to0\). The positive-length static winding-zero Lean witness checks two residue signs, two lower spatial gauges and two final skew entries. The signed analytic family above realizes the full sequence hypotheses, and the four-rod balanced ring with E deleted tests the need for distinct corners. [Lean matrix witnesses](https://github.com/JamesBrofos/5d-vacuum-black-holes/blob/research-record/lean/BlackLens/FiveRodWindingExamples.lean) · [Winding-one controls](five-rod-one-sharp-rate.md)

The [positive-length winding-zero Lean witness](../lean/VacuumBlackHoles/FiveRodZeroSignedWitness.lean) checks six gauges, original spectral symmetry, eight residues and all five open determinant signs at the rational static control. The [left-axis moment note](five-rod-extremal-velocity.md) gives its five diagonal polynomials.
