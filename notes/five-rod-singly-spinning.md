# Joint balance at winding one with a single angular momentum

**Statement for review, exact computation.** For the ordered rods \(L,H,(1,1),(0,1),R\), suppose \(j_2=0\) and \(h=\lambda_H=1-\omega_1j_1,d=\lambda_D,e=\lambda_E\) are positive. The two finite spatial gauge equations, the two skew equations through index 2 at the last pole, and the strict signs \(r_E^->0,r_R^->0\) already exclude \(B_{DE}=B_{ER}=0\). Consequently the full symmetric, endpoint-admissible slice cannot be jointly balanced. The corner conditions here are necessary for smoothness by Lucietti and Tomlinson (2020), Appendix B.1, and (2021), (31)–(37). The proof allows both signs of \(j_1\), including zero. [Boundary equations](five-rod-system.md) · [Exact polynomial checks](https://github.com/JamesBrofos/5d-vacuum-black-holes/blob/research-record/scripts/five_rod_slice.py)

## Two products of corner residues

Write \(s=d+e,\ u=d+h,\ p=s+h=u+e,\ X=d+f_1^D,\ t=f_1^E\), and set
\[
 K=j_1(f_0^D+f_0^E-h\omega_2),\qquad
 M=K-h^2-2du-d+(d+1)t.
\]
Let \(G_D,G_E\) be the spatial components of the lower finite gauges in the doubled spectral coordinate \(y=2k\). Let \(S_{i,ab}\) be the \(ab\) entry of the skew residue of \(C_0Q\) at \(Z_i\), with coordinate indices starting at zero. The rank-one matrix products of the 2020 paper, (143)–(147), give
\[
\begin{aligned}
2deu\,r_D^+ &=tM-(d+1)e^2, &
2deu\,r_E^- &=XM+du^2,\\
-2esp\,r_E^+&=XM-Xe(s+2u-t)+sp^2, &
2esp\,r_R^- &=(s+1)[e^2+X(e-t)],\\
G_E&=2t r_E^- -X(d+1)e/(du),\\
dhsG_D&=[d^2-X(d+t)](K-h^2)+X(2d^2+2de+e^2-t^2)-d^3+d^2t .
\end{aligned}
\]
Two identities hold before imposing symmetry or the gauges:
\[
\begin{aligned}
4r_D^+r_E^-+(d+1)/d&=M G_E/(deu),\\
4r_E^+r_R^-+(s+1)/s
 &=\frac{X(s+1)}{es^2p}\,[j_1 S_{4,02}-(s+1)S_{4,12}].
\end{aligned}
\]
The script verifies all these identities directly with symbolic \((j_1,\omega_1,\omega_2,f_0^D,f_1^D,f_0^E,f_1^E,d,e)\). In particular this step uses no division by the spin. Under the stated equations the products \((-2r_D^+)(2r_E^-)\) and \((-2r_E^+)(2r_R^-)\) equal \((d+1)/d\) and \((s+1)/s\), respectively.

## Elimination on the putative joint locus

Assume both gaps vanish. Define \(a=\sqrt{d/(d+1)}\) and \(b=\sqrt{s/(s+1)}\); then \(0<a<b<1\). The residue products and the two signs force
\[
 -2r_D^+=2r_E^-=1/a,\qquad -2r_E^+=2r_R^-=1/b .
\]
Putting \(z=t/e\), the equation \(G_E=0\) gives \(X=auz\). The right residue equation gives \(e+X(1-z)=bp\), hence
\[
 u=\frac{e(1-b)}{\Delta},\qquad \Delta=b-az+az^2>0 .
\]
Indeed \(\Delta=a(z-1/2)^2+b-a/4\). If \(z=0\), then \(X=0\) and the formula for \(r_E^-\) gives \(u/e=1/a\). The right equation at \(z=0\) gives \(u/e=(1-b)/b<1/a\). Thus \(z\ne0\), so \(X\ne0\).

The entry for \(r_E^-\) gives \(XM=du(e/a-u)\), hence
\[
 K-h^2=2du+d-(d+1)t+\frac{d(e/a-u)}{az}.
\]
Use the right side in \(dhsG_D\) above and call the resulting rational function \(D_*\). Independently, inserting \(XM=du(e/a-u)\) into the entry for \(r_E^+\), then dividing by \(e>0\), gives
\[
 E_* = du/a + u^2+2su+se-X(s+2u-t)-s(u+e)/b =0 .
\]
Both functions must vanish. Express them in \((a,b,z)\) using \(d=a^2/(1-a^2)\), \(s=b^2/(1-b^2)\), \(e=s-d\), and the formulas for \(u,X,t\) above. In reduced form their denominators are, respectively,
\[
 z(b-1)^2\Delta^2(b+1)^3(a^2-1)^4,\qquad
 (b+1)^2(a^2-1)^2\Delta^2.
\]
Remove the nonzero factors \(a^2b(a^2-b^2)\) and \(a(a^2-b^2)\) from the respective numerators, defining polynomials \(P,Q\) of degrees six and four in \(z\). A common finite root forces the resultant in \(z\) to vanish, including at specializations where a leading coefficient vanishes.

Exact integer polynomial arithmetic gives
\[
 \operatorname{Res}_z(P,Q)=
 -a^4 b^4(a^2-1)^4(b^2-1)^2(a^2-b^2)^2
 (ab-a+b)(4ab-2a+1)VW .
\]
The first linear factor is positive since \(b>a\). The second exceeds \(4a^2-2a+1=4(a-1/4)^2+3/4\). The factor \(V\), written as a quadratic in \(Y=b^2\), is
\[
 -(3a^3+a^2+4a+1)Y^2
 +(a^5+11a^3+4a^2+2a)Y
 -(3a^5+a^4+4a^3+a^2).
\]
Its discriminant is \(a^3(a-4)(a^2-1)^2(a+2)^2<0\), so it has no real zero.

For reproducibility define \(W\) as the quotient of the computed resultant by the other displayed polynomial factors, with the displayed minus sign. The exact division has zero remainder. The resulting 41-term integer polynomial has degree ten in \(a\) and total degree twelve. Put \(m=a/(b-a)>0\), \(l=b/(1-b)>0\), so \(b=l/(1+l)\), \(a=ml/[(1+m)(1+l)]\). The coefficients of
\[
 (1+m)^{10}(1+l)^{12}W\!\left(\frac{ml}{(1+m)(1+l)},\frac{l}{1+l}\right)
\]
are all nonnegative, with 87 nonzero coefficients between 4 and 115572. The exact check constructs this polynomial term by term. Thus \(W>0\), the resultant is nonzero, and joint balance is impossible. [Reproduction](https://github.com/JamesBrofos/5d-vacuum-black-holes/blob/research-record/scripts/five_rod_slice.py)

**Lean.** Lean sets \(a=(2r_E^-)^{-1}\), \(b=(2r_R^-)^{-1}\). The corner products on joint balance give the same length identities for \(a^2,b^2\). It keeps the equation \(a^2zM=d(e-au)\) in cleared form, which covers \(z=0\) as well. For the integer elimination Lean verifies a Bézout identity in the coefficients of \(z^0,\ldots,z^9\); the two multiplier polynomials have degrees three and five. Its right side is the displayed resultant with a common nonzero factor removed. The factor signs and the substitutions into both original spatial equations are also checked in Lean. [Scalar theorem](../lean/VacuumBlackHoles/FiveRodSlice.lean) · [Polynomial certificate](../lean/VacuumBlackHoles/FiveRodSliceElimination.lean) · [Signs](../lean/VacuumBlackHoles/FiveRodSliceSigns.lean)

## Signs and controls

The lower \(E\) gauge and \(r_E^->0\) make \(X\) and \(t\) have the same sign. Full symmetry and \(r_L^+<0\) also exclude \(X=t=0\) even away from joint balance. Indeed write \(V_0=j_1\omega_2\). Directly from the first pole,
\[
 S_{1,02}=2r_L^+(f_0^D+f_0^E-\omega_2),\quad
 upS_{1,12}=[u^2-X(u+t)](V_0-d+t)+Xp^2.
\]
If \(X=t=0\), the two equations force \(K=(1-h)V_0\) and \(V_0=d\). The spatial \(D\) gauge also requires \(K=d+h^2\). Together these imply \(h(d+h)=0\). Thus \(X\) and \(X+t\) have the same strict sign wherever the full hypotheses hold. The joint-balance proof allows either sign.

At the [certified rotating point](five-rod-rotating-corner.md), \(d=1/100,e=9/7\), the exact box gives \(10^{-5}<X<11\cdot10^{-6}\), \(0.0095<X+t<0.0096\), and \(0.000017<N<0.000018\) in the previous joint identity. It meets all the hypotheses and has \(B_{ER}=0\). The [sign-only example](five-rod-corners.md) has \(N=-1/16\), with both finite gauges and symmetry directly testable. In the \(D\)-collapse to the balanced four-rod ring, \(d=X=t=0,\ e=9/7,\ h=3/7\), so \(N=0\). The surviving outer gap vanishes there. The universal corner product \((d+1)/d\) and the coordinate \(a>0\) both require positive \(d\); the disappearing corner has no interior residue test at the collapsed point.

For discrete samples, normalize \(N\) by the positive sum
\[
 2deu|X|(|r_D^+|+|r_E^-|)+2esp|X+t|(|r_E^+|+|r_R^-|).
\]
The sign script reports the counts of all sign triples and the minimum of this signed quantity over every accepted \(n=1,j_2=0\) row in the current data file. The two gaps can have opposite signs, as on the samples near the partially balanced ring. [Numerical data](https://github.com/JamesBrofos/5d-vacuum-black-holes/blob/research-record/data/five-rod-surfaces/n+1.csv) · [Sampling conventions](five-rod-surface-map.md)

## A rotating witness over a quadratic field

**Exact computation.** Set
\[
 d=13/60,\quad e=1/20,\quad j_1=\sqrt{36062}/195,\quad j_2=0,\quad
 j_1\omega_1=13/15,\quad j_1\omega_2=7/65 .
\]
The finite potentials are \(j_1 f_0^D=23/195,\ f_1^D=-19/120,\ j_1 f_0^E=-2/195,\ f_1^E=1/60\). Thus \(h=2/15, X=7/120\). Direct substitution gives zero for the twelve spectral skew residues and the six lower gauges. The eight incident residues in rod order are
\[
 (-13/36,-117/1387,1/2,13/2,-1,73/52,-9/4,19/36).
\]
They give \(B_{DE}=-21/52\) and \(B_{ER}=31/18\). To check the open rods, substitute, in order, \(-y,hy/(1+y),(h+(h+d)y)/(1+y),(h+d+(h+d+e)y)/(1+y),h+d+e+y\), with \(y>0\), into the signed spectral diagonal entries. Exact simplification over \(\mathbb Q(\sqrt{36062})\) gives positive numerator and denominator polynomials on all five rods. The script checks that each nonzero coefficient has the same strict sign and that the leading denominator sign normalizes it to positive. This witness also shows that the inner gap can be negative on the exact singly spinning slice. [Exact witness checks](https://github.com/JamesBrofos/5d-vacuum-black-holes/blob/research-record/scripts/five_rod_slice_witness.py)

## A rational rotating witness

**Exact computation, proposed for the Lean witness.** At \(n=1,j_2=0\), take
\[
 (d,e,j_1)=\frac1{2896577}(1258623,1252125,2285360),\qquad
 (\omega_1,\omega_2)=\left(\frac{125}{224},\frac{891}{8480}\right),
\]
\[
 f^D=\left(\frac{8037}{59360},-\frac{7600509}{23172616}\right),\qquad
 f^E=\left(-\frac{45}{1484},\frac{298125}{2896577}\right).
\]
Direct substitution yields \(h=3242529/5793154\), vanishing skew residues and lower gauges, and the eight endpoint residues
\[
 (-1325/4312,-3242529/10067456,1/2,804399944/314525313,
 -10/9,103880/139847,-539/388,70225/181188).
\]
The gaps are \(463550/1258623\) and \(8801629/8787618\). The five rational chart substitutions above give signed diagonal entries positive for all \(y>0\), including both semi-infinite axes. This supplies original rotating data over \(\mathbb Q\) at positive rod lengths. [Exact witness checks](https://github.com/JamesBrofos/5d-vacuum-black-holes/blob/research-record/scripts/five_rod_slice_witness.py)

**Exact computation.** With the same fixed lengths as the rotating anchor and \(j_1=29/25,j_2=0\), a rational contraction certifies another matrix-symmetric solution. It meets every endpoint and open-rod sign and has \(-0.000307<N<-0.000305\). Thus the unconditional sign proposed for \(N\) fails even after all twelve symmetry conditions are imposed. A rational static interior witness is \(d=1,e=4/5,f_1^D=-2/3,f_1^E=1/5\) with zero spins, velocities and time jumps. Its gaps are \((1/12,25/24)\). [Exact witness calculations](https://github.com/JamesBrofos/5d-vacuum-black-holes/blob/research-record/scripts/five_rod_slice_witness.py)

The fresh review reproduced the cleared transfers independently and verified the argument through the Sylvester determinant, including degree drops. The sign-only example violates both spatial gauges (\(22/9,-157/112\)) and both retained skew entries (\(421/132,247/264\)). An interior zero-winding control has \(d=1/6,e=1/2,f_1^D=-1/12,f_1^E=1/6\), with all time variables zero. Its gauge and skew entries vanish and all eight signs hold, but substituting its data into the winding-one lower-E gauge identity gives a discrepancy of \(-1/4\).
