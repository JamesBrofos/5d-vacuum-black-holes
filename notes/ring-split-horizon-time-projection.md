# The horizon angular matrix from its two exterior time columns

**Independently reviewed hand proof with exact and interval controls.** Consider the signed, mass-normalized single-horizon native system of LT 2020 (106), (119), with any number of axes on either side and arbitrary angular momenta. Use the doubled horizon interval \((d,Y)\), \(h=Y-d\), \(t=(y-d)/h\), \(j=(j_1,j_2)^T\) and \(w=(-j_2,j_1)^T\). Let \(P,S\) be the left and right exterior time diagonals at the same doubled spectral coordinate \(y\). In the native adapted horizon frame put \(G=-[I,-tj]\widetilde F_H[I,-tj]^T\). Two scalar entries of this angular matrix obey the rational identities
\[
 w^TGw=(y-d)^2(y-Y)^2(PS-1),\qquad
 \det G=h^2t^2(1-t)^2(2-P-S).                                           \tag{1}
\]
No ordinary balance or horizon topology assumption enters (1). [Native horizon conventions](general-horizon-form.md)

To see this, write the adapted horizon matrix as \(F=-A C_0 B^T\), where \(A\) is the inverse left prefix and \(B\) the forward right suffix, including the native horizon frame on each. Then \(A^{-1}B=Q\) and \(B^{-1}A=Q^{-1}\) are the native exterior transfers. The physical unit time column \(e_0\) satisfies \(C_0e_0=-e_0\). Spectral symmetry gives \(F^{-1}=-A^{-T} C_0B^{-1}=-B^{-T} C_0A^{-1}\). Consequently the \(F^{-1}\)-Gram matrix of \(a=Ae_0,b=Be_0\) has diagonal entries \((Q^{-1})_{00}=S,Q_{00}=P\) and mixed entry one. Every collected finite axial factor fixes \(e_0\). Both exterior terminal blocks contribute \(-e_0\); the adapted lower and upper inverse horizon blocks give
\[
              a=-e_3/(y-d),\qquad b=-(j_1,j_2,1)^T/(y-Y)
\]
in the adapted horizon frame numbered from 1. Since \(\det F=-1\), the determinant of the two-row Gram is \(-(a\times b)^TF(a\times b)\). The cross product is \((w,0)/[(y-d)(y-Y)]\), and \(w^Tj=0\). This gives the first identity. The two rows of \([I,-tj]\) have cross product \(n=(tj,1)^T\). Hence \(\det G=-n^TF^{-1}n\). Since \(n=ht(1-t)(b-a)\), the second identity follows. The sign of \(w\) has no effect on either calculation.

## The determinant deficit and the ordinary projected residues

Let \(a_x\ge0\) be the negative of the residue of \(P\) at \(x\le d\), and \(b_z\ge0\) the residue of \(S\) at \(z\ge Y\). Write \(E_x=(Y-x)a_x\), \(U_z=(z-d)b_z\). The native time partial fractions read
\[
 P=1-\frac{1+\sum E_x/(y-x)}{Y-y},\qquad
 S=1-\frac{1+\sum U_z/(z-y)}{y-d},\qquad \sum E_x+\sum U_z=1-h .
\]
Substitution in (1) yields the exact positive deficit
\[
 1-\frac{\det G}{t(1-t)}
   =\sum_{x<d}\frac{(d-x)E_x}{y-x}
     +\sum_{z>Y}\frac{(z-Y)U_z}{z-y}\qquad(d<y<Y).                  \tag{2}
\]
In particular equality holds throughout the horizon if every ordinary exterior time weight vanishes, and strictness holds throughout if any ordinary exterior time weight is positive. At a balanced outer corner with absolute lattice determinant at least one, the outer pivot exceeds one by the pressure law. The exterior angular estimate then forces a strictly positive exterior ordinary time weight. The [static real-frame control](ring-target-lattice.md) has zero deficit without the lattice hypothesis. [Time moment and signs](ring-time-budget.md) · [Exterior angular estimate](split-ring-outer-corners.md)

At a left ordinary node \(x<d\), the nonnegative horizon projection measured at that pole is \(-\operatorname{Res}_x(w^TGw)=(x-d)^2(x-Y)^2 a_x S(x)\). At a right node \(z>Y\), it is \(\operatorname{Res}_z(w^TGw)=(z-d)^2(z-Y)^2 b_z P(z)\). Both opposite pressures are strictly positive. Only the local side of the time field has a pole there. These equalities read off the residues in (1).

## Exact cancellation in the common horizon direction

Suppose the two primitive horizon neighbors \(D,E\) have the same oriented generator \(v\) and \(J=v\cdot j=0\). Write \(j=\sigma(v_2,-v_1)^T\). At a left ordinary node let \(D_x\) be the real lower amplitude of the native row of \(D\); at a right node let \(E_z\) be the real upper amplitude of \(E\). In the adapted horizon frame their transported rows have spatial parts \(-v/(y-d)\) and \(-v/(y-Y)\) and zero final component since \(J=0\). Using the ordinary residues above gives
\[
   \sigma^2D_x^2=(Y-x)^2 a_xS(x),\qquad
   \sigma^2E_z^2=(z-d)^2 b_zP(z).                                      \tag{3}
\]
This equality applies to every ordinary junction on either side, including those separated from the horizon by other finite axes. At the left inner ordinary node \(x\) the lower magnitude of \(D\) is its pivot, so smoothness gives \((Y-x)^2 a_x=\sigma^2/U_{\mathrm{prev}}\), where \(U_{\mathrm{prev}}\) is the outgoing doubled magnitude of its neighbor. At the right inner ordinary node the corresponding expression uses the incoming doubled magnitude of the next rod. [Repeated native rows](ring-split-repeated-axis.md) · [Corner product](general-corner-products.md)

Let \(C_L=1+\sum_{x<d}a_x\) and \(C_R=1+\sum_{z>Y}b_z\). When \(J=0\) the horizon-adjacent exterior weights \(a_d,b_Y\) vanish, and \(H_+^{-1}=C_L,H_-^{-1}=C_R\). For a ring, \(G=c(t)v^\perp(v^\perp)^T+t(1-t)K\), with \(c(0)=1/(D_+H_-),c(1)=1/(R_-H_+)\). Thus \(\det G/[t(1-t)]=c(t)v^TKv+t(1-t)\det K\). The positive semidefinite matrix \(K\) is finite also at both endpoints. By (1), \(\sigma^2 v^TKv=h^4 t(1-t)(PS-1)\). At \(d\) we have \((y-d)S(y)\to-C_R\), \(-hP(d)=C_L-h+h\sum a_x/(d-x)\) and by (2), \(\det G/[t(1-t)]\to h C_R\). At \(Y\) the reflected facts hold. These limits give two exact identities before ordinary balance:
\[
 \begin{aligned}
 \sigma^2D_+&=h C_R\Big(C_L-h+h\sum_{x<d}a_x/(d-x)\Big),\\
 \sigma^2R_-&=h C_L\Big(C_R-h+h\sum_{z>Y}b_z/(z-Y)\Big).
 \end{aligned}                                                          \tag{4}
\]
Multiplying the angular determinant expression by \(\sigma^2\) before taking limits includes \(\sigma=0\). Full ordinary balance gives \(D_+H_+=R_-H_-=T\), so the two measures must in addition satisfy
\[
 C_L^2\Big(C_R-h+h\sum_{z>Y}b_z/(z-Y)\Big)
   =C_R^2\Big(C_L-h+h\sum_{x<d}a_x/(d-x)\Big).                        \tag{5}
\]
Equations (3)–(5) use neither intermediate spatial jumps nor the number of ordinary nodes. They are necessary conditions and do not alone exclude the cancellation sheet. [Horizon affine interpolation plus positive corrections](ring-horizon-residues.md)

The checker verifies (1)–(3) as applicable on the singly spinning four-rod ring, the four independent choices of spin signs on a doubly spinning four-rod ring, and static split data. It also reads the original projected residues, tests (1) and (2) at two interior arguments, and tests (4) on certified seven-rod controls at exact cancellation with three left axes and with two on each side. Their horizons are respectively 0.003 and 0.009, both spins are nonzero, and all open rods are signed. A third rotating seven-rod control exercises the identities off the cancellation sheet. Their ordinary balance gaps are nonzero. The four-rod ring lacks a pair of inner ordinary corners straddling the horizon. [Original-matrix checks](https://github.com/JamesBrofos/5d-vacuum-black-holes/blob/research-record/scripts/ring_split_horizon_time_projection.py)
