# Two corner products and an obstruction to balance at finite rod collapse

**Exact computation and algebra.** For arbitrary winding and both spins, define
\[
 P(s)=1+\frac1s+\frac{j_2 f_0^L}{s(h+s)},\qquad
 f_0^L=\omega_2-f_0^D-f_0^E,\qquad h=\lambda_H,\quad d=\lambda_D,\quad e=\lambda_E .
\]
Positive-length data satisfying the five-rod matrix equations obey
\[
 (-2r_D^+)(2r_E^-)=P(d),\qquad
 (-2r_E^+)(2r_R^-)=P(d+e).
\]
Consequently the endpoint signs make both products positive. The two corner conditions become \(2r_E^-=\sqrt{P(d)}\) and \(2r_R^-=\sqrt{P(d+e)}\). An additional gauge identity shows that when \(E\) collapses to finite four-rod data with \(h,d,P(d)>0\) in the limit, the limiting inferior of \(\max(|b_{DE}|,|b_{ER}|)\) is at least \(3/5\). This includes the balanced ring approached by shrinking \(E\) at \(n=0\), with both spins allowed along the approach. [Five-rod equations](five-rod-system.md) · [Exact script and data test](https://github.com/JamesBrofos/5d-vacuum-black-holes/blob/research-record/scripts/five_rod_joint_identity.py)

## Spatial projection of the full matrix equation

Write \(Y=h+d,\ Z=h+d+e,\ x=f_1^D,\ t=f_1^E,\ X=d+x\). In this note \(D=(n,1), E=(n-1,1), R=(1,0)\) in matrix products denote row vectors. Thus \(D=E+R\). Write \(j=(j_1,j_2)^T\) and define
\[
 H_1=nd+(n-1)e+(n^2-1)x+((n-1)^2-1)t,\qquad
 U=f_0^D+f_0^E-\omega_2-\omega_1(H_1-j_1\omega_2-j_2\omega_1).
\]
For \(y=2k\), the spatial block after collecting the horizon transfer is
\[
 M(y)=\begin{pmatrix}
 -(y-Z)(1+j_1\omega_1/y)& H_1-j_2\omega_1-j_1U/y\\
 -(y-Z)j_2\omega_1/y & y+1-h-j_1\omega_1-j_2U/y
 \end{pmatrix}.
\]
Specifically, \(M\) is the spatial block of \(T_H^{-1}X_L C_0 X_R^T\), where \(T_H^{-1}=I-(1,-j_1,-j_2)^T(1,\omega_1,\omega_2)/y\) and \(X_L,X_R\) are the exterior factors in 2020 (143)–(147). The first column of \(M\) is \(-(y-Z)p(y)\), where \(p(y)=R^T+\omega_1j/y\). Set \(q=M(Z)(0,1)^T\). Direct multiplication gives
\[
 \det M(y)=-\frac{y-Z}{y}\,[y^2+(1-h)y+j_2 f_0^L],
 \qquad \det[p(Z),q]=(d+e)P(d+e).
\]
Here the square brackets in the determinant form a matrix with the two indicated columns. [Endpoint factors](five-rod-system.md) · [Symbolic matrix check](https://github.com/JamesBrofos/5d-vacuum-black-holes/blob/research-record/scripts/five_rod_joint_identity.py)

In the same two-dimensional frame put
\[
 c_D=(-x,d+nx)^T,\quad c_E=(-t,e+(n-1)t)^T,\qquad
 A_D(y)=I-\frac{c_DD}{y-h},\quad A_E(y)=I-\frac{c_EE}{y-Y}.
\]
These are the spatial parts of the inverse finite transfers. A purely spatial row times either inverse transfer stays purely spatial. The full condition \(C_0Q=(C_0Q)^T\) from 2020 Proposition 1 and (115)–(117), imposed by all twelve skew residues, makes \(Q^{-1}C_0\) symmetric. The spatial block of its congruence by \(X_R\) is \(A_E(y)A_D(y)M(y)\), which is therefore symmetric wherever defined.

Put \(\sigma=R+(t/e)E,\ \lambda=E-(X/d)D,\ \mu=E-(X/(d+e))D,\ \nu=\sigma A_D(Z)\). At \(y=Y\) the residue of the symmetric spatial block is \(-c_E\lambda M(Y)\). Since \(c_E\ne0\) and \(\sigma c_E=0\), its symmetry gives \(\lambda M(Y)\sigma^T=0\). This is precisely the lower spatial gauge of \(E\). At \(y=Z\), \(A_E(Z)=(1,1-n)^T\sigma\) and the first column of \(M(Z)\) vanishes. The vanishing skew entry is \(\nu q=0\). These are consequences of full spectral symmetry at the two distinct axis corners.

Contracting the adapted diagonal in the endpoint products gives, in the \(k\)-residue convention of (19),
\[
 -2r_D^+=DM(Y)\sigma^T/d,\qquad
  2r_E^-=\lambda M(Y)E^T/e,\qquad
 -2r_E^+=\mu q/e,\qquad 2r_R^-=\nu p(Z).
\]
For the first product take the determinant of the matrix with rows \(D,\lambda\) acting on \(M(Y)\) and columns \(\sigma^T,E^T\). Both change-of-basis determinants are one. The lower-left entry vanishes by the gauge. Thus its diagonal product is \(\det M(Y)=deP(d)\). For the outer corner use rows \(\nu,\mu\) and columns \(p(Z),q\). The row determinant is \(e/(d+e)\) and the upper-right entry vanishes. Its diagonal product is \(eP(d+e)\). Dividing by the positive lengths gives the two stated residue products.

## Elimination of both time jumps and the collapse bound

Write \(r=2r_E^->0,\ s=2r_R^->0\) and set
\[
 Q_Y=\frac Xd Dp(Y)-Ep(Y),\qquad
 Q_Z=\frac X{d+e}Dp(Z)-Ep(Z).
\]
The gauge \(\lambda M(Y)\sigma^T=0\) reads \(tr=eQ_Y\). Evaluating \(\nu p(Z)\) gives the second relation below and eliminates \(t/e\) without any assumption on either \(Q\):
\[
 s=\frac e{d+e}Dp(Z)+(1-t/e)Q_Z,\qquad
 rs=r\frac e{d+e}Dp(Z)+(r-Q_Y)Q_Z. \tag{1}
\]
Together with \(2rB_{DE}=P(d)-r^2,\ 2sB_{ER}=P(d+e)-s^2\), equation (1) applies throughout the signed, symmetric positive-length system. It makes both time jumps enter the on-shell corner formulas only through \(j_2 f_0^L\), given \(h,\omega_1,j,d,e,x\) and the two positive residues. Joint balance permits substitution of their positive square roots directly into (1).

Consider a sequence at fixed winding with all ten parameters tending to finite values, \(e\to0,\ d\to d_0>0,\ h\to h_0>0,\ P(d)\to P_0>0\). A geometric \(E\)-collapse also takes \(f^E\to0\); the bound already holds under the stated limits. Both \(P(d+e)\to P_0\) and \(Q_Y-Q_Z\to0\). The relative gaps are
\[
 b_{DE}=\frac{P(d)-r^2}{P(d)+r^2},\qquad b_{ER}=\frac{P(d+e)-s^2}{P(d+e)+s^2}.
\]
If along a subsequence both absolute gaps were bounded by some \(c<3/5\), both \(r/\sqrt{P(d)}\) and \(s/\sqrt{P(d+e)}\) would lie between \(\sqrt{(1-c)/(1+c)}\) and its reciprocal. Thus, passing to a further subsequence, \(r,s\) have positive finite limits \(r_0,s_0\). Equation (1) gives \(r_0s_0=(r_0-Q_0)Q_0\le r_0^2/4\) by the square \((r_0-2Q_0)^2\), where \(Q_0\) is the common limit. Hence \(r_0/s_0\ge4\), whereas the gap bounds give \(r_0/s_0\le(1+c)/(1-c)<4\). This proves the limiting inferior bound. Equality of the limiting maximum at \(3/5\) forces \(r_0=2\sqrt{P_0},\ s_0=\sqrt{P_0}/2,\ Q_0=\sqrt{P_0}\) on a subsequence realizing it.

On an inner-balanced sequence \(r\to\sqrt{P_0}\). Equation (1) gives \(\limsup s\le\sqrt{P_0}/4\), hence \(\liminf b_{ER}\ge15/17\). On an outer-balanced sequence \(s\to\sqrt{P_0}\). Every finite positive subsequential limit of \(r\) must then be at least \(4\sqrt{P_0}\). If \(r\to0\) or \(r\to\infty\) along a subsequence, \(|b_{DE}|\to1\) there. Consequently \(\liminf |b_{DE}|\ge15/17\).

On \(j_2=0\) the length bound can also be written without residues. Put \(u=d+nx,\ R_d=\sqrt{1+1/d},\ R_{d+e}=\sqrt{1+1/(d+e)}\). Under joint balance \(tr=eQ_Y\) gives \(t=eR_du/Y\), and the outer residue then gives
\[
 \frac{Z}{R_{d+e}}=e+u+\frac{R_d}{Y}u[(n-1)e-u].
\]
Completing the square yields the necessary condition
\[
 [Y+(n-1)eR_d]^2-4R_dY(Z/R_{d+e}-e)
   =[Y+(n-1)eR_d-2R_du]^2\ge0 .
\]
At \(e=0\) the left side becomes \(-3Y^2\) for \(h,d>0\). The strictly negative region excludes joint balance for positive lengths as well. For instance \(n=h=d=e=1\) belongs to it. At \(n=1\), the lower spatial gauge is \(2tr_E^-=eX(d+1)/(dY)\), so \(X\) and \(t\) have the same sign or both vanish.

## The off-shell linear combination

Even before imposing any matrix equation, the two gaps are affine in \(U\), with all remaining time and velocity dependence through \(h,\omega_1,j\). Define \(J_D=Dj,\ J_E=Ej\) and
\[
 a=XJ_D-(d+e)J_E,\qquad b=(X+t)J_D-dJ_E.
\]
Let \(G_1=2deYB_{DE}\), \(G_2=2e(d+e)ZB_{ER}\). A superscript \(0\) means evaluate the spatial expression at \(U=0\) holding the other quantities fixed. Directly from the four contractions one obtains
\[
 G_1=G_1^0-bU,\quad G_2=G_2^0+aU,\qquad aG_1+bG_2=aG_1^0+bG_2^0 .
\]
The exact script gives the two spatial expressions and verifies this identity symbolically. At \(n=1,j_2=0\) the weights are \(j_1X,\ j_1(X+t)\); after removing the common scalar the right-hand side is exactly the polynomial \(N\) in the earlier identity. At general spins, the second independent time variable \(\omega_1\) remains at fixed \(h\) in the spatial block. [Earlier corner identity](five-rod-corners.md)

**Numerical test.** The surface data contain opposite-sign weights \(a,b\) at each of the eight windings. For example, the accepted winding-one Sobol sample at \((d,e,j_1,j_2)\simeq(0.56658034,2.28819165,-0.69130357,-0.09139918)\) gives \(a\simeq0.23066,\ b\simeq-0.17311\), with symmetry residual below \(2\times10^{-14}\). Consequently this off-shell combination gives no general positive-weight certificate on the sampled branches. The script option \(--samples\) prints current counts. [Sample data](https://github.com/JamesBrofos/5d-vacuum-black-holes/blob/research-record/data/five-rod-surfaces/n+1.csv) · [Data definitions](five-rod-surface-map.md)

## Exact controls

At the signed static \(n=2,d=e=h=1,\ x=-1/2,\ t=0\) point all twelve symmetry equations and the gauges vanish. The products are \(2,3/2\), respectively. The off-shell weights both vanish there, and the actual gaps are \(1/2,5/4\). Setting \(j=0\) in the product and gauge identities gives a static template for arbitrary winding. At the earlier sign-only counterexample the two spatial symmetry conditions \(\lambda M(Y)\sigma^T,\nu q\) evaluate to \(-157/112,\ 101/528\), respectively. [Static family](five-rod-static.md) · [Off-shell example](five-rod-corners.md)

For either single collapse, first cancel the rod with zero length and zero jumps in the transfer product. At winding zero in the reduced system the balanced ring has \(h=3/7,\ \lambda_{\mathrm{surviving}}=9/7,\ j_2=0\), giving \(P=16/9=(-2r_\mathrm{finite}^+)(2r_R^-)\) with residues \(-2/3,2/3\). This applies at \(n=0\) when \(E\) disappears and at \(n=1\) when \(D\) disappears. The two-corner expression itself loses its two distinct poles at the boundary. When \(D\) shrinks, \(P(d)\) diverges on the singly spinning controls, so the \(E\)-collapse estimate does not apply there. The same two cancellations at the static winding-one control give \(P=2\) and a nonzero surviving gap. The script compares the surviving spectral diagonals identically in \(y\) on all four insertions. The general interior joint-balance question remains open. [Reduced ring](identity.md) · [Collapse conventions](five-rod-system.md)
