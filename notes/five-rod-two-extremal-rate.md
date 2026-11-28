# The first lens winding cannot attain the square-root extremal scale

**Exact original-matrix and limiting argument, independently reviewed.** At winding two set \(g=\max(|b_{DE}|,|b_{ER}|)\). On positive-length, signed, symmetric, lower-gauged data with \(h,d,e\to0\), four vanishing finite jumps, \(j_1,\omega_1\to1,j_2\to0\), one has \(g/\sqrt h\to\infty\). The second velocity can initially be unbounded. This distinguishes the first lens winding from winding zero, although their terminal Gram bounds have the same square-root scale. Whether both gaps can approach zero more slowly at winding two is left open.

Use the [winding-zero pressure notation](five-rod-zero-sharp-rate.md), so \(S=d+e,Y=h+d,Z=h+S,\gamma=j_2 f_0^L,\alpha=j_2\omega_1,\beta=j_2\omega_2,W=j_1\omega_1,\tau=j_2/j_1\), and \(p=-2r_D^+,r=2r_E^-,q=-2r_E^+,u=2r_R^-\). Suppose to the contrary \(g=O(s)\), \(s=\sqrt h\), along a sequence. The squared last winding is one here as at winding zero. Its outer time and spatial minor gives \(q/u\ge 1/u+1/(1-u[1-(f_0^R)^2])\), with \(1-(f_0^R)^2\ge Z/(1+S)\) and positive denominator. The argument in that note gives \(S\asymp h,\gamma,j_2=O(h),\beta=\gamma+o(h)\). Pass to limits \(S/h\to M>0,\gamma/h\to T\ge0\), and write
\[
   us,qs\to\eta>0,\qquad M(1+M)\eta^2=1+M+T .
\]
The pressure products and the small relative gaps give \(p/r,q/u\to1,\ pr=P(d),\ qu=P(S)\), and \(p,r\asymp1/\sqrt d\).

## Left projection and spatial rows

Put \(b=f_0^L,f=f_0^D,x=f_1^D,t=f_1^E,z=t/e, X=d+2x\). Write \(K=1+2z\), \(A=p-r(1-z)^2\), \(B=u-qz^2\). The [three-axis residue sum](five-rod-one-axes.md) has the same two upper pole contributions as at winding one, with infinity coefficient \((2,1,1)^{\otimes2}-(1,1,0)^{\otimes2}\). Contract its remaining two poles against their respective kernels at zero and \(h\), and use the nonpositive contraction against the kernel at \(h\) twice. This gives
\[
   dYA+e^2K-SZB=0,\qquad SB\ge eK,\qquad dA\ge eK.                 \tag{1}
\]
The two inequalities follow by removing the first and last terms, respectively, from \(d^2 A+e^2K-S^2B\le0\) using the equality. Since \(K=(1+z)^2-z^2\), the first bounds \(|z|\le1+o(1)\). The [left reciprocal moment](five-rod-extremal-velocity.md) then implies \(b,\omega_2=O(1)\).

The original upper D column has time and axial projections zero and \(z/p\), respectively, in the left frame. Its canonical prefix is \(X_L^{-1}(Y)T_H(Y)\) applied to \((-f,-x,X)^T\). Subtract \(j_2/(Y+\gamma)\) times its time row from its axial row. The resulting covector through both transfers is \((j_2,0,1)/(Y+\gamma)\), since it annihilates the update to the horizon transfer. The two exact left equations are
\[
 X-j_2f=(Y+\gamma)z/p,\qquad
 [Y+\gamma+dY]f=(Y+\gamma)(-\omega_1 x+\omega_2 X)-bdX.           \tag{2}
\]
Consequently \(|f|=O(d+|X|)\), \(X=O(h\sqrt d+hd)\). The [outer spatial row](five-rod-small-second-spin.md) has components
\[
 \nu_2=[ez+(1-z)x]/S,\qquad
 \nu_1=1-z+2\nu_2=(e/S)(1+z)+(1-z)X/S,
 \qquad Zu=(Z+W)\nu_1+\alpha\nu_2.                                \tag{3}
\]
In particular \(\nu_2=O(1),\ \nu_1/(Zu)\to1\). Take a subsequential limit \(\theta=e/S\to\theta_0\in[0,1]\).

## A terminal rod of comparable length

If \(\theta_0>0\), (3) gives \(z\to-1\). By \(dA\ge eK\) in (1), \(dr=O(h)\), so \(d=O(h^2),\theta_0=1,X=O(h^2)\). Hence \((1+z)/s\to(1+M)\eta\). Write \(dr/h\to a\ge0\) on a subsequence. The pressure product gives \(dr^2\to1+T\), and therefore \(1/(hr)\to a/(1+T)\). The mixed equality in (1) gives
\[
 B\to-3a/[M(1+M)]-M/(1+M).                                      \tag{4}
\]

The matrix of the two remaining poles, call it \(N\), has rank at most two. Its independent entries are
\[
 N_{11}=3+p+q(1-z)^2,\quad N_{12}=1+q(1-z),\quad N_{13}=2,\quad
 N_{22}=q-r,\quad N_{23}=1+rz,\quad N_{33}=1-u-rz^2.
\]
Let \(D_2=N_{22}N_{33}-N_{23}^2\). From \(\det N=0\),
\[
 D_2/r=(N_{12}^2N_{33}-2N_{12}N_{13}N_{23}+N_{13}^2N_{22})/(N_{11}r)
 \to-4\eta^2a/(1+T).
\]
Indeed \(r\gg q\), \(N_{11}/r\to1,N_{33}/r\to-1\), and \(sN_{12}\to2\eta\). Direct expansion also gives \(D_2/r=B-2z-1+[q(1-u)-1]/r\). Together with (4) this requires
\[
 3a/[M(1+M)]-3\eta^2a/(1+T)=1/(1+M).
\]
The left side is nonpositive by the formula for \(\eta\), a contradiction.

## A shorter terminal rod

If \(\theta_0=0\), \(d\sim S\sim Mh\), and all four doubled residues \(p,r,q,u\) are asymptotic to \(\eta/s\). Divide (1)'s equality by \(SZr\). Each limiting \(z\) satisfies \(1-(1-z)^2=1-z^2\), giving \(z\to1/2\). Put \(a=(1+M)\eta>0\). Equations (2) and (3) yield
\[
 X/(ds)\to a/2,\qquad e/(Ss)\to a/2,\qquad \nu_1/s\to a,\quad \nu_2\to-1/4 .
\]
Here \(j_2 f=O(h^2)\), and \((1+M+T)/(M\eta)=a\).

For the [original spatial block](five-rod-joint-identity.md) put \(H_1=2d+e+3x\), and let \(\xi=j_1 U\) in that note's notation. Its first column is \((Z-y)(1+W/y,\alpha/y)^T\) and its second column is \((H_1-\alpha-\xi/y,\,y+\beta-\tau\xi/y)^T\). The outer spatial skew pairs \(\nu\) with the second column at Z to zero, hence
\[
 \xi/Z=[\nu_1(H_1-\alpha)+\nu_2(Z+\beta)]/(\nu_1+\tau\nu_2).
\]
Since \(H_1=O(h)\), this gives \(\xi/(hs)\to-(1+M+T)/(4\eta)=-Ma/4\).

The lower D gauge pairs the row \(D M(h)\) of this block with \(\sigma=(R+(x/d)D)(I-c_E E/S)\), where \(D=(2,1),E=(1,1),R=(1,0),c_E=(-t,e+t)^T\). It must vanish. The first component of \(R+(x/d)D\) is \(X/d\), its second tends to \(-1/2\), and its pairing with \(c_E/e\) tends to \(-3/4\). Consequently \(\sigma_1/s\to7a/8,\sigma_2\to-1/2\). The first component of \(D M(h)\) tends to \(2M\), and its second component divided by \(s\) tends to \(-2\lim\xi/(hs)\). Dividing the gauge by \(s\) gives the strictly positive limit \(2M(7a/8)-Ma/4=3Ma/2\). This excludes the second case.

At winding zero an actual inner-balanced family has \(g/\sqrt h\to\sqrt3\). Its outer Gram estimate agrees with winding two, but the infinity coefficient and the lower D projection depend on the signed winding. The signed static winding-two point has positive rod lengths. [Winding-zero control](five-rod-zero-sharp-rate.md) · [Winding-two Lean matrix witness](../lean/VacuumBlackHoles/FiveRodCornerControls.lean)

[Exact transfer and contraction checks](https://github.com/JamesBrofos/5d-vacuum-black-holes/blob/research-record/scripts/five_rod_two_extremal_rate.py). The rational winding-two control is a signed positive-length datum. The asserted divergence applies to every sequence satisfying the specified extremal hypotheses.
