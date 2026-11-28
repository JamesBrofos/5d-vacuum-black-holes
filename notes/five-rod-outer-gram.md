# An outer-corner obstruction for unrestricted spins

**Exact algebra, independently reviewed.** In the order \(L,H,D,E,R\), put \(m=n-1,\ s=d+e,\ Y=h+d,\ Z=h+s,\ u=2r_R^-,\ q=-2r_E^+,\ a=-f_0^R=\omega _1-nf_0^D-mf_0^E\). On positive-length, signed, symmetric data with the finite lower gauges, put \(F=1-u(1-a^2)\). Then
\[
  1-a^2>0,\qquad (q-1)F\ \ge\ u m^2 .
\]
When \(m\ne0\), \(0<F<1\) and \(q\ge 1+um^2/F>1+um^2\). Thus the outer corner alone cannot balance for any integer \(n\ne1\), including both signs of lens winding and also winding zero with its extra finite rod present. The relative outer mismatch exceeds \((m^2-1)/(m^2+1)\) when \(|m|\ge1\). The statement uses the sign and residue convention of 2021 (19), (20), (36) and common-endpoint products of 2020 (106), (119), (143)–(147).

## Three rows of the right adapted matrix

Let \(K(y)=\widetilde F_R(y)\) in the right adapted frame \((t,\phi_2,\phi_1)\), \(y=2k,\ \delta=y-Z,\ c=f_1^R\). Consider \(G=WKW^T\), using
\[
 W=\begin{pmatrix}1&0&a\\0&0&1\\0&-1/\delta&m+c/\delta\end{pmatrix}.
\]
The three rows measure the right time row plus \(a\) times its axial row, the right axial row, and the E axial row, respectively. The third is the last adapted row of \(P_{ER}=X_E^{-1}X_R\). Its self-contraction is the adapted E diagonal, by symmetry. At all poles below \(Z\), \(W\) is regular and invertible.

At \(0,h,Y\), the residue matrices of \(G\) are rank-one real symmetric matrices of signs negative, positive, positive, respectively. The finite rod on the upper-index side has a zero lower potential pair. Its adapted residue has image in its last coordinate by the leading inverse transfer, and under symmetry it is \(2r_H^-,2r_D^-,2r_E^-\), respectively, times the square of that coordinate vector. To pass to the right rod use the remaining transitions, all regular and invertible at that pole. Their congruence and that by \(W\) preserve the sign. Write the three residues \(C_0,C_h,C_Y\).

At \(Z\) the residue of \(G\) is \(\operatorname{diag}(0,u,-q)\). Its second and third diagonals are the physical endpoint residues. The right residue has column \((-a,c,1)^T\), which the first row of \(W\) annihilates. In the E frame the same first row is the time row minus \(f_0^E\) times the axial row, by direct multiplication of the single transition. It annihilates the upper E residue column \((f_0^E,f_1^E,1)^T\). These two facts make every entry in the first row regular. For the remaining cross entry use the spatial block \(N=A_E(y)A_D(y)M(y)/(Z-y)\) of the [corner calculation](five-rod-joint-identity.md). In rows \(R=(1,0)\), \(E=(m,1)\), the cross entry is \(RNE^T/\delta=ENR^T/\delta\), by multiplying the two external row factors. The column \(NR^T=A_E(y)A_D(y)p(y)\) is regular at \(Z\), and \(EA_E(Z)=0\). Thus the cross entry is regular too.

At infinity the constant term of \(G\) is \(\operatorname{diag}(1,0,0)\), and its \(1/y\) coefficient is
\[
 \begin{pmatrix} a^2-1&a&am\\ a&1&m\\ am&m&m^2-1\end{pmatrix}.
\]
Indeed the exterior expansion gives \(K_{00}=1-1/y+O(y^{-2}),\,K_{02}=O(y^{-2}),\,K_{22}=1/y+O(y^{-2}),\,K_{01},K_{12}=O(y^{-1}),\,K_{11}=-y+O(1)\) in zero-based adapted indices. These coefficients follow by multiplying the three finite transfers at infinity together with the exterior gauge values. The sum of the first three residues is therefore
\[
 A=C_0+C_h+C_Y=(a,1,m)^T(a,1,m)+\operatorname{diag}(-1,-u,q-1).
\]
Since \(A\) is a sum of two positive rank-one terms and one negative rank-one term, its determinant is nonpositive and it has at most one negative direction. Equivalently its determinant is a negative multiple of the square of the determinant of the three residue columns. Expansion gives \(\det A=um^2-(q-1)F\). The leading two-by-two principal matrix has determinant \(-F\) and is strictly negative on \((1,-a)\). It cannot be negative definite, so \(F\ge0\). If \(m\ne0\), the determinant inequality forces \(F>0\).

## The right time potential

Write \(g(y)=G_{11}(y)\) with one-based indices. Since \(\det K=-1\) and \(\det W=1/\delta\), \(\det G=-1/\delta^2\). Taking the coefficient of \(1/\delta^2\) at \(Z\) with the residue above gives \(g(Z)=1/(u q)=1/P(s)\). The time-row partial fraction and its coefficient at infinity yield
\[
 1-a^2=Z[1-1/P(s)]+(h/s)(C_h)_{11}+(Y/e)(C_Y)_{11}.
\]
Both residue entries on the right are nonnegative. The first time skew and the left sign give \(j_2f_0^L\ge0\), hence \(P(s)\ge1+1/s>1\). Thus \(1-a^2>0\). As \(u>0\), this gives \(F<1\). [Left time skew](five-rod-time-pressure.md) · [Corner pressure](five-rod-joint-identity.md)

At \(n=2,\ h=d=e=1,\ f_1^D=-1/2\) with all other jumps and spin variables zero, the signed symmetric control has \(m=1,\ u=1/2,\ q=3,\ F=1/2\). At \(n=0,\ d=1/6,e=1/2,\ f_1^D=-1/12,\ f_1^E=1/6\) with zero time and spin data the separate signed interior control gives \(u=2/3,q=15/4,F=1/3\). The same winding-two static family exists at every \(n\ge2\). At \(n=1\) the condition \(m\ne0\) fails. The [signed two-spin outer-balanced branch](five-rod-two-spin-branches.md) has \(q=u\). At winding zero with E deleted the remaining corner of the four-rod ring balances. The two poles \(Y,Z\) coincide there. On five rods the winding-zero strict outer mismatch is consistent with its zero infimum at the extremal collapse.


The [exact checker](https://github.com/JamesBrofos/5d-vacuum-black-holes/blob/research-record/scripts/five_rod_outer_gram.py) verifies the adapted transition, the exterior mass and axis coefficients with signs, the determinant and time identities, and all three rank signs at both rational controls. On all 14,016 stored rows with \(n\ne1\) the strict outer bound holds at the printed coordinates. At \(n=-3\) six rounded-coordinate determinant estimates fall just below zero at a relative margin of \(10^{-10}\); the proof uses exact matrix symmetry, while the coordinates are numerical.
