# A horizon bound for a terminal zero-slope axis

**Exact algebra, independently reviewed.** Consider \(L,H,A_1,\ldots,A_k,R\), with at least two positive-length finite axes on the same side, terminal vector \(v_{A_k}=(0,1)\), and unimodular axis corners. Assume spectral symmetry, the endpoint gauges and the strict endpoint signs of the 2020 matrix solution. If the two outermost corners are balanced, put \(h=\lambda_H,\ s=\sum_{i<k}\lambda_{A_i},\ e=\lambda_{A_k},\ S=s+e,\ \gamma=j_2f_0^L\). Then
\[
 (h+s)\sqrt{1+1/s+\gamma/[s(h+s)]}<\tfrac12,\qquad
 \sqrt h+\sqrt{h+\gamma}<\tfrac12 .
\]
In particular \(h<1/16,\ \gamma<1/4-\sqrt h,\ s<(\sqrt2-1)/2\). These conclusions apply to the six-rod lens chain with slopes \(2,1,0\) without restricting either spin. They exclude its static sector, where \(h=1\). The subregion below these thresholds remains open. [General corner products and the time moment](six-rod-corner-products.md) · [LT (2020), (106), (119), (143)–(147), (203)–(204)](https://arxiv.org/abs/2008.12761)

## Removing the next-to-last pole

Write \(Y=h+s,\ Z=h+S,\ r=2r_{A_k}^-,\ q=-2r_{A_k}^+,\ u=2r_R^-,\ a=-f_0^R,\ f=f_0^{A_k},\ v^2=1-a^2\). Let \(P(x)=1+1/x+\gamma/[x(h+x)]\). The first time skew gives \(\gamma\ge0\). In the time, right-axis, last-axis Gram frame, the coefficient of \(1/y\) at infinity is \((a,1,0)^{\otimes2}-\operatorname{diag}(1,0,1)\). The residue at \(Z\) is \(\operatorname{diag}(0,u,-q)\). At \(Y\), the lower residue is \(r(-f,-f_1^{A_k}/e,1)^{\otimes2}\), from the lower last-axis frame. The time moment at \(Z\) gives
\[
 v^2=Z(1-1/P(S))+\sum_{0<x<Z}\frac{x}{Z-x}(C_x)_{00}>
 \frac{Y}{e}r f^2 .
\]
The strict inequality uses \(P(S)>1\), and every term in the sum is nonnegative.

After subtracting the two displayed residues, the remaining matrix sums one negative and any number of positive semidefinite rank-one terms. On the time and last-axis rows its restriction has negative first diagonal entry \(-v^2-r f^2\). That restriction has at most one negative eigenvalue, since the positive terms are nonnegative on the kernel of the single negative linear form. Therefore its determinant is nonpositive. This is the point at which a proof based on counting only two earlier poles would cease to apply. Here the determinant is
\[
 v^2(r-q+1)-r(q-1)f^2\le0 .
\]
It forces \(q>1\). The time inequality then gives \(r-(q-1)<(q-1)e/Y\), and hence
\[
                         q>1+(Y/Z)r .
\]
The identity for the lower pole and the two-row determinant agree with their five-rod values. [Five-rod time and axis minor](five-rod-one-gram.md)

Under the two balances, \(q=u=\sqrt{P(S)}\) and \(r=\sqrt{P(s)}\). Write \(T(x)=(h+x)\sqrt{P(x)}\) and \(c=T(s)>0\). The strict residue inequality requires \(T(S)>h+S+c\). Squaring at general \(S>0\) gives
\[
 T(S)^2-(h+S+c)^2=(1-2c)S+2h(1-c)+\gamma-c^2+\frac{h(h+\gamma)}{S}.
\]
If \(c\ge1/2\), the right side decreases in \(S\). At \(S=s\) it is already strictly negative since \(T(s)=c\). Thus \(c<1/2\). Conversely, for fixed \(h,s,\gamma\) with \(c<1/2\), the displayed scalar expression is eventually positive as \(S\to\infty\). This characterizes precisely which projections the residue comparison alone excludes for every final length. Now
\[
 T(s)^2=(h+s)^2+s+2h+\gamma+h(h+\gamma)/s>
 2h+\gamma+2\sqrt{h(h+\gamma)} .
\]
This proves the stated bounds.

## The remaining spatial constraint at slopes \(1,0\)

Take the last three axial rows in the order \(D=A_{k-1}, E=A_k,R\), with respective vectors \((1,1),(0,1),(1,0)\). The rational kernel \(v(x)=(-(Y-x),Y-x+ez,Z-x)^T\), where \(z=f_1^{E}/e\), still annihilates the three-row Gram matrix pointwise. At the last two poles the rows and their residues coincide with the [five-rod three-axis computation](five-rod-one-axes.md). This is local to \(D,E,R\). On both balances the sum \(A\) of all earlier residues equals
\[
 \begin{pmatrix}r+u(1-z)^2&u(1-z)-1&1\\
 u(1-z)-1&u-1-r&rz\\1&rz&1-u-rz^2\end{pmatrix}.
\]
Its \(E,R\) diagonal entries are negative since \(r>u>1\). Inertia gives \(\det A\le0\) and \(\det A_{ER}\le0\), whence \(1-z^2\le(u-1)/r\).

For earlier poles \(x\in\{0,h,\ldots,X\}\), where \(X\) is the last pole strictly below \(Y\), put \(\beta_x=v'(x)^T C_x v'(x)\). The signs are \(\beta_0\le0,\ \beta_x\ge0\) for \(x>0\). Since \(C_xv(x)=0\) and \(v\) is affine, setting \(B=1-z^2,\ J=z(2-z)\) gives
\[
 \Phi(i,j):=v(i)^TAv(j)=\sum_{x<Y}(i-x)(j-x)\beta_x
 =(Y-i)(Y-j)rJ+[e^2-(Z-i)(Z-j)u]B .
\]
In particular \(\Phi(0,h)\ge0,\ \Phi(0,X)\le0,\ \Phi(h,X)\le0,\ \Phi(0,Y)\le0\). The last inequality reads \(e(e-Zu)B\le0\), so \(B\ge0\). If \(B=0\), every positive-pole \(\beta_x\) vanishes by the same identity since \(0<x<Y\). Then \(\Phi(0,0)=0=Y^2rJ\), impossible at \(z=\pm1\). Thus \(B>0\), and \(\Phi(0,h)\ge0\) forces \(J>0\), hence \(0<z<1\). Writing \(\theta=s/S,\ \mu=Y/Z,\ k_*=(u-1)/r\) gives
\[
 u\le (1-\theta)(1-\mu)+\theta\mu r\,J/B .
\]
Since \(0<\theta<\mu<k_*\), this forces \(J/B>1/k_*\). With only two earlier poles the vanished three-row determinant gives the opposite inequality. One more positive pole can give a strictly negative determinant, and the previous argument no longer yields that upper bound.

An exact scalar example checks this failure. Take \(h=1/1000,\gamma=0,\ s=1/99,\ S=1/8,\ X=Y-1/9999,\ z=99/100\). The products give \(r=10,u=3\), the time bound holds strictly and all four ordered contraction inequalities hold. Here \(\det A=-361235197/10000000\), \(\det A_{ER}=-1801/500\), and \(J/B=9999/199>1/k_*=5\). This is a point of the scalar relaxation only. The first corner's balance and its transported residue still provide additional constraints on a six-rod solution. [Exact identities and counterexample](https://github.com/JamesBrofos/5d-vacuum-black-holes/blob/research-record/scripts/six_rod_terminal_zero.py)

## Nonvacuity and the ring control

For slopes \(2,1,0\), set all four finite lengths including \(h\) equal to one and set all velocities, angular momenta and time jumps to zero. Write \(f,g,t\) for the three spatial jumps. The three lower finite spatial gauges give a lexicographic Gröbner basis of shape \(f-F(t),g-G(t),H(t)\), where \(\deg H=16\). Its unique real root in \((2378422/10^7,2378424/10^7)\) defines signed symmetric six-rod data. The checker reconstructs the polynomials from the original matrices, reduces all fifteen pole skew coefficients and all eight lower gauges to zero, and certifies the ten strict endpoint signs and all three positive corner gaps by rational Sturm counts. Thus the excluded static region contains on-shell signed examples. When the preceding finite axes are deleted, the argument loses the positive pole \(Y\). The standard four-rod winding-zero ring then gives \(q=u=4/3\), with an exactly balanced terminal corner. [Original-matrix checker and controls](https://github.com/JamesBrofos/5d-vacuum-black-holes/blob/research-record/scripts/six_rod_terminal_zero.py)
