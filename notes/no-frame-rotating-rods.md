# Rotating rod matrices from the physical fields in the three-rod case

**Hand proof and exact computation, three-rod theorem.** Consider a five-dimensional ordinary asymptotically flat stationary biaxisymmetric vacuum exterior in the Hollands–Yazadjiev class, with one connected nondegenerate horizon and the ordered rods \(L,H,R\). In the asymptotic primitive basis let \(m_2\) vanish on \(L\) and \(m_1\) on \(R\). The two-node product \(C P_0P_D\) is symmetric. On each of the three open rods the native matrix in LT (119) equals the symmetric matrix formed directly from that rod's physical Gram block and Ernst or twist potentials. This includes independent simultaneous rotation in both planes. The proof uses the nonlinear uniqueness theorem, the explicit Myers–Perry metric, physical twist quadratures and finite matrix multiplication. The parameter in the matrix multiplication is an ordinary real argument. [Hollands–Yazadjiev, Theorem 5 and (78)–(83), pp. 29–32](https://arxiv.org/pdf/0812.3036v2#page=29) · [Lucietti–Tomlinson, (95)–(106) and (119)–(131), pp. 21–25](https://arxiv.org/pdf/2008.12761#page=21)

## Realizing all comparison data

Write \(\ell>0\) for the physical Weyl length and \(c_i=4J_i/\pi\), in units \(G_5=1\). The Myers–Perry parameters are \(\mu>0\) and the two dimensional spin parameters \(\tilde a_i=c_i/\mu\). Its horizon rod length obeys

\[
4\ell^2=
 \left(\mu-\frac{(c_1+c_2)^2}{\mu^2}\right)
 \left(\mu-\frac{(c_1-c_2)^2}{\mu^2}\right).
\]

On \(\mu>(|c_1|+|c_2|)^{2/3}\) both factors are positive and strictly increasing. Their product ranges from zero to infinity. This gives a unique subextremal comparator for every \((\ell,J_1,J_2)\), including zero spins. Its Weyl chart has exactly the same three intervals and attaching vectors as the given exterior. For a rotating horizon HY Theorem 5 identifies their exterior metrics with the Killing fields and Weyl chart aligned. For a nonrotating horizon or two zero angular momenta, the Figueras–Lucietti staticity theorem, p. 7 and Appendix A, gives staticity. Its nontoroidal-section assumption holds here by HY's horizon topology proposition and the two independent adjacent generators. Static vacuum uniqueness identifies the exterior as Tangherlini; its interval length fixes its scale. Conversely a regular static exterior has zero angular momenta. These alternatives cover all three-rod data, with mass determined by the exterior. [Staticity theorem](https://arxiv.org/pdf/0906.5565v4#page=7) · [Gibbons–Ida–Shiromizu, theorem p. 5](https://arxiv.org/pdf/gr-qc/0203004#page=5) · [HY Prop. 2](https://arxiv.org/pdf/0707.2775v2#page=10) The comparator calculation uses Harmark's angular momentum normalization in (5.18). LT also records this coverage of the three-rod data before introducing its spectral system. [Harmark, (5.11)–(5.20), pp. 21–23](https://arxiv.org/pdf/hep-th/0408141#page=23) · [Hollands–Yazadjiev, Theorem 5 and proof](https://arxiv.org/pdf/0812.3036v2#page=29) · [Lucietti–Tomlinson, §2.1, p. 10](https://arxiv.org/pdf/2008.12761#page=10)

Use the mass scale \(\mu=8M/(3\pi)\), with metric \(g/\mu\), stationary Killing field \(\sqrt{\mu}\,\partial_t\), and the same angular fields. All quantities below are in these units. Set \(a=\tilde a_1/\sqrt{\mu},\ b=\tilde a_2/\sqrt{\mu}\). Write \(s\) for the outer horizon value of the squared, rescaled Boyer–Lindquist radius. With \(A=s+a^2,\ B=s+b^2\), the horizon equation is \(AB=s\). The dimensionless angular velocities \(p=a/A,\ q=b/B\) give

\[
 A=\frac{1-q^2}{1-p^2q^2},\quad B=\frac{1-p^2}{1-p^2q^2},
 \quad D=A+B-1=1-pa-qb,\quad (a,b)=(pA,qB).
\]

Here \(D=2\ell/\mu>0\). Since \(p^2=(1-B)/A,\ q^2=(1-A)/B\), one has \(|p|,|q|<1\). Conversely, these inequalities give \(A,B,D>0\) and \(s=AB\) with a simple outer root. The doubled Weyl coordinate is \(y=2(z-z_-)/\mu\) in terms of the dimensional Weyl coordinate and lower endpoint \(z_-\). Its nodes are \(0,D\). The data in the Lean conventions are \((j_1,j_2,w_1,w_2)=(a,b,p,q)\) and both finite-axis lists are empty. [Harmark, (5.11)–(5.15) and (5.19)](https://arxiv.org/pdf/hep-th/0408141#page=23) · [Lean definitions of the frames and length](../lean/VacuumBlackHoles/SameSideMatrices.lean)

## Physical Gram blocks and twists

For a physical two-by-two block \(K\) and its twist column \(v\), define its completion in the adapted Killing basis by

\[
 {\cal E}(K,v)=-\begin{pmatrix}K&0\\0&0\end{pmatrix}
   -\frac{1}{\det K}\binom{v}{1}\binom{v}{1}^{T}.
 \tag{1}
\]

Its last entry is \(-1/\det K\). Taking the ratio of the first two entries of its last column to its last entry recovers \(v\). Taking its negative Schur complement recovers \(K\). These are algebraic identities for any invertible \(K\).

Write \(R\) for the squared, rescaled radial coordinate and \(t=y/D,\ u=1-t\). On the horizon \(t=\cos^2\theta\). On \(L\) one has \(R=s-y,\ \theta=\pi/2\), and on \(R_{\rm axis}\) one has \(R=s+y-D,\ \theta=0\). Put
\(\Sigma_L=B-y,\ \Sigma_R=A+y-D,\ \Sigma_H=Bu+At\).
Direct restriction of the Myers–Perry metric gives

\[
\begin{aligned}
 K_L&=\operatorname{diag}(-1,A-y)+\Sigma_L^{-1}(1,-a)^T(1,-a),\\
 K_R&=\operatorname{diag}(-1,B+y-D)+\Sigma_R^{-1}(1,-b)^T(1,-b),\\
 K_H&=\operatorname{diag}(Au,Bt)+\Sigma_H^{-1}(au,bt)^T(au,bt).
\end{aligned}
\]

The corresponding potentials in the LT endpoint gauges are

\[
 v_L=(b,-ab)^T/\Sigma_L,\qquad
 v_R=(-a,ab)^T/\Sigma_R,\qquad
 v_H=(a-spu^2/\Sigma_H,\ sqt^2/\Sigma_H)^T .
 \tag{2}
\]

To derive (2), the physical twist equations on any adapted rod give
\(dv_\alpha/dy=(\det K)\lim_{\rho\to0}g_{\alpha n}/\rho^2\), where \(n\) is its degenerating Killing direction and \(\rho\) the rescaled Weyl radius. This follows from (20), (32), (48) and (53) of LT. In the physical metric
\(\rho^2=(R-s)(R-s+D)\sin^2\theta\,\cos^2\theta\).
On the left axis the resulting derivatives are \((b,-ab)^T/\Sigma_L^2\), and on the right they are \((a,-ab)^T/\Sigma_R^2\). Both potentials vanish at their respective asymptotic ends. [Lucietti–Tomlinson, §§2.2–2.3, (20), (32), (47)–(53)](https://arxiv.org/pdf/2008.12761#page=11) · [Harmark, (5.11)–(5.13)](https://arxiv.org/pdf/hep-th/0408141#page=23)

On the horizon \(n=\xi=\partial_t+p m_1+q m_2\) in the normalized Killing basis. In the derivative with respect to \(R\) hold \(\theta\) fixed. One obtains
\(\partial_R(g_{1\xi},g_{2\xi})|_s=(u(p+a/\Sigma_H),t(q+b/\Sigma_H))\). The tangential derivative of \(g_{i\xi}(s,\theta)=0\) vanishes, so the same limit applies on approach at fixed Weyl \(z\). Since \(\det K_H=sut/\Sigma_H\), the derivatives with respect to \(t\) are
\(spu(\Sigma_H+A)/\Sigma_H^2\) and \(sqt(\Sigma_H+B)/\Sigma_H^2\). Integrating gives the last pair in (2) with value zero at \(t=0\) and value \((a,b)^T\) at \(t=1\). This also recovers the Komar twist jumps with both signs of the angular momenta allowed. On the exterior rods (2) gives \(v_L(0)=(q,-aq)^T\) and \(v_R(D)=(-p,bp)^T\). [Lucietti–Tomlinson, (13)–(14), (31), (52)–(53)](https://arxiv.org/pdf/2008.12761#page=8)

The three determinants simplify to

\[
 \det K_L=\frac{y(D-y)}{\Sigma_L},\qquad
 \det K_H=\frac{st(1-t)}{\Sigma_H},\qquad
 \det K_R=\frac{y(D-y)}{\Sigma_R}.
 \tag{3}
\]

Every denominator is positive on its physical rod and at its adjacent finite endpoint. Equation (3) gives the signs in the rod interiors and continuous vanishing at their finite endpoints.

## Ordered product and exact comparison

Let \(I\) be the identity, \(S\) exchange the last two coordinates, and put

\[
 L_H=\begin{pmatrix}-p&-q&1\\1&0&0\\0&1&0\end{pmatrix},
 \qquad C=\operatorname{diag}(-1,1,-1).
\]
For any adapted-basis matrix \(L\) set
\[
 X(L,v,d)=L\begin{pmatrix}-1&0&v_1\\0&-1&v_2\\0&0&d\end{pmatrix}L^{-1}.
\]
Use only the physical endpoint values just computed to form
\[
 P=X(I,v_L(0),y)^{-1}X(L_H,0,y),\qquad
 T=X(L_H,v_H(1),y-D)^{-1}X(S,v_R(D),y-D),
\]
where \(v_H(1)\) denotes the upper value in the \(t\)-coordinate. For \(y\ne0,D\) these are the two ordered transitions (106). The following identities hold as rational functions, with physical evaluation on the rod belonging to each row. [Lucietti–Tomlinson, (98)–(106), (119) and (202)](https://arxiv.org/pdf/2008.12761#page=22) · [Lean mixed rod product](../lean/VacuumBlackHoles/GeneralTransferMixed.lean)

\[
\begin{aligned}
 CPT&=(CPT)^T,\\
 -C(PT)^T&={\cal E}(K_L,v_L),\\
 L_H^{-1}[-P^{-1}CT^T]L_H^{-T}&={\cal E}(K_H,v_H),\\
 S^{-1}[-T^{-1}P^{-1}C]S^{-T}&={\cal E}(K_R,v_R).
 \tag{4}
\end{aligned}
\]

Here is a reproducible exact expansion of (4). It works in the rational function field over \(\mathbb Q\). Thus every zero is a polynomial identity after clearing denominators. The physical formulas (2) and determinants (3) justify all rod evaluations, including one-spin or zero-spin cases. The computation uses SymPy 1.14.

[Reproduce the three rod completions and the global symmetry check](../scripts/check_no_frame_myers_perry.py)

Together (1), (3), and (4) give all component, reciprocal, sign and endpoint statements of the three-rod instance of \(\mathrm{NecessaryMatrixForm}\), with the physical Gram matrix on all three rods. The independent choices here are the exterior ordering, the LT orientations, the lower horizon twist gauge and the positive mass units. [Lean statement of the complete open-rod and symmetry requirements](../lean/VacuumBlackHoles/PublishedGeometricInputs.lean)
