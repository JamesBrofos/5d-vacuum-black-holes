# Analyticity of the divided Gram from a smooth polar corner

Hand proof with independent review of the elliptic argument. The review takes the smooth canonical polar divisibilities as input.

**Hand proof.** Suppose a smooth stationary biaxial vacuum Gram has the elementary polar divisibilities at a rotation–rotation or rotation–horizon junction. The divided entries are then real analytic in the canonical squared polar Weyl radii. The same conclusion holds in \((\rho^2,z)\) on an open rod with its regular smooth Gram form. The proof places a nonsingular matrix on an auxiliary open ball in four **Euclidean** dimensions and invokes interior elliptic regularity there. The signature of the Killing Gram is allowed to be indefinite. The future-horizon argument supplies the smooth divisibilities without assuming a spacetime extension past a bifurcation surface. [Smooth future-horizon chart](future-horizon-polar-chart.md) · [Geometric corner coordinates](weyl-corner-regularity.md) · [Metzner, reduced Yang equation (2.1), pp. 3–4](https://arxiv.org/pdf/1303.0850#page=3)

**Hand proof at a junction.** Write \(x,y\) for the squared canonical radii, \(\rho^2=xy,\,2(z-c)=x-y\). In a constant real adapted Killing basis the symmetric Gram has entries
\[
 G=\begin{pmatrix}
 A&xB&yF\\ xB&xC&xyE\\ yF&xyE&yH
 \end{pmatrix},\qquad \det G=-d^2xy,\quad d\ne0,
\]
with smooth one-sided coefficients. In the open quadrant its reduced vacuum equation is \(\partial_x(xG_xG^{-1})+\partial_y(yG_yG^{-1})=0\), by the chain rule from LT (4)–(5). Put \(x=|w|^2,y=|v|^2\) for complex coordinates \(w,v\) on a ball in \(\mathbb C^2\). At \(wv\ne0\) the equation becomes
\[
  \partial_{\bar w}(G_wG^{-1})+\partial_{\bar v}(G_vG^{-1})=0.
\]
In fact \(G_w=\bar w G_x\) and \(\partial_{\bar w}(\bar w G_xG^{-1})=\partial_x(xG_xG^{-1})\). The equation is invariant under multiplication on the left by a holomorphic invertible matrix and on the right by an antiholomorphic invertible matrix. For a product \(PGQ\), each right current is \(P_wP^{-1}+P(G_wG^{-1})P^{-1}\) or its \(v\)-counterpart. The bar derivatives kill all derivatives of the holomorphic factors and the second terms give a common conjugation of the field equation.

Take \(P=\operatorname{diag}(1,w^{-1},v^{-1})\), \(Q=P^*\). Their separate poles cancel in the entries of the resulting matrix,
\[
 J=PGQ=\begin{pmatrix}
 A&wB&vF\\ \bar wB&C&\bar wvE\\ \bar vF&w\bar vE&H
 \end{pmatrix},\qquad \det J=-d^2 .
\]
The display defines a smooth matrix on the whole ball, including the two complex hyperplanes. It is everywhere invertible. The transformed equation therefore holds across both hyperplanes by continuity. In four ordinary real coordinates it says
\[
  \Delta_4 J=4\left(J_wJ^{-1}J_{\bar w}+J_vJ^{-1}J_{\bar v}\right).
\]
For the real and imaginary parts of the entries the principal operator is the componentwise Euclidean Laplacian. The right side is an analytic function of the matrix and its first derivatives on the open set of invertible matrices. Equivalently use the polynomial adjugate and the known constant determinant. Thus the hypotheses of the interior analytic regularity theorem for nonlinear elliptic **systems** apply to this smooth solution at the origin. Every entry of J is real analytic. On the real signed meridian the diagonal entries are even in each real variable. The off-diagonal entries are their indicated odd/even multiples of those variables. Dividing their convergent real series by the required factors of w, v or wv and taking the remaining even powers gives convergent series in x,y for all six divided coefficients. This is a statement about the physical Killing Gram; it requires no extension of the physical spacetime metric to a vacuum Riemannian spacetime. [Morrey, Theorem 6.7.6, p. 271](https://www.math.sci.hokudai.ac.jp/~jimbo/morrey.pdf) · [Original interior regularity theorem, pp. 198–218](https://doi.org/10.2307/2372830) · [LT (4)–(5), p. 7](https://arxiv.org/pdf/2008.12761v2#page=7)

**Hand proof on an open rod.** Put \(x=|w|^2=\rho^2,\ z=\operatorname{Re}v\) and lift G independently of \(\operatorname{Im}v\). The second term of the same equation on the ball is \(\partial_z(G_zG^{-1})/4\). Together the two terms are just the vacuum equation in \((x,z)\). Use the gauges \(P=\operatorname{diag}(1,1,1/w),Q=P^*\). Since the last row and column of G have their ordinary open-rod factor x, the transformed matrix has upper block \(H(x,z)\), upper-right column \(wq(x,z)\), its conjugate transpose, and scalar lower entry \(d_0(x,z)\). Its determinant is nonzero and constant, and the same regularity theorem applies. Restricting the analytic matrix to real w yields analytic coefficients in x,z. The proof applies equally when the collapsing generator is the horizon field. It concerns the physical Gram; a fundamental spectral matrix can still have a term linear in ρ at a branch or corner.

**Exact controls.** In flat five-space at an ordinary angular corner the transformed matrix is constant diagonal. To test off-diagonal orders change the surviving generator by adding \(bV+fW\) in the flat local model with constant entries \(a,c,h\), \(ach=-d^2\). Then J equals \(L\operatorname{diag}(a,c,h)L^*\), where L has ones on its diagonal, first-row off-diagonal entries bw and fv, and all other entries zero. This nonconstant matrix satisfies the displayed elliptic equation by holomorphic gauge invariance, even if one diagonal entry is negative. Tangherlini and the rotating Myers–Perry pole give black-hole controls with a horizon generator. To test the vacuum premise, in the polar form take \(A=\exp f(x), C=\exp(-f(x)), H=-1\) and zero cross terms, with \(f(x)=\exp(-1/x)\) for positive x and zero at x=0. All smooth polar divisibilities and the determinant hold. Its vacuum equation would require \((xf')'=0\), which fails. Thus smooth polar data alone cannot establish the analytic upgrade. [Exact rotating polar coordinates](future-horizon-polar-chart.md)

## Independent check of the elliptic upgrade

A fresh reviewer challenged the use of an analytic bifurcate extension. The argument starts with the smooth polar factorizations in the canonical squared radii. For \(J=L G L^*\) and a holomorphic diagonal gauge \(L\), one has \(J_wJ^{-1}=L_wL^{-1}+L(G_wG^{-1})L^{-1}\). The antiholomorphic derivative therefore transports the right-current equation away from the coordinate axes. The displayed entries and constant nonzero determinant extend it across them. Morrey's interior theorem for systems now applies on an ordinary real ball and gives the claimed analyticity. This step requires joint smooth divisibility at a pole, which is established geometrically before applying the elliptic theorem. [Corner coordinates](weyl-corner-regularity.md) · [Morrey, Theorem 6.7.6](https://www.math.sci.hokudai.ac.jp/~jimbo/morrey.pdf)
