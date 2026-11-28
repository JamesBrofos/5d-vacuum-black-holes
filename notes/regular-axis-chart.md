# A smooth polar chart at an ordinary axis corner

Lucietti and Tomlinson give the induced axis metric in equation (27) of [the general solution](https://arxiv.org/html/2008.12761). In their Weyl coordinate \(z\) its radial term is \(-c^2 dz^2/q\), where \(q\) is the determinant of the metric on the stationary generator and the surviving axial generator. Equation (28) sets \(c=1\) on a regular axis. The following local calculation supplies their squared-slope conditions (29)–(30) from the limiting metric components. It applies on either side of any ordinary corner.

Write \(z=z_c+s u^2\) on one incident rod, \(u>0\), with \(s=-1\) on the left and \(s=1\) on the right. Put \(t=u^2\). Take the positive \(X\)-ray in polar Cartesian coordinates \(X=u\cos\phi,\ Y=u\sin\phi\), with the surviving primitive circle of period \(2\pi\). On this ray the axial generator is \(u\partial_Y\) and the radial coordinate vector at fixed stationary coordinate and angle is \(\partial_X\). Write \(a(t),b(t),m(t),e(t)\) for \(g_{\tau\tau},g_{\tau Y},g_{YY},g_{XX}\) there. In a regular extension in these coordinates, rotation invariance at the center gives \(g_{\tau Y}=0\) and \(g_{YY}=g_{XX}\). Thus the four limits as \(t\downarrow0\) are \(a_0,0,e_0,e_0\). Both incident charts have the same \(a_0=g(\tau,\tau)\) at the common fixed point. The Lean argument starts with these component limits and the two metric formulas below. Existence of the chart for spacetime data remains a geometric input.

The determinant in the basis \((\tau,u\partial_Y)\) and the radial part of (27), after \(dz^2=4u^2du^2\), give
\[
 q(z_c+s t)=t\,[a(t)m(t)-b(t)^2],\qquad
 e(t)q(z_c+s t)=-4c^2 t .
\]
Dividing by positive \(t\) shows that the inward quotient \(q(z_c+s t)/t\) tends to \(d=a_0 e_0\). Taking the limit of its product with \(e(t)\) gives \(e_0 d=-4c^2\), hence \(d^2=-4c^2a_0\). The squared derivative in physical \(z\) is the same since \(s^2=1\). In the doubled coordinate \(y=2z\), the squared derivative is \(-c^2a_0\). For a regular corner the two sides therefore have the same squared derivative. The strict open-axis signs fix the opposite physical derivative signs.

For the index-zero black ring in Table 1 of the manuscript, the physical upper and lower residues at the ordinary corner are \(-2/3\) and \(2/3\). The inward slopes are both \(-3/2\). With \(c=1\) these give \(a_0=-9/16\), \(e_0=8/3\); their product is \(-3/2\) and \(e_0(-3/2)=-4\), as required. These constants check the normalizations in the local formulas.
