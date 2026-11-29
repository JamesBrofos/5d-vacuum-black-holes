# Squared polar Weyl coordinates from a smooth future horizon

**Hand proof.** Let a regular five-dimensional stationary vacuum exterior meet a smooth nondegenerate Killing horizon with commuting biaxial action. At a pole where one primitive rotation vanishes, the Gram matrix in the basis of the surviving rotation, vanishing rotation and horizon generator has the form
\[
  g=K(a,b)\operatorname{diag}(1,a,b),\qquad
  a,b=\sqrt{\rho^2+(z-c)^2}\mathbin{\pm}(z-c).
\]
The assignment of the two signs depends on which rod is above the pole. The coefficient matrix and its inverse are smooth up to both faces in these squared radii. Only a smooth future horizon is needed. This avoids a separate assumption of analyticity across the past or bifurcation horizon. At an open horizon point the corresponding coefficients are smooth functions of \((\rho^2,z)\). These properties give the bounded first derivatives used in the real transport estimates. [LT (32)–(41), pp. 12–14](https://arxiv.org/pdf/2008.12761v2#page=12) · [Rácz–Wald, (12)–(16)](https://arxiv.org/pdf/gr-qc/9507055)

## Projecting off the angular directions first

**Hand proof.** Choose stationary Gaussian null coordinates with horizon generator \(\xi=\partial_v\), affine transverse coordinate \(r\) positive on the exterior, and a local torus-invariant section of the horizon. To construct such a section at the pole, take a transversal to the two independent commuting fields \(\xi,W\) within the horizon, where \(W\) is the surviving rotation. Average its defining functions over the stabilizing circle, which fixes these two tangent vectors at the chosen point. Their derivatives still have full rank on their span. Flow the resulting transversal along \(W\). The transverse null normal normalized by its pairing with \(\xi\), and its affinely parametrized geodesics, are equivariant. Thus angular fields act on the section coordinates alone. The metric has the form
\[
 2\,dv\,dr+rF\,dv^2+2r h_A\,dv\,dx^A+\gamma_{AB}dx^A dx^B,
 \qquad F(0,x)=-2\kappa<0.
\]
Positive surface gravity uses the future outer horizon and this choice of transverse orientation.

Use a signed meridian radius \(p\) across the vanishing circle in the section, obtained by exponentiating a normal line to the surviving orbit in its invariant Riemannian metric. Transport it along \(r\). The infinitesimal rotation \(X=p X_0\) on this meridian, where \(X_0\) is smooth and nonzero at zero. This follows directly in the rotation-normal Cartesian coordinates. The Gram of \(W,X_0\) stays positive definite locally. Orthogonally remove these two directions from the pullback to \((v,r,p)\). The result is
\[
 2\,dv\,dr+r\bar F\,dv^2+2r\bar h\,dv\,dp+\bar\gamma\,dp^2 .
\]
Indeed their pairings with \(\partial_r\) vanish, their pairings with \(\xi\) are \(O(r)\), and the inverse of their Gram is smooth. Hence \(\bar F=F+O(r)\) and \(\bar\gamma(0,0)>0\). The rotation by \(\pi\) sends \(p\) to \(-p\). Therefore \(\bar F,\bar\gamma\) are even and \(\bar h\) is odd in \(p\), with smooth coefficients throughout.

For \(r>0\) now remove \(\partial_v\), whose norm in this three-metric is \(r\bar F<0\). Setting \(r=s^2\) gives the exact orbit metric
\[
 q=-\frac{4}{\bar F}\,ds^2-\frac{4s\bar h}{\bar F}\,ds\,dp+
       \left(\bar\gamma-\frac{s^2\bar h^2}{\bar F}\right)dp^2.
\]
It extends smoothly and positively across both signed axes. Reflections in each of \(s,p\) preserve it. The full Killing Gram in the basis \((W,X,\xi)\) has determinant \(p^2r\bar F\det G_{W,X_0}\). Its scalar entries are even in \(p\) and smooth in \(r\). Those in the \(X\) column vanish at \(p=0\) and therefore contain \(p^2\). Those in the \(\xi\) column vanish at \(r=0\) and contain \(r\); the cross entry contains both factors. The signed area radius is consequently \(\rho=ps h(p^2,s^2)\), with smooth \(h>0\), up to the constant absolute determinant of the chosen Killing basis.

## Converting to canonical squared radii

**Hand proof.** Orthogonal transitivity on the vacuum principal region follows because the scalar twists of the three Killing fields are constant and vanish on the adjacent rotation axis, as in HY (55)–(60). The reduced vacuum equation makes \(\rho\) harmonic for \(q\) in the physical quadrant. Reflection symmetry and continuity give the harmonic equation everywhere on the doubled disk. Integrate \(\pm *_q d\rho\) there to obtain \(z\) with \(z(0)=c\). In oriented smooth isothermal coordinates, \(z-c+i\rho\) is holomorphic with a zero of order exactly two, since the first nonzero term in \(\rho\) is a nonzero multiple of \(ps\). A holomorphic square root of \(2(z-c+i\rho)\) is a smooth conformal coordinate \(p'+is'\), with the physical quadrant chosen in the positive quadrant. The two reflections act as conjugation and negative conjugation. Thus the change of signed radii is smooth, equivariant, and invertible. In particular the corresponding defining functions differ by smooth even nonvanishing factors, allowing interchange of labels. Every smooth even function of a signed radius is smooth in its square up to the boundary. This holds with the other variable as a parameter: iterating the even Taylor expansion with integral remainder gives all one-sided derivatives; apply it in each variable. Thus the stated column factors hold with \(a=(p')^2,b=(s')^2\). The identity \(\det g=-d^2ab\) in the physical quadrant for a nonzero basis constant \(d\) gives \(\det K=-d^2\) on both faces. This establishes invertibility through the corner. At an open horizon point project off both nonvanishing angular fields in exactly the same way. Take \(p\) along the horizon quotient without imposing a reflection in that variable. Now \(\rho=s h(s^2,p)\) has nonzero normal derivative, so \((\rho,z)\) are regular coordinates on the double and the even coefficients are smooth in \((\rho^2,z)\). [HY (55)–(60), pp. 24–25](https://arxiv.org/pdf/0812.3036v2#page=24) · [Related signed-meridian argument for an ordinary rotation corner](weyl-corner-regularity.md)

**Exact controls.** In ingoing Tangherlini coordinates with areal radius \(R=R_0+r\), the axial Gram is \(R^2\operatorname{diag}(\cos^2 p,\sin^2 p)\) and \(g_{vv}=-[1-(R_0/R)^2]\). Thus \(\bar F=-(R+R_0)/R^2\), \(\bar h=0\), and \(q=4R^2 ds^2/(R+R_0)+R^2dp^2\). The signed \(\rho=sR\sqrt{R+R_0}\sin p\cos p\) has the claimed order at the pole. The reflected polar angle gives the other endpoint. For an extremal null boundary with projected norm \(-c r^2\) to leading order, \(c>0\), the same substitution instead gives \(q_{ss}\sim 4/(c s^2)\); the projected square-radius argument requires a simple horizon zero. The vacuum rotating example below realizes this failure. [Tangherlini limit of Harmark (5.11)–(5.16)](https://arxiv.org/pdf/hep-th/0408141v2#page=23)

**Exact rotating control.** In Myers–Perry put u=R² and let u₊>u₋ be the roots of (u+a₁²)(u+a₂²)−μu. At the angular pole p=0 with c=(u₊−u₋)/4 the squared Weyl radii are precisely (u−u₊)cos²p and (u−u₋)sin²p. Their product is ρ² and their half-difference is z−c in Harmark’s orientation. At that horizon pole the stationary norm is a₂²/u₊, strictly positive when the surviving rotation is nonzero. The reduction above first removes the angular directions and remains valid even there. The exact orbit metric has radial coefficient Σ/[4(u−u₊)(u−u₋)] in u. Setting u=u₊+s² gives q_ss=Σ/(u₊−u₋+s²), which diverges as Σ_H/s² for a regular extremal two-spin Myers–Perry horizon u₊=u₋>0. [Harmark (5.11)–(5.15)](https://arxiv.org/pdf/hep-th/0408141v2#page=23)

The two independent junction reviews, including the two-pole and short-horizon controls, are recorded with the [junction factorization](weyl-corner-regularity.md#independent-adversarial-reviews). The [open-rod reviews](open-rod-regularity.md) also give the tangent signature inside an ergoregion.
