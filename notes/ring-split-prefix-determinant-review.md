# Independent review of the cumulative corner time bound

**Reviewed hand proof with exact and interval controls.** The arbitrary-list prefix bound, its position-weighted sum, the measured three-row inequality and the strict \(P>29/10\) consequence hold under their stated hypotheses. The determinant argument uses balance and the unit lattice determinant only to identify the product of incident magnitudes with the physical pressure. The scalar floor uses the previously established small-jump sector and \(\beta^2,\tau^2<1\). [Submitted argument](ring-split-prefix-determinant.md) · [Independent checker](../scripts/ring_split_prefix_determinant_review.py)

## Arbitrary angular rows and the weighted sum

With the notation of the submitted argument, put \(T=(n,l_0,\ldots,l_{i-1})\). The zeroth angular moment paired with the right exterior is \(m\). At a pole separating the two rows the mixed residue vanishes, and the right exterior has no upper axial pole. On the retained rows the only contributions therefore come from lower ordinary squares strictly before the cut. Thus \(m=T(0,c_0,\ldots,c_{i-1})^T\). Applying the determinant lemma to \(T^{-1}DT^{-T}\) gives \(\det D=(1-K_i)\prod_{j<i}L_j\). This also covers \(i=0\), when \(n=(1)\) and \(m=(0)\). [LT (106), (119) and native mixed moments](general-index-form.md)

Eliminating the single positive upper horizon pole by the exterior time moment gives the following scalar form for each column vector \(w\) of row coefficients:
\[
 w^TDw=\min_{t\in\mathbb R}\left(t^2+\sum_x(w^Tb_x-tu_x)^2\right).
\]
The upper axial square at \(d\) is included. The time amplitude vanishes at each opposite ordinary node, so its angular square stays in the sum. Discard every square except at the selected nodes \(0,\dots,i\), then minimize. With \(B\) the square matrix of selected columns and \(u=(u_0,\ldots,u_i)^T\), the result is \(D\succeq B(I+uu^T)^{-1}B^T\). The right-hand side is positive definite by the native upper pivots. Its determinant is \(\prod_{j\le i}U_j/(1+A_i)\), proving the off-balance statement and \(K_i<1\). At local balance the earlier factors cancel. At a smooth corner \(U_i=L_i=p_i\), giving (1). In the reflected spin moment the \(c_j\) occupy distinct coordinates with zero time amplitude, so deleting them from the unit angular norm gives the stated factor \(1-K_i\). [Finite-axis and exterior spin moments](ring-finite-axis-spin.md)

For each ordinary atom \(a_j\), the coefficient in \(\sum_{i=0}^{k-1}(x_{i+1}-x_i)A_i\) is \(Y-x_j\), since \(x_k=Y\). This omits precisely the horizon mass \(X=(Y-d)a_d\) from \(E_L\). The pressure gives \(p_0>1\) and strict growth of \(p_i\) toward the horizon. Monotonicity of \(K_i\) and \(1-K_i>0\) then give strict growth of \(F_i\), even at a silent pole. Substituting \(F_i\) for \(A_i\) and telescoping gives (3). [Pressure formula](general-corner-products.md)

## The measured time and spin columns

Write \(g=P(c-z)-c\). In the three native angular rows the two lower columns, after removing their positive magnitudes, are \((0,1,c-z)\) and \((0,0,1)\). The leading block of \(D\) is \(\operatorname{diag}(1,P-1)\), its next column starts with \((1,g)\), and its last diagonal is \(1+P(c-z)^2+r-c^2\). Its Schur complement is exactly \(\Delta=r-Pz^2/(P-1)\). A choice with just two finite axes still gives three triangular upper pivots because the axis meeting \(d\) has a signed upper axial square. Hence \(P>1,\ \Delta>0\) throughout the stated off-balance case.

Let \(C\) be the matrix of centered angular columns with \(CC^T=D\), and \(W\) the two normalized ordinary time selectors together with the mass-weighted spin test. The three images \(CW\) are \((1,0,0)\), \((-z,1,0)\), and \((j_2,j_1,cj_1+j_2)\). On subtracting the leading angular block from these images their last components are \(-1,\ z-g/(P-1),\ [c-g/(P-1)]j_1\). Since \(g/(P-1)=\gamma\), eliminating the last coordinate in \(D^{-1}\) gives exactly the rank-one subtraction in (4). The full residual equals the ordinary Euclidean Gram of \((I-C^TD^{-1}C)W\); this proves semidefiniteness also at a zero projected spin or a singular residual. From entry \(11\), balance at zero and \(\beta^2<1\) give \(1/\Delta\le \beta^2+1/P-1<1/P\). This verifies the strict separation.

## Rational check at \(29/10\)

For each \(\sigma=\pm1\), independently form \(D\) from its two lower squares with \(c=\sigma,\ z=\sigma t,\ P=1/x,\ r=1/y\). Let \(V\) contain the first two measured angular images and \(G=V^TD^{-1}V-\operatorname{diag}(x,y)\). The off-diagonal of \(G\) changes sign with \(\sigma\), and its diagonals and determinant are unchanged. Its first diagonal is positive. A feasible pair \((\beta,\tau)\) would have \(G\preceq(\beta,\tau)^T(\beta,\tau)\), giving \(G_{11}<1,\ G_{22}<1,\ \det G\le0\). The determinant sign follows because a matrix with positive leading entry and positive determinant would be positive definite on the time vector's orthogonal line.

Put \(v=1-x\), \(b=v-yt^2\). In the physical domain \(b>0\) by \(\Delta>0\). The three polynomial tests used in the checker are \(b(1-G_{11}),\ vb(1-G_{22}),\ -b\det G\); symbolic inversion and cancellation recover the same polynomials for both choices of \(\sigma\). Substitute
\[
       x=(20+9X)/58,\qquad y=xT,\qquad t=(1+Z)/2,
       \qquad 0\le X,T,Z\le1 .
\]
This contains \(2<P\le29/10,\ 0<y<x,\ 1/2<t<1\). Expressing each polynomial in the Bernstein basis, then bisecting cyclically in \(X,T,Z\), gives 96 terminal boxes with maximum depth 21. Every terminal box has a strictly negative upper Bernstein coefficient bound for at least one of the three tests. Their dyadic volumes sum to one. Thus the closed cube is excluded, including \(P=29/10\). At \(P=4,\ r=51/10,\ t=73/100,\ \beta=-99/100,\ \tau=\sigma\,9/10\), the two-selector residual is positive definite for either turn. This control concerns the local matrix test.

## Native controls

Interpolation of the physical pairings at regular spectral points of LT (106) and (119) reconstructs all ordinary pole amplitudes without evaluating the endpoint factors. On the rotating three-plus-one, three-plus-two and four-plus-one controls, the native Gram, the determinant at every cut and the positional identity pass in both exterior orientations. Reflecting the first angular coordinate realizes both signs of the jump. The four-plus-one control has four strictly positive off-balance prefix slacks, and its three-selector residual determinant lies between \(8.43269\,10^{-7}\) and \(8.43271\,10^{-7}\) on both angular sign choices. For the zero-projection seven-rod control the determinant interval contains zero; the Gram representation supplies its semidefinite sign. [Regular-point interpolation](../scripts/ring_seven_projection_gap_review.py) · [Eight-rod control](../scripts/ring_split_first_mixed_cost_review.py)

In the two balanced four-rod controls the single populated-side pivot is exactly \(4/3\) and \(9/5\), respectively. Both (1) and (3) are equalities. At the exterior populated corner of the balanced \(22/91\) real-frame control all ordinary time masses vanish, while the pressure is \(49/4\). The actual squared lattice determinant is \((22/91)^2\), yielding physical pivot \(11/13\); replacing it by the smooth value \(7/2\) would violate (1). [Native controls](../scripts/ring_split_prefix_determinant_review.py) · [Nonprimitive witness](../lean/BlackLens/RingRealFrameWitness.lean)
