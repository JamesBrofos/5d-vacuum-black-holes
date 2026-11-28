# An exact equality between the two exterior spin bounds

**Independently reviewed hand proof.** For arbitrary mass-normalized signed native data, any finite axis lists, any primitive axial directions and either spin, let \((A,B)\) be the horizon interval. Use the exterior time measures \(a_x,b_z\ge0\) and masses \(E_L=\sum_{x\le A}(B-x)a_x\), \(E_R=\sum_{z\ge B}(z-A)b_z\). Then
\[
\boxed{\ E_L^2+\sum_{x\le A}(B-x)^2a_x-j_2^2
 = E_R^2+\sum_{z\ge B}(z-A)^2 b_z-j_1^2\ \ge0 .\ }
\]
No corner needs to balance. The two sides measure the failure of equality in a normalized Cauchy–Schwarz spin bound.

Equivalently, write \(\mu_L=\sum_{x\le A}(A-x)(B-x)a_x\) and \(\mu_R=\sum_{z\ge B}(z-B)(z-A)b_z\). Then
\[
          j_1^2-j_2^2=E_R+\mu_R-E_L-\mu_L .
\]
Pass between the two expressions using \(E_L+E_R=1-h\) and \(h=B-A\). [Native mass identity](ring-time-budget.md)

## Third coefficient in the original transfer

Let \(Q=X_L^{-1}(\prod_i T_i)X_R\) be LT's normalized left-to-right transfer with \(y=2k\), and \(S=Q^{-1}\). The physical time slot is zero. The [native exterior time measures](general-corner-products.md) give
\[
 \begin{aligned}
 Q_{00}&=1+1/y+(B+E_L)y^{-2}
      +[B^2+\textstyle\sum_{x\le A}(B+x)(B-x)a_x]y^{-3}+O(y^{-4}),\\
 S_{00}&=1-1/y+(-A+E_R)y^{-2}
      +[-A^2+\textstyle\sum_{z\ge B}(z+A)(z-A)b_z]y^{-3}+O(y^{-4}).
 \end{aligned}
\]
Every finite axis transfer fixes the time column exactly. The horizon's first-order column is \((1,-j_1,-j_2)^T\), with opposite sign for the reverse product. The first column of either terminal exterior block before inversion is \(-e_0\). At the left, the second row of \(X_L^{-1}\) is \(-e_1^T+O(1/y)e_2^T\) and its third row is \(e_2^T/(y-x_0)\). At the right these two angular rows are interchanged, since its canonical angular generator is \(R\). Consequently
\[
 Q_{10}=-j_1/y+O(y^{-2}),\quad Q_{20}=j_2/y^2+O(y^{-3}),\quad
 S_{10}=-j_1/y^2+O(y^{-3}),\quad S_{20}=j_2/y+O(y^{-2}).
\]
These expansions also apply if either leading spin vanishes. [Native mixed moment](ring-exterior-mixed-native.md)

Spectral symmetry gives \(Q_{01}=-Q_{10}\), \(Q_{02}=Q_{20}\). Therefore \((QS)_{00}=1\) says the coefficient of \(y^{-3}\) in \(Q_{00}S_{00}\) is \(j_1^2-j_2^2\). Multiply the two displayed time series. The coefficient independent of the time measures is \((A+B)(h-1)\), which cancels \((A+B)(E_L+E_R)\). The remaining sums give \(E_R+\mu_R-E_L-\mu_L\).

For nonnegativity let \(u_x,c_x\) be the left exterior amplitudes and let \(k\) be the angular minimizer satisfying \(k^2+\sum(c_x-ku_x)^2=1\). In the [spin moment](general-exterior-spin.md), \(j_2=kE_L+\sum (B-x)u_x(c_x-ku_x)\), with zero time amplitude beyond the horizon. Cauchy–Schwarz gives the assertion; reflecting gives its right-hand counterpart.

## A necessary endpoint for completely shrinking split diagrams

Fix any split diagram, with smooth ordinary angular junctions and a positive number of finite axes on each side. Suppose all lengths shrink, \(Z=d+h+e\to0\), and the two exterior ordinary relative mismatches tend to zero. For any horizon index and any fixed rod counts,
\[
             |j_1|-E_R\to0,\qquad |j_2|-E_L\to0,\qquad |j_1|+|j_2|\to1.
\]
In fact only the two exterior relative mismatches need tend to zero. On any subsequence at least one of the two reaches \(Y=d+h,W=e+h\) occupies at least half of \(Z\); pass to a further subsequence choosing one side. If it is the left, the [exterior angular and shifted-time estimates](ring-split-collapse.md) give \(1-1/\ell\le\beta^2\le1+e/(Y\ell)\), with \(\ell\to\infty\) by the bare corner pressure and exterior near-balance. Thus \(\beta^2\to1\); the first angular pole forces \(|k|\to1\), and the signed spin moment gives \(|j_2|-E_L\to0\). The right side works identically. Both second time moments are bounded by \(Z\), since the sum of both masses is at most one. The exact equality just proved therefore transfers saturation to the other spin, including a possible zero mass limit. Apply the mass identity and the subsequence criterion. This is a statement about the normalized angular momenta; it asserts neither existence of the limiting spacetime nor convergence of horizon geometry.

The genuine four-rod singly spinning ring reaches the point \((|j_1|,|j_2|)=(1,0)\) as it collapses. For a zero-winding solitary axis on a split ring, the [independent no-collapse theorem](ring-split-solitary-parallel.md) excludes all the putative endpoints. The [exact checker](https://github.com/JamesBrofos/5d-vacuum-black-holes/blob/research-record/scripts/ring_exterior_third_moment.py) compares the native time measures and original transfer coefficients on signed rotating split data, alternating static lengths, Myers–Perry, and both spinning four-rod controls.
