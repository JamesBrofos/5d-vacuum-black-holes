# Strict exterior bounds and spherical horizons with finite axes

For the signed single-horizon rod system, suppose the two exterior axes are the primitive coordinate axes, each finite rod and the horizon have positive length, spectral symmetry and the endpoint signs hold, and all ordinary corners are admissible. With any finite axis, **full ordinary balance forces horizon index zero**. Thus a spherical horizon (index one) cannot be accompanied by even one finite axis in a completely balanced diagram. Both spins and their signs are unrestricted. The assertion concerns simultaneous balance at all ordinary corners.

## The omitted angular column

Order the axes physically as \(A_1,\ldots,A_N\), including both exteriors. Place the horizon between \(A_d,A_{d+1}\) and put \(v_i=(m_i,n_i)\), with \(v_1=(0,1)\) and \(v_N=(1,0)\). Write \(U_i=-2r_{A_i}^+,\ L_i=2r_{A_i}^-\) and \(H_-= -2r_H^-,\ H_+=2r_H^+\) at the corresponding finite ends. Let \(\rho_L,\rho_R\) be the products of \(U_i/L_{i+1}\) over ordinary corners on either side, read from left to right. Put \(p=|\det(v_d,v_{d+1})|\). Under full balance the two products equal one. The preceding estimates use
\[
 T_L=U_dH_+\rho_L,\qquad T_R=L_{d+1}H_-/\rho_R,\qquad
 p^2\le U_dH_- L_{d+1}H_+=T_LT_R\rho_R/\rho_L.
\]
The full exterior Gram determinant gives \(T_L=T_R\). [Exterior identity](https://github.com/JamesBrofos/5d-vacuum-black-holes/blob/research-record/notes/general-exterior-equality.md) · [Horizon estimate](general-horizon-form.md)

Take the left rows \(S=(t_L,A_1,\ldots,A_d)\) of the [native residue moment (3)](general-index-form.md). In its upper decomposition retain \(B=[e_L,\sqrt{U_1}a_1,\ldots,\sqrt{U_d}a_d]|_S\). Its upper triangular pivots are \(1,\sqrt{U_1},\ldots,\sqrt{U_d}\), so \(G_0=BB^T\) is positive definite. The omitted terms include \(w w^T\) with \(w=(0,m_1,\ldots,m_d)^T\). All other omitted squares are positive semidefinite. In the lower decomposition the exact principal determinant is \(\prod_{2\le i\le d}L_i/H_+\). Hence
\[
 \frac{1}{T_L}=\frac{\det\mathcal G_{SS}}{\det G_0}
 \ \ge\ \frac{\det(G_0+w w^T)}{\det G_0}
 =1+w^TG_0^{-1}w.
\]
Indeed each further square increases the determinant by a factor \(1+z^TG^{-1}z\ge1\) for the current positive definite matrix \(G\). A finite left axis implies \(d\ge2\), and admissibility at \(A_1|A_2\) gives \(|m_2|=1\). Then \(w\ne0\), whence \(T_L<1\). On the right use rows \((t_R,A_N,\ldots,A_{d+1})\), the lower columns and the omitted angular column \(w'=(0,n_N,\ldots,n_{d+1})^T\). A finite right axis gives \(|n_{N-1}|=1\), so \(T_R<1\). Each proof uses only admissibility at the exterior junction of the side that contains a finite rod. [Principal factorizations and native columns](general-index-form.md)

Consequently any diagram with a finite axis satisfies
\[
                 p^2 < \rho_R/\rho_L.
\]
At full balance the right side equals one, so integrality gives \(p=0\). In particular this excludes full balance for the five-rod sphere at every positive horizon length, including along any approach to degeneracy at positive lengths. The estimate is strict pointwise and supplies no uniform separation from balance over varying rod lengths or spins. For the three-rod rotating Myers–Perry control the two restricted angular columns vanish and \(p=T_L=T_R=1\). The balanced four-rod ring has \(p=0\), \(T_L=T_R=1/4\), and \(\rho_R/\rho_L=1\), as required. [Exact controls](https://github.com/JamesBrofos/5d-vacuum-black-holes/blob/research-record/notes/general-exterior-equality.md)

The [exact native-matrix replay](https://github.com/JamesBrofos/5d-vacuum-black-holes/blob/research-record/scripts/bubble_rigidity.py) also tests the omitted-column correction on the same-side five-rod examples. At the static winding-zero control, the common exterior term is \(24/35\) and the right correction is \(11/24\). At the rotating winding-one control these numbers are \(1325/2156\) and \(831/1325\). For a seven-rod control with two axes on each side both corrections are positive, \(1449/24046\) and \(18400/47047\). At the balanced four-rod ring the right correction equals three, whereas both corrections vanish on the two-spin Myers–Perry control.

Lean proves the strict product inequality from the original signed datum and a nonzero transverse angular column. For the published geometric inputs it derives that column from the ordinary exterior junction and obtains index zero for any diagram with a finite axis. A section homeomorphic to the standard three-sphere gives an order-one lens presentation and hence must have empty finite-axis lists on both sides. [Native strict estimate](../lean/VacuumBlackHoles/BubbleExteriorRigidity.lean) · [Physical diagram and sphere statement](../lean/VacuumBlackHoles/BubbleRodDiagram.lean)
