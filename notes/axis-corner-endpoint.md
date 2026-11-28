# Corner products from one endpoint skew

**Exact algebra, independently reviewed.** Let \(A,B\) be adjacent axes after the horizon in a one-sided chain, with positive finite lengths. In the mass normalization of (203)–(204), put \(Y=h+s\), where \(s\) is cumulative finite length, \(b=f_0^L\), and \(P(s)=1+1/s+j_2b/[s(h+s)]\). The product at this junction requires only one skew entry of the right incident adapted numerator at \(Y\). The same calculation gives its exact defect even off the moduli space. The argument applies to all primitive axial vectors and to all unimodular axis frames in the normalized exterior chart. [Corner product and frames](axis-corner-unimodular.md) · [Original matrices, (93), (106), (119)](https://arxiv.org/abs/2008.12761)

At every junction \(z\) let \(F_z=(y-z)X_{\rm left}^{-1}X_{\rm right}\) and \(B_z=(y-z)X_{\rm right}^{-1}X_{\rm left}\). Write \(U\) for the product of all \(B_z\) strictly before \(Y\), in decreasing endpoint order, and \(V\) for the product of the \(F_z\) strictly after \(Y\), in increasing order. All matrices below are evaluated directly at \(y=Y\), including the cleared matrices at \(Y\). Define
\[
 D=\prod_{z\ne Y}(Y-z),\quad
 W=-L_A^{-1}U C_0 V^T L_B^{-T},\quad
 T=L_A^{-1}F_Y L_B,\quad S=L_B^{-1}B_Y L_A.
\]
The full cleared adapted numerators on \(A,B\) are \(N_A=WT^T,\ N_B=SW\). The physical residues satisfy \(2r_A^+=(N_A)_{22}/D\), \(2r_B^-=(N_B)_{22}/D\), with zero-based indices.

Let the spatial block of \(L_A^{-1}L_B\) have determinant \(\epsilon=\pm1\) and lower-left entry \(\gamma\). The inverse block has lower-left entry \(\gamma'=-\gamma/\epsilon\). Thus \(\gamma^2=\det(v_A,v_B)^2\). Write the spatial block of \(W\) as \([A_0,B_0;C_0',D_0]\), and set \(x=f_1^{A,+},\ k=f_1^{B,-}\). At its own junction the cleared inverse core has only a last column. Direct multiplication gives
\[
 (N_A)_{22}=-\gamma(C_0'-kD_0),\qquad
 (N_B)_{22}=-\gamma'(B_0-xD_0),\qquad
 \Delta=(N_B)_{21}-(N_B)_{12}
 =-\gamma'(A_0-xC_0')-k(N_B)_{22}.
\]
In particular zero gauges at finite lower ends are unnecessary for this step. Expansion gives
\[
 -(N_A)_{22}(N_B)_{22}
 =\gamma\gamma'\det(W_{\rm spatial})+\gamma D_0\Delta .
\]

It remains to evaluate a spatial determinant, without imposing symmetry. Every cleared axial transition, in either direction, has zero spatial entries in its first column and spatial determinant \((y-z)^2\). This follows by multiplying the axial cores, whose spatial determinants both equal \(-(y-z)\), between unimodular axis frames. Left multiplication by such a transition multiplies the spatial determinant even when the other factor mixes time and space. The transposed transitions have the same property under right multiplication. The exterior normalization contributes \(\det(C_{0,\rm spatial})=-1\), and the two adapted frames together contribute \(\epsilon\).

The only remaining computation is the spatial determinant of the first two backward factors, at \(0,h\), before any axis–axis junction. Write \(X_H^+(y-h)\) and \(X_H^-(y)\) for the upper and lower horizon cores in the raw frame, with the displayed arguments denoting the corresponding endpoint differences. The collected horizon factor \(X_H^+(y-h)\,[y(X_H^-(y))^{-1}]\) is
\[
 yI+(-1,j_1,j_2)^T(1,\omega_1,\omega_2)
\]
by \(h=1-\omega_1j_1-\omega_2j_2\). After right multiplication by the left exterior core \(X_L^+(y)\), its spatial determinant is \(-y[y^2+(1-h)y+j_2 b]\), independent of \(f_1^L\). The remaining factor on the left is the cleared inverse lower core of the first finite axis. Its zero spatial time column and spatial determinant \(-(y-h)\) yield the product \(y(y-h)[y^2+(1-h)y+j_2b]\). Hence
\[
 \det(W_{\rm spatial})=-\epsilon D^2 P(s),\qquad
 (-2r_A^+)(2r_B^-)=\gamma^2P(s)+\frac{\gamma W_{22}\Delta}{D^2}.
\]
All the other poles occur only in \(D^2\). On symmetric data \(\Delta=0\). No limit, inverse at the distinguished pole, or division by a slope or by a skew entry occurs.

The exact checker expands the symbolic identities, verifies the original spectral matrices on the signed six-rod data and index-two frame, and recovers the balanced winding-zero ring. On an off-shell two-spin rational six-rod point it verifies the additional skew term and observes a nonzero defect. [Exact checks](https://github.com/JamesBrofos/5d-vacuum-black-holes/blob/research-record/scripts/axis_corner_endpoint.py)


The independent review checked the change-of-frame signs with nonzero lower spatial potentials and a vanishing corner determinant. At the signed winding-two control \(h=d=e=1, j_1=j_2=1/2,\omega_1=\omega_2=0,f^D=(-75/22,-9/16),f^E=(0,-1/16)\), the inner right spatial skew vanishes while a time skew is −479/704. The inner product equals \(P(1)=251/88\). At the outer junction the product differs from its zero-skew value by −170757/720896. A rotating four-rod solution with \(j_2 f_0^L=1/9\) gives 225/71. The [six-rod Lean witness](../lean/VacuumBlackHoles/SixRodWitness.lean) checks the real residues, gauges and full spectral symmetry. The [arbitrary outer-moment Lean theorem](../lean/VacuumBlackHoles/SameSideOuterMoment.lean) takes the signed pole decomposition and positive time factor as hypotheses. Their derivation for arbitrary raw chains is the written matrix argument.
