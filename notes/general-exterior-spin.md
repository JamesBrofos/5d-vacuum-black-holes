# An exterior balance requires the corresponding angular momentum

**Exact original-matrix argument, independently reviewed.** Use the [general single-horizon assumptions](general-conjecture.md). Let \(S_L,S_R\) be the sums of the finite axis lengths on the two sides, \(h=\lambda_H\), \(\ell=-2r_L^+\) and \(u=2r_R^-\). For arbitrary primitive rod lists and unrestricted angular momenta, the exterior time and axial moments imply
\[
       \ell\le 1+\frac{j_2^2}{(h+S_L)^2},\qquad
       u\le 1+\frac{j_1^2}{(h+S_R)^2}.                              \tag{1}
\]
In particular \(j_2=0\) rules out balance of the first corner when \(S_L>0\), and \(j_1=0\) rules out balance of the last corner when \(S_R>0\). A balanced chain with finite axes on both sides requires both momenta to be nonzero. If both momenta vanish, full balance therefore forces both finite-axis lists to be empty. Under full balance in the singly spinning case \(j_2=0\), every finite axis must lie to the right of the horizon and the terminal finite rod, if present, must be parallel to \(L\), by the same-side outer obstruction. [Known same-side obstruction](axis-corner-unimodular.md)

## The first two exterior moments

Use \(y=2k\) and choose any origin. Let \(x_0\) be the first junction and \(H=(A,B)\). The left adapted matrix restricted to the time and the vanishing L generator has constant term \(\operatorname{diag}(1,0)\) and coefficient \(\operatorname{diag}(1,-1)\) at \(1/y\). Its mixed coefficient at order \(1/y^2\) is \(j_2\). To see the last coefficient, use spectral symmetry to read its first column from \(-QC_0\). Every finite axis to the right of H fixes the canonical time column. The horizon transfer is \(I+(1,-j_1,-j_2)^T(1,\omega_1,\omega_2)/(y-B)\). Through the remaining left factors the mixed first-column entry is
\[
 -\frac{(0,0,1)\big[\prod_{i\in\mathrm{left}}T_i(y)\big](1,-j_1,-j_2)^T}
 {(y-x_0)(y-B)} .
\]
Every collected finite-axis transfer \(T_i(y)=I+O(1/y)\), including in an arbitrary unimodular frame. This also shows that the first column has no pole to the right of \(B\). The diagonal mass and axial coefficients are (203), (212), (214) of the 2020 paper, or follow by expanding the original normalized products. [General rod solution](https://arxiv.org/abs/2008.12761)

At every pole \(x_i\ne B\) the two-row residue is a negative semidefinite square \(-(a_i,c_i)^T(a_i,c_i)\), transporting the upper axis residue through regular earlier transfers. At \(B\) it is one positive square \((a_H,c_H)^T(a_H,c_H)\), transporting the upper horizon residue. Choose \((a_0,c_0)=\sqrt\ell(f_0^L,1)\). The preceding first-column formula gives \(a_i=0\) to the right of B. Summing residues in the three entries and the first spatial moment of the mixed entry gives
\[
 a_H^2=1+\sum_i a_i^2,\quad a_Hc_H=\sum_i a_i c_i,\quad
 1=\sum_i c_i^2-c_H^2,\quad
 j_2=\sum_i (B-x_i)a_i c_i.                                         \tag{2}
\]
The sums exclude the upper horizon pole. Write \(D=B-x_0=h+S_L>0\). For \(i\ne0\) put \(w_i=(x_i-x_0)/D\) when \(x_i<B\), and zero otherwise. Then \(0\le w_i\le1\), and (2) gives
\[
 \sum_i a_i c_i= j_2/D+\sum_{i\ne0}w_i a_i c_i .
\]
Cauchy–Schwarz bounds its square by \((1+\sum_{i\ne0}w_i^2a_i^2)[(j_2/D)^2+\sum_{i\ne0}c_i^2]\). Divide by \(a_H^2\) and apply (2) to obtain the first inequality of (1). Reflection, with the two angular generators interchanged and the sign of the rod coordinate reversed, gives the second.

## The strict obstruction

When \(S_L>0\) the first junction is an axis corner. Its two positive doubled magnitudes have product at least \(1+1/S_L\). Indeed, by the cofactor of the right exterior time entry the product is the unit corner determinant squared times the reflected time diagonal at \(x_0\). The reflected time residue expansion reads \(1+1/S_L\) plus a sum of nonnegative time weights at the lower endpoints of the right-hand axes with positive length weights. From the right edge the same argument gives the lower bound \(1+1/S_R\). At balance the two magnitudes are equal, hence
\[
 |j_2|\ge(h+S_L)\sqrt{\sqrt{1+1/S_L}-1}\quad (S_L>0),\qquad
 |j_1|\ge(h+S_R)\sqrt{\sqrt{1+1/S_R}-1}\quad (S_R>0).
\]
The conditions concern balance at the particular populated exterior side. At the normalized ring with \(j_2=0,S_L=0\), the right corner balances, with \(j_1=8/7\) and \(u=4/3\). The static no-bubble three-rod data admit both angular momenta zero and index one. By itself (1) places no restriction on \(\det(v_H^-,v_H^+)\) for two nonzero spins. [Ring control](statement.md)

[Exact original-matrix tests](https://github.com/JamesBrofos/5d-vacuum-black-holes/blob/research-record/scripts/general_exterior_spin.py) include rotating split data, the balanced ring, and four six-/seven-rod diagrams with one to three finite axes per side.
