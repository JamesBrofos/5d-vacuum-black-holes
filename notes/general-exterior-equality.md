# The two normalized exterior estimates have the same slack

Number the axis rods in physical order as \(A_1,\dots,A_N\), with the single horizon between \(A_d\) and \(A_{d+1}\). Write \(U_i=-2r_{A_i}^+\), \(L_i=2r_{A_i}^-\), \(H_-=-2r_H^-\), and \(H_+=2r_H^+\) wherever the corresponding endpoint is finite. All these magnitudes are strictly positive. Set \(D_+=U_d\), \(R_-=L_{d+1}\), and take both products of ordinary corner ratios in physical left-to-right orientation,
\[
\rho_L=\prod_{i<d} U_i/L_{i+1},\qquad
\rho_R=\prod_{d<i<N} U_i/L_{i+1}.
\]
For every signed datum, including empty finite-axis lists on either side,
\[
                      D_+H_+\rho_L=R_-H_-/\rho_R\le 1.
\]
In particular, equality in one exterior estimate implies equality in the other before imposing balance.

Use the residue moment for all native axis rows, including the exterior time rows, derived from the 2020 solution (106), (119), (143)–(147), (203)–(204). It gives two square Gram factorizations of the same matrix \(\mathcal Q\). In physical row order \((t_L,A_1,\ldots,A_N,t_R)\), the first factor has columns
\[
 e_L,\quad(\sqrt{U_i}a_i)_{1\le i<N},\quad m,\quad \sqrt{H_-}g_- .
\]
Here \(a_i\) is the native upper axis column with component one at \(A_i\) and zero on every later row. The angular component column \(m\) has \(m_{A_N}=1\) and \(m_{t_R}=0\). The last diagonal entry is \(\sqrt{H_-}(g_-)_{t_R}=1/\sqrt{H_-}\). Thus this matrix is upper triangular. In reversed physical row order, the second factor is upper triangular for the same support reason, with columns
\[
 e_R,\quad(\sqrt{L_i}b_i)_{N\ge i>1},\quad n,\quad \sqrt{H_+}g_+ .
\]
Its two last pivots are \(n_{A_1}=1\) and \(\sqrt{H_+}(g_+)_{t_L}=-1/\sqrt{H_+}\). Reversing rows preserves the squared determinant. Consequently
\[
 \det\mathcal Q=\frac{\prod_{1\le i<N}U_i}{H_-}
              =\frac{\prod_{1<i\le N}L_i}{H_+}.
\]
Multiplying by \(H_- H_+\), then dividing by the left ordinary lower and right ordinary upper products, gives the claimed identity. The upper bound is the existing exterior principal-minor inequality. This argument also applies when \(N=2\). Lean groups the rows from their respective exterior toward the horizon. In that convention the two factorizations are block triangular, and `rightRatios` is the reciprocal of \(\rho_R\). [Lean equality](../lean/VacuumBlackHoles/GeneralExteriorEquality.lean) [Original residue moment and principal bounds](../lean/VacuumBlackHoles/GeneralGramOriginal.lean) · [Column supports and time pivots](general-index-form.md)

## Exact four-rod controls

The table uses the rod order \(L,H,D,R\), horizon lower endpoint zero, and the doubled spectral coordinate \(y\). The static data use \(n=2,t=3\) from the 2021 equations (42)–(44). The ring uses the balanced point following (64). Both have \(f_0^D=j_2=\omega_2=0\).

| Quantity | Balanced ring | Static index two |
| --- | --- | --- |
| \((\lambda_H,\lambda_D,f_1^D,j_1,\omega_1)\) | \((3/7,9/7,0,8/7,1/2)\) | \((1,7/5,-2/5,0,0)\) |
| \((r_L^+,r_H^-,r_H^+,r_D^-,r_D^+,r_R^-)\) | \((-1/8,-3/8,1/2,1/6,-2/3,2/3)\) | \((-3/8,-1/2,1/2,7/2,-2,3/14)\) |
| \((\rho_L,\rho_R,C)\) | \((1,1,0)\) | \((1,28/3,12)\) |
| Left and right terms, each | \(1/4\) | \(3/4\) |
| \(\det\mathcal Q\), left and right principal determinants | \(4/9,1,16/9\) | \(3,1,4\) |
| \(p^2\le D_+H_-R_-H_+\le\rho_R/\rho_L\) | \(0\le 1/16\le1\) | \(4\le21/4\le28/3\) |

In the common basis \(((1,0),(0,1))\), the horizon matrix \(G=-P\widetilde F_HP^T\) at the midpoint is \(\operatorname{diag}(25/6,3/98)\) for the ring and \(\frac1{38}\begin{pmatrix}29&-4\\-4&13\end{pmatrix}\) for the static lens. Their determinants are \(25/196\) and \(1/4\) respectively. In the static case the difference between \(G\) and the midpoint chord of its endpoint matrices is \(\frac{5}{798}(2,3)^T(2,3)\). Both controls have spectral symmetry, the signed six residues, and the required determinant sign on all four open rods, as can be checked by the rational Sturm test in the original-matrix script. [Exact replay of both examples](https://github.com/JamesBrofos/5d-vacuum-black-holes/blob/research-record/scripts/general_exterior_examples.py)
