# Corner products on both sides of a single horizon

**Exact original-matrix argument, independently reviewed.** For the normalized single-horizon system of (106), (119), (143)–(147) and (203)–(214), let \(y=2k\). Write \(X<U=X+h\) for the lower and upper endpoints of the horizon. The numbers of finite axes on both sides are arbitrary, including zero. All finite lengths are positive. Each axis uses the complement and primitive rod vector of (19), (44), with determinant \(+1\) or \(-1\). Assume spectral symmetry and the endpoint residue signs (19)–(20) of the 2021 paper. The following argument uses the original adapted matrices in the standard gauges. [General vacuum solution](../references/lucietti-tomlinson-2020/paper.pdf) · [Exact general rod system](../scripts/general_rod_system.py)

At every right-hand axis corner \(A,B\) at \(y=U+s\), \(s>0\),
\[
 (-2r_A^+)(2r_B^-)=\det(v_A,v_B)^2P_R(s),\qquad
 P_R(s)=1+\frac1s+\sum_{x<U}\frac{a_x(U-x)}{s(s+U-x)}.
\]
The sum includes every axial upper endpoint up to and including \(X\). Its weights are \(a_x=-\operatorname{Res}_{y=x}(K_L)_{00}\geq0\), where \(K_L\) is the original adapted exterior matrix in (119). They satisfy
\[
  1+\sum_{x<U}a_x=\frac1{2r_H^+}.
\]
At every left-hand axis corner \(A,B\) at \(y=X-s\), \(s>0\), the same product is \(\det(v_A,v_B)^2P_L(s)\), where
\[
 P_L(s)=1+\frac1s+\sum_{z>X}\frac{b_z(z-X)}{s(s+z-X)},\qquad
 b_z=\operatorname{Res}_{y=z}(K_R)_{00}\geq0,\qquad
 1+\sum_{z>X}b_z=\frac1{-2r_H^-}.
\]
Here the sum includes the axial lower endpoints from \(U\) through the final node. Thus \(0<2r_H^+\leq1\) and \(0<-2r_H^-\leq1\). Each pressure strictly decreases with distance from the horizon and obeys \(P(s)\geq1+1/s\). At a balanced smooth corner both positive doubled residues equal \(\sqrt{P(s)}\). At any collection of balanced smooth corners on the same side these residues decrease strictly outwards.

## The two exterior time entries

Let \(Q\) be the complete unadapted forward product of \(X_A^{-1}X_B\) at successive endpoints. Write \(e_0=(1,0,0)^T\) for the time vector and \(e_{\rm ax}=(0,0,1)^T\) for the last adapted vector. For a finite rod \(i\) of length \(\ell_i\), lower node \(x_i\), upper node \(z_i\), and upper jump \(f_i\), the collected forward transfer and its inverse are
\[
 T_i=I+\frac{B_i}{y-z_i},\qquad
 T_i^{-1}=I-\frac{B_i}{y-x_i},\qquad
 B_i=L_i(-f_{i0},-f_{i1},\ell_i)^T(e_{\rm ax}^T L_i^{-1}).
\]
Indeed \(B_i^2=\ell_i B_i\). On any axis \(B_i e_0=0\). At the horizon \(B_H=c(1,\omega_1,\omega_2)\) with \(c=(1,-j_1,-j_2)^T\). The first column of either exterior \(X\) is \(-e_0\).

Let \(\lambda(y)\) be the first row of \(X_L^{-1}\) multiplied by the collected transfers of the axes before \(H\), in their physical order. Define \(\rho(y)\) by starting at \(X_R^{-1}\) and multiplying the inverse collected transfers of the axes after \(H\), in reverse order. Both rows have time component \(-1\). Since every intervening axis fixes \(e_0\),
\[
 Q_{00}=1-\frac{\lambda(y)c}{y-U},\qquad
 (Q^{-1})_{00}=1+\frac{\rho(y)c}{y-X}.
\]
The first rational function has possible poles only at \(U\) and the earlier axial upper nodes, including the first exterior endpoint. The second has possible poles only at \(X\) and the later axial lower nodes, including the last exterior endpoint. The positive rod lengths make all these poles simple. At infinity the exterior rows approach \((-1,0,0)\) and the collected factors approach \(I\). Thus the first inverse-power coefficients are \(+1\) and \(-1\).

Equation (119) gives \((K_L)_{00}=Q_{00}\) and \((K_R)_{00}=(Q^{-1})_{00}\). At an upper axis endpoint the adapted residue is \(2r_A^+ww^T\) with \(w=(f^+_{A0},f^+_{A1},1)^T\). At a lower axis endpoint its lower potential enters the analogous column. This follows by evaluating the singular triangular factor at its endpoint and using symmetry. Transferring an upper residue to \(L\) through the preceding transitions preserves its sign by a regular real congruence there. The transfer of a lower residue to \(R\) through the succeeding transitions does the same. This proves the stated signs of \(a_x,b_z\).

Let \(W_R=\operatorname{Res}_U Q_{00}\) and \(W_L=-\operatorname{Res}_X (Q^{-1})_{00}\). Comparing inverse-power coefficients gives \(W_R=1+\sum a_x\) and \(W_L=1+\sum b_z\). Evaluating the resulting partial fractions at \(U+s\) or \(X-s\) gives exactly the two pressures above.

At \(U\) the upper horizon residue has adapted column \((j_1,j_2,1)^T\). Its time projection in \(L\) equals \(\lambda(U)c\), since the remaining lower horizon block sends this column in its basis to \(L_H(-j_1,-j_2,h)^T=c\). The simple-pole expression gives \(W_R=-\lambda(U)c\). The symmetric upper residue therefore gives \(W_R=2r_H^+W_R^2\). At \(X\) the lower horizon column is \((0,0,1)^T\). The remaining upper horizon block takes it in its basis to \(L_H(j_1,j_2,-h)^T=-c\), so its right time projection is \(-\rho(X)c=W_L\). The lower horizon residue gives \(-W_L=2r_H^-W_L^2\). Both \(W\)'s are at least one, permitting cancellation.

## The physical product at an internal or exterior axis corner

Each common-endpoint transition has determinant one, so \(\det K_L=\det K_R=-1\). The inverse time entries are \((K_R^{-1})_{00}=Q_{00}\) and \((K_L^{-1})_{00}=(Q^{-1})_{00}\). Hence the spatial principal determinant in the right exterior frame is \(-Q_{00}\), and the left exterior one is \(-(Q^{-1})_{00}\). Between axial rods the two spatial rows transform through a spatial \(2\times2\) matrix of determinant \(\pm1\), with time components zero. This propagates the same spatial determinant through every axis between the chosen corner and its exterior. [Primitive frame change](axis-corner-unimodular.md)

At a corner \(y=y_c\) write \(Q=U_0 P V_0\), where \(P=X_A^{-1}X_B\) is the shared transition. The adapted mixed product \(L_A^{-1}P L_BK_B=-L_A^{-1}U_0^{-1}C_0 V_0^T L_B^{-T}\) is regular at \(y_c\). The two physical axial rows in the \(B\) frame have spatial determinant squared \(\det(v_A,v_B)^2/(y-y_c)^2\), by the last-row formula in the primitive frame calculation. The double-pole coefficient of their \(2\times2\) Gram determinant is \(4r_A^+r_B^-\), since the mixed pairing is regular. Combining the two determinant expressions proves the products. Equality of the two opposite signed endpoint magnitudes gives the balance law. The strict outward monotonicity follows term by term from \(1/s\) and \(1/s-1/(s+d)\) for \(d>0\).

## Controls

The checker builds and normalizes (106), (119) directly from arbitrary integral frames and horizon position. In a signed six-rod static example the finite axes are \((1,0),(0,1)\) before the horizon and \((0,1)\) after it, with lengths \(2,3,3\) and \(h=1\). Its ordered products are \(6/5,4/3,4/3\). A seven-rod example uses the same two left axes and \((1,0),(0,1)\) of lengths \(2,3\) on the right. Its ordered products are \(6/5,4/3,3/2,6/5\). Both examples satisfy every lower gauge, every spectral skew, all signed endpoint residues, and the determinant condition throughout every open rod including both semi-infinite intervals.

Four additional exact examples have balanced ordinary corners at six and seven rods. They include consecutive corners on the same side and a corner on each side of the horizon. Each retains a nonzero ordinary gap. [Partial-balance controls](general-balanced-corner-controls.md)

The program also checks the signed static split index-two data, a rotating rational split example with nonzero weights on both sides, and the balanced winding-zero ring with product \(16/9\). When the horizon is the first finite rod, only \(x=0\) remains in the right measure. The first time skew gives \(a_0=j_2f_0^L/h\), recovering the [same-side formula](six-rod-corner-products.md). On a two-spin seven-rod point with nonzero time jumps and a nonunit lattice determinant, the original exterior and interior spatial determinants retain their transfer values while the unsymmetric data fail the physical residue product. [Exact checks](../scripts/general_rod_system.py)


## Original spectral system in Lean

The two lists of finite axes determine both exterior potentials through the total jump. The signed-data predicate uses the cleared spectral symmetry, signs on the actual incident entries and positive finite lengths. At every physical cut, the two native residue matrices equal their signed last entry times the square of the actual endpoint potential column. Transporting the two rows from native rods uses the prefix and suffix left after all intermediate factors cancel. This gives the upper and lower mixed rank-one formulas, including arbitrary changes of native axial basis. [Raw system and native residues](../lean/VacuumBlackHoles/GeneralTransferData.lean) · [Mixed rows](../lean/VacuumBlackHoles/GeneralTransferMixed.lean)

At a right-hand corner the time column passes unchanged through the axial suffix. The spatial cofactor of the regular mixed matrix identifies the pressure with the 00 entry of the forward prefix evaluated at the corner. At a left-hand corner this gives the 00 entry of the backward suffix. Lean establishes both determinant-square product laws without bounding the number of axes or the spins. [Original corner products](../lean/VacuumBlackHoles/GeneralCornerProduct.lean)

Lean obtains the nonnegative exterior pole measures from the original time rows and computes their total masses. At each ordinary corner the corresponding time entry is the one-sided limit of this same rational pressure. It is at least \(1+1/s\) and strictly decreases with outward distance. The single-corner statements take only the residue equality at the selected corner and the squared determinant one there, so they apply directly to the partially balanced examples. [Measures](../lean/VacuumBlackHoles/GeneralCornerPressureMeasure.lean) · [Monotonicity](../lean/VacuumBlackHoles/GeneralCornerPressure.lean) · [Product and local balance on both sides](../lean/VacuumBlackHoles/GeneralCornerPressureProduct.lean)
