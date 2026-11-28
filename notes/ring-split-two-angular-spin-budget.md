# A common spin budget for the exterior generator and its first finite neighbor

**Independently reviewed hand proof with exact and interval controls.** Assume signed native single-horizon data with a finite left axis \(A=(1,a)\) adjoining the exterior \(L=(0,1)\), smoothness and balance at that corner, and positive lengths. Denote its common doubled pivot by \(P>1\), its left exterior time jump by \(\beta\), the horizon by \((d,Y)\) with the first ordinary junction at zero, and the total left time mass by \(E_L\). Put
\[
 S=E_L^2+\sum_{x\le d}(Y-x)^2a_x-j_2^2
  =E_R^2+\sum_{z\ge Y}(z-d)^2 b_z-j_1^2 .
\]
The equality is the [third time moment](ring-exterior-third-moment.md). For unrestricted spin and rod count the following matrix is positive semidefinite:
\[
 \begin{pmatrix}
 1+P(\beta^2-1)-P a^2/(P-1) &
 \sqrt P[\beta(E_L+Y)-j_2+a j_1/(P-1)]\\
 \sqrt P[\beta(E_L+Y)-j_2+a j_1/(P-1)] &
 S-j_1^2/(P-1)
 \end{pmatrix}.                                                       \tag{1}
\]
At a balanced terminal right corner its reflected counterpart uses the right exterior time sign for which the right mixed position moment is \(j_1\), interchanges the two spins, and uses the reflected terminal winding. In particular if both outer ordinary corners balance,
\[
                 S\ge\max\{j_1^2/(P-1),j_2^2/(q-1)\}.                 \tag{2}
\]
Here \(q>1\) is the right doubled pivot. For equal spins and zero projected momentum on a solitary right axis, (2)'s first term reproduces the known right exterior time lower bound. The nondiagonal term in (1) retains an additional pairing with the measured first ordinary column.

## Proof including remote ordinary squares

Use the two left native rows \((L,A)\). Let \(b_x\in\mathbb R^2\) be their upper residue amplitudes at each axis pole, with missing components zero by support; at the first pole these are \(b_0=\sqrt P(1,0)^T\). Write \(u_x\) for the signed upper exterior time amplitudes, with \(a_x=u_x^2\), \(u_0=\sqrt P\beta\), and \(u_x=0\) to the right of \(Y\). The native moment at infinity, the positive upper horizon and the only ordinary lower square (the \(A\) pivot at zero) give
\[
 G_0=k k^T + \sum_x (b_x-k u_x)(b_x-k u_x)^T
 =\begin{pmatrix}1&a\\a&a^2+P-1\end{pmatrix},
 \qquad k=\frac{\sum_x u_x b_x}{1+\sum_x a_x}.
\]
The sums exclude the positive upper horizon pole. This is the two-row polarization of the [finite-axis time identity](ring-finite-axis-spin.md), with the off-diagonal infinity coefficient and lower support from the [mixed native Gram](general-index-form.md).

Let \(C\) be the matrix with columns \(k\) and \(b_x-ku_x\), and put the components associated with \(x>Y\) to zero in the following two test vectors. Take \(s=(u_0,e_0)\), with \(e_0\) selecting the first ordinary slot, and \(p=(E_L,((Y-x)u_x)_x)\). Then \(Cs=b_0\), and the exterior and finite-axis spin moments give \(Cp=(j_2,j_1+a j_2)^T\). Since \(CC^T=G_0>0\), the projector \(I-C^TG_0^{-1}C\) is positive semidefinite. Its Gram on \((s,p)\) gives (1): use \(s^Ts=1+a_0\), \(s^Tp=u_0(E_L+Y)\), and \(p^Tp=S+j_2^2\). Both displayed diagonal bounds and the determinant inequality follow. Without an assumed first balance, the lower pivot replaces \(P\) in \(G_0\), and the outgoing pivot replaces \(P\) in \(a_0,b_0\). The off-balance version in this particular projector form needs the lower pivot greater than one for \(G_0\) to be invertible.

There is a version retaining every opposite ordinary angular square. Put \(U=E_L-Y a_0\), \(\zeta=P\beta(E_L+Y)/(1+a_0)\), \(z=(j_2,j_1+a j_2)^T\). After projecting the columns of \(C\) away from the unit vector \(s/\|s\|\), the coordinates at \(x>Y\) remain \(b_x\) and are orthogonal to \(p\). Matrix Cauchy–Schwarz on the remaining slots gives
\[
 \left[U^2/(1+a_0)+\sum_{0<x\le d}(Y-x)^2a_x\right]
 \left[G_0-\frac{P}{1+a_0}e_1e_1^T-\sum_{x>Y}b_x b_x^T\right]
 \ \succeq\ (z-\zeta e_1)(z-\zeta e_1)^T,                             \tag{3}
\]
where \(e_1=(1,0)^T\). The expression without division covers a vanishing residual time norm. The bracketed matrix before multiplication is positive semidefinite by the column decomposition. The argument applies regardless of the remaining angular directions or the presence of an opposite finite list.

The [native checker](https://github.com/JamesBrofos/5d-vacuum-black-holes/blob/research-record/scripts/ring_split_two_angular_spin_budget.py) reconstructs the full two-row moment and both spin readings before testing the projector and the retained opposite squares. It covers exact static split data, the reflected singly spinning ring, all four spin-sign choices of the reflected two-spin ring, and three certified rotating seven-rod split controls in both orientations. The last two classes include unequal measured pivots; the off-balance calculation uses their actual separate magnitudes.

[Balanced two-spin Lean control](../lean/VacuumBlackHoles/TwoSpinRingWitness.lean) · [Signed primitive split Lean control](../lean/VacuumBlackHoles/SplitRingWitness.lean)
