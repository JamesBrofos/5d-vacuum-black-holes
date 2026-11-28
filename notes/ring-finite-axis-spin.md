# The angular momentum of a finite axis and the exterior time mass on its horizon side

**Independently reviewed hand proof, with exact and interval checks.** Fix any signed single-horizon diagram, and a finite angular axis \(A_i\) strictly to the left of the horizon. No ordinary corner balance is assumed in the first result. Coordinates increase from the left exterior to the horizon \((d,Y)\). Write \(p_i,n_i\) for the two components of its primitive generator, \(s_i\) for its upper endpoint, and \(J_i=p_i j_1+n_i j_2\). Let \(a_x=u_x^2\) be the nonnegative exterior left time weights at nodes \(x\le d\), including the lower horizon endpoint. Define
\[
 U_i=\sum_{s_i\le x\le d}(Y-x)a_x,\qquad
 D_i=1+\sum_{x<s_i}a_x,
 \qquad C_i=n_i^2-p_i^2+\sum_{x<s_i}\operatorname{Res}_{x}(A_i,A_i).
\]
The last sum comprises the lower spatial squares on this row. In doubled coordinates its first pole can coincide with the first exterior junction. Then
\[
 J_i^2\ \le\ C_i\left[\frac{U_i^2}{D_i}+\sum_{s_i\le x\le d}(Y-x)^2a_x\right]
 \ \le\ C_i U_i\left[U_i/D_i+Y-s_i\right].                           \tag{1}
\]
Reflection gives the same statement for any finite right axis. This supplies an angular-momentum estimate for each interior generator, even when all previous and subsequent corner slopes differ.

For the proof, the time and native axis pairing at infinity has first coefficient zero and coefficient \(J_i\) at order \(y^{-2}\). In the exterior frame the transported angular row has zero time component. Its remaining components are \(-p_i/y+O(y^{-2}),n_i+O(y^{-1})\); the two exterior angular/time entries are \(-j_1/y+O(y^{-2}),j_2/y^2+O(y^{-3})\). The axial transfer fixes the time column, so no earlier time jump occurs in this calculation. [Transported row at infinity](general-index-form.md) · [Exterior first column](ring-exterior-third-moment.md)

Let \(b_x\) be the upper \(A_i\) square-root reading at each ordinary junction and at \(d\), set to zero before \(s_i\). The left exterior time has zero upper reading at ordinary points to the right of the horizon. Thus summing the two coefficients gives \(J_i=\sum_{s_i\le x\le d}(Y-x)u_x b_x\). The angular infinity coefficient is \(p_i^2-n_i^2\). The single positive upper horizon column and the earlier lower squares give
\[
 C_i=\min_k\left[k^2+\sum_{x\ne Y}(b_x-ku_x)^2\right].
\]
The sum uses all upper nodes with their native time readings, including remote axes with zero time reading. This follows by eliminating the positive horizon column with the time diagonal and the mixed zeroth moment. [Native Gram identity](general-index-form.md)
For the minimizing \(k\), the earlier nodes together with the unit time pivot consume \(D_i k^2\). Write \(J_i=kU_i+\sum_{s_i\le x\le d}(Y-x)u_x(b_x-ku_x)\). Weighted Cauchy–Schwarz gives (1), with both sums retaining their original signs. [Original matrix check](https://github.com/JamesBrofos/5d-vacuum-black-holes/blob/research-record/scripts/ring_finite_axis_spin_budget.py)

## No diagonal split can approach complete collapse with extra axes

Suppose the diagram is fixed, every ordinary junction is unimodular, and the common horizon direction has both components of absolute value one. If either side has at least two finite axes, there is no sequence of signed data on which the total span \(Z\to0\) and every ordinary **relative** conical mismatch tends to zero. The projected momentum can vary freely along the sequence. Raw residue differences can be unbounded.

Reflect so that the first two finite rods are \(A=(1,a)\) and \(B=(p,n)=\delta L+pA\), with \(\delta=n-ap=\pm1\). Use complement \(L\) on \(A\). Write \(s\) for its length and upper endpoint, \(l=d-s>0\) for the total remaining finite length on the left, and \(z=f_1^A/s\). At zero the doubled outgoing and incoming magnitudes are \(P_0,P\); at \(s\) they are \(r_0,r_1\). These ratios tend to one. The [diagonal collapse limits](ring-split-diagonal-collapse.md) give
\[
 |j_1|,|j_2|\to1/2,\qquad Y/Z,d/Z\to1/2,\qquad h/Z\to0,
 \qquad YP_0\to1/2,\quad a_0/P_0\to1 .
\]
Every time mass beyond zero has total \(U_A\to0\). In particular \((l+h)a_s\to0\). Formula (1) and \(C_A=P+a^2-1\), \(D_A=1+a_0\), imply \(J_A\to0\), since \(C_A(Y-s)\) and \(C_A/D_A\) stay bounded.

The first two lower projections of \(B\) give
\[
 C_B=n^2-p^2+P(p-\delta z)^2+r_1,\qquad D_B\ge1+a_0+a_s.
\]
The pressure law implies \(r_0,r_1\to\infty\) and \(P/r_0=O(1)\). The left exterior angular minimizer has \(|k|\le1\) and at the node \(s\) its residual has absolute value at most one. The upper exterior angular reading has magnitude \(|z|\sqrt{r_0}\), so \(r_0 z^2\le2+2a_s\). Consequently \(Pz^2/D_B\) is bounded, and \((l+h)Pz^2\) is bounded by a constant times \((l+h)(1+a_s)\). Since the upper endpoint \(s_B\ge s\), it remains to bound \((l+h)r_1\) and \(r_1/D_B\).

If \(l/Z\) stays bounded below on a subsequence, the general pressure bound
\[
 l\,r_0 r_1 \le l+1+E_R/(l+h)
\]
gives \(r_1=O(1/Z)\), since the right total time mass \(E_R\le1\). This proves both required bounds in this case. For the remaining subsequences take \(l/Z\to0\). Then \((l+h)/Y\to0\), and \(|z|\) is bounded away from zero. To prove this last assertion contract the three native spatial rows \((L,A,\delta B)\) at both horizon endpoints. The affine kernel gives
\[
 0\le s^2[(1+az)^2-z^2]+(Pz^2-P_0)dY
             +[r_1-r_0(\delta p-z)^2]l(l+h).                           \tag{2}
\]
Indeed \(\delta B=L+(\delta p)A\), hence the derivative of the affine row relation sees only nonnegative upper-square weights at remaining ordinary nodes; they are multiplied by \((d-x)(Y-x)\ge0\) on either side. Both horizon poles are killed. This is the same three-row calculation as for the [six-rod spatial kernel](ring-split-six-kernel.md); using \((1,a)\) replaces the first spatial infinity coefficient by the displayed \((1+az)^2\). If \(z\to0\), divide (2) by \(PdY\). The first term tends to zero, and the middle term tends to \(-1\). By monotonicity of length times the pressure square root, \(l r_1/(dP)\le1+o(1)\); multiplying by \((l+h)/Y\to0\) makes the last term tend to zero as well. This contradiction proves the lower bound on \(|z|\). Thus \(r_1=O(1+a_s)\), which gives both required bounds also along these subsequences. [General pressure law](general-corner-products.md)

It follows that \(C_B(Y-s_B)\) and \(C_B/D_B\) stay bounded; \(U_B\le U_A\to0\), so (1) forces \(J_B\to0\). As \(A,B\) form an integral basis, \(J_A,J_B\to0\) forces both asymptotic spins to vanish. This contradicts their limiting absolute values \(1/2\). This reasoning concerns any fixed number of interior axes and includes both signs of each spin. The four-rod black ring has no such pair of finite axes, and the five-rod diagram with one finite axis on each side is outside this collapse argument.

The original-matrix checker reconstructs the complete right-hand side of (2) at static rational controls and at three interval-certified rotating seven-rod points, including their reflected diagrams. It also checks (1) on the reflected singly and doubly spinning four-rod rings with one finite generator. Native examples show that signed primitive diagrams and balanced index-zero data occur. [Primitive multi-axis Lean witness](../lean/VacuumBlackHoles/PrimitiveRingChainWitness.lean) · [Split Lean witness](../lean/VacuumBlackHoles/SplitRingWitness.lean) · [Two-spin balanced control](../lean/VacuumBlackHoles/TwoSpinRingWitness.lean)
