# Cumulative time mass at each balanced ordinary corner

**Independently reviewed hand proof with exact and interval controls.** At every ordinary corner of an arbitrary primitive smooth balanced list, the time weights already encountered from the exterior obey a lower bound. The required time mass increases as one moves toward the horizon. The bound charges a positive term for each further ordinary corner and applies separately to both finite lists.

Orient the chosen list to the left, starting at the exterior with generator \(L=(0,1)\). Let \(x_0=0<\cdots<x_{k-1}<d<Y=d+h\) be its ordinary nodes and horizon endpoints, and write \(R=(1,0)\) for the right exterior. Denote the upper and lower doubled incident axial magnitudes at \(x_i\) by \(U_i,L_i\). Denote the ordinary upper time weight of the left exterior by \(a_i\), and the squared lower angular amplitude of \(R\) at the same node by \(c_i^2\). Define
\[
 A_i=\sum_{j=0}^{i}a_j,\qquad K_i=\sum_{j<i}c_j^2,\qquad
 p_i=\sqrt{(Q^{-1})_{00}(x_i)}.
\]
Here \(Q\) is the original exterior transfer, and the pressure formula of LT gives \(U_i L_i=p_i^2\) at a unimodular ordinary corner. If all ordinary corners on this side through \(x_i\) balance, then
\[
                  (1+A_i)(1-K_i)\ \ge\ p_i.                           \tag{1}
\]
For the smaller side in the open case, \(K_1=1/P\) and \(K_2=1/P+z^2/r\), with the first two balanced magnitudes \(P,r\) and the first angular jump \(z=f_1^A/x_1\). Later contributions to \(K_i\) are nonnegative. The estimates include silent ordinary time poles. [Pressure and unit lattice determinant](general-corner-products.md) · [First two opposite angular readings](ring-interior-split.md)

## Angular rows at a cut

Retain the \(i+1\) physical angular rows from the exterior through the rod just before \(x_i\). Write \(m,n\) for their first and second coordinates. A lower square-root column \(l_j\), including its magnitude, is supported strictly after row \(j\) and has first nonzero entry \(\sqrt{L_j}\). An upper column \(b_j\) is supported through row \(j\) and has last entry \(\sqrt{U_j}\). Column signs can be fixed at the native pivot. Set
\[
 W=nn^T+\sum_{j<i}l_jl_j^T,\qquad D=W-mm^T,\qquad B=(b_0,\ldots,b_i).
\]
The columns \((n,l_0,\ldots,l_{i-1})\) form a triangular square matrix with first pivot one. Pair each retained row with \(R\) in the zeroth angular moment. Their mixed residue vanishes at nodes between the two rods, and only the earlier lower squares can contribute. The coefficient at infinity is \(m\). Thus \(m=\sum_{j<i}c_jl_j\) with the common native column signs, and the determinant lemma gives
\[
          \det D=(1-K_i)\prod_{j<i} L_j,\qquad (\det B)^2=\prod_{j\le i}U_j.       \tag{2}
\]
[Native angular moment and column supports](general-index-form.md)

Let \(u_j\) be the signed upper time amplitude of \(t_L\), so \(u_j^2=a_j\). For all upper columns other than the positive upper horizon, let \(b_x,u_x\) denote the same readings on the retained rows; there are no exterior time readings on opposite ordinary poles. Eliminating the positive horizon column with its time pivot writes
\[
 D=vv^T+\sum_x(b_x-u_xv)(b_x-u_xv)^T,\qquad
 v=\frac{\sum_x u_x b_x}{1+\sum_x u_x^2}.
\]
The earlier lower columns on retained rows are precisely those in \(W\). This identity is the polarization of the finite-axis Gram formula and keeps the lower horizon and the remaining ordinary upper columns in the sum. [Finite-axis Gram](ring-finite-axis-spin.md)

In the matrix with columns \(v,b_x-u_xv\), the vector with components \((u_j,e_j)\) maps to \(b_j\). The Gram of these test vectors for \(j=0,\ldots,i\) is \(I+u u^T\). Orthogonal projection onto their span gives
\[
       D\succeq B(I+uu^T)^{-1}B^T>0 .
\]
Taking determinants and using (2) proves even off balance
\[
 (1+A_i)(1-K_i)\ \ge\ \frac{\prod_{j\le i}U_j}{\prod_{j<i}L_j}.
\]
In particular \(K_i<1\). Under the stated smoothness and balance the product on the right telescopes to \(p_i\). The reflected exterior angular spin budget also gives, with the same ordinary terms,
\[
 j_1^2\le(1-K_i)\big[E_R^2+\sum_{w\ge Y}(w-d)^2b_w^{\rm time}\big].
\]
Indeed all the squared remote angular readings \(c_j^2\) are coordinates orthogonal to the right spin-test vector. They can be removed from its unit angular norm before applying Cauchy. This strengthens the first-pivot contribution to the common third-moment slack when \(i\ge2\). [Exterior spin moments](ring-exterior-third-moment.md)

## Time mass along a whole list

Put \(F_i=p_i/(1-K_i)-1\), and let \(X\) be the left horizon time mass. At smooth balanced ordinary nodes the pressure strictly increases toward the horizon by the positive pressure formula. Also \(K_i\) is nondecreasing. Thus \(0<F_0<F_1<\cdots<F_{k-1}\). Summation by parts with \(x_k=Y\) gives the necessary inequality
\[
 E_L-X=\sum_{i=0}^{k-1}(x_{i+1}-x_i) A_i
 \ \ge\ YF_0+\sum_{i=1}^{k-1}(Y-x_i)(F_i-F_{i-1}).                         \tag{3}
\]
The analogous expression from the right is bounded by \(E_R\) minus its horizon mass. Both bounds must fit simultaneously into \(E_L+E_R=1-h\). This does not yet force a contradiction: the distances multiplying the later increments can become small.

The checker computes the full ordinary lower Gram and its determinant from the original paired residues on rotating seven- and eight-rod controls in both orientations and exact ten-rod static controls. Both balanced four-rod rings saturate (1) on their populated side. The rescaled static 22/91 control has zero time weights and pressure greater than one at the outer populated node; substituting the smooth pressure in (1) would fail there. The native one- and two-spin Lean witnesses realize the balanced hypotheses, and the primitive split Lean control realizes a signed multi-axis placement. [Exact and interval checks](https://github.com/JamesBrofos/5d-vacuum-black-holes/blob/research-record/scripts/ring_split_prefix_determinant.py) · [Balanced controls](../lean/VacuumBlackHoles/RingFiveRodClassification.lean) · [Nonprimitive control](../lean/VacuumBlackHoles/RingRealFrameWitness.lean)

## The first three angular rows with the measured physical spin

Suppose \(A=R=(1,0)\) has complement \(L\) and its successor is \(C=(c,1)\). This uses smoothness of the ordinary junction in the physical lattice. Write \(P_0,P\) and \(r_0,r\) for the upper and lower doubled magnitudes at zero and \(s=x_1\) respectively, \(\beta=f_0^L\), \(\tau=f_0^A-\beta z\), and \(S=E_L^2+\sum_{x\le d}(Y-x)^2 a_x-j_2^2\). Define
\[
 \Delta=r-\frac{Pz^2}{P-1},\quad \gamma=c-\frac{Pz}{P-1},\quad
 v=(-1,z-\gamma,(c-\gamma)j_1)^T .
\]
For these rows \(P>1\) and \(\Delta>0\). The following measured matrix is positive semidefinite:
\[
 \begin{pmatrix}
 \beta^2+1/P_0-1 & \beta\tau+z & \beta(E_L+Y)-j_2\\
 \beta\tau+z & \tau^2+1/r_0-z^2-1/(P-1) & \tau(E_L+Y-s)+zj_2-j_1/(P-1)\\
 \beta(E_L+Y)-j_2 & \tau(E_L+Y-s)+zj_2-j_1/(P-1) & S-j_1^2/(P-1)
 \end{pmatrix}-\frac{vv^T}{\Delta}.                               \tag{4}
\]
In particular, on the smaller-pivot side of a balanced split where \(\beta^2<1\), the second pivot must obey \(r>P+Pz^2/(P-1)\). This supplies a strict separation even when the two ordinary nodes approach each other.

For the proof take \(D\) on \((L,A,C)\) as above. Its upper left block is \(\operatorname{diag}(1,P-1)\). The two earlier native lower columns are \(\sqrt P(0,1,c-z)^T,\sqrt r(0,0,1)^T\); thus the off-diagonal block against \(C\) is \((1,P(c-z)-c)^T\) and the Schur complement is \(\Delta\). The angular matrix \(D\) is positive definite because the first three upper native columns are triangular with nonzero diagonal. If the upper endpoint of \(C\) meets the horizon, the upper square on \(C\) still belongs to the negative axis residues in the mixed moment.

In the proof of (1), take the two test vectors \((u_0,e_0)/\sqrt{P_0}\), \((u_s,e_s)/\sqrt{r_0}\) and the spin vector \((E_L,((Y-x)u_x)_{x\le d},0_{x>Y})\). Their three images on the angular rows are \((1,0,0)^T,(-z,1,0)^T,(j_2,j_1,cj_1+j_2)^T\). Subtracting the Gram of those images in the inverse form \(D^{-1}\) from the Gram of the test vectors gives a positive semidefinite matrix by orthogonal projection. The first two angular rows give the displayed symmetric matrix. Block inversion of \(D\) supplies the rank-one term. In its first diagonal, taking \(P_0=P\) and \(\beta^2<1\) gives \(\Delta>P\).

Separate native entrywise checks reproduce (4), its seven principal minors and the Schur term on seven- and eight-rod controls, including both signs of the winding-two horizon projection and zero projected spin. The two- and three-axis control computations use their measured unequal incident magnitudes. [Three-row checker](https://github.com/JamesBrofos/5d-vacuum-black-holes/blob/research-record/scripts/ring_split_three_row_spin.py)

## A uniform first-pivot bound on the smaller side

For the primitive balanced small-jump sector on any list with two or more finite axes on its smaller side, (4) gives
\[
                              P>29/10.                                \tag{5}
\]
To see this, reflect angular signs so that \(c=1\) and \(z>1/2\); equivalently use \(z=|f_1^A/s|\) in the scalar comparison below. Put \(x=1/P,\ y=1/r,\ v=1-x,\ d_0=v-yz^2,\ k=(2-x)z-v\). We have \(d_0>0\) since \(\Delta>0\). The first two measured columns of (4) state that a rank-one time matrix with diagonal entries \(\beta^2,\tau^2<1\) dominates the symmetric matrix with entries
\[
 a=1-x+yv/d_0,\quad b=-z-yk/d_0,\quad
 c_0=z^2+x/v-y+yk^2/(v d_0).
\]
The two diagonal entries of this latter matrix are positive, since \(r>P>2\). Its domination by one square implies \(ac_0-b^2\le0\), and both diagonals are strictly below one. Clearing the positive denominators gives
\[
 \begin{split}
 xd_0-yv&>0,\\
 d_0[v(1+y-z^2)-x]-yk^2&>0,\\
 d_0(x-xz^2-vy)+y(vz^2+x-vy+k^2-2zk)&\le0.
 \end{split}
\]
An exact decision in the real closed field rules out these three conditions on \(10/29\le x\le1/2,\ 0\le y\le x,\ 1/2\le z\le1,\ d_0>0\). These closed outer ranges contain all counterexamples to (5). The checker verifies the polynomial identities symbolically and checks the decision with Z3. A rational scalar control above the excluded range, \((P,r,z,\beta,\tau)=(4,51/10,73/100,-99/100,9/10)\), has a strictly positive two-column residual. The control shows the scope of this particular necessary condition. [Exact decision](https://github.com/JamesBrofos/5d-vacuum-black-holes/blob/research-record/scripts/ring_split_first_pivot_floor.py)

A separate rational Bernstein certificate excludes the full closed inverse-pivot interval with 96 boxes. Regular-point interpolation checked both jump signs and all principal matrices. [Independent proof and controls](ring-split-prefix-determinant-review.md)
