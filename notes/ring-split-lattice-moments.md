# The first spatial moment on all angular lattice relations of a split diagram

**Independently reviewed hand proof with exact and interval controls.** Consider the native signed symmetric single-horizon boundary system with positive lengths. Include the two exterior axes in the physical axis list and omit the horizon. Write \(v_i=(m_i,n_i)\) for the axis directions in the asymptotic lattice and \(F_x\) for the full native angular residue at an endpoint \(x\), with signs inside the matrix. Let \(V\) have rows \(v_i\). For every two real coefficient columns \(a,b\in\ker V^T\),
\[
 \sum_x a^T F_x b=\sum_x x\,a^T F_x b=0 .
\]
The pairings can span both sides of the horizon, and the ordinary corners can be unbalanced. Thus the ordinary residues restricted to all angular dependencies obey positive semidefinite comparisons at each end of the horizon.

## The coefficient at infinity

At any finite axis use its physical spatial row \((0,v_i)\) and transport to the same physical coordinate frame between endpoint factors. Its factor after removing the exterior reference is \((0,v_i)[I+O(1/y)]/(y-x_i)\) at large doubled spectral parameter \(y\), choosing the appropriate one of its endpoint gauges. Indeed the last native row applied to its own inverse endpoint matrix is its physical row divided by \(y-x_i\), and every collected finite-axis and horizon transfer tends to the identity. The corresponding expression for either exterior uses its sole finite endpoint. Each sum over a lattice relation is consequently \(O(y^{-2})\). The inverse transport for the other argument gives the same expansion with its own endpoint when written from the opposite exterior.

The intervening exterior spectral product has growth at most linear: the two bare exterior factors in physical coordinates have leading linear terms supported on the last angular column at the left and the other angular column at the right. Their contraction through the diagonal \(C_0\) has vanishing quadratic coefficient. Interposed collected finite factors are \(I+O(1/y)\), so they do not change that coefficient. One may transport both arguments to a common finite-rod reference before summing: the matrix symmetry identifies its mixed entry with the native cross pairing for either ordering. Therefore the entire mixed norm of the two dependencies is \(O(y^{-3})\). The residues are simple, giving both displayed moments by partial fractions. This extends the calculation for the adjacent repeated horizon direction and is compatible with the higher weighted identity for a one-sided chain. [Canonical native row transport](general-index-form.md) · [Horizon-adjacent special case](ring-split-horizon-energy.md) · [One-sided lattice relations](ring-weighted-angular-relations.md)

Let the horizon nodes be \(d,Y=d+h\). At an ordinary node left of the horizon let the inward column be the native lower square and the outward column its upper square. On the right interchange these choices. Then at \(y_*=d,Y\),
\[
 \sum_{x\ \mathrm{ordinary}}|x-y_*|
   [(u_x^Ta)^2-(o_x^Ta)^2]
 =\begin{cases}
 h a^TF_Ya,&y_*=d,\\
 -h a^TF_da,&y_*=Y.
 \end{cases}
\]
Here \(u_x,o_x\) are the actual square-root residue columns, including their magnitudes. Each right side is positive semidefinite of rank at most two on the relation space, since both native horizon-end contributions at one node have the same sign. Polarization gives the corresponding symmetric matrix identity.

## Four spin costs for the repeated exterior generator

In the six-rod order \(L,A=R,D=(b,1),H,E=(b,1),R\), use the canonical complement \(L\) on \(A\). Write \(s,l,h,e\) for the four lengths, \(d=s+l,Y=d+h,W=e+h,Z=d+W\), \(P,r,q\) for the balanced magnitudes, \(z=f_1^A/s,\ w=b-z,\ c=-\operatorname{Res}_Z(A,E)\). Use the positive time masses \(V,X\) at \(s,d\), \(B,U\) at \(Y,Z\), and \(C_L=1+E_0/Y+V/(l+h),\ C_R=1+U/W\). For \(J\ne0\), put \(m_s=(l+h)r\tau,\ m_Z=Wq\alpha\), with the signs of their respective native readings. Then
\[
\begin{aligned}
 d(P-1)^2/P={}&l(r-z^2/r)+W(q-c^2/q)
 +\frac{[j_1-lm_s/(l+h)]^2}{X+hC_L}+\frac{(j_1-m_Z)^2}{B},\\
 Y(P-1)^2/P={}&(l+h)(r-z^2/r)+e(q-c^2/q)
 +\frac{(j_1-m_s)^2}{X}+\frac{(j_1-e m_Z/W)^2}{B+hC_R}.
\end{aligned}
\]
To see this, apply the two possible weights to \(A-R\). At zero both rows lie on the lower block; their squared difference is \((P-1)^2/P\), since \((A,R)\) is supported only there and has first coefficient one. At \(s\) their difference has residue \(-r+z^2/r\), and at \(Z\) it has residue \(q-c^2/q\). At either horizon node the two rows are on opposite sides, so there are two separate squares. The mixed left time residues on \(A\) satisfy \(h u_d A_d=j_1-m_s\) in the orientation in which the time/angular square at \(s\) is \(r\tau\): at \(d\) the earlier row \(A\) reads the complementary jump \(-f_1^D/l\) on the native upper pivot, while the time projection there reads \(J/(hD_+)\) with the same convention. Equivalently use the finite transfer column giving \(m_s=j_1+J f_1^D/l\). The zeroth time/angular moment then gives \(h u_Y A_Y=j_1-lm_s/(l+h)\). The right mixed spin and zeroth moment give, up to the common sign on its time row, \(h u_Y R_Y=j_1-m_Z,\ h u_d R_d=j_1-e m_Z/W\). Dividing the squares by the measured time weights proves the formulas. [Interior mixed reading](ring-split-shifted-spins.md) · [Right terminal time and spin](ring-split-time-reconstruction.md)

For the surviving windings $b\ne0$, both ordinary costs are large compared with their uncoupled pivots: \(z^2/r^2<(1-1/P)/P\le1/4\) by the right angular norm, while \(c^2<(P-1)(q-P-1)<q^2/4\) by the remote Schur bound. Thus \(r-z^2/r>3r/4,\ q-c^2/q>3q/4\). Also subtracting the lower bounds \(r-z^2/r>P-1+1/P,\ q-c^2/q>q-P+1\) from the second endpoint identity gives
\[
   s(P-1+1/P)>Y+e(q-P+1).
\]
[Right angular bound](ring-split-time-reconstruction.md) · [Remote Schur bound](ring-split-interior-time.md)

## The full three-dimensional comparison at six rods

Use the ordered basis \(A-R,\ L+bA-D,\ D-E\) of the lattice relations and put \(g=s/(l+W)\). Write \(\Delta_0,\Delta_s,\Delta_Z\) for the signed three ordinary differences of \(D,E\) fixed by the formulas in the [horizon angular energy](ring-split-horizon-energy.md). The rows of the inward and outward matrices in this basis, respectively, are
\[
\begin{array}{c|cc}
 &u_x&o_x\\ \hline
 0&((P-1)/\sqrt P,\ z\sqrt P,\Delta_0)&\sqrt P(0,1,0)\\
 s&(-z/\sqrt r,-\sqrt r,\Delta_s)&\sqrt r(1,b-z,0)\\
 Z&(c/\sqrt q,-g(1+zc)/\sqrt q,\Delta_Z)&\sqrt q(1,0,0).
\end{array}
\]
These follow from the unit exterior products and the native three-row affine relation at \(Z\). For weights \((d,l,W)\) and \((Y,l+h,e)\), the sum of the inward outer products minus the outward ones is positive semidefinite of rank at most two. Convex combinations remain positive semidefinite throughout the horizon. The rank bound applies at the endpoints; a signed winding-two midpoint has full rank three. The \((1,3)\) entry measures a mixed interior and exterior return; it is absent from the separate scalar estimates. These constraints leave the positive-jump winding problem open.

The [checker](https://github.com/JamesBrofos/5d-vacuum-black-holes/blob/research-record/scripts/ring_split_lattice_moments.py) verifies both moments on the entire relation spaces of the two balanced four-rod controls and signed six-, seven- and eight-rod exact controls. It checks both complete endpoint matrices and all four spin costs on signed rotating winding-one and winding-two data using their unequal original pivots. The four-rod examples retain only a one-dimensional relation.

[Primitive signed Lean control](../lean/VacuumBlackHoles/PrimitiveRingChainWitness.lean) · [Doubly spinning ring Lean control](../lean/VacuumBlackHoles/TwoSpinRingWitness.lean)
