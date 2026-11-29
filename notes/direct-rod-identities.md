# Real spectral transport and the physical rod matrices

**Hand proof, five dimensions.** Fix a real number \(k\) in any open rod, including either infinite rod. The Belinski–Zakharov equations give two ordinary real flat connections on the open Weyl half-plane. Their conserved pairing, calculated at infinity and then at \((0,k)\), identifies the **native ordered product** with the physical metric and its Ernst or twist potentials. This yields the symmetry, Schur formula, signed reciprocal and endpoint conditions in `NecessaryMatrixForm`. It uses the regular physical rod and corner expansions, and the weak derivative falloff in HY (1), via the infinity estimate below. The argument requires no common solution meromorphic in the complex parameter, no sheet-gluing axiom, and no regularity assertion for an eigenfunction at a complex branch point. Its conclusion concerns real spectral parameters. [LT, (61)–(66), pp. 17–18, (106), (119), (124)–(131), pp. 23–26](https://arxiv.org/pdf/2008.12761v2)

## The two real transports

Use \(g\) for the Killing Gram matrix in LT's fixed basis, \(t=\rho^2\), and derivatives \(g_z\) at fixed \(t\). Write

\[
 u=k-z+\sqrt{(k-z)^2+t},\qquad v=z-k+\sqrt{(k-z)^2+t}.
\]

The half-plane \(\rho>0\) is the quadrant \(u,v>0\), with \(t=uv\) and \(z=k+(v-u)/2\). Choose the roots \(\mu=u\) and \(\mu=-v\) everywhere on that quadrant. LT (61)–(65) and the reduced vacuum equations give flat connections on this simply connected set. Ordinary parallel transport from one interior point constructs an invertible frame for either connection. In particular the characteristic equations needed here are

\[
 \partial_v Y_L=\tfrac12 g_zg^{-1}Y_L,\qquad
 \partial_u Y_R=-\tfrac12 g_zg^{-1}Y_R.                         \tag{1}
\]

For example \(2\rho\partial_v=u\partial_\rho+\rho\partial_z\), the second equation of LT (64) on the positive root. The companion equations are \(\partial_uY_L=v g_tg^{-1}Y_L\) and \(\partial_vY_R=u g_tg^{-1}Y_R\). Substitution in these four equations, using \(g=g^T\), gives

\[
                         D=Y_R^T g^{-1}Y_L=\text{constant}.           \tag{2}
\]

For example at fixed \(u\), \(g_v=u g_t+g_z/2\) and the two differentiated frames cancel these two terms exactly. At fixed \(v\), \(g_u=v g_t-g_z/2\) gives the other cancellation. This calculation imposes no symmetry on \(D\). [LT, (61)–(74), pp. 17–19](https://arxiv.org/pdf/2008.12761v2#page=17)

On \(z<k\), \(Y_L\) is on the root that tends to \(2(k-z)\) at the axis. On \(z>k\) this holds for \(Y_R\). On these respective boundary arcs normalize \(Y_L=X_L\) on the part of the left exterior with \(z<k\), and \(Y_R=X_R\) on the part of the right exterior with \(z>k\). Here \(X_a=L_a\widetilde X_a L_a^{-1}\) uses the **physical** rod potential column \(b_a\), equal to the gauged twist on a horizon. Choose zero at the lower finite endpoint on every finite axis or horizon, and at the respective end at infinity on either exterior, as in LT (95)–(96), (100). Then

\[
 \widetilde X_a(z,k)=\begin{pmatrix}-I_2&b_a(z)\\0&2(k-z)\end{pmatrix}.
\]

To justify normalization at a boundary point, write in the constant adapted basis \(g=\left(\begin{smallmatrix}H&tq\\tq^T&td\end{smallmatrix}\right)\) with smooth coefficients and \(H\) invertible on the open rod. Then \(g_zg^{-1}\) is bounded and smooth down to \(t=0\), and \(t g_tg^{-1}\) is smooth there. The four equations above consequently extend smoothly to the appropriate nonzero-root edge, away from \(u=v=0\). Integrating from that edge gives an interior frame and flatness extends it uniquely across the quadrant. Its boundary restriction solves LT (92) with fundamental matrix \(X_a\), by the metric and twist equations (47)–(54). Fixing its value at one point selects the stated normalization along the entire connected exterior segment. [LT, §§2.2–2.3, pp. 10–16 and (93)–(103), pp. 21–23](https://arxiv.org/pdf/2008.12761v2#page=21)

**Transport across a physical junction.** Consider any rod endpoint \(c\ne k\) encountered on the indicated side. In a constant basis with the two degenerating generators in the last slots, put \(a=\sqrt{\rho^2+(z-c)^2}+(z-c)\), \(b=\sqrt{\rho^2+(z-c)^2}-(z-c)\). The physical corner form has \(g=K\operatorname{diag}(1,a,b)\) with \(K\) smooth in \(a,b\) and bounded inverse. The physical meridian construction gives analyticity of the divided columns in these squared Weyl radii, including at an axis–horizon junction in the local bifurcate extension. The determinant identity fixes the nonzero constant determinant of \(K\) in a unimodular frame. Bounded first derivatives of \(K\) in \(a,b\) suffice for the following estimate. [Physical corner proof](weyl-corner-regularity.md) · [Tod, Metzner and Mason, Theorem 3.8, (3.15)–(3.19), pp. 23–25](https://arxiv.org/pdf/1303.0849#page=23)

Both \(\rho\partial_\rho\log a,\rho\partial_\rho\log b\) are bounded by 2 in magnitude, and \(\rho\partial_z\log a,\rho\partial_z\log b\) are bounded by 1. The first derivatives of \(a,b\) are bounded. Differentiating the factorization of \(g\) therefore bounds both LT currents \(U=\rho g_\rho g^{-1},V=\rho g_zg^{-1}\) uniformly on a punctured half-disc. The chosen root has magnitude bounded below there, so both components of its connection (61) are bounded. The transport across an indented semicircle of radius \(\varepsilon\) is \(I+O(\varepsilon)\), by the integral equation. This proves equality of the adjacent finite-frame limits in the fixed basis. Finite endpoint limits of the potentials follow also from their bounded rod derivatives in (94) and the triangular formula for \(X_a\). This proof addresses the nonzero-root continuation used here on each side of \(k\). [LT, (61), pp. 17–18 and (104)–(108), p. 23](https://arxiv.org/pdf/2008.12761v2#page=23)

For \(k\in I_a\), the boundary values adjacent to \(k\) are thus \(X_a A\) on the left and \(X_a B\) on the right, where

\[
 A=P_{a-1}^{-1}\cdots P_1^{-1},\qquad B=P_a\cdots P_n,\qquad
 P_i=X_i(z_i,k)^{-1}X_{i+1}(z_i,k).                               \tag{3}
\]

An exterior uses the empty product on its outer side. Each \(P_i\) has determinant one. This is the product of LT (106), with every factor obtained on the nonzero real root.

## Normalization at infinity

Take the flat comparison metric with Weyl origin at \(k\). Its Gram and two comparison frames are

\[
 g_0=\operatorname{diag}(-1,u,v),\qquad
 D_L=\operatorname{diag}(-1,-u/(u+v),u+v),\qquad
 D_R=\operatorname{diag}(-1,-(u+v),-v/(u+v)).
\]

Equation (1) follows for these frames from \((g_0)_z g_0^{-1}=\operatorname{diag}(0,-2,2)/(u+v)\), and they have exactly the desired flat boundary values. In particular \(D_R^T g_0^{-1}D_L=C=\operatorname{diag}(-1,1,-1)\). Translation of the comparison origin permits the same formulas even when \(k=0\).

For a fixed large \(R\), transport along \(u=R,\ 0\le v\le R\) from the left exterior and \(v=R,\ 0\le u\le R\) from the right exterior. Write \(E=g_zg^{-1}-(g_0)_z g_0^{-1}\). The flat frame entries on the first segment have orders \((1,1,R)\), and on the second they have orders \((1,R,1)\). The following sufficient conditions are independent of the values of any asymptotic charges:

1. The relative frames \(D_L^{-1}Y_L\), \(D_R^{-1}Y_R\) at their initial exterior points tend to the identity.
2. The integrals of \(\|D_L^{-1}ED_L\|\) and \(\|D_R^{-1}ED_R\|\) on the respective segments tend to zero in their integration variables \(v,u\).
3. At \((R,R)\), \(D_R^Tg^{-1}D_L\to C\).

The weak asymptotic conditions of HY (1) imply all three by an equivariant harmonic-coordinate argument. In four Cartesian spatial dimensions the stationary vacuum equations give a constant monopole with \(O_\infty(s^{-3})\) remainder at physical radius \(s\). Rotation invariance kills the cross-plane coefficient of that monopole; meridian parity then gives \(g_{12}=O(s^{-1})\). Transformation through the axes to Weyl coordinates bounds the conjugated coefficients by \(O(R^{-3/2})\) on the segments of length \(R\). The two exterior potentials have finite limits and, in the stated zero gauges, are \(O(R^{-1/2})\) or smaller. At \((R,R)\), \(g^{12}=O(R^{-5/2})\) controls the product of two flat entries of order \(R\). The resulting error in each of the three limits above is \(O(R^{-1/2})\). The derivation includes the uniform axis estimates and permits vanishing coefficients and higher-order logarithms. [Derivation from HY (1)](real-transport-infinity.md) · [HY, (64)–(67), pp. 26–27](https://arxiv.org/pdf/0812.3036v2#page=26)

Alternatively LT's stronger geometric estimates (199)–(200) give the same limits with error \(O(R^{-1})\). In interpreting the displayed expansion, only additive order bounds for each component are needed, also when the displayed charge is zero. In the original polar coordinates \(g_zg^{-1}=(\cos\theta\,S-T)/r\). Shifting the flat reference origin changes its two angular diagonal entries by \(O(R^{-2})\). The difference \(E\) therefore has order \(O(R^{-2})\) on the diagonal and from angular slots to the time slot, and \(O(R^{-3})\) in the remaining entries. Each conjugated difference is \(O(R^{-2})\) along its segment. At the midpoint the stronger additive orders are \(g_{00}=-1+O(R^{-1}),\ g_{0i}=O(R^{-1}),\ g_{ii}=R+O(1),\ g_{12}=O(R^{-1})\). [LT, (194)–(204), pp. 35–36](https://arxiv.org/pdf/2008.12761v2#page=35)

Finally the relative frames satisfy (1) with coefficient \(+D_L^{-1}E D_L/2\) or \(-D_R^{-1}E D_R/2\). The integral equation and the first two limits give \(D_\bullet^{-1}Y_\bullet(R,R)\to I\). Taking \(R\to\infty\) in the conserved pairing (2), the third limit gives \(D=C\) exactly.

## The value of the pairing at the interior of a rod

In the rod-adapted frame, left multiply the fixed-basis frames by \(L_a^{-1}\). Their constant right factors in the boundary representation are \(A'=L_a^{-1}A\) and \(B'=L_a^{-1}B\). The metric has the open-rod form above; let \(H=H(0,k)\) and \(b=b_a(k)\). The determinant constraint gives exactly

\[
 td-t^2 q^T H(t,z)^{-1}q=-t/\det H(t,z).
\]

By block inversion \((g^{-1})_{**}=-\det H(t,z)/t\), its cross block is bounded, and the upper block tends to \(H^{-1}\). Moreover the lower left block of \(g_zg^{-1}\) is \(O(t)\), and all entries of \(g_zg^{-1}\) are bounded, uniformly near the given open-rod point.

Propagate from \((\varepsilon,0)\) to \((\varepsilon,\varepsilon)\) using (1); on the other sheet propagate from \((0,\varepsilon)\) to the same point. After stripping \(A', B'\), the upper rows of both frames are \([-I_2,b]+O(\varepsilon)\). Their bottom rows are respectively \(+\varepsilon e_*^T+O(\varepsilon^2)\) and \(-\varepsilon e_*^T+O(\varepsilon^2)\). Indeed their initial values are exactly \(\pm\varepsilon e_*^T\), the lower-left coefficient is \(O(\varepsilon^2)\) on these segments, and the lower-right coefficient is bounded. The segment length is \(\varepsilon\). This estimate determines the finite product with the singular \(1/t\) entry of the inverse Gram matrix. Substitution in (2) gives

\[
 C=(B')^T W A',\qquad
 W=\begin{pmatrix}
 H^{-1}&-H^{-1}b\\-b^T H^{-1}& b^T H^{-1}b+\det H
 \end{pmatrix}.                                                     \tag{5}
\]

In particular \(W=W^T\), \(\det W=1\). Inverting (5) gives

\[
 \widetilde F_a:=L_a^{-1}\big[-A C^{-1} B^T\big]L_a^{-T}
 =-W^{-1}
 =-\begin{pmatrix}H+bb^T/\det H& b/\det H\\ b^T/\det H&1/\det H\end{pmatrix}. \tag{6}
\]

The bracket on the left is exactly LT's ordered expression (119). Its equality with the right-hand completion of the physical block is the nonlocal assertion. Reading off the last column and its Schur complement gives (124)–(131), with the required native matrix. The determinant \(\det H\) is negative on an open axis and positive on an open horizon by their physical signatures. At an axis–axis endpoint both axial fields vanish, so the axis block loses its spatial row. At an axis–horizon endpoint the collapsing circle kills one direction in the horizon block; on the axis side the null generator reduces modulo that circle to a nonzero combination of the two uncollapsed fields orthogonal to the block. Thus the determinant is zero on either incident side at the endpoint and continuity of the metric gives both one-sided limits. [LT, (119)–(131) and Theorem 4, Remark 5, pp. 24–27 and Appendix B, pp. 52–53](https://arxiv.org/pdf/2008.12761v2#page=24)

To recover LT's full symmetry condition in the fixed basis, take \(k\) anywhere on the left infinite rod. There \(A=I\), \(B=Q_1=P_1\cdots P_n\). Equation (6) gives symmetry of \(C^{-1} Q_1^T\), hence of \(C Q_1\) after multiplication by \(C\) and \(C^T\). Every entry is rational in \(k\), with possible poles at physical nodes only, because (3) uses only endpoint data. Clearing denominators extends the vanishing antisymmetric part to every non-node. The length, momentum normalization and primitive-frame choices in the rest of `NecessaryMatrixForm` are the separate geometric and rescaling identifications already described in the repository. [Definition of the Lean interface](../lean/VacuumBlackHoles/PublishedGeometricInputs.lean) · [Metric-to-datum normalization](trust-boundary.md)

## Controls and limits of the argument

**Exact computation.** The accompanying script tests the characteristic transport and normalized conserved pairing for a flat comparison metric, the full two-endpoint Tangherlini solution in the interior and its three open rods, and a two-spin Myers–Perry black hole with opposite angular momenta. On each of its three open rods it computes the twist or Ernst derivative directly from the transverse physical Gram, verifies the exterior or finite-rod gauge, and checks the entire pairing (5) against the native product as a rational identity. It also checks the block inverse with symbolic nondiagonal data. The repository's independent Harmark control compares all four native products to physical blocks of a balanced rotating ring. [Real transport controls](../scripts/check_real_rod_transport.py) · [Harmark metric control](../scripts/published_ring_metric.py)

**Hand proof against a local overclaim.** Near a regular open axis, the analytic vacuum example \(g=\operatorname{diag}(-e^{2az},e^{-2az},\rho^2)\), \(2\nu=-a^2\rho^2\), has \(U=\operatorname{diag}(0,0,2)\), \(V=2a\rho\operatorname{diag}(1,-1,0)\). These obey the matrix equation and both conformal-factor equations, with a regular \(2\pi\) collapsing circle. For every \(a\), the triangular rod matrix uses \(b=0\), yet the uncollapsed physical block depends on \(a\) and is nonrational for \(a\ne0\). This family lies outside the asymptotically flat class; it demonstrates why integrating the triangular equation on a single rod cannot identify its physical Schur complement. The global information in (6) entered through the conserved pairing and the two exterior normalizations. [LT, physical field equations (4)–(6), p. 7](https://arxiv.org/pdf/2008.12761v2#page=7)

## Independent adversarial reviews

- **D1, established under the vacuum and end hypotheses (hand proof).** A smooth compactly supported change of the interior Gram preserves all the boundary expansions and can destroy flatness. The actual spacetime is vacuum throughout the Weyl half-plane. Its equation and the right-current identity give both flat connections. Independent right gauges would also change the paired constant to BᵀCA. At a regular open rod the lower-left current is O(t); mere boundedness would leave an order-one error after dividing the last row. Fixing the physical exterior gauges and retaining the O(t) term resolves these objections. [Interior connection](real-flat-transport-construction.md) · [Short segments](real-rod-short-segments.md)
- **D2, established in the original native order (hand proof).** An unscaled rank-two node match loses the last row and cannot choose the correct transpose. Divide the positive frame's last row by u and the negative frame's by v on their different initial intervals. At u=v=ε their limits have lower entries +1 and −1, with the same physical potential b. In the boundary identity the two independent cross blocks give both Fᵢ₂=bᵢF₂₂ and F₂ᵢ=F₂₂bᵢ. This gives the Schur formula, F₂₂=−1/det H and symmetry, including for rotating solutions. The inverse prefix is ordered from the incident axis to the left end and the suffix from the incident axis to the right end. Clearing denominators continues matrix symmetry away from poles. The signature inequalities still refer to each physical rod. A genuine junction gives a physical one-sided determinant zero; the rational native entry itself can have a pole there. [LT (93)–(106), (119)–(131)](https://arxiv.org/pdf/2008.12761v2#page=21)

**Fresh recheck of the distinction between the two routes.** In the flat five-dimensional seed at positive \(k\) the two independently normalized frames can have different rank-two matrices at their common physical boundary point. Demanding their equality would already fail in flat space. Their conserved *cross-pairing* and the two divided last rows instead recover \(-L_a C^{-1}R_a^T\), with \(L_a=P_{a-1}^{-1}\cdots P_1^{-1}\) and \(R_a=P_a\cdots P_n\). Only the alternative complex construction uses equality of two branches of a single normalized wave. [LT (89), (104)–(106), (119), (196)–(202)](https://arxiv.org/pdf/2008.12761v2#page=35)
