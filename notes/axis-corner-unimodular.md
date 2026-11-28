# Arbitrary primitive rod vectors on the same side of the horizon

**Exact algebra, independently reviewed.** In \(L,H,A_1,\dots,A_k,R\), express the primitive finite rod vectors \(v_i\) in the normalized exterior basis \((R,L)\). Each finite axis may use any complementary vector \(u_i\) with \(\det(u_i,v_i)=\pm1\), as in (19), (44) of the 2020 paper. At every adjacent axis pair \(A,B\) the signed, symmetric matrix system gives
\[
 (-2r_A^+)(2r_B^-)=\det(v_A,v_B)^2 P(s),
 \qquad P(s)=1+1/s+j_2f_0^L/[s(h+s)],
\]
where \(s\) is the cumulative finite length at that corner. For a final vector \(v_k=(p,t)\) with \(pt\ne0\), write \(q=-2r_{A_k}^+,\ u=2r_R^-\). Then
\[
  \frac q u\ge \left(|p|+|t|\sqrt{\frac{h+s_k}{1+s_k}}\right)^2
       \ge (|p|+|t|\sqrt h)^2 .
\]
In particular a smooth final corner has \(|t|=1\), so joint balance requires \(p=0\). Both spins and arbitrary earlier primitive vectors are included. [Same-side determinant and normalization](six-rod-corner-products.md) · [Frame and index-two checks](https://github.com/JamesBrofos/5d-vacuum-black-holes/blob/research-record/scripts/axis_corner_unimodular.py)

## The change of axial frame

With \(L_i^{-1}=\operatorname{diag}(1,[u_i;v_i])\) in (44), write the spatial block of \(L_A^{-1}L_B\) as \([\alpha,\beta;\gamma,\delta]\). Its determinant is \(\pm1\). The second row expresses \(v_A=\gamma u_B+\delta v_B\); hence \(\gamma=\det(v_A,v_B)/\det(u_B,v_B)\). For \(T=L_A^{-1}X_A^{-1}X_BL_B\), the last row in the \(B\) frame is
\[
 (0,-\gamma/\tau,\ \delta+\gamma f_1^{B,-}/\tau),
 \qquad \tau=y-(h+s).
\]
Its determinant paired with the \(B\) axis row \((0,0,1)\) therefore has square \(\det(v_A,v_B)^2/\tau^2\). The spatial block of \(T\) has determinant \(\alpha\delta-\beta\gamma\), because the two triangular spectral blocks have the same spatial determinant. The spatial principal determinant is thus unchanged by the congruence. The regular mixed pairing and the mass-normalized right determinant follow from the transfer product exactly as in the [six-rod calculation](six-rod-corner-products.md). Arbitrary finite-axis transfers still fix the time column in the collected product, so the first-pole time skew also retains its form.

In the exterior Gram calculation the right auxiliary spatial row is \(L\) and the right axis row is \(R\). The final row is consequently \((0,-t/(y-Z),p+t f_1^R/(y-Z))\), \(Z=h+s_k\). The Gram determinant is \(-t^2/(y-Z)^2\). The finite time value remains \(t^2/(uq)=1/P(s_k)\). On subtracting the final residue, the moment matrix is now
\[
 (a,1,p)^T(a,1,p)+\operatorname{diag}(-1,-u,q-t^2),\qquad a=-f_0^R .
\]
The same one-negative-direction argument gives \((q-t^2)F\ge up^2\), \(F=1-u(1-a^2)\ge0\). The time-row argument gives \(V^2=1-a^2\ge(h+s_k)/(1+s_k)>0\). For \(p\ne0\), \(F>0\). On multiplying \(t^2/u+p^2/F-(|p|+|t|V)^2\) by \(uF\), one obtains \((|t|-uV(|p|+|t|V))^2\). This proves the bound. [Moment argument](five-rod-outer-gram.md)

## Changing the complement on the same rod

For old and new choices \(u'=a u+c v,\ v'=\eta v\), \(a,\eta=\pm1\), define \(D=\operatorname{diag}(1,[a,c;0,\eta])\), \(L'=L D^{-1}\). Put \(z_d=2z\) and choose a fixed reference \(z_*\) in doubled coordinates. At any endpoint on this rod the transformed potential pair
\[
 f'_0=\eta f_0,\qquad f'_1=a\eta f_1-\eta c(z_d-z_*)
\]
gives \(D^{-1}\widetilde X'(z,y)D=\widetilde X(z,y)N(y)\), where \(N=I+ac(1+y-z_*)e_2e_3^T\) in one-based adapted coordinates. This is direct multiplication of (93); \(N\) is independent of \(z\). Taking \(z_*\) to be the lower endpoint preserves the lower zero gauge on a finite axis. For a whole chain, the right multipliers \(N_i^{\rm raw}=L_iN_iL_i^{-1}\) cancel between neighboring transitions. The physical axial pairing is unchanged because the last row of \(D N^{-1}\) is \(\eta e_3^T\).

The exterior frames in (203)–(214) define the mass normalization and the displayed components of \(j_i,f_\mu^{L,R}\). One may also express these same normalized data in sheared exterior frames. When \(X'_a=X_a N_a^{\rm raw}\), the matrix between the two transfer products in (119) transforms as \(J'=(N_L^{\rm raw})^{-1}J(N_R^{\rm raw})^{-T}\), where \(J=C_0\) in the normalized chart. The exterior terms cancel in (119) and each rod matrix changes by the preceding congruence. This gives the same physical residues and bounds in those frames. In a sheared exterior chart, the transformed potential may grow linearly with \(z\); the canonical vanishing-at-infinity gauge applies in the normalized exterior frame.

## Exact controls

With \(L,H,(1,2),R\), choose \(u=(0,1)\) at the finite rod, \(h=1,d=5/3,\ f_1^A=-2/3\), and zero spins, velocities and time jumps. Equations (212),(214) give \(f_1^L=2(d+2f_1^A)\) and \(f_1^R=f_1^A\). All the skew entries and lower gauges vanish. The physical residues are \((-1/4,-1/2,1/2,5/2,-4,2/5)\), with the required endpoint and open-rod signs. The corner product \(32/5\) is four times \(P(d)=8/5\), and \(q/u=10>9\). This corner has lattice index two, demonstrating why the determinant square is necessary outside the smooth-corner class. The signed six-rod example has three unit determinants, and the four-rod winding-zero ring with \(p=0\) balances. [Exact checks](https://github.com/JamesBrofos/5d-vacuum-black-holes/blob/research-record/scripts/axis_corner_unimodular.py) · [Unit-index witness and ring](six-rod-corner-products.md)


## Arbitrary-list Lean lemmas

For an arbitrary list of preceding finite axes followed by a terminal one, the cleared original matrices now give the signed outer Gram moment, the terminal pressure product, and the time estimate ((h+s_k)/(1+s_k)≤1-(f_0^R)^2). The terminal ratio inequality above and the resulting zero-slope condition at a balanced terminal corner are also Lean theorems from the same original arbitrary-list data. [Terminal obstruction](../lean/VacuumBlackHoles/SameSideChainTerminal.lean)

The polynomial proof sums the simple-pole residues over the entire node set and isolates the terminal pole. [Gram moment](../lean/VacuumBlackHoles/SameSideChainMoments.lean) · [Terminal pressure](../lean/VacuumBlackHoles/SameSideChainPressure.lean) · [Time estimate](../lean/VacuumBlackHoles/SameSideChainTime.lean)
