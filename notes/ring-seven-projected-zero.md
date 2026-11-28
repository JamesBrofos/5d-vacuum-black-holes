# No balanced two-plus-two ring at zero projected angular momentum

**Independently reviewed hand proof.** In a primitive, signed, single-horizon ring with two finite axes on each side, positive horizon and axis lengths, and smooth ordinary corners, full balance requires nonzero projected spin \(J=v_H\cdot j\). The proof allows both spins, all integral winding and either relative sign of the two outer finite axes.

Choose the smaller outer pivot on the left. A horizon direction parallel to an exterior axis or a vanishing asymptotic spin is already excluded. The first finite axis is \(A=R=(1,0)\), and the two horizon neighbors are \(D=E=(b,1)\) after reversible choices of generator and angular signs. The other right finite axis is \((c,1)\), where \(|b-c|=1\). Normalize \(b\ge1\) and \(j_1>0\). At \(J=0\) the two spins are \((\sigma,-b\sigma)\) with \(\sigma>0\). The [strict outer spin order](ring-split-spin-order.md) excludes \(b=1\). Assume \(b\ge2\). Write the ordinary nodes as \(0,s,w,Z\) in that order, with the horizon \((d,Y)\) between \(s,w\), and put \(l=d-s, h=Y-d, W=Z-d\). Use \(P,r,r',q\) for the balanced doubled pivots at those four ordinary nodes; in particular \(q>P+1\), \(r'>q>7\).

Let \(E_0,V\) be the two left and \(R_*,U\) the two right exterior time masses, listing each side from left to right. The time masses at \(d,Y\) vanish under exact cancellation. Put \(v=\sigma\), \(u=|Wq\alpha|\) with \(\alpha=-f_0^R\), and \(\lambda=l/(l+W)\). Both \(u,v\) are positive. At the left inner node \(|\tau_L|=V/v\), at the right inner node \(|\tau_R|=R_*/v\), by the [native horizon projection](ring-split-inner-spin-product.md). The left two-corner Schur bound gives \(|\tau_L|>|z_L|\) with first spatial jump \(z_L=f_1^A/s\). At zero projected spin \(0<z_L<b\); the three-row angular inequality at the horizon excludes \(z_L<1\) for \(b\ge2\). Hence \(V>v\) and the [inner time product](ring-split-inner-spin-product.md) implies \(|\tau_R|<1\), thus \(0<R_*<v\). On the right \(\alpha^2>1\), so \(U>u\).

The pressures at \(s,Z\) respectively give
\[
             v^2>\lambda(u+R_*),\qquad u^2>(1-\lambda)v.              \tag{1}
\]
Indeed \((l+h)^2 r^2>\lambda(U+R_*)\), because both opposite atom distances from \(s\) are at most \(l+W\), and \(v=(l+h)r|\tau_L|\). At the outer right node its pressure retains \(V/(Z-s)\), giving \((Wq)^2>(1-\lambda)V\). [Arbitrary-list corner pressures](general-corner-products.md)

The two angular rows on the first finite axis \(A\) and on the right exterior have the same physical direction. Their difference therefore has both zeroth and first residue moment zero. Denote their upper and lower real amplitudes at a right ordinary node \(x\) by \(A_x,R_x\), respectively. At zero the squared difference is \((P-1)^2/P\); the first finite pivot has amplitude \(\sqrt P\) and its cross reading with the right exterior is one. At \(s\) the upper finite-axis square is \(r\) and the right exterior lower square \(R_s^2<1\) by its remote Gram budget. The first finite axis has \(\sum_{x=w,Z}A_x^2\le P-1\); both ordinary right time readings are zero on the left time row, so their squares remain in its minimized angular budget. At \(Z\) the outer right square is \(R_Z^2=q\). Weighting the vanishing moments by \(x-d\) now gives
\[
 d(P-1)^2/P
 =l(r-R_s^2)+\sum_{x=w,Z}(x-d)(R_x^2-A_x^2)+h(F_Y(A,A)+F_Y(R,R)).
\]
Both terms at \(Y\) are nonnegative and the cross term is zero at that separating node. The full negative right contribution is at most \(W(P-1)<Wq\), so \((w-d)R_w^2<d(P-1)^2/P<E_0\). In the last step \(E_0=YP\beta^2\) with \(\beta^2\ge1-1/P\). At exact cancellation the right exterior spin is the sum of its ordinary time/angle products at \(w,Z\). Hence \((\sigma-Wq\alpha)^2=R_*(w-d)R_w^2\). Since \(E_0+V+R_*+U=1-h\), the triangle inequality gives
\[
                     (u-v)^2<R_*(1-u-v-R_*).                         \tag{2}
\]
[Angular lattice moments](ring-split-lattice-moments.md) · [First finite-axis Gram budget](ring-finite-axis-spin.md) · [Native tests at both right turns](https://github.com/JamesBrofos/5d-vacuum-black-holes/blob/research-record/scripts/ring_seven_projected_zero.py)

There is a second upper bound on this same difference. In the reflected right chart let \(z_R\) be the first normalized spatial jump in the exterior complementary frame. The outer finite rod has physical spin \((c-b)\sigma=\pm\sigma\). With just two right finite axes, its only time/angle moment comes from the inner ordinary node, because the horizon weight vanishes. The reflected exterior angular row has amplitude \(-z_R\sqrt{r'}\) there, so \(|\sigma-Wq\alpha|=|z_R|\sigma\). The two-corner Schur bound at this outer winding is \(z_R^2\le\tau_R^2+1/r'-(1+c z_R)^2/(q-1)\). It follows that
\[
                     (u-v)^2 < R_*^2+v^2/7 .                         \tag{3}
\]
[Two-corner Schur bound for any outer winding](ring-arbitrary-interior-time.md)

To finish set \(t=u/v>0\), \(k=R_*/v\in(0,1)\), \(x=t-1\). Eliminating \(\lambda\) from (1) gives \(v>(t+k)/[1+t^2(t+k)]\). Equation (2) instead gives \(v<k/[x^2+k(t+1+k)]\). After cross multiplication these would require
\[
       k^2(k+2-x^2)+(1-k)t x^2<0.
\]
Both terms are nonnegative, and the first is strictly positive: (3) gives \(x^2<k^2+1/7<k+2\). This excludes every winding. The proof uses two ordinary nodes on each side; neither balanced four-rod control has them. [Signed primitive Lean control](../lean/VacuumBlackHoles/SplitRingWitness.lean) · [Balanced two-spin Lean control](../lean/VacuumBlackHoles/TwoSpinRingWitness.lean)
