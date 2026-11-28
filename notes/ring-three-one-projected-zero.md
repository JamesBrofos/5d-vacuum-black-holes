# The three-plus-one split at zero projected momentum

**Independently reviewed hand proof.** Assume the regular primitive lattice, positive lengths, a signed index-zero diagram and full ordinary balance. Put three finite axes on the left and one on the right. At zero projected momentum the only possible winding/turn pair is
\[
       L,\ R,\ (1,1),\ (2,1),\ H,\ (2,1),\ R ,
\]
up to reflection and generator and coordinate signs, and on this exceptional pair the first inner time ratio must have magnitude below one. The statement is at positive horizon length and allows both spins. It excludes all other three-plus-one layouts at exact cancellation.

The noncoordinate nature of the horizon generator and the two balanced exterior corners force the smaller outer pivot \(P\) to lie on the three-axis side, whose first finite generator is \(A=R\). Orient the common horizon generator as \(D=(b,1)\), with \(b\ge1\); the next-after-\(A\) axis is \(B=(c,1)\), with \(|c-b|=1\). Write the two spins as \((\sigma,-b\sigma)\), \(\sigma>0\). The [strict spin order](ring-split-spin-order.md) already excludes winding one. Assume \(b\ge2\). The four ordinary nodes are \(0,s,t,Z\) with horizon \((d,Y)\) between \(t,Z\). Put \(l=d-s\), \(W=Z-d\), \(\lambda=l/(l+W)\). Let \(P,r,r',q\) be the balanced doubled pivots at the four ordinary nodes. The left time masses in order are \(E_0,V,T\), and the right time mass is \(U\) at the singleton outer node. Both horizon time masses vanish.

Normalize the left first angular jump as \(z=f_1^A/s\), \(\beta=f_0^L\), \(\tau=f_0^A-\beta z\). The strict two-corner estimate gives \(\tau^2>z^2\). The three-row spatial inequality evaluated at \(d,Y\) gives \(|z|\ge1\) whenever \(c\ge2\); the proof drops all later upper derivative squares, whose signs are the same even at a left ordinary node between \(s\) and \(d\). Indeed if \(|z|<1\), then \(|c-z|<|z|\), since \(lr<dP\). [Three-row inequality with all remote nodes](ring-finite-axis-spin.md) · [Two-corner estimate](ring-arbitrary-interior-time.md)

We show that \(|\tau|\ge1\) cannot occur, which will prove the assertion. Use \(u=\sigma\) and \(v=|(Y-s)r\tau|\). The right singleton gives \(u=|Wq\alpha|\) and \(U>u\) since \(\alpha^2>1\); on the left \(V\ge v\). At \(t\) the spin of \(B\) is \((c-b)\sigma=\pm u\), and its finite-axis spin moment receives only the \(t\) time/angle product. The absolute inner time-pivot ratio is \(T/u\). By the [inner time product](ring-split-inner-spin-product.md) with right ratio \(|\alpha|>1\), one has \(0<T/u<1\). The two outer-versus-inner pressure bounds are
\[
                     v^2>\lambda u,\qquad u^2>(1-\lambda)(v+T).
\]
The first retains \(U\) in the pressure at \(s\), and the second retains both \(V,T\) in the pressure at \(Z\), using \(Z-t<Z-s=l+W\).

At \(t\) write \(y\) for the signed upper angular reading of \(A\) divided by that of \(B\). Then the time moment on \(A\) gives \((u-v)^2\le y^2 u^2\), since its two ordinary mixed contributions have magnitudes \(v\) and \(|y|u\). The [finite-axis angular Gram budget](ring-finite-axis-spin.md) for \(A\) has total \(P-1\). The early time pivot and the \(t\) node alone give, for the minimizer \(a\), \((1+P\beta^2)a^2+r'(y-a\tau_t)^2\le P-1\), with \(|\tau_t|=T/u\). Cauchy–Schwarz on \(y=a\tau_t+(y-a\tau_t)\) yields
\[
    y^2\le(P-1)\left[\frac{(T/u)^2}{1+P\beta^2}+\frac1{r'}\right]<
                    (T/u)^2+1 .
\]
Here \(r'>P\) by pressure monotonicity and \(P\beta^2>P-1\).

A second bound comes from the \(Y\)-weighted moment of the repeated pair \(A,R\). At \(0\) its squared difference is \((P-1)^2/P\). For the two further left ordinary nodes \(s,t\) let \(A_i,R_i\) be the upper and lower angular amplitudes on the respective rows. Their terms on the cost side of the moment are \((Y-i)(A_i^2-R_i^2)\). As \(A_s^2=r>1\) and the right exterior angular budget gives \(R_s^2+R_t^2<1\), these terms exceed \((Y-t)A_t^2\). At \(Z\) the cost is \((Z-Y)(q-A_Z^2)>0\) because \(A_Z^2\le P-1<q\). The horizon cost at \(d\) is nonnegative. Consequently \((Y-t)A_t^2<Y(P-1)^2/P<E_0\). The \(t\) contribution to the spin on \(A\) has square \(T(Y-t)A_t^2\). The total positive-mass bound gives \((u-v)^2<T(1-u-v-T)\). [Angular lattice moments](ring-split-lattice-moments.md) · [Native controls at three turn and winding choices](https://github.com/JamesBrofos/5d-vacuum-black-holes/blob/research-record/scripts/ring_three_one_projected_zero.py)

Now use the [two-plus-two scalar comparison](ring-seven-projected-zero.md), interchanging the names of the two effective spins and replacing \(\lambda\) by \(1-\lambda\). In its normalized notation take \(k=T/u<1\), \(x=v/u-1\). The bound just proved gives \(x^2<1+k^2<k+2\); the same factored polynomial rules out the data. Hence \(|\tau|<1\), which requires \(c=1,b=2\). In this case the [two-corner determinant bound](ring-arbitrary-interior-time.md) even gives \(\tau^2\ge1+1/(P-1)-P/r>1\) if \(P\le2\). The exceptional chart therefore also needs \(P>2\) and \(1/2<z<1\). The two balanced four-rod controls do not contain the two left mixed poles. [Lean primitive signed control](../lean/VacuumBlackHoles/PrimitiveRingChainWitness.lean) · [Balanced two-spin Lean control](../lean/VacuumBlackHoles/TwoSpinRingWitness.lean)

Independent original-matrix tests also recovered the two signed angular moments and individual residue signs on a winding-four control after generator and complement changes.
