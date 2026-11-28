# The two distant angular readings and the sign of the first jump

**Independently reviewed hand proof.** In a smooth split diagram orient the first and last finite axes as \(A=(1,a),E=(b,1)\). Use leftmost coordinate zero, rightmost coordinate \(Z\), and let \(f_1^L,f_1^R\) be the two native exterior angular potentials in the standard adapted exterior frames. Define \(C=(f_1^L-f_1^R)/Z\). At the exterior ordinary nodes, the native mixed residue satisfies
\[
  \operatorname{Res}_0(A,E)=b+C,\qquad -\operatorname{Res}_Z(A,E)=a+C.
\]
This applies with arbitrarily many other axes, either spin, and unequal conical slopes. In particular the previously unmeasured cross reading \(c\) in the six-rod spatial kernel is fixed directly by the native exterior potentials.

At \(Z\), in physical \((t,R,L)\) coordinates the upper left-exterior residue has rank one with zero time component. Write its column as \((0,v_R,v_L)\). The lower right-exterior residue has column proportional to \((f_0^R,1,f_1^R)\). From \(F_R=C_0 F^{-1}C_0\), \(C_0=\operatorname{diag}(-1,1,-1)\), their columns are orthogonal under \(C_0\): the double-pole term in \(F C_0 F_R\) vanishes. Thus \(v_R=f_1^R v_L\). In the exterior reference the transported row of \(A\) is \((0,-1/y,a+f_1^L/y)\). At \(Z\) its projection is \((a+C)v_L\); the mixed upper \((L,E)\) residue there is \(-1\) by the unit terminal corner. This proves the second formula. The only poles of \((A,E)\) are zero and \(Z\), since all other nodes separate the rods. Its first coefficient at infinity is \(b-a\), giving the first formula. [Native exterior Gram and cofactor](ring-exterior-duality.md) · [Transport of the first finite axis](split-ring-outer-corners.md)

## A six-rod expression using the measured spins

On the six-rod order \(L,R,(b,1),H,(b,1),R\) use \(s,l,h,e,d,Y,W,P,r,q,z,\beta,\alpha,\tau\) as in the [seven-scalar reconstruction](ring-split-time-reconstruction.md). Set \(J=bj_1+j_2\), and use the signed readings \(m_s=j_1+f_1^D J/l,\ m_Z=j_1+f_1^E J/e\). The mass normalization and angular jumps imply, without divisions by \(J\),
\[
 J(Zc+sz)=(j_1+bj_2)(l+e+h-1)+(b^2-1)(l m_s+e m_Z)
             +(j_1^2-j_2^2)(\alpha+f_0^A-b\beta).
\]
Indeed summing the original finite and horizon transfer columns gives \(Zc=-sz+b(l+e)+(b^2-1)(f_1^D+f_1^E)-j_1\omega_2-j_2\omega_1\). Substitute \(\omega_1-b\omega_2=\alpha+f_0^A-b\beta\) and \(\omega\cdot j=1-h\). At \(b^2=1\) the direct identity even on \(J=0\) is
\[
 Zc+sz=b[l+e+h-1+(j_1-bj_2)(\alpha+f_0^A-b\beta)].
\]
These fixed remote readings may be substituted in both [horizon angular energies](ring-split-horizon-energy.md).

## A finite-length obstruction on one of the diagonal spin sectors

Assume full balance and orient spins and lattice coordinates so \(b>0,\ j_1>0,\ j_2<0,\ \alpha>0,\ \beta<0\). This follows from [spin cancellation](ring-split-spin-cancellation.md), [exterior readings](ring-split-spin-sign.md) and sign reversals. Then:

* \(z<b\). For \(z<0\) one also has \(l|m_s|<s j_1\).
* For \(b=1\) the only possible ranges are \(z<-1\), or \(1/2<z<1\) and \(|j_2|>j_1\). In particular the full diagonal sector \(z>0\), \(j_1\ge |j_2|\) is excluded at every positive horizon length.

For the first assertion use a bound valid for every balanced split with \(Y/Z\ge1/2\). Write \(E_R\) for the right distance-weighted time mass, \(N=|J|/\sqrt T\), and \(T\) for the exterior determinant. The left corner pressure gives \((YP)^2\ge(Y/Z)(Z+E_R)\) by retaining the right mass with denominators at most \(Z\) and using \(Y>d\). The [repeated-row budget](ring-split-repeated-axis.md) gives \(E_R+h\ge N\), \(N\le1/2\). Also \(\beta^2\ge1-1/P>T\), by the reflected strict exterior determinant estimate. Thus
\[
                YP|\beta|>|J|.
\]
This includes \(J=0\) since the left side is positive. On the remaining six-rod chart the larger-residue singleton gives \(d>W\), hence \(Y/Z>1/2\). The native mixed reading at zero gives
\[
       (b-z)(s j_1+l m_s)=sJ+dYP|\beta|>0 .
\]
The [two-corner time estimate](ring-arbitrary-interior-time.md) shows that \(\tau,z\) have the same sign, and \(m_s=(l+h)r\tau\). For positive \(z\) the sum in parentheses is positive, forcing \(z<b\). For negative \(z\), \(b-z>0\) and the asserted strict bound follows. At \(b=1\) the [three-row spatial kernel](ring-split-six-kernel.md) also excludes \(-1\le z\le1/2\), including \(z=-1\) because its isolated distant square would require \(1-(1-z)^2\ge0\).

Now suppose \(b=1,\ z>0,\ j_1\ge|j_2|\). Write \(V\) for the left time mass at \(s\) and \(U\) for the right mass at \(Z\). The third time moment yields
\[
 E_R+eU\ge E_L,\qquad E_R\ge(1-h)/(2+e),\qquad E_R+Z>1/2.
\]
The last inequality uses \(Z>e+h\). Hence \(YP>1/2\) from the left pressure. Since \(lr<dP\) by strict monotonicity of length times balanced pressure magnitude, and \(j_1^2\le E_R(E_R+W)\) by the exterior spin bound, Cauchy gives
\[
 \left(\frac{s j_1+l m_s}{d}\right)^2 \le (E_R+V)
   \left[ (s/d)^2(E_R+W)+(l/d)(l+h)P\right].
\]
Indeed \(m_s^2=(l+h)r V\). Here \((E_R+W)/(YP)^2<2\), because \(W<Z\) and \(Y/Z>1/2\); also \((l+h)P/(YP)^2<2\) since \(l+h<Y\) and \(YP>1/2\). Because \((s/d)^2+l/d<1\) and \(E_R+V<1\), the right side is below \(2(YP)^2\). On the diagonal path \(P>2\) by the [solitary-axis pressure theorem](ring-split-repeated-axis.md), so \(2(YP)^2<4(YP\beta)^2\). We have shown \(s j_1+l m_s<2dYP|\beta|\), whereas the left mixed reading and \(J\ge0\), \(1-z<1/2\) imply the strict reverse. Thus \(J<0\) on the positive-jump branch. The negative-jump branch and the positive-jump branch with larger second spin require further conditions.

The [checker](https://github.com/JamesBrofos/5d-vacuum-black-holes/blob/research-record/scripts/ring_split_far_cross.py) tests both exterior readings and the signed spin expressions in the original frames, as well as the scalar comparisons, on exact and interval-certified controls. Both balanced four-rod rings lack the two distinct exterior-adjacent finite rods that the argument uses. [Lean controls](../lean/VacuumBlackHoles/TwoSpinRingWitness.lean)
