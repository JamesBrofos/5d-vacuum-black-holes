# A split ring cannot have two finite axes on the smaller-pivot side

**Independently reviewed hand proof with exact polynomial checks.** Consider the signed, mass-normalized, single nondegenerate horizon system with positive rod lengths, primitive generators in the asymptotically flat angular basis and smooth ordinary lattice junctions. If the horizon-adjacent directions are parallel, both exterior lists are populated and all ordinary corners balance, the side with smaller exterior doubled residue cannot have exactly two finite axes. The opposite list is arbitrary. In particular no seven-rod ring with two axes on each side balances, for either spin, any winding or any positive horizon length. The assertion concerns the ordering by exterior residue; reversing the axis labels covers either displayed placement. [Exterior ordering](split-ring-outer-corners.md)

Orient the smaller-pivot side to the left. Its two finite axes must be \(A=R=(1,0),D=(b,1)\); orient the physical axes and spins so \(b>0,j_1>0>j_2\). The coordinate horizon is already excluded. The exterior pivot magnitudes are \(P<q-1,\ q>7\); the right terminal time reading \(\alpha=-f_0^R\) is positive with \(\alpha^2>1\). Let \(r>P\) be the other left ordinary magnitude, \(s,l\) its two lengths, \(h>0\) the horizon length and \(e\) the total right length. Set \(d=s+l,\ Y=d+h,\ W=e+h,\ Z=d+W,\ z=f_1^A/s\) in the complement \(L\) on \(A\), and \(\tau=f_0^A-\beta z,\ \beta=f_0^L\). The three-axis contraction at the horizon endpoints works with every opposite list. Thus when \(|z|<1\), necessarily \(b=1\) and \(1/2<z<1\). [General doubleton kernel and spin signs](ring-doubleton-affine-time.md) · [Spin direction](ring-split-spin-cancellation.md)

## The two time readings with additional opposite poles

Suppose first \(\tau^2>1\), which holds for every \(|z|\ge1\). Write \(E_0,V,X\) for the left masses at \(0,s,d\), \(B,U\) for the right masses at \(Y,Z\), and \(R_*\) for the sum of the remaining right ordinary masses. Put
\[
 m_s=(l+h)r\tau,\quad v=|m_s|,\quad u=Wq\alpha,\quad
 x=\sqrt{B+R_*},\quad y=\sqrt X,\quad \lambda=l/(l+W).
\]
Here \(V>v,\ U>u\). The mass normalization gives \(E_0<1-u-v\) and \(u,v>0\). The two balanced inner pressure estimates are
\[
 [(l+h)r]^2>B+\lambda(U+R_*),\qquad (Wq)^2>X+(1-\lambda)V .
\]
Indeed the left pressure multiplies any ordinary right mass at \(w\) by \((l+h)^2/[l(w-s)]\ge l/(l+W)\), and its horizon mass by \((l+h)/l>1\). The terminal right pressure uses the full length \(e\) from the horizon to \(Z\), regardless of intervening axes. Consequently
\[
 v^2>B+\lambda(u+R_*),\quad u^2>X+(1-\lambda)v,\quad y<u.
                                                                    \tag{1}
\]

To control the two spin differences, use the [weighted angular relation](ring-split-lattice-moments.md) on the pair \(A-R\). At zero the inward difference is \((P-1)/\sqrt P\). At \(s\) the two squares have magnitudes \(r,z^2/r\). The latter holds for an arbitrary opposite chain: the mixed \((D,R)\) moment is supported only at \(0,s\) and gives the lower \(R\) amplitude there as \(z/\sqrt r\). The [right exterior angular norm](ring-interior-split.md) gives \(z^2/r<1\). At a right ordinary node let \(a_w,c_w\) be the upper \(A\) and lower \(R\) amplitudes, respectively. The finite-axis Gram identity gives \(\sum_{w>Y}a_w^2\le P-1\), and \(c_Z^2=q>P-1\). Thus, for either \(y_*=d,Y\),
\[
 (Z-y_*)q-\sum_{w>Y}(w-y_*)a_w^2>0.
\]
Together with \(r-z^2/r>0\), this shows that the \(d\)-weighted endpoint identity bounds \(hR_Y^2+\sum_{Y<w<Z}(w-d)c_w^2\) above by \(d(P-1)^2/P\). The \(Y\)-weighted identity bounds \(h A_d^2\) above by \(Y(P-1)^2/P\). Both are strictly smaller than \(E_0=YP\beta^2\). Here \(R_Y\) and \(A_d\) are the appropriate horizon angular amplitudes; the other horizon squares are nonnegative. The left finite-axis spin moment gives \((j_1-m_s)^2=XhA_d^2\). The right exterior spin moment expresses \(j_1-u\) as the signed sum of the time/angular products at \(Y\) and the interior right nodes. Cauchy–Schwarz with their distance weights gives
\[
 |j_1-m_s|\le y\sqrt{E_0},\qquad |j_1-u|\le x\sqrt{E_0}.
\]
These undivided relations include vanishing horizon time masses. If \(u=v\) the contradiction follows below directly from (1). Otherwise the triangle inequality yields
\[
                    (u-v)^2<(1-u-v)(x+y)^2.                       \tag{2}
\]
[Finite-axis spin identity](ring-finite-axis-spin.md) · [Native left two-row Gram budget](ring-split-two-angular-spin-budget.md)

There is a stronger one-sided estimate on \(u-j_1\). The [shifted right exterior time](ring-split-spin-cancellation.md) gives \(E_R-\alpha j_1\le\sqrt{e(B+R_*)}\), where \(E_R=U+B+R_*\). Since \(U=\alpha u\), completing the square in \(x=\sqrt{B+R_*}\) gives
\[
             u-j_1\le e/(4\alpha)<u^2/4.                         \tag{3}
\]
Indeed the terminal pressure implies \(e<(Wq)^2\), and \(\alpha>1\). This estimate holds even when the interior opposite time readings have opposing signs.

## Scalar contradiction when the inner reading is at least the terminal one

Let \(D=v^3+u^3-uv\). Eliminate \(\lambda\) from (1), using \(x^2=B+R_*\). Multiplying the first inequality by \(v\), the second by \(u+R_*\), and adding gives
\[
 v x^2+u y^2<D+R_*(u^2-y^2).
\]
As \(0\le R_*\le x^2\) and \(y<u\), necessarily
\[
                (v-u^2+y^2)x^2+u y^2<D.                          \tag{4}
\]
If \(v=u\), then \(2u<1\), the right side is negative, and \(v-u^2>0\). Now suppose \(v>u\). Then \(x<v\): otherwise (4) implies \(u(r_0+v)>1\) with \(r_0=u/v\), while \(u<1/2\) and \(r_0,v<1\).

Use \(r_0=u/v,\ k=x/v,\ q_0=y/u\), all in \([0,1]\). Set \(C=(k+r_0q_0)^2,\ D_0=C-(1-r_0)^2,\ H=(1+r_0)C\). Inequality (2) requires \(0<v<D_0/H\), so \(H,D_0>0\). Equation (4) requires
\[
 v[1-k^2+r_0^3(1-q_0^2)]+v^2 k^2r_0^2(1-q_0^2)>r_0.
\]
The left side increases with \(v\). But the polynomial
\[
 r_0 H^2-D_0H[1-k^2+r_0^3(1-q_0^2)]-D_0^2 k^2r_0^2(1-q_0^2)
\]
is nonnegative on the entire unit cube, reversing this inequality even at \(v=D_0/H\). The [checker](https://github.com/JamesBrofos/5d-vacuum-black-holes/blob/research-record/scripts/ring_doubleton_classification.py) converts the power coefficients to the Bernstein basis of degrees \((8,6,6)\). It splits \(r_0\) at \(1/2\), then splits the lower half in \(k\) at \(1/2\). All coefficients on all three boxes are nonnegative; the smallest strictly positive coefficients are \(1/1680,1/288,1/504\) on the two lower halves and the upper box respectively.

## Scalar contradiction when the terminal reading is larger

Now set \(r_0=v/u<1\). If \(r_0\le7/10\), use \(\lambda<v^2/u\) from (1) to obtain \(y^2<u^2-v+v^3/u\). By (3) and the bound for \(j_1-m_s\),
\[
 1-r_0 < u/4+\sqrt{[1-u(1+r_0)]\,[1-r_0/u+r_0^3]} .
\]
Yet \(1-r_0-u/4>0\) and the polynomial
\[
 u(1-r_0-u/4)^2-[1-u(1+r_0)]\,[u(1+r_0^3)-r_0]
\]
is nonnegative throughout \(0\le u\le1,\ 0\le r_0\le7/10\). Its bidegree is \((3,4)\); six rational Bernstein boxes suffice, at depth at most five. The check uses exact integer and rational arithmetic, and only nonnegativity is needed.

If \(7/10\le r_0<1\), then \(u<1/(1+r_0)\le10/17\) and \(r_0-u>1/9\). Equation (4) implies \((v-u^2)x^2+u y^2<D\), hence \(D>0\) and \(u>r_0/(1+r_0^3)\ge1/2\). For the last bound use \((1-r_0)(r_0^2+r_0-1)\ge0\). Put \(S=1-(1+r_0)u\) and \(H_0=1-r_0+r_0^2\ge3/4\). Since \(D/u^2=(1-r_0)^2-H_0 S\), Cauchy on the ellipse gives
\[
 S(x+y)^2<\frac{S D}{u}\left(1+\frac1{r_0-u}\right)
 \le\frac{u(1-r_0)^4}{4H_0}\left(1+\frac1{r_0-u}\right)
 <u^2(1-r_0)^2 .
\]
The last step uses \((1-r_0)^2(1+1/(r_0-u))< (3/10)^2\cdot10<4H_0u\). This contradicts (2).

## The remaining small diagonal jump

It remains to consider \(1/2<z<1,\ b=1\) when \(\tau^2\le1\). The [two-corner inequalities](ring-arbitrary-interior-time.md) imply \(\tau^2\ge1+1/(P-1)-P/r\), so \(P>2\). The earlier positive diagonal argument applies here with the entire opposite time mass \(E=E_R\). We spell out its dependence on the opposite list.

Set \(p=dP,\ t=1/P,\ a=s/d,\ w=1-z<1/2,\ m_0=YP|\beta|\). The two end pressures give \(p^2(1+W/d)>E+Z\) and \(p^2(1+W/d)[1+(W/d)(q/P)^2]>1\). Also \(U>Wq\), and the third moment with \(|j_2|<2j_1\) gives \(E+Z>1/3\). Every step of the [pressure proof of \(p>1/2\)](ring-split-diagonal-negative.md) uses only these bounds and the total masses; in its third moment replace the opposite correction by its upper bound \(eE\). The same adjusted moment and \(W<E/7\) give \(E>31/100\). The angular Cauchy bound also remains \(j_1^2\le E(E+W)\). The spin order gives \(J=j_1+j_2<0\), and \(P>2\) gives \(\beta<0\) by the exterior sign inequality. [All-count spin order](ring-split-spin-order.md)

In the first left mixed moment, \(m_0=a(wj_1+|J|)+(1-a)w m_s\); the two-corner Schur sign gives \(m_s>0\). The corner pressure and horizon budget imply \(m_0>|J|\) for every populated opposite list since \(Y/Z>1/2\). Cauchy on \(a j_1+(1-a)m_s\) gives the strict upper bound \(2m_0\sqrt{1-a+a^2}\), using \(lr<dP,\ E+V<1,\ (E+W)/(YP)^2<2,\ (l+h)P/(YP)^2<2\) and \(\beta^2>1/2\). Hence \(1<2w\sqrt{1-a+a^2}+a\). The local three-row contraction has \(\Phi(d,Y)\ge0\) because every extra ordinary term on the opposite list contributes a nonnegative square at these arguments. If \((l+h)r\le YP-s^2/d\), then this contraction yields \(w(2-w)\le(1-a)(1-w^2)\), so \(w\le(1-a)/(1+\sqrt{1-a+a^2})\), a contradiction. Consequently \(V=(l+h)r\tau^2>p(1-t)/4\).

Now the [diagonal mass comparison](ring-split-diagonal-exclusion.md) applies exactly with this \(E\). Specifically \(E_0>p(1-t)\), \(m_0>p\sqrt{1-t}\), \(V>p(1-t)/4\), and \(w m_s<V\). The mixed moment gives \(m_0<\max(V,15E/28+N)\), where \(N=|J|/\sqrt{T}\) for the common determinant. The **left** horizon radical bounds the second entry by \(1-[1-h/(2Y)]E_0-V/2-(13/28)E\). The first entry is below \(1-E_0-E\). The left pressure gives \(p^2(1-t^2)>pt+31/200\), since all opposite mass denominators are at most \(Z<2d\). These are precisely the scalar hypotheses in the cited proof, whose rational endpoint comparisons put both entries strictly below \(m_0\). This finishes the arbitrary-list extension.

The [checker](https://github.com/JamesBrofos/5d-vacuum-black-holes/blob/research-record/scripts/ring_doubleton_classification.py) replays the two full weighted endpoint identities, both pressure inequalities, the right shifted-time estimate and the undivided horizon differences on four signed rotating seven-rod controls, including exact cancellation, and the weighted identities on an exact eight-rod control with three right axes. Both standard four-rod balanced controls have only one ordinary pole.

A separate review computed all 1,323 trivariate and 120 bivariate Bernstein coefficients directly from the affine monomials, recovered the three quoted minima, and checked the final ellipse range by exact real arithmetic. The eight-rod control has distinct nonzero angular readings at both interior opposite poles.
