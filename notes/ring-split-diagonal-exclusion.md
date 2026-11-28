# No balanced diagonal six-rod split at either spin

**Independently reviewed hand proof.** For signed mass-normalized boundary data, the six-rod order \(L,R,(1,1),H,(1,1),R\) cannot balance all three smooth ordinary corners at positive rod lengths. Independent axial sign changes, common time reversal and interval reversal give the same conclusion for the other diagonal orientation and for either side containing the singleton. This excludes the nonzero diagonal winding \(|b|=1\) on every primitive six-rod split diagram. The nonparallel higher windings and longer diagrams require other arguments.

Use \(s,l,h,e>0\), \(d=s+l, Y=d+h,W=e+h,Z=d+W\); \(P,r,q\) are the three balanced magnitudes. The outer readings are \(\beta=f_0^L,\alpha=-f_0^R\). The left time masses are \(E_0,V,X\) at \(0,s,d\), the right masses \(B,U\) at \(Y,Z\); their totals are \(E_L,E_R\), with \(E_L+E_R=1-h\). Write \(J=j_1+j_2,\ T\) for the exterior determinant, \(N=|J|/\sqrt T\). In the surviving orientation \(j_1>0>j_2\) and the [diagonal angular estimates](ring-split-diagonal-negative.md) give
\[
 J<0,\quad \tfrac12<z<1,\quad p=dP>\tfrac12,
 \quad \kappa_1=(l+h)r>YP-s^2/d .
\]
Here \(z=f_1^A/s\) on \(A=R\) in complement \(L\). The interior signed time amplitude \(\tau=f_0^A-\beta z\) satisfies \(\tau>z\), and \(V=\kappa_1\tau^2\), \(E_0=YP\beta^2\). The two exterior bounds give \(0<T<1-1/P<\beta^2\), \(\alpha^2>1\), and \(P>2,q>7, d>W\). [Two-corner time inequality](ring-arbitrary-interior-time.md) · [Split horizon and larger pressure](ring-native-time-moment.md)

## The first mixed pole requires one of two masses to be too large

Put \(a=s/d,\ w=1-z,\ m_0=YP|\beta|,\ m_s=\kappa_1\tau\). The native first mixed pole is
\[
 m_0=a(wj_1+|J|)+(1-a)w m_s .
\]
Since \(w<1/2<z<\tau\), \(w m_s=(w/\tau)V<V\). From \(E_R\ge U=Wq\alpha^2>7W\), the [third-moment spin bound](ring-exterior-third-moment.md) gives \(j_1^2\le E_R(E_R+W)<8 E_R^2/7\). Set \(K=15/14>\sqrt{8/7}\). Since \(T<1\), \(|J|\le N\), so the convex combination implies
\[
             m_0 < \max\{ V,\, KE_R/2+N\}.                       \tag{1}
\]
In fact both entries are too small. The [left repeated-horizon radical](ring-split-repeated-axis.md) gives \(N\le X+hC_L/2\) with \(C_L=1+E_0/Y+V/(l+h)\). Substituting \(X=1-h-E_R-E_0-V\),
\[
 KE_R/2+N < 1-cE_0-V/2-(1-K/2)E_R,\qquad c=1-h/(2Y).
\]
Also \(V<1-E_0-E_R\). On writing \(t=1/P\), we have \(m_0>p\sqrt{1-t}\), \(E_0>p(1-t)\). Moreover \(V>p(1-t)/4\): the interior comparison gives \(\kappa_1>p-s^2/d>p-d=p(1-t)\), and \(\tau>1/2\).

To bound \(E_R\), the third moment, \(|j_2|<2j_1\), \(h<1/50\), and \(e<W<E_R/7\) give
\[
 \frac{49}{50}<1-h<(2+e)E_R+3j_1^2<2E_R+\frac{25}{7}E_R^2.
\]
For the middle inequality use \(j_2^2-j_1^2=E_L+dE_0+lV-E_R-eU\), since the left correction is nonnegative and \(U\le E_R\). At \(E_R=31/100\) the last expression is below \(49/50\); hence \(E_R>31/100\). The left pressure yields another useful inequality,
\[
  p^2(1-t^2)=d+dB/Y+dU/Z>pt+31/200,
\]
since \(d/Z>1/2\). Finally \(h<d\) implies \(c>3/4\); also \(h<1/50\) and \(p>1/2\) give \(c>1-1/[2(1+25t)]\).

## The remaining scalar comparisons

It suffices to show both
\[
 \begin{aligned}
  p[\sqrt{1-t}+1-t]+31/100&>1,\\
  p[\sqrt{1-t}+(c+1/8)(1-t)]+(13/28)(31/100)&>1.
 \end{aligned}
\]
They give \(m_0>1-E_0-E_R\) and \(m_0>1-cE_0-V/2-(1-K/2)E_R\), contradicting (1).

Throughout \(0<t<1/2\) one has \(\sqrt{1-t}\ge1-3t/5\) by squaring. For \(t\le9/50\) use \(p>1/2\). The first lower bound then exceeds one even at \(t=9/50\). For the second, divide this range at \(1/10,7/50\), using \(c\ge3/4,6/7,8/9\) on the three successive intervals. After the linear square-root estimate the bounds decrease within each interval. At the three upper endpoints their margins above one are \(43/5600,97/4000,1417/252000\).

On \(9/50\le t\le1/2\) one has \(c\ge9/10\) and \(p>19/50+17t/25\). For the latter let \(f(t)=(1-t^2)(19/50+17t/25)^2-t(19/50+17t/25)-31/200\). The value and first derivative of \(f\) are negative at \(9/50\); all its quadratic and higher coefficients are negative. Thus \(f<0\) throughout this interval, while the pressure inequality places \(p\) above the positive root of the quadratic in \(p\). With this affine lower bound on \(p\), both target lower bounds are concave quadratics in \(t\). The first exceeds one at both endpoints. The second has margins \(25089/1750000\) and \(237/14000\), respectively. This finishes the diagonal exclusion.

The [checker](https://github.com/JamesBrofos/5d-vacuum-black-holes/blob/research-record/scripts/ring_split_diagonal_exclusion.py) evaluates every scalar endpoint exactly and independently tests the scalar implications over the reals. It also replays the time mass, pressure and mixed readings on rotating certified six-rod controls. The singly and doubly spinning balanced four-rod rings have no second left finite axis and satisfy their single ordinary balance. [Lean controls](../lean/VacuumBlackHoles/TwoSpinRingWitness.lean)
