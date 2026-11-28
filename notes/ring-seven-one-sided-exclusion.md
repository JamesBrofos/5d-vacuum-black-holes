# No balanced one-sided seven-rod ring

In signed symmetric data with a single nondegenerate horizon, four finite axes on one side, primitive axis directions, and unit lattice determinants at ordinary corners, a horizon of index zero cannot have every ordinary corner balanced. Both angular momenta are allowed. Reversal exchanges the two asymptotic circles. The strict estimates apply to positive rod lengths, throughout the two-spin range including arbitrarily small positive horizon length. The genuine four-rod ring has no pair of distinct first finite axes and no such angular contraction.

The lattice and pressure results force the ordered finite axes, after an angular reflection and orientation, to be \(A=L,C=L+cD,D=(1,1),E=L\), with \(c\in\{-1,1\}\). Indeed the first ordinary lattice junction gives \(|(v_C)_R|=1\), and the last two balanced corners require \(D=(1,1), E=L\). Smoothness between \(C,D\) permits the displayed orientation. Use lengths \(d,a,b,e\) in order, \(x=d+a,s=x+b,S=s+e\), and \(X_1=h+d,X=h+x,Y=h+s,Z=h+S\). Write \(p_1=\sqrt{P(d)},p=\sqrt{P(x)},r=\sqrt{P(s)},q=\sqrt{P(S)}\); in particular \(p>q>2\). The canonical complementary rows on \(C,D,E\) are \(L,L,R\). Put \(u=f_1^C/a,t=f_1^D/b,z=f_1^E/e\in(1/2,1)\), and
\[
              K=e[1+(1-z)t]/(b+e).
\]
The [global negative-prefix theorem](ring-prefix-sign-obstruction.md) requires \(G+qM<0\). Its exact value from the seven-rod spatial transfers is
\[
 a[1+(1+c)u]+b(1+t)+xp t^2+dE_1^2+qdG_0-qaKu ,
 \tag{1}
\]
where \(E_1^2\ge0\) and \(G_0>0\). The penultimate kernel at \((h,Y)\) gives \(t>-2\) in either winding and \(t>-1/2\) if \(c=1\). It also gives the useful positive remainder \(b(1+t)+xp t^2\ge b/8+xp t^2/2\); the elementary proof uses \(xp\ge b(-1-2t)\) if \(t<-1/2\). In particular \(K>0\). [Local residue calculation](ring-collapsing-interior-axis.md) · [Native seven-rod transfer formulas](https://github.com/JamesBrofos/5d-vacuum-black-holes/blob/research-record/scripts/ring_seven_prefix_exclusion.py)

For \(u\le0,c=-1\), (1) is positive term by term after combining the middle time-independent quadratic. For \(u\le0,c=1\), the first-pole tail bound \(u^2<(h+x)p\) yields \(|u|<(1+b/(4a))/\sqrt2\). Also \(qK>1\) because \(t>-1/2\), \(e/S>1-(q-1)/r>2/q-1/q^2\), and \(q>2\). Thus the first, second and last terms of (1) have sum at least \(a(1-|u|)+b/2>0\). The complete derivation of these two bounds is in the [negative-jump estimate](ring-prefix-sign-obstruction.md#the-negative-spatial-jump-in-the-seven-rod-winding-two-chart).

## A first finite triple at arbitrary count

Orient three successive axes at the beginning of any one-sided index-zero chain as \(A=L\), \(C=(\sigma,\alpha)\) with \(\sigma=\pm1\), and \(U=L+n C\) with \(n\in\mathbb Z\); these orientations are possible at primitive unimodular junctions. Use \(L\) as complement on \(C\), and put \(u=f_1^C/a\) for its positive length \(a\). No other axis need repeat one of these directions. In the complement \(U\), the same spatial jump on \(C\) is \(u-n\), since \(U c_C=L c_C+n a\) and \(Lc_C=-a u\). The three angular rows have the affine kernel
\[
    v(y)=(y-X_1,\ a(u-n)+n(y-X_1),\ X-y)^T.
\]
Its generator-weighted sum at infinity is \(a(L+u C)\), and its derivative is \((1,n,-1)^T\). At any later ordinary pole let \(\xi_i\) be the projection of this derivative on the common upper square with its negative residue sign removed.

Only the two horizon endpoints precede \(X_1\). Their native columns annihilate \(v(0)\) and \(v(h)\) at their own endpoint, so the contraction of their sum at arguments \((0,h)\) vanishes exactly. Subtracting all other poles from the infinity coefficient gives
\[
 0=a^2[u^2-(1+\alpha u)^2]
    +F(d)(1-u^2)+F(x)[(u-n)^2-1]+\sum_{x_i>X}x_i(x_i-h)\xi_i^2,
 \qquad F(l)=l(h+l)\sqrt{P(l)}.                                   \tag{2}
\]
Here \(x=d+a\). The first balanced corner contributes its upper squared amplitude one and lower squared amplitude \(u^2\). At the next corner these squared derivative readings are \((u-n)^2\) and one. At each later node all three rows are on its upper side, explaining the remaining nonnegative squares. This argument uses balance only at the first two ordinary corners, and the signed native square structure elsewhere.

A useful inequality works at any positive lengths:
\[
                    F(x)-F(d)\ge p\sqrt{xX}\,[\sqrt{xX}-\sqrt{dX_1}]\ge a^2p .
\]
For the first inequality use \(p_1/p\le\sqrt{xX/(dX_1)}\) from strict increase of \((h+l)(1+l)+\gamma\). For the second, the derivative of \(\sqrt{l(h+l)}\) is at least one, and \(\sqrt{xX}\ge a\).

## Positive second-axis jump

In the seven-rod list take \(U=-cD=L-C\), so \(n=-1\) and \(\alpha=1+c\). If \(u>0\), rearranging (2) gives
\[
              p(2u+u^2)<(1+(1+c)u)^2-u^2.                      \tag{3}
\]
Indeed \(F(d)(1-u^2)+F(x)(2u+u^2)=F(d)+2F(x)u+[F(x)-F(d)]u^2\), with \(F(x)\ge a^2p\), \(F(d)>0\). At \(Y,Z\) the two extra squares are \(r(t-t_e)^2,q(m-m_{\rm loc})^2\), where \(t_e=-m_Y/z\), \(m=m_Z\) and \(m_{\rm loc}=1-b K/e\). Their detailed size is unnecessary.

For \(c=-1\), (3) gives \(qu<pu<1/2\). Since \(K\le1+(1-z)|t|\), completing the square in (1) gives
\[
 G+qM\ge a(1-qu)+b/8-a\,(qu)^2(1-z)^2/(2p)>0 .
\]
For \(c=1,\ q\ge3\), (3) yields \(2(p-2)u+(p-3)u^2<1\). Hence \((q-2)u<1/2,\ u<1/2\), and \(qu<3/2\). Now \(t>-1/2\), so (1) gives
\[
 G+qM\ge a[1-(q-2)u]+b/2-a(qu)^2(1-z)^2/(4p)>0 .
\]
These bounds contradict the required negative prefix.

Finally let \(c=1\) and \(2<q\le3\). The [terminal time maximum](ring-one-sided-terminal-pressure.md) gives \(Yr<1/4\), and the first-pole tail then gives \(u<(1+b/(4a))/2\) and \(u^2<(1+b/(2a))/4\). Moreover \(z>2/3\), since \(1-z^2\le(q-1)/r<(1-1/q)^2\le4/9\). Thus \(qK\le3+\max(t,0)\) and
\[
 G+qM\ge a(1-u-u^2/8)+b/2>0 ,
\]
by completing the square in \(xp t^2-au\max(t,0)\) and substituting the preceding bounds on \(u,u^2\). This completes the two windings. [Native checks at six and seven rods](https://github.com/JamesBrofos/5d-vacuum-black-holes/blob/research-record/scripts/ring_first_triple.py)
