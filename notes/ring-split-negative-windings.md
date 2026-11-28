# The first spatial jump has the winding sign in every six-rod split

**Independently reviewed hand proof with finite exact interval comparisons.** Normalize the surviving six-rod diagram as \(L,R,(b,1),H,(b,1),R\), \(j_1>0,\ b>0\). For signed native data with positive lengths and all ordinary corners balanced, the canonical first jump \(z=f_1^A/s\) cannot be negative for any integer \(b\ge2\). In particular the only candidate region is \(1<z<b\). At \(z=1\), the original angular kernel at the two horizon endpoints is \(r l(l+h)[1-(b-1)^2]\ge0\), ruling out \(b\ge3\); the even-winding result rules out equality at \(b=2\). The diagonal winding has a [separate complete exclusion](ring-split-diagonal-exclusion.md). The result permits arbitrarily large integer winding. It does not yet exclude the positive-jump, higher-winding branch.

Write \(s,l,h,e\) for the four lengths, \(d=s+l,Y=d+h,W=e+h,Z=d+W\), and \(P,r,q\) for the three balanced magnitudes. As before set \(p=dP,\ t=1/P,\ u=W/d,\ v=q/P\); then \(0<t,u<1,\ v>1+t,\ v>7t,\ pu(1+u)(v+t)<1\). Put \(E_R=U+B\) for the right time mass, \(E_0=YP\beta^2\) for the outer left mass, and \(E_L=1-h-E_R\). The [three-axis kernel](ring-split-six-kernel.md) gives \(|z|\ge1\); the strict upper bound \(z<b\) for a positive jump is the [first mixed-pole inequality](ring-split-far-cross.md).

## A signed angular combination valid at every winding

Suppose \(z=-w\) with \(w\ge1\). Put \(g=s/(l+W), c=-\operatorname{Res}_Z(A,E)\). The signed [ordinary horizon angular differences](ring-split-horizon-energy.md) at \(0,s,Z\) are
\[
 \sqrt P\Delta_0=P(b+w)-b-c,\quad \sqrt r\Delta_s=r-g+bw+(1+g)wc,\quad
 -\sqrt q\Delta_Z=q-1-g-(b-gw)c.
\]
The linear combination \(L=(dw-bW)\sqrt P\Delta_0+l\sqrt r\Delta_s-W\sqrt q\Delta_Z\) eliminates \(c\) by \(g(l+W)=s\), and equals
\[
 (dw-bW)P(b+w)+lr+Wq+W(b^2-1)-s(1+bw).
\]
With \(M=(dw-bW)^2P/d+lr+Wq\), Cauchy and completion of the square give \(Q_d=d\Delta_0^2+l\Delta_s^2+W\Delta_Z^2\ge L^2/M\ge2L-M\). The latter expression is
\[
 dP[(b+w)^2-b^2(1+u)^2]-2s(1+bw)+lr+Wq+2W(b^2-1).
\]
This increases strictly with \(w\ge1\). Set \(w=1\), drop \(lr>0\) and use \(s<d\). The exact energy and the left angular minor give the necessary comparison
\[
 p F < Q_d < (1-t)[1-p(1-t)],\qquad
 F=1-2t+2b(1-t)+u[v-2t-b^2(2(1-t)+u)].                          \tag{1}
\]
Here the upper bound drops nonnegative terms from \(Q_d=T(1-E_0-V-eq\alpha^2)\) and uses \(T<1-t\), \(E_0>p(1-t)\). Additionally the first square alone and the [remote Schur bound](ring-split-interior-time.md) \(c^2<(P-1)(q-P-1)\) imply
\[
 v>1+t+\left[\max\{0,\ b\sqrt{1-t}+1/\sqrt{1-t}-1/\sqrt p\}\right]^2.       \tag{2}
\]
Indeed \(|b(1-t)+w-c/P|<\sqrt{(1-t)/p}\) and \(|c/P|<\sqrt{(1-t)(v-1-t)}\).

## Time and spin comparisons

The pressure at the first pole gives \(p>t/(1-t^2)\) and \(p^2(1+u)>E_R+Z\). In fact \(E_R+Z>1/(b+2)\): since \(|j_2|<(b+1)j_1\), the [third moment](ring-exterior-third-moment.md) gives
\[
 1-h<(2+e)E_R+b(b+2)E_R(E_R+W).
\]
If \(E_R+Z\le1/(b+2)\) the right side is less than \((2+e+b)[1/(b+2)-Z]<1-h\). Hence \(p>1/\sqrt{(b+2)(1+u)}\). For \(u\ge1/8\) one also has \(p>1/2\) regardless of winding. The two end pressures give \(p^2(1+u)(1+uv^2)>1\), whereas \(p(1+u)>uv\) follows from \(E_R\ge U>Wq\). Substituting \(p\le1/2\) contradicts \((u-1)(u^2+8u-1)<0\); this sign holds for every \(1/8\le u<1\). [Pressure calculation](ring-split-diagonal-negative.md)

A useful upper bound on \(t\) is
\[
 t\sqrt t <(b+1)C(1-t),\qquad C=4/3,
 \quad\hbox{and one may use }C=9/8\ \text{if }t\ge3/4.                         \tag{3}
\]
Indeed the [weighted time estimate](ring-split-spin-cancellation.md) and \(U=Wq\alpha^2\) give \(\alpha j_1\le E_R+\sqrt{e B}<E_R[1+1/(2\sqrt q\alpha)]\). Since \(\alpha^2\ge1/(1-t)-1/q\), \(q>7\), we have \(j_1<C\sqrt{1-t}\,E_R\). The constants follow from \(\sqrt{7/6}(1+1/(2\sqrt6))<4/3\) and \(\sqrt{28/27}(1+1/(2\sqrt{27}))<9/8\), respectively. Also \(|j_2|\ge Y\sqrt{P-1}>p\sqrt{t(1-t)}\) and \(E_R<1-p(1-t)\). Substitute \(p>t/(1-t^2)\) to obtain (3).

## All windings at least twenty-two

First take \(t\le1/2\) and set \(x=1-t\). For \(b\ge22\) we have
\[
  1/\sqrt p<[2(b+2)]^{1/4}\le2\sqrt{b/8}\le b\sqrt{x}/8+1/\sqrt{x}.
\]
Then (2) gives \(v>(7/8)^2 b^2 x\). From \(pu(1+u)(v+t)<1\) we obtain \(p u b^2(2x+u)<128/49\), since \(2x\ge1\). As \(v-2t>0\), (1) would imply \(2pbx-128/49<x\). This is impossible because \(pb>b/\sqrt{2(b+2)}\ge22/\sqrt{48}>(1+256/49)/2\).

For \(t\ge1/2\), the first pressure gives \(p>1-t\), so (2) gives \(v>b^2(1-t)\). Also \(p(1-t)>t/(1+t)\ge1/3\); thus \(u<3/b^2<1/100\). The singleton time bound \(\alpha^2\ge1-1/q+b^2/(q-1)\) gives \(U>Wb^2\). On using \(E_R<1-p(1-t)<1/(1+t)\), the loss in (1) obeys
\[
 p u b^2[2(1-t)+u]<[2(1-t)+u]/[t(1+t)].
\]
On \(1/2\le t\le9/10\) this is at most \(101/75\), whereas \(p[1-2t+2b(1-t)]>(2/3)(-4/5+22/5)=12/5\). Their difference exceeds \(1-t\). On \(9/10\le t<1\), equation (3) gives \(1-2t+2b(1-t)>(16/9)t^{3/2}-1>2/5\). Here \(p>4\) and the loss is below \(1/7\), again impossible. This covers the unbounded integer range.

## The finitely many smaller windings

For each integer \(2\le b\le21\) the [checker](https://github.com/JamesBrofos/5d-vacuum-black-holes/blob/research-record/scripts/ring_split_negative_windings.py) covers the entire closed unit square in \((t,u)\) with rational rectangles. On each rectangle use \(p_0\le p\) from the three time lower bounds, then \(v_0\le v\) from (2) and \(v>7t\). All square roots are enclosed with denominator \(2^{28}\) by exact integer square roots. Reject a rectangle if the lower endpoint of \(t\) violates (3), if \(p_0 u(1+u)(v_0+t)\ge1\) throughout it, or if interval multiplication proves \(p_0[F+(1-t)^2]\ge1-t\) with a positive lower bound for the bracket. The last rejection reverses (1). Bisecting the remaining rectangles exhausts the entire domain for each winding, including all possible positive lengths and nonzero projected spins. No native root search enters this interval comparison. The script also tests the original signed three-pole readings on rotating winding-two controls. Four-rod balanced rings have only one ordinary node and satisfy their original balance. [Lean controls](../lean/VacuumBlackHoles/TwoSpinRingWitness.lean)

An independent exact subdivision in the coordinate $1-t$, using a different square-root denominator and a weaker interval product bound, covered 1,507 terminal rectangles at depth at most 14 across the twenty finite windings. Its certified area was exactly one for each winding. Independent review also checked the unbounded-winding estimates.
