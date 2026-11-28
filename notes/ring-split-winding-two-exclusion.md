# No balanced winding-two six-rod split at positive lengths

**Independently reviewed hand proof with two exact rational interval comparisons.** In the mass-normalized signed native system with smooth ordinary lattice corners, the order \(L,A=R,D=(2,1),H,E=(2,1),R\) cannot have all three ordinary corners balanced. Both angular momenta are unrestricted and all three finite lengths and the horizon length are positive. Axial orientation and reflection cover \(|b|=2\) with the singleton on either side. More generally, for any integer \(b\ge3\) on the oriented chart \(L,A=R,(b,1),H,(b,1),R\), full balance requires \(1<z<b-1\), where \(z=f_1^A/s\) uses the integral complement \(L\) on \(A\); at \(z=1\) the three-row inequality requires \(1-(b-1)^2\ge0\), impossible for every \(b\ge3\). The larger windings in that interval remain open.

Write \(s,l,h,e>0\) for the lengths, \(d=s+l,Y=d+h,W=e+h,Z=d+W\), \(P,r,q\) for balanced magnitudes and \(t=1/P,\ x=1-t,\ u=W/d,\ p=dP,\ v=q/P\). Let \(E=E_R=B+U\) be the time mass at \(Y,Z\), \(E_0,V,X\) the left masses at \(0,s,d\), \(J=bj_1+j_2\), \(N=|J|/\sqrt T\). In the surviving chart \(j_1>0>j_2\), \(J\ne0\), \(1\le z<b\), \(T<x<\beta^2\), \(0<u<1\), \(h<1/50\). [Projected-zero exclusion](ring-split-projected-zero.md) · [Negative-jump exclusion](ring-split-negative-windings.md) · [Spin and orientation](ring-split-spin-sign.md)

## What a residual winding of at most one would require

Suppose \(0<b-z\le1\). This captures every candidate at winding two. The [affine time and angular estimate](ring-split-affine-time.md) gives, with \(I=|j_2|-zj_1\),
\[
 I>(Y-h/2)P|\beta|>p\sqrt x.
\]
Since \(|j_2|<(b+1)j_1\), we have \(I<(b+1-z)j_1\le2j_1\). Also \(I=(b-z)j_1-J\le j_1+|J|\). In particular, by \(z\ge b-1\) and \(z\ge1\),
\[
 j_2^2-j_1^2=(zj_1+I)^2-j_1^2>
                    [b(b+2)/4]p^2x .
\]
Indeed the quadratic increases with \(j_1>I/2\) and \(z\ge1\). The [third exterior moment](ring-exterior-third-moment.md) bounds it above by \(1-2E+pt(1-E)\): its exact value is \(1-h-2E+dE_0+lV-eU\) and \(E_0+V<1-E\). Hence the two necessary comparisons are
\[
                p<K E+N,\qquad f p^2x<1-2E+pt(1-E),
 \quad f=b(b+2)/4.                                               \tag{1}
\]

Here is the spin factor in the first inequality. Put \(y=x/q\). The right shifted-time estimate gives \(\alpha j_1\le E+\sqrt{eB}<E[1+1/(2\sqrt q\alpha)]\), since \(U=Wq\alpha^2,\ e<W\), and \(2\sqrt{UB}\le E\). From \(\alpha^2\ge1/x-1/q\), it follows that \(j_1<K\sqrt{x}\,E\), where
\[
 K=\frac{1+\tfrac12\sqrt{y/(1-y)}}{\sqrt{1-y}} .
\]
With \(|J|<N\sqrt x\), this proves the first comparison in (1). The [opposite inner pressures](ring-split-affine-time.md) give \(X<U^2,\ B<V^2\). Applying the two native horizon radicals yields the three bounds
\[
 N<\min\{(1-E-px)\sqrt{E+1/50},\quad
           \sqrt{(E-U)(E+1/50)},\quad E\sqrt{1-E}\}.
\]
The first uses \(V\le1-h-E-E_0<1-E-px\); the second uses \(B=E-U\); the third uses \(X<U^2\) in the left radical. [Weighted shifted spin](ring-split-spin-cancellation.md) · [Time radicals](ring-split-repeated-axis.md)

## Pressure and mass bounds

All windings on the chart obey the following scalar comparisons:
\[
\begin{aligned}
 p^2(1-t^2)&>pt+E/(1+u), &
 p&>1/\sqrt{(b+2)(1+u)}, &
 p&>1/2\quad(u\ge1/8),\\
 v&>\max(1+t,7t),&
 p u(1+u)(v+t)&<1,&
 U&\ge pu[v/x-t].
\end{aligned}
\]
The first is the outer pressure multiplied by \(d\), with the horizon mass denominator \(Y\) enlarged to \(Z\). The last follows from \(Wq\alpha^2\ge W(q/x-1)\). The other estimates and \(t\sqrt t<(4/3)(b+1)(1-t)\) are proved in the [higher-winding pressure comparison](ring-split-negative-windings.md). The third moment and \(j_1^2\le E(E+W)\) also give
\[
         49/50< 2E+[8b(b+2)+1]E^2/7.
\]
Indeed \(1-h<(2+e)E+b(b+2)j_1^2\), and \(e<W<E/7\). In particular \(E>7/30\) at winding two.

## The scalar contradiction

For \(b\ge17\), the lower bounds on \(p\) show \(p^2x>1/[4(b+2)]\): for \(t\le1/2\) use \(u<1\), and for \(t>1/2\) use \(p>t/(1-t^2)>2/3\) and \(px>1/3\). Equation (1) and \(pt<p^2(1-t^2)<2p^2x\) imply \((f-2)p^2x<1\), but \((f-2)/[4(b+2)]=b/16-1/[2(b+2)]>1\) at every such integer.

For \(2\le b\le16\) the [exact checker](https://github.com/JamesBrofos/5d-vacuum-black-holes/blob/research-record/scripts/ring_split_winding_two_exclusion.py) covers the three scalar variables \((t,u,E)\) by rational boxes, starting with the two intervals separated at \(u=1/8\). For \(b=2\) one may take \(t\le17/20\), while \(t\le99/100\) suffices for the other windings by the preceding bound on \(t\sqrt t\). Start \(E\) at the preceding rational lower bound (the millesimal immediately below the positive quadratic root for \(b\ge3\)). On each box use the three pressure lower bounds for \(p\) and the lower values \(v_0,U_0\) above. Reject a box if these violate a mass or length restriction. Alternatively, reject it if either inequality (1) fails throughout the box. For the second comparison, bound the quadratic \(f x_{\min}p^2-t_{\max}(1-E_{\min})p\) below at the minimum allowed \(p\) whenever its derivative there is nonnegative. For the first comparison, use the upper bound \(y\le(1-t_{\min})\min(1/7,t_{\max}/(1+t_{\max}))\) in the increasing function \(K\) and the three upper bounds on \(N\). Every square root is rounded outward using rational arithmetic and integer square roots.

At winding two the whole box is exhausted by 630 subboxes (28 by mass or length, 236 by the third moment, 366 by the mixed spin). The greatest bisection depth is 21. At windings three and four there are 86 and 29 terminal boxes respectively. The same comparisons close each of the remaining finite list. This proves the asserted obstruction without removing any neighborhood of zero length. The checker also replays the unbalanced native affine identities and opposite inner pressures at rotating winding-two controls on both signs of \(J\). The singly and doubly spinning balanced four-rod examples have only one finite axis.

An independent exact subdivision used variables $(1-1/P,1/(1+W/d),1-E)$ on the full rectangular domain, dyadic square roots with 46 fractional bits and discriminant root tests. It reproduced the contradiction at windings two through sixteen with certified volume $1/2$ for each domain. Winding two took 626 terminal boxes at depth 21. [Balanced two-spin Lean control](../lean/VacuumBlackHoles/TwoSpinRingWitness.lean) · [Primitive signed multi-axis Lean control](../lean/VacuumBlackHoles/PrimitiveRingChainWitness.lean)
