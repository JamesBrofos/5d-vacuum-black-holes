# The diagonal split ring requires a positive spatial jump and a larger doubleton spin

**Independently reviewed hand proof.** On the signed six-rod ring order \(L,A=R,D=(1,1),H,E=(1,1),R\), normalize the two spins so \(j_1>0>j_2\). If every smooth ordinary corner balances, its first spatial jump \(z=f_1^A/s\) must satisfy \(1/2<z<1\), and \(|j_2|>j_1\). Both positive finite lengths and either sign of \(J=j_1+j_2\) enter the negative-jump exclusion. The positive-jump sector with \(J\ge0\) was excluded by the [mixed spin moment](ring-split-far-cross.md). With angular sign changes and rod reversal this covers both diagonal orientations and either singleton placement. In particular **every** remaining balanced six-rod split of any winding would have its larger spin on the side containing two finite axes: higher windings already require \(|j_2|>(|b|-1)j_1\). The positive diagonal sector with \(J<0\) remains open.

Write \(s,l,h,e\) for the four lengths, \(d=s+l,Y=d+h,W=e+h,Z=d+W\). Let \(P,r,q\) be the balanced magnitudes at \(0,s,Z\), \(E_L,E_R\) the two time masses, and \(E_0,V,X,B,U\) their individual pieces at \(0,s,d,Y,Z\), respectively. Then \(E_L=E_0+V+X, E_R=U+B\). Use the exact dimensionless ratios
\[
       p=dP,\quad t=1/P,\quad u=W/d,\quad v=q/P,\quad a=s/d.
\]
The earlier terminal and pressure constraints give \(t<1/2,\ 0<u<1,\ v>1+t,\ v>7t\), and \(p u(1+u)(v+t)<1\). The last inequality is precisely \(W(q+1)<d/Z\). [Terminal restrictions](ring-split-repeated-axis.md) · [Seven as a lower bound for the singleton pivot](ring-native-time-moment.md)

## The longer side carries a minimum angular weight

One has \(p>1/2\) even when \(|j_2|>j_1\). The spin cancellation gives \(|j_2|<2j_1\). Hence by the third moment and \(j_1^2\le E_R(E_R+W)\),
\[
   1-h<(2+e)E_R+3 E_R(E_R+W).
\]
Indeed the left time moment contributes at least \(E_L\), and the right one is \(E_R+eU\). If \(E_R+Z\le1/3\) the right side would be at most \((3+e)(1/3-Z)<1-h\). Consequently \(E_R+Z>1/3\). Both end pressures give
\[
 p^2(1+u)>E_R+Z,\qquad u(1+u)p^2v^2>E_L+Z.
\]
For instance \(d(P^2-1)=1+B/Y+U/Z\) and \(Z>d\); on the right use \(e(q^2-1)\ge1+E_L/Z\) and \(e<W\). The summed inequality gives \(p^2(1+u)(1+u v^2)>1\), since \(E_L+E_R+2Z>1\). Also \(E_R\ge U=Wq\alpha^2>u p v\) as the right reading \(\alpha^2>1\). Therefore \(p(1+u)>uv\).

If \(p\le1/2\), the first pressure inequality requires \(u>1/3\) and the last comparison gives \(v<(1+u)/(2u)\). But
\[
 (1+u)(1+uv^2)<(1+u)[1+(1+u)^2/(4u)]<4
\]
since subtracting four in the last expression gives \((u-1)(u^2+8u-1)/(4u)<0\). This contradicts the summed pressure bound.

## The signed combination of the three ordinary angular squares

The [spatial kernel](ring-split-six-kernel.md) and [mixed pole reading](ring-split-far-cross.md) already restrict a negative jump to \(z=-w\), \(w>1\). Use the three angular differences \(\Delta_0,\Delta_s,\Delta_Z\) of the horizon-adjacent axis rows, with the [signs in their native residues](ring-split-horizon-energy.md). Put \(c=-\operatorname{Res}_Z(A,E),\ g=s/(Z-s)=s/(l+W)\). The pressure-normalized signed readings are
\[
 \sqrt P\Delta_0=P(1+w)-1-c,\qquad
 \sqrt r\Delta_s=r-g+w+(1+g)wc,\qquad
 -\sqrt q\Delta_Z=q-1-g-(1-gw)c .
\]
Set \(Q_d=d\Delta_0^2+l\Delta_s^2+W\Delta_Z^2\) and \(M=(dw-W)^2P/d+lr+Wq>0\). Their linear combination
\[
 L=(dw-W)\sqrt P\Delta_0+l\sqrt r\Delta_s-W\sqrt q\Delta_Z
    =(1+w)[(dw-W)P-s]+lr+Wq
\]
eliminates \(c\), since \(g(l+W)=s\). Weighted Cauchy gives \(Q_d\ge L^2/M\ge2L-M\). Direct expansion gives
\[
 2L-M=dP[(1+w)^2-(1+u)^2]-2(1+w)s+lr+Wq.
\]
It increases strictly with \(w\ge1\) because \(dP>s\). Dropping \(lr>0\) and replacing \(s\) by \(d\) after setting \(w=1\) yields
\[
 Q_d>p[3-4t+u(v-2-u)] .
\]
The exact energy at \(d\), using the time mass sum, gives
\[
 Q_d=T(hC_R+X+B)=T(1-E_0-V-eq\alpha^2)
 <(1-t)\{1-p[1-t+t/(v-t)]\}.
\]
Here \(E_0=YP\beta^2>p[1-1/P+1/(q-1)]\), \(T<1-1/P\) by the reflected determinant estimate and \(C_R=1+q\alpha^2\). The scalar coefficient \(3-4t+u(v-2-u)\) is positive: as a concave quadratic on \([0,1]\) it is at least \(\min(3-4t,v-4t)>0\). Thus \(p>1/2\) and the two estimates would require
\[
 B_*:=2-4t+t^2+u(v-2-u)+(1-t)t/(v-t)<0 .
\]

In fact \(B_*>0\). If \(v\ge2+u\) this follows directly. Otherwise \(v<3\), and \(u(1+u)(v+t)<2\). For \(u\le3/4\), if \(t\le1/6\) use \(u(v-2-u)\ge-u(1+u)\ge-21/16\) and \(2-4t\ge4/3\). If \(t\ge1/6\), bound \(v\) below by \(7t\) and minimize the concave quadratic in \(u\) at zero or \(3/4\); the resulting lower bounds before the last positive fraction are \(2-4t+t^2\) and \(-1/16+5t/4+t^2\).

For \(u\ge3/4\) use \(u(v-2-u)>u(v-1)-2/(v+t)\). If \(t\le1/6\), use \(v\ge1+t\). Before adding the final fraction the lower bound is \(t[u+t-8t/(1+2t)]\ge-t/4\), while \((1-t)/(v-t)>1/4\). If \(t\ge1/6\), use \(v\ge7t\); the analogous lower bound is \(5/4+5t/4+t^2-1/(4t)\), increasing from \(-1/72\). The last positive fraction exceeds \(1/36\). This contradiction excludes \(z<0\).

## The remaining positive jump and the interior length

On the surviving sector set \(w=1-z\in(0,1/2)\) and \(m_0=YP|\beta|\). One has
\[
 z<15/16,\qquad l+h>3d/64,\qquad (l+h)r>YP-s^2/d .
\]
Indeed the positive-jump mixed pole and the Cauchy comparison already used in the [finite-sector proof](ring-split-far-cross.md), now with \(p>1/2\) regardless of which spin is larger, give
\[
  1<2w\sqrt{1-a+a^2}+ a |J|/m_0 .
\]
For the Cauchy factor use \((E_R+W)/(YP)^2<2\), \((l+h)P/(YP)^2<2\) and \(E_R+V<1\), while \(\beta^2>1/2\).

The [two horizon time radicals](ring-split-repeated-axis.md) give \(N=|J|/\sqrt T\le X+hC_L/2\) and \(N\le B+hC_R/2\). The mass sum and \(h(C_L-1)\le E_0+V, h(C_R-1)\le U\) therefore yield \(2N\le1-(E_0+V+U)/2\). Since \(E_0>p\beta^2>1/4\), \(\beta^2>T\) and \(YP>1/2\), we obtain \(|J|/m_0<7/8\). With \(a<1\) this forces \(w>1/16\).

The [three-row angular kernel](ring-split-six-kernel.md) gives
\[
 \frac{w(2-w)}{1-w^2}\le \eta:=\frac{r l(l+h)}{P dY-s^2}
 <\frac{l+h}{Y-s^2/(dP)}<2(l+h)/d.
\]
The first fraction exceeds \(3w/2\), proving the lower length bound. Finally if \((l+h)r\le YP-s^2/d\) then \(\eta\le1-a\). This implies \(a w^2-2w+1-a\ge0\), hence \(w\le(1-a)/(1+\sqrt{1-a+a^2})\). Since \(0<a<1\), it follows that \(2w\sqrt{1-a+a^2}<1-a\), contrary to the displayed mixed bound and \(|J|<m_0\).

The [exact checker](https://github.com/JamesBrofos/5d-vacuum-black-holes/blob/research-record/scripts/ring_split_diagonal_negative.py) rederives the scalar comparison with rational arithmetic, including an independent nonlinear-real-arithmetic decision. It reconstructs the signed combination and the horizon energy on certified rotating native controls, with the measured upper/lower magnitudes before balance. The two balanced four-rod controls have a single ordinary node, so the three-node combination has no four-rod counterpart. [Lean controls](../lean/VacuumBlackHoles/TwoSpinRingWitness.lean)
