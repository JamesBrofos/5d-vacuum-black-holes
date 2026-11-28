# The middle angular jump of a balanced returning six-rod ring must be positive

Consider the primitive index-zero diagram \(L,H,L,D=(1,1),E=L,R\), with canonical complementary directions \(R,L,R\). Its middle angular Ernst jump obeys \(t=f_1^D/b>0\) at any signed fully balanced point. This sign is in the stated orientation; an angular reversal carries the reflected winding into this chart. In particular, exact balance excludes a zero middle jump without restricting either spin. The positive-jump case remains open.

Use \(d,b,e\) for the successive finite-axis lengths, \(s=d+b,S=s+e\), \(Y=h+s,Z=h+S\), and \(W(l)=(h+l)\sqrt{P(l)}\). Here \(P(l)=1+1/l+\gamma/[l(h+l)]\), \(\gamma=j_2 f_0^L>0\); let \(p=\sqrt{P(d)},r=\sqrt{P(s)},q=\sqrt{P(S)}\). Put \(m=[e-b(1-z)t]/(b+e)\) with \(1/2<z=f_1^E/e<1\). The [middle-frame angular projection](ring-six-middle-kernel.md) gives \(|t|<1/\sqrt2\) and
\[
 D=sr-Sq(1-m)+b(1+t)+dp t^2\le T\kappa\gamma/4<\gamma/4 .
\]
Indeed \((P_h+D)^2=T\kappa\gamma P_h\) with \(P_h\ge0\), \(T,\kappa\in(0,1)\). Maximizing \(\sqrt{T\kappa\gamma P_h}-P_h\) gives the bound even at \(P_h=0\).

The terminal balance condition forces \(W(S)-W(s)>Z\), while \(W(s)=Yr<1/2\), \(s<1/4\), \(h<1/16\), and \(\gamma<1/4\). These conditions alone imply
\[
                         s(r-q)>\gamma/4 .
\]
For \(S\ge1\), \(q<3/2\) and \(r>2\). Also \((sr)(Yr)=sY+Y+\gamma>\gamma\), so \(sr>2\gamma\) and \(s(r-q)>\gamma/2\). For \(S<1\) use the exact differences
\[
 W(S)^2-W(s)^2=e[1+Z+Y-h(h+\gamma)/(sS)],\qquad
 r^2-q^2=\frac{e}{sS}\left[1+\frac{\gamma(Y+S)}{YZ}\right].
\]
The first gives \(e/Z>(Zq+Yr)/(1+Z+Y)\). Since \((Zq+Yr)/(q+r)>Y\), the second gives
\[
 s(r-q)>\frac{ZY/S+\gamma(Y+S)/S}{1+Z+Y}>\gamma/4 .
\]
The denominator is below four because \(Z<17/16\) and \(Y<5/16\). [Native terminal estimates](ring-terminal-time-value.md)

Finally, if \(t\le0\), then \(1-m=b[1+(1-z)t]/(b+e)\le b/(b+e)<s/S\). Since \(1+t>0\), it follows that \(D>s(r-q)>\gamma/4\), contrary to the middle-frame bound. The two ordinary corners of \(D\) and the separate terminal node enter independently; the balanced singly and doubly spinning four-rod controls have no such middle rod. [Exact pressure differences](https://github.com/JamesBrofos/5d-vacuum-black-holes/blob/research-record/scripts/ring_middle_jump_sign.py) · [Original-matrix controls for the two horizon squares](https://github.com/JamesBrofos/5d-vacuum-black-holes/blob/research-record/scripts/ring_six_middle_kernel.py)

## The terminal and penultimate pressures are comparable

With \(v=q/r\) and \(\theta=s/S\), exact balance would further require \(v>2/3,q>3,S<1/4\). Indeed \(1-m<\theta[1+(1-z)t]\), so
\[
 sr[1-v(1+(1-z)t)]<D<\gamma/4<sr/8 .
\]
The angular inequality \(1-z^2\le(q-1)/r<v\) gives \(z>\sqrt{1-v}\). If \(v\le2/3\), then \(1-z<3/7\) and \(t<1/\sqrt2<5/7\). This would give \(v[1+(1-z)t]<128/147<7/8\), a contradiction. The [retained terminal time value](ring-six-second-spin.md#uniformity-in-all-three-axis-lengths) gives \(v<1-1/q\), so \(q>3\). Finally \(q<1+1/(2S)\) follows from \(\gamma<1/4\); thus \(S<1/4\).
