# A bounded outer size and a positive second-spin floor for arbitrary one-sided rings

In the normalized signed one-sided index-zero system with \(k\ge2\) positive finite axes, primitive smooth lattice junctions and exact balance at all ordinary corners, \(S<32\). There are absolute positive constants \(c,g\) for which \(|j_2|\ge c\) and \(j_2f_0^L\ge g\). The constants in the spin bounds have not been numerically evaluated. They are uniform in rod count and all lengths. As elsewhere, \(j_2\) is measured in the direction of the left exterior circle. Reversal exchanges the labels. The singly spinning balanced four-rod ring has only one ordinary corner.

Let \(h\) denote the horizon length, \(S=s+e\) the total finite-axis length, \(e\) the last-axis length, \(Y=h+s\), \(Z=h+S\), \(r=\sqrt{P(s)},q=\sqrt{P(S)},\ y=1/q\), with \(P(l)=1+1/l+\gamma/[l(h+l)],\ \gamma=j_2 f_0^L\). The two terminal directions can be oriented as \(D=(1,a),E=L=(0,1)\) with \(a=\pm1\); write \(z=f_1^E/e,\ f=f_0^E,\ \alpha=-f_0^R,\ \delta=1-\alpha\omega_1\). Then \(|z|<1\). Independently of the preceding axes,
\[
 \begin{split}
  S(m_Z-y)&=\epsilon y+j_2c_Zw_Z,\qquad m_Z=q\delta,\\
  r(\omega_1 f+\delta z)^2&\le1-\omega_1^2,\qquad
  f^2\ge(1-\alpha^2)[1/(q-1)-1/r],
 \end{split}
\]
with \(\epsilon=h+\omega_2j_2,\ |c_Zw_Z|\le1,\ |\epsilon|+|j_2|\le3(h+\gamma)\). [Upper shifted horizon, lower last-axis columns and terminal time minor](ring-terminal-weighted-spin.md) · [Angular bounds](ring-interior-one-side.md)

## An explicit upper bound

For \(S\ge1\), the time inequality gives \(Yr<2/S\) and \(s+2h+\gamma<4/S^2\), using the [prefix-independent time calculation](ring-six-size-spin.md). In detail let \(v=1+\gamma/Z\) so \(q^2=1+v/S\), with \(v<5/4\), \(s<1/4\), \(h<1/16\). Then
\[
 Yr\le Z(q-1)[1-e(1-1/q^2)]
 \le (Z/S)v^2(1+s)/[(q+1)(S+v)]<2/S,
\]
and \(Y^2P(s)\ge s+2h+\gamma\). In particular \(|S(m_Z-y)|<12/S^2\). Since \(y^2\le S/(1+S)\), \(\alpha\omega_1=1-y m_Z\ge 1/(1+S)-12/S^3\). For \(S\ge32\) this is at least \((63/64)/(1+S)\). The terminal time value gives \(1-\alpha^2\ge Z(1-1/q^2)\ge S/(1+S)\). Thus
\[
 \omega_1^2\ge(63/64)^2/(1+S),\qquad
 (q-1)^{-1}\ge2S/(1+4/S^3).
\]
The last inequality is \((q-1)^{-1}=S(q+1)/v\), with \(v<1+4/S^3\). Since \(r>1\), the time minor gives
\[
 \omega_1^2 f^2>
 (63/64)^2(32/33)^2[2/(1+1/8192)-1/32]>25/16 .
\]
But \(0<\delta<1\) here, since \(q\delta^2\le1-\omega_1^2\) and \(|\alpha\omega_1|<1\). The other terminal lower projection gives \(|\omega_1f|\le1+1/\sqrt r<1+s^{1/4}\le5/4\). This contradiction proves \(S<32\).

## Separation from zero second spin

Suppose there were a sequence with \(\gamma\to0\). The [weighted spin bound](ring-terminal-weighted-spin.md) gives \(h\to0\). By the upper bound and the [positive lower bound for \(h+S\)](ring-all-length-collapse-exclusion.md), pass to a subsequence with \(S\to S_0>0,\ s\to s_0\in[0,S_0]\). Now \(q\to1/y_0=\sqrt{1+1/S_0}\); \(j_2,\epsilon\to0\), \(m_Z\to y_0\), and \(\delta\to y_0^2\). Hence \(\alpha\omega_1\to1-y_0^2\) and \(\limsup\alpha^2\le1-y_0^2\).

If \(s_0=0\) then \(r\to\infty\). The lower angular projection yields \(\limsup \omega_1^2 f^2\le y_0^4\). On the other hand \(\liminf\omega_1^2\ge1-y_0^2\), and the time minor gives
\[
 \liminf\omega_1^2 f^2\ge
 (1-y_0^2)\,y_0^2/(1/y_0-1)=y_0^3(1+y_0)>y_0^4 .
\]

If \(s_0>0\), the terminal inequality \(q>1+Yr/Z\) excludes \(s_0=S_0\), since then \(q-r\to0\). Also \(j_1\omega_1=1-\epsilon\to1\) and \(\alpha(1+S)-j_1\to0\) by the nonzero product limit and \((1-y_0^2)(1+S_0)=1\). The [two-spin time recurrence](ring-two-spin-time-recurrence.md) therefore gives \((1+s_0)f\to-\alpha e z\) in the sense that their sum tends to zero. At \(x_0=1/\sqrt{1+1/s_0}\), the terminal time and angular inequalities require
\[
 y_0^2\left(\frac{y_0}{1-y_0}-x_0\right)
 \le \liminf f^2\le \limsup f^2
 \le \frac{(y_0^2-x_0^2)^2}{1-y_0^2} .
\]
The bounds contradict the [strict one-spin scalar comparison](ring-one-spin-terminal-jump.md) for every \(0<x_0<y_0<1\). This limiting argument is independent of the directions before \(D\). [Bounded positive-size argument](ring-six-size-spin.md)

This proves the positive floor on \(\gamma\). Since \(|\omega_1|\ge1-1/\sqrt q\) and \(q\ge\sqrt{1+1/32}\), the [horizon amplitude bound](ring-one-sided-collapse.md) gives a positive lower bound for \(T\). Finally \(j_2^2=T\gamma(h+\gamma)\) gives the asserted spin floor. The remaining regime can retain a positive exterior finite length and two nonzero spins near a degenerate horizon. [Native and scalar controls](https://github.com/JamesBrofos/5d-vacuum-black-holes/blob/research-record/scripts/ring_one_sided_collapse.py)

## The penultimate coordinate also stays separated from the horizon

There is an absolute lower bound \(s>c_s>0\) under the same hypotheses. Otherwise take \(s\to0\). From \(Yr<1/2\) and \(r\to\infty\) we have \(h\to0\); the total-size bounds give, after passage to a subsequence, \(S\to S_0>0\) and \(\gamma\to g\in[0,1/4]\). Put \(m=\lim q\delta\) and \(y_0=\lim1/q=S_0/\sqrt{S_0^2+S_0+g}\). The limit \(m\) can be taken by passage to a subsequence; \(m>0\) because \(1-\alpha^2\ge Z(1-1/q^2)\) stays positive. The interpolation \(A=\sum u_i/X_i<2\) bounds the sum of all nonterminal lower projected weights by \(2Y\to0\). Hence \(w=\omega_1^2\to1-y_0m^2\) and \(\delta\to y_0m\).

The lower penultimate projection and \(|z|<1\) give \(\limsup \omega_1^2 f^2\le(y_0m)^2\). The time minor gives
\[
 (1/y_0-1)(y_0m)^2\ge1-y_0m^2-(1-y_0m)^2 .
\]
This is \(m^2\ge m\); thus \(m\ge1\). The last lower pole therefore satisfies
\[
 \lim(u_k/Z-w)=\lim(u_k/S-w)
    =y_0m^2(1+1/S_0)-1
    \ge\frac{1+S_0}{\sqrt{S_0^2+S_0+g}}-1>0 .
\]
The first pole is distinct, with \(u_1^2/(dX_1)=1/D_1\), \(D_1=(h+d)(1+d)+\gamma\to g\). Consequently the product \((A-w)(B-w)=T^2\le1\) is eventually at least \(1/D_1\), whose lower limit is at least four. This contradiction proves the assertion at arbitrary rod count.
