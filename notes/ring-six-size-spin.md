# Finite outer size and separation from zero second spin for a returning six-rod ring

**Independently reviewed hand proof.** On the primitive one-sided six-rod ring diagram, full balance forces the total normalized finite-axis length \(S<16\). There is also a universal positive lower bound for \(\gamma=j_2 f_0^L\), hence for \(|j_2|\), independent of all four finite lengths including the horizon length. The latter two bounds are existence statements for constants, without a computed value. The second momentum labels the circle vanishing on the left exterior in the canonical right-sided chart. The argument uses both ends of the middle rod. It leaves open configurations with two substantial spins in a bounded length range.

Orient the returning chart as \(L,H,L,D=(1,1),E=L,R\). Choose the complement \(L\) on \(D\) and \(R\) on \(E\); reversing an angular coordinate treats the second penultimate slope. Write \(h,d,b,e>0\) for the successive lengths, \(s=d+b,S=s+e,Y=h+s,Z=h+S\), \(t=f_1^D/b, 1/2<z=f_1^E/e<1\), \(\alpha=-f_0^R,\delta=1-\alpha\omega_1\). At full balance let \(r=\sqrt{P(s)},q=\sqrt{P(S)}\), with \(P(v)=1+1/v+\gamma/[v(h+v)]\).

The two native readings of the last mixed mass and the endpoint budget give
\[
 m_Z=q\delta=\frac{e-b(1-z)t}{b+e},\qquad
 S(m_Z-1/q)=\epsilon/q+j_2 c_Zw_Z,\qquad t^2/r\le1 .
\]
Here \(\epsilon=h+\omega_2j_2\), \(|c_Zw_Z|\le1\), \(T=\ell H_+\in(0,1)\), \(j_2^2=T\gamma(h+\gamma)\), and \(|\epsilon-(h+\gamma)|\le\sqrt{\gamma(h+\gamma)}\). These follow respectively from the two-exterior angular cofactor, the shifted horizon transfer and its norm bound. The time minor gives \(Yr<1/2\); in particular \(h<1/16,\ s<1/4,\ \gamma<1/4\). [Exterior interpolation](ring-exterior-interpolation.md) · [Penultimate and last native readings](ring-six-second-spin.md) · [Time and length bounds](six-rod-terminal-zero.md)

## A uniform upper length bound

Set \(u=1+\gamma/Z\), so \(q^2=1+u/S\). For \(S\ge1\), \(1<u<5/4\) and \(q<3/2\) (the estimates also allow \(u=1\)). The [retained time inequality](ring-terminal-time-value.md) and \(1-\alpha^2\le1\) give
\[
 Yr\le Z(q-1)[1-e(1-1/q^2)]
 \le \frac{Z}{S}\frac{u^2(1+s)}{(q+1)(S+u)}
 <\frac{2}{S}.
\]
The middle estimate uses \(1-e(1-1/q^2)=[u(1+s)-S\gamma/Z]/(S+u)\). Also \(s+2h+\gamma\le Y^2P(s)<4/S^2\). Since \(b+e=S-d>S/2\), the angular reading yields
\[
 S|1-m_Z|\le2(s+\sqrt{sYr})<2(4/S^2+3/S^{3/2}).
\]
The shifted horizon identity gives \(S|m_Z-1/q|\le3(h+\gamma)<12/S^2\). Consequently \(S\ge16\) would give \(S(1-1/q)<1/8+3/64<4/15\), whereas \(S(1-1/q)=u/[q(q+1)]>4/15\).

## No zero-spin limit at bounded positive outer size

Suppose a sequence of exactly balanced diagrams had \(\gamma\to0\). The [weighted terminal spin bound](ring-terminal-weighted-spin.md) implies \(h\to0\). The [all-count lower bound on total size](ring-all-length-collapse-exclusion.md) and the upper bound above allow passage to a subsequence with \(S\to S_0\in(0,16]\), \(s\to s_0\in[0,S_0]\). Then \(q\to q_0=\sqrt{1+1/S_0}>1\), \(j_2,\epsilon\to0\), \(m_Z\to1/q_0\), and \(\delta\to1/q_0^2\). If \(s_0=0\), \(b|t|\le\sqrt{sYr}\to0\) and \(e\to S_0\), so the first reading gives \(m_Z\to1\), a contradiction.

If \(s_0>0\), \(r\to r_0=\sqrt{1+1/s_0}\) and \(e\) has positive limit: equality \(s_0=S_0\) contradicts \(Yr<Z(q-1)\) in the limit. The signed estimates \(|\alpha|,|\omega_1|\le1\), and \(\alpha\omega_1=1-\delta\to1-1/q_0^2>0\), keep \(|\omega_1|\) bounded below. Therefore
\[
 j_1\omega_1=1-\epsilon\longrightarrow1,\qquad
 \alpha(1+S)-j_1\longrightarrow0 .
\]
Take convergent subsequences of \(\alpha,z\). The native affine terminal recurrence, with denominator \(Y(1+s)+\gamma\to s_0(1+s_0)>0\), now gives \((1+s_0)\lim f_0^E=-\lim(\alpha ez)\). In this limit the lower time minor requires \(f^2\ge(1-\alpha^2)[1/(q_0-1)-1/r_0]\), while \(1-\alpha^2\ge S_0/(1+S_0)\) and \(|z|\le1\). Exactly the one-spin separation applies with \(x=1/r_0,y=1/q_0\), since \(0<x<y<1\) and its scalar inequality is strict. This contradicts the existence of the sequence and proves a uniform positive floor on \(\gamma\). [Two-spin recurrence](ring-two-spin-time-recurrence.md) · [Strict scalar separation](ring-one-spin-terminal-jump.md)

Finally \(1-\omega_1^2\ge q\delta^2\) implies \(|\omega_1|\ge1-1/\sqrt q\), uniformly positive since \(S<16\). Putting \(\kappa=H_-/H_+<1\), the first angular endpoint identity gives \(T(1-h-\gamma)\ge(h+\gamma)\omega_1^2/\kappa\). The floor on \(\gamma\) yields a positive floor on \(T\), then on \(|j_2|\). The comparison with the limit uses positive \(s_0,S_0-s_0\), without admitting a degenerate horizon as a signed solution. On the genuine four-rod ring the first and last ordinary poles coincide and there is no middle-rod equation for \(m_Z\); its length need not be below 16.
