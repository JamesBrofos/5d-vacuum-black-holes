# The first ordinary pole cannot be the only one collapsing onto a degenerate horizon

Consider exactly balanced signed one-sided bubble-ring data as in the [arbitrary-length size and spin theorem](ring-one-sided-size-spin.md). Along any sequence with \(h\to0\), let \(d=s_1\) and \(s_2\) be the first two cumulative finite lengths. Necessarily \(s_2\to0\). In fact \(s_2/h\) stays bounded along such sequences. For six rods \(s_2\) is the penultimate cumulative length, already bounded below at exact full balance. Thus a putative balanced six-rod ring has a strictly positive lower bound on its normalized horizon length, uniform in all lengths and both spins. The argument does not supply the value of that bound or exclude the remaining positive-horizon region.

Let \(w=\omega_1^2\), \(T=\ell H_+\), \(\kappa=H_-/H_+\), \(u_i=V_i^2\) and \(c_i^2\) be the lower and upper ordinary weights. Write \(X_i=h+s_i\). The proved size and spin bounds allow passage to limits with \(S\) positive and bounded, \(\gamma\to g\in(0,1/4]\), and \(w,T,\kappa\) bounded away from zero. The bounds on the upper pressure sum and the mandatory last pole give \(T\le1-1/q<1\), bounded away from one. We use \(T,w,k\) for the limits, with \(k=\lim\kappa\le1\). The first length \(d\to0\) uniformly also for varying counts. If \(d\ge d_*>0\) on a subsequence then \(S\) stays in a positive compact range. The last term in \(A\) is bounded below by a positive constant from the terminal time value (1) of the [first-axis estimate](ring-one-sided-collapse.md). Since \(A<2\), its first term \(1/W(d)\) forces \(\liminf W(d)>1/2\), whereas \(W(s)<1/2\) with \(W(l)=(h+l)\sqrt{P(l)}\). At positive limiting \(d\le s\), their squared limits are \(d^2+d+g\le s^2+s+g\), a contradiction. Therefore \(D_1=(h+d)(1+d)+\gamma\to g\).

Suppose \(s_2/h\to\infty\) on a subsequence. For all \(i\ge2\) the ratio \(X_i/s_i\) tends uniformly to one. All four positive sums in the [native interpolation equations](ring-exterior-interpolation.md) stay bounded since \(g,k>0\). Hence the lower weights with \(i\ge2\), divided by \(X_i\) or by \(s_i\), have sums with a common subsequential limit \(I\ge0\). The analogous upper sums have a common limit \(J\ge0\). Let \(a=\lim u_1/X_1\), \(b=\lim u_1/d\). Their product is \(ab=1/g\) from the first smooth corner, and both are positive and finite. Write \(\lambda=\lim c_1^2/u_1\), which exists after passage to a further subsequence since the upper sums are bounded and \(a>0\). No sign is chosen for this ratio of squares.

The four endpoint equations become
\[
 \begin{aligned}
 a+I=w+Tk, &\qquad b+I=w+T/k,\\
 \lambda a+J=T(1/g-1)-w/k, &\qquad
 \lambda b+J=T(1/g-1)-wk .
 \end{aligned}
\]
If \(k=1\), then \(a=b=1/\sqrt g\ge2\), whereas \(a\le w+T<2\). Thus \(k<1\). Subtracting gives \(\lambda=w/T\). Put \(C=w-I\), so \(a=Tk+C,\ b=T/k+C\). If \(C\le0\), then \(ab\le T^2<1\), contrary to \(ab=1/g\ge4\). Therefore \(0<C\le w\). The upper equation at \(b\) now reads
\[
 T(1/g-1)-J=w(k+1/k)+w C/T .
\]
Use \(1/g=T^2+TC(k+1/k)+C^2\) to eliminate \(k+1/k\), giving
\[
 CT[T(1/g-1)-J]=w(1/g-T^2).
\]
The bracket is positive. Since \(C\le w\), \(J\ge0\), and \(T<1\), the left side is at most \(w T^2(1/g-1)<w(1/g-T^2)\). This final strict inequality is the contradiction. The proof allows a varying number of further rods because it uses uniform convergence of \(X_i/s_i\) on the entire remaining support.

## The other axis lengths in a six-rod candidate

A useful strict terminal bound at any rod count follows without taking a limit. Put \(y=1/\sqrt{P(S)}\) and \(m_Z=q(1-\alpha\omega_1)\). The first pole has \(u_1^2/(dX_1)=1/D_1>4\), because \(D_1\le D(s)=(s/Y)(Yr)^2<1/4\). If \(u_k/Z\ge w\), then both \(A-w\) and \(B-w\) would exceed or equal their respective first contributions, contradicting \((A-w)(B-w)=T^2\le1\). Hence \(u_k/Z<w\le1-u_k\), or
\[
          m_Z^2<\frac{Z}{(1+Z)y}<1 .
\]
The second inequality follows after squaring from \(S+S^2-h(h+\gamma)-S\gamma>0\), which holds since \(sS>h(h+\gamma)\) and \(\gamma<1/4\).

For six rods all four lengths \(h,d,b,e\) are therefore bounded away from zero at full balance. Already \(h,s,S\) lie in positive compact ranges. If \(e\to0\), the time inequality \(q>1+Yr/Z\) would give \(q-r\ge1-o(1)\) while the two pressures converge together. If \(d\to0\), then \(u_1/d=\sqrt{(h+d)/(dD_1)}\to\infty\), whereas \(B=w+T/\kappa\) stays bounded. Finally \(r\) stays bounded, so \(|t|\) stays bounded in \(u_{k-1}=t^2/r\le1-w\), with \(t=f_1^D/b\) as in the [six-rod mixed projection](ring-six-second-spin.md). Thus \(b\to0\) would give \(m_Z=[e-b(a-z)t]/(b+e)\to1\). The displayed strict upper bound on \(m_Z^2\) stays below one at every limiting positive-length point even when \(sS=h(h+\gamma)\), since \(S(1-\gamma)>0\). This excludes \(b\to0\).

The conclusions concern lengths of possible solutions. They do not provide an interval exclusion in the compact positive-length region.
