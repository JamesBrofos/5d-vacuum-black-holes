# Exterior moments of a collapsing one-sided bubble ring

Take normalized signed one-sided index-zero data \(L,H,A_1,\ldots,A_k,R\), \(k\ge2\), with \(A_1=L\) after orientation, positive lengths, primitive generators and unimodular ordinary corners. Write \(h\) for the horizon length, \(d=s_1\) for the first finite length, \(s_i\) for cumulative finite lengths, \(S=s_k\), \(X_i=h+s_i\), \(Z=h+S\). Put \(\gamma=j_2 f_0^L\in[0,1-h]\). In a shrinking sequence \(Z\to0\), the following statements hold.

* If the relative gaps at the first and last corners tend to zero and the product of all outgoing/incoming ratios tends to one, then \(\gamma\to0,\ |j_2|\to0,\ |j_1|\to1\). This includes vanishing relative gaps at every corner of a fixed diagram. The argument permits varying counts provided that the stated product condition holds.
* With exact full balance, \(\gamma=O(Z),\ |j_2|=O(Z),\ d=O(h(h+\gamma)),\ 1-\omega_1^2=O(Z)\), and \((1-\alpha\omega_1)/Z\to1\), where \(\alpha=-f_0^R\). All these estimates are independent of the number of finite rods.
* At full balance before taking limits, \(|j_2|>|\omega_1|(h+\gamma)\sqrt{\gamma/(1-h-\gamma)}\). Together with the [weighted outer-axis bound](ring-terminal-weighted-spin.md) this gives \(|j_2|>h^{9/4}/(64\sqrt2)\).

On the one-sided six-rod diagram these estimates exclude complete collapse under exact balance. [Six-rod application](ring-six-collapse-exclusion.md)

## The two endpoint sums

Use \(P_i=1+1/s_i+\gamma/(s_iX_i)\), \(D_i=s_iX_iP_i=X_i(1+s_i)+\gamma\), \(U=h+\gamma\) and \(w=\omega_1^2\). Denote the positive horizon and left exterior pivots by \(H_-,H_+,\ell\) in the [interpolation notation](ring-exterior-interpolation.md); put \(T=\ell H_+\), \(\kappa=H_-/H_+\). Let \(c_i\) denote the left upper axial amplitude; let \(V_i,R_i\) be the right lower amplitudes for \(R+\omega_1t_R,R\). Write \(u_i=V_i^2\), \(m_i=R_iV_i\). The [exterior cofactor](ring-exterior-duality.md) and [angular norms](ring-interior-one-side.md) give
\[
 R_i^2=P_i c_i^2,\quad \sum m_i=1,\quad \sum c_i^2=1-T,\quad \sum u_i=1-w,
 \qquad j_2^2=T\gamma U .
\]
At the first ordinary pole, \(u_1=1/l_2\), with \(l_2\) the incoming doubled magnitude there. The last lower pivot \(u=2r_R^-\) contributes \(u_k=u\delta^2\), \(\delta=1-\alpha\omega_1\). This occurrence of \(u\) denotes the positive native pivot, whereas the indexed \(u_k\) denotes its projected weight. The shifted time value gives \(1-\alpha^2\ge Z(1-1/P_k)>0\), for every primitive last direction \((m,1)\) after orientation. Thus
\[
      \tau:=u_k/Z\ \ge\ u Z(1-1/P_k)^2/4.                             \tag{1}
\]
Indeed \(\delta\ge1-|\alpha|\ge(1-\alpha^2)/2\). [Terminal time value in general winding](five-rod-outer-gram.md)

Let \(\Pi\) be the product of outgoing/incoming doubled pivot ratios at all ordinary corners. The horizon product law gives \(H_- R_-=T\Pi\) for the lower pivot \(R_-\) of \(A_1\). The four interpolation identities become
\[
\begin{aligned}
 A:=\sum u_i/X_i &=w+T\kappa, &
 B:=\sum u_i/s_i &=w+T\Pi/\kappa,\\
 C:=\sum c_i^2/s_i &= [T(1-\gamma)-w\gamma\kappa/\Pi]/U, &
 \gamma\sum c_i^2/X_i &=T(1-U)-wU/\kappa .
\end{aligned}                                                          \tag{2}
\]
In particular \(\kappa^2<\Pi\), since \(B>A\), and \(T\kappa(1-U)\ge wU\). At full balance \(0<\kappa<1\); the outer projection implies \(w>0\) there since the terminal pivot exceeds one. Thus \(T>wU/(1-U)\). The claimed physical-spin bound follows. For its stated power in \(h\), the [terminal value](ring-terminal-time-value.md) gives \(1-y>\sqrt h\) with \(y=1/\sqrt{P_k}\); use \(|\omega_1|\ge(1-\sqrt y)/\sqrt{1-y^2}>h^{1/4}/(2\sqrt2)\), \(U\ge h\), and \(\gamma>h^2/1024\). [Endpoint moment derivation](ring-exterior-interpolation.md) · [Product law](general-index-form.md)

## A limit allowing small conical gaps

Suppose \(Z\to0\) and pass to a subsequence with \(\gamma\to g>0\). Near outer balance gives \(u/\sqrt{P_k}\to1\); in particular \(u\to\infty\). Since \(u\delta^2\le1-w\) and \(|\alpha|<1\), we have \(w\to1\). Also \(1-T\le S C\le S/U\to0\). Equation (2) bounds \(\kappa\) away from zero and \(\limsup\kappa\le1\); pass to a subsequence with \(\kappa\to k>0\). Consequently
\[
 A\to1+k,\quad B\to1+1/k,\quad C\to1/g-(1+k).
\]
Cauchy–Schwarz in \(1=\sum R_i V_i\) gives \(1\le A\sum X_iP_i c_i^2\le A C\max_i D_i\). The maximum tends to \(g\), uniformly in the number of poles. Hence \(g(1+k)^2\le k\), or \((1+k)(1+1/k)\le1/g\).

But the first pole alone gives \((u_1/X_1)(u_1/d)\to1/g\), by near balance and \(D_1\to g\). The separate last pole contributes at least \(\sqrt g/4-o(1)\) to both sums. This follows from (1), since \(Z\sqrt{P_k}\ge\sqrt\gamma\) and \(P_k\to\infty\). Thus \(AB\) has limit strictly greater than \(1/g\). This contradiction proves \(\gamma\to0\), and \(j_2^2=T\gamma U\) now gives \(j_2\to0\). The [common exterior third moment](ring-exterior-third-moment.md) gives \(j_1^2-j_2^2=1-h-2\gamma+\mu_R\), where \(0\le\mu_R\le S(1-h-\gamma)\), proving \(|j_1|\to1\).

## A rate at exact full balance

Now \(\Pi=1\), \(u_1=1/\sqrt{P_1}\), and \(u=\sqrt{P_k}=:q\). From (2),
\[
 u_1\le A X_1<2X_1,\qquad d=D_1 u_1^2/X_1<4X_1 D_1,\qquad
 \kappa\le4D_1 .
\]
The last inequality follows from \(u_1/d=X_1/(D_1u_1)>1/(2D_1)\) and \(\kappa B=\kappa w+T\le2\). Since \(D_1\to0\), the length estimate yields \(X_1=h+d=O(h)\) and \(d=O(h(h+\gamma))\).

The same Cauchy–Schwarz inequality now has the exact second factor
\[
 \sum X_i P_i c_i^2= U C+(1-T)+\sum X_i c_i^2
          =1-\gamma(T+w\kappa)+\sum X_i c_i^2 .
\]
Therefore \(\gamma\kappa AB\le A-1+A\sum X_i c_i^2\). Distinctness of the first and last ordinary poles gives \((A-\tau)(B-\tau)\ge u_1^2/(X_1d)=1/D_1\), so \(AB\ge1/D_1+B\tau\). Using \(T=1-\sum c_i^2\) and \((D_1-\gamma)/D_1=(1+d)u_1^2/d\) gives
\[
 \gamma T\tau +(1-w)\le \kappa(1+d)u_1^2/d+\sum_i(A X_i-\kappa)c_i^2.             \tag{3}
\]

If \(\gamma/Z\to\infty\) along a subsequence, \(D_1/\gamma\to1\), \(T\to1\) by \(1-T\le S/U\), and \(w\to1\). Equation (2) gives \(\kappa\ge wU/[T(1-U)]\), so \(AZ<\kappa\) eventually. The sum on the right of (3) is then nonpositive. Since \(\kappa u_1/d\le T+\kappa w\), \(\kappa=O(\gamma)\), \(d=O(h\gamma)\) and \(u_1\le1-w\), the remaining term yields \(\gamma T\tau=O(\gamma u_1)=O(\gamma h)\). By (1), \(\tau\ge(1-o(1))\sqrt\gamma/4\), so \(\gamma=O(h^2)\), incompatible with \(h\le Z\to0\) and \(\gamma/Z\to\infty\). This proves \(\gamma=O(Z)\) and hence \(|j_2|=O(Z)\).

Finally the same two sums give an exact distance-weighted square
\[
 \sum_i\frac{(V_i-X_iR_i)^2}{X_i}
     =T\kappa-(1-w)-\gamma(T+w\kappa)+\sum_i X_i c_i^2
     \le T\kappa+Z(1-T)=O(Z),
\]
since \(\kappa\le4D_1=O(Z)\). The last summand is \(q(\delta-Z)^2/Z\). Hence \(\delta=Z[1+O(1/\sqrt q)]\) and \(1-w\le2\delta=O(Z)\).

The four-rod control distinguishes the first and last poles. On the regular Pomeransky–Sen’kov family with the LT parameter \(t=2\), let \(v=\omega_1^2\uparrow1\). Then \(S=(1-v)/[v(2+v)],\ h=(1-v)/(2+v)\) and \(\gamma=v(1+v)/(2+v)^2\to2/9\). Its sole ordinary pole consumes both of the weights used separately in (1)–(3). [Balanced family](../scripts/ring_family.py) · [Exact identities and native controls](https://github.com/JamesBrofos/5d-vacuum-black-holes/blob/research-record/scripts/ring_one_sided_collapse.py)

## A shrinking first axis even when outer lengths persist

For fixed returning one-sided diagrams with \(A_k=L\) and all ordinary relative mismatches tending to zero, \(h\to0\) already forces \(d\to0\) without assuming \(S\to0\). Suppose along a subsequence \(d\ge d_*>0\). The first/last angular mass bound [excludes \(S\to\infty\) on such a subsequence](ring-interior-one-side.md); alternatively the terminal inequality (1) of the [retained time value](ring-terminal-time-value.md) with \(1-\alpha^2\le1\) implies \(q-1\ge (Y/Z)r(1+S)/(1+s)\). As \(S\to\infty\), \(q\to1\) at near balance whereas \(Y/(1+s)\) stays bounded below. Pass therefore to finite limits of \(s,S,\gamma\). The positive first and last pressures converge and the near-balance pivots converge to their positive square roots.

Since \(\kappa^2<\Pi\to1\) we have \(A\le2+o(1)\). By (1) the last pole contributes a positive lower limit to \(A\), and the first contributes \(1/[(h+d)\sqrt{P(d)}]+o(1)\). Thus the limit of \(W(d)=(h+d)\sqrt{P(d)}\) is strictly larger than \(1/2\). At the final two corners the strict inequality \(q>1+(Y/Z)r\) passes to the weak limit. The limiting terminal length is positive, since \(e\to0\) would give \(q-r\to0\) and \(Y/Z\to1\). The elementary [terminal comparison](six-rod-terminal-zero.md) then gives \(\lim W(s)\le1/2\). Indeed at \(h=0\) and limiting \(c=W(s)\ge1/2\), the affine expression \(W(S)^2-(S+c)^2=(1-2c)S+\gamma-c^2\) starts negative at \(S=s\) and cannot increase. But the limiting function \(W(l)^2=l^2+l+\gamma\) is strictly increasing for \(l\ge d_*\), contradicting \(d\le s\).
