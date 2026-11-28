# Equal absolute spins are necessary at a collapsing diagonal split-ring horizon

**Independently reviewed hand proof.** Suppose a fixed smooth primitive index-zero diagram has finite axes on both sides and its common horizon-neighbor direction is \(v=(m,n)\), with \(|m|=|n|=1\) in the asymptotic axis basis. Consider signed native data with total length \(Z=d+h+e\to0\) and every ordinary relative gap tending to zero. Here \(d,e\) are the total finite lengths on the left and right and \(h>0\) is the horizon length. Necessarily
\[
 |j_1|,|j_2|\longrightarrow\tfrac12,\qquad m j_1+n j_2\longrightarrow0,
 \qquad d/Z,e/Z\longrightarrow\tfrac12,\qquad h/Z\longrightarrow0 .
\]
On each side the entire distance-weighted exterior time mass concentrates at its exterior ordinary pole. For the six-rod path \(L,A,D,H,E,R\), \(v_A=R=(1,0),v_D=v_E=(b,1),b=\pm1\), let \(l\) be the length of \(D\). Then in addition \(h^2/(l Z)\to0\) and \(l/Z\to0\). These conditions restrict possible degeneration and do not assert the existence of such sequences.

## The two pressure limits

Pass to any subsequence on which all masses, spins and dimensionless length fractions converge. Moment boundedness guarantees such a further subsequence. Write \(M=\lim E_R,N=\lim E_L\), so \(M+N=1\), \(|j_1|\to M\) and \(|j_2|\to N\) by the [third exterior moment](ring-exterior-third-moment.md). Set \(j=\lim|m j_1+n j_2|\), and write \(r=\lim Y/Z, w=\lim W/Z\) with \(Y=d+h,W=e+h\). Thus \(r+w\ge1\). The [repeated-horizon budgets](ring-split-collapse.md) give \(j\le\min(M,N)\), since the two native determinants are at most \(1+o(1)\). With \(m,n\) both nonzero, neither mass can be zero: otherwise the nonvanishing exterior spin would give \(j\ge1\).

Let \(\ell=-2r_L^+\), \(t=(f_0^L)^2\) and let \(\pi^2\) be the left corner pressure. The separate left budget gives
\[
 E_L+h\ \ge\ |m j_1+n j_2|/\sqrt{T_L^0}+(d+h/2)\ell t .
\]
Here \(\ell/\pi\to1\), \(t\ge1-1/\ell\), \(d\pi^2\ge E_R/Z\). Since \((d+h/2)^2\ge dY\), taking the limit yields
\[
          N-j\ge\sqrt{r M},\qquad M-j\ge\sqrt{w N}.
\]
The second inequality follows by reflection. Together with \(r+w\ge1\), these inequalities also apply to every other noncoordinate horizon winding with both entries nonzero.

For a diagonal direction with both entries of magnitude one, the alternative \(j=M+N\) violates \(j\le\min(M,N)\). Hence \(j=|M-N|\). Suppose \(M\le N\); the other ordering interchanges the sides. The first square bound gives \(r\le M\), so \(w\ge 1-r\ge N\). The second gives \(M\ge M-j\ge N\), proving \(M=N=1/2,j=0\). Both square bounds now force \(r=w=1/2\). This proves the length fractions, as \(r+w=1+\lim h/Z\); the result is independent of the subsequence.

In this limit the pressure gives \(\liminf Y\ell\ge1/2\). Since \(Y\ell t\le E_L\to1/2\) and \(t\ge1-o(1)\), \(Y\ell t\to1/2\). Nonnegativity of the time masses leaves zero mass at every other node. Reflection gives the same on the right.

## The middle left axis in six rods

Use the [six-rod angular kernel](ring-split-six-kernel.md), before imposing balance. Let \(s=d-l\), write \(P_0,P\) for the outgoing and incoming magnitudes at zero and \(r_0,r_1\) for those at \(s\). Let \(z=f_1^A/s\) in the complement \(L\) on \(A\). Positivity of the isolated terminal derivative square gives
\[
 0\le s^2(1-z^2)+(Pz^2-P_0)dY+[r_1-r_0(b-z)^2]l(l+h).
\]
In particular \(z\) cannot tend to zero on a subsequence. Indeed divide by \(P dY\). The first coefficient satisfies \(s^2/(PdY)\le1/P\to0\). The second term tends to \(-1\) along such a subsequence. The pressure monotonicity of \(t\sqrt{\mathrm{pressure}(t)}\) gives
\[
 \frac{r_1 l(l+h)}{P dY}\le1+o(1)
\]
using \(P_0/P,r_0/r_1\to1\). Since \(b^2=1\), the last term is then \(o(1)\), a contradiction.

The left angular amplitude at \(s\) has absolute value \(|z|\sqrt{r_0}\). The [angular minimizer](ring-split-collapse.md) has \(|k|\le1\) and \(|c_s-ku_s|\le1\). Since \(r_0\to\infty\) and \(\liminf |z|>0\), there is a constant \(c>0\) with \(u_s^2\ge c r_0\) eventually. The time mass at this interior node tends to zero, forcing \((l+h)r_0\to0\). The pressure formula there gives \(l r_0r_1\ge E_R/(Z-s)\ge E_R/Z\). Thus \((l+h)^2/(l Z)\to0\), proving both stated rates. The ordinary balanced four-rod ring has neither the left interior node nor this diagonal shrinking circle.

The [exact checker](https://github.com/JamesBrofos/5d-vacuum-black-holes/blob/research-record/scripts/ring_split_diagonal_collapse.py) verifies the pressure and angular estimates at both orientations on physical signed data, including a rotating split control; it checks the small integer-winding implication by exact algebra.
