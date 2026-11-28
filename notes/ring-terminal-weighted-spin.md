# A weighted second spin at a returning outer axis

Use arbitrary-length one-sided signed index-zero ring data with at least two positive finite axes, primitive smooth lattice junctions, and both outermost ordinary corners balanced. The last axis is \(E=L=(0,1)\). Its complementary row is \(R=(1,0)\); set \(z=f_1^E/e\), where \(e\) is its length. As in the [terminal time value](ring-terminal-time-value.md), set \(s\) equal to the preceding finite length sum, \(S=s+e,\ Y=h+s,\ Z=h+S,\ x=1/\sqrt{P(s)},\ y=1/\sqrt{P(S)}\). Put \(\alpha=-f_0^R,\ \beta=f_0^L,\ \gamma=j_2\beta,\ g=f_1^L,\ \rho=f_1^R\). This result uses the native two-spin time recurrence and the previous angular moment. It does not require balance at any earlier corner.

Define the combination
\[
 U=j_2+z[j_1-\alpha(1+S)]
   =j_2\left[1+\frac zZ(\alpha\beta+g-\rho)\right].
\]
The terminal balances require
\[
  U\alpha z<0,\qquad
  |U|>(\sqrt2-1)Y\sqrt{1-y^2},\qquad
  (\sqrt2-1)(1-\sqrt y)Y
       < (1+1/\sqrt y)|j_2|+\sqrt y\,\gamma/Z .                     \tag{1}
\]
In particular \(\gamma>h^2/1024\) for any number of preceding rods. This gives a necessary lower bound on a directly defined exterior time weight. The bound on \(U\) excludes the entire \(j_2=0\) slice. The [six-rod argument](ring-six-second-spin.md) gives a lower bound on \(|j_2|\) itself at that rod count. The four-rod balanced ring has only one ordinary corner.

## The native terminal jump and its sign

The [two-spin time recurrence](ring-two-spin-time-recurrence.md) at \(Z\) gives \(j_1-\alpha(1+S)=j_2(\alpha\beta+g-\rho)/Z\). At \(Y\) it gives
\[
       f_0^E=\frac{e}{s P(s)}\left[U/Y-z\alpha\right].
\]
Set \(s_*=x^2/(1-x^2),\ S_*=y^2/(1-y^2)\). As \(l_*/l=(h+l)/(h+l+\gamma)\) increases in \(l\), one has \(S/s\le S_*/s_*\), hence
\[
  \frac{e}{sP(s)}=x^2(S/s-1)\le\frac{y^2-x^2}{1-y^2}.
\]
The native inequalities give \(1-\alpha^2\ge Z(1-y^2)\ge y^2\), \((f_0^E)^2\ge y^2[y/(1-y)-x]\), and \(1/2<|z|<1\). Hence
\[
 \frac{|U/Y-z\alpha|^2}{1-y^2}
 \ \ge\ \frac{(1+y)(1-b+yb)}{y(1-b^2)^2},\qquad b=x/y.
\]
The terminal time-value bound gives \(0<b<1-y\). The displayed fraction is strictly greater than two because
\[
 (1+y)(1-b+yb)-2y(1-b^2)^2
   =(1-y)[1-b(1+y)]+2yb^2(2-b^2)>0.
\]
Since \(|z\alpha|<\sqrt{1-y^2}\), the claimed lower bound for \(|U|\) follows, and \(U\) has the sign of \(f_0^E\). To determine it, use the terminal three-row determinant with \(q=1/y,\ r=1/x\) and \(F=1-q(1-\alpha^2)\ge0\). It gives
\[
 ((q-1)f_0^E+\alpha z)^2\le F[z^2-1+(q-1)/r]<\alpha^2 z^2.
\]
Here \(F<\alpha^2\) because \(q>1\), and \((q-1)/r<1\). Also \(\alpha^2\ge1-y>0\). The inequality forces \(f_0^E\alpha z<0\). [Three-row determinant](ring-terminal-time-value.md)

## Elimination of the exterior angular potentials

The upper left-axis pole at \(Z\) has magnitude \(c_Z^2=y\). The [shifted horizon row](ring-interior-one-side.md) has upper projection \(w_Z\) there, with \(\lvert w_Z\rvert\le\sqrt{1-\omega_1^2}\). Direct multiplication of the terminal transition against the two native spatial rows of the left exterior gives complementary projection \(\rho c_Z\). Its left time projection is zero, since \(Q_{00}\) has no pole at \(Z\). Thus
\[
 Z w_Z/c_Z=\beta+\omega_1(g-\rho).
\]
No preceding angular transfer enters this reading. The right exterior norm gives \(|1-\alpha\omega_1|\le\sqrt{y(1-\omega_1^2)}\). Consequently
\[
 \begin{split}
 |\omega_1 U|&=\left|\omega_1j_2+
 z\left[j_2w_Z/c_Z-\gamma(1-\omega_1\alpha)/Z\right]\right|\\
 &\le(1+1/\sqrt y)|j_2|+\sqrt y\,\gamma/Z .
 \end{split}
\]
Now \(\lvert\omega_1\rvert\sqrt{1-y^2}\ge |\omega_1\alpha|\ge1-\sqrt y\), proving (1).

Suppose \(\gamma\le h^2/1024\). Since \(0<h<1\), the horizon skew gives \(|j_2|\le\sqrt{\gamma(h+\gamma)}\le\sqrt{2}\,h^{3/2}/32\). The terminal time-value proof gives \(y(1-y)>\sqrt h\). If \(y\le1/2\), the left side of (1) is at least \((\sqrt2-1)(1-1/\sqrt2)h\); its right side is at most \((2\sqrt2/32+1/1024)h\), since \(y>\sqrt h\) and \(Z>h\). These constants are strictly ordered in the opposite direction. If \(y\ge1/2\), then \(1-\sqrt y>\sqrt h/2\) and \(Z>S_*\ge1/3\). The corresponding lower and upper bounds are \((\sqrt2-1)h^{3/2}/2\) and \([(1+\sqrt2)\sqrt2/32+3/1024]h^{3/2}\), again incompatible. This proves the stated strict bound.

The inequalities leave a two-spin range. In particular a large exterior angular-potential difference cannot be discarded solely by setting \(j_2\) small. The last inequality in (1) tracks the part of that difference controlled by the signed horizon and right-exterior norms. [Native recurrence and algebra controls](https://github.com/JamesBrofos/5d-vacuum-black-holes/blob/research-record/scripts/ring_terminal_weighted_spin.py)

## Coupling the two terminal horizon readings

There is a further local identity independent of the number of earlier axes. Orient the penultimate vector as \(D=(1,a)\). The upper \(L,D\) and left complementary row, \(D\) readings, with the negative sign removed, are respectively \(z,\rho z-e\) at \(Y\). This follows from the same last two spatial blocks as the six-rod calculation, since these mixed products skip the preceding axes. Put \(K_Y=w_Y/c_Y,\ K_Z=w_Z/c_Z,\ \delta=1-\alpha\omega_1\). The shifted horizon projections give
\[
      Y K_Y-Z K_Z=\omega_1 e/z,\qquad
      \omega_1U=\frac{Y}{Z}j_2(\omega_1+zK_Y)-\frac{z\gamma\delta}{Z}.
\]
Thus only the penultimate shifted projection enters the residual spin term, which has coefficient \(Y/Z<1\). With the recurrence this becomes
\[
 s r^2(\omega_1 f_0^E+\delta z)
      =z[S q^2\delta-e]+\frac eZ j_2(\omega_1+z K_Y).
\]
Here \(r=1/x,q=1/y\). The two lower projections on the shifted right exterior axis give \(q\delta^2+r(\omega_1 f_0^E+\delta z)^2\le1-\omega_1^2\). This couples the measured penultimate upper and lower amplitudes. A sign contradiction for all values of \(\gamma\) from these joint inequalities remains open.
