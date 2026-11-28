# The balanced terminal pressure exceeds four on every one-sided bubble ring

Take the fully balanced signed one-sided index-zero system with primitive smooth corners and at least two finite axes. Let \(s<S\) be the last two cumulative finite lengths, \(Y=h+s\), \(Z=h+S\), and let \(r=\sqrt{P(s)},q=\sqrt{P(S)}\). Then \(q>2\), or equivalently \(P(S)>4\). In particular \(S<1/2\). No winding of the preceding axes and no spin sign is prescribed. The proof combines the [terminal mixed angular moment](ring-terminal-cross-kernel.md) with the [time value](ring-terminal-time-value.md).

Set \(y=1/q,\ \nu=q/r,\ k=(q-1)/r=\nu(1-y),\ c=Yr,\ C=Zq\). The two terminal balances force \(\nu<1-y\) and \(c<1/2\). The latter is the native terminal estimate. For the former, the starred-length time bound gives \(A(1/r)<(1-y)A(y)\) with \(A(v)=(1-h_*)v+h_*/v\), while \(A(1/r)/A(y)>\nu\) by \(h_*>0\). [Time bound with starred lengths](ring-terminal-time-value.md)

The retained terminal time value and \(1-\alpha^2\le y\) give
\[
 c\le (1-y)C\,[1-(C-c\nu)(1-y^2)] .
\]
Here \(e=Z-Y=y(C-c\nu)\). The maximum of the quadratic expression in \(C\) on the whole real line gives
\[
 4c(1+y)\le[1+c k(1+y)]^2,\qquad
 c\le\frac{1}{(1+y)(1+\sqrt{1-k})^2}.
\]
Indeed the roots in \(c(1+y)\) are \((1\pm\sqrt{1-k})^{-2}\); this variable is strictly less than one. In particular if \(y\ge1/2\) then \(k<(1-y)^2\le1/4\) and \(c<1/5\).

Put \(U=h+\gamma\), \(w=\omega_1^2\), \(T=\ell H_+\), \(M=T\kappa\), and \(A=w+M\). At the first ordinary pole the product of its lower projected contributions to the endpoint sums \(A\) and \(w+T/\kappa\) is \(1/D_1\), with \(D_1=(h+d)(1+d)+\gamma\). Thus \(M\le D_1(w+M)(wM+T^2)\). Since \(D_1\le D(s)=sY r^2<c^2\) and \(w,T,M<1\), it follows that \(M<4c^2\). [First projected pole](ring-first-confluent-pole.md)

Orient the last two finite directions as \((1,1),(0,1)\), write \(z=f_1^E/e\in(1/2,1)\), and adopt the mixed masses \(m=m_Z>0,\ t=-m_Y/z\). Write \(B=1-z^2\), \(G_0=m+(1-z)t\). The terminal mixed Cauchy inequality gives
\[
 G_0^2\le [w+M-t^2/c-m^2/C]\,[c z(2-z)-CB-\kappa\Lambda_0^2/(TU)] .
\]
Both factors are nonnegative and the second is at most \(c\), so \(G_0^2+t^2\le Ac\). In the terminal determinant, substituting \(m=q(1-\alpha\omega_1)\) and \(t=-r(\omega_1 f_0^E+zm/q)\) gives
\[
 [z(1-m)-kt]^2\le w[1-q(1-\alpha^2)] (k-B)\le k-B .
\]
In particular \(0\le B\le k\). For \(y\ge1/2\), \(z\ge\sqrt{1-k}>k\), and \(\lambda=k/z-(1-z)\in[0,k]\). The lower bound follows from \(k\ge1-z^2\), the upper from \(\lambda-k=(1-z)(k/z-1)\le0\). The determinant implies
\[
 G_0+\lambda t\ge 1-\sqrt{k-B}/z\ge1-\sqrt{k}.
\]
Consequently \((1-\sqrt k)^2\le(1+k^2)Ac\). For \(y\ge1/2\) its left side is strictly greater than \(1/4\), while its right side is less than \((17/16)(29/25)(1/5)=493/2000<1/4\). This proves \(q>2\). With \(\gamma<1/4\), the pressure equation now gives \(3S^2<S+1/4\), hence \(S<1/2\).

The balanced four-rod Pomeransky–Sen'kov ring has a single ordinary node. The proof needs the distinct first pole and the terminal triple. [Original-matrix checks of the mixed inequalities](https://github.com/JamesBrofos/5d-vacuum-black-holes/blob/research-record/scripts/ring_terminal_cross_kernel.py)
