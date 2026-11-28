# The weighted terminal comparison on a two-dimensional rectangle

Under the native weighted Cauchy–Schwarz inequality for a putative fully balanced one-sided bubble ring, write \(q=1/y,\ v=q/r,\ \mu=Y/Z,\ C=Zq,\ c=Yr=\mu C/v\). The hypotheses give \(0<y<1/2\), \(v<1-y\), \(0<\mu/v<1-y\). Let \(k=v(1-y)\), \(D=C/(1-\mu)\), \(w=\omega_1^2\), and \(M=T\kappa\). The mixed mass at the terminal pole satisfies \(0<m<1\), \(m^2<C/(1+yC)\). The necessary inequality is
\[
 (1-m)^2\le k[1-y(1-\mu)]
  \left[m^2+\mu D(w+M)-\frac{1-\mu}{1+\mu^2/v}\right].          \tag{1}
\]
Indeed the mixed first moment is \(\sum_{h<x_i<Y}(Y-x_i)V_i d_i=e(1-m)\). Its two Cauchy factors, using the weights \((Y-x_i)/x_i\) and \(x_i(Y-x_i)\), are respectively \(Y(w+M)-(1-w)+e m^2/(Zq)\) and at most \(e(Zq-e)(1-z^2)\). The upper horizon ellipse gives \((1-w)/y\ge(1-\mu)^2/(1+\mu^2/v)\), while \(1-z^2\le k\). All replaced multiplicative factors are nonnegative. [Terminal mixed moments](ring-terminal-cross-kernel.md) · [Signed ellipse and time normalization](ring-one-sided-coordinate-ratio.md)

Set \(L=1-y\), \(u=\mu\), \(N=1-u\), \(A=1+L-(1-L)u\), \(E=1+Lu\), and \(J=L+(1-L)u\). The necessary geometric bounds reduce (1) to just \((L,u)\in[1/2,1]\times[0,1]\). In detail, the squared pressure difference is
\[
 C^2-c^2=(Z-Y)[1+Z+Y-h(h+\gamma)/(sS)]<(Z-Y)(1+Z+Y).
\]
Putting \(c/C=u/v\), \(Z=yC\), and \(Y=uyC\) gives
\[
 D<\frac{y}{1-y^2-(u/v)^2(1-v^2 y^2)}
   \le\frac1{2L}.
\]
The denominator exceeds \(1-y^2-(1-y)^2=2yL>0\). Therefore \(m^2< N/A\) by the terminal mass bound and monotonicity in \(C\). The first-pole product and pressure difference also give \(M<4c^2<(1-k)^2\le(1-u)^2\), since \(u<k\). [First-pole and pressure difference estimates](ring-prefix-sign-obstruction.md)

In (1), use \(w\le1\), \(k\le L^2\), \(u/v\le L\). The bracket remains nonnegative since it began as an upper bound for a positive Cauchy factor. The strictly necessary comparison is now
\[
   (1-\sqrt{N/A})^2
   \le L^2 J\left[\frac{N}{A}+\frac{u(1+N^2)}{2L}-\frac{N}{E}\right].
                                                                    \tag{2}
\]
Here \(0\le N/A<1\), so replacing \(m\) by its upper bound lowers the left side. We shall show that (2) fails everywhere on the closed rectangle.

Use the denominator \(2AE>0\), and set
\[
 B=2L^2JN(E-A)+LJu(1+N^2)AE,\quad H=2E(A+N)-B,\quad K=H^2-16NAE^2 .
\]
The right side of (2) is \(B/(2AE)\). The two strict inequalities \(H>0, K>0\) imply \(H>4E\sqrt{NA}\), or \((1-\sqrt{N/A})^2>B/(2AE)\).

The following small finite calculation proves both polynomial inequalities. Substitute \(L=(1+t)/2\) and expand in Bernstein polynomials on the closed \((t,u)\) unit square. For power coefficients \(a_{ij}\) and degree pair \((d,n)\), the Bernstein coefficients are
\[
 b_{kl}=\sum_{i\le k,\,j\le l} a_{ij}
           \frac{\binom{k}{i}\binom{l}{j}}{\binom{d}{i}\binom{n}{j}} .
\]
Their minimum is a lower bound everywhere since the basis is nonnegative and sums to one. For \(K\) subdivide each coordinate once at its midpoint, using the half-sum de Casteljau recurrence in the checker. The calculation uses exact rational arithmetic, including on all boundaries.

| Polynomial | Degree | Number of boxes | Smallest Bernstein coefficient |
|---|---:|---:|---:|
| \(H\) | \((4,6)\) | 1 | \(9/4\) |
| \(K\) | \((8,12)\) | 4 | \(147/704\) |

Thus the native necessary inequality (1) is impossible. The computation uses no lower bound on \(\mu\), no division by \(u\) on the rectangle, and no limiting approximation. [Exact checker](https://github.com/JamesBrofos/5d-vacuum-black-holes/blob/research-record/scripts/ring_weighted_terminal_polynomial.py)

A separate calculation evaluates both weighted sums and their mixed first moment directly from the native residue matrices before imposing balance. They agree with the corresponding endpoint formulas on three exact static chains with six, eight and ten rods, and on five interval-certified rotating chains with six or seven rods. Both seven-rod controls have strictly positive Cauchy slack. The ordinary four-rod black ring has one finite axis and hence has no terminal triple of ordinary axes to which this comparison applies. [Native matrix check](https://github.com/JamesBrofos/5d-vacuum-black-holes/blob/research-record/scripts/ring_weighted_terminal_native.py)

## Removing the terminal bound q > 2

The same scalar contradiction holds on the larger physical region \(0<L<1,\ 0\le u\le L^2\). This avoids using the angular part of the bound \(q>2\) in a native proof. On \(1/4\le L\le1\) the whole rectangle \(0\le u\le1\) works again. Substituting \(L=(1+3t)/4\) in the same calculation gives a Bernstein lower bound \(35/32\) for \(H\) and a lower bound \(488215/46137344\) for \(K\) on its four quarters.

On \(0<L\le1/4\), put \(a=N/A\) and take \(0\le u\le L^2\). Then \(A-E=L-u\ge0\), so \(N/A-N/E\le0\). Also \(J\le L+u\le5L/4\), \(N^2\le1\), and the right side of (2) is at most \(LJu\le(5/4)L^4\). The left side instead satisfies
\[
 1-\sqrt a=\frac{1-a}{1+\sqrt a}
 = \frac{L(1+u)}{A(1+\sqrt a)}\ge\frac{L}{2(1+L)}\ge\frac{2L}{5}.
\]
Here \(A\le1+L\), \(0\le a<1\), and \((5/4)L^4\le (5/64)L^2 < (4/25)L^2\). Alternatively substitute \(u=L^2 v\) over the whole unit square in \((L,v)\). The exact Bernstein minima for \(H\) and \(K/L^2\) are \(4\) and \(147/704\), the latter after midpoint subdivision. The polynomial \(K\) vanishes to order two at \(L=0\), outside the physical region.
