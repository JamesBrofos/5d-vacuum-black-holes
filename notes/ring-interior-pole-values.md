# The two finite values on the neighboring axes of a balanced rod

Take a finite axis \(D\) on the right of one nondegenerate horizon. Let its neighbors \(B,U\) be axes with smooth ordinary junctions, and orient their generators so that \(B=U+nD\) for an integer \(n\). Use \(U\) as the complementary generator on \(D\). Write \(X,Y=X+b\) for its endpoints in the doubled coordinate, \(b>0\) for its normalized length and \(t=f_1^D/b\). The right-hand pressure \(P(y)\) is the left exterior time reading, in spectral coordinates; it is positive and strictly decreasing at the right axis points. Indeed in the pressure law each term beyond one has a positive numerator and a positive increasing denominator. This also holds when there are finite axes on the left. Denote by \(B_*(y),U_*(y)\) the native spatial self pairings on the respective neighboring axes **with just the singular terms at \(X,Y\) removed**. They are analytic at both points. With finite or exterior neighbors their spatial constant at infinity is zero.

If both ordinary corners balance, put \(p=\sqrt{P(X)}, r=\sqrt{P(Y)}\), so \(p>r>0\). Then with \(f=t(n-t)\) the endpoint values satisfy
\[
 \begin{aligned}
 b[U_*(X)-t^2B_*(X)]&=bP'(X)t^2/p+r(1+f^2)-2p f,\\
 b[B_*(Y)-(n-t)^2 U_*(Y)]&=-bP'(Y)(n-t)^2/r+p(1+f^2)-2r f.               \tag{1}
 \end{aligned}
\]
In particular the second left side is positive for every winding and every real angular jump. Its angular part is \(p(f-r/p)^2+p-r^2/p\). If \(|n|\le1\), then
\[
                 b[B_*(Y)-(n-t)^2 U_*(Y)]\ \ge\ 9p/16 .                 \tag{2}
\]
Indeed \(f\le n^2/4\le1/4\); for \(f\ge0\) the angular part is at least \(p(1-f)^2\), while for \(f<0\) it exceeds \(p\). The bound holds at finite positive separation. The four-rod ring has no finite axis with two ordinary endpoints, and supplies no instance of (2).

In the common middle frame the determinant of the two neighboring spatial rows is \(t/(y-X)+(n-t)/(y-Y)\), up to a sign. The native spatial determinant there is \(-P(y)\), by the exterior time cofactor. Consequently the determinant of the neighboring Gram matrix is \(-P(y)[t/(y-X)+(n-t)/(y-Y)]^2\). The mixed entry is regular at both nodes. The regularized diagonal entries arise from
\[
 M_{BB}=B_*-p/(y-X)-r(n-t)^2/(y-Y),\qquad M_{UU}=U_*+p t^2/(y-X)+r/(y-Y).
\]
Equating the simple-pole coefficients at the two nodes gives (1), after using the double-pole coefficients \(P(X)=p^2, P(Y)=r^2\). This is the finite-separation version of the [isolated-collision obstruction](ring-collapsing-interior-axis.md). The [native checker](https://github.com/JamesBrofos/5d-vacuum-black-holes/blob/research-record/scripts/ring_interior_pole_values.py) keeps all four own-pole magnitudes separate on exact static and certified rotating controls. The signs of the other-pole contributions can depend on the position of the horizon. No universal upper bound on the left side of (2) is asserted here.
