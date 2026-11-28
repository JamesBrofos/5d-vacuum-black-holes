# The last ordinary mass suffices in the one-sided classification

In the [one-sided classification](ring-one-sided-classification.md), both the two-node horizon ellipse and the bound \(q>2\) can be removed. Write \(y=1/q,\ L=1-y,\ u=Y/Z,\ v=q/r,\ k=vL,\ N=1-u,\ J=L+(1-L)u\). The native endpoint relation gives \(u<k\); in the present argument it suffices that \(0<u\le L<1,\ 0<k\le L^2\). Use the already established \(m^2<C/(1+yC),\ C/(1-u)<1/(2L)\), and \(M<4c^2<(1-k)^2\le N^2\). Thus \(m^2\le a=N/A\), where \(A=N+L(1+u)>0\). None of these bounds uses the sign of a mixed mass at an earlier axis.

The sum of all ordinary weights of the shifted right exterior axis is \(1-w\). Its nonnegative weight at the last node is \(y m^2\), even before balance if the measured terminal incoming magnitude is used. Hence \((1-w)/y\ge m^2\). In the original weighted Cauchy inequality this gives
\[
 (1-m)^2\le kJ\left[ D_0u(w+M)-u m^2/N\right],
 \qquad D_0=C/N .
\]
The bracket must be nonnegative. Replace \(k\) by \(L^2\), use \(w\le1\) and the stated bounds on \(M,D_0\), then rearrange. The two necessary inequalities are
\[
           (1-m)^2+s m^2\le d,\qquad m^2\le a,\quad
    s=\frac{L^2 J u}{N},\qquad d=\frac{L J u(1+N^2)}2 .                 \tag{1}
\]
The four-rod ring has exactly one ordinary node. Its \(m=1\) saturates the terminal ordinary norm; the distinct first pole used for the upper bound on \(m^2\) is absent.

The scalar contradiction has one polynomial and no square roots. Adding \((L/2)(m^2-a)\le0\) to the first defect in (1) gives
\[
 F=(1+s+L/2)m^2-2m+1-d-La/2\le0.
\]
With \(U=1+s+L/2>0\) and \(V=1-d-La/2\) one has \(U F=(Um-1)^2+U V-1\). Put \(u=L z\), so \(0\le z\le1\). The polynomial
\[
 P(L,z)=\frac{[2N+2L^2Ju+LN][2A-LJu(1+N^2)A-LN]-4AN}{L^2}
\]
is exactly \(4AN(UV-1)/L^2\). Its denominators cancel identically after substitution. On the whole closed unit square in \((L,z)\) its bidegree is \((11,7)\) and its smallest Bernstein coefficient is \(16/55\). This proves \(F>0\) for every real \(m\) satisfying the native bounds, for every \(0<L<1\) and \(0\le u\le L\). The mixed Cauchy argument now uses a single mandatory ordinary square at the final step. [Exact one-box comparison](https://github.com/JamesBrofos/5d-vacuum-black-holes/blob/research-record/scripts/ring_terminal_mass_discriminant.py) · [Original signed pole checks](https://github.com/JamesBrofos/5d-vacuum-black-holes/blob/research-record/scripts/ring_weighted_terminal_native.py) · [Endpoint norm and terminal mass](https://github.com/JamesBrofos/5d-vacuum-black-holes/blob/research-record/notes/ring-exterior-interpolation.md)
