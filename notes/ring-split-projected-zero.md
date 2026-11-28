# Six-rod split rings cannot balance with zero angular momentum in the common horizon direction

**Independently reviewed hand proof.** Consider the signed mass-normalized single-horizon system on any smooth primitive six-rod split diagram of index zero, with all finite lengths positive. If every ordinary corner balances then \(J=v\cdot j\ne0\), where \(v\) generates the common horizon-neighbor axis. This excludes the two-spin sheet \(j_2=-b j_1\) for the remaining path \(L,A,D,H,E,R\), where \(A=R=(1,0)\) and \(D=E=(b,1)\) with \(b\ne0\), up to reflection and orientation. It does not exclude the whole nonzero-\(J\) sector.

Indeed if the common direction is an exterior generator, the [arbitrary-count parallel obstruction](ring-split-spin-cancellation.md) already excludes full balance. Otherwise orient the singleton on the right. The two outermost corners cannot both have nonzero slope, so the first left finite generator is \(A=R\). A hypothetical full balance then has doubled exterior magnitudes \(q>P+1\) (right and left respectively), \(d>W=e+h\), and \(W(q+1)<d/Z\), by the [exterior winding comparison](split-ring-outer-corners.md). Both exterior momenta are nonzero.

## Time residues before balance

Let \(s,l,e\) be the lengths of \(A,D,E\), \(h\) the horizon length, \(d=s+l\), \(Y=d+h\), \(Z=Y+e\). Take \(z=f_1^A/s\) in the complementary frame \(L\). Denote the outgoing and incoming magnitudes by \(P_0,P\) at zero, \(r_0,r_1\) at \(s\), and \(q,u\) at \(Z\). Put \(\beta=f_0^L,\alpha=-f_0^R\). Write \(U=E_R\) for the right time mass, \(E_0\) for the left time mass at zero and \(V\) for the left time mass at \(s\).

At \(J=0\) both horizon-adjacent exterior time residues vanish by the [repeated-row identity](ring-split-repeated-axis.md). The right singleton gives \(U=Wu\alpha^2\) and \(j_1=Wu\alpha\) directly from the right mixed moment. The [left mixed entry](ring-split-six-no-diagonal-collapse.md) reduces to
\[
 Q_{20}(y)=\frac{j_2-szj_1/(y-s)}{y(y-Y)} .
\]
The ordinary residues and the first-time pivot give
\[
 YP_0\beta=(z-b)j_1,\qquad E_0=Y P_0\beta^2,\qquad
       V(l+h)r_0=j_1^2  \quad(z\ne0).
\]
For the last equality the residue at \(s\) is \(zj_1/(l+h)\), while its native angular square is \(z^2r_0\). At a putative balance the [angular kernel](ring-split-six-kernel.md) ensures \(z\ne0\). With only three nonzero time masses the exact corner laws are
\[
\begin{aligned}
 E_0+V+U&=1-h,\\
 e(qu-1)&=1+E_0/Z+V/(Z-s),\\
 l(r_0r_1-1)&=1+U/(Z-s),\\
 d(P_0P-1)&=1+U/Z .
\end{aligned}
\]
The following argument imposes \(P_0=P\), \(r_0=r_1=r\), \(q=u\).

## A subunit jump

Put \(m=|j_1|,k=Wq\). Then \(m^2=kU=(l+h)r V\), and \(U,V>0\). The right and interior pressures give \(e q^2>V/(Z-s)\), \(lr^2>U/(Z-s)\). As \(Z-s=W+l\), these imply
\[
 k^2>\frac{WV}{Z-s}
  =V-\frac{lV}{Z-s}
  > V-\frac{(l+h)^2r^2 V}{U}
  = V-\frac{k^2U}{V} .
\]
Thus \(V^2<k^2(V+U)<k^2\). At the left interior pole the signed time amplitude divided by \(\sqrt r\) has magnitude \(|\tau|=m/[(l+h)r]=V/m\), so \(\tau^2<1/\alpha^2\).

In the left exterior angular moment the rightmost square has weight \(1/q\), the left interior angular amplitude has magnitude \(|z|\sqrt r\), and its time amplitude has magnitude \(|\tau|\sqrt r\). Minimizing the two terms consisting of the unit time pivot and this interior square, and retaining the remote pole, gives
\[
 1\ge 1/q+\frac{rz^2}{1+r\tau^2}.
\]
Let \(F=1-1/q\). The reflected [exterior time bound](split-ring-outer-corners.md) gives \(\alpha^2\ge F+1/(P-1)\). Pressure monotonicity gives \(r>P>1\); thus \(\alpha^2>F+F^2/(r-F)=rF/(r-F)\). Combining,
\[
        z^2\le F(1/r+\tau^2)<F(1/r+1/\alpha^2)<1 .
\]
The [two-balanced-corner kernel](ring-split-six-kernel.md) now forces \(b=\pm1,\ bz>0,\ 1/2<|z|<1\). In particular \(|b-z|<1/2\). This step excludes every higher winding at all positive lengths.

## The diagonal winding

With \(|b|=1\) and \(q>P\) the [smaller-residue theorem](ring-split-repeated-axis.md) gives \(P>2\). Therefore \(\beta^2\ge1-1/P>1/2\). Also \(Y/Z>1/2\) since \(d>e+h\). By the pressure at zero,
\[
    m^2(b-z)^2=Y^2P^2\beta^2>U(Y/Z)\beta^2>U/4 .
\]
But \(Wq<d/Z<1\) implies \(m^2=kU<U\). This contradicts \(|b-z|<1/2\) and proves the statement.

## Signed controls and supplementary identities

On the same projected-zero sheet, the [third exterior moment](ring-exterior-third-moment.md) becomes \((1+d)E_0+(1+l)V-(1+e)U=(b^2-1)j_1^2\). The [repeated spatial rows](ring-split-repeated-axis.md) and the native three-axis kernel also give
\[
 \frac{e q}{W}+b^2-1=\frac{dP}{Y}(b-z)^2+\frac{l r_1}{l+h},\qquad
 \frac{e q}{W}=1+g+(b+gz)\left[\frac{dP}{Y}(b-z)-b\right],\quad g=s/(Z-s) .
\]
For the first identity sum the mixed \((D,E)\) residues. At the two left ordinary poles the repeated-row amplitudes satisfy \(E_x=(d-x)D_x/(Y-x)\), with \(D_0^2=P(b-z)^2,D_s^2=r_1\); on the right \(D_Z=e E_Z/W\) and \(E_Z^2=q\). For the second, the mixed \((A,E)\) moment reads \(b=(d/Y)P(b-z)-c\), where \(c=-\operatorname{Res}_Z(A,E)\). The terminal component of \(D\) is \([1+bc+g(1+zc)]/\sqrt q\) by the six-rod kernel. These equations do not require ordinary balance.

The [interval checker](https://github.com/JamesBrofos/5d-vacuum-black-holes/blob/research-record/scripts/ring_split_projected_zero.py) certifies signed rotating points with nonzero \(j_1,j_2\), exact ratio \(j_2/j_1=-b\), windings one and two, and unit finite axis lengths. The resulting relative gaps are about \((-0.689,-0.016,+0.735)\) and \((-0.566,-0.554,+0.849)\); all open-rod determinant signs pass. It verifies the three pressure identities, the two mixed readings, the weighted mass equality and the spatial identities directly from the original matrices. The balanced four-rod two-spin control has no left interior pole.

Independent review rederived the mixed residues and pressure inequalities and checked both winding controls. In each box the lower-gauge equations have an exact root. The native equivalence proves full spectral symmetry at that root. [Gauge equivalence](inverse-symmetry-lower-gauges.md)
