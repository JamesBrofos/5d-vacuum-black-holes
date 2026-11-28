# A second angular momentum required by the two outer balances

Consider the one-sided six-rod, single-horizon signed system with three positive finite axis lengths \(d,b,e\) in that order. Assume primitive axial lattice generators, smooth lattice junctions, index zero, positive horizon length \(h\), spectral symmetry and strict endpoint signs. Balance at its last two ordinary corners requires
\[
                    |j_2|>\frac{h^{3/2}}{6\sqrt 2}.
\]
The first ordinary corner can have any conical gap. The dimensionless \(j_2\) refers to the circle that shrinks on the left exterior axis. Reversing the interval order exchanges the corresponding angular coordinate. The bound is uniform as any of the three axis lengths shrink or diverge at a fixed \(h\); it leaves an open two-spin range. The ordinary balanced four-rod ring has a single finite axis.

## The three ordinary upper residues

Orient the first and last finite axes as \(L=(0,1)\). The terminal and penultimate theorems permit only the middle axis \((1,a)\) with \(a=\pm1\), and \(1/2<|z|<1\), \(az>0\), where \(z=f_1^E/e\) and the last complementary row is \(R=(1,0)\). Use complementary row \(L\) on the middle axis and set \(t=f_1^D/b\). Write \(s=d+b,\ S=s+e,\ X=h+d,\ Y=h+s,\ Z=h+S\), and \(r=\sqrt{P(s)},\ q=\sqrt{P(S)}\) for the two balanced positive magnitudes. Set \(x=1/r,\ y=1/q\). [Native terminal and penultimate bounds](ring-interior-one-side.md)

For the upper pole at \(X,Y,Z\), denote the projections of the left exterior axis, horizon row and first finite axis by \(c_i,B_i,D_i\), respectively. The sign of the negative rank-one residue has been removed. Define \(m_i=c_iD_i\). The native mixed \(L,A_1\) pairing skips the horizon and depends only on the angular transfers after \(A_1\). Multiplying the three spatial rows gives
\[
 m_Y=-zt,\qquad m_Z=\frac{e-b(a-z)t}{b+e},\qquad \sum_i m_i=1.
\]
The last relation is the mixed coefficient at infinity. The mixed \(L,D\) reading at \(Y\) is \(-z\), and the mixed \(L,E\) reading at \(Z\) is \(-1\), so \(c_Y^2=xz^2,\ c_Z^2=y\). No spin vanishes in this calculation. [Native angular transfers](https://github.com/JamesBrofos/5d-vacuum-black-holes/blob/research-record/scripts/ring_six_second_spin.py)

Let \(\beta=f_0^L,\ \gamma=j_2\beta,\ \epsilon=h+\omega_2j_2,\ M=(-2r_L^+)(2r_H^+)\) and \(w_i=B_i-\omega_2c_i\). The left horizon transfer, shifted-row moment and time skew give
\[
 s_i m_i=(s_i+\epsilon)c_i^2+j_2c_iw_i,\quad
 \sum c_i^2=1-M,\quad \|w\|<1,\quad
 M(\omega_2-\beta)^2<1,\quad j_2^2=M\gamma(h+\gamma),
\]
with \(s_i=d,s,S\). In particular \(0<M<1\) and \(\sqrt M\,|\beta|<1\) (if \(j_2=0\), the time skew gives \(\beta=0\)). Also \(\epsilon\ge h+\gamma-\sqrt{\gamma(h+\gamma)}>h/2\) because \((h/2+\gamma)^2-\gamma(h+\gamma)=h^2/4\). [Shifted-row and mixed moments](ring-interior-one-side.md)

Set \(k=Sb(a-z)/[s(b+e)z]\). Then \(0<k<1\), since \(bS<s(b+e)\) and \(0<(a-z)/z<1\). Elimination of \(t\) from the two outer mixed readings gives the exact relation
\[
 \frac{Se}{b+e}-Zy+kYxz^2
   = (\epsilon-h)(y-kxz^2)+j_2(c_Zw_Z-kc_Yw_Y).                       \tag{1}
\]
Here \(Se/(b+e)>e\). The terminal time minor \(q>1+Yr/Z\) implies \(e-Zy>Z(1-y)(1-x/y)\). Also \(0<y-kxz^2<1\) and \(|c_Zw_Z-kc_Yw_Y|<1\) by Cauchy–Schwarz. As shown below \(x/y<1-y\), so (1) requires
\[
          Z y(1-y)< |j_2|(1+|\omega_2|)<\frac{3|j_2|}{\sqrt M}.            \tag{2}
\]
For \(j_2=0\) the first strict inequality already contradicts balance. The last strict inequality for nonzero \(j_2\) uses \(\sqrt M\,|\omega_2|<2\).

## Uniformity in all three axis lengths

The [sharpened terminal time value](ring-terminal-time-value.md) gives \(h\le h_*<1\) and
\[
 A(x)\le A(y)\frac{(1-y)(1+x^2/y)}{1+y}<(1-y)A(y),\qquad
 A(v)=(1-h_*)v+h_*/v.
\]
The factor \(A(x)/A(y)\) is strictly greater than \(x/y\). Since \(A(x)<A(y)\), \(x<y\) implies \(y>\sqrt{h_*/(1-h_*)}\), the position of the minimum. Hence \(A(y)<2(1-h_*)y\) and \(A(x)\ge2\sqrt{h_*(1-h_*)}\). In particular
\[
 x<y(1-y),\qquad y(1-y)>\sqrt h,\qquad x>2h.
\]
The third inequality follows from \(h/x\le A(x)<2y(1-y)\le1/2\). Since \(S\ge y^2/(1-y^2)\), also \(Z(1-y)>y^2/(1+y)>h/2\).

If \(M\ge(1-y)^2/2\), equation (2) now gives the claimed strict lower bound. If \(M<(1-y)^2/2\), all three \(c_i^2\) exceed \(h/2\). At \(Y\) this follows from \(|z|>1/2\), and at \(Z\) from \(c_Z^2=y>\sqrt h\). At \(X\) the three-pole norm identity gives
\[
 c_X^2=1-M-xz^2-y>(1-y)^2-M>(1-y)^2/2>h/2 .
\]
This step uses exactly three ordinary poles. It does not assume a lower bound on the first axis length or its upper residue.

It remains to consider \(|j_2|\le h^{3/2}/(4\sqrt2)\); larger values satisfy the result. The bound on each \(|c_i|\) and \(\|w\|<1\) give \(\epsilon c_i^2+j_2 c_iw_i>(h/4)c_i^2\). Sum the three transfer relations and use \(\sum m_i=1\):
\[
 M=\sum_i\frac{\epsilon c_i^2+j_2c_iw_i}{s_i}>\frac h{4S}(1-M).
\]
Thus \(Z\sqrt M>(h+S)\sqrt{h/(4S+h)}\ge\sqrt3\,h/2\), by \((S-h/2)^2\ge0\). Equation (2) yields \(|j_2|>h^{3/2}/(2\sqrt3)\) in this case. Combining the alternatives proves the bound. Only the scalar analytic part of the terminal-time-value estimate is needed here; its final Bernstein constant is unused.

## Remaining two-spin constraint

For a further independent test let \(q_1\) be the positive outgoing residue at the first ordinary pole, \(\sigma=m_X\), and \(\rho=f_1^R\) the right exterior angular potential. For the native left exterior *complementary* angular row, denote its projection onto each ordinary upper pole by \(g_i\). The three pairs of projections in the native upper-pole normalization are
\[
 (c_X,g_X)=\frac{(\sigma,\rho\sigma-(b+e)t)}{\sqrt{q_1}},\quad
 (c_Y,g_Y)=\frac{(z,\rho z-e)}{\sqrt r},\quad
 (c_Z,g_Z)=\frac{(1,\rho)}{\sqrt q}.
\]
Indeed only the spatial suffix and the fixed right exterior block enter the mixed readings against a left exterior row. The native left *time* row has zero projection on all three poles because its self-pairing \(Q_{00}\) has poles only at zero and \(h\). The shifted horizon row in the left frame consequently gives
\[
 x_i w_i=(\beta+\omega_1 f_1^L)c_i-\omega_1 g_i
\]
where \(x_i=X,Y,Z\). Let \(\Delta=j_2[\beta+\omega_1(f_1^L-\rho)]\), \(J=j_2\omega_1\). With the signed native upper projections, the three necessary equalities are
\[
\begin{aligned}
 Xd q_1 &= [X(d+\epsilon)+\Delta]\sigma+J(b+e)t,\\
 -Ys t r &= [Y(s+\epsilon)+\Delta]z+Je,\\
 ZS q m_Z &= Z(S+\epsilon)+\Delta .
\end{aligned}
\]
No division by \(\sigma\) was used. Eliminating \(\epsilon,\Delta\) gives a scalar angular constraint on \(J\); its sign does not follow from the terminal ratios alone. A complete two-spin exclusion remains open. [Native complement and mixed rows](https://github.com/JamesBrofos/5d-vacuum-black-holes/blob/research-record/scripts/ring_six_second_spin.py) · [Exterior pressure and pole support](general-corner-products.md)
