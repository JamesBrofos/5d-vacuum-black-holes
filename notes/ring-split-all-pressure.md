# The second finite generator excludes a balanced split ring at every count

**Hand proof with exact arithmetic and original-matrix interval controls, independently reviewed.** Suppose the signed, mass-normalized single-horizon diagram has primitive integral generators, smooth ordinary axis corners, positive lengths, and finite axes on both sides. If its smaller-pivot side contains at least two finite axes, the diagram cannot be fully balanced. In particular this proves Theorem S for every smaller-side count at least three and every opposite list. The proof uses the common physical spin of the first finite axis and the opposite exterior, and also the spin of its diagonal successor. Later ordinary poles contribute through nonnegative time and angular squares. Both physical spin signs and all horizon windings are allowed.

## Native data at three ordinary corners

Reflect to place the smaller outer pivot on the left. The first two ordinary nodes are \(0,s\), the horizon is \((d,Y)\) with \(h=Y-d\), and the last ordinary node is \(Z\). Write
\[
 l=d-s,\quad e=Z-Y,\quad W=Z-d,\quad a=s/d,\quad t=l/d,\quad
 u=W/d,\quad y=W/(l+W),\quad \theta=1-a y.
\]
Thus \(0<a,t<1,\ t=1-a,\ u=ty/(1-y),\ \theta=(1+u)(1-y)\). Write \(P,r,q\) for the common positive doubled residue at \(0,s,Z\), respectively. The native three-corner reduction gives \(P>2,\ r>P,\ q>\max(7,P+1),\ u<1\). The first finite direction is \(A=R=(1,0)\), with complement \(L=(0,1)\), and its successor is \(C=(c,1)\), \(c=\pm1\). Set
\[
 x=1/P,\quad g=d(P-1),\quad G=l(r-1),\quad k=Wq,\quad
 \beta=f_0^L,\quad \alpha=-f_0^R,\quad z=f_1^A/s,\quad \tau=f_0^A-\beta z.
\]
With a common spin sign choose \(j=j_1>0\). Then \(\alpha>1\), \(\alpha^2\ge1+1/(P-1)-1/q>1+2/q^2\), \(1-x\le\beta^2<1\), \(1/2<v=|z|<T=|\tau|<1\), \(cz=v\), and \(r(1-z^2)\le P-1\). Put \(w=1-v=|c-z|\). The previously proved horizon-length bound gives \(0<h<1/50\). These are consequences of the LT signed rod and corner equations on arbitrary finite lists. [Three-corner small-jump theorem](ring-split-first-time.md) · [Two-row angular lower bound](https://github.com/JamesBrofos/5d-vacuum-black-holes/blob/research-record/notes/ring-arbitrary-interior-time.md) · [Exterior ordering](https://github.com/JamesBrofos/5d-vacuum-black-holes/blob/research-record/notes/split-ring-outer-corners.md)

Let \(a_i,b_w\) be the exterior time weights, including the respective adjacent horizon atoms. To avoid confusion with the preceding absolute jump \(w\), use \(\xi\) for a right pole. Define
\[
 E=\sum_{i\le d}(Y-i)a_i,\quad M_\xi=(\xi-d)b_\xi,\quad
 M=\sum_{\xi\ge Y}M_\xi,\quad B=\sum_{\xi\ge Y}dM_\xi/\xi,\quad
 B_s=\sum_{\xi\ge Y}lM_\xi/(\xi-s).
\]
The native time normalization is \(E+M=1-h\). The time atoms at \(0,s,Z\) are \(E_0=YP\beta^2,\ V=(Y-s)r\tau^2,\ U=k\alpha^2\). Thus \(E_0\ge Y(P-1)>g,\ k<U\le M,\ 0<g<1-M\). The positive ordinary pressure equations at the first two left corners read
\[
 B=g^2+d(2g-1),\qquad B_s=G^2+l(2G-1),\qquad
 B\ge M/(1+u),\qquad B_s\ge\theta B.                         \tag{1}
\]
The last inequality holds termwise because \(l\xi/[d(\xi-s)]\) decreases to its minimum \((1+u)(1-y)\) at \(Z\). The terminal pressure is
\[
 \frac eW k^2=eW+W+\sum_{i\le d}\frac W{Z-i}(Y-i)a_i
 > W+y(E-E_0)+\frac WZ E_0.                                   \tag{2}
\]
In particular \(k^2>u(1-M)/(1+u)\), since \(W>h\,W/Z\). [General ordinary pressure](https://github.com/JamesBrofos/5d-vacuum-black-holes/blob/research-record/notes/general-corner-products.md) · [Time normalization](https://github.com/JamesBrofos/5d-vacuum-black-holes/blob/research-record/notes/ring-native-time-moment.md)

## Reading the first spin from both sides

At the right exterior the shifted time norm \(N\) obeys
\[
 (M-\alpha j)^2\le e(M-U)N,\qquad
 0\le N<1-\alpha^2+\alpha^2
       \left(1-\frac1{\alpha^2+1/q}\right)=\frac1{1+q\alpha^2}.
\]
Indeed the nonnegative bare pressure term is subtracted in the shifted norm, the opposite ordinary distance factor is at most one, and the entire opposite ordinary angular norm is at most \(1-1/(\alpha^2+1/q)\). Completing the square in \(\sqrt{M-U}\) gives \(k\alpha-j\le eN/(4\alpha)<k/(4q^2\alpha^3)\). Since \(\alpha-1>2/[q^2(\alpha+1)]>1/(4q^2\alpha^3)\), this gives \(j>k\). Also put \(b=1/(q\alpha^2)\), \(v_0=U/M\). Then
\[
 \left|1-\frac{\alpha j}{M}\right|\le b\sqrt{v_0(1-v_0)},\qquad
 1-b\sqrt{v_0(1-v_0)}\ge\sqrt{1-b^2}\sqrt{v_0}.
\]
For the second inequality, Cauchy gives
\(\sqrt{v_0}[\sqrt{1-b^2}+b\sqrt{1-v_0}]\le\sqrt{v_0(2-v_0)}\le1\). Consequently
\[
              j>k,\qquad j^2/M>(1-q^{-2})k,\qquad j<15M/14 .      \tag{3}
\]
The last bound uses \(b<1/7,\ \sqrt{v_0(1-v_0)}\le1/2,\ \alpha>1\). [Reflected shifted time estimate](https://github.com/JamesBrofos/5d-vacuum-black-holes/blob/research-record/notes/ring-split-spin-cancellation.md) · [Opposite angular norm](https://github.com/JamesBrofos/5d-vacuum-black-holes/blob/research-record/notes/split-ring-outer-corners.md)

The first finite generator \(A=R\) has spin \(j\). Its Gram bound gives \(j^2\le(E-E_0)(P-1)[Y-s+(E-E_0)/(1+P\beta^2)]\), hence \(j<E-E_0+(Y-s)(P-1)\). The inequality \(Z(Y-s)\le Y(l+W)\) and \(E_0\ge Y(P-1)\) show from (2) that \(W+yj<(e/W)k^2\). Since \(j>k\), this gives
\[
                      y<k<M,\qquad M(1-M)<B.                    \tag{4}
\]
Indeed \(u/(1+u)=W/Z<y<M\), so (1) gives the second inequality. [Finite-axis spin estimate](https://github.com/JamesBrofos/5d-vacuum-black-holes/blob/research-record/notes/ring-finite-axis-spin.md)

At the \(d\)-weighted moment for the repeated generator \(A-R\), the available angular cost is \(d(P-1)^2/P\). The upper \(A\) square at \(s\) costs \(lr\). The lower \(R\) squares on the left other than at zero can compensate at most \(l\), since their total is at most one. The upper \(A\) squares on the right compensate at most \(W(P-1)\), since their unweighted total there is at most \(P-1\). Dropping the remaining positive costs bounds the sum of \((\xi-d)\) times all lower \(R\) squares at right time poles by \(d(P-1)^2/P-lr+l+W(P-1)\). The sum includes \(Y\) and \(Z\). Cauchy on the full right spin therefore gives
\[
                       j^2/M\le(1-x+u)g-G.                        \tag{5}
\]
[Weighted return moment and full spin](https://github.com/JamesBrofos/5d-vacuum-black-holes/blob/research-record/notes/ring-split-lattice-moments.md) · [Explicit cost with both horizon atoms](https://github.com/JamesBrofos/5d-vacuum-black-holes/blob/research-record/notes/ring-split-large-first-pressure.md)

## The range \(g\ge 2/5\)

In every range \(M<1/2\). Indeed \(g\ge1/2\) gives this directly from \(g<1-M\), while \(g<1/2\) gives \(M\le(1+u)B<2g^2<1/2\) by (1). By (4) this implies \(y<1/2\), hence \(u<t\).

The two pressure equations give the identity
\[
\begin{aligned}
 (G-g\theta)(G+g\theta+2l)
 &=B_s-\theta B+
 a\{g^2\theta y+d[2g\theta-(1-y)]\}.
\end{aligned}
\]
Since \(\theta\ge1-y\), the right side is strictly greater than
\(-a d\theta\max(0,1-2g)\). The other factor on the left exceeds \(g\theta>0\). Thus \(G\ge g\theta-a d\max(0,1-2g)/g\). For \(g\ge2/5\) the ratio \(\max(0,1-2g)/g\le1/2<1-x\). Since \(xg=d(1-x)\), this gives \(G>g\theta-a xg\). Consequently (5) implies
\[
 \frac{j^2}{M}< (u+a y)g-txg
 \le \frac{y}{1-y}g-txg < k-txg .
\]
The last inequality uses \(y<k\) and \(g<1-M<1-k\). Finally \(txg=td(1-x)>ud/q=k/q^2\) since \(u<t,\ 1-x>1/2>1/q\). This contradicts (3).

## The spin of the second finite generator

Let \(s_C>s\) be the upper endpoint of \(C\), possibly \(d\). The angular and time constants for its native finite-axis Gram are
\[
 C_A^{(2)}=r+P w^2,\qquad D_A^{(2)}=1+P\beta^2+r\tau^2.
\]
The two lower readings of \(C\) are \(\sqrt P(c-z),\sqrt r\). The angular infinity term \(1-c^2\) vanishes exactly because \(c=\pm1\). The preceding time atoms are those at \(0,s\). Put \(V_C=\sum_{i\ge s_C}(Y-i)a_i=E-E_0-V\), summing over left poles only. The finite-axis Gram bound is
\[
    (cj+j_2)^2\le C_A^{(2)} V_C[V_C/D_A^{(2)}+Y-s_C].             \tag{6}
\]
[Finite-axis spin and first two triangular readings](https://github.com/JamesBrofos/5d-vacuum-black-holes/blob/research-record/notes/ring-finite-axis-spin.md)

The three-axis affine contraction at the two horizon endpoints gives
\[
           (PdY-s^2)(1-z^2)\le r l(Y-s)(1-w^2).                   \tag{7}
\]
The omitted terms are \((d-i)(Y-i)\) times nonnegative angular squares at every ordinary node after \(s\), on either side. Both horizon atoms have zero coefficient. Crucially, the exact two ordinary pressures also give
\[
 P(PdY-s^2)-r^2 l(Y-s)
 = s\left[1+Y+l-Ps+\sum_\xi
      \frac{M_\xi(\xi-Y)}{\xi(\xi-s)}\right]>0.                    \tag{8}
\]
The left pressures before multiplying by \(Y,Y-s\) are \(dP^2=d+1+\sum_\xi M_\xi/\xi\) and \(lr^2=l+1+\sum_\xi M_\xi/(\xi-s)\). The positive sign follows from \(Ps\le dP=d+g,\ g<1,\ Y>d\). Since \(PdY-s^2>0,\ 1-w^2>0\), (7)–(8) give
\[
            r(1-T^2)<r(1-z^2)<P(1-w^2).
\]
As \(1+P\beta^2\ge P\), this proves \(C_A^{(2)}<D_A^{(2)}\). [Native three-axis kernel](https://github.com/JamesBrofos/5d-vacuum-black-holes/blob/research-record/notes/ring-split-first-mixed-cost.md) · [Ordinary pressure](https://github.com/JamesBrofos/5d-vacuum-black-holes/blob/research-record/notes/general-corner-products.md)

Apply \(\sqrt{U^2+U b}\le U+b/2\) to (6) with \(U=V_C,\ b=(Y-s_C)C_A^{(2)}\). The triangle inequality and \(|c|=1\) give
\[
 |j_2|-j\le E-E_0+(Y-s)\{r(1/2-T^2)+P w^2/2\}.
\]
If \(T^2\ge1/2\), the first term in braces is nonpositive. If \(T^2<1/2\), use \(T^2>v^2\), \(r(1-v^2)\le P-1\), and \((1/2-v^2)/(1-v^2)\le1/3\) for \(v^2>1/4\). In either case it is at most \((P-1)/3\). Since \(w^2<1/4\) and \(E_0\ge YP(1-x)\), we get
\[
 E-|j_2|+j \ \ge\ p(13/24-2x/3),\qquad p=dP .
                                                                    \tag{9}
\]
Here the coefficient is positive for \(x<1/2\), allowing \(Y P\) to be replaced by \(dP\). The signs of \(j_2,c,\tau\) have disappeared only through the indicated triangle and square estimates.

## The range \(0<g\le 2/5\)

By (1) and (4), \(M(1-M)<B<g^2\le4/25\); since \(M<1/2\), this gives \(M<1/5\). The consequence of (2) following its display gives \(u\le M^2/(1-M-M^2)<1/19\), so \(M<(20/19)B\). Also \(E=1-h-M>3/4\), and \(W<M/7\) by the terminal time atom. The common exterior third moment gives
\[
 E^2-j_2^2\le M^2+\sum_{\xi\ge Y}(\xi-d)M_\xi\le M(M+W)<(8/7)M^2.
\]
In fact \((3/4)^2-(8/7)(1/5)^2>(7/10)^2\), hence \(|j_2|>7/10\) and \(E+|j_2|>7/5\). It follows that \(E-|j_2|<(8/49)M\). With (3) this gives \(E-|j_2|+j<(20/19)(15/14+8/49)B\). [Third moment in both exterior frames](https://github.com/JamesBrofos/5d-vacuum-black-holes/blob/research-record/notes/ring-exterior-third-moment.md)

In these variables \(p=g/(1-x)\) and \(B=g[g-(1-g)x]/(1-x)>0\). Therefore
\[
 \frac{p(13/24-2x/3)}{B}
 =\frac{13/24-2x/3}{g-(1-g)x}
 \ge \frac{13}{24g}\ge\frac{65}{48}.
\]
The first comparison after clearing the positive denominator reduces to \(x(13-29g)\ge0\). The rational inequality
\((20/19)(15/14+8/49)<65/48\) contradicts (9). This completes both pressure ranges.

## Native controls and scope

The native checker treats the winding-two seven-rod diagram at negative, zero and positive projected spin. It also treats a three-plus-two and a four-plus-one eight-rod diagram with actual diagonal second generator and all open rods signed. It recomputes the second generator's two Gram constants and spin, the affine ordinary costs, the bare and distributed terms in (8), the weighted first-generator moment, both exterior energies and the reflected shifted norm from original measured unequal residues. A ten-rod rational static control exercises the same native identities before imposing the diagonal reduction. The scalar comparisons use symbolic identities and exact rational arithmetic. [Checker](https://github.com/JamesBrofos/5d-vacuum-black-holes/blob/research-record/scripts/ring_split_all_pressure.py)

The primitive signed multi-axis witness realizes the rod hypotheses before balance. Both balanced four-rod rings have just one ordinary junction. The nonprimitive static \(22/91\) diagram has zero exterior time mass on its empty side and fails the unit-lattice hypotheses used in obtaining \(A=R,\ c=\pm1,\ r(1-z^2)\le P-1\). Thus the argument leaves all three controls in place. [Primitive signed long-list witness](../lean/VacuumBlackHoles/RingSplitLongWitness.lean) · [Balanced two-spin witness](../lean/VacuumBlackHoles/TwoSpinRingWitness.lean) · [Balanced four-rod family](../lean/VacuumBlackHoles/RingFiveRodClassification.lean) · [Nonprimitive witness](../lean/VacuumBlackHoles/RingRealFrameWitness.lean)

An independent regular-point spectral interpolation recovered the two finite-generator spin costs, both exterior spin signs, both horizon corrections, and the exact pressure difference. [Independent review](https://github.com/JamesBrofos/5d-vacuum-black-holes/blob/research-record/notes/ring-split-all-pressure-review.md)
