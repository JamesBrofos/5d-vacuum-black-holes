# The first smaller-side time ratio opposite a singleton

**Independently reviewed hand proof with exact scalar checks.** Consider the signed, mass-normalized, primitive single-horizon ring system, with positive rod lengths, smooth ordinary lattice junctions and balance at every ordinary corner. Suppose the larger exterior doubled residue belongs to a side with one finite axis. On the smaller side assume at least two finite axes. Then the magnitude of the first inner time ratio is strictly less than one. The second finite generator on the smaller side is diagonal in the exterior basis, and the smaller exterior pivot is greater than two. For three axes on the smaller side this leaves exactly one possible ordered diagram, up to reflection and signs:
\[
 L,\ R,\ (1,1),\ (2,1),\ H,\ (2,1),\ R .
\]
This applies to either spin projection and every positive horizon length. The argument below leaves this displayed diagram open. One- and two-spin balanced four-rod rings have a single ordinary junction and do not have the two smaller-side poles used here.

## Local geometry and the two readings

Orient the smaller side to the left, set its outer node to zero and let \(s\) be the upper endpoint of its first finite axis. The first generator is \(A=R=(1,0)\). Write \(L=(0,1)\), choose the complement \(L\) on \(A\), and orient the common horizon generator as \((b,1)\), with \(b>0\), \(j_1>0>j_2\). These choices follow from the split exterior theorem and the spin-order theorem. The coordinate horizon is already excluded. Write \(d,Y=d+h\) for the horizon endpoints and \(Z=Y+e\) for the end of the right finite axis. Put \(l=d-s,\ W=Z-d,\ \lambda=l/(l+W)\). The balanced doubled magnitudes at \(0,s,Z\) are \(P,r,q\), with \(q>P+1,\ r>P>1\). Define
\[
 \beta=f_0^L,\quad \alpha=-f_0^R>1,\quad z=f_1^A/s,\quad
 \tau=f_0^A-\beta z,\quad m_s=(l+h)r\tau,\quad v=|m_s|,\quad u=Wq\alpha .
\]
We have \(1-1/P\le\beta^2<1\). Write \(E_0,V,X\) for the left time masses at \(0,s,d\); let \(S\) be the sum of the left ordinary masses strictly between \(s\) and \(d\). Write \(B,U\) for the right masses at \(Y,Z\). Their sum is \(1-h\), with \(V=|\tau|v\) and \(U=\alpha u\). [Exterior ordering](split-ring-outer-corners.md) · [Native spin signs](ring-split-spin-cancellation.md) · [Spin order](ring-split-spin-order.md)

Assume \(|\tau|\ge1\). The pressures of the two inner ordinary corners give
\[
    v^2>B+\lambda u,\qquad u^2>X+(1-\lambda)(v+S).                 \tag{1}
\]
For the first inequality use \(l(r^2-1)=1+B/(l+h)+U/(l+W)\) and multiply by \((l+h)^2/l\). For the second multiply the pressure for \(q^2-1\) by \(W^2\). The \(d\) mass has coefficient \(W/e>1\), and every left ordinary mass with \(s\le i<d\) has coefficient \(W^2/[e(Z-i)]>W/(l+W)\). Finally \(V\ge v,\ U>u\). [Pressure law](general-corner-products.md)

The angular moment for the repeated direction \(A-R\) gives
\[
       |j_1-m_s|^2\le (S+X)E_0,\qquad |j_1-u|^2\le B E_0.        \tag{2}
\]
Here is how the interior left poles enter. The \(Y\)-weighted repeated-row identity has budget \(Y(P-1)^2/P\). At \(s\) the upper angular square of \(A\) is \(r\). The right exterior Gram norm bounds the sum of all its lower \(R_i^2\) at left ordinary poles by one. Thus \((Y-s)r\) strictly exceeds all the subtracted \(\sum_{s\le i<d}(Y-i)R_i^2\). The distant cost is \(e(q-A_Z^2)>0\), since the finite-axis norm gives \(A_Z^2\le P-1\). The other horizon square enters with positive sign. This leaves
\[
   h A_d^2+\sum_{s<i<d}(Y-i)A_i^2<Y(P-1)^2/P<E_0 .
\]
Cauchy on the finite-axis spin moment, after separating its \(s\) contribution \(m_s\), proves the first assertion. At \(d\) the same repeated-row identity has budget \(d(P-1)^2/P\). Again the positive ordinary square at \(s\) absorbs all lower squares weighted by \(d-i\); now the distant cost is \(W(q-A_Z^2)>0\). In particular \(hR_Y^2<d(P-1)^2/P<E_0\). As there are no interior right ordinary poles, the exact singleton relation \((j_1-u)^2=B hR_Y^2\) proves (2), including \(B=0\). [Angular lattice moments](ring-split-lattice-moments.md) · [Finite-axis spin and Gram norm](ring-finite-axis-spin.md) · [Exterior angular norm](ring-interior-split.md)

## Shift the time row at the first interior pole

Use the left exterior time and the native angular row of \(A\). The shifted row \(t_L-\tau A\) kills the upper reading at \(s\). Its regular squared pairing there has value \(1/r^2\). Indeed the local changed determinant equals \(-1/(y-s)^2\) and the two transverse residues are \(-r,+r\). Every further axis transfer fixes the time column. The value and first coefficient at infinity are \(1,1+\tau^2\), the residue at zero is \(P(\tau^2-\beta^2)\), and the upper square at \(Z\) is \(\tau^2 A_Z^2\). Subtract the value equation at \(s\) from the infinity equation with coefficient chosen to cancel the \(Y\) pole. For the native upper time and angular readings \(a_i,A_i\) one obtains
\[
 G_s:=\sum_{s<i\le d}\frac{Y-i}{i-s}(a_i-\tau A_i)^2
 =1+\tau^2-\frac YsP(\tau^2-\beta^2)
       -(l+h)(1-r^{-2})+\frac e{l+W}\tau^2 A_Z^2 .                \tag{3}
\]
This is the interior shifted-time value with all upper readings kept. [Local cofactor proof](ring-split-interior-time.md)

Now \(\tau^2>\beta^2\), \(A_Z^2\le P-1\), \(U>Wq>e(P-1)\) and \(lr^2>1+U/(l+W)\); therefore \(G_s<1+\tau^2 l r^2\). Cauchy with \(i-s\le l\) yields
\[
 |S+X-\tau(j_1-m_s)|^2\le l(S+X)G_s.
\]
Completing the square in \(\sqrt{S+X}\) gives \(\tau(m_s-j_1)\le lG_s/4\). Since \(j_1>0\),
\[
 v-j_1\le v-\operatorname{sgn}(\tau)j_1
 \le lG_s/(4|\tau|)<(l+v^2)/4 .
\]
The pressure gives \(v^2>l(1+l)\), hence \(l<2v^2/(1+\sqrt{1+4v^2})\le v^2(1+v^2)/(1+2v^2)\); after squaring the latter comparison the difference is \(4(v^2)^3\). Thus
\[
                    v-j_1<v^2 c(v),\qquad
          c(v)=\frac{2+3v^2}{4(1+2v^2)} .                           \tag{4}
\]

## Scalar contradiction

Put \(x^2=X+S,\ y^2=B\). Inequalities (2) imply \((v-u)^2<(1-u-v)(x+y)^2\) whenever \(v\ne u\), since \(E_0<1-u-v\). If \(u\ge v\), apply the first scalar comparison in the [smaller-doubleton proof](ring-smaller-doubleton-classification.md) with its \(v,u,R_*,\lambda\) equal respectively to our \(u,v,S,1-\lambda\), including its equal-read case. Its hypotheses are exactly (1), (2) and \(u+v<1\), and it rules out \(u\ge v\).

For \(v>u\), write \(\rho=u/v\) and \(M=1-v(1+\rho)>0\). The second pressure implies \(1-\lambda<u^2/v\), hence the first gives \(y^2<v^2-u+u^3/v\). Combining (4) with \(|j_1-u|\le y\sqrt{E_0}\) gives
\[
  1-\rho<v c(v)+\sqrt{M[1-\rho/v+\rho^3]} .
\]
When \(\rho\le13/20\), \(1-\rho-vc(v)>0\) follows from \(v<1/(1+\rho),\ c(v)<1/2,\ 2\rho^2<1\). But the polynomial
\[
 16(1+2v^2)^2
 \{v[1-\rho-vc(v)]^2-[1-v(1+\rho)][v(1+\rho^3)-\rho]\}
\]
is nonnegative on \([0,1]\times[0,13/20]\). The exact checker verifies all Bernstein coefficients of bidegree \((7,4)\) on eight rational rectangles. This contradicts the strict inequality.

For \(13/20\le\rho<1\) eliminate \(\lambda\) as in the smaller-doubleton argument, to get
\[
    (u-v^2)x^2+v y^2<D=v^3+u^3-uv .
\]
Indeed multiply the first of (1) by \(v+S\) and the second by \(u\). This gives \(v y^2+u x^2<D+S(v^2-y^2)\); now use \(S\le x^2\) and \(y^2<v^2\). We have \(u-v^2=v(\rho-v)>0\), since \(\rho^2+\rho>1\). Hence \(D>0\) and \(\rho/(1+\rho^3)<v<1/(1+\rho)\). Cauchy on this ellipse gives \(M(x+y)^2<MD[1+1/(\rho-v)]/v\). For
\[
 F=v^2(1-\rho)^2-\frac{MD}{v}\left(1+\frac1{\rho-v}\right),\qquad
 v=(1-t)\frac{\rho}{1+\rho^3}+\frac{t}{1+\rho},
\]
the numerator of \((\rho-v)F/[v(1-\rho)^2]\) is nonnegative on \(13/20\le\rho\le1,\ 0\le t\le1\), with denominator \((1+\rho)^2(1-\rho+\rho^2)^2\). The checker verifies this by three rational Bernstein rectangles of bidegree \((7,3)\). Thus \(M(x+y)^2<v^2(1-\rho)^2\), the final contradiction. This proves \(|\tau|<1\).

## What remains on the three-axis side

The adjacent two-corner Gram bound gives \(\tau^2\ge z^2+1/(P-1)-1/r>z^2\) and \(\tau^2\ge1+1/(P-1)-P/r\), so \(|z|<1\) and \(P>2\). Orient the second finite generator as \((c,1)\) by smoothness with \(A=R\). The three-row angular contraction at both horizon endpoints gives
\[
 0\le -(PdY-s^2)(1-z^2)+r l(l+h)[1-(c-z)^2].
\]
Arbitrary interior left nodes contribute upper derivative squares with coefficient \((d-i)(Y-i)\ge0\). Pressure monotonicity gives \(dP>lr\), whence \(PdY-s^2>rl(l+h)\). Therefore \(|c-z|<|z|\), forcing \(|c|=1\), \(cz>1/2\) and \(|z|<1\). For three left axes smoothness of the last pair gives \(|c-b|=1\); since \(b>0\) the only choice is \(c=1,b=2\). [General two-corner bound](ring-arbitrary-interior-time.md) · [Three-row contraction with all remote nodes](ring-finite-axis-spin.md)

The [exact checker](https://github.com/JamesBrofos/5d-vacuum-black-holes/blob/research-record/scripts/ring_singleton_first_time.py) computes the scalar polynomials and checks (3), both original repeated-axis moments, both pressures and the left spin cost on four interval-certified signed rotating three-plus-one controls, including one at zero projected spin. A rational four-plus-one control tests the extra left ordinary pole. Both balanced four-rod controls satisfy their original balance and signature conditions.

Separate exact subdivisions confirmed the two scalar polynomials and their three-dimensional precursor. A fresh reviewer recovered the local regular value by spectral interpolation on an exact ten-rod solution and four rotating controls, including three with two positive remote angular readings.
