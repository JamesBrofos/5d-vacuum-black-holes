# A split six-rod ring cannot approach singly spinning extremal Myers–Perry

**The singly spinning exclusions and finite-rate bound below passed independent review.** Fix a smooth primitive index-zero diagram with finite axes on both sides, and a sequence of signed native two-spin data. Let \(d,e\) be the total finite lengths on the left and right and suppose \(Z=d+h+e\to0\), where \(h=\lambda_H>0\). Assume every ordinary *relative* mismatch tends to zero. No rate of balance error or ratio of shrinking lengths is required. If exactly one finite axis is on the right, orient its generator as \((b,1)\). This is possible by smoothness of the rightmost corner. Then
\[
 \limsup |j_1|\le
 \begin{cases}3/4 & b=0,\\ 3/[2(|b|+1)] & b\ne0,\end{cases}
 \qquad
 \limsup |j_2|\le 1-\frac1{2(|b|+1)} .
\]
In particular both extremal singly spinning Myers–Perry limits are excluded for every fixed six-rod split ring diagram, reflecting the axes and spin labels when its singleton is on the left. The proof allows arbitrarily many rods on the nonsingleton side. A balanced four-rod ring has no left finite axis and does approach the singly spinning extremal endpoint.

When \(b=0\), more precisely,
\[
 \frac{d+h}{e}\longrightarrow0,qquad
 \frac{\sqrt5-1}{2}\le\liminf |j_1|\le\limsup |j_1|\le\frac34,
 \qquad \limsup |j_2|\le (3-\sqrt5)/2 .
\]
Exact full balance in the same zero-winding class also implies \(d+h=O(Z^2)\). The proof of this last rate does not assert a rate for sequences with uncontrolled relative balance errors.

## Exterior mass and spin

Write \(Y=h+d, W=h+e\). Let \(E_L=\sum_{x<B}(B-x)a_x\), \(E_R=\sum_{x>A}(x-A)b_x\) for the nonnegative time measures of the two exterior rows, including their horizon-adjacent axis poles. Here the horizon interval is \((A,B)=(d,Y)\). The [exact mass sum](ring-time-budget.md) gives \(E_L+E_R=1-h\). In the [exterior angular moment](general-exterior-spin.md) use real residue amplitudes \(u_x,c_x\), with \(u_x^2=a_x\) on the left and the upper horizon excluded. Its normalized minimizer \(k=(\sum u_xc_x)/(1+\sum u_x^2)\) satisfies
\[
 k^2+\sum_x(c_x-ku_x)^2=1,qquad
 |j_2-k E_L|\le\sqrt{Y E_L(1-k^2)} .
\]
The second bound is Cauchy–Schwarz in the spin moment, with distances at most \(Y\) on the support of \(u_x\). Consequently \(|j_2|\le E_L+\sqrt{Y}\), and by reflection \(|j_1|\le E_R+\sqrt W\). In particular \(\limsup(|j_1|+|j_2|)\le1\).

Let \(\ell=-2r_L^+\), \(\beta=f_0^L\), \(t=\beta^2\) at the left exterior and \(\pi^2\) be the product of the two doubled magnitudes there. Then
\[
 1-1/\ell\le t\le1+e/(Y\ell),\qquad
 \ell(1-k\beta)^2\le 1-k^2 .
\]
Indeed the first angular pole gives the last inequality and minimization gives \(1\ge\ell/(1+\ell t)\). For the upper bound, the shifted time row \(t_L-\beta L\) has value \(1/\pi^2\) at the first corner, by the local determinant with residues \(\operatorname{diag}(0,-\ell,\pi^2/\ell)\). The [shifted-time argument](split-ring-outer-corners.md) therefore gives \(0<Y(1-1/\pi^2)\le(Y/Z)(1-t)+(e/Z)/(1+\ell t)\) before imposing balance. The corner pressure has \(\pi^2\ge1+1/d\). Near balance \(\ell/\pi\to1\); in particular \(\ell\to\infty\). Apply the reflected inequalities to \(s=(f_0^R)^2\), with \(u=2r_R^-\).

## The side-specific budget and concentration

Let \(v\) be the common primitive horizon direction and put \(J=v\cdot j\). Use \(T_L^0=D_+H_+\), \(T_R^0=R_-H_-\), \(x_L=h a_A, x_R=h b_B\), and \(C_L=1+\sum_{x<A}a_x\), \(C_R=1+\sum_{x>B}b_x\). Distinguish these two native products from the common exterior determinant \(T\), which includes the products of ordinary conical ratios. The [repeated horizon rows](ring-split-repeated-axis.md) give, even away from balance,
\[
 N_i:=|J|/\sqrt{T_i^0},\qquad x_i(x_i+hC_i)=N_i^2 .
\]
In particular \(x_i\le N_i\) and \(x_i+h C_i\ge N_i+hC_i/2\). On the left,
\[
 E_L+h\ge N_L+d\ell t+h C_L/2
        \ge N_L+(d+h/2)\ell t ,
\]
and similarly on the right. Every ordinary ratio tends to one and the fixed diagram has finitely many ratios. Since \(0<T\le1\), both \(T_i^0\le1+o(1)\) and \(T_L^0/T_R^0\to1\). Therefore \(N_R=N_L+o(1)\) and \(\limsup |J|\le1/2\).

Suppose now \(v=L\), so \(J=j_2\). This concentration argument permits any number of axes on either side. If \(Y/Z\) does not tend to zero, choose a subsequence on which it is bounded below. Then \(t\to1\) by the exterior bounds, and \(|k|\to1\) because \(\ell(1-k\beta)^2\le1\) and \(\ell\to\infty\). Thus \(|j_2|-E_L\to0\), so the left budget forces \(Y\ell t\to0\); also \(\liminf E_R\ge1/2\). But the full left pressure includes
\[
       d(\pi^2-1)\ge1+E_R/Z.
\]
As \(\ell/\pi\to1\), this gives \(Y\ell\ge(1-o(1))\sqrt{(Y/Z)E_R}\), a contradiction. Hence \(Y/Z\to0\).

## The solitary finite axis

For \(b=0\) the right time measure consists of the two nodes \(B,Z\). Thus \(E_R=Wus+x_R\), and \(0\le x_R\le N_R\le E_L+h+o(1)\). Since \(Y/Z\to0\), the right time square satisfies \(s\to1\). The reflected angular minimizer has absolute value tending to one, so \(|j_1|-E_R\to0\). The right corner pressure, with outgoing magnitude \(q=-2r_E^+\), satisfies
\[
 e+(e/Z)E_L\le e^2(qu-1)\le e+E_L.
\]
This follows by bounding the denominators \(Z-x\) between \(e\) and \(Z\). As \(q/u\to1\) and \(e/Z\to1\), we obtain \(Wus-\sqrt{E_L}\to0\). If \(m\) is any subsequential limit of \(E_L\), the mass sum now gives
\[
      0\le 1-m-\sqrt m\le m .
\]
Consequently \(1/4\le m\le(3-\sqrt5)/2\). This proves the stated spin bounds in the zero-winding case.

For \(b\ne0\) the bounds \(\limsup |b j_1+j_2|\le1/2\) and \(\limsup(|j_1|+|j_2|)\le1\) suffice: use \(|b|\,|j_1|\le|b j_1+j_2|+|j_2|\) and its counterpart for \(|j_2|\).

## A rate under exact balance

Put \(r=Y/Z\) and now suppose every corner balances exactly, so \(T_L^0=T\), \(\pi=\ell\). Completing the first-pole angular square shows, with \(\epsilon=\operatorname{sign}\beta\),
\[
  \epsilon k\ge\frac{\ell|\beta|-\sqrt{1+\ell(t-1)}}{1+\ell t},
  \qquad 1-\epsilon k\le\frac{3}{r\ell}.
\]
Indeed \(0\le1+\ell(t-1)\le1/r\), \(1+\ell t\ge\ell\), and \(\ell(t-|\beta|)\le\max(0,\ell(t-1))\). Thus \(E_L-|j_2|\le\eta=3/(r\ell)+\sqrt{6Z/\ell}\). If \(r\ge10^4 Z\), then \(Z\le10^{-4}\), and \(r\ell\ge\sqrt{r/Z}\ge100\). This yields \(\eta<0.06\), hence \(E_R>1/4\) by \(|j_2|\le1/2\). The pressure then gives \(\ell\ge1/(2Z\sqrt r)\), \(Y\ell\ge\sqrt r/2\). In particular \(\eta\le6Z/\sqrt r+4Z\). The left budget implies \(Y\ell/2\le h+\eta+Y/2\), because \(\ell t\ge\ell-1\). We deduce \(r\le 24 Z+22 Z\sqrt r\le46 Z\), contradicting the supposition. Thus \(Y<10^4 Z^2\); the constant is a convenient uniform bound.

The [exact checker](https://github.com/JamesBrofos/5d-vacuum-black-holes/blob/research-record/scripts/ring_split_collapse.py) reconstructs the two time/axis projections on a signed rotating split, a signed six-rod spectrum, and the singly and doubly spinning four-rod rings. It also verifies the constants in the finite-rate argument and the exact four-rod extremal control.
