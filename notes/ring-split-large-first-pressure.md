# A finite-length upper bound for the smaller exterior pressure

**Hand proof with exact checks, independently reviewed as part of the full two-range argument.** For a fully balanced primitive split ring with at least two finite axes on the smaller-pivot side, orient that side to the left. If $d$ is its total finite length and $P$ its balanced exterior doubled residue, then $d(P-1)<1/2$. The argument applies at every positive horizon length, arbitrary spin ratio, common horizon winding and rod count.

Let $0,s,d,Y,Z$ be the first two ordinary nodes, the horizon endpoints and the last ordinary node, and use
\[
l=d-s,\quad e=Z-Y,\quad W=Z-d,\quad
t=l/d,\quad a=s/d,\quad u=W/d,\quad y=W/(l+W).
\]
Thus $u=ty/(1-y)$ and $a=1-t$. Put $P,r,q$ for the common magnitudes at $0,s,Z$, $g=d(P-1)$, $G=l(r-1)$, $k=Wq$, $x=1/P$. Write $E=E_L,\ M=E_R,\ E_0=YP\beta^2,\ U=k\alpha^2$, where $\beta=f_0^L$ and $\alpha=-f_0^R$. Orient the spins so $j=j_1>0,\ \alpha>0$. The known bounds give $P>2$, $r>P$, $q>\max(7,P+1)$, $u<1$, $1-x\le\beta^2<1$ and $\alpha^2\ge 1+1/(P-1)-1/q$. In particular $\alpha^2>1+2/q^2$. [Three-corner reduction](ring-split-first-time.md) · [Exterior pivot and time bounds](split-ring-outer-corners.md)

## The two readings of the right spin

The right exterior shifted time row has squared norm $N$, with
\[
 |M-\alpha j|^2\le e(M-U)N,\qquad
 0\le N<1-\alpha^2+\alpha^2\left[1-\frac{1}{\alpha^2+1/q}\right]
 =\frac1{1+q\alpha^2}<\frac1{q\alpha^2}.
\]
The strict second inequality drops the negative bare pressure term and bounds each opposite weight $(d-i)/(Z-i)$ by one. The opposite angular norm is at most $1-q/(1+q\alpha^2)$. Completing the square in $\sqrt{M-U}$ gives $k\alpha-j\le eN/(4\alpha)< k/(4q^2\alpha^3)$. Since $\alpha-1>2/[q^2(\alpha+1)]>1/(4q^2\alpha^3)$, we obtain $j>k$. [Shifted exterior time](ring-split-spin-cancellation.md) · [Opposite angular norm](split-ring-outer-corners.md)

There is also a bound on the squared spin. With $b=1/(q\alpha^2)$ and $v=U/M\in(0,1]$ the same shifted time estimate gives
\[
 \frac{\alpha j}{M}\ge1-b\sqrt{v(1-v)}
 \ge\sqrt{1-b^2}\sqrt v .
\]
Indeed $\sqrt v[\sqrt{1-b^2}+b\sqrt{1-v}]\le\sqrt{v(2-v)}\le1$. Thus
\[
       j>k,\qquad j^2/M\ge(1-b^2)k>(1-q^{-2})k.                  \tag{1}
\]

The first finite axis $A=R$ has this same spin. The finite-axis Gram estimate, with $1+P\beta^2>P-1$, gives
\[
 j^2\le (E-E_0)(P-1)\left[Y-s+\frac{E-E_0}{1+P\beta^2}\right],
 \qquad j< E-E_0+(Y-s)(P-1).
\]
The end pressure at $Z$, multiplied by $eW$, gives $(e/W)k^2>W+y(E-E_0)+(W/Z)E_0$. Indeed the coefficient for every left time mass beyond zero is at least $y$. Since $Z(Y-s)\le Y(l+W)$ and $E_0\ge Y(P-1)$,
\[
                   W+yj < (e/W)k^2,\qquad y<k<M.                 \tag{2}
\]
The bound at $k$ uses $j>k$ and $U=k\alpha^2\le M$. [Finite-axis spin](ring-finite-axis-spin.md) · [Ordinary pressures](general-corner-products.md)

At the $d$-weighted return of the two $R$ generators, the right angular squares below the terminal node have cost at most
\[
 d(P-1)^2/P-lr+l-Wq+W(P-1)=(1-x+u)g-G-k .
\]
Here $lr$ and $Wq$ are the two mandatory ordinary angular contributions, the compensating reverse left ordinary squares total at most one, and the compensating right $A$ squares total at most $P-1$. The lower horizon right angle square is included in this costing at the opposite horizon endpoint. Weighted Cauchy on the complete right spin adds the ordinary angular cost $k$ of the terminal node back and gives
\[
                         j^2/M\le (1-x+u)g-G.                     \tag{3}
\]
This is the finite-length form of the repeated-direction estimate in the [total-span obstruction](ring-split-uniform-span.md).

## Pressure comparison when $g\ge1/2$

Write $B=\sum dM_w/w$ and $B_s=\sum lM_w/(w-s)$ for the two readings of the same opposite time masses $M_w=(w-d)b_w$. Term by term $B_s\ge\theta B$ with $\theta=(1+u)(1-y)=1-a y$, since the ratio is smallest at $Z$. The pressures read
\[
     g^2+2dg=B+d,\qquad G^2+2lG=B_s+l .
\]
Suppose $g\ge1/2$. Then
\[
 \theta B+l-\big[(g\sqrt\theta)^2+2lg\sqrt\theta\big]
   =d\big[2g(\theta-t\sqrt\theta)-(\theta-t)\big]\ge0 .
\]
Indeed $t\le\theta\le1$ and $\theta-t\sqrt\theta\ge\theta-t\ge0$. The positive root comparison proves $G\ge g\sqrt\theta\ge g(1-a y)$. Equations (2)–(3) now imply
\[
 j^2/M\le g(ay+u)-xg
 \le \frac{g y}{1-y}-xg < k-xg .
\]
The strict inequality uses $g\le E_0<1-M\le1-k$ and $y<k$. Finally $xg=d(1-x)>d/2>W/q=k/q^2$. This contradicts (1) and proves the result.

The single pressure comparison at the end can reverse for $g<1/2$. For that sector its precise additional allowance is
\[
 g-G\le a\,\frac{y g^2+d(1-2g)(1-y)}{g+G+2l}.
\]
It follows directly by subtracting the two pressure equations and using $B_s\ge(1-a y)B$. The positive geometric term can persist as a ratio when lengths shrink. The original-matrix checker verifies the complete reflected shifted-time norm, the signed spin error, both finite-axis angular costs, the positive terminal pressure comparison and the two pressure readings with their measured unequal pivots on rotating seven- and eight-rod interval controls and a rational ten-rod datum. The four-rod controls lack the two separate finite readings of $j_1$. The $22/91$ real-frame control is static and violates the strict time lower bound and unit-corner hypothesis used in (1). [Exact and interval checker](https://github.com/JamesBrofos/5d-vacuum-black-holes/blob/research-record/scripts/ring_split_large_first_pressure.py) · [Balanced controls](../lean/VacuumBlackHoles/TwoSpinRingWitness.lean) · [Nonprimitive control](../lean/VacuumBlackHoles/RingRealFrameWitness.lean)

[Independent review and exact controls](ring-split-all-pressure-review.md)
