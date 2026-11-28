# A balanced split ring has a uniform positive total span

**Independently reviewed hand proof with exact and interval controls.** There exists $\varepsilon>0$ such that any fully balanced signed primitive split ring on the open smaller-side branch has total finite span $Z\ge\varepsilon$ in the mass normalization. The number of axes, all integer windings, both spins and every length may vary. The proof supplies no numerical value of $\varepsilon$. Exact balance, including at arbitrarily small lengths, is part of the hypotheses. The conclusion leaves open positive spans with a shrinking horizon or individual short rods.

Place the exterior junctions at $0,Z$, the horizon at $(d,Y)$, and the end of the first smaller-side rod $A=R$ at $s$. Write $l=d-s$, $W=Z-d$, $h=Y-d$, $e=Z-Y$ and use the first two left and terminal right balanced magnitudes $P,r,q$. Define
\[
 p=dP,\quad L_*=lr,\quad K=Wq,\quad
 t=l/d,\quad u=W/d,\quad \eta=h/W,\quad \lambda=l/(l+W).
\]
In particular $t(1-\lambda)=u\lambda$ and $0<u<1$. Write $E=E_L$, $M=E_R$, $E_0=YP\beta^2$ and $U=Wq\alpha^2$ for the left and right time masses and their two outer atoms, with $\beta=f_0^L$, $\alpha=-f_0^R$. The larger right pivot has $q>7$ and $\alpha^2>1$, and $P>2$ on the open branch. The [uniform mass floor](ring-split-small-mass-floor.md) gives $M>10^{-60}$ at every count.

## Limits of the native pressures and spins

Suppose that along a sequence of fully balanced data $Z\to0$. At the two outer nodes the bare pressures force $P,q\to\infty$. The bound $1-1/P\le\beta^2<1$ gives $|\beta|\to1$. The shifted exterior time inequality $|E-\beta j_2|\le\sqrt{d E}$ gives $|j_2|-E\to0$. The common third-moment slack then tends to zero, since each exterior time second moment is at most $Z$ times its total mass. Thus $|j_1|-M\to0$. Choose the spin sign with $j_1>0$, so $\alpha>0$. The reflected shifted-time bound $|M-\alpha j_1|\le\sqrt{eM}$ and the uniform mass floor give $\alpha\to1$. These bounds use only distributed masses and apply to varying lists. [Shifted time and spin](ring-split-spin-cancellation.md) · [Third exterior moment](ring-exterior-third-moment.md) · [Exterior spin signs](ring-split-shifted-spins.md)

Pass to a subsequence on which the bounded scalars above converge and reuse their symbols for the limits. Boundedness of $p,L_*$ follows from $p^2\le d^2+d+M$ and $L_*<p$. Also $K\le U\le M$. The limits satisfy
\[
 0<M\le\tfrac12,\quad E=1-M,\quad j_1=M,\quad |j_2|=1-M,\quad
 E_0=(1+\eta u)p,\quad U=K .
\]
Here the spin ordering gives $M\le1/2$. Let $M_w=(w-d)b_w$ be the original right time masses. The outer left pressure gives $p^2=d^2+d+\sum dM_w/w$, hence in the limit
\[
 \frac{M}{1+u}\le p^2\le M .
\]
For the second pressure the corresponding sum is $\sum l M_w/(w-s)$. Its ratio to the first summand, for each $w\le Z$, is at least $(1+u)\lambda$, the ratio at $Z$. Therefore
\[
                       L_*\ge p\sqrt{(1+u)\lambda}.                 \tag{1}
\]
All masses on either side may be distributed over arbitrarily many ordinary nodes. [Native pressures](general-corner-products.md)

## Two bounds for the same surviving exterior spin

In the $d$-weighted angular moment for $A-R$ the budget at zero is $d(P-1)^2/P$. At $s$ the upper $A$ square costs $lr$. At $Z$ the terminal lower $R$ square costs $Wq$. The other lower $R$ squares on the left contribute at most $l$ since the right exterior angular norm is one. The upper $A$ squares on the right contribute at most $W(P-1)$ by the finite-axis angular norm. Thus the remaining weighted lower $R$ squares on the right, including the upper horizon endpoint and excluding $Z$, have sum at most
\[
 d(P-1)^2/P-lr+l-Wq+W(P-1)<p-L_*-K+up .
\]
This angular cost is nonnegative. Cauchy in the right spin, after separating $Wq\alpha$, bounds $(j_1-Wq\alpha)^2$ by that cost times $M-U$. At the limit this gives $(M-K)^2\le(M-K)(p-L_*-K+up)$. If $M=K$, the cost itself is still nonnegative. Both cases give
\[
                           M\le p-L_*+up .                        \tag{2}
\]
Here the left finite generator and the right exterior have exactly the same physical spin. This equality of primitive generators is essential. [Repeated angular moment](ring-split-lattice-moments.md) · [First-axis spin](ring-split-first-time.md)

Independently the finite-axis Gram bound gives
\[
 j_1^2\le(E-E_0)(P-1)
        \left[Y-s+\frac{E-E_0}{1+P\beta^2}\right] .
\]
At the limit the first factor becomes $1-M-(1+\eta u)p$ and the second product is $1-M-(1-t)p$. Both are nonnegative. Dropping $\eta u p$ in the first factor yields
\[
                     M^2\le(1-M-p)[1-M-(1-t)p].                  \tag{3}
\]
[Native finite-axis estimate](ring-finite-axis-spin.md)

In the pressure at $Z$, the atom $E_0$ has coefficient $W/Z=u/(1+u)$ after multiplying by $W e$, and every other left atom has coefficient at least $W/(l+W)=1-\lambda$. Thus $(1-\eta)K^2\ge u E_0/(1+u)+(1-\lambda)(1-M-E_0)$ at the limit. Both coefficients are at least $u/(1+u)$, so $M^2\ge u(1-M)/(1+u)$. To remove $\eta$, note that $p\le1-M$ and $1-\lambda-u/(1+u)\le1/(1+u)$. Substituting $E_0=(1+\eta u)p$ and $K\le M$ therefore gives
\[
 M^2\ge(1-\lambda)(1-M-p)+\frac{u p}{1+u},
 \qquad u\le\frac{M^2}{1-M-M^2}.                                 \tag{4}
\]
The denominator is positive for $M\le1/2$.

## The scalar contradiction

Put $y=\sqrt M>0$. Equations (1)–(2) and $p\le y$ give
\[
             \sqrt{(1+u)\lambda}\le1+u-M/p\le1+u-y .               \tag{5}
\]
If $M\le2/7$, then $u\le2M^2\le y/3$. Consequently $1-\lambda\ge1-(1-2y/3)^2\ge y$ since $y<3/4$. The first bound in (4) yields $y^4\ge y(1-y^2-y)$, or $y^3+y^2+y\ge1$. But $y<27/50$ and the sum at $27/50$ is below one.

For $2/7\le M\le1/2$, the bounds on $p,u$ give $p^2\ge M(1-M-M^2)/(1-M)\ge1/4$, with strictness when $M<1/2$. Indeed the numerator after subtracting $1/4$ and multiplying by $4(1-M)$ factors as $(1-2M)(2M^2+3M-1)$, and the second factor is positive already at $2/7$. If $M\ge1/3$, (3) and $t\le1$ give $p\le(1-2M)/(1-M)\le1/2$. The inequalities are incompatible throughout this interval, including $M=1/2$ where the last upper bound is zero.

It remains to consider $2/7\le M\le1/3$. Here $u\le1/5$, $p>1/2$ and $p\le y<3/5$. Formula (5) gives $\sqrt\lambda<7/10$, so $\lambda<1/2$ and $t\le u\le1/5$ by $t(1-\lambda)=u\lambda$. Put $D=1-M-p<3/14$. The right side of (3) is $D(D+t p)<(3/14)(3/14+3/25)<(2/7)^2$. This is the final contradiction.

The [native checker](https://github.com/JamesBrofos/5d-vacuum-black-holes/blob/research-record/scripts/ring_split_uniform_span.py) verifies the two separate angular costs, the finite-axis spin, and the pressure comparisons before passage to a limit on rotating seven- and eight-rod controls and rational ten-rod data. It checks all scalar endpoint comparisons in rational arithmetic. Both four-rod controls retain their single balanced ordinary junction. On the singly spinning balanced family, with $z_0=\omega_1^2$ and the LT parameter $t_{\rm LT}=1-z_0+1/(1-z_0)$, the finite span is $(1-z_0)/[z_0(2-z_0)]\to0$ at $z_0\to1$. The $22/91$ nonprimitive control has vanishing exterior time masses, violating the positive floor in the proof. [Balanced controls](../lean/VacuumBlackHoles/TwoSpinRingWitness.lean) · [Nonprimitive control](../lean/VacuumBlackHoles/RingRealFrameWitness.lean)

A separate proof checked all limiting ratios with variable diagrams, independently verified both balanced four-rod collapse families, and obtained the scalar contradiction by splitting at 3/10. [Independent review](ring-split-uniform-span-review.md)
