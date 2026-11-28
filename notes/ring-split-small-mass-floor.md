# The larger-pivot side has a uniform positive time mass

**Independently reviewed hand proof with rational and interval checks.** On a fully balanced primitive split ring with at least two finite axes on its smaller-pivot side, orient that side to the left. The total right exterior time mass $E_R$ satisfies $E_R>10^{-60}$. The constant is uniform over all rod counts, windings and positive lengths. It concerns the exterior time mass, including ordinary and horizon atoms. The argument gives the bound without a bound on $|j_2|/|j_1|$ or a prescribed common horizon generator.

Use the first two smaller-side rods $A=R$ and $C=(c,1)$, $c=\pm1$, with the complementary frame $L$ for $A$. Let $0,s,d,Y,Z$ denote the outer left node, the end of $A$, the horizon endpoints and the outer right node. Write
\[
l=d-s,\quad h=Y-d,\quad W=Z-d,\quad
a=s/d,\quad t=l/d,\quad u=W/d .
\]
Let $P,r,q$ be the balanced positive doubled residues at $0,s,Z$, respectively. The native corner estimates give $r>P>2$, $q>7$, $0<u<1$, $\beta=f_0^L$ with $1-1/P\le\beta^2<1$, and $\alpha=-f_0^R$ with $\alpha^2>1$. In the notation $z=f_1^A/s$, $\tau=f_0^A-\beta z$, put $v=|z|,\ T=|\tau|$. Then $1/2<v<T<1$. Set $p=dP,\ L_*=lr,\ x=1/P,\ x_1=1/r,\ Q=1/(P-1)$ and $D=T^2-v^2$. The two-corner angular form gives $D\ge Q-x_1>x^2$. [Three-corner reduction](ring-split-first-time.md) · [Two-corner angular form](ring-arbitrary-interior-time.md)

## The measured spin at the second ordinary node

Write $E=E_L$, $M=E_R$ and
\[
 \Delta=E^2+\sum_{i\le d}(Y-i)^2a_i-j_2^2
       =M^2+\sum_{w\ge Y}(w-d)^2 b_w-j_1^2 .
\]
The exterior time measures are $a_i,b_w$. In the two-row Gram projector for $L,A$, the angular form is $\operatorname{diag}(1,P-1)$. Select the column at $s$ by the vector $(u_s,e_s)/\sqrt r$, where $u_s=\sqrt r\,\tau$ and $e_s$ is its coordinate unit vector. Its two angular projections are $(-z,1)$. Pair it with the full spin test vector $(E,((Y-i)u_i)_i)$, whose angular projections are $(j_2,j_1)$. The Gram matrix after projection onto the orthogonal complement of the two angular rows gives
\[
 [\tau(E+Y-s)+zj_2-Qj_1]^2
 \ \le\ [D+x_1-Q][\Delta-Qj_1^2].                              \tag{1}
\]
The two factors are nonnegative. The outer time moment and exterior Cauchy bound give $\Delta\le M(M+W)$, $j_1^2\le M(M+W)$ and $|j_2|\le\sqrt{E(E+Y)}$. The right terminal atom is $Wq\alpha^2\le M$, so $W<M/7$. In particular
\[
 T(E+Y-s)\le v\sqrt{E(E+Y)}+2M(Q+\sqrt D).                     \tag{2}
\]
Here $x_1<Q$, and the normalization of the two-row spin projector uses both exterior third moments. [Gram projector](ring-split-two-angular-spin-budget.md) · [Third moment](ring-exterior-third-moment.md)

## What a small right mass would force

Assume $M\le10^{-60}$. Always $d<1$ because $E\ge YP\beta^2\ge Y(P-1)>d$. Also $E=1-h-M>49/50$. Since $Q<1,\ D<1$, (2) gives $T\le v\sqrt{1+Y/E}+4M/E$. Now $Y=d+h\le d+M/7$, $Y/E-d=[h+d(h+M)]/E<4M$, and $\sqrt{1+Y/E}<2$. Squaring the last bound for $T$ therefore gives $D<d+30M$.

Write $M_w=(w-d)b_w$, so $\sum M_w=M$. The outer pressure is
\[
 p^2=d^2+d+\sum_w\frac{d M_w}{w},\qquad
 Q=\frac{p+d}{1+\sum_w M_w/w}\ge(p+d)(1-M/d).
\]
Consequently $p<2$, and $p-x=(p^2-d)/p\ge d^2/p$. The lower bound $D\ge Q-x_1>Q-x$ now gives
\[
 d^3<Mp(p+31d)<66M .
\]
It follows that $d<5\cdot10^{-20}$ and $p<4\cdot10^{-10}$, since $p^2\le d^2+d+M$.

Put $g=(Y-s)r$ and $g_0=YP$. The mixed first-turn inequality (2) of the [arbitrary-list argument](ring-split-first-mixed-cost.md), divided by $d^2$, gives
\[
 a(|j_2|-|j_1|)\le g_0+\sqrt{g_0}.                              \tag{3}
\]
Indeed $V+S<1$, the angular brace divided by $d^2$ is at most $t^2g$, and $tg=(Y-s)L_*/d<YP=g_0$ because $L_*<p$. The dropped term has the required sign since $PdY>s^2$ and $v<1$. Also $g_0<2p<10^{-9}$. The third moment in its linear form gives
\[
 j_2^2\ge E-M-(Z-Y)M>1-4M .
\]
Together with $|j_1|<2M$ this implies $|j_2|-|j_1|>1/2$. Therefore (3) gives $a<10^{-4}$.

In particular $Y-s>Y/2$. The elementary upper bound $\sqrt{E(E+Y)}\le E+Y/2$ in (2) now gives $ED/2\le E(T-v)<2M(Q+\sqrt D)$. As $Q<2x<2\sqrt D$, we obtain $x<13M$. At the right terminal node, with $e=Z-Y$, the pressure gives $(Wq)^2> W^2 E/(eZ)\ge uE/(1+u)$ while $Wq<M$. Hence $u<3M^2$.

## The remaining cost of the first-axis spin is too small

The difference of the first two left pressures has a useful positive expression. With $\rho_w=(w-d)/d$ one gets exactly
\[
 p^2-L_*^2
 =a\left[(1+t)d^2+d+\sum_w\frac{M_w\rho_w}{(1+\rho_w)(t+\rho_w)}\right].
\]
Since $0<\rho_w\le u$, $p^2\ge M/(1+u)$, $p<2$, and $t>1/2$, division by $p+L_*$ gives
\[
 p-L_*\le a[(2d+1)x+(M/p)u/t]<40aM .                           \tag{4}
\]
For the stated constant one can use $M/p\le (1+u)p<4$, or the sharper $M/p\le\sqrt{2M}<1$, giving the bound $39M+6M^2<40M$ for the bracket.

Let $m_s=(Y-s)r\tau$ be the signed contribution to $j_1$ at $s$. The $Y$-weighted spatial moment for the repeated generator $A-R$ has budget $Y(P-1)^2/P$ at zero. The cost of all further left upper $A$ squares has to include $(Y-s)r$ at $s$. The reverse exterior squares on left ordinary nodes at and after $s$ have total at most one, with distances at most $Y-s$. The opposite ordinary $A$ squares have total at most $P-1$, with distances at most $e$. Dropping the remaining positive costs and applying Cauchy to the time masses after $s$ (total below one) gives
\[
 (j_1-m_s)^2
 \le Y(P-1)^2/P-(Y-s)r+(Y-s)+e(P-1)
 <p-L_*+up .                                                     \tag{5}
\]
In the last comparison use $Y(P-1)^2/P+(Y-s)<YP$ and $(Y+e)P=(1+u)p$. The derivation includes the lower horizon time atom and its angular square. [Native weighted moment](ring-split-lattice-moments.md) · [Repeating the first-axis spin](ring-split-first-time.md)

The pressure at $s$ gives $L_*^2\ge tM/(t+u)>M/2$, as $u<t$. Since $T>1/2$, $|m_s|>\sqrt M/3$. But $|j_1|<2M<\sqrt M/12$. Thus the left side of (5) exceeds $M/16$, whereas (4), $a<10^{-4}$ and $p<2$ bound its right side by $(40/10000+6M)M<M/16$. This proves the mass floor.

The native checker verifies (1), the weighted cost in (5) and the pressure difference with unequal measured pivots on interval-enclosed seven- and eight-rod data and on a rational ten-rod control. The constants in the scalar comparisons use exact fractions. The balanced singly and doubly spinning four-rod controls have no second ordinary left pole. On a reflected singly spinning four-rod control the right time mass is zero. The $22/91$ real-frame witness is static and also has zero ordinary and adjacent horizon time masses on its empty exterior side. Its periods violate the primitive lattice used in the three-corner reduction. [Exact controls](https://github.com/JamesBrofos/5d-vacuum-black-holes/blob/research-record/scripts/ring_split_small_mass_floor.py) · [Balanced rings](../lean/VacuumBlackHoles/TwoSpinRingWitness.lean) · [Real-frame witness](../lean/VacuumBlackHoles/RingRealFrameWitness.lean)

An independent derivation checked all four jump-sign combinations, the two horizon atoms and the scalar contradiction. It also found that balance at the three distinguished ordinary corners suffices for this argument. [Review and exact controls](ring-split-small-mass-floor-review.md)
