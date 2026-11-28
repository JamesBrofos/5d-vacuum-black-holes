# The exceptional fiber for nonzero rod winding

Consider the fiber $1-\omega_1(\omega_1-n f_0^D)=0$ of the unbalanced moduli space defined by (25)–(28). Write $d=\lambda_D$ and $h=\lambda_H$. Every point of the fiber satisfying the rod lengths and axis signs has $C>2d(h+d)$. The upper horizon sign (20) excludes the fiber for $|n|=2$, as it does for [the case $n=1$](n1-horizon-sign.md). For every $|n|\ge3$ the infimum of $C/[d(h+d)]$ on the admissible exceptional fiber is exactly $2$.

## Reconstruction and balance

Fix $n\ne0$. Define $s=n^2$, $w=\omega_1$, $a=w-n f_0^D$, $f=n f_0^D$, $b=n(\omega_2-f_0^D)$, $k=j_2/n$, $U=1+n f_1^D/d$ and $v=D/(sd)$. Define $R=n+j_2(\omega_1-n\omega_2)$ as in (27). Then (27) gives $R/n=v(1-U)$ and $j_1+k=v(w-Ua)$. Equation (25) gives $h=R/n-w(j_1+k)$. By the first equation of (26),
$$
j_1=w(R/n-ak)+dUa,\qquad (1-wa)k=U(vf-da).
$$
The length and lower finite-axis signs give $v>0$ since $D=2hd r_D^-$. On $wa=1$ one has $w\ne0$ and $h=v(1-w^2)>0$. Thus $w(vf-da)=v(w^2-1)-d<0$. This forces $U=0$, or $n f_1^D=-d$.

Put $u=w^2$, $Q=uv$, $B=2(h+d)r_R^-$ and $X=wb$. The right axis numerator in the [residue formulas](residues.md) gives $B=-wk>0$. Since $j_1+k=vw$ and $R/n=1+k(a-b)=v$, the physical parameters obey
$$
j_2=-n B/w,\quad j_1=(Q+B)/w,\quad X=1+(Q-u)/B,\quad
n f_0^D=(u-1)/w,\quad n\omega_2=(u-1+X)/w.
$$
The second equation of (26), multiplied by $nw$, becomes $-sB=1-u+(1-Q-B)X+d$. Using $BX=B+Q-u$ gives
$$d=(Q-1)(1+X)-(s-1)B.\tag{1}$$

The left residue satisfies the identity
$$
-2h(h+d)r_L^+=(1-Q)(h+d+hB/Q).
$$
In fact $1-wj_1=1-Q-B$, $j_2 f_0^D=hB/Q$ and $f_1^D(w(j_2+n j_1)-n)=d(1-Q)$. Hence $Q<1$. Equation (1) and $s\ge1$, $d>0$ imply $X<-1$, or $0<2B<u-Q$. Consequently $0<u,v<1$. Define $e=B/(u-Q)$, so $0<e<1/2$. Conversely, start with $0<w^2<1$, $0<v<1$, $0<e<1/2$ and put
$$
Q=uv,\quad B=eu(1-v),\quad X=1-1/e,\quad
d=(1-Q)(1-2e)/e-(s-1)B,\quad h=v(1-u).
$$
Use the displayed physical parameters and $n f_1^D=-d$. Substitution gives (25)–(28) and $D=sdv$. For $d>0$, the left, lower finite and right axis signs follow directly. Expanding (37) gives
$$
C=d\big[2(h+d)+(1-v)\{1+(s-2)eu\}\big].\tag{2}
$$
The last brace is at least $1-eu>0$. Hence $C>2d(h+d)$, and $r_D^+<0$ follows from $C=-2d(h+d)(r_D^++r_R^-)$. The remaining admissibility tests are precisely $G(0)>0$ and $G(h)>0$ for the horizon numerator in the residue formulas.

## The horizon obstruction at $|n|=2$

Here $s=4$. Put $z=(u-Q)/(1-Q)$. Then $0<z<1$, $u=Q+z(1-Q)$ and $d>0$ gives $z<(1-2e)/(3e^2)$. The following exact coefficient certificate gives $G(0)<0$. Define
$$
P=\frac{-4u^2e^3G(0)}{(1-u)(1-Q)},\qquad m=\frac Q{1-Q}.
$$
After substituting $u=Q+z(1-Q)$, $v=Q/u$, $P$ is polynomial in $Q,z,e$. Expand it as $(1+m)^2P=zP_0+mP_1+m^2P_2$ at $Q=m/(1+m)$. Direct substitution in $G(0)$ gives
$$
\begin{aligned}
P_0&=12e^4z^2+(12e^3-8e^2)z+(1-e)^3,\\
P_1&=(24e^4+4e^3)z^2+(19e^3-14e^2-e)z+(2-e)(1-e)^2,\\
P_2&=(12e^4+4e^3-4e^2)z+7e^3-e^2-3e+1.
\end{aligned}
$$
For each $P_i$ first substitute $z=Z y/(1+y)$, then $e=(l+rc)/(1+c)$. Take the following two intervals with their $Z$.
$$
(l,r,Z)=(0,1/3,1),\qquad (1/3,1/2,(1-2e)/(3e^2)).
$$
They cover the stated domain with $y>0$, $c\ge0$, taking $e=1/3$ in the second interval. Clear $(1+y)^{\deg_z P_i}$ and, in the second interval, $(3e^2)^{\deg_z P_i}$ before the $e$ substitution. Next clear $(1+c)$ to the degree in $e$ of the resulting polynomial. The table gives the constant term and the smallest nonzero coefficient in $(c,y)$ in the resulting six expansions. All coefficients are nonnegative and the constants are positive.

| Range of $e$ | $P_0$ | $P_1$ | $P_2$ |
| --- | --- | --- | --- |
| $(0,1/3)$ | $1,4/27$ | $2,8/27$ | $1,4/27$ |
| $[1/3,1/2)$ | $8/243,4/243$ | $20/243,8/243$ | $4/81,4/81$ |

All cleared factors are positive, so $P_i>0$. Since $z,m>0$, $P>0$. The coefficient of $G(0)$ in $P$ is strictly negative, contradicting (20).

## The limiting family for every $|n|\ge3$

Fix $w=19/20$, $e=2/5$ and take $v\to1^-$ at fixed $n$. At $v=1$ the rod lengths are $h=39/400$ and $d=39/800$. The two horizon numerators there are
$$
G(0)=\frac{1521(1444s-12555)}{462080000s},\qquad
G(h)=\frac{177957(19s-81)}{2432000000s}.
$$
Both are strictly positive for $s\ge9$. Continuity gives an interval of $v<1$ on which both remain positive, $d>0$ and $h>0$. The reconstruction gives the four axis signs throughout this interval, with $r_R^-$ tending to zero. Equation (2) gives the limiting ratio $2$ and the strict lower bound throughout the exceptional fiber. In particular $|n|(|n|+2)/(|n|+1)$ is too large to bound the ratio on the entire admissible set at any $|n|\ge3$.

For $n=3$ and $v=9999/10000$, the physical parameters $(d,f_0^D,f_1^D,j_1,j_2,\omega_1,\omega_2)$ are
$$\left(\frac{1940253}{40000000},-\frac{13}{380},-\frac{646751}{40000000},
\frac{949943}{1000000},-\frac{57}{500000},\frac{19}{20},-\frac{213}{380}\right).$$
The exact ratio is $11693834/5839863$. All six endpoint signs hold.

The [endpoint sampling check](https://github.com/JamesBrofos/5d-vacuum-black-holes/blob/research-record/scripts/check_exceptions_nonzero.py) evaluates the original four moduli equations, both rod lengths, and all six residues at two smaller distances from $v=1$. It uses rational arithmetic and prints the ratio excess to 60 digits. Each sample is admissible. The entries give $C/[d(h+d)]-2$ rounded to nine significant figures.

| $n$ | $1-v=10^{-8}$ | $1-v=10^{-24}$ |
| --- | --- | --- |
| 3 | $2.41162435\times10^{-7}$ | $2.41162393\times10^{-23}$ |
| 10 | $2.48739063\times10^{-6}$ | $2.48738462\times10^{-22}$ |

At the balanced $n=0$ ring with $w=1/2$, $1-w(w-nf_0^D)=3/4$ and $C/[d(h+d)]=0$. The coordinates $k$ and $v$ require $n\ne0$. All identities, the two coefficient tables and the rational example are checked in [the exact calculation](https://github.com/JamesBrofos/5d-vacuum-black-holes/blob/research-record/scripts/check_exceptions_nonzero.py).

The conditions just tested are the approved algebraic ones. For the rational $n=3$ witness the matrices reconstructed from the common-endpoint transfers violate the symmetry (16). For $x=2k$ and $P(x)=x(x-h)(x-h-d)$, the zero-based $(0,2)$ entry of $P(x)(F_L-F_L^T)$ is the constant $-11373279997779/1520000000000000$. At the balanced $n=0$ control the same entry vanishes. The witness establishes a bound on the endpoint-admissible set. It does not establish existence of an unbalanced spacetime with that ratio. [Exact matrix calculation](https://github.com/JamesBrofos/5d-vacuum-black-holes/blob/research-record/scripts/check_exception_symmetry.py)
