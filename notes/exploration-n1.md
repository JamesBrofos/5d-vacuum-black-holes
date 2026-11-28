# The doubly spinning projection at $n=1$

The numerical projection is the upper left panel of Figure 2 of Lucietti and Tomlinson, arXiv:2012.00381v2. Figure 1 shows the rod structure. Section 4 gives a spin grid spacing of 0.02 for the projection and 0.015 for a separate search imposing balance. [Paper](../references/lucietti-tomlinson-2021/paper.pdf)

## Balanced black ring control

Set $n=0$, $v^2=4/7$, $t=2v^2-1=1/7$ in the singly spinning family after (64). Equations (59) and (60) give $\lambda_D=9/7,\ j_1=8/7,\ \omega_1=1/2$, with $j_2=\omega_2=f^D_0=f^D_1=0$. Direct rational substitution gives $\lambda_H=3/7,\ D=9/49,\ C=0$ and all four residuals in (26) and (27) vanish. In units $8M/(3\pi)=1$, the six residues $(r_L^+,r_H^-,r_H^+,r_D^-,r_D^+,r_R^-)$ are $(-1/8,-3/8,1/2,1/6,-2/3,2/3)$. The finite-axis pair agrees with (62). [Residue formulas](residues.md)

## Comparison with the published grid

The script recovered **all 3,301 black dots** in the published $n=1$ panel. It found 26,353 roots across eleven lengths whose horizon length and six signed endpoint residues each exceeded $10^{-8}$. From the static point at each length it continued in $j_1$ and in both directions of $j_2$. Each of the four scaled residuals described below had absolute value at most $2\times10^{-10}$. The finite rod lengths were $0.002,0.02,0.1,0.3,0.7,1.5,4,12,40,150,1000$. An accepted point at any one length sufficed to include its spin pair.

The smallest sampled $C$ was $1.21657221825\times10^{-5}$, at $(j_1,j_2,\lambda_D)=(1,0,0.002)$. The projection used equations (26), (27), (30), and all six strict signs in (19)–(20) evaluated in double precision. The authors instead describe solving the full symmetry equation (16) and checking (17)–(18) on the rods. Agreement concerns the displayed spin pairs. The sampled roots and their signs have no interval certification, and continuation can miss disconnected branches.

The minimum lies on the singly spinning line. At $j_1=1$, $j_2=0$, $d=\lambda_D=1/500$, (60) gives $q=1-v^2=d/(1+d)=1/501$. By (59), $t$ is the positive root of $251001t^2-500t-501=0$. Substituting that root into (60) and (64) gives $\lambda_H\simeq 8.72015654\times10^{-5}$ and $C\simeq 1.2165722182496264\times10^{-5}$.

| $j_1$ | First and last $j_2$ on the shared grid |
| --- | --- |
| 0.00 | $-0.98,\ 0.98$ |
| 0.40 | $-0.60,\ 0.58$ |
| 0.60 | $-0.66,\ 0.38$ |
| 0.80 | $-0.60,\ 0.20$ |
| 1.00 | $-0.40,\ 0.12$ |
| 1.20 | $-0.20,\ 0.06$ |
| 1.40 | $0.00,\ 0.00$ |

Run the following command from the study root. The comparison invokes Poppler's `pdftocairo` to read circular vector markers in the authors' figure. Their centers lie within 0.01 grid steps of the assigned coordinates. Removing the comparison flag runs the independent scan alone. The optional `--plot figure.png` argument saves the projection when Matplotlib is available. [Script](https://github.com/JamesBrofos/5d-vacuum-black-holes/blob/research-record/scripts/explore_n1.py) · [Published vector graphic](../references/lucietti-tomlinson-2021/source/n12310ModSpace.pdf)

```sh
uv run python scripts/explore_n1.py --compare-paper
```

## A square in the balance condition

Write $R=1+j_2(\omega_1-\omega_2)$ for $n=1$. Equations (25), (28) and (37) imply the polynomial identity

$$
\begin{aligned}
&\lambda_D^2\big[C-D(1+f^D_1/\lambda_D)^2
-\lambda_D(\lambda_H+1-\omega_1j_1+\lambda_D-f^D_1)\big] \\
&\qquad = -(f^D_1+2\lambda_D)(f^D_1 D+\lambda_D^2R).
\end{aligned}
$$

This follows by expanding and using $\lambda_H=R-\omega_1(j_1+j_2)$. The right side vanishes by (27). On the unbalanced moduli space $D=2\lambda_H\lambda_D r_D^->0$, so positivity of the remaining bracket would suffice to give $C>0$. Its smallest sampled value was $0.00408702716224$ at $(1,0,0.002)$. A general sign proof is open. At the balanced $n=0$ control the actual $D$ inserted in the square plus remainder for $n=1$ gives $144/49$, while (37) gives zero.

## Coordinates for solving (26) and (27)

For fixed $\lambda_D>0,\ j_1,\ j_2$, use the four variables

$$
x=(1+\lambda_D)(\omega_1-f^D_0),\quad
y=\omega_2-f^D_0,\quad
p=(1+\lambda_D)f^D_0/\lambda_D,\quad
q=(1+\lambda_D)f^D_1/\lambda_D^2.
$$

The inverse gives $f^D_0=\lambda_D p/(1+\lambda_D),\ f^D_1=\lambda_D^2 q/(1+\lambda_D),\ \omega_1=f^D_0+x/(1+\lambda_D),\ \omega_2=f^D_0+y$. The variables absorb the Myers–Perry orders $f^D_0=O(\lambda_D)$, $f^D_1=O(\lambda_D^2)$ near $\lambda_D=0$. The static solution has $q=-(1+\lambda_D)/(1+2\lambda_D)$. Adding (26) at $n=1$ gives a first elimination without division,

$$
(j_1+j_2)(1+\omega_1y)=x+y.
$$

In these coordinates the script divides the first and second components of (27) with denominators cleared by $\lambda_D$ and $\lambda_D^2$, respectively. It checks the transformed equations against the originals in symbolic arithmetic.

## A candidate quadratic chart

At $n=1$, write $d=\lambda_D$ and define

$$
a=\omega_1-f^D_0,\quad b=\omega_2-f^D_0,\quad
s=-f^D_1/d,\quad z=a+f^D_0/s.
$$

Consider the part with $a s\ne0$. Write $w=(1-s)a+sz$ and $f=s(z-a)$, so $\omega_1=w,\ f^D_0=f,\ \omega_2=b+f$. Define

$$
\begin{aligned}
T&=1-wb-z(a-b)\{s-(1-s)wb\},\\
N&=1-sza-(1-s)b^2,\qquad K=(1-s)(1-wz)b,\\
J&=zN-K,\qquad E=zN(1+wb)-(a+b)T .
\end{aligned}
$$

On the part with $T\ne0$ the candidate recovery formulas are

$$
R=N/T,\qquad j_2=K/T,\qquad j_1=J/T,\qquad d=E/(aT),\qquad f^D_1=-sd .
$$

Indeed, the second component of (27) gives $sD=dR$. The first then gives $j_1+j_2=zR$ with $s\ne0,\ d>0$. Insert this and $R=1+j_2(a-b)$ into (26). The linear combination that eliminates $d$ gives $Tj_2=K$, while the sum gives $a d T=E$. Conversely, substituting the recovery formulas sets both components of (26) to zero identically. If $R\ne0$, (28) becomes

$$
D/R=(1-wj_1)\{1-z(a-b)\}-zf+2d-wj_2.
$$

Thus $sD=dR$ becomes a single equation for $b$ at fixed $(a,s,z)$,

$$
(1-2s)E-sa\big[(T-wJ)\{1-z(a-b)\}-zfT-wK\big]=0 .
$$

The left side is a polynomial of degree at most two in $b$. The script checks the angular identities and the polynomial degree by exact expansion. This gives a candidate chart on $asTR\ne0$ for subsequent review. Rod and residue inequalities, real roots, possible lower-degree fibers, and the omitted sets still require analysis. The balanced ring control has $s=0$, outside this chart.

## Approach to the extremal singly spinning corner

Keep $j_1=1$, $j_2=0$ at $n=1$ and let $d=\lambda_D>0$ tend to zero. In (59)–(60), $1-v^2=d/(1+d)$ and $t$ is the positive root of $(1+d)^2t^2=d(t+1+d)$. Hence $t/\sqrt d\to1$. On this path (60) and (64) simplify to

$$
\lambda_H=\frac{dt}{(1+d)(1+t)},\qquad
\frac{C}{d^2}=\frac{(t+1+d)/(1+d)^2+2t/(1+d)+2+t}{1+t}.
$$

Consequently $\lambda_H/d^{3/2}\to1$ and $C/d^2\to3$. The exact check substitutes the path into all four equations, reduces modulo the displayed quadratic, and verifies all six residue signs using positive coefficients. Decimal evaluations use 100-digit arithmetic; for example $d=10^{-24}$ gives $C/d^2\simeq3.000000000001$. This verifies an admissible sequence with $C\to0$ directly. The balanced $n=0$ control earlier in this note attains zero at positive rod lengths. [Exact and high-precision checks](https://github.com/JamesBrofos/5d-vacuum-black-holes/blob/research-record/scripts/n1_corner.py)

For two doubly spinning numerical checks, hold $j_1=1$ and set $j_2=d^2$. Starting from the exact singly spinning point at each length, solve (26) and (27) with 160-digit arithmetic. At $d=10^{-8}$ and $10^{-24}$ the respective values of $C/d^2$ are approximately $3.0000999849926241$ and $3.000000000000999999999998$. Both samples satisfy the six strict endpoint signs numerically; the maximum scaled equation residual is below $10^{-100}$ in each case. These two values are diagnostic samples. The algebraic limits above use the $j_2=0$ family.
