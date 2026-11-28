# Exceptional fibers of the quadratic chart at $n=1$

Use $d=\lambda_D, h=\lambda_H, w=\omega_1, f=f^D_0, a=w-f, b=\omega_2-f, s=-f^D_1/d$, as in the [quadratic chart](exploration-n1.md). This note covers each factor of $asTR$ that the chart divides by. All formulas refer to (25)–(28) and (37) of Lucietti and Tomlinson. Equations (19), (20), and (30) impose the six endpoint signs and $h,d>0$.

## Identities before any exceptional-case division

Put

$$
\tau=D/d,\quad R=1+j_2(a-b),\quad S=j_1+j_2,\quad A=1-s,\quad
u=f+sa=w-Aa,\quad B=2(h+d)r_R^- .
$$

Both $\tau$ and $B$ are strictly positive, since $D=2hd r_D^-$. From (25) and (27),

$$R=\tau s,\qquad S=\tau u,\qquad h=R-wS=\tau(s-wu). \tag{1}$$

The numerator of the right residue and (26) give

$$
B=A(1+d)-(u+Ab)j_2,\qquad aB=A S-j_2,\qquad
B(1-wa)=A(h+d). \tag{2}
$$

For the middle identity, the first angular equation is $j_1=w(1-j_2b)+dAa$. Substitute this into $AS-j_2-aB$ and use $u=w-Aa, S=\tau u, R=\tau s$. For the last identity, subtract $A(h+d)$ from the displayed expression for $B$. Using $h=1+j_2(a-b)-wS$ gives $w(AS-j_2)=waB$. In particular,

$$
1-w^2=\frac h\tau+\frac{B}{h+d}(1-wa)^2>0,\qquad
1-au=A\left(\frac{h+d}{B}+a^2\right). \tag{3}
$$

On $s\ne0$ let $z=u/s$. Then $h=R(1-wz)>0$. The first two parts of (26), together with $S=zR$, imply the chart identity $Tj_2=(1-s)(1-wz)b$, including when $T=0$. For a direct derivation multiply the second angular equation by $A$ and subtract $s$ times the first. The resulting equation is

$$
(1-wb)j_2=-u+sS+Ab(1-wS).
$$

Set $S=z[1+j_2(a-b)]$, collect $j_2$, and use $u=sz$. The coefficient is $T=1-wb-z(a-b)[s-Awb]$.

If $T=0$, then $s=1$ or $b=0$. On $b=0$, $T=1-au$, so (3) forces $s=1$ again. Conversely $s=1$ forces $wa=1, u=z=w$ by (2), and $T=1-wa=0$. Equation (1) gives $R=0\iff s=0$. On $a=0$, (1) and (2) give $0\le w^2<s<1$. Thus the three cases below are disjoint and exhaust the excluded set.

## The fiber $T=0$, or $s=1$

Here $wa=1, 0<w^2<1, f=w-1/w$. Use $w,\tau,B$ as parameters and put $q=\tau w^2>0, X=wb$. Equations (1), (2), $R=1+j_2(a-b)$, and the sum $S(1+wb)=(1+d)a+b$ of (26) successively give

$$
j_2=-B/w,\quad j_1=\tau w+B/w,\quad
X=1+(q-w^2)/B,\quad d=(q-1)(1+X),\quad h=\tau(1-w^2). \tag{4}
$$

Take $f^D_1=-d, \omega_2=f+X/w$. Substitution in (26)–(28) gives all four equations and $D=\tau d$. Thus these parameters with $0<w^2<1, \tau,B,d>0$ and the six explicit endpoint signs give exactly this fiber. In particular, the formulas allow a root test using only the parameters and the [residue expressions](https://github.com/JamesBrofos/5d-vacuum-black-holes/blob/research-record/scripts/residues.py).

The left residue decides the sign of $1-q$. Its signed numerator is

$$
\begin{aligned}
-2h(h+d)r_L^+
 &=h(1-wj_1)+j_2 f+f^D_1(w S-1)\\
 &=(1-q)\left(h+d+\frac{h B}{q}\right). \tag{5}
\end{aligned}
$$

Indeed $wj_1=q+B, j_2 f=B(1-w^2)/w^2=h B/q$. By (5), $q<1$. Then (4) and $d>0$ give $2B<w^2-q<1-q$. The square completion in the [exploration note](exploration-n1.md) at $s=1$ gives

$$C=d\left(h+1-q-B+2d\right)>0. \tag{6}$$

Subtracting $d(h+d)$ in (6) gives $d(1-q-B+d)>0$ since $2B<1-q$ and $B,d>0$. Thus $C>d(h+d)$.

This proof makes no division by $1-wa$. The [upper horizon sign](n1-horizon-sign.md) rules out this entire fiber under the complete admissibility hypotheses.

## The fiber $s=R=0$

Here $u=f, S=\tau f, h=-\tau wf>0$, so $w$ and $f$ have opposite signs and $wa=w^2-wf>0$. From $R=0$ one has $j_2\ne0, b=a+1/j_2$. Equation (2) gives $j_1=aB$ and $wj_2=-h-waB<0$, hence $f/j_2>0$. At $R=0$, (28) becomes $D=S[(1-wj_1)/j_2-f]$. The first Ernst equation reduces to $fD=dS$, and $S\ne0$, so

$$d+f^2=\frac{f}{j_2}(1-wj_1). \tag{7}$$

It follows that $1-wj_1>0$, whence $C=D+d(h+1-wj_1+d)>0$.

For reconstruction take $a,f$ with $f\ne0$, put $w=a+f$, and take the positive roots in $d$ of

$$
d(f^2+d-fw^2a)-f(1-awd)[f-a(f^2+d)]=0. \tag{8}
$$

For each root with $N_0=f-a(f^2+d)\ne0$, set

$$j_2=d/N_0,\quad j_1=a(d-wj_2),\quad
b=a+1/j_2,\quad \omega_2=b+f,\quad f^D_1=0 .$$

Check (19), (20), (30) on the resulting point. To prove coverage, substitute (7) into $j_2+f=(1-wj_1)b$. This gives $j_2N_0=d$, proving $N_0\ne0$. Substituting $j_1=a(d-wj_2)$ into (7) now gives (8). Conversely (8) gives (7), and $j_2N_0=d$ gives the second angular equation after using (7) and $f\ne0$. The first angular equation follows directly from $1-j_2b=-aj_2$, and (7) gives $fD=dS$ even before testing the length and residue signs.

This fiber contains admissible doubly spinning points. One rational example comes from $a=8/17, f=-1/8, d=289/1984$, giving $j_1=4896/26257, j_2=-4913/6776, w=47/136, \omega_2=-40625/39304$. Its horizon length is $2585/13888$, and $C=1511181/1860496$. Direct substitution gives the required six residue signs. The [exact calculation](https://github.com/JamesBrofos/5d-vacuum-black-holes/blob/research-record/scripts/n1_exceptional.py) also checks all four equations at this point.

## The fiber $a=0$

Put $y=w^2$. Here $f=u=w, h=\tau(s-y)>0, B=(1-s)(h+d)>0$, so $0\le y<s<1$. Equations (1) and (2) give

$$
j_1=s\tau w,\quad j_2=A\tau w,\quad
A\tau wb=1-s\tau,\quad b(1-s\tau y)=w(1+A\tau).
$$

The last two equalities imply the first identity below by multiplication. For the second use (28), $1-j_1(a-b)=R-S(a-b)=\tau(s+wb)$, and $D=\tau d$. After cancellation of $\tau>0$, this gives $(1-2s)d=s-2s\tau y+wb(1-\tau y)$. Multiply by $A\tau$, use $A\tau wb=1-s\tau$ and simplify using the first identity. Since $A>0$, this yields

$$
1-(s+y)\tau+(2s-1)y\tau^2=0,\qquad
\tau(1-2s)d=1-\tau y. \tag{9}
$$

Let $F=1+(1-2s)\tau$. If $s=1/2$, (9) gives both $\tau y=1$ and $\tau s=0$, impossible. The first part of (9) gives $\tau F y=1-s\tau$. If $F=0$, then $s\tau=1$ and $(2s-1)\tau=1$, forcing $s=1$. Thus all denominators in the following recovery are nonzero,

$$
y=\frac{1-s\tau}{\tau F},\qquad
d=\frac{1-s}{(1-2s)F},\qquad
b=\frac{w(1+A\tau)}{1-s\tau y}. \tag{10}
$$

The last denominator could vanish only if $w(1+A\tau)=0$, which implies $w=0$ and hence the denominator is one. Take each real $w$ with $w^2=y$, recover $f, j_i$ as above and set $f^D_1=-sd, \omega_2=w+b$. Equation (10) ensures both identities in (9), $A\tau wb=1-s\tau$, and $b(1-s\tau y)=w(1+A\tau)$. Substitution gives the original four equations and $D=\tau d$. This includes $w=0$. Imposing the positive lengths and six endpoint signs gives exactly the admissible points. The left residue reduces to

$$-2h(h+d)r_L^+=\frac{s\tau(1-s)^2}{1-2s},$$

so one may restrict to $0<s<1/2$ at the start. Applying (9) to the square completion yields

$$s C=d(h+d)(s^2-s+1)>0. \tag{11}$$

Indeed the difference after dividing by $d$ is $(1-2s)\tau y+s+(2s-1)d$, which vanishes by (9). The positive final factor is $(s-1/2)^2+3/4$.

## Black ring control

At the balanced $n=0$ ring $d=9/7, w=1/2, j_1=8/7, j_2=\omega_2=f=f^D_1=0$. Then $s=0$ and the paper's $R=n+j_2(\omega_1-n\omega_2)$ vanishes, yet $j_2=0$. Thus the first inference from $R=0$ on the second fiber uses $n=1$ essentially. The original equations give $C=0$ and six strictly signed residues at this control.
