# A quadratic parametrization and the left axis sign at $n=1$

Write $d=\lambda_D$, $h=\lambda_H$, $R=1+j_2(\omega_1-\omega_2)$ as in (25)–(28). Throughout we impose $d,h>0$. Define

$$
t=D/d,\quad x=1/t,\quad q=d/t,\quad r=2r_R^-,
\quad w=\omega_1,\quad a=w-f^D_0,\quad b=\omega_2-f^D_0.
$$

The finite and right axis signs give $t,r>0$. Set $f=w-a$ and

$$
\begin{aligned}
L&=1-wa, & U&=rL, & I&=1-U,\\
H&=1-w^2-rL^2, & W&=w-Ua, & K&=r[f-qa], & A&=W-K,\\
F&=1+r(a^2-1), &P&=1+ra^2, &Y&=x-wW+aK .
\end{aligned}
$$

## Reduction of the equations

The coordinate identities are

$$
 I=R/t,\quad U=1+f^D_1/d,\quad
 W=(j_1+j_2)/t,\quad K=j_2/t,\quad A=j_1/t,\quad H=h/t.
$$

Initially write $U_0=1+f^D_1/d$ and $S=j_1+j_2$. The two parts of (27) give $R=t(1-U_0)$, $S-aR=tf$ and hence $S=t(w-U_0a)$. By the first part of (26) and $1-bj_2=R-aj_2$, one has $Lj_2=tU_0(f-qa)$. The right axis residue gives $r(h+d)=U_0(R+d)-wj_2$. Multiplying by $L$ and substituting the identity for $Lj_2$ yields $r(h+d)L=U_0(h+d)$, by $h=R-wS$. Thus $U_0=rL$. Moreover,

$$
U_0S-j_2-ar(h+d)=U_0(S-aR-ad)-Lj_2=0.
$$

Inserting $U_0=rL$ and $LS-ah=tf$ gives $j_2=r(tf-ad)$, including at $L=0$. Equation (25) then gives $H=h/t$.

Since $q,r,H>0$, also $1-w^2>0$ and $F>0$. For the latter use

$$
 F(1-w^2)=H+r(w-a)^2.
$$

The following three residuals are zero. The first is the defining identity for $R$, the second is the sum of (26), and the third is (28) after multiplication by $x^2$ and use of $D=d t$.

$$
\begin{aligned}
J&=I-x-K(a-b),\\
E&=(x-wW)b-W+qa+ax,\\
V&=(x-wA)(x-A(a-b))-xWf+(2q-wK)I-q.
\end{aligned}
$$

Define

$$
X=Fx-w^2F^2+r^2 f^2+q(F-r).
$$

The three polynomial identities

$$
 J=H+bK-Y,\qquad r(E+aJ)=rbY-PK,\qquad
 V-WE-LX=-(x-2wW+wK)J
$$

reduce the system to $Y=H+bK, rbY=PK, LX=0$. In particular

$$
 rY(Y-H)=PK^2.
$$

They hold for $a=0$, $K=0$, and $I=0$.

## Selection by the left axis at $L\ne0$

Assume $L\ne0$, so $X=0$. Let

$$
 P_L=-2h(h+d)r_L^+/t^2
      =H(x-wA)+xK f+qI(x-wW).
$$

The sign (19) gives $P_L>0$. Direct expansions give

$$
\begin{aligned}
 r P_L &=F\{r(q+1-w^2)Y+K^2\},\\
 F\{P(q+1-w^2)+Y-H\}&=r(H+q)+X,\\
 FY&=rq-P(Fq+rf^2)+X .
\end{aligned}
$$

The first identity uses only the coordinate definitions. Combining the first two with $rY(Y-H)=PK^2$ and $X=0$ gives

$$
             P P_L=r(H+q)Y .
$$

Thus $Y>0$. The last displayed expansion implies $r>PF$. If $a^2\ge1$, then $F\ge1$ and $P\ge1+r>r$, a contradiction. We have proved $a^2<1$, hence $0<F<1$.

The square completion of (37) in [the initial exploration](exploration-n1.md) gives

$$
 C/(dt)=U^2+H+x-wA+q(1+I).
$$

Multiplication by $F$ and simple expansion give

$$
 F C/(dt)=(H+q)\{F+r(1-F)\}+X.
$$

Since $r>0$ and $0<F<1$, this gives the strict bound $C>d(h+d)$ on $L\ne0$. Its right side tends to zero when both rods shrink. The argument uses the three signs $r_D^->0, r_R^->0, r_L^+<0$.

## Recovering all admissible roots

For the $L\ne0$ chart take $(w,a,r)$ with $r>0, H>0, L\ne0$ and $r>PF$, as required by the left axis sign. For variable $q$, set

$$
 x=w^2F-r^2 f^2/F+q(r/F-1),\qquad
 Y=x-wW+aK.
$$

Both $Y$ and $K$ are affine in $q$. Take all real roots of

$$
                    rY(Y-H)-PK^2=0
$$

for which $q,x,Y>0$. The affine function $Y$ has slope $(r-PF)/F>0$. At its unique real point $Y=H/2$ the polynomial is strictly negative, so it never vanishes identically on a parameter fiber. A linear fiber can be solved directly. For these roots set $b=PK/(rY)$. The physical parameters are

$$
 d=q/x,\quad f^D_0=f,\quad f^D_1=-Iq/x,\quad
 j_1=A/x,\quad j_2=K/x,\quad \omega_1=w,\quad \omega_2=b+f.
$$

Retain a root precisely when $G(0)>0$ and $G(h)>0$, with $h=H/x$ and the horizon numerator $G$ in [the residue formulas](residues.md). These two rational tests are well defined. The quadratic gives $Y=H+bK$, while the reconstruction gives $rbY=PK$. The three residual identities then give $J=E=V=0$. In the inverse substitution the first angular residual times $x$ is $wJ$, and the sum of the angular residuals times $x$ is $-E$. The Ernst equations follow from $I=R/t, W=f+Ia, D=dt$. The reconstructed right residue equals $r/2$ since $U(I+q)-wK=r(H+q)$. Also $D/(2hd)>0$ and $P P_L=r(H+q)Y>0$. The balance formula above gives $C>0$ by the same implication $Y>0\Rightarrow a^2<1$, so (36) gives $r_D^+<0$. This verifies every endpoint sign after the two horizon tests, and proves the converse by recovering the parameters of each admissible point. The reconstruction includes $j_2=0, j_1+j_2=0, a=0, R=0$.

On $L=0$, use independent parameters $w,r,q$ with $0<w^2<1, r,q>0$, and set $a=1/w$. Here $H=1-w^2>0$ and $K=r(w^2-1-q)/w\ne0$. Take either real root of $rY(Y-H)=PK^2$; both roots are nonzero. Set $x=Y+wW-aK$ and use the same formulas for $b$ and the physical parameters. Retain roots with $x>0$ and the signs $P_L>0, G(0)>0, G(h)>0, r_D^+<0$, evaluated using the stated reconstruction. The right and lower finite axis signs follow as above. The system holds because $LX=0$ automatically. The inverses $w=\omega_1, r=2r_R^-, q=d^2/D, Y=H+bj_2/t$ give exhaustiveness on this stratum as well. For every root passing the length and axis tests, the upper horizon residue violates (20), by [the horizon sign argument](n1-horizon-sign.md). Thus the first chart covers the entire admissible set.

For an exact doubly spinning example take $(w,a,r)=(1/4,0,11/12)$. The root $q=3/32$ gives $x=5/16,\ Y=1/4$, and the reconstruction yields

$$
(d,j_1,j_2,\omega_1,\omega_2,f^D_0,f^D_1)
= (3/10,1/15,11/15,1/4,5/4,1/4,-1/40).
$$

The original equations give $h=1/15,\ D=24/25,\ C=1463/1200$ and the six residues in rod order are $(-11/2,-1/8,1/24,24,-6,11/24)$. Both spins and their sum are nonzero.

At the balanced $n=0$ control, $d=9/7, h=3/7, D=9/49, C=0$, $w=a=1/2$ and $r=4/3$. Here $F=0$, $H=0$, even though the actual $h/t=3$. The specialization to $n=1$ in the defining rod factor and in the two Ernst equations is essential.

[Exact polynomial and reconstruction checks](https://github.com/JamesBrofos/5d-vacuum-black-holes/blob/research-record/scripts/check_n1_parametrization.py)
