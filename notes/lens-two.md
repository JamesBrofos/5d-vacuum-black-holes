# The four-rod vacuum system for L(2,1)

The numerical length-ratio scan suggests the sharp constant 8/3. Here is a reduction and a positivity argument with both spins free. Put $d=\lambda_D$, $h=\lambda_H$, $s=4$, $t=D/(4d)$, $x=1/t$, $q=d/t$, $w=\omega_1$, $f=2f_0^D$, $a=w-f$, $b=2(\omega_2-f_0^D)$, $k=j_2/2$ and $r=2r_R^-$. Then $x,q,r>0$ by the lengths and (19). The velocities, Ernst potentials and second angular momentum here have been scaled by the rod integer 2.

Set $L=1-wa$, $p=1-w^2$, $U=rL$, $I=1-U$, $W=w-Ua$, $K=r(f-qa)$, $A=W-K$, $H=p-rL^2$, $F=1+r(a^2-1)$ and $T=F+4r$. The original equations give
$$
 I=x[1+k(a-b)],\quad W=x(j_1+k),\quad K=xk,\quad
 A=xj_1,\quad H=xh,\quad 2f_1^D=-dI.
$$
Indeed first define $I_0=x[1+k(a-b)]$, $U_0=1-I_0$, $W_0=x(j_1+k)$, $K_0=xk$ and $H_0=xh$. Equation (27) gives $W_0=w-U_0a$ and $2f_1^D=-dI_0$. Then $H_0=I_0-wW_0=p-U_0 L$. The first equation of (26) gives $LK_0=U_0(f-qa)$. The right axis numerator gives $r(H_0+q)=U_0(I_0+q)-wK_0$. Multiply the latter by $L$ and insert $LK_0$ to get $U_0=rL$, since $H_0+q>0$. The same two equations give $K_0=U_0W_0-a r(H_0+q)=r(f-qa)$. This argument holds also at $L=0$. We have $p=H+rL^2>0$ and $pF=H+r f^2>0$.

Put $Y=x-wW+aK$, $\ell=H(x-wA)+xKf+qI(x-wW)=-2x^2 h(h+d)r_L^+>0$. The three residuals that must vanish are
$$
 J=I-x-K(a-b),\quad E=(x-wW)b-W+qa+ax-3K,
$$
$$
 N=(x-wA)(x-A(a-b))-xWf+(8q-4wK-3qI)I-4q .
$$
These are the defining equation for $I$, the sum of the first angular equation and twice the second, and (28) multiplied by $x^2$. Set
$$
 X=Fx-w^2F^2+4r^2 f^2+q[F-r-3r(1-F)].
$$
The following identities are polynomial expansions:
$$
 LX=N-WE+(x-2wW+wK)J,\quad
 rY(Y-H)-TK^2=rKE+r(aK-Y)J .
$$
Write $c=C/(dt)$. Subtract (28) from (37), use $2f_1^D=-dI$ and $J=0$, and obtain
$$
 c=U^2+H+x-wA+q(1+I)+3r(p+q).
$$
In particular the correction to the $n=1$ balance is positive. Direct expansion gives
$$
 Fc=(H+q)[F+r(4-F)]+X,\quad FY=4rq-T(Fq+r f^2)+X,
$$
$$
 r\ell=F[r(p+q)Y+K^2],\qquad F[T(p+q)+Y-H]=4r(H+q)+X.
$$
When $L\ne0$ we have $X=0$, hence $T\ell=4r(H+q)Y$ by the quadratic. Thus $Y>0$, and $4r(1-F)>F^2$, so $0<F<1$. On this branch
$$
 C/[d(h+d)]=1+r(4/F-1)>1 .
$$
More precisely $r\ge1-F$ and $r>F^2/[4(1-F)]$. For $F<2/3$ the first inequality gives a ratio greater than $8/3$ since $(1-F)(4/F-1)$ is strictly decreasing on $(0,1)$. For $F\ge2/3$ use the strict second bound and the increasing function $F(4-F)/[4(1-F)]$. Both comparisons agree at $F=2/3$.

When $L=0$, $wa=1$, $H=p$, $K=-r(p+q)a$, and $\ell=F(p+q)(x-w^2)$. Thus $Y-aK=x-w^2>0$. Subtract $(aK)(aK-H)-TK^2/r=q aK-3K^2$ from the quadratic to get $(Y-aK)(Y+aK-H)=-q aK+3K^2>0$ since $aK<0$. Hence $Y>H-aK>0$. Expanding gives $c=U^2+Y+pF+q(1+F)+3r(p+q)>0$. This proves nonexistence including the exceptional case, independently of whether the horizon signs permit it.

At $n=0$ the scaling $k=j_2/2$, $t=D/(4d)$ would require division by zero when 2 is replaced by the rod integer. The admissible balanced black ring from (64) has $h=3/7$, $d=9/7$, and $C=0$.

There is a shorter exceptional-case proof suitable for formalization. At $L=0$, $I=1$, $W=w$, and $wK=-r(p+q)$. Thus
$$ c=p+(x-w^2)+2q+2r(p+q)>0 $$
using the left axis sign above. No division by $L$ or $K$ is needed.
