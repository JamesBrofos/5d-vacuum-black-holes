# Positivity and reconstruction for nonzero rod integers

The [calculation for L(2,1)](https://github.com/JamesBrofos/5d-vacuum-black-holes/blob/research-record/notes/lens-two.md) retains its form for every nonzero integer $n$. Set $s=n^2$, $t=D/(s d)$, $k=j_2/n$, $f=n f_0^D$, $b=n(\omega_2-f_0^D)$, and $n f_1^D=-dI$. Use the definitions of $w,a,r,d,h,x,q,L,p,U,I,W,K,A,H,F,Y,\ell$ in that calculation with these rescalings. In particular $r=2r_R^-$ and $T=F+s r$. The first equation in (26) and both parts of (27) in these coordinates have exactly the same form as for $n=2$, since (27) gives $f=x[(j_1+k)-(1+k(a-b))a]$. The proof of the coordinate identities including $K=xk$, $W=x(j_1+k)$, $H=xh$ uses these equations and the right axis residue. The left residue and the two conclusions $p,F>0$ are unchanged.

In the residuals $J,E,N$ replace 4, 3 and 8 by $s,s-1,2s$, respectively. The second angular equation multiplied by $n$ now has left side $s k$. Equations (28) and (37) give
$$
 X=Fx-w^2F^2+s r^2 f^2+q[F-r-(s-1)r(1-F)],\qquad
 c=C/(dt)=U^2+H+x-wA+q(1+I)+(s-1)r(p+q).
$$
The identities for $LX$, $rY(Y-H)-TK^2$ and $r\ell$ in the $n=2$ derivation hold verbatim with these polynomials. The remaining three identities become
$$
 Fc=(H+q)[F+r(s-F)]+X,\quad FY=s r q-T(Fq+r f^2)+X,\quad
 F[T(p+q)+Y-H]=s r(H+q)+X .
$$
The [symbolic check](https://github.com/JamesBrofos/5d-vacuum-black-holes/blob/research-record/scripts/lens_two_certificate.py) substitutes the original equations with $n$ an indeterminate and compares coefficients. It checks the equations in both directions, up to explicitly known multiples of $J,N,E$.

On $L\ne0$, $X=0$ and $T\ell=s r(H+q)Y$. Thus $Y>0$, $s r(1-F)>F^2$, and $0<F<1$. This supplies a multiplier certificate for the sign of $C$, explicitly
$$
 q Fr c=q r(H+q)[F+(s-1)r+F^2/s]+ FT\ell/s^2
             +r^2(H+q)T f^2/s .
$$
Here use the identity for $FY$ to substitute for $r(1-F)$ and then use $T\ell=s r(H+q)Y$. Every term is nonnegative and the first is positive. Equivalently the exact ratio is $1+r(s/F-1)$. For $m=|n|$, it exceeds $m(m+2)/(m+1)$ throughout this chart. Indeed $r\ge1-F$ and $r>F^2/[s(1-F)]$. In the first comparison use $F<m/(m+1)$, where $(1-F)(s/F-1)$ strictly decreases. In the second use $F\ge m/(m+1)$, where $F(s-F)/[s(1-F)]$ strictly increases (the derivative numerator is $(1-F)^2+s-1$). Both bounds agree at $m/(m+1)$. On the static $t_{\rm static}\downarrow m$ branch the limiting ratio is exactly $m(m+2)/(m+1)$.

For $L=0$, $wa=1$, $H=p$, $wK=-r(p+q)$ and $x>w^2$ from $\ell=F(p+q)(x-w^2)>0$. Consequently $c=p+(x-w^2)+2q+(s-2)r(p+q)>0$ for $|n|\ge2$. The [three-residue proof](statement.md#positivity-from-three-axis-residues) treats the exceptional fiber uniformly for $s\ge1$ using the quadratic in $Y$. This proves positivity for every nonzero integer, including every exceptional fiber, and hence excludes (37) being zero. The change of variables requires $n\ne0$ in two divisions. At $n=0$ the balanced ring has $D=9/49$, $d=9/7$, $h=3/7$, and $C=0$. The proposed function $m(m+2)/(m+1)$ vanishes there and the strict inequality fails.

## Reconstructing the full admissible set

For $L\ne0$ take $(w,a,r)$ with $r>0$, $H>0$, and $s r>TF$. Then $pF=H+r f^2$ implies $F>0$. Solve $X=0$ for $x$ as an affine function of $q$. Both $K$ and $Y=x-wW+aK$ are affine in $q$. Select the real roots of the polynomial $rY(Y-H)-TK^2$ for which $x,q,Y>0$. Its degree is at most two. It cannot vanish identically because $Y$ has slope $(s r-TF)/F>0$ and the polynomial is strictly negative where $Y=H/2$. Set $b=TK/(rY)$. For $L=0$ take $w,r,q$ with $0<w^2<1$, $r,q>0$, put $a=1/w$, and take both roots of the same quadratic in $Y$. Here $K=-r(p+q)a\ne0$, so both roots are nonzero. Set $b=TK/(rY)$ and $x=Y+wW-aK$, requiring $x>0$.

On either chart set
$$
 d=q/x,\quad f_0^D=f/n,\quad f_1^D=-dI/n,\quad j_1=A/x,\quad
 j_2=nK/x,\quad \omega_1=w,\quad \omega_2=(b+f)/n.
$$
Retain a root exactly when all six endpoint signs (19)–(20), evaluated by the original residue formulas, hold. The quadratic gives $Y=H+bK$, hence $J=0$. The identity $r(E+aJ)=rbY-TK$ gives $E=0$. Since $LX=0$ on each chart, the polynomial identity for $LX$ gives $N=0$. The checked inverse substitutions then give all of (25)–(28), with $D=s d/x$, $h=H/x$ and right residue $r/2$. Conversely every original admissible point recovers the stated coordinates and satisfies the stated tests. This gives a parametrization independently of any subsequent exclusion of the exceptional chart.


## Polynomial cofactors on the generic chart

Multiply the displayed certificate by $s^2$, and denote its left side minus its positive right side by $B$. Set $V=s^2qr-sr(H+q)-FY$. Before imposing the equations, exact coefficient arithmetic gives
$$
 r B=r V X+F^2[rY(Y-H)-TK^2].
$$
Consequently
$$
 r L^2 B=r L V[N-WE+(x-2wW+wK)J]
           + F^2 L^2[rKE+r(aK-Y)J].
$$
This gives explicit polynomial cofactors for the three equations. The multiplier on $c$ is strictly positive where $L\ne0$. The exceptional argument supplies its own sign proof where this multiplier vanishes.

## Sharp constants on the endpoint-admissible set

The [exceptional-fiber calculation](https://github.com/JamesBrofos/5d-vacuum-black-holes/blob/research-record/notes/exceptions-nonzero.md) excludes this fiber at $|n|=2$ and proves $C>2d(h+d)$ on it for every nonzero rod integer. For $|n|\ge3$ a rational family approaches the ratio 2 on this fiber. Together with the generic lower bound, the static limit and the $|n|=1$ horizon-sign exclusion (and reflection), this gives the sharp constants $3/2$ at $|n|=1$, $8/3$ at $|n|=2$ and $2$ at $|n|\ge3$. These infima concern the approved algebraic admissibility predicate. Geometric spacetimes also satisfy the matrix symmetry (16).
