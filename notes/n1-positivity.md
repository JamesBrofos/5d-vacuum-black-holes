# An exact balance certificate at $n=1$

Let $d=\lambda_D$ and $h=\lambda_H$. On the unbalanced moduli space, $D=2hd r_D^->0$. Use the following real coordinates, with the mass normalization of the [residue formulas](residues.md),
\[
 t=D/d,\quad x=1/t,\quad q=d/t,\quad r=2r_R^-,
 \quad w=\omega_1,\quad a=w-f^D_0,\quad b=\omega_2-f^D_0 .
\]
Thus $x,q,r>0$. The symbols below stand for explicit polynomials:
\[
\begin{aligned}
 L&=1-wa,& p&=1-w^2,& f&=w-a,\\
 F&=1+r(a^2-1),& P&=1+ra^2=F+r,\\
 I&=1-rL,& W&=w-rLa,& K&=r(f-qa),& A&=W-K,\\
 H&=p-rL^2,& Y&=H+Kb .
\end{aligned}
\]
Here $f=f^D_0$. The notation $A$ on this page denotes the normalized first spin. We write $A_R=2d(h+d)r_R^-$ for the right axis numerator.

## From the physical equations to polynomials

Put $R=1+j_2(\omega_1-\omega_2)$, $U=1-R/t$, $S=j_1+j_2$, and $k=j_2/t$. The two equations (27) give $f^D_1=-d R/t$ and $S/t=w-Ua$. Equation (25) gives $h/t=p-UL$. The first equation of (26) gives
\[
 k L=U[w-(1+q)a].
\]
Indeed $1-j_2 b=R-j_2 a$. Inserting (27) into the right axis numerator gives
\[
 r(h/t+q)=U(R/t+q)-wk.
\]
Multiply this last equation by $L$ and substitute $kL$. Its right-hand side becomes $U(p-UL+q)=U(h/t+q)$. Since $h/t+q>0$, it follows that $U=rL$. To recover $k$, take $k=Lk+a(wk)$ and use the two displayed equations. They give
\[
 k=U(w-Ua)-ar(h/t+q)=r[L(w-Ua)-a(h/t)-aq]=r(f-qa).
\]
In particular $I=R/t$, $W=S/t$, $K=j_2/t$, $A=j_1/t$, $H=h/t>0$, and $f^D_1=-dI$ hold on every fiber, including $L=0$.

Three polynomial equations remain. They are the definition of $R$, the sum of (26), and (28) divided by $t^2$:
\[
\begin{aligned}
 J&=I-x-K(a-b)=0,\\
 E&=(x-wW)b-W+qa+ax=0,\\
 N&=(x-wA)(x-A(a-b))-xW f+(2q-wK)I-q=0 .
\end{aligned}
\]
The signed left residue gives the strictly positive polynomial
\[
 \ell=-2h(h+d)r_L^+/t^2
     =H(x-wA)+xK f+qI(x-wW)>0.
\]
The square completion following (37) in the [exploration note](exploration-n1.md) gives
\[
 c=\frac{C}{dt}=(rL)^2+H+x-wA+q(1+I).
\]
In particular $p=H+rL^2>0$ and $pF=H+r f^2>0$, so $F>0$.

## The multiplier on $L\ne0$

Define $Z=Fx-w^2F^2+r^2 f^2-q(r-F)$. Exact expansion gives
\[
 LZ=N-WE-[wW-(x-wA)]J .
\]
Consequently $Z=0$ whenever $L\ne0$. This is the only cancellation of a factor whose sign was undetermined. Combined with $J=E=0$, the left axis numerator and (37) then take the following forms:
\[
\begin{aligned}
 F c&=(H+q)[F+r(1-F)],\\
 FY&=q[r(1-F)-F^2]-rP f^2,\\
 P\ell&=r(H+q)Y .
\end{aligned}
\]
For the last equation, first use $J=0$ to get
$\ell=F\big((p+q)Y+K^2/r\big)$. The two angular relations $J=E=0$ give $Y(Y-H)=P K^2/r$. Finally the equation for $FY$ gives $F[P(p+q)+Y-H]=r(H+q)$, which proves the displayed left residue formula. These identities are checked by polynomial division in the [exact calculation](https://github.com/JamesBrofos/5d-vacuum-black-holes/blob/research-record/scripts/n1_positivity.py).

The three identities give a positive multiplier for $c$:
\[
 \boxed{qFr\,c
 =qr(H+q)F(1+F)+FP\ell+r^2(H+q)P f^2.}
\]
The first two terms are strictly positive. The last term is nonnegative and the multiplier is strictly positive. Thus $C=dt c>0$ on this part of the moduli space. The same identities give $Y>0$, then $r(1-F)>F^2$, hence $a^2<1$.

## The fiber $L=0$

The preceding normalization still gives $H=p>0$ and $wa=1$. Here $K=-r(p+q)a$, so $aK<0$. Direct expansion gives
\[
 \ell=F[(p+q)x-w^2(H+q)]=F(p+q)(x-w^2).
\]
Therefore $x-w^2>0$. The equation $J=0$ identifies $x-w^2=Y-aK$. Substitution of $K=-r(p+q)a$ and $P=1+ra^2$ also gives
\[
 (aK)(aK-H)-P K^2/r=q aK.
\]
Subtract this equation from $Y(Y-H)=P K^2/r$. The result is
\[
 (Y-aK)(Y+aK-H)=-q aK>0 .
\]
Its first factor is strictly positive, hence $Y>H-aK>0$. Using $J=0$ in (37) gives $c=(rL)^2+Y+pF+q(1+F)>0$. This covers the second fiber without cancelling $L$.

## Black ring control

At the balanced $n=0$ point following (64) one has $d=9/7$, $h=3/7$, $D=9/49$, $r_R^-=2/3$, $w=a=1/2$, $b=0$. Thus $t=1/7$, $r=4/3$, $L=3/4$, and $F=0$. The physical value of $h/t$ is $3$, whereas $1-w^2-rL^2=0$. The $n=1$ reconstruction derived from (26)–(27) fails at this ring, and the proposed positive multiplier vanishes there. Equation (37) gives $C=0$.
