# Polynomial certificate for the n = 1 balance condition

Use the six real normalized coordinates and the three polynomial residuals $J,E,N$ of the [positivity derivation](n1-positivity.md). Write $Y=H+bK$. Use the polynomial representatives $c=(rL)^2+H+x-wA+q(1+I)$ and $\ell=H(x-wA)+xKf+qI(x-wW)$ throughout the coefficient calculation. On solutions they equal $C/(dt)$ and $-2h(h+d)r_L^+/t^2$, respectively. The right-hand side of the sign certificate is

$$
S=q r(H+q)F(1+F)+F P\ell+r^2(H+q)P f^2 .
$$

Here $d=\lambda_D$, $h=\lambda_H$, $q=d/t$, and $F>0$ follows from $(1-w^2)F=H+rf^2$ and $1-w^2=H+rL^2$. Thus $S>0$ throughout the admissible set. To exhibit the equality multipliers **before** imposing any of the three residuals, put

$$
g_N=-rH-FY,\qquad g_E=LF^2K-Wg_N,\qquad
G=L(qFrc-S)-g_N N-g_E E.
$$

As a polynomial in $x$, $J=x_0-x$ where $x_0=I-K(a-b)$. Define $g_J$ as the polynomial quotient of $G$ by $J$ in $x$. The leading coefficient of $J$ is $-1$, so taking this quotient needs no division by any parameter. Direct coefficient arithmetic gives zero remainder, hence the identity

$$
\boxed{L^2 qFr\,c=L^2 S+ L g_N N+L g_E E+L g_J J.}
$$

The [exact calculation](https://github.com/JamesBrofos/5d-vacuum-black-holes/blob/research-record/scripts/n1_multiplier.py) constructs the three cofactors and checks this identity with all six coordinates free. The [upper horizon residue](n1-horizon-sign.md) excludes $L=0$ on the full admissible set. Thus $L^2 qFr>0$ there. All inequalities used for $S$ come from the signed residues, the positive lengths, and squares. The [reconstruction](n1-parametrization.md) proves that the residuals vanish on the original four equations and specifies their inverse. The multiplier on the original $C$ is $L^2Fr/t^2$. Writing the identity back in the original parameters introduces only powers of $d$, $D$ and $h+d$ in denominators; they are strictly positive and can be cleared. At the balanced $n=0$ ring the attempted $n=1$ normalization gives $F=0$ and fails the strict-multiplier test.

For a certificate using only the positive generators $H,q,r,\ell$ and squares, set
$p=H+rL^2=1-w^2$ and $v=H+rf^2=pF$. Multiply the boxed equality by $p^2$.
The left side becomes $L^2 q r p v\,c$. Its positive part is
$$
L^2\big[q r(H+q)v(p+v)+p v P\ell+p^2 r^2(H+q)P f^2\big],
\qquad P=1+ra^2 .
$$
Each coefficient of $J,E,N$ is multiplied by $p^2$. These substitutions are identities of polynomials even away from their common zero set. The multiplier on $C$ is now $L^2rpv/t^2>0$. The exact script checks this version as well.
