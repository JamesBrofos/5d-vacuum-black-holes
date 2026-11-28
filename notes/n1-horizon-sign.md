# The upper horizon residue excludes the exceptional fiber at n = 1

Take $w=\omega_1$, $a=w-f_0^D$ and suppose $1-wa=0$. The [exceptional-fiber derivation](n1-exceptional.md), (1)–(5), uses the two rod lengths and the lower finite-axis, right-axis and left-axis residue signs to give $0<q<w^2<1$ and $0<2B<w^2-q$, where $q=(D/\lambda_D)w^2$ and $B=2(\lambda_H+\lambda_D)r_R^-$. Put
$$u=w^2,\qquad v=q/w^2,\qquad k=B/(w^2-q).$$
Thus $0<u,v<1$ and $0<k<1/2$. Define positive polynomials
$$
\begin{aligned}
P_0&=(1-k)^2(1+v-k),\\
P_m&=k^3+(1-2k)\{(2-v)(1-k)+v(1-v)\},\\
P_1&=(1-2k)(1-v)(1-k-k^2).
\end{aligned}
$$
For the last factor, $k+k^2<1/2+1/4<1$. Substitution of the reconstructed parameters (4) in the general upper horizon residue gives the identity
$$
-2 k^2u v(1-2k)(1-uv)\,r_H^+
=(1-u)^2P_0+u(1-u)P_m+u^2P_1 .
$$
The coefficient of $r_H^+$ is strictly negative, and each term on the right is positive. This forces $r_H^+<0$, contradicting (20). Consequently the generic condition $1-\omega_1(\omega_1-f_0^D)\ne0$ holds everywhere on the admissible $n=1$ set. In particular one may clear powers of this factor by its square in a positivity certificate.

At the balanced $n=0$ control, $w=a=1/2$ gives $1-wa=3/4$ and $r_H^+=1/2$. The exceptional reconstruction uses the $n=1$ equations throughout. [Exact polynomial identity](https://github.com/JamesBrofos/5d-vacuum-black-holes/blob/research-record/scripts/n1_horizon_sign.py)
