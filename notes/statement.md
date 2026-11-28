# Algebraic nonexistence theorem

## Positivity from three axis residues

**Theorem.** Fix a nonzero integer $n$. Suppose the seven real parameters satisfy (26) and (27), with $\lambda_H=1-\omega_1j_1-\omega_2j_2>0$ and $\lambda_D>0$. If the three axis residues in (19) satisfy
$$
r_L^+<0,\qquad r_D^->0,\qquad r_R^->0,
$$
then the balance polynomial $C$ in (37) is strictly positive. Consequently no such point satisfies $C=0$. The two angular momenta are unrestricted. For the spacetime corollary, only these three residue signs enter as inputs. The identity $C=-2\lambda_D(\lambda_H+\lambda_D)(r_D^++r_R^-)$ from (36)–(37) still identifies the polynomial whose vanishing smoothness requires. It also gives $r_D^+<-r_R^-<0$ as a consequence. The sharp constants previously computed for all six signs concern that original domain. [Lean statement and corollary](../lean/VacuumBlackHoles/Nonexistence.lean)

To see where each sign enters, use the [normalized coordinates](all-rods.md). The finite-axis residue gives $D=2\lambda_H\lambda_D r_D^->0$, the right-axis residue gives $r=2r_R^->0$, and the left-axis residue gives the positive scaled numerator $\ell=-2x^2\lambda_H(\lambda_H+\lambda_D)r_L^+$. These inequalities and the two positive lengths give all the positivity hypotheses of the normalized equations. Write $s=n^2\ge1$. On $L\ne0$, the certificate gives $0<F<1$ and $Fc=(H+q)[F+r(s-F)]>0$, where $c$ is a positive multiple of $C$.

On $L=0$, put $p=1-w^2=H>0$ and $Z=aK$, with $w,a,K,Y,T$ as in the same coordinates. Here $wa=1$ and $K=-r(p+q)a$, so $Z<0$. The left residue gives $Y-Z=x-w^2>0$ since $\ell=F(p+q)(x-w^2)$ and $F>0$. Subtract $Z(Z-H)$ from the quadratic $Y(Y-H)=TK^2/r$. Using $T=1+ra^2+(s-1)r$ gives
$$
(Y-Z)(Y+Z-H)=(s-1)K^2-qZ>0.
$$
Thus $Y>H-Z>0$. Expanding the normalized balance at $L=0$ gives $c=Y+pF+q(1+F)+(s-1)r(p+q)>0$. This argument covers $s=1$, including both $n=1$ and $n=-1$, without appealing to the horizon signs. The balanced ring described below has the three stated residues $(-1/8,1/6,2/3)$ and $C=0$, so the restriction $n\ne0$ is essential.

The larger domain has explicit points. For $n=1$ take
$$
(\lambda_D,f_0^D,f_1^D,j_1,j_2,\omega_1,\omega_2)
=(7/4,-3/2,-7/4,5/16,-1/16,1/2,-15/2).
$$
Direct rational substitution gives zero for all four moduli residuals, $\lambda_H=3/8$ and $(r_L^+,r_D^-,r_R^-)=(-497/408,2/3,1/136)$. Its upper horizon residue is $r_H^+=-551/7$, while its balance is $C=1057/128>0$.

## Original six-sign formulation and geometric scope

Fix an integer $n$ and let $p=(\lambda_D,f^D_0,f^D_1,j_1,j_2,\omega_1,\omega_2)$ range over seven real numbers. Use (25) to set $\lambda_H=1-\omega_1j_1-\omega_2j_2$. The two equations in (26) and the two equations obtained by multiplying (27) by $D$ are written in `lean/VacuumBlackHoles/System.lean`. Let `Admissible n p` mean that all four equations hold, both rod lengths are strictly positive, and the six finite-endpoint residues obey (19) and (20),

$$
r_L^+<0,\quad r_H^-<0,\quad r_H^+>0,\quad
r_D^->0,\quad r_D^+<0,\quad r_R^->0.
$$

The positive horizon rod length restricts the geometric claim to nondegenerate horizons, as assumed in §2 of the general-solution paper. There is one endpoint condition at each semi-infinite axis rod and two at each finite rod. In the horizon basis used in (4), the component with label 00 is the one belonging to the horizon generator. Positive mass fixes the overall length unit. Rescaling either horizon residue by the same positive mass unit preserves its strict inequality.

The approved Lean proposition `NoRegularBlackLens` says that for **every integer** $n\ne0$ there is **no** such $p$ satisfying $C(n,p)=0$, with $C$ given by (37). The stronger proposition `PositiveBalance` says $C(n,p)>0$ for every admissible $p$ at every integer $n\ne0$. It implies the nonexistence statement.

For the geometric corollary we retain the global assumptions of §2.1 of the 2020 paper, including a complete stationary Killing field, a globally hyperbolic domain of outer communication, and an asymptotically flat spacelike hypersurface meeting the horizon in a compact cross-section.

The implication from a regular spacetime to these algebraic hypotheses uses the general solution on the rods from Lucietti and Tomlinson, arXiv:2008.12761, §3.3, and its specialization in arXiv:2012.00381, §2. The metric gives (16) and the signatures (17)–(18). For such a solution the $F_a$ are symmetric, so the partially transposed presentation used to derive (25)–(27) agrees with the original. Also, the diagonal of the adapted matrix is invariant under transposition even before imposing symmetry. Asymptotics and endpoint consistency imply (25)–(27). The signature conditions imply (19)–(20), and the lower-end residue at the finite axis rod gives $D=2\lambda_H\lambda_D r_D^->0$, validating the multiplication in (27). Smoothness and balance at the corner imply (36), hence (37). These implications suffice for nonexistence. The converse assertion in the conjecture at the end of §2.1 is unnecessary.

For a control with $n=0$, take the balanced ring in §3.2 after (64) with $v^2=4/7$ and $t=1/7$. Its parameters are $\lambda_D=9/7$, $j_1=8/7$, $\omega_1=1/2$, all other entries zero. Equations (26)–(28) and (37) give $\lambda_H=3/7$, $D=9/49$, $C=0$. The residues in the order displayed above, in units $8M/(3\pi)=1$, are $(-1/8,-3/8,1/2,1/6,-2/3,2/3)$. Thus this point satisfies every algebraic requirement including balance. An extension of the statement to all integers would exclude this known ring.

For a witness with nonzero $n$, the static point at $n=1$, $t=2$ satisfies all the admissibility hypotheses and has $C=14/3$. [Static witness](https://github.com/JamesBrofos/5d-vacuum-black-holes/blob/research-record/notes/static.md#an-admissible-point-with-nonzero-n)
