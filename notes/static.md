# Vanishing angular momenta in the static case

Suppose (26) and (27) hold, \(\lambda_D>0\), and \(j_1=j_2=0\). Section 3.1 of Lucietti and Tomlinson derives a one-parameter family from these hypotheses. The algebra below applies to all real \(n\) through (44). The integer condition enters when selecting the branch using the upper residue of the finite axis rod.

## From zero angular momenta to the static family

Equation (25) gives \(\lambda_H=1\). Equations (27) and (28) reduce to (38) and (39),

\[
 f^D_0D=-n\lambda_D(\omega_1-n f^D_0),\qquad
 f^D_1D=-n\lambda_D^2,\qquad
 D=1+2n^2\lambda_D+n(n^2-1)f^D_1 .
\]

If \(D=0\), the second equation gives \(n=0\) because \(\lambda_D>0\). Then the third gives \(D=1\). Thus \(D\ne0\) follows already from the cleared equations. Multiplying the first equation by \(\lambda_D\) and the second by \(\omega_1-n f^D_0\) gives identical right-hand sides. Canceling \(D\) yields

\[
 f^D_1(\omega_1-n f^D_0)=\lambda_D f^D_0 .
\]

Substituting into the two equations (26) gives \((1+\lambda_D)\omega_1=0\) and \(\omega_2=(2+\lambda_D)f^D_0\). Hence \(\omega_1=0\). The displayed relation and the first equation of (38) now give

\[
 (\lambda_D+n f^D_1)f^D_0=0,\qquad (D-n^2\lambda_D)f^D_0=0.
\]

Subtracting \(n^2-1\) times the first equality from the second and using (39) yields \((1+\lambda_D)f^D_0=0\). Thus \(f^D_0=\omega_2=0\). All three vanishings follow from the moduli equations and rod length positivity.

Define \(t=D/\lambda_D-n^2\) as in (40). Then \(t+n^2=D/\lambda_D\ne0\) and \(f^D_1(t+n^2)=-n\lambda_D\). Multiply (39) by \(t+n^2\), substitute this last identity and \(D=\lambda_D(t+n^2)\), and collect powers of \(t\). This gives

\[
 \lambda_D(t^2-n^2)=t+n^2.
\]

Its right-hand side is nonzero. Division in this identity and in the equation for \(f^D_1\) gives (42) and (43),

\[
 \lambda_D=\frac{t+n^2}{t^2-n^2},\qquad f^D_1=\frac{-n}{t^2-n^2}.
\]

Together these formulas determine all seven parameters of (24). Conversely `staticSolution_spec` verifies (26), (27) and the balance formula (47) for this family whenever \(t^2\ne n^2\).

## The admissible branch and balance

For a nonzero integer \(n\), \(|n|\ge1\). The paper's upper residue (46), \(r_D^+=-(1+t)/2\), must be negative by (19). Thus \(t>-1\), so \(t+n^2>0\). As \(\lambda_D>0\), equation (42) gives \(t^2>n^2\). The inequality \(t>-1\ge-|n|\) rules out \(t<-|n|\). It follows that \(t>|n|\), Branch 1 of (45). For \(n=0\), equation (42) directly gives \(t=1/\lambda_D>0\).

On \(t>|n|\) equation (47) gives

\[
 C=\frac{t(1+t)\bigl(t^2+n^2(1+t)\bigr)}{(t^2-n^2)^2}>0 .
\]

Indeed \(t>0\), \(t^2>0\), \(n^2(1+t)\ge0\), and the denominator is a nonzero square. The positivity on the stated branch is independent of the residue calculation. Passing from residue inequalities on arbitrary parameters to that branch uses (46).

## An admissible point with nonzero n

At $n=1$, $t=2$, equations (42)–(44) give $\lambda_D=\lambda_H=1$ and
$f^D_1=-1/3$. Both spins, both angular velocities, and $f^D_0$ vanish.
Equation (28) gives $D=3$. The two sides of each equation in (26) and
of the first equation in (27) are zero. The last equation has
$f^D_1D=-1=-n\lambda_D^2$. Substitution in the [six residue formulas](residues.md)
gives, in order along the rods,

$$
(r_L^+,r_H^-,r_H^+,r_D^-,r_D^+,r_R^-)
=(-1/3,-1/2,1/2,3/2,-3/2,1/3).
$$

Thus both lengths and every sign in (19)–(20) satisfy the hypotheses of
`Admissible`. The corner sum gives $C=-2(1)(1+1)(-3/2+1/3)=14/3$.
This point witnesses that the admissible set at $n=1$ is inhabited.

## The black ring at \(n=0\)

For zero angular momenta the family reduces to \(f^D_1=0\), \(\lambda_D=1/t\), and \(C=(1+t)/t=1+\lambda_D>0\). The spinning ring following (64) tests where this proof stops. Taking \(v^2=4/7\), positive \(v\), and \(t=2v^2-1=1/7\) in the singly spinning family gives

\[
 (\lambda_D,f^D_0,f^D_1,j_1,j_2,\omega_1,\omega_2)
 = (9/7,0,0,8/7,0,1/2,0).
\]

Exact substitution into (25)–(28) and (37) gives \(\lambda_H=3/7\), \(D=9/49\), all four moduli equations, and \(C=0\). Its nonzero \(j_1\) prevents the first reduction to (38).
