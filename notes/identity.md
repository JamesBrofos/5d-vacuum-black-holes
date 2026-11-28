# The balance identity on the main chart

Write \(h=\lambda_H=1-\omega_1j_1-\omega_2j_2\), \(d=\lambda_D\), and \(\rho=C/[d(h+d)]\). For the four-rod structure of Lucietti and Tomlinson (2021), define
\[
 w=\omega_1,\quad a=\omega_1-n f_0^D,\quad
 r=2r_R^-=
 \frac{(d+nf_1^D)(1-\omega_2j_2+d)+f_1^D\omega_1j_2}{d(h+d)},
 \qquad F=1+r(a^2-1).
\]
Here \(r\) is twice the residue of the adapted right-axis entry at the corner. The finite and right residues give the geometric interpretation \(\rho=-2r_D^+-r\), by (36)–(37). Thus the normalized balance measures the failure of the adjacent residues to cancel. On the main chart \(L=1-wa\ne0\), for nonzero integer \(n\) and the three axis signs, one has
\[
 \rho=1+r\left(\frac{n^2}{F}-1\right),\qquad 0<F<1.
\]
In particular the term \(n^2/F\) exceeds one, even for \(|n|=1\). The identity and the sign estimates are proved in [the Lean certificate](../lean/VacuumBlackHoles/LensCertificate.lean), using the [physical normalization](../lean/VacuumBlackHoles/LensNormalization.lean).

## Origin of the square

The finite axis vector is \((n,1)\). Its coefficient \(n\) enters (27) in both \(j_2+nj_1\) and \(R=n+j_2(\omega_1-n\omega_2)\). Set \(k=j_2/n\), \(b=n(\omega_2-f_0^D)\), \(s=n^2\). Then \(j_2+nj_1=n(j_1+k)\) and \(R=n[1+k(a-b)]\). Multiplication of the second angular equation (26) by \(n\) now gives
\[
 s k=-n f_0^D+(1-\omega_1j_1)b-n f_1^D a .
\]
The change of scale \(x=sd/D\) similarly cancels the two winding factors in the Ernst equations. This calculation explains both the square and its invariance under reversal of winding.

To see where the denominator \(F\) enters, set \(H=xh\), \(q=xd\), \(c=xC/d\), and \(f=w-a\). Elimination of the three normalized moduli residuals gives \(LX=0\), where
\[
 X=Fx-w^2F^2+s r^2 f^2+q[F-r-(s-1)r(1-F)].
\]
The balance polynomial then satisfies the exact identity
\[
 Fc=(H+q)[F+r(s-F)]+X.
\]
Since \(L\ne0\), \(X=0\). Positive lengths and \(r_D^->0\) give \(H,q>0\). Moreover \(H=1-w^2-rL^2\) and \((1-w^2)F=H+rf^2\), so \(F>0\). The signed left residue in the remaining angular relation gives \(F^2<sr(1-F)\), hence \(F<1\). Division by \(F(H+q)\) gives the claimed ratio. The [polynomial cofactors](all-rods.md) make the elimination explicit.

## The balanced ring

The chart reconstruction divides by \(n\), and the strict gap needs \(s>0\). On the balanced ring after (64), take \(d=9/7\), \(j_1=8/7\), \(\omega_1=1/2\), with all other potentials, spin and velocity zero. Equation (25) gives \(h=3/7\). The [independent rod-matrix calculation](../scripts/independent_reduction_check.py) gives \(r_D^+=-2/3\), \(r_R^-=2/3\). Thus \(r=4/3\), \(F=1+(4/3)(1/4-1)=0\), and \(\rho=-2r_D^+-r=0\). The formal substitution \(\rho=1-r\) would give \(-1/3\). It discards the indeterminate quotient \(0/F=0/0\) at this point. The balanced ring satisfies \(L=3/4\), illustrating why the nonzero-winding hypothesis is independent of the chart condition.
