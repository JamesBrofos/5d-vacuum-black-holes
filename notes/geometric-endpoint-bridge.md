# Endpoint residues from the boundary metric

Use the mass units of the manuscript and put \(y=2z\), \(Z=2z_c\) at a finite endpoint. Write \(K(y)=K_{I,**}(y)\) for the adapted last diagonal entry and \(q(y)\) for the induced block determinant at Weyl coordinate \(z=y/2\). Approach \(Z\) from below at an upper endpoint and from above at a lower endpoint. The boundary solution gives \(q=-1/K\) on the incident open rod. The rod metric gives \(q<0\) on an axis and \(q>0\) on the horizon, and \(q\) tends to zero at the endpoint. These are geometric inputs. [Lucietti–Tomlinson 2020, Theorem 4 and equations (126)–(131)](../references/lucietti-tomlinson-2020/paper.pdf)

## A removable scalar pole is impossible

Let \(r=r_I^\pm\) denote the residue in the Weyl coordinate. The at-most-simple expansion with possibly zero coefficient reads
\[
 K(y)=\frac{2r}{y-Z}+G(y),\qquad y\ne Z ,
\]
locally at \(Z\), with \(G\) continuous at \(Z\). For the native numerator \(N\) and remaining denominator \(D\), the scalar is \(K(y)=N(y)/[(y-Z)D(y)]\) off the nodes. Distinct nodes give \(D(Z)\ne0\). The polynomials therefore give a differentiable function \(F=N/D\) at \(Z\), and the recorded endpoint formula is \(F(Z)=2r\). The difference quotient \(G(y)=(F(y)-F(Z))/(y-Z)\), continued by \(F'(Z)\) at \(Z\), yields exactly this expansion. Merely assuming continuity of \(F\) would not suffice for this step.

The strict sign gives \(q\ne0\), hence \(K\ne0\) and \(qK=-1\) along the rod. If \(r=0\), \(K\) tends to \(G(Z)\), so \(qK\) tends to zero. This contradicts \(qK=-1\). For \(r\ne0\), on the same punctured side,
\[
 \frac{q(y)}{(y-Z)/2}=-\frac{2}{2r+(y-Z)G(y)}
 \longrightarrow -\frac1r .
\]
After the continuous extension \(q(Z)=0\), the displayed quotient is exactly the difference quotient of the determinant with respect to Weyl \(z\), since \(z-z_c=(y-Z)/2\). The denominator on the right tends to \(2r\ne0\). The limit is therefore nonzero, and its sign agrees with the strict sign of the quotient on that side. This gives all four entries in the table. [Lucietti–Tomlinson 2021, equations (17)–(20)](../references/lucietti-tomlinson-2021/paper.pdf)

| Rod and endpoint | Sign of \(q\) | Sign of \(z-z_c\) | Sign of Weyl derivative | Sign of \(r\) |
| --- | --- | --- | --- | --- |
| Axis, upper | − | − | + | − |
| Axis, lower | − | + | − | + |
| Horizon, upper | + | − | − | + |
| Horizon, lower | + | + | + | − |

## Balance at an ordinary corner

Let \(I\) be the axis to the left and \(J\) the axis to the right. Write \(s_I,s_J\) for the two Weyl-coordinate one-sided slopes at their common endpoint. The calculation gives \(s_I=-1/r_I^+>0\) and \(s_J=-1/r_J^-<0\). With \(g=g(\tau,\tau)|_{z_c}\), the local corner regularity equations give
\[
 s_I^2=-4g c_I^2,\qquad s_J^2=-4g c_J^2.
\]
The two copies of \(g\) coincide because the first adapted field on each axis is the stationary Killing field. For primitive circles of period \(2\pi\), smoothness gives \(c_I=c_J=1\). Hence \(s_I^2=s_J^2\), and their opposite signs give \(s_I=-s_J\). The two nonzero residues satisfy \(r_I^++r_J^-=0\). This applies at each ordinary axis–axis corner, including a corner incident on a semi-infinite axis. The horizon ends use only the sign and slope calculation. [Lucietti–Tomlinson 2020, equations (21), (28)–(30), (286)–(287)](../references/lucietti-tomlinson-2020/paper.pdf)

At the balanced \(n=0\) black ring with \(j_1=8/7\), \(\omega_1=1/2\) and \(\lambda_D=9/7\), the nodes in \(y\) are \(0,3/7,12/7\). The exact diagonal numerators and the common denominator \(P(y)=y(y-3/7)(y-12/7)\) give an independent check. In the order \(L^+,H^-,H^+,D^-,D^+,R^-\), direct evaluation of \(\tfrac12\lim_{y\to Z}(y-Z)N(y)/P(y)\) gives \((-1/8,-3/8,1/2,1/6,-2/3,2/3)\). Differentiating \(-P/N\) at the same nodes and multiplying by two gives the Weyl slopes \((8,8/3,-2,-6,3/2,-3/2)\). Each slope times its residue is \(-1\). The last two residues sum to zero, as required at the ordinary corner. [Exact ring numerators](../lean/VacuumBlackHoles/RodData.lean) · [Native ring control](../lean/VacuumBlackHoles/GeneralRodWitness.lean)
