# Three axial rows at winding one

**Exact algebra, independently reviewed.** At winding one both spins are unrestricted. Positive lengths, the five-rod matrix conditions and the strict endpoint signs exclude simultaneous balance of the two finite-axis corners. The separate single-corner surfaces approach one another at extremality. The proof below concerns positive lengths.

Use the same normalization \(y=2k\) as in (106), (119), (143)–(147) of the 2020 paper, and endpoint signs as in 2021 (19), (20). Write \(p=-2r_D^+,r=2r_E^-,q=-2r_E^+,u=2r_R^-,d=\lambda_D,e=\lambda_E,h=\lambda_H,S=d+e,Y=h+d,Z=h+S,t=f_1^E,z=t/e\). Assume joint balance, so \(p=r,q=u\). The two corner products and the left time skew give \(r^2=P(d)>P(S)=u^2>1\). In particular \(r>u>1\). Write \(k_*=(u-1)/r\). The [time and E minor](five-rod-one-gram.md) gives \(k_*>Y/Z\).

## The three-by-three spatial residue sum

Represent the axes D, E and R as three real rows in the E adapted matrix. Here “axis” refers to the last row in its own adapted frame, transported through the neighboring transition when necessary. In the order D, E, R, and with the E time coordinate omitted, these rows are
\[
  (-1/(y-Y),1),\qquad (0,1),\qquad(-1/(y-Z), t/(y-Z)).
\]
This follows directly from the D upper inverse and E lower block, and from the R lower inverse and E upper block. Denote their symmetric matrix of pairings by \(K(y)\). Off the endpoints its rows are dependent with left kernel vector
\[
 v(y)=(y-Y,\ Y+t-y,\ Z-y)^T .
\]
Equivalently the D row in the outer Gram frame equals \([(y-Z)R+(y-Y-t)E]/(y-Y)\).

At \(0,h\), the residue matrices \(C_0,C_h\) are respectively negative and positive semidefinite of rank at most one. Indeed the three-row frame is regular there and the upper-index rod at each pole has a signed lower residue, as in the [outer Gram proof](five-rod-outer-gram.md). Also \(C_0v(0)=C_hv(h)=0\). At \(Y\) the two adjacent physical rows D,E have residue matrix \(\operatorname{diag}(-p,r)\), and at \(Z\) the adjacent rows E,R have residue matrix \(\operatorname{diag}(-q,u)\). For clarity, the mixed entry at \(Y\) has at most a simple pole. In the E frame its numerator before dividing by \(y-Y\) has zero pole coefficient in the auxiliary spatial row, since the lower E residue points along the E axis. Equivalently in the outer Gram frame the numerator row \((y-Z,y-Y-t)\) annihilates the residue column \((-z,1)^T\) at \(Y\). The determinant of the D,E pair is
\[
 -\frac{y^2+(1-h)y+j_2 f_0^L}{(y-Y)^2y(y-h)} .
\]
Indeed changing from the R,E pair to D,E multiplies the determinant by \((y-Z)^2/(y-Y)^2\). The exterior pair determinant follows by taking the determinant of the two spatial transfer rows and the horizon block in the corner product calculation. Its double-pole coefficient at \(Y\) is \(-P(d)=-pr\), forcing the square of the real mixed residue to vanish. The same reasoning gives the diagonal pair at \(Z\), already established by the outer Gram proof. Using the kernel relation to insert the nonadjacent row, the residues of the three-row matrix there are
\[
 C_Y=-p(1,0,0)^{\otimes2}+r(0,1,-z)^{\otimes2},\qquad
 C_Z=-q(1-z,1,0)^{\otimes2}+u(0,0,1)^{\otimes2}.
\]
Here \(v^{\otimes2}=vv^T\). At infinity the spatial rows have zero constant pairing. Their \(1/y\) coefficient is \((1,0,1)^{\otimes2}-(1,1,0)^{\otimes2}\), by the right-frame expansion and \(D\to R+E\) in the row relation. Consequently \(A=C_0+C_h\) equals
\[
 \begin{pmatrix}
 r+u(1-z)^2 &u(1-z)-1 &1\\
 u(1-z)-1 &u-1-r &rz\\
 1&rz&1-u-rz^2
 \end{pmatrix}.
\]
It has rank at most two and every principal two-by-two determinant is nonpositive.

## Incompatible endpoint inequalities

Set \(B=1-z^2\) and \(T=z(2-z)\). Since \(v(0)^TAv(h)=0\) and \(v(h)^TAv(h)\le0\), direct multiplication gives
\[
 dY rT+(e^2-SZ u)B=0,\qquad
 d^2rT+(e^2-S^2u)B\le0 .
\]
Subtract \(d/Y\) times the first expression from the second. This gives \((he/Y)(e-Su)B\le0\). Since \(u>1\), it follows that \(B\ge0\). At \(z=\pm1\) the first equation requires \(T=0\), which fails. Hence \(B>0\).

The E,R principal minor is \(-r(u-1)(k_*+z^2-1)\le0\). Thus \(k_*+z^2-1\ge0\). Expanding the vanishing determinant after substituting \(u=1+k_*r\) gives
\[
 k_* r^3(B-k_*T)=r(k_*r+1) B(k_*+z^2-1) .
\]
Every factor on the right is nonnegative, so \(T/B\le1/k_*\). Now put \(\theta=d/S,\ \mu=Y/Z\). Positive lengths give \(0<\theta<\mu<1\) and \(e^2/(SZ)=(1-\theta)(1-\mu)<1\). The first contraction reads
\[
 u=(1-\theta)(1-\mu)+\theta\mu r\,T/B.
\]
But \(\theta<\mu<k_*\) by the time and E minor. The right side is strictly less than \(1+k_*r=u\). This contradiction excludes joint balance.

At the rational winding-one rotating witness all hypotheses hold and both corner gaps are positive. At winding one there are also separate exactly balanced surfaces with the other corner unbalanced. At winding zero with E omitted the D,E,R array loses a distinct endpoint, and the surviving four-rod ring balances. The \(1/y\) coefficient for a different winding is \((n,n-1,1)^{\otimes2}-(1,1,0)^{\otimes2}\), so the displayed determinant is specific to one. [Witness and control](five-rod-singly-spinning.md) · [Separate balance surfaces](five-rod-extremal-surfaces.md) · [Exact calculation](https://github.com/JamesBrofos/5d-vacuum-black-holes/blob/research-record/scripts/five_rod_one_axes.py)
