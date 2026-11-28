# Interior time and angular jumps after two ordinary corners, at any rod count

**Independently reviewed hand proof.** Take signed native single-horizon data with positive lengths and at least two finite axes to the left. Orient the first finite rod as \(A=(1,a)\), using smoothness against the exterior \(L=(0,1)\), and select its integral complement \(L\). Write \(s=\lambda_A,\ z=f_1^A/s,\ \beta=f_0^L,\ \tau=f_0^A-\beta z\). The first ordinary nodes are \(0,s\). Suppose they both balance and both lattice corners are smooth. Write \(P,r\) for their respective positive doubled residue magnitudes. The native pressure law gives \(r>P>1\). The horizon may be of any index, the other ordinary corners need not balance, and there may be any number of further rods on either side.

One then has
\[
 \beta^2\ge 1+\frac{a^2}{P-1}-\frac1P,\qquad
 \tau^2\ge z^2+\frac{(1+az)^2}{P-1}-\frac1r,
\]
\[
 (f_0^A)^2+\frac{(af_0^A+\beta)^2}{P-1}
      \le \frac{\tau^2}{P}+\frac{\beta^2}{r} .
\]
In particular if \(A=(1,0)\), then \(z^2\ge1-(P-1)/r>0\), \(\tau^2>z^2\), and \(\beta\tau z<0\). Reversal gives the counterpart for the last two finite axes on the right. All these estimates are independent of the direction of the second rod. The previously known one-sided terminal estimate is one specialization. [Terminal time value](ring-terminal-time-value.md)

## The two-row angular bound

Use the mixed LT residues on the native rows \((t_L,L,A)\) and denote \(u=(1,0)^T,\ w=(-z,1)^T\). At zero the upper column is \(\sqrt P(\beta,u)^T\) with negative sign, and the lower column is \(\sqrt P(0,0,1)^T\) with positive sign. At \(s\) the upper column is \(\sqrt r(\tau,w)^T\) with negative sign, and the lower column vanishes on these three rows. Indeed \(L\) contracted with the first finite transfer column is \(-f_1^A\); carrying the upper \(A\) column to the exterior gives \((\tau,-z)\) on its time and axial rows. The row at infinity has coefficient one on the time diagonal, vanishing time/angular cross entries, and angular block \(m m^T-n n^T\) with \(m=(0,1)^T,n=(1,a)^T\). [Signs and infinity moment](general-index-form.md) · [Six-rod local time calculation](ring-split-interior-time.md)

Let \(w_x\in\mathbb R^2\) be the signed angular projections at an ordinary pole strictly to the right of the horizon. Its time entry on \(t_L\) vanishes. Take the residues at \(0,s\), subtract the infinity coefficient, and subtract every remote square \((0,w_x)(0,w_x)^T\). What remains is a sum of positive semidefinite matrices from the intervening ordinary upper columns and the lower horizon endpoint, minus one positive square at the upper horizon endpoint. Thus it has at most one negative eigenvalue. Its time diagonal is strictly negative, equal to \(-C=-(1+P\beta^2+r\tau^2)\). Its angular Schur complement is positive semidefinite by inertia. With
\[
 D=\begin{pmatrix}1&a\\a&P-1+a^2\end{pmatrix},\quad B=(u\mid w),\quad v=(\beta,\tau)^T,
\]
completing the time square gives
\[
 D-\sum_{x>Y}w_x w_x^T\succeq
 B\,[\operatorname{diag}(1/P,1/r)+vv^T]^{-1}B^T>0 .
\]
Indeed the inverse is \(\operatorname{diag}(P,r)-(P\beta,r\tau)(P\beta,r\tau)^T/C\). Here \(Y\) denotes the upper horizon endpoint. This formula also holds before assuming balance, with \(P\) in \(D\) the incoming lower magnitude and \(P,r\) in the inverse replaced by the respective outgoing upper magnitudes at \(0,s\).

Discarding the opposite squares and inverting gives \(vv^T\succeq Q\), where
\[
 Q=B^TD^{-1}B-\operatorname{diag}(1/P,1/r),\qquad
 (x,y)B^TD^{-1}B(x,y)^T=(x-zy)^2+[a(x-zy)-y]^2/(P-1).
\]
The two diagonal entries give the two lower bounds. Testing against \((\tau,-\beta)\), perpendicular to \(v\), gives the inequality for \(f_0^A\). For \(a=0\), \(Q_{11}=1-1/P>0\) and \(\det Q=[1-(P-1)/r-z^2]/P\). As \(vv^T\) has rank one, \(Q\) cannot be positive definite, proving the bound for \(z^2\). Also \(Q_{22}=z^2+1/(P-1)-1/r>0\). The determinant of \(vv^T-Q\) therefore gives
\[
  (\beta\tau+z)^2\le(\beta^2-Q_{11})(\tau^2-Q_{22})<\beta^2\tau^2.
\]
Here both factors are nonnegative and each is strictly below its corresponding positive uncorrected square. Hence \(2\beta\tau z+z^2<0\). In particular the sign of the second time reading is fixed by those of the exterior time and the first spatial jump, even in the diagonal six-rod chart with \(0<|z|<1\). Combining the two [exterior spin signs](ring-split-spin-sign.md) with the [finite inverse](ring-split-inverse-native.md) leaves at most four native candidates after common spin reversal, at every nonzero winding. This count includes two choices of the primary spin root and two signs of \(z\).

The [checker](https://github.com/JamesBrofos/5d-vacuum-black-holes/blob/research-record/scripts/ring_arbitrary_interior_time.py) reconstructs the complete off-balance Schur complement from native signed residues. The singly and doubly spinning balanced four-rod rings have only one ordinary node and are outside the two-corner hypotheses. [Signed Lean controls](../lean/VacuumBlackHoles/TwoSpinRingWitness.lean)
