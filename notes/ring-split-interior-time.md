# The time value and the angular matrix at the inner ordinary corner

**Hand derivation awaiting independent review.** On the remaining smooth six-rod split ring let \(A=R,D=E=(b,1)\), and use the notation of the [seven-scalar time reconstruction](ring-split-time-reconstruction.md). Assume full balance unless expressly stated. Write \(\tau=(j_1+f_1^D J/l)/[(l+h)r]\) for the signed left exterior time amplitude at \(s\), divided by the positive upper pivot \(\sqrt r\) on \(A\). Put \(g=s/(Z-s),\ c=-\operatorname{Res}_Z(A,E),\ C_L=1+P\beta^2+r\tau^2\). The two left ordinary corners give the following necessary inequalities at every spin:
\[
  \tau^2\ge z^2+\frac1{P-1}-\frac1r>z^2,\qquad
  c^2<(P-1)(q-P-1).
\]
The second uses the nonzero singleton winding, which requires \(q>P+1\) and \(\beta^2<1\). Both statements control real potential-dependent amplitudes; neither concludes that the finite positive-length nonzero-projected-spin branch is empty.

## Eliminating the time column

Use the four native rows \((t_L,L,A,D)\) and the original mixed residue moments. Subtract the ordinary residues at zero and \(s\) from the infinity moment, reversing the sign so that the remaining ordinary upper squares are positive; then remove the known terminal square at \(Z\). Equivalently form the sum of the residues at \(0,s\), minus the infinity coefficient, minus the positive terminal square. Only the two horizon poles remain, as one positive and one negative square. The upper \(D\) pole has positive sign in this difference. The time diagonal is \(-C_L\); its Schur complement \(S\) is therefore positive semidefinite of rank at most one.

In the three angular coordinates put
\[
 u=(1,0,0),\ w=(-z,1,0),\ D_0=(0,1,b-z),\ e_3=(0,0,1),
 \quad m=(0,1,b),\ n=(1,0,1),
 \quad a=(1,c,1+g+(b+gz)c).
\]
With \(v^{\otimes2}=vv^T\), the explicit matrix is
\[
 S=P D_0^{\otimes2}+r e_3^{\otimes2}+n^{\otimes2}-m^{\otimes2}
   -P u^{\otimes2}-r w^{\otimes2}-a^{\otimes2}/q
   +(P\beta u+r\tau w)^{\otimes2}/C_L .
\]
The local and terminal columns follow from the [three-axis kernel](ring-split-six-kernel.md). The time/D cross term vanishes, while the effective D diagonal is \(D_+-H_+J^2/h^2=T C_L>0\) by the repeated-row time identity. Hence \(S\) has rank one and its \((D,D)\) entry gives
\[
   T C_L=P(b-z)^2+r+1-b^2-[1+g+(b+gz)c]^2/q .
\]

For the first two angular rows denote \(D=\mathrm{diag}(1,P-1)\), \(a_2=(1,c)^T\), \(v=(\beta,\tau)^T\), and \(B=\left(\begin{smallmatrix}1&-z\\0&1\end{smallmatrix}\right)\). Their positive semidefinite block states
\[
 D-a_2a_2^T/q\succeq B[\mathrm{diag}(1/P,1/r)+vv^T]^{-1}B^T>0.
\]
This is the displayed expression for \(S\) after applying the rank-one inverse formula. Inverting the positive matrices and conjugating yields
\[
 \mathrm{diag}(1/P,1/r)+vv^T\succeq
 \begin{pmatrix}1&-z\\-z&z^2+1/(P-1)\end{pmatrix}+
 \frac{(1,c/(P-1)-z)^{\otimes2}}{q-1-c^2/(P-1)} .
\]
The denominator is strictly positive. The two diagonal entries prove the opening inequalities, since \(r>P>1\) and \(\beta^2<1\). Dropping the last square also gives
\[
 (\beta\tau+z)^2\le (\beta^2-1+1/P)
              [\tau^2-z^2-1/(P-1)+1/r].
\]

## Interior shifted-time value

For \(t_L-\tau A\) the native squared pairing is regular at \(s\) and has value \(1/r^2\) there. To see this, use the \(A\) frame. The exterior time row is the physical local time row plus angular components, because all intervening axial transitions fix the physical time column. The determinant of the row change for \((t_L,A,D)\) is \(\pm1/(y-s)\) by smoothness of \((A,D)\); adding a multiple of \(A\) leaves this determinant unchanged. The shifted time kills the upper square at \(s\); its cross entry with the opposite-facing lower axis has no pole. The meromorphic determinant \(-1/(y-s)^2\) at the simple diagonal residues \(-r,+r\) proves the value. The shifted time moment at infinity has constant one and first coefficient \(1+\tau^2\), since \(A=R\). Its residue at zero is \(P(\tau^2-\beta^2)\) because the two rows are on opposite sides of that corner. Its distant upper weight is \(\tau^2 c^2/q\). Eliminating the positive upper-horizon pole between the infinity moment and the value at \(s\) gives
\[
 \frac Ys P(\tau^2-\beta^2)+\frac h l (u_d-\tau A_d)^2
    =1+\tau^2-(l+h)(1-r^{-2})+\frac e{Z-s}\frac{\tau^2 c^2}{q}.
\]
Here \(u_d,A_d\) are the measured time/axis upper projections at the lower horizon endpoint. In particular when \(|z|\ge1\) we have \(\tau^2>1>\beta^2\) and
\[
 \frac{s}{l+h}>\frac{P(r-P+1)}{r(P^2-1)} .
\]
Indeed the right side in the preceding identity is less than \(1+P\tau^2\), because \(c^2/q<P-1\). Rearrange to obtain \(\tau^2<\beta^2+[s/(l+h)](\beta^2+1/P)\), then use the first bound of the note.

The [native checker](https://github.com/JamesBrofos/5d-vacuum-black-holes/blob/research-record/scripts/ring_split_interior_time.py) checks the full rank-one matrix and the signed interior time value with the unequal measured magnitudes on certified rotating six-rod controls for \(b=1,2\) and nonzero \(J\). The four-rod balanced ring has no left finite axis or second left corner.
