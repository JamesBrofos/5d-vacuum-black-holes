# The polynomial exterior time column for a split ring with one right finite axis

**Independently reviewed hand proof with original-matrix controls.** Assume the normalized symmetric single-horizon system in the doubled LT coordinate. Let the right singleton have direction \((b,1)\), with horizon \((d,Y)\) and outer ordinary node \(Z\). Put \(h=Y-d,e=Z-Y,W=Z-d\). The physical basis is \((t,R,L)\). All preceding axial directions and lengths are arbitrary. The following inverse time column is valid whether the projected momentum \(J=bj_1+j_2\) vanishes or not.

Let \(F\) be the left exterior matrix, \(S=(F^{-1})_{00}\) the right exterior time function, and \(f_0^R=-\alpha, f_1^R\) the right exterior lower potentials. Let \(q_i=2r_R^-\) and \(q_o=-2r_E^+\) at \(Z\), before imposing balance. Set
\[
 D(y)=(y-d)(y-Y)(y-Z),\qquad H=DS,\qquad
 n=eWq_i\alpha,\quad N(y)=j_1(y-Z)+n .
\]
Then the physical column is exactly
\[
 DF^{-1}t=\left(H,\ N,\ (y-Z)[j_2(y-Z)-bn]-f_1^R N\right)^T .       \tag{1}
\]
In particular the two right time masses \(b_Y,b_Z\) give
\[
 H=(y-Y)(y-Z)(y-d-1)+h b_Y(y-Z)+W b_Z(y-Y).
\]

To verify (1), use the reverse LT transfer from the right. In the left exterior upper frame and across each left finite factor, the temporal unit gives \(-t\) because all those generators are axial. The inverted horizon factor gives \(-t+(1,-j_1,-j_2)^T/(y-d)\). The inverted singleton factor then adds \(cJ/[(y-Y)(y-d)]\), where its actual finite jump column is \(c=(c_0,c_R,c_L)\), \(bc_R+c_L=e\). Finally apply the right exterior inverse and the native sign change between the transfer and the symmetric form, which changes the sign on the second physical component. The resulting second numerator is \(j_1(y-Y)-c_R J\). Its value at \(Z\) is \(eWq_i\alpha\) by the native right mixed residue. Substituting \(c_RJ=e j_1-n\) and \(c_LJ=e j_2+bn\) gives (1). The finite jump's time component is already included in the measured \(S\). This proof does not divide by a spin or by a projected spin. [Native transfers](../scripts/general_rod_system.py) · [Exterior time function](ring-exterior-time-nodes.md)

Suppose the first left finite direction is \(A=R\), which holds in the surviving orientation when the smaller outer pivot is on the left. The finite row in the left exterior frame is \(A=(-R+f_1^L L)/y\). Write \(\beta=f_0^L\), \(g=f_1^L-f_1^R\), and
\[
 \ell(y)=\left(-(y-Z)[j_2(y-Z)-bn]-gN(y),\ y N(y)\right).
\]
In these rows (1) is \(DF^{-1}t=Ht-\ell_1 L-\ell_2 A\). The native pole at zero gives \(\ell_1(0)=H(0)\beta\). This fixes \(g\) when \(N(0)\ne0\). At each subsequent ordinary pole \(x\) and the two horizon endpoints, every signed upper time/axis column \((u_x,\mathbf b_x)\) on \((t,L,A)\) obeys
\[
 H(x)u_x=\ell(x)\mathbf b_x .
\]
Indeed the native pairing of the polynomial with each of these three rows has no pole there. The remote upper column at \(Z\) is angular only, with readings proportional to \((1,g/Z)\) if \(n\ne0\), and first squared reading \(1/q_o\) by exterior duality. These claims concern the full spectral column. [Two-row native projections](ring-split-two-angular-spin-budget.md)

When the two horizon neighbors share the same direction, on the cancellation sheet \(J=0\) both horizon time masses vanish, \(j_2=-bj_1\), and \(n=e j_1\). Cancel the common factor \(y-Y\) in (1) and in the native coefficients *before* reading the upper horizon residue. With \(R_*=W b_Z\) the resulting formulas are
\[
 D=(y-d)(y-Z),\quad H=(y-Z)(y-d-1)+R_*,
 \quad \ell(y)=(H(0)\beta+bj_1 y,\ j_1 y).
\]
At the first left inner ordinary node \(s\), in the complement \(L\) for \(A\), the first native angular jump \(z=f_1^A/s\) and time ratio \(\tau=f_0^A-\beta z\) therefore satisfy
\[
                  H(s)\tau=j_1s(1-bz)-H(0)\beta z .
\]
For nonzero \(j_1\), the remote angular ratio is \(g/Z=-b-H(0)\beta/(Zj_1)\). These formulas need no balancing of interior corners.

## A scalar constraint with the actual horizon angular reading eliminated

Assume positive lengths and signed native residues, with \(n\ne0\) and \(g\) determined as above or supplied. Write \(P_o,P_i\) for the left outgoing upper and incoming lower magnitudes, respectively. At balance the corresponding two magnitudes agree on each exterior. Let \(a_x=u_x^2\) be the supported ordinary left time weights for \(x\le d\), including the lower horizon node \(d\). Define
\[
  U=\sum_{0<x\le d}(Y-x)a_x,\qquad
  V=\sum_{0<x\le d}(Y-x)^2a_x,\qquad
  \ell=\ell(Y),\quad H_*=H(Y),\quad T=\operatorname{diag}(1,P_i-1).
\]
The same formulas cover \(J=0\) when the cancelled polynomials are used. Define
\[
 B=\ell T\ell^T-H_*^2-P_o(\ell_1-\beta H_*)^2
                      -\frac{(\ell_1+g\ell_2/Z)^2}{q_o}.
\]
Then
\[
 B\ge0,\qquad
 BV\ge\left[\ell(j_2,j_1)^T-YP_o\beta\ell_1-UH_*\right]^2 .           \tag{2}
\]
For the proof the native upper horizon angular/time ratios form a vector \(k\) with \(\ell k=H_*\). In the positive two-row moment
\(T=kk^T+\sum (\mathbf b_x-u_x k)(\mathbf b_x-u_x k)^T\), contract with \(\ell\) and remove the horizon term and the explicit squares at \(0,Z\). The remaining sum is exactly \(B\). The mixed spin on the same columns, with coefficient \((Y-x)u_x\), is exactly the bracket on the right of (2) by the two left mixed spin moments. Its coefficient vector has squared norm \(V\), proving (2) by Cauchy–Schwarz, including \(V=0\). At cancellation, setting \(A_*=1+d+e\) simplifies the outer and remote readings to \(Y(A_*\beta+bj_1)\) and \(H(0)\beta e/Z\). Thus (2) depends solely on the two scalar time measures, the exterior pivots, the winding and the signed spin and exterior time readings.

The [checker](https://github.com/JamesBrofos/5d-vacuum-black-holes/blob/research-record/scripts/ring_split_singleton_time_inverse.py) verifies all three components of (1) as rational functions on the balanced singly spinning ring and all four balanced two-spin ring sign choices. Neither ring has the extra left finite row needed for (2). Five interval-certified signed seven-rod examples, three on the cancellation sheet and two off it, test (1), the local relations including the upper horizon ratio, and *equality* of each pre-Cauchy quantity to its native sum. The unbalanced controls use the actual distinct exterior pivots. The moment test is a necessary condition and the arbitrary-length singleton remains open.

## The first left length cannot collapse relative to its side

At fixed winding \(b\ge2\), consider a sequence of exactly balanced split rings satisfying the singleton and first-left-row hypotheses, with \(J=0\) and \(P\to\infty\) for the smaller, left outer pivot. Let \(s\) be the length of the first left finite axis and assume there is a second left finite axis. Then \(\liminf s/d>0\). The proof allows the number of further left axes to vary.

Indeed \(Z=d+W<2d\) by the exterior length ordering. The left outer pressure gives \(d(P^2-1)=1+R_*/Z\) with \(R_*<1\); hence \(d,Z\to0\). By the third exterior time moment the right and left weighted time masses approach the respective absolute spins. Normalization and \(j_2=-bj_1\) force \(R_*\to M=1/(b+1)\) and \(E_L\to bM\). The right singleton gives \(Wq=j_1^2/R_*\to M\). The right corner pressure and \(\alpha^2\ge 1-1/q\), or the two general pressure limits at collapse, give
\[
 \limsup W/Z\le M^2/(bM)=1/[b(b+1)],\qquad
 \limsup W/d\le 1/[b(b+1)-1].
\]
For a direct check, \(q^2\ge1+E_L/(e Z)\) by retaining the left ordinary masses in the right pressure, and \(W\ge e\). This gives \((Wq)^2\ge (W/Z) E_L\). [Third time moment](ring-exterior-third-moment.md) · [Exterior length ordering](ring-split-spin-order.md)

At the first node the shifted-time comparison, retaining the single remote angular square \(1/q\), gives
\[
  0\le 1-\beta^2+\beta^2 e/(Zq)-Y(1-P^{-2}).
\]
Here \(\beta^2<1\) on the smaller-pivot side. Since \(Y\ge d\) and
\[
 \limsup\frac{e}{Zqd}\le \frac{1}{b[b(b+1)-1]}<1 ,
\]
there exists \(c>0\) with \(1-|\beta|\ge cd\) eventually. [Shifted-time norm](ring-split-spin-cancellation.md)

If \(s/d\to0\) on a subsequence then \(H(s)\ge R_*\), while \((Y-s)r\) is bounded below by a positive constant: the singleton pressure at \(s\) gives \(r^2\ge R_*/[(d-s)(Z-s)]\), with \(Z<2d\). Hence \(\tau\) stays bounded from \((Y-s)r\tau^2\le E_L\), and so does \(z\), because the balanced two-corner inequality gives \(\tau^2>z^2\). The polynomial clock at \(s\) yields
\[
 H(s) f_0^A=s\big[j_1(1-bz)-(1+d+Z-s)\beta z\big] .
\]
Its bounded coefficients give \(|f_0^A|\le Cs\); conversely \(|f_0^A|=|\tau+\beta z|\ge(1-|\beta|)|z|\ge cd|z|\). For sufficiently small \(Z\), \(R_*/[Z(Z-s)]>1\), so comparing the exact pressures gives
\[
 (d-s)r^2-dP^2=s\left(\frac{R_*}{Z(Z-s)}-1\right)>0.
\]
The other two-corner estimate now gives \(z^2\ge1-(P-1)/r>1-\sqrt{1-s/d}\ge s/(2d)\). Combining \(s/d\ge c|z|/C\) with this lower bound contradicts \(s/d\to0\). [First native time/angle inequalities](ring-arbitrary-interior-time.md)

The conclusion uses exact balance at the shrinking first two corners. Merely requiring vanishing relative conical gaps does not supply the strict local time inequality at arbitrarily changing length scales. The four-rod controls have no pair of left ordinary nodes. The checker verifies the local polynomial clock and the pressure difference before balance on the signed winding controls, using their actual pivot products.
