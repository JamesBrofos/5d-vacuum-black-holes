# A six-rod diagonal split ring cannot collapse with all relative gaps tending to zero

**Independently reviewed hand proof.** Fix the six-rod order \(L,A,D,H,E,R\), with \(A=R=(1,0)\) and \(D=E=(b,1)\), \(b=\pm1\), up to orientation and reflection. Take the signed, mass-normalized native system with positive lengths at each point. There is no sequence for which \(Z=s+l+h+e\to0\) and every ordinary relative mismatch tends to zero. There is no condition on the velocities or on any ratio of shrinking lengths.

Suppose such a sequence exists. Use \(A\)'s length \(s\), \(D\)'s length \(l\), \(d=s+l\), \(Y=d+h\) and \(E\)'s length \(e\). Write \(z=f_1^A/s\) with complement \(L\), and \(f=f_1^D\) with complement \(R\). The [diagonal collapse estimates](ring-split-diagonal-collapse.md) imply
\[
 |j_1|, |j_2|\to1/2,\quad J=bj_1+j_2\to0,\quad s/Z\to1/2,\quad l/Z\to0,
 \quad\liminf |z|>0,\quad(l+h)r_0\to0,
\]
where \(r_0=-2r_A^+\) is the positive outgoing magnitude at \(s\). The interior left time mass \(U=\sum_{0<x\le d}(Y-x)u_x^2\to0\).

## The left exterior mixed time entry

For \(c=(1,-j_1,-j_2)^T\) and \(L=(0,0,1)\) as a row in the physical three coordinates, the [native left mixed time entry](general-exterior-spin.md) is
\[
 Q_{20}(y)=-\frac{L[I+C_A A/(y-s)][I+C_D D/(y-d)]c}{y(y-Y)} .
\]
Here the angular rows acquire a leading zero time slot. In the stated complements the actual upper-jump columns, from LT's (106), have spatial entries \((s,-sz)^T\) for \(C_A\) and \((-f,l+bf)^T\) for \(C_D\). In particular the entry is independent of both finite time jumps. At \(s\) this rational function gives
\[
 \operatorname{Res}_s Q_{20}=\frac{z}{l+h}\left(j_1+\frac f l J\right).
\]
The earlier [angular kernel](ring-split-six-kernel.md) gives \(c_s^2=z^2r_0\), and the native signed time/angular residue is \(-u_sc_s\). As \(z\ne0\) eventually, taking squares proves
\[
 (j_1+fJ/l)^2=(l+h)^2r_0u_s^2
       \le [(l+h)r_0] U\to0.
\]
Thus \(fJ=O(l)=o(Z)\), even though \(f\) itself can be unbounded.

The coefficient of \(y^{-3}\) in the same mixed entry is \(Yj_2-szj_1+(l+bf)J\). The sum of the mixed residues vanishes, with the compensating positive time pole at \(Y\). Hence the same coefficient is
\[
  Y j_2+\sum_{0<x\le d} x(Y-x)u_x c_x.
\]
For the sum, use the [angular minimizer](ring-split-collapse.md), with \(|k|\le1\) and \(\sum(c_x-ku_x)^2\le1\). Then \(\sum_{0<x\le d}(Y-x)|u_xc_x|\le U+\sqrt{YU}\to0\). Multiplying by the maximum \(x\le Z\) bounds the mixed sum by \(o(Z)\). Comparison of the coefficients gives \(szj_1=o(Z)\) since \(lJ\) and \(fJ\) are both \(o(Z)\). But \(s/Z\to1/2\) and \(|j_1|\to1/2\), contrary to \(\liminf|z|>0\).

This rules out simultaneous relative-balance approximation along full collapse for the winding-one singleton, at both spins and with positive horizon lengths throughout. A fixed positive finite-axis scale, partial length collapses, and the other nonzero windings remain outside this argument. Removing \(A\) invalidates both residue readings used in the contradiction.

The [checker](https://github.com/JamesBrofos/5d-vacuum-black-holes/blob/research-record/scripts/ring_split_six_mixed_time.py) expands the full spatial time column symbolically for both primitive winding branches and tests the exterior mixed coefficient and ordinary residue on the signed rotating six-rod control, with its actual unequal residues.

Independent review tested the pole and moment equations on the certified rotating six-rod winding \(b=1\), by reflecting the closest `5-split3-a1` [continuation point](https://github.com/JamesBrofos/5d-vacuum-black-holes/blob/research-record/data/ring-gauge-continuation.json). At \(h=10^{-5}\) all open rods are signed, and the three relative gaps have rounded values \(-0.620680,+0.140903,+0.660158\). The residual enclosures for the two identities are contained in \(\pm6\times10^{-69}\) and \(\pm4\times10^{-65}\), respectively.
