# Both exterior time readings have the signs of their spins on a balanced six-rod split ring

**Independently reviewed hand proof.** In the remaining winding \(A=R,D=E=(b,1)\), \(b\ne0\), ordinary full balance in the signed native system implies
\[
              \alpha j_1>0,\qquad \beta j_2>0,\qquad b\alpha\beta<0 ,
   \qquad \alpha=-f_0^R,\quad\beta=f_0^L .
\]
In particular after choosing \(\alpha>0\), the sign of \(\beta\) is fixed by \(b\) at every integer winding. Both spins are nonzero. At \(|b|\ge2\) the sign of the interior time reading \(\tau\) is also fixed by that of \(z=f_1^A/s\), via \(\beta z\tau<0\).

By the [weighted exterior sign bound](ring-split-shifted-spins.md), a nonpositive product of one reading with its corresponding spin would require a common residue less than \(17/15\) at that exterior. The right residue \(q>7\), so \(\alpha j_1>0\). For \(|b|=1\) the left residue is \(P>2\), giving \(\beta j_2>0\) as well.

For \(|b|\ge2\) the [three-row kernel](ring-split-six-kernel.md) gives \(|z|\ge1\), while \(r>1\). The [interior sign](ring-split-shifted-spins.md) gives \(\beta z\tau<0\). The outer and interior terms in the left mixed spin moment therefore both have the sign of \(\beta\):
\[
      j_2= YP\beta-(l+h)r z\tau +h u_d c_d .
\]
Here \(u_d,c_d\) are the left time and angular amplitudes at the lower horizon endpoint. If the last term opposes \(\beta\), then the angular minimizer \(k\) has the sign of \(\beta\) by \(P(1-k\beta)^2\le1\). Since \(k u_dc_d\le0\), one has \(|c_d|\le|c_d-ku_d|\le1\). This gives \(|h u_dc_d|\le\sqrt{h x_L}\le\sqrt h\), where \(x_L=h u_d^2\le1\).

Suppose \(\beta j_2\le0\). Then \(P<17/15\), but by \(P\beta^2\ge P-1\) and \(d(P^2-1)\ge1\),
\[
 YP|\beta|>\frac{\sqrt P}{(P+1)\sqrt{P-1}}>1 .
\]
Indeed \((P+1)^2(P-1)<(32/15)^2(2/15)=2048/3375<1<P\). The term at \(d\) has magnitude at most \(\sqrt h\le1\) if it has the opposing sign, so \(\beta j_2\le0\) is impossible. Finally \(b\alpha\beta<0\) follows from the [strict shrinking-circle spin comparison](ring-split-spin-cancellation.md).

The [exact checker](https://github.com/JamesBrofos/5d-vacuum-black-holes/blob/research-record/scripts/ring_split_spin_sign.py) verifies the sign and terminal threshold comparison and the interior mixed decomposition at nonzero signed control data. The known balanced four-rod ring has no left interior mass and lies outside the hypotheses.
