# No one-sided six-rod vacuum ring balances at positive horizon length

**Theorem, independently reviewed hand proof.** In the signed mass-normalized single-horizon system with primitive axial generators, smooth ordinary lattice junctions and positive lengths, an index-zero diagram with exactly three finite axes all on the same side cannot balance every ordinary corner. This covers arbitrary values and signs of both angular momenta. The argument also applies to a reflected ordering. It excludes the one-sided six-rod case. Two-sided six-rod diagrams and one-sided diagrams with more finite axes require additional arguments.

The [zero terminal slope](ring-one-sided-bridge.md) and [terminal lattice and angular estimates](ring-interior-one-side.md) reduce the proof, up to angular and interval reversal, to \(L,H,A=L,D=(1,1),E=L,R\) with three lengths \(d,b,e\). Use canonical complements \(R,L,R\), and write \(s=d+b,S=s+e,Y=h+s,Z=h+S\), \(\gamma=j_2 f_0^L>0\). Put \(r=\sqrt{P(s)},q=\sqrt{P(S)},v=q/r,\theta=s/S\), where \(P(l)=1+1/l+\gamma/[l(h+l)]\). The [either-momentum theorem](../lean/VacuumBlackHoles/RingEitherMomentumClassification.lean) gives nonzero second momentum since three finite axes are present. The time mass identity below, together with the native sign \(0\le\gamma\), gives strict \(\gamma>0\). The last two angular jumps are \(t=f_1^D/b\) and \(z=f_1^E/e\). The mixed mass at the last ordinary node equals
\[
 m=q(1-\alpha\omega_1)=\frac{e-b(1-z)t}{b+e},\qquad \alpha=-f_0^R .
\]
We use \(T=(-2r_L^+)(2r_H^+)\), \(\kappa=(-2r_H^-)/(2r_H^+)\); both lie strictly between zero and one at full balance. The previous [middle angular kernel](ring-six-middle-kernel.md) and [pressure comparison](ring-middle-jump-sign.md) give
\[
    0<t<1/\sqrt2,\quad 1/2<z<1,\quad 2/3<v<1,\quad S<1/4,\quad
    D:=sr-Sq(1-m)+b(1+t)+d\sqrt{P(d)}t^2 \le T\kappa\gamma/4<\gamma/4.  \tag{1}
\]
Only the two distinct horizon endpoint squares of the middle rod and the terminal inequalities enter these bounds.

## The lower bound from the middle rod

Directly from the pressures,
\[
  v^2=\theta\frac{1+S+\gamma/Z}{1+s+\gamma/Y}\le\theta(1+S).
\]
Hence \(\theta>16/45>Z\), since \(h<1/16\) and \(S<1/4\). The [strict lower pressure difference](ring-middle-jump-sign.md) therefore improves to
\[
 s(r-q)>\frac{ZY/S+\gamma(1+Y/S)}{1+Z+Y}>\gamma .
\]
For the last inequality subtract \(\gamma(1+Z+Y)\) from the numerator, obtaining \(Y(Z/S-\gamma)+\gamma(Y/S-Z)>0\). Also \(sr>2\gamma\). By (1),
\[
 0<m<1-\frac{7sr}{8Sq}
       =1-\frac{7\theta}{8v}
       \le 1-\frac{7v}{8(1+S)}<\frac8{15}.
\]
Here \(m>0\) follows from \(|\alpha|<1\) and \(|\omega_1|\le1\). Since \(1-m=b[1+(1-z)t]/(b+e)<\theta[1+(1-z)t]\), the same upper bound on \(D\) requires
\[
                      v(1-z)sr t>3\gamma/4.                             \tag{2}
\]

## The upper bound from the horizon row

At the penultimate ordinary node the mixed mass is \(-zt\) and the squared left angular amplitude is \(c_Y^2=z^2/r\). The native shifted horizon row with amplitude \(w_Y\) gives
\[
 -szt=(s+\epsilon)c_Y^2+j_2 c_Y w_Y,\qquad
 |w_Y|^2\le1-\omega_1^2,\qquad \epsilon=h+\omega_2j_2 .
\]
These follow by transporting the repeated horizon-neighbor axis and taking the mixed pairing at that node. The norm of the whole shifted row bounds each component, and \(\sqrt T\,|\omega_2-f_0^L|<1\). Set \(U=h+\gamma\). The time mass gives \(j_2^2=T\gamma U\); hence \(\epsilon\ge U-\sqrt{\gamma U}\). Since \((1-m/q)^2=\alpha^2\omega_1^2\le\omega_1^2\), we have \(1-\omega_1^2\le 2m/q\). Multiplication of the first identity by \(r/z\) gives
\[
  sr t+(s+\epsilon)z \le \sqrt{\gamma U}\sqrt{2m/v}.
\]
These are native first-rod and horizon equations, valid for both signs of the spin. [Shifted horizon row and its full norm](ring-interior-one-side.md) · [Local mixed mass](ring-six-second-spin.md)

Let \(C=\sqrt{2m/v}\) and \(L_*=\sqrt{U/\gamma}\). Completing the square in \(L_*\) gives
\[
 \frac{v(1-z)sr t}{\gamma}
 \le v(1-z)[L_*(C+z)-zL_*^2]
 \le \frac{v(1-z)(C+z)^2}{4z}
 \le \frac{(\sqrt{2m}+\sqrt v/2)^2}{4}<\frac34 .
\]
For the third inequality, \((1-z)(C+z)^2/z\) decreases on \([1/2,1]\); its derivative has the sign of \(z-2z^2-C\). For the last use \(m<8/15,v<1\) and \((\sqrt{16/15}+1/2)^2<3\). This contradicts (2).

The one- and two-spin balanced four-rod rings have a single ordinary node and no middle rod. A signed returning six-rod example can even balance two corners, showing where imposing all three is used. The checker verifies the strict constants and replays the shifted horizon readout and its norm at each pole on exact balanced rings and signed, rotating six-rod interval controls. [Exact checks](https://github.com/JamesBrofos/5d-vacuum-black-holes/blob/research-record/scripts/ring_six_one_sided_exclusion.py) · [Certified partial-balance examples](ring-partial-balances.md) · [Lean signed controls](../lean/VacuumBlackHoles/TwoSpinRingWitness.lean)
