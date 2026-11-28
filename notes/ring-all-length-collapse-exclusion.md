# A one-sided bubble ring with all balanced corners has a positive total length bound

There is an absolute constant \(Z_0>0\) such that a normalized signed one-sided index-zero diagram with \(k\ge2\) finite axes, primitive smooth lattice junctions, positive lengths and full balance satisfies \(h+S\ge Z_0\). The statement permits arbitrary rod count, directions, jumps and two spins. It excludes simultaneous collapse of the horizon and all finite rods. The argument does not evaluate \(Z_0\). For a four-rod ring \(k=1\), and the balanced Pomeransky–Sen’kov family really does permit complete collapse. [Exact control](ring-one-sided-collapse.md)

Suppose to the contrary there is a sequence with \(Z=h+S\to0\). Its rod count may vary. The terminal generator must be \(E=L=(0,1)\) up to sign. Use complementary generator \(R=(1,0)\) there, put \(e=\lambda_E,\ s=S-e,\ Y=h+s\), \(z=f_1^E/e\), and write \(f=f_0^E\). The doubled magnitudes at \(Y,Z\) are \(r=\sqrt{P(s)},q=\sqrt{P(S)}\); put \(x=1/r,\ y=1/q\). We have \(0<x<y<1\), \(|z|<1\), and \(sS>h(h+\gamma)\). In particular \(Z/2<S<Z\). [Penultimate angular bound](ring-interior-one-side.md) · [Pressure and terminal length](ring-terminal-time-value.md)

The [all-count exterior estimates](ring-one-sided-collapse.md) give \(\gamma=O(Z),\ j_2=O(Z),\ \delta=Z(1+o(1))\) and \(1-\omega_1^2=O(Z)\), where \(\delta=1-\alpha\omega_1,\ \alpha=-f_0^R\). From \(P(S)=1+1/S+\gamma/(SZ)\) it follows that \(y\) is bounded above and below by positive constant multiples of \(\sqrt Z\).

The same estimates prove \(\sum_i(V_i-X_iR_i)^2/X_i=O(Z)\), where \(R_i,V_i\) are the ordinary lower amplitudes of the right exterior axis and \(V=R+\omega_1t_R\). At \(Y\), the lower-column projections of \(R\) and \(t_R+\alpha R\) in the last-axis frame are \(-\sqrt r\,z,-\sqrt r\,f\). Consequently the nonnegative summand at \(Y\) gives
\[
       \frac rY[\omega_1 f+(\delta-Y)z]^2=O(Z).
\]
Since \(Y\le Z,\ r>1,\ |z|<1\) and \(\omega_1^2\to1\), this forces \(|f|=O(Z)\), independently of every preceding rod. [Native last-axis projections](six-rod-terminal-zero.md)

The time minor gives
\[
 f^2\ge Z(1-y^2)\left(\frac{y}{1-y}-x\right).
\]
Thus \(y-x=O(Z)\), and \(x/y\to1\). The ratio \(P(l)/(1+1/l)=1+\gamma/[(h+l)(1+l)]\) decreases in \(l\). Hence \(x^2/y^2\le s(1+S)/[S(1+s)]\), which implies \(s/S\to1\). It follows that \(e=o(Z)\) and \(Y/Z\to1\).

Let \(U_E=j_2+z[j_1-\alpha(1+S)]\). At \(Z\) the [weighted spin recurrence](ring-terminal-weighted-spin.md) reads
\[
 \omega_1U_E=\omega_1j_2+z[j_2w_Z/c_Z-\gamma\delta/Z],\qquad
 f=\frac e{s P(s)}(U_E/Y-z\alpha).
\]
Here \(c_Z^2=y\) and \(w_Z^2\le1-\omega_1^2\), giving \(w_Z/c_Z=O(Z^{1/4})\). Thus \(U_E=O(Z)\) and \(|f|=O(e)=o(Z)\). But the same time minor gives \(f^2>Z(1-y^2)y^2\), since \(x<y\). Its right side is bounded below by a positive multiple of \(Z^2\), the required contradiction.

The argument is uniform because the sums use only the two distinct terminal nodes and the first ordinary node where it enters the exterior estimates; no constant depends on how many additional summands the sums contain. [Checks of both last summands in the original matrices](https://github.com/JamesBrofos/5d-vacuum-black-holes/blob/research-record/scripts/ring_one_sided_collapse.py)
