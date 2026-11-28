# A uniform bound on the vanishing second spin

**Exact algebra, independently reviewed.** For any fixed winding let \(\ell=-2r_L^+>0\) and \(b=f_0^L=\omega_2-f_0^D-f_0^E\). Positive-length symmetric data with the signed left-axis, upper-horizon and upper finite-axis endpoints satisfy
\[
 \ell(1-b^2)\le1 .
\]
The left time skew then gives \(|j_2|\le h|b|/(1-b^2)\) whenever \(|b|<1\). In particular, at every extremal collapse with \(b\to0\) one has \(j_2=o(h)\) and \(j_2 b=o(h)\). Uniformly for \(l>0\), including arbitrarily unequal rates for \(d,e,h\),
\[
 1\ \le\ \frac{P(l)}{1+1/l}
 =1+\frac{j_2 b}{(h+l)(1+l)}
 \ \le\ \frac1{1-b^2}\qquad (|b|<1).
\]
Thus the quotient tends to one if \(b\to0\). Its square root gives the same relative comparison of the pressures on either exact balance surface. [Left time skew](five-rod-time-pressure.md) · [Corner products](five-rod-joint-identity.md) · [Exact checks](https://github.com/JamesBrofos/5d-vacuum-black-holes/blob/research-record/scripts/five_rod_left_spin_bound.py)

In the left adapted frame use the principal submatrix \(K(y)\) of \(\widetilde F_L(y)\) in rows and columns for the time and \(L\) axis, numbered 0 and 2. In \(y=2k\) the \(1/y\) coefficient at infinity is \(\operatorname{diag}(1,-1)\). Indeed the axial diagonal has leading term \(-1/y\) and the time Ernst potential is \(O(1/y)\), so the mixed entry is \(O(1/y^2)\). The time diagonal is \(1+1/y+O(1/y^2)\) from the mass normalization in (203) and the metric reconstruction (124) in Lucietti and Tomlinson. These coefficients can equivalently be obtained from the left transfer product of (143)–(147). The leftmost pole has residue \(-\ell(b,1)^T(b,1)\). At each remaining pole, take the adapted residue on the lower-index rod ending there and carry it to \(L\) by the preceding transitions, which are regular and invertible at that pole. Matrix symmetry makes this a real congruence. The result is a rank-one real symmetric matrix with the respective signs \(+,-,-\), from \(r_H^+>0,r_D^+<0,r_E^+<0\). Restricting to the indicated two rows preserves semidefiniteness and may lower the rank. [Endpoint matrix conventions](five-rod-system.md) · [Moduli space, (124), (203)](https://arxiv.org/abs/2008.12761)

Consequently the sum of those three residues has at most one positive direction. Its leading diagonal entry is \(1+\ell b^2>0\). The determinant must therefore be nonpositive. Subtracting the leftmost residue from the coefficient at infinity gives this determinant exactly as
\[
 \det\!\left(\operatorname{diag}(1,-1)+\ell(b,1)^T(b,1)\right)
   =\ell(1-b^2)-1 .
\]
The first time skew yields \(j_2=h\ell b\), so \(0\le j_2b/h=\ell b^2\le b^2/(1-b^2)\) on the indicated interval. Substitution in \(P(l)=1+1/l+j_2b/[l(h+l)]\) proves the comparison. At a collapse with vanishing jumps and \(\omega_2\to0\), the asymptotic gauge gives \(b\to0\). [Exact time identity](five-rod-time-pressure.md)

The signed interior winding-zero control \(d=1/6,e=1/2,f_1^D=-1/12,f_1^E=1/6\) with zero time data gives \(\ell=24/35,\ b=0\). The winding-two static Lean witness gives \(\ell=2/3,\ b=0\). With \(n=0,h=d=e=1,\ f_1^E=5\) and all other spin, velocity and jump data zero, one obtains \(\ell=7/6,\ b=0\) on an off-shell point. The three-rod Myers–Perry control with \((\omega_1,\omega_2)=(1/3,-1/2)\) has \(b=-1/2,\ell=4/3\) and saturates the bound following deletion of the two finite axes. [Signed witnesses](../lean/VacuumBlackHoles/FiveRodCornerControls.lean) · [Myers–Perry calculation](five-rod-extremal-exterior.md)
