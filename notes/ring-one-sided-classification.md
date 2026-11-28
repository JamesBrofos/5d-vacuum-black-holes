# A fully balanced one-sided ring has exactly one finite axis

**Independently reviewed hand proof, with two exact scalar checks.** Let the mass-normalized boundary data of a single nondegenerate horizon satisfy the native symmetric matrix equations, endpoint signatures, positive rod lengths and every ordinary corner balance. Assume the two exterior generators give the asymptotically flat period basis, every finite generator is primitive in that lattice, and every ordinary junction has determinant of absolute value one. If the horizon-adjacent generators are parallel and all finite axes lie on one side, there is exactly one finite axis. Thus among these diagrams the four-rod black ring exhausts both spins, all positive horizon lengths and all windings. The published four-rod classification identifies the corresponding regular exteriors. The argument below concerns signed data and uses no regularity away from the rods in addition to the stated conditions. [Raw system](../lean/VacuumBlackHoles/GeneralSingleHorizon.lean) · [Physical input and the four-rod identification](one-axis-ring.md)

## The signed moment across the earlier axes

Reflect the entire diagram if necessary. The exterior generators are distinct, so at least one finite axis is present. Suppose there are at least two. The primitive terminal and horizon conditions force the order to begin with \(L,H,A_1=L\) and end with \(D=(1,1),E=L,R\), after axial orientations. In particular there are at least three finite axes. The proof only needs these distinguished directions; every intervening winding is arbitrary. The terminal conditions imply \(\gamma=j_2 f^L_0>0\). Denote the ordinary coordinates by \(x_i=h+s_i\), where \(s_i\) is the cumulative axis length and \(h=\lambda_H>0\). Write \(Y=h+s\), \(Z=h+S\) for the last two, \(e=Z-Y\), and \(r=\sqrt{P(s)},q=\sqrt{P(S)}\) for the balanced doubled magnitudes, where \(P(l)=1+1/l+\gamma/[l(h+l)]\). [Exterior direction and terminal pair](https://github.com/JamesBrofos/5d-vacuum-black-holes/blob/research-record/notes/ring-terminal-weighted-spin.md) · [Chart reversal](https://github.com/JamesBrofos/5d-vacuum-black-holes/blob/research-record/notes/ring-native-reversal.md)

Let \(u_i=V_i^2\) be the ordinary lower pole weight of the shifted exterior row \(V=R+\omega_1 t_R\). Put \(w=\omega_1^2\), \(T=(-2r_L^+)(2r_H^+)\), \(M=T(-2r_H^-)/(2r_H^+)\). The exterior norm and the value of its partial fraction expansion at zero give
\[
 \sum_i u_i=1-w,\qquad \sum_i u_i/x_i=w+M.
\]
On the terminal three angular rows take the derivative of the affine row relation. Let \(d_i\) be its projection on the same lower pole square, and let \(a_i=V_id_i\). The derivative weights \(d_i^2\) are nonnegative. The mixed moment supported strictly between \(h\) and \(Y\) satisfies
\[
 \sum_{h<x_i<Y}(Y-x_i)a_i=e(1-m),\qquad
 m=q(1-\alpha\omega_1),\quad \alpha=-f_0^R,\quad u_Z=m^2/q.
\]
The lower-square sign is essential here; the mixed weights themselves can have either sign. [Native exterior sums](https://github.com/JamesBrofos/5d-vacuum-black-holes/blob/research-record/notes/ring-exterior-interpolation.md) · [Terminal mixed moment and its signed controls](https://github.com/JamesBrofos/5d-vacuum-black-holes/blob/research-record/notes/ring-terminal-cross-kernel.md)

Choose the exterior generator \(R\) as the complementary vector on \(E=L\). Every allowed complementary frame can be changed to this one. Set \(z=f_1^E/e\) and \(B=1-z^2\). The angular kernel evaluated at \((0,Y)\) gives
\[
 \sum_{h<x_i<Y} x_i(Y-x_i)d_i^2=e(Zq-e)B-h(Y-h)\beta_h
          \le e(Zq-e)B ,
\]
where \(\beta_h\ge0\) is its lower square at the upper horizon endpoint. The other Cauchy factor is exact. The term at \(Y\) vanishes, and restoring the contribution at \(Z\) gives
\[
 \sum_{h<x_i<Y}(Y-x_i)u_i/x_i
 =Y(w+M)-(1-w)+e m^2/(Zq).
\]
Apply Cauchy–Schwarz to \(V_i\sqrt{(Y-x_i)/x_i}\) and \(d_i\sqrt{x_i(Y-x_i)}\). It follows that
\[
 e^2(1-m)^2\le [Y(w+M)-(1-w)+e m^2/(Zq)]\, e(Zq-e)B.                 \tag{1}
\]
Both factors are nonnegative. This is the step which distinguishes a chain with further ordinary support from the four-rod ring.

## The length and spin bounds contradict (1)

Introduce dimensionless variables \(y=1/q,\ v=q/r,\ u=Y/Z,\ t=u/v,\ C=Zq,\ c=Yr=tC,\ k=v(1-y)\). The retained terminal time inequality gives \(0<v,t<1-y\); the two terminal pressures give \(0<y<1/2\), \(0<B\le k\). The first ordinary pole gives \(0<m<1\), \(m^2<C/(1+yC)\) and \(M<4c^2\). The difference of pressures gives \(c<(1-k)/2\). On the last two nodes, the signed horizon-row norm gives
\[
 1-w\ \ge\ y(1-u)^2/(1+vt^2).
\]
For a direct derivation write $c_i$ for the upper left angular amplitudes and $W_i$ for the shifted horizon amplitudes, so $\|c\|^2=1-T$ and $\|W\|^2+(c\cdot W)^2/T=1-w-H_-$ with $H_-=-2r_H^->0$. Orient the two columns to give $c_Y=z/\sqrt r$, $c_Z=1/\sqrt q$. Their native time relation gives $b\cdot W=\omega_1e$ for $b=Y\sqrt r\,e_Y-zZ\sqrt q\,e_Z$, while $b\cdot c=-ze$. Weighted Cauchy–Schwarz, using $(I+cc^T/T)^{-1}=I-cc^T$, yields
\[
 we^2\le(1-w-H_-)(Y^2r+z^2Z^2q-z^2e^2).
\]
Solving for $1-w$ and using $z^2\le1$ gives the displayed bound. In particular the entire earlier support cannot supply an arbitrary shifted time norm, even at small positive \(h\). [Terminal time inequality](https://github.com/JamesBrofos/5d-vacuum-black-holes/blob/research-record/notes/ring-terminal-time-value.md) · [Terminal pressure](https://github.com/JamesBrofos/5d-vacuum-black-holes/blob/research-record/notes/ring-one-sided-terminal-pressure.md) · [First pole bound](https://github.com/JamesBrofos/5d-vacuum-black-holes/blob/research-record/notes/ring-first-confluent-pole.md) · [Difference of pressures](https://github.com/JamesBrofos/5d-vacuum-black-holes/blob/research-record/notes/ring-prefix-sign-obstruction.md) · [Two-node horizon norm](https://github.com/JamesBrofos/5d-vacuum-black-holes/blob/research-record/notes/ring-one-sided-coordinate-ratio.md)

Put \(D_0=C/(1-u)\). Direct subtraction of the formula for \(P\) gives
\[
 C^2(1-y^2)-c^2(1-v^2y^2)=e[1-h(h+\gamma)/(sS)]<e.
\]
Since \(e=yC(1-u)\) and \(t<1-y\), division by the positive quantities gives
\[
 D_0 < y/[1-y^2-t^2(1-v^2y^2)] < 1/[2(1-y)].
\]
After dividing (1) by \(e^2\), the preceding bounds imply
\[
 (1-m)^2\le k[1-y(1-u)]
 \left[m^2+D_0u(w+4c^2)-\frac{1-u}{1+vt^2}\right].                 \tag{2}
\]
The bracket must be nonnegative for a solution. Write \(L_0=1-y\), \(N=1-u\), \(A=1+L_0-(1-L_0)u\), \(E_0=1+L_0u\), \(J=L_0+(1-L_0)u\). We have \(u\le k\le L_0^2\), \(vt^2=ut\le uL_0\), \(4c^2<(1-k)^2\le N^2\), and \(m^2\le N/A<1\). Thus (2) implies
\[
 (1-\sqrt{N/A})^2\ \le\ L_0^2 J
 \left[\frac{N}{A}+\frac{u(1+N^2)}{2L_0}-\frac{N}{E_0}\right].
\]
This inequality is strictly reversed throughout the entire closed rectangle \(1/2\le L_0\le1,\ 0\le u\le1\). After clearing two positive denominators, there are two polynomial positivity checks, one on the full rectangle and one on its four quarters. The smallest Bernstein coefficients are \(9/4\) and \(147/704\). This proves the contradiction. An independent exact rational interval computation proves the strict reverse of (2) directly, covering the three-dimensional domain with 450 negative and 79 empty cells. Neither computation removes a neighborhood of extremality. [Two-variable polynomial proof](https://github.com/JamesBrofos/5d-vacuum-black-holes/blob/research-record/notes/ring-weighted-terminal-polynomial.md) · [Exact coefficients](https://github.com/JamesBrofos/5d-vacuum-black-holes/blob/research-record/scripts/ring_weighted_terminal_polynomial.py) · [Independent rational subdivision](https://github.com/JamesBrofos/5d-vacuum-black-holes/blob/research-record/scripts/ring_one_sided_terminal_exclusion.py)

The singly spinning control at \((h,\lambda_D,j_1,j_2,\omega_1,\omega_2)=(3/7,9/7,8/7,0,1/2,0)\) and the doubly spinning Pomeransky–Sen’kov control are both signed and fully balanced. They have only one ordinary coordinate, so \(Y,Z\) do not both exist. Primitive static multi-axis data satisfy the native signs, and certified rotating six- and seven-rod data test the mixed identities without full balance. [Lean signed multi-axis witness](../lean/VacuumBlackHoles/PrimitiveRingChainWitness.lean) · [Lean regular ring controls](../lean/VacuumBlackHoles/TwoSpinRingWitness.lean) · [Exact weighted factors on eight signed controls](https://github.com/JamesBrofos/5d-vacuum-black-holes/blob/research-record/scripts/ring_weighted_terminal_native.py) · [Original-matrix mixed readings](https://github.com/JamesBrofos/5d-vacuum-black-holes/blob/research-record/scripts/ring_terminal_cross_kernel.py)

A shorter proof replaces the two-component horizon estimate by the mandatory last ordinary mass alone and removes the threshold $q>2$. Its quadratic discriminant has a positive coefficient proof on one uncut square. Lean now verifies the unscaled terminal comparison and the weighted Cauchy inequality. [Terminal-mass proof](ring-one-sided-terminal-mass.md) · [Unscaled scalar theorem](../lean/VacuumBlackHoles/RingTerminalMassReduction.lean) · [Native weighted Cauchy](../lean/VacuumBlackHoles/RingWeightedTerminalCauchy.lean)

The native theorem now covers both exterior orderings, every orientation of the primitive axial generators and both spins. The same module derives the four-rod diagram in the published geometric interface and supplies both balanced controls. **Lean.** [Native classification and geometric corollary](../lean/VacuumBlackHoles/RingOneSidedAllSpins.lean)
