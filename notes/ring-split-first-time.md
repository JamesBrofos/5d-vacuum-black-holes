# The second ordinary corner forces a diagonal finite axis at arbitrary rod count

**Hand proof with exact polynomial comparisons, independently reviewed.** Consider signed, mass-normalized single-horizon data, primitive angular generators, smooth ordinary lattice junctions, positive lengths, and finite axes on both sides. Let the side with smaller outer doubled residue have at least two finite axes. At full balance its first finite axis is parallel to the opposite exterior, its second finite axis is diagonal in the asymptotically flat basis, and its first exterior doubled residue magnitude is greater than two. In complement \(L\) on the first finite axis \(A=R\), the normalized first angular jump and first inner time ratio satisfy \(1/2<|z|<|\tau|<1\). There is no restriction on the number of opposite axes, their windings, the horizon length or either spin projection. The argument in fact uses smoothness and balance only at the two outer ordinary corners and the next ordinary corner on the smaller side. [Preliminary outer comparison](https://github.com/JamesBrofos/5d-vacuum-black-holes/blob/research-record/notes/split-ring-outer-corners.md) · [Two-pivot time and angular estimates](https://github.com/JamesBrofos/5d-vacuum-black-holes/blob/research-record/notes/ring-arbitrary-interior-time.md)

Orient the smaller-pivot side to the left and write the successive distinguished nodes \(0,s,d,Y,Z\), with horizon \((d,Y)\), first axis endpoint \(s\), and outer endpoint \(Z\). Put \(l=d-s, h=Y-d,W=Z-d,e=Z-Y\), and \(P,r,q\) for the doubled pivots at \(0,s,Z\). We have \(q>P+1, q>7, r>P>1\). Choose the sign so \(j=j_1>0\). Then \(\alpha=-f_0^R>1\) by the exterior sign test and the terminal Gram, and \(\beta=f_0^L\) satisfies \(1-1/P\le\beta^2<1\). Put \(z=f_1^A/s,\ \tau=f_0^A-\beta z\). Suppose \(|\tau|\ge1\). Define the measured spins and actual time masses
\[
 u=Wq\alpha,\quad v=|(Y-s)r\tau|,\quad U=\alpha u,\quad V=|\tau|v,\quad E_0=YP\beta^2.
\]
Write \(x^2\) for every right time mass except \(U\), and \(y^2\) for every left mass except \(E_0,V\); both sums include their respective horizon endpoints. The normalized mass identity gives
\[
                E_0+x^2+y^2<1-u-v.                                   \tag{1}
\]
[Native exterior signs at arbitrary count](https://github.com/JamesBrofos/5d-vacuum-black-holes/blob/research-record/notes/ring-split-shifted-spins.md) · [Time normalization](https://github.com/JamesBrofos/5d-vacuum-black-holes/blob/research-record/notes/ring-native-time-moment.md)

**Two measured pressures and their common physical spin.** With \(\lambda=l/(l+W)\) the pressure at \(s\) retains the terminal atom with coefficient greater than \(\lambda\) and each other right mass with coefficient at least \(\lambda\). The pressure at \(Z\) analogously retains all left masses except \(E_0\), with coefficients at least \(1-\lambda\). Hence
\[
    v^2>\lambda(u+x^2),\qquad u^2>(1-\lambda)(v+y^2).                \tag{2}
\]
The row of the first axis and of the terminal exterior have the same physical angular direction. In their weighted difference at either horizon endpoint, the available cost is respectively \(d(P-1)^2/P\) or \(Y(P-1)^2/P\), both strictly below \(E_0\). At \(s\) the pivot square \(r>1\) covers every reverse exterior square on the remaining left ordinary nodes, even with the corresponding distance weights: all these nodes have distance at most the distance of \(s\) from the selected horizon endpoint. The entire reverse sum is at most one by the exterior angular norm. At \(Z\), the terminal pivot \(q>P-1\) similarly covers the sum of the first-axis angular squares over all right ordinary nodes, since their unweighted sum is at most \(P-1\) and their distances are at most that at \(Z\). At \(Y\) this leaves the sum of the squared first-axis readings on every left time pole after \(s\), each multiplied by its distance from \(Y\). At \(d\) it leaves all right exterior costs except at \(Z\), each weighted by its distance from \(d\). The respective bounds are strictly smaller than \(E_0\). Applying Cauchy to each native spin sum gives
\[
            |j-u|^2\le E_0 x^2,\qquad |j-v|^2\le E_0 y^2.            \tag{3}
\]
The second comparison also uses \(|j-|m||\le |j-m|\) for \(j>0\) and the signed reading \(m=(Y-s)r\tau\). No division by a time mass occurs. [Repeated axial moments](https://github.com/JamesBrofos/5d-vacuum-black-holes/blob/research-record/notes/ring-split-lattice-moments.md) · [Finite-axis spin sum and angular norm](https://github.com/JamesBrofos/5d-vacuum-black-holes/blob/research-record/notes/ring-finite-axis-spin.md)

**Two lower bounds for the same spin.** At the right exterior the [shifted time estimate](https://github.com/JamesBrofos/5d-vacuum-black-holes/blob/research-record/notes/ring-split-spin-cancellation.md) gives \(U+x^2-\alpha j\le\sqrt{e x^2}\). Completing the square yields \(u-j\le e/(4\alpha)<u^2/4\), using \(e<(Wq)^2\). At the first interior node shift time by \(\tau A\). The squared row has removable value \(1/r^2\) at \(s\), residue \(P(\tau^2-\beta^2)\) at zero, and first coefficient \(1+\tau^2\) at infinity. In the [interior shifted identity](https://github.com/JamesBrofos/5d-vacuum-black-holes/blob/research-record/notes/ring-singleton-first-time.md), the **whole** remote contribution is
\[
  \tau^2 \sum_{w>Y}\frac{w-Y}{w-s}A_w^2
     \le \tau^2\frac e{l+W}(P-1).
\]
The weight increases with \(w\). The terminal mass \(U>Wq>e(P-1)\) alone pays this upper bound in \(l r^2>1+U/(l+W)\). Thus the weighted sum \(G_s\) of all left shifted squares at \(s<i\le d\) is less than \(1+\tau^2 l r^2\). The spin sum and weighted Cauchy give \(|y^2-\tau(j-m)|^2\le ly^2G_s\). Completing the square now yields \(v-j<(l+v^2)/4<v^2/2\), since (2)'s bare pressure gives \(v^2>l\). These two bounds imply
\[
                         M-j<M^2/2,\qquad M=\max(u,v).              \tag{4}
\]

**The scalar contradiction.** Put \(t=\min(u,v)/M\). From (2) we have \(v^2/(u+x^2)+u^2/(v+y^2)>1\), hence \(M>t/(1+t^3)\). If the two measured readings agree this would give \(2M>1\) contrary to (1). For \(0<t<1\), (3), Cauchy and (1) give
\[
 \sqrt2 M(1-t)\le\sqrt{2E_0}(x+y)\le2\sqrt{E_0(x^2+y^2)}
         \le E_0+x^2+y^2<1-(1+t)M.
\]
Inserting the lower bound on \(M\) gives \(\sqrt2 t<1-t^2\), so \(t<13/25\).

Let \(w\) now denote the summed mass under the square root on the side with the **smaller** reading: use \(w=x^2\) if \(u<v\), and \(w=y^2\) otherwise. Dropping the other extra mass in the pressure comparison gives
\[
 w<\frac{M^2}{1-t^2 M}-tM
   =\frac{M[M(1+t^3)-t]}{1-t^2M}.
\]
Since \(M<1/(1+t)\) and \(2t^2<1\), (4) gives \(j-tM>M(1-t-M/2)>0\). Also \((j-tM)^2\le E_0 w\) by (3). Substitution would require
\[
 M(1-t-M/2)^2(1-t^2M)
     -[1-(1+t)M][M(1+t^3)-t]<0.                                    \tag{5}
\]
After setting \(t=13z'/25\), this polynomial of bidegree \((4,3)\) has nonnegative Bernstein coefficients on eight subrectangles of the unit square in \((M,z')\). The checker gives each subdivision with rational coefficients. This contradicts (5) and proves \(|\tau|<1\). [Exact polynomial and two-sided native checks](https://github.com/JamesBrofos/5d-vacuum-black-holes/blob/research-record/scripts/ring_split_first_time.py)

Finally the two-corner Schur estimate gives \(\tau^2>z^2\) and \(\tau^2\ge1+1/(P-1)-P/r\), so \(P>2\). The three-axis contraction at the two horizon endpoints implies \(|c-z|<|z|\) for the second finite generator \((c,1)\), oriented by its unimodular corner with \(A=R\). In particular \(PdY-s^2-rl(l+h)=(dP-lr)(l+h)+s(dP-s)>0\) by pressure monotonicity. This contraction holds for all remote ordinary nodes, since the horizon weight \((d-i)(Y-i)\) is nonnegative off the horizon. Thus \(|c|=1,\ cz>1/2\). [Three-axis contraction](https://github.com/JamesBrofos/5d-vacuum-black-holes/blob/research-record/notes/ring-finite-axis-spin.md) The two balanced four-rod controls have only one ordinary corner. The original-matrix checker tests the actual mixed identities and costs on rotating seven-rod data, rotating eight-rod data with positive additional ordinary masses on **both** sides, and an exact ten-rod static diagram. [Lean signed split control](../lean/VacuumBlackHoles/SplitRingWitness.lean) · [Balanced two-spin control](../lean/VacuumBlackHoles/TwoSpinRingWitness.lean)

Independent native recomputation covered the two shifted row values, both signed spin moments, and the zeroth and first return moments, including on a third, nine-rod chart of nonzero horizon index. A separate exact subdivision checked 5,120 coefficients of the scalar polynomial; all were nonnegative.
