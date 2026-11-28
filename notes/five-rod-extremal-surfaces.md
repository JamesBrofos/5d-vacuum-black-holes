# Both balance surfaces at the extremal double collapse

Fix winding \(n=1\), second angular momentum \(j_2=0\) and \(s=\sqrt{\lambda_H}>0\). In the boundary chart \(\lambda_D=\lambda_H=s^2\), define the seven unknowns by
\[
 \lambda_E=bs^3,\quad j_1=1-cs^2,\quad
 \omega_1=(1-s^2)/j_1,\quad \omega_2=vs^2,
 \quad f_1^D=-s^2+Fs^3,\quad f_0^D=-f_1^D+Us^4,
 \quad f_1^E=Gs^3,\quad f_0^E=-f_1^E+Vs^4 .
\]
The branch common to both corner equations at leading order has
\[
 (v,c,U,V,F,G,b)=(1,1/2,-3/2,0,1,3/4,3/2).
\]
This chart shrinks the two finite axes and the horizon, sending \(j_1,\omega_1\) to 1 while their second components tend to 0. The two finite jumps vanish. Its \(s=0\) endpoint has zero horizon length. [Exact calculation](https://github.com/JamesBrofos/5d-vacuum-black-holes/blob/research-record/scripts/five_rod_extremal_surfaces.py)

## Two branches through the same limit

**Exact computation and the analytic implicit function theorem.** In the order \(L,H,D,E,R\), there is a positive-length, fully symmetric, full-signature branch for each choice \(B_{DE}=0\) and \(B_{ER}=0\), for all sufficiently small \(s>0\). On each branch the remaining raw gap tends to \(5/2\), and its relative gap is \(5s/2+O(s^2)\). Consequently the infimum of the magnitude of the other relative gap on each of the two surfaces at \(n=1\) is zero, already on the slice \(j_2=0\). This conclusion allows all positive length ratios, including \(e/h\to0\).

Let \(S_{i,ab}\) denote the \(ab\) entry of the skew part of the \(C_0Q\) residue at the \(i\)-th pole in the doubled spectral coordinate. Use the six entries
\[
 S_{1,02},\quad S_{2,01},\quad S_{2,02},\quad S_{3,02},\quad
 S_{1,02}-S_{1,12},\quad S_{3,02}-S_{3,12}.
\]
Divide the first four by \(s^2\), the last two by \(s^4\), and take \(sB_{DE}\) or \(sB_{ER}\) as the seventh equation. The script cancels the original rational fractions, substitutes the chart, and removes each common power of \(s\). The seven remaining denominators are nonzero at the displayed rational centre. The resulting numerator vector vanishes there. In coordinates \((v,c,U,V,F,G,b)\), its Jacobian determinant is \(-864\) for \(DE\) and \(864\) for \(ER\). Each system therefore gives its own real analytic branch. At \(s=0\) the first four equations give \(v=1,c=1/2,U=-3/2,V=0\) near this centre. The next two give \(F^2+2Fb=4\) and \((4-F^2)G=Fb^2\). The last equation gives \(F^2+FG+b^2=4\) on \(DE\), or \(F^2-FG+Fb+b^2=4\) on \(ER\).

The full-symmetry argument uses the rank-one pole residues of 2020 (143)–(147). The two exact identities \(\sum_i S_{i,02}=\sum_i S_{i,12}=0\) complete the fourth pole after the first three are symmetric. Indeed, at the four poles the pivot diagonal entries in the index order \(2,0,2,2\) have leading terms \(1,-1,s/4,s\). Thus each is nonzero for small positive \(s\). For a rank-one matrix with a nonzero diagonal pivot, the two symmetry conditions through that pivot give the third. The asymptotic polynomial part is symmetric by the five-rod construction. The open-rod and gauge interpretation is the one used for the earlier rotating certificate. [Matrix and asymptotic equations](five-rod-system.md) · [Rank-one recovery](five-rod-rotating-corner.md)

For either branch the first nonzero terms of the eight endpoint residues in axis order are
\[
 -\tfrac12,\quad-\tfrac12s^2,\quad\tfrac12,\quad \tfrac1{2s^2},
 \quad-\tfrac1{2s},\quad\tfrac1{2s},\quad-\tfrac1{2s},\quad\tfrac1{2s}.
\]
The first derivatives of \((v,c,U,V,F,G,b)\) are \((-7/4,-5/4,5/4,15/8,-2,-5/2,-2)\) on \(DE\) and \((-7/4,-5/4,5/4,15/8,-9/2,5/8,17/4)\) on \(ER\). Substitution into the unbalanced gap gives \(5/2+O(s)\) on both. The sum of the magnitudes of the two incident residues is \(s^{-1}+O(1)\), giving the stated relative asymptotics. Since a magnitude is nonnegative, these approaching families suffice to give each infimum.

The signed determinant numerators from (17)–(18) are cubics in the same affine or compactified rod coordinates as the earlier single-corner certificate. Their four Bernstein coefficients have the following leading terms on both branches. Thus all five cubics are strictly positive throughout the corresponding open rods for all sufficiently small positive \(s\), including the compactified half-lines. The reported terms come from exact truncated rational series with propagated precision. The script recursively solves the implicit equations for the Taylor coefficients by the same nonsingular rational Jacobian. [Compactification and determinant signs](five-rod-corners.md)

| Rod | Four leading Bernstein coefficients, in order |
| --- | --- |
| \(L\) | \(4s^6,\ (8/3)s^4,\ (5/3)s^2,\ 1\) |
| \(H\) | \(4s^8,\ (4/3)s^6,\ (4/3)s^6,\ s^6\) |
| \(D\) | \(s^4,\ s^4/3,\ (4/3)s^5,\ 3s^6\) |
| \(E\) | \(3s^6,\ 3s^6,\ 3s^6,\ 3s^6\) |
| \(R\) | \(3s^6,\ (4/3)s^3,\ 1/3,\ 1\) |

Substituting the same two analytic jets into the winding-zero matrices gives \(S_{2,01}=-s^2+O(s^3)\) on both, so their full symmetry is specific to winding one. The formal chart collapses \(D,E,H\) at the same endpoint. The single-collapse control at \(n=0\) is the nondegenerate four-rod balanced ring obtained by deleting \(E\), with \(h=3/7,d=9/7,j_1=8/7,\omega_1=1/2\). Its poles and length scales differ from this triple merger. The angular data at the present boundary, \(j_1=\omega_1=1,j_2=\omega_2=0\), are the extremal singly spinning Myers–Perry limiting data in the common normalization. Exact double-deletion identities for noncoincident spectral parameters identify the surviving rod products when the finite jumps vanish. No regular nondegenerate horizon occurs at \(s=0\). [Collapse controls](five-rod-system.md)

## A finite point below the discovery threshold

**Rational interval computation.** At \(s=10^{-9}\), the inner-balanced branch has all eight endpoint signs, full matrix symmetry, and both relative gaps below \(10^{-8}\) in magnitude. Nevertheless \(2.49<B_{ER}<2.51\). The outer-balanced branch has the corresponding finite-point test with the corners exchanged. The large corner residues make the relative residual small. The data therefore require certification of the raw balance equations at a threshold hit. [Interval code](https://github.com/JamesBrofos/5d-vacuum-black-holes/blob/research-record/scripts/five_rod_extremal_point.py) · [High-precision continuation](https://github.com/JamesBrofos/5d-vacuum-black-holes/blob/research-record/data/five-rod-surfaces/extremal.csv)

The interval verifier takes the radius \(2^{-490}\) about the root approximation rounded down to a dyadic grid of spacing \(2^{-650}\) in the seven chart variables. It evaluates the numerators, their Jacobian and a dyadic approximate inverse by outward-rounded rational interval arithmetic with denominator \(2^{1024}\). The row sums of \(I-AP'\) are each below \(1/1000\); the verified Newton correction and that row bound take the box strictly into itself. The same bound implies \(AP'\) is invertible throughout the box, hence the square matrix \(A\) is invertible. The contraction gives a root of the seven numerator equations. All normalizing denominators and four rank-one pivots exclude zero. Direct interval evaluation on the reconstructed physical matrices gives the eight strict signs, twenty strictly positive signed Bernstein coefficients, and the stated positive interval for the other raw gap. The numerical survey's relative coefficient margin is inconclusive at this scale, since some positive coefficients are many orders smaller than their neighbours. The interval signs prove positivity on the entire five rods.
