# A certified rotating solution of one five-rod corner equation

**Exact computation with rational intervals.** Take the same-side rod family at \(n=1\), with \(\lambda_D=1/100\), \(\lambda_E=9/7\) and \(j_2=0\). The [matrix equations](five-rod-system.md) admit a rotating point with \(B_{ER}=0\), \(152<B_{DE}<153\), the eight required endpoint signs, and the required determinant signs on all five open rods. The inner corner violates balance. The proof certifies the point identified in the [numerical search](five-rod-search.md). [Rational interval calculation](https://github.com/JamesBrofos/5d-vacuum-black-holes/blob/research-record/scripts/five_rod_rotating_corner.py)

Write the seven unknowns in the order \(q=(j_1,\omega_1,\omega_2,f_0^D,f_1^D,f_0^E,f_1^E)\). Their approximate values are
\[
 (1.15245164201315,\ 0.507016136701528,\ 0.000297654297123280,\
 0.00501479917246553,\ -0.00998970986256440,\ -0.00471714487534225,\ 0.00949064468143941).
\]
The exact enclosing box has radius \(10^{-22}\) in each coordinate. The script gives its rational centre in full.

## Seven equations imply the full matrix system on the box

For each of the four poles \(Z_i=2z_i\), define \(R_i=\mathrm{Res}_{y=Z_i}(C_0Q(y))\), \(S_i=R_i-R_i^T\), using coordinate indices \(0,1,2\). The two polynomial identities \(\sum_i S_{i,02}=\sum_i S_{i,12}=0\) follow by putting the four explicit residues over a common denominator. The script checks both identically in all seven unknowns. Every \(R_i\) has rank at most one from the rank-one pole formula, since the other three endpoint factors are nonsingular at \(Z_i\).

Use six scalar conditions: \(S_{1,02}=S_{1,12}=0\), \(S_{2,01}=S_{2,02}=0\), and \(S_{3,02}=S_{3,12}=0\). The two sum identities then supply the conditions through index 2 at the fourth pole, once \(S_{2,12}=0\) is recovered. To justify that recovery, rational intervals show that the diagonal pivot entries of \(R_1,R_2,R_3,R_4\) at indices \(2,0,2,2\), respectively, exclude zero. In a rank-one matrix with \(R_{pp}\ne0\), the identity \(R_{ab}=R_{ap}R_{pb}/R_{pp}\) shows that symmetry through index \(p\) implies symmetry of the whole matrix. Applying it first to poles 1–3 and then to pole 4 proves all twelve symmetry conditions. The polynomial part at infinity is symmetric by the [asymptotic equations](five-rod-system.md). The eight strict endpoint signs established below give nonzero diagonal residues. Hence the finite potentials satisfy both endpoint conditions by the 2020 consistency proposition. To check the time Ernst charges explicitly, let \(R=I+S/y+O(y^{-2})\) be the product of the three finite-rod transfers. With symmetry, the left time Ernst ratio can be evaluated as \(R_{20}/R_{22}\), the right as \(-(R^{-1})_{10}/(R^{-1})_{11}\). Their \(1/y\) coefficients are \(S_{20}=-j_2\) and \(S_{10}=-j_1\), since only the horizon transfer contributes to the first column of \(S\). [Lucietti and Tomlinson (2020), §3](https://arxiv.org/abs/2008.12761)

## Existence, sign and the remaining corner

Append \(B_{ER}=0\) as the seventh equation. Let \(P\) consist of the seven numerator polynomials after rational cancellation. All seven denominators are bounded away from zero on the box. If \(c\) is the box centre, form a rational matrix \(A\) by rounding down the entries of \(P'(c)^{-1}\) to 25 decimal places. Direct rational arithmetic gives \(\det A\ne0\). Let \(H_i\) bound the sum of absolute values in row \(i\) of \(I-AP'(q)\) over the box. With radius \(r=10^{-22}\), the calculation verifies for every \(i\)
\[
 H_i<1/1000,\qquad |(AP(c))_i|+rH_i<r.
\]
Thus \(q\mapsto q-AP(q)\) takes the closed box strictly into itself and is a contraction for the maximum norm. Its fixed point is a root of all seven equations since \(A\) is invertible. The measured upper bound on the maximum row sum is approximately \(4.34\times10^{-16}\); only the strict rational bound above is needed.

The full box gives \(\lambda_H>0\), all eight strict endpoint signs and \(152<B_{DE}<153\). The signed spectral determinant polynomial on each open rod has degree at most three as in the [static corner example](five-rod-corners.md). All twenty Bernstein coefficients have positive rational interval lower bounds, including those on the compactified semi-infinite rods. At this rotating point the outer corner residual is exactly zero while the inner one remains positive. At the separate \(n=3\) static point, the roles of the corners reverse. Removing \(D\) from this rod diagram gives the four-rod \(n=0\) structure. Separate boundary parameters give the known balanced ring. [Exact four-rod limit](five-rod-system.md)
