# Matrix hypotheses for the all-winding singly spinning theorem

**Exact computation.** The all-integer implication with precisely the assumptions of `windingOne_no_joint_balance` is false. There are positive-length data at winding two with \(j_2=0\), \(r_E^-,r_R^->0\), both lower spatial gauges zero, both required spectral skew entries zero, and simultaneous balance. The lower D residue has the wrong sign. Keeping its necessary strict sign at \(n\ge2\) permits the positive-winding certificate to be used. [Positive windings](five-rod-positive-winding.md) · [Nonpositive windings](five-rod-nonpositive-winding.md)

## Exact counterexample to the two-sign statement

Take \(w=\sqrt{55}\) in the positive embedding. Put \(n=2\), \(j_1=1\), \(j_2=\omega_2=0\), and
\[
 d=\frac{4(28w+55)}{495},\quad e=\frac{32w+275}{165},\quad
 h=\frac{77-4w}{110},\quad \omega_1=1-h.
\]
The finite potentials are
\[
 f^D=\left(\frac{255262w+1746175}{178200},\frac{77-58w}{660}\right),\qquad
 f^E=\left(\frac{44977w+358069}{29700},\frac e2\right).
\]
Substitution in the common-endpoint matrices of Lucietti and Tomlinson (2020), (106), (119), (143)–(147), gives vanishing \(G_D,G_E,S_{4,02},S_{4,12}\). In the units and signs of (19), (36) in the 2021 paper,
\[
 -r_D^+=r_E^-=\frac{2w+7}{36},\qquad
 -r_E^+=r_R^-=\frac{2w+13}{51},\qquad
 r_D^-=-\frac{320(2w+13)}{459},\qquad r_L^+=\frac{10w-73}{19}.
\]
Both gaps vanish. Bounds \(741/100<w<742/100\) follow by integer squaring and verify all stated signs and the positivity of the three lengths. Full spectral symmetry also fails here. For example, \(S_{1,12}=(658w+4411)/990\). These data check the sharp distinction between the named Lean hypotheses and the additional sign actually used by the old proof. [Direct calculation in the quadratic field](https://github.com/JamesBrofos/5d-vacuum-black-holes/blob/research-record/scripts/five_rod_two_sign_control.py)

## Reduction using only the named matrix entries

Write \(s=d+e, Y=h+d, Z=Y+e, x=f_1^D, t=f_1^E, u=d+nx, z=t/e\) and
\[
 P=nd+(n-1)e+(n^2-1)x+n(n-2)t,\qquad
 K=j_1(f_0^D+f_0^E-h\omega_2).
\]
Set \(q_Y=((d+1)P-K)/Y, q_Z=((s+1)P-K)/Z\), \(T=q_Y+(n-1)e(d+1)/Y\), \(N=e+u(1-z)+(n-1)t\), \(N_2=x(1-z)+t\). Let \(I=2r_E^-, J=-2r_D^+, I'=2r_R^-, J'=-2r_E^+\). Multiplying the three-dimensional matrices with \(j_2=0\) gives
\[
 de I=-uT-xY,\quad de J=ne^2(d+1)/Y+t(nT+Y),\quad
 I'=(s+1)N/(sZ),\quad es J'=((n-1)e-u)q_Z+(e-x)Z,
\]
\[
 G_E=tI-eu(d+1)/(dY),\qquad
 j_1S_{4,02}-(s+1)S_{4,12}=Nq_Z+N_2Z .
\]
The lower \(D\) gauge numerator \(dhsG_D\) is the polynomial in the [nonpositive-winding script](https://github.com/JamesBrofos/5d-vacuum-black-holes/blob/research-record/scripts/five_rod_winding_elimination.py). Also
\[
 2h[dt+(d+t)x]r_D^- + dns=h(d+t)G_D .
\]
The matrix expansion uses \(h=1-j_1\omega_1\) and divides only by nonzero lengths. The last-pole combination also holds at \(j_1=0\).

For the inner product, subtract \((d+1)/d\) from \(IJ\). The result is \(G_E(nT+Y)/(de)\). For the outer product, subtract \((s+1)/s\) from \(I'J'\). The result is \((Nq_Z+N_2Z)(s+1)((n-1)e-u)/(Zes^2)\). The two lower gauges and two last-pole skew hypotheses therefore supply the two residue products, the spatial skew equation and the two spatial gauges used in the earlier arguments. On joint balance take \(a=1/I, b=1/I'\). The products and signs give \(a^2=d/(1+d)\), \(b^2=s/(1+s)\) and \(0<a<b<1\). This is the bridge from the original matrices for the nonpositive certificate, and for the positive certificate once \(r_D^->0\) is included.

At \(n=2,d=e=h=1,x=-1/2,t=0\), all spins, velocities and time jumps zero give both gauges, full symmetry and \(r_D^-=4,r_E^-=1/2,r_R^-=1/4\); this witnesses the strengthened hypotheses. At \(n=0\) and positive lengths the independent zero-winding elimination still applies. At \(n=0,e=0\) the balanced four-rod ring has \(a=b\) and the surviving corner balances. [Lean positive-length witness](../lean/VacuumBlackHoles/FiveRodCornerControls.lean) · [Reduced ring control](five-rod-collision.md)

## Exact integer replay of large coefficient tables

A compact way to check an identity in three polynomial variables uses only natural arithmetic and univariate digit uniqueness. Split a signed integer arithmetic expression into the difference of two expressions with nonnegative coefficients by distributing signs at each product. For \(p,q\in\mathbb N[X]\) and \(B\ge2\), if \(p(1),q(1)<B\), their coefficients are base-\(B\) digits. Thus \(p(B)=q(B)\) implies \(p=q\), by successive quotient and remainder by \(B\).

Apply the same argument iteratively to nested univariate polynomials. Choose \(B_1\) larger than the sum of both unsigned parts at \((1,1,1)\), then \(B_2\) larger than that sum at \((B_1,1,1)\), then \(B_3\) larger than it at \((B_1,B_2,1)\). Equality at \((B_1,B_2,B_3)\) first determines the coefficients in the third variable evaluated at \((B_1,B_2)\). To decode the next digit, the sum of the coefficients of \([X_3^i]p(B_1,X_2,X_3)\) in \(X_2\) is at most \(p(B_1,1,1)<B_2\). For the final digit the corresponding bound is \(p(1,1,1)<B_1\), and the same bounds hold for \(q\). Repeating the argument in the second and first variables proves the original formal identity. The same induction handles a fourth variable. This is an integer identity check with an explicit coefficient bound. Without that bound the conclusion fails, for example \(X=B\) at the single input \(B\).

The signed hypotheses also hold inside the negative-winding range. At \(n=-1\) set all spins, velocities and time jumps to zero and take
\[
 (d,e,x,t)=(1/25,\,2/5,\,-1/75,\,1/10).
\]
The six lower gauge entries and all twelve spectral skew residues vanish. The eight endpoint residues, in rod order, are
\[
 (-16/39,\,-1/2,\,1/2,\,33/8,\,-39/16,\,8/3,\,-3,\,3/11).
\]
Thus all eight strict signs hold. The inner and outer raw gaps are \(-11/48\) and \(30/11\). These values follow by direct rational substitution in the original three-dimensional matrices.

For negative winding, form the eleven columns \(P,zP,z^2P,z^3P,Q,zQ,\ldots,z^6Q\), with rows indexed by the powers of \(z\). Delete the constant row. The signed maximal minor obtained by deleting column \(j\), with sign \((-1)^j\) and zero-based indices, is coefficient \(j\) of the Bézout pair. The first four minors form the coefficients of \(A\), and the remaining seven form the coefficients of \(B\). The constant coefficient of \(AP+BQ\) equals the resultant of the ordered pair, and the other ten coefficients vanish. In the variable order \(a,b,m\), the common digit bases are \(2^{89},2^{3884},2^{149662}\). The factorized constant coefficient retains all sixteen factors. Direct FLINT expansion gives 243,489 monomials in these eleven minors. The zero-winding matrix has five columns and polynomial degrees two and three, with 663 monomials in its five minors. Both expansions give the conventional resultant of the ordered pair exactly. [Negative Bézout identity](https://github.com/JamesBrofos/5d-vacuum-black-holes/blob/research-record/lean/BlackLens/FiveRodNegativeElimination.lean) · [Direct calculation of both cofactor pairs](https://github.com/JamesBrofos/5d-vacuum-black-holes/blob/research-record/scripts/five_rod_winding_cofactors.py)

The resulting integer theorem uses \(r_E^-,r_R^->0\) for every winding and assumes \(r_D^->0\) conditionally at \(n\ge2\). The zero and negative branches use the two spatial lower gauges and the two retained last-pole skew entries. The same Lean module proves the negation of the literal two-sign integer statement from the winding-two witness. [Integer theorem and disproof](https://github.com/JamesBrofos/5d-vacuum-black-holes/blob/research-record/lean/BlackLens/FiveRodAllWinding.lean) · [Nonpositive-winding matrix witnesses](https://github.com/JamesBrofos/5d-vacuum-black-holes/blob/research-record/lean/BlackLens/FiveRodWindingExamples.lean)
