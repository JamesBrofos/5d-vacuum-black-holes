# Neither spin can balance both corners of a five-rod split ring

Consider signed symmetric Lucietti–Tomlinson data of order \(L,D,H,E,R\) with mass normalized as in (203)–(204) of the 2020 paper. Take the exterior vectors \(v_L=(0,1)\), \(v_R=(1,0)\), the finite axis vectors \(v_D=(1,a)\), \(v_E=(b,1)\), positive lengths \(d,h,e\), the lower endpoint gauges, and the eight strict endpoint signs. If \(a,b\) are nonzero integers, the two ordinary corners cannot both balance. For a ring the adjacent vectors are parallel, so \(ab=1\) and the theorem applies to either choice of signs. The angular momenta, rod lengths and ratio \(d/e\) are unrestricted within these assumptions.

Assume both balances, and write \(P=-2r_L^+=2r_D^-\), \(Q=-2r_E^+=2r_R^-\). Let \(Y=d+h\), \(W=e+h\), \(Z=d+h+e\), \(\beta=f_0^L\), \(\alpha=-f_0^R\), \(A=P\beta^2\), and \(B=Q\alpha^2\).

**1. The determinants at the two exterior corners force large time components.** The corner pressure formulas give \(P,Q>1\). The left corner determinant gives \((P-1)(1-P+A)\ge Pa^2\). Since \(a^2\ge1\),
\[
 A\ge (P-1)+1+\frac1{P-1}\ge3,
 \qquad \beta^2-1\ge\frac1{P(P-1)}>\frac1{P^2}.
\]
The same inequalities hold for \(B,Q,\alpha\). In particular \(A>P\) and \(B>Q\). The exact two-spin mass identity gives \(YA+WB\le 1-h\), hence \(Y,W<1/3\). [Energy, corner determinant and pressure formulas](five-rod-split-energy.md) · [Lean matrix inequalities](../lean/VacuumBlackHoles/SplitLatticeMatrices.lean)

**2. The shifted time row bounds the product \(PQ\) from above.** Write \(D_+=-2r_D^+>0\), \(f=f_0^D\). The shifted left time row evaluated at the left corner gives
\[
 1-\left(1-\frac{e}{ZQ}\right)\beta^2
 =Y(1-P^{-2})+hD_+ f^2/d.
\]
Moving \(Y\beta^2\) to the left gives
\[
 \left(\frac{e}{ZQ}-Y\right)\beta^2
   =(1-Y)(\beta^2-1)-Y/P^2+hD_+ f^2/d
   > (1-2Y)/P^2 >0 .
\]
Reflection exchanges \((e,Q,Y,\beta,P)\) with \((d,P,W,\alpha,Q)\). Therefore \(e/(ZQ)>Y\) and \(d/(ZP)>W\). Multiplying gives
\[
                       P Q < \frac{de}{Z^2YW}.
\]
This step uses the shifted row’s value at the corner as well as its first coefficient at infinity. [Shifted time identity and reflection](five-rod-split-lens.md) · [Lean lemma `shifted_time_identity`](../lean/VacuumBlackHoles/SplitLatticeMatrices.lean)

**3. The corner pressures bound the same product from below.** Dropping nonnegative spin squares from the two pressure formulas gives
\[
 dP^2\ge d+1+WB/Z>WQ/Z,\qquad
 eQ^2\ge e+1+YA/Z>YP/Z .
\]
Multiplying and dividing by \(PQ>0\) gives \(PQ>YW/(deZ^2)\). Comparing the two bounds would require \((YW)^2<(de)^2\). In fact \(YW-de=hZ>0\). This contradiction excludes joint balance at every positive horizon length, including all unequal-length near-extremal data. [Exact algebraic checks](https://github.com/JamesBrofos/5d-vacuum-black-holes/blob/research-record/scripts/split_ring_closure.py)

The two finite axes are essential. Deleting either one removes a corner and one of the shifted time inequalities. The balanced four-rod ring, with \(h=3/7\), has precisely one ordinary corner. The result is pointwise in positive lengths. It gives neither an extremal theorem at \(h=0\) nor a uniform positive lower bound on a conical defect. For both finite axes on the same side, the prior terminal obstruction excludes ring balance as well: ring topology forces the inner vector to coincide up to sign with the opposite exterior, and smoothness of its corner with the terminal finite rod forces the latter’s transverse slope to have absolute value one. Thus all smooth five-rod single-horizon ring diagrams are covered. [Four-rod balance control](general-exterior-equality.md) · [Same-side theorem](axis-corner-unimodular.md)
