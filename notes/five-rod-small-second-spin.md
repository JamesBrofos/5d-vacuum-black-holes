# A uniform small-second-spin obstruction at finite positive lengths

**Exact computation and limiting argument, independently reviewed.** Fix an integer lens winding `|n| ≥ 2` and a compact set of length triples \((h,d,e)=(\lambda_H,\lambda_D,\lambda_E)\) in the positive octant. On the symmetric five-rod data with the lower spatial gauges and strict axis endpoint signs, there is a constant \(c>0\), depending only on the winding and the compact set, such that
\[
 \max\bigl(|j_2\omega_1|,|j_2\omega_2|,|j_2 f_0^L|,
               |b_{DE}|,|b_{ER}|\bigr)\ge c .
\]
Here \(f_0^L=\omega_2-f_0^D-f_0^E\). In particular, if the velocities and \(f_0^L\) are bounded, sufficiently small \(|j_2|\) excludes simultaneous balance with a uniform positive margin in at least one relative gap. The theorem permits unbounded spatial jumps, \(j_1\), and individual time jumps. It gives no numerical value of \(c\). The two gaps compare the adjacent residues as in (19), (36) of the 2021 paper. [Spatial corner equations](five-rod-joint-identity.md) · [Positive-winding certificate](five-rod-positive-winding.md) · [Negative-winding certificate](five-rod-nonpositive-winding.md)

## The lower spatial gauge with both spins

Put \(x=f_1^D,t=f_1^E,S=d+e,Y=h+d,Z=h+S\). Write \(D=(n,1),E=(n-1,1),R=(1,0)\) as rows and use the spatial block \(M(y)\), column \(p(y)\), and scalar \(U\) defined in the [corner products](five-rod-joint-identity.md). At the lower endpoint of D, the remaining forward E transfer acts on spatial rows by \(T=I-c_E E/S\), where \(c_E=(-t,e+(n-1)t)^T\). The last row of the lower D inverse has residue \(D\) in the doubled coordinate \(y\). The two requisite rows of the upper D inverse, including the overall minus sign in (119), are \(D/d\) and \(R+(x/d)D\). Thus (106), (119), (143)–(147) of the 2020 paper give
\[
 2r_D^- = DM(h)[(D/d)T]^T,\qquad G_D=DM(h)[(R+(x/d)D)T]^T .
\]
Here \(G_D\) is the doubled-coordinate lower spatial gauge. If \(L=dt+(d+t)x\), the linear combination of the two rows with coefficients \((d+t,-L)\), in gauge-residue order, is \([(d+t)R-tD]T=dR\). Since the first column of \(M(h)\) is \(S p(h)\), this yields the off-shell identity
\[
 2h Lr_D^- = h(d+t)G_D-dS[n+j_2(\omega_1-n\omega_2)] .
\]
On gauged data with \(r_D^->0\), the sign of \(L\) is therefore opposite to that of the rotation factor in (28) of the four-rod paper. The [exact check](https://github.com/JamesBrofos/5d-vacuum-black-holes/blob/research-record/scripts/five_rod_small_second_spin.py) verifies both contractions against the original five-rod matrices as rational identities.

## Compactness of the variables entering the spatial equations

Suppose the displayed maximum tends to zero along a sequence. Pass to a subsequence on which \((h,d,e)\) converges in the given compact set. Write
\[
 \alpha=j_2\omega_1,\quad\beta=j_2\omega_2,\quad\gamma=j_2 f_0^L,
 \qquad r=2r_E^-,\quad u=2r_R^- .
\]
The two residue products and the relative-gap formulas give \(r\to\sqrt{1+1/d_0}\), \(u\to\sqrt{1+1/S_0}\), both positive. Here and below subscript zero denotes a limit. Since \(j_1\omega_1=1-h-\beta\), the three vectors \(p(y)\) at \(y=h,Y,Z\) converge to \(((y_0+1-h_0)/y_0,0)^T\). In particular \(D p(Y),D p(Z)\) have nonzero limits for \(n\ne0\).

Put \(X=d+x\), \(Q_Y=(X/d)Dp(Y)-Ep(Y)\), \(Q_Z=(X/S)Dp(Z)-Ep(Z)\). The two gauges in the corner product note imply
\[
 r[u-(e/S)Dp(Z)]=(r-Q_Y)Q_Z,\qquad tr=eQ_Y.
\]
If \(X\) were unbounded, on a subsequence with \(|X|\to\infty\) division of the first identity by \(X^2\) would give zero on the left and the nonzero limit \(-Dp(Y)_0Dp(Z)_0/(d_0S_0)\) on the right. Thus \(x\) is bounded. The second identity then bounds \(t\). Pass to finite limits of both. Consequently \(H_1=nd+(n-1)e+(n^2-1)x+n(n-2)t\) is bounded. The definition of \(U\) gives
\[
 j_2 U=-\gamma-\alpha H_1+(1-h-\beta)\beta+\alpha^2\longrightarrow0.
\]

Write \(\nu=(R+(t/e)E)(I-c_DD/S)\), with \(c_D=(-x,d+nx)^T\). Both components of \(\nu\) converge. Since \(u=\nu p(Z)\) has a positive limit and \(p(Z)_0=((S_0+1)/Z_0,0)^T\), the first component \(\nu_1\) has a strictly positive limit. At the outer corner put \(q=M(Z)(0,1)^T\). The second component \(q_2=Z+\beta-j_2 U/Z\) converges to \(Z_0\). The outer skew equation \(\nu q=0\) gives a finite limit for \(q_1=-\nu_2 q_2/\nu_1\). Hence \(j_1 U=Z(H_1-\alpha-q_1)\) also converges, say to \(\xi\).

At all three endpoints the limiting spatial block is exactly the singly spinning block with lengths \((h_0,d_0,e_0)\), jumps \((x_0,t_0)\) and the scalar \(K=\xi+(1-h_0)(H_1)_0\) from the singly spinning certificates. Indeed its columns are \((Z_0-y_0)((y_0+1-h_0)/y_0,0)^T\) and \(((H_1)_0-\xi/y_0,y_0)^T\). The four corner contractions, lower E gauge, outer skew and both lower D contractions consequently converge to their exact single-spin expressions. The limits give both balances, \(r_E^-,r_R^->0\), and \(G_D=0\). The limit of \(r_D^-\) is nonnegative by continuity of the lower D contraction. The cofactor above gives \(2h_0L_0(r_D^-)_0=-d_0S_0 n\ne0\), so this residue is strictly positive. These are precisely the scalar identities and signs excluded by the positive and negative singly spinning certificates. Those proofs eliminate \(K\) as a real scalar and require no time equation on the limiting data. This contradiction proves the uniform bound.

## Controls and numerical test

At \(n=2,h=d=e=1,x=-1/2,t=0\) take both spins, velocities and time jumps zero. All gauges and skew entries vanish and all eight signs hold. The cofactor gives \(L=-1/2,r_D^-=4\). This is the existing Lean witness for signed spectral data. At \(n=3\) the previously verified local inner-balanced family includes points with both spins nonzero and bounded velocities, lying in compact positive length boxes. [Lean witness](../lean/VacuumBlackHoles/FiveRodCornerControls.lean) · [Two nonzero spins](five-rod-two-spin-branches.md)

At winding zero the fully signed static point \(d=1/6,e=1/2,h=1,x=-1/12,t=1/6\) has \(L=0,r_D^-=3/2\). Both limiting projections used to bound \(x\) vanish there. On the exact winding-zero inner-balanced extremal family both relative gaps and all three projected spin products tend to zero. On the winding-one extremal families they do so on both balance surfaces. Their length triples approach the boundary. At the winding-zero balanced four-rod ring the surviving corner matches exactly, and the E rod has zero length. [Zero-winding extremal control](five-rod-zero-extremal.md) · [Ring control](five-rod-collision.md)

**Numerical.** For the 17,932 stored samples the on-shell cofactor residual divided by \(1+|dS[n+j_2(\omega_1-n\omega_2)]|\) was at most \(1.3\times10^{-7}\). In the box \(1/20\le h,d,e\le20\) with all three spin products at most \(1/20\) in absolute value, the minimum of the larger absolute relative gap was .88088, .61656, .79992, .88239 and .92260 at windings −2, 2, 3, 4 and −3 respectively. These sample minima do not estimate a proved value of \(c\). [Survey data](five-rod-surface-map.md)
