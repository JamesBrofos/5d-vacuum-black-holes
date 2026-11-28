# Recovering spectral symmetry from the finite lower gauges

**Hand argument for review.** In the mass-normalized LT transfer system let all finite rod lengths be positive, let each finite rod have zero lower potential, and impose the normalized exterior potentials from (207), (212)–(214). Rods can lie on either side of the single horizon. No balance or signature condition is needed for this lemma. In doubled spectral coordinate \(y\), the following conditions are equivalent.

* The unadapted product \(C Q(y)\) is symmetric at every non-node.
* The residue of the native matrix at the lower end of every finite rod has zero entries in its last row against its first two columns. These are the two undivided lower-gauge equations per finite rod, including the horizon.

Here \(C=\mathrm{diag}(-1,1,-1)\), \(Q=\prod_{i=0}^{k-1} P_i\) and \(P_i=X_i^{-1} X_{i+1}\) is the transition at the node \(z_i\). Translate \(z_0=0\), denote \(z_{k-1}=Z\). All statements refer to the original matrices in LT (106), (119), (143)–(147). [Transfer normalization and collected factors](general-corner-products.md)

**Transfer to the lower native frame.** Put \(N=Q^{-1}C\), the inverse of \(CQ\). At the node \(z_i\) write \(Q=U P_i V\), so \(U,V\) and their inverses are analytic and invertible there. Let \(S=L_{i+1}^{-1}\) take the unadapted rows to the lower rod's own frame. The entire native rational matrix of that rod is
\[
           F_{i+1}=-S V N V^T S^T .
\]
Indeed \(VQ^{-1}=P_i^{-1}U^{-1}\), giving the native expression on the right of the junction. Thus its lower residue is symmetric exactly when the residue of \(N\) there is symmetric. At the pole of \(X_{i+1}^{-1}\) the image, in its native frame, is spanned by \((f_0^{i+1,-},f_1^{i+1,-},1)^T\). At a *finite* rod its lower potential is zero, so this residue has only its last row possibly nonzero. Its symmetry is precisely vanishing of the two unevaluated lower equations. This also proves necessity directly and permits a zero residue.

**The right semi-infinite rod.** The preceding test covers every pole except \(Z\). To recover the final pole, let \(D=\sum_j B_j\) over finite rods with \(B_j\) as in the collected-transfer formula. Put \(b=f_0^L=D_{02},\ c=f_1^L=D_{12},\ a=f_0^R=-D_{01},\ e=f_1^R=-D_{21}\). The exterior expansion is
\[
 N=\begin{pmatrix}-1&a/(y-Z)&0\\0&1/(y-Z)&0\\0&e/(y-Z)&-1\end{pmatrix}
    \left[I-D/y+O(y^{-2})\right]
    \begin{pmatrix}1&0&-b\\0&-1&-c\\0&0&-y\end{pmatrix}.
\]
The center factor is the reverse product of \(I-B_j/(y-x_j)\) at the lower nodes \(x_j\). The only growing entry is diagonal. The constant off-diagonal part vanishes because \(b=D_{02}\). The coefficients of \(y^{-1}\) in \(N_{01},N_{10},N_{12},N_{21}\) are respectively \(-D_{01}-a,0,D_{12}-c,-D_{21}-e\), all zero. The coefficient in the 02 skew entry can be nonzero off shell. All poles are simple by distinctness of the junctions.

Suppose the finite lower gauges vanish. The skew matrix \(N-N^T\) therefore has zero polynomial part and at most one simple pole. Its 01 and 12 entries have zero coefficient at infinity and thus vanish identically. The last residue has image contained in the line spanned by \((a,1,e)^T\) in the unadapted exterior basis, since the final leftmost factor is \(X_R^{-1}\). Write it as \((a,1,e)^T u^T\). The other two skew entries give \(u_0=au_1\) and \(u_2=eu_1\), so the 02 skew also vanishes. This proves symmetry of \(N\), and hence of \(CQ\), everywhere off the nodes.

This reduces signed-solution *verification* to a square gauge problem on a fixed length and spin chart, followed by native sign tests. It does not identify conical balance. The exact two-spin four-rod ring and off-shell marked six- and seven-rod layouts are checked by the [native residue script](https://github.com/JamesBrofos/5d-vacuum-black-holes/blob/research-record/scripts/ring_inverse_gauge_check.py). The latter also test a sample whose 02 skew coefficient at infinity is nonzero.

A fresh review checked the inverse-product congruence, the last residue pivot, and the need for all four exterior normalizations. The proof includes zero residues. For interval continuation, uniqueness refers to the square system with the lengths, positive horizon length and spin ratio fixed, in a nonzero primary spin chart. The exact implication then gives symmetry throughout the spectral line. The two-spin native ring supplies a signed, balanced control. [Lean witness](../lean/VacuumBlackHoles/TwoSpinRingWitness.lean)
