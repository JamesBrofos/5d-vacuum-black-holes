# The outer relative gap at a nonextremal double collapse

**Exact computation and limit argument.** Suppose a signed, spectrally symmetric five-rod sequence at fixed winding has both finite lengths and all four finite jumps tending to zero. Suppose its remaining parameters converge to nondegenerate Myers–Perry data in the physical chart \(|w|,|v|<1\):
\[
 w=(\omega_1)_0,\quad v=(\omega_2)_0,\quad
 (j_1)_0=\frac{w(1-v^2)}{1-w^2v^2},\qquad
 (j_2)_0=\frac{v(1-w^2)}{1-w^2v^2}.
\]
Write \(s=d+e\). The outer lower residue \(r_R^-\) stays bounded, \(b_{ER}=1-O(s)\), and \(B_{ER}\to+\infty\). The rod lengths may shrink at different rates, and both spins may vary. [Corner contractions](five-rod-joint-identity.md) · [Physical chart, 2020 paper §5.5 (243), (244), (247)](../references/lucietti-tomlinson-2020/paper.pdf) · [Exact limit matrix](https://github.com/JamesBrofos/5d-vacuum-black-holes/blob/research-record/scripts/five_rod_double_collapse.py)

Let \(Y=h+d, Z=h+s, X=d+x, x=f_1^D, t=f_1^E\), and use the rows \(D,E,R\) and the block \(M\) from the corner identities. The limit of \(M(Y)\) and \(M(Z)\) is \(\operatorname{diag}(0,c)\), with \(c=(1-w^2)/(1-v^2)>0\). For \(q=M(Z)(0,1)^T\), both \(Eq,Dq\) thus tend to \(c\). Also \(Rp(h_0)=1/(1-w^2)>0\) and \(sP(s)\to1/(1-v^2)>0\). These follow by direct rational substitution. Set \(r=2r_E^->0, u=2r_R^->0\). The outer product and the upper E contraction give
\[
 Eq-(X/s)Dq=eP(s)/u.
\]
If \(u\) were unbounded, pass to a subsequence with \(u\to\infty\). Since \(e\le s\), the right side tends to zero, and \(X/s\to1\). On the other hand, the inner lower contraction and its strict sign give
\[
 0<er=-RM(Y)E^T-(x/d)DM(Y)E^T.
\]
The two matrix coefficients on the right tend respectively to zero and \(c>0\), hence \(\limsup x/d\le0\). Eventually \(X/s>0\), so \(X/d\ge X/s\to1\). It follows that \(X/d\to1\), as well as \(X/s\to1\).

Write \(Q_Y=(X/d)Dp(Y)-Ep(Y)\) and \(Q_Z=(X/s)Dp(Z)-Ep(Z)\). Both now tend to the same strictly positive limit \(Rp(h_0)\). But the two coupled spatial gauges give
\[
 u=(e/s)Dp(Z)+Q_Z-Q_YQ_Z/r .
\]
The last term is nonpositive eventually and the first two are bounded. This contradicts \(u\to\infty\). Thus \(u\) stays bounded along the original sequence. From the product,
\[
 1-b_{ER}=2u^2/[P(s)+u^2]=O(s),\qquad
 B_{ER}=[P(s)-u^2]/(2u)\longrightarrow+\infty.
\]

The argument holds at winding zero and in particular at the two-spin control \((w,v)=(1/3,-1/2)\), with \(h_0=24/35, c=32/27\). The balanced ring has a surviving finite rod and lies outside this double-collapse limit. At the winding-zero and winding-one extremal families the horizon length also tends to zero. The matrix coefficients used above require a strictly positive limiting horizon length. [Double deletion and physical control](five-rod-system.md) · [Zero-winding extremal family](five-rod-zero-extremal.md)

An exact positive-length family approaches the static Myers–Perry control. For integer \(n\ge2\) take \(N=n(n-1), u_0>0, e=u_0/(N-u_0^2), d=u_0e, x=-d/n, t=0\), with all spin and time parameters zero. As \(u_0\downarrow0\), the actual endpoint formulas give \(2r_R^-=1/(1+u_0)\to1\) and \(b_{ER}\to1\) at positive horizon length. [Signed static family](five-rod-static.md)

**Sharp constants.** Put \(p_*=1/(1-w^2)\), so \(sP(s)\to cp_*\). In fact
\[
 \limsup 2r_R^-\le p_*,\quad
 \liminf s B_{ER}\ge c/2,\quad
 \limsup (1-b_{ER})/s\le 2p_*/c .
\]
If \(u\ge p_*+\epsilon\) on a subsequence, pass to a further subsequence where \(e/s\to a\). The outer identity gives \(X/s=Eq/Dq-(e/s)sP(s)/(uDq)\), so \(\liminf X/s\ge1-a p_* /(p_*+\epsilon)\). But \(X/s=(1-e/s)(1+x/d)\) and the inner sign bound give \(\limsup X/s\le1-a\). Thus \(a=0\), both \(X/s,X/d\to1\) and both \(Q\)'s tend to \(p_*>0\). The coupling then gives \(\limsup u\le p_*\), a contradiction. The remaining inequalities follow by substituting this bound into the two gap formulas. For the static family above, \(2r_R^-\to1, sB_{ER}\to1/2\), and \((1-b_{ER})/s\to2\), attaining all three constants.
