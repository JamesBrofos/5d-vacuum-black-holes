# A collapsing balanced interior axis and seven-rod compactness

Suppose an interior finite axis of a one-sided signed native diagram has length \(b\to0\). Its immediate neighbors on both sides are ordinary axes. Take a subsequence on which their common limiting coordinate \(X>h\) stays away from every other node, and all native data stay bounded with both exterior neighbors of the collapsing axis of nonzero limiting length. Use fixed lattice frames; write the center generator as \(D\) and its right neighbor as \(U\). Smoothness at each of the two existing corners lets us orient the left neighbor as \(B=U+nD\) for some integer \(n\). On \(D\) choose \(U\) as its complementary direction. Assume the two collapsing corners balance, that the spatial normalized jump \(t=f_1^D/b\) is bounded, and that the limiting exterior time pressure at \(X\) is positive. Then every subsequential limit of \(t\) obeys
\[
                 1+t(t-n)=0,\qquad |n|\ge2 .
\]
Thus this isolated collapse cannot create a unimodular or a parallel junction. It does not exclude simultaneous collapse of a block of rods or an unbounded jump profile.

Let the two ordinary nodes be \(X_b,Y_b=X_b+b\). In the local frame of \(D\) the spatial rows of \(B,U\) are \((-1/(y-X_b),n)\) and \((-1/(y-Y_b),bt/(y-Y_b))\). Their determinant is \([n(y-X_b)-bt]/[(y-X_b)(y-Y_b)]\). The spatial determinant of the underlying local spectral form is the negative right exterior time pressure \(-P(y)\) for every non-node. This follows by primitive spatial changes of determinant one from the right end and the spatial cofactor. Therefore their two-row Gram determinant is exactly
\[
 -P(y)\left[\frac{n(y-X_b)-bt}{(y-X_b)(y-Y_b)}\right]^2 .
\]
This argument uses signed spectral symmetry on the original data. It does not need to infer endpoint gauges for an unidentified limiting spacetime. [Native pressure and physical angular-frame proof](general-corner-products.md)

Write \(p_b=\sqrt{P(X_b-h)},r_b=\sqrt{P(Y_b-h)}\) for the two balanced magnitudes, where in these length evaluations the horizon's lower coordinate is set to zero. At \(X_b\) the residue of \(M_{BB}\) is \(-p_b\); the residue of \(M_{UU}\) is \(p_b t^2\). At \(Y_b\) these residues are \(-r_b(n-t)^2,+r_b\), respectively. The mixed residue vanishes at both nodes because they lie between the two rows. The explicit same-side opposite-row projections follow by evaluating the displayed two local rows. As \(b\to0\), the two magnitudes tend to the same \(r>0\). Choose a fixed complex circle about \(X\) whose closed disk contains no remote node of any sufficiently late diagram. On its boundary all native transfer denominators are uniformly separated from zero. The fixed count, bounded frames, lengths and jumps give a uniform bound, and subsequence convergence there, for the original Gram entries. Subtract the two explicit local simple fractions. Each remainder is holomorphic inside the circle and bounded uniformly on its boundary, because both separated local residues are bounded. Cauchy’s integral formula gives holomorphic convergence on smaller disks, regardless of collisions among the remote nodes. The limiting diagonal residues at \(X\) therefore add, while the mixed entry is regular. The double-pole coefficient of the limiting two-row determinant is \(-r^2[1+(t-n)^2](1+t^2)\). The explicit spatial determinant gives \(-r^2n^2\) for the same coefficient. Comparing yields \([1+t(t-n)]^2=0\). [Exact local frame and residue checks](https://github.com/JamesBrofos/5d-vacuum-black-holes/blob/research-record/scripts/ring_collapsing_interior_axis.py)

## Seven fully balanced returning rods lie uniformly inside the positive-length region

Consider the two primitive seven-rod possibilities
\(L,H,L,C=L+cD,D=(1,1),E=L,R\), \(c\in\{-1,1\}\). Let \(d,a,b,e\) be the finite spatial lengths, \(x=d+a,s=x+b,S=s+e\). Let \(u=f_1^C/a\) and \(t=f_1^D/b\) in their complementary \(L\) frames, and \(p=\sqrt{P(x)}\). At exact full balance the lengths \(h,d,a,b,e\) all have uniform positive lower bounds. Every native parameter also stays bounded. The estimates here give existence of the lower bounds, without numerical endpoints.

Use the earlier [confluent-pole theorem](ring-first-confluent-pole.md) and [size and spin floors](ring-one-sided-size-spin.md): \(s,S,\gamma,T,\omega_1^2,T\kappa\) stay away from zero and \(S\) stays bounded. In particular \(q=\sqrt{P(S)}\) stays bounded. At \(C\)'s upper pole, the projected right weight is \(u^2/p\); the outstanding lower interpolation budget implies \(u^2<(h+x)p=W(x)\). Since \(xW(x)^2\) is increasing, \(a|u|<a\sqrt{W(s)}(s/x)^{1/4}=O(a^{3/4})\). Moreover
\[
                       (au)^2/(xp)< a^2(h+x)/x\le a(h+x).
\]

The penultimate local kernel at \((h,Y)\) gives \(xp\ge b(-1-2t)\) whenever \(t<-1/2\), since the other coefficient is \(1-(t-c)^2\le1\) and the separate terminal contribution is nonnegative. Hence
\[
 b(1+t)+xp t^2\ge b/8+xp t^2/2 .
\]
For \(t\ge-3/4\), the first term already exceeds \(b/8\). For \(-1\le t<-3/4\) one has \(xp\ge b/2\) and \(t^2\ge9/16\). Finally for \(t<-1\), \(xp\,t^2/2\ge b(-1-2t)/2\), leaving at least \(b/2\) after adding \(b(1+t)\).

The [full seven-rod prefix](ring-returning-global-kernel.md) is
\[
 G+qM=a[1+(1+c)u]+b(1+t)+xp t^2+dE_1^2+qdG_0-qaKu,
 \qquad K=e[1+(1-z)t]/(b+e).
\]
Here \(G_0>0\) and \(|K|\le1+|t|\). The preceding quadratic estimate and completion of the square imply
\[
 G+qM\ge b/8-(q+2)a|u|-q^2(au)^2/(2xp).
\]
Thus \(a\to0\) would give \(\liminf(G+qM)\ge0\), contradicting the [strict negative margin](ring-prefix-sign-obstruction.md) \(G+qM<-\gamma/2\) and the positive spin floor. This gives the lower bound on \(a\). Since \(h\to0\) would force \(x=d+a=O(h)\) by confluent interpolation, \(h\) has a positive floor too. Now \(d\to0\) is excluded by its unbounded first-pole contribution to \(w+T/\kappa\), as in the six-rod proof. Also \(e\to0\) is excluded by \(q>1+(Y/Z)r\), since the neighboring pressures would converge together.

It remains to test \(b\to0\). Here \(x\) has a positive floor, so \(u\) stays bounded. The quadratic \(xp t^2\) in the exact prefix dominates every other term of indefinite sign, which grows at most linearly in \(|t|\); the negative-prefix requirement makes \(t\) bounded as well. The remaining bounded jumps and spins follow from the [arbitrary-prefix reconstruction](ring-one-sided-reconstruction.md): the other spatial jump ratios and all lengths are now bounded, \(j_2\omega_1\) stays away from zero, \(D(y)>0\) at all positive nodes, and the only spatial denominator in the explicit first-moment spin recovery is handled using bounded ordinary upper and lower norms. More explicitly, \(j_1\omega_1=w(1-h-\gamma)+\sum x_i(m_i-u_i)\) is bounded since \(|m_i|\le\sqrt{P_i c_i^2 u_i}\), all pressures stay bounded, and the two projected mass sums are at most one. With \(\alpha=(1-m/q)/\omega_1\), the total jump fixes \(f_1^{A_1}\) linearly. The affine backward time recurrence then fixes each \(f_0^i\) with bounded coefficients and nonvanishing denominators. In particular \(f_0^D=O(b)\) because its spatial column is \(O(b)\). The four other original nodes remain separated. The isolated-collapse calculation applies with \(n=c=\pm1\), a contradiction. The regular four-rod control has no finite middle rod to collapse in this fashion.
