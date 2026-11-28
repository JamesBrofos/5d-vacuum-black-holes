# The first finite axis of a one-sided ring at small horizon length

**Hand proof and exact matrix controls.** Take the signed one-sided system \(L,H,A_1,\ldots,A_k,R\). Normalize the horizon endpoints to zero and \(h>0\). Assume primitive integral axis generators and unit absolute determinant at every ordinary corner (the first and last suffice for the endpoint estimates). At index zero orient \(A_1\) in the same direction \(v=(0,1)\) as \(L\). Write \(d=\lambda_{A_1}\), \(s_i=\sum_{j=1}^i\lambda_{A_j}\), \(S=s_k\) and \(x_i=h+s_i\). The second angular momentum \(j_2\) is measured in the \(v\) direction. Neither the shape of the chain after \(A_1\) nor the number of ordinary corners is fixed.

## An identity in the horizon frame

Write \(a_0,a_H,a_1\) for the transported native axis row on \(L\), horizon-generator row on \(H\), and axis row on \(A_1\). LT (106), (143)–(147) give
\[
 (y-h)a_1-y a_0=j_2 a_H .
\]
Indeed the horizon transfer collected toward the left is \(I-cg^T/y\) with \(c=(1,-j_1,-j_2)^T\) and \(g=(1,\omega_1,\omega_2)^T\). In the left exterior frame the first finite row is \(v_0^T(I-cg^T/y)X_L/(y-h)\) with \(v_0=(0,0,1)^T\). Here \(v_0^T X_L=yv_0^T\), and the native horizon row in the same frame is \(g^TX_L/y\). These identities give the displayed row relation before imposing spectral symmetry. They also hold for nonzero \(j_2\). [Native transfer and normalization](general-corner-products.md)

At each ordinary corner \(x_i\), project the negative upper residue onto these three rows (taking the upper projection of \(A_1\) at its own upper endpoint). Let its square be represented by the components \(c_i,b_i,d_i\) on \(L,H,A_1\), with the minus sign removed. The row relation gives \(s_i d_i=x_i c_i+j_2 b_i\). In the mixed pairing of \(L,A_1\), poles at zero and \(h\) vanish since the rows lie on opposite sides. The coefficient at infinity is \(-1\), since their primitive generators are both \((0,1)\). Summing their mixed residues gives \(\sum_i c_i d_i=1\). [Mixed residue support and coefficient at infinity](general-index-form.md)

## An exact length estimate at zero second momentum

If \(j_2=0\), then for every \(i\),
\[
 c_i d_i=\frac{x_i}{s_i}c_i^2=\frac{s_i}{x_i}d_i^2\ge0,\qquad
 \sum_i c_i d_i=1.
\]
At \(x_1\), \(d_1^2=q_1=-2r_{A_1}^{+}>0\). Orient the last finite vector as \((m,1)\), which is possible by ordinary unimodularity with \(R=(1,0)\). At \(x_k\) the mixed residue of the left exterior axis and that finite axis is \(-1\), so \(c_k^2=1/q_k\), where \(q_k=-2r_{A_k}^{+}\). For this last calculation the LT mixed product skips every transition preceding the final junction and \(v_{A_k}^TX_R(x_k)\) has last component \(-1\). [Far-end residue](split-ring-outer-corners.md)

For \(k\ge2\) the two corners are distinct; adding their masses gives
\[
 \boxed{\frac{d}{h+d}q_1+\frac{h+S}{S q_k}\le1.}
\]
The corner product at zero second momentum gives \(q_i l_{i+1}=1+1/s_i\) with \(l_{i+1}=2r_{A_{i+1}}^-\), including \(A_{k+1}=R\). Let \(\delta\) be the larger of the first and last absolute relative mismatches \(|(q_i-l_{i+1})/(q_i+l_{i+1})|\), and set \(\theta=\sqrt{(1-\delta)/(1+\delta)}\). Replacing \(q_1\) by its lower bound and \(q_k\) by its upper bound gives
\[
 \theta\left(\frac{\sqrt{d(d+1)}}{h+d}+\frac{h+S}{\sqrt{S(S+1)}}\right)\le1 .
\]
At balance, each summand is strictly below one, hence \(d<h^2/(1-2h)<S\) whenever \(h<1/2\). This estimate only uses balance at the first and last corners.

For a nearly balanced sequence with \(h\to0\) and \(\delta\to0\), there is a uniform remainder bound. The product of the terms in parentheses is at least \(d/(h+d)\), using \(S\ge d\) and \((h+S)/\sqrt{S(S+1)}\ge\sqrt{S/(1+S)}\). Therefore \((4\theta^2-1)d\le h\). When \(4\theta^2>1\), the first term then gives
\[
 d\le\frac{16\theta^2 h^2}{(4\theta^2-1)^2}.
\]
In particular \(d=O(h^2)\), and substituting this in the first term improves the coefficient to \(\limsup d/h^2\le1\). If \(S\to S_0>0\), the same substitution gives \(\limsup\sqrt d/h\le1-\sqrt{S_0/(1+S_0)}\), with limit zero also when \(S\to\infty\). Thus every such singly spinning sequence loses its horizon-adjacent finite axis. The other finite lengths are not controlled by this estimate.

For one finite axis the two endpoint masses denote the same term of the sum, and the singly spinning balance law is exactly \(h+d=\sqrt{d(d+1)}\). At the balanced four-rod ring \((h,d)=(3/7,9/7)\) the mass is one. At nonzero \(j_2\) the mixed mass \(c_i d_i\) contains \(j_2 b_i c_i/s_i\); its sign at general corners needs a further estimate. [Exact checks](https://github.com/JamesBrofos/5d-vacuum-black-holes/blob/research-record/scripts/ring_interior_one_side.py)

## What a noncollapsing first axis would require with two spins

**Hand proof.** Set \(\ell=-2r_L^+\), \(H_+=2r_H^+\), \(H_-=-2r_H^-\), \(\beta=f_0^L\), \(M=\ell H_+\), \(\gamma=j_2\beta\) and \(\epsilon=h+\omega_2j_2\). The letter \(M\) in this section is a dimensionless **residue product**. The physical ADM mass has already been normalized. The exterior time column gives \(H_+^{-1}=1+\ell\beta^2\) and \(j_2=h\ell\beta\), so \(H_+=h/(h+\gamma)\) and \(j_2^2=M\gamma(h+\gamma)\).

There is an angular estimate valid even away from full balance. Normalize the upper residue columns as above and set \(w_i=b_i-\omega_2 c_i\). In the left adapted frame the corresponding shifted horizon row is
\[
 a_H-\omega_2a_0
  = y^{-1}(-1,-\omega_1,\beta+\omega_1 f_1^L).
\]
The left block has leading time entry 1, complementary angular entry \(y+O(1)\), and bounded mixed entries, by (203)–(204) and the mass-normalized LT asymptotics. Thus the \(1/y\) coefficient of this row's self-pairing is \(\omega_1^2\). At zero the mixed \(L,H\) pairing is regular, and the two native endpoint diagonals have residues \(-\ell,-H_-\). At \(h\) the upper horizon residue is \(H_+\) times its native column square. In the left axis row this column is \(-j_2/h=-\ell\beta\), by the upper horizon transfer. Thus the three moment equations, equivalently the mixed and two diagonal coefficients, give
\[
 \sum_i c_i^2=1-M,\qquad
 \sum_i c_i w_i=M(\omega_2-\beta),\qquad
 \sum_i w_i^2=1-H_- - \omega_1^2-M(\omega_2-\beta)^2.
\]
In the last equation the contributions are \(-H_- -\ell\omega_2^2\) at zero and \(H_+(1+\omega_2\ell\beta)^2\) at \(h\). Completing the square yields the stated expression. In particular \(\|w\|_2\le1\), \(0<M<1\), and \(|\omega_1|<1\). These equalities retain the signs of both angular momenta.

For completeness, \(0\le\gamma\le1-h\) follows from the time moments without a balance assumption. The coefficient at order \(1/y^2\) in the left time entry is \(h+\gamma\). In the right time entry it is \(\sum_{x>0}x\,b_x^R\), where \(b_x^R\ge0\) are the native right exterior time residues (including the lower finite axis at \(h\)). Expand the inverse collected right chain factors \(I-B_i/(y-x_i)\) in the right exterior first row. Its time component is \(-1\), and its angular coefficient at order \(1/y\) is \(f_0^R v_R-\sum f_0^i v_i\). Hence the right time coefficient is \(j\cdot(\sum f_0^i v_i-f_0^R v_R)\). The mass-normalized end potentials give \(\sum f_0^i v_i-f_0^R v_R+f_0^L v_L=\omega\). The coefficient is therefore \(1-h-\gamma\). [Time measure and native expansion](general-corner-products.md)

Consequently \(0<\epsilon=h+\gamma+j_2(\omega_2-\beta)\le h+\gamma+\sqrt{\gamma(h+\gamma)}\le2\). For any tail pole the first row identity now reads
\[
             s_i d_i=(s_i+\epsilon)c_i+j_2w_i .
\]
At the first corner, \(|d_1|=\sqrt{q_1}\). If there are at least two finite axes the farthest pole consumes \(1/q_k\) of the \(c_i\)-mass. These observations give, for either spin and unrestricted relative gaps,
\[
 d\sqrt{q_1}\le(d+\epsilon)\sqrt{1-M-1/q_k}+|j_2|,\qquad
 M=\sum_i \frac{\epsilon c_i^2+j_2 w_i c_i}{s_i}
    \ge\frac{\epsilon}{S}(1-M)-\frac{|j_2|}{d}.
\]
The last bound uses Cauchy–Schwarz and the mixed mass \(\sum c_i d_i=1\).

**Consequence for nearly balanced sequences.** For a one-sided ring with two or more finite axes, if \(h\to0\), the relative first and last gaps tend to zero and \(j_2\to0\), then \(d\to0\). The argument allows arbitrary intermediate data and uses no fixed rod count. Suppose instead \(d\ge d_*>0\) along a subsequence. If \(S\to\infty\), the pressure \(1+1/S+\gamma/[S(h+S)]\) tends to 1, so \(q_k\to1\). Dividing the first inequality by \(d\) would imply \(\sqrt{q_1}\to0\), impossible since near-balance and the unit first-corner product imply \(\liminf q_1\ge1\). Thus pass to a subsequence with bounded \(S,d\). If \(M\) stays bounded below, \(j_2^2=M\gamma(h+\gamma)\) forces \(\gamma\to0\) and hence \(\epsilon\to0\). If \(M\to0\), the second displayed bound gives \(\epsilon\to0\) as well. With \(s_i\ge d_*\), the vector identity now implies \(\|d_{\bullet}-c_{\bullet}\|_2\le(\epsilon\|c_{\bullet}\|_2+|j_2|\|w_{\bullet}\|_2)/d_*\to0\). The first and last weights thus obey \(1\ge\sum c_i^2\ge q_1+1/q_k-o(1)\). Here \(q_1\) stays bounded since \(d\ge d_*\) and the first corner approaches balance. Also \(q_k\) stays bounded for the same reason. This contradicts \(\liminf q_1\ge1\). In fact if \(S\to\infty\), the same conclusion holds for arbitrary second momentum: since \(M\le1-1/q_k\to0\), it automatically forces \(j_2\to0\).

This rules out a positive limiting first-axis length on any approach to extremal singly spinning Myers–Perry. A limit with that length bounded below must retain a nonzero second spin and bounded total finite-axis length. The equations above have not yet ruled out that alternative. They also leave open a chain whose first finite axis collapses while remote axes retain positive length.

## A two-spin moment saturated on the entire four-rod family

There is a second, right-exterior identity on every signed one-sided index-zero ring. Use the unshifted native right time row \(t_R\) and primitive right axis row \(R\), and define \(V=R+\omega_1 t_R\). In their native lower residues the horizon and first finite rod both have zero projection on \(V\). Indeed mixed pairing with \(a_H\) has only the lower horizon pole at zero. At infinity its \(1/y\) coefficient is \(\omega_1-\omega_1=0\). In the mixed LT formula the right exterior suffix is empty. The horizon native prefix is \(g^TX_L/y\), giving coefficients \(\omega_1\) against \(R\) and \(-1\) against \(t_R\). At the pole the horizon's native component is nonzero, proving the assertion there. Similarly the pair \((A_1,V)\) has zero first coefficient, as \(v_{A_1}=(0,1)\), and possible lower poles only at zero and \(h\). The vanishing already proved at zero forces vanishing at \(h\).

At the first ordinary corner, orient \(v_{A_2}=(1,a)\), possible by smoothness with \(A_1\). The pair \((A_2,V)\) has first coefficient one. Its earlier two pole contributions vanish as above, so the mixed lower residue at \(x_1\) equals one. Write \(l_2=2r_{A_2}^-\). The \(V\)-square there equals \(1/l_2\). At the rightmost corner its value is \(u(1+\omega_1 f_0^R)^2\), with \(u=2r_R^-\). All intermediate contributions to the \(V\) self-pairing are nonnegative lower squares. Consequently
\[
 \boxed{\quad 1-\omega_1^2\ \ge\ \frac1{l_2}+u(1+\omega_1 f_0^R)^2 \quad(k\ge2).\quad}
\]
For \(k=1\) there is just one ordinary corner and the exact identity is \(1-\omega_1^2=u(1+\omega_1 f_0^R)^2\). In particular **every** signed four-rod ring saturates the outer term regardless of its spins or its balance, and every admissible one-sided ring with an additional finite axis strictly undersaturates it. The formula uses the vacuum mixed time coefficient and the adjacent axial lattice determinant. To infer nonexistence one would need the opposite inequality under full balance; that implication remains open.

## A lattice condition on the penultimate finite axis

**Hand proof.** Suppose there are at least two finite axes, \(v_E=(0,1)\) for the last one, and both its ordinary corners balance. Write \(D\) for the preceding finite axis. Smoothness at their corner orients \(v_D=(1,a)\) for some integer \(a\). Then \(a=1\) or \(a=-1\). This eliminates all the one-sided returning chains with an alternating coordinate-axis tail, at any number of rods and either spin.

Write \(s=\sum_{i<k}\lambda_{A_i}\), \(e=\lambda_E>0\), \(Y=h+s\), \(Z=h+s+e\), \(S=s+e\), \(r=2r_E^-=\sqrt{P(s)}\), \(u=2r_R^-=\sqrt{P(S)}\), where \(P(x)=1+1/x+\gamma/[x(h+x)]\). Use the complementary row \(R=(1,0)\) on \(E\) and its lower-zero gauge. If the supplied complementary row is \(\sigma R+cL\), \(\sigma=\pm1\), the canonical jump ratio is \(z=\sigma(f_1^{\prime E}/e+c)\) by the finite-frame transformation. In the canonical frame put \(z=f_1^E/e\), \(B=1-z^2\), \(T=1-(a-z)^2\) and \(k_*=(u-1)/r\). The terminal time minor yields \(Y/Z< k_*\), and \(r>u>1\) gives \(0<k_*<1\). [Time minor, proof from native residues](six-rod-terminal-zero.md)

In the \(E\) frame the angular rows for \((D,E,R)\) have affine kernel \(v(y)=(y-Y,ez-a(y-Y),Z-y)^T\). Let \(A\) sum their residues strictly before \(Y\), so \(A=\sum_{x<Y}C_x\). Each such residue annihilates \(v(x)\); the one at zero is negative semidefinite and all the others are positive semidefinite of rank at most one. The general-slope computation of the last two poles and coefficient at infinity gives
\[
 \Phi(i,j)=v(i)^TAv(j)
  =(Y-i)(Y-j)rT+[e^2-(Z-i)(Z-j)u]B
  =\sum_{x<Y}(i-x)(j-x)\,v'^TC_xv'.
\]
Here \(v'\) is the constant derivative. This local calculation is valid regardless of the number of earlier poles. In the \(E,R\) principal block the diagonal entry \(u-1-r\) is negative, and there is at most one negative direction. Its determinant is \(-r(u-1)(k_*-B)\le0\), so \(B\le k_*\). [Three native rows and the general-slope evaluation of the two poles](bubble-five-rod.md)

Since \(0<x<Y\) for all positive earlier poles, \(\Phi(0,Y)\le0\). The explicit formula yields \(e(e-Zu)B\le0\), hence \(B\ge0\). To show strictness at every slope, suppose \(B=0\). Then \(\Phi(0,Y)=0\) forces \(v'^TC_xv'=0\) at every positive pole. From \(\Phi(0,0)=0\) it follows that \(T=0\); next \(\Phi(h,h)=0\) forces \(v'^TC_0v'=0\). Semidefiniteness at each pole now gives \(C_xv'=C_xv(x)=0\). The two vectors \(v',v(x)\) span the same plane for every \(x\), since \(v(x)=v(0)+xv'\) and the first and third coordinates have nonzero minor \(e\). Thus \(A\) has rank at most one. Its \(E,R\) principal determinant at \(B=0\) is strictly negative. This proves \(0<B\le k_*\), including the exceptional slopes where both \(B,T\) could vanish algebraically.

Finally \(\Phi(0,h)\ge0\). With \(\theta=s/S\) and \(\mu=Y/Z\) this gives
\[
 u\le(1-\theta)(1-\mu)+\theta\mu r\,T/B.
\]
Since \(0<\theta<\mu<k_*\) and \(u=1+k_*r\), it forces \(T/B>1/k_*>1\). Thus \(|z|<1\), \(|a-z|<|z|\), and the integer \(a\) can only be \(1\) or \(-1\), with \(az>0\) and \(|z|>1/2\). For a six-rod one-sided ring this leaves the single pattern \(L,H,L,(1,1),L,R\) up to angular reflections. The balanced four-rod ring has no penultimate finite axis.

## Primary spin and the last time jump

**Hand proof.** Set \(U=h+\gamma\). The two-spin shifted horizon moment gives
\[
  \omega_1^2+M(\omega_2-\beta)^2\le 1-H_- .
\]
Using \(1-U=j_1\omega_1+j_2(\omega_2-\beta)\) and \(j_2^2/M=\gamma U\), Cauchy–Schwarz gives \((1-U)^2\le(j_1^2+\gamma U)(1-H_-)\). For two balanced terminal corners of a zero-slope chain, \(\sqrt h+\sqrt U<1/2\) implies \(0<U<1/4\). The last inequality is then strict after replacing \(1-H_-\) by 1. Consequently
\[
                j_1^2>1-(2-h)U>1/2 .
\]
This uniform lower bound holds for either sign of the primary spin. Together with the previously obtained \(|j_2|<1/4\), it excludes all \(|j_2/j_1|\ge1/(2\sqrt2)\) on a fully balanced one-sided bubble ring. The one-finite-axis ring does not require a second terminal balance.

The terminal time minor also tests the possibility of a finite outer length at small \(h\). At arbitrary signed data let \(p,r\) be the two doubled magnitudes at the penultimate corner, \(q,u\) those at the final corner, and \(a_R=-f_0^R\). The unreduced determinant and time value give
\[
 (f_0^E)^2\ge (1-a_R^2)\left(\frac1{q-1}-\frac1r\right),\qquad
 1-a_R^2\ge (h+S)(1-1/P(S)),\qquad q>1 .
\]
[Native last-axis time and angular minor](six-rod-terminal-zero.md)

Suppose \(h\to0\), the last two relative gaps tend to zero, the last finite axis is \((0,1)\), and \(S\ge S_*>0\). Then the terminal time jump \(|f_0^E|\) stays bounded away from zero. Indeed \(q/\sqrt{P(S)}\to1\), \(r/\sqrt{P(s)}\to1\), and \(P(s)\ge P(S)\). The bound \(0\le\gamma\le1\) implies that \(q\) is uniformly bounded above and \(r\ge(1-o(1))q\), so \(1/(q-1)-1/r\) has strictly positive lower limit. Also \((h+S)(1-1/P(S))\ge S/(1+S)\ge S_* /(1+S_*)\). When \(S\to\infty\), \(q\to1\) and \(|f_0^E|\to\infty\). Equivalently, a nearly balanced sequence with vanishing last time jump must have *every* finite axis length tend to zero, since all are positive and bounded by \(S\). This conclusion assumes a zero terminal slope along the sequence, as required at exact balance.

## Six-rod continuation worksheet

**Unverified lead.** For the remaining one-sided six-rod pattern write the normalized directions as \(A_1=L,D=(1,a),E=L\), with lengths \(d,b,e\). Take \(L\) as the angular complement on \(D\) and write \(z_D=f_1^D/b\), \(z_E=f_1^E/e\). The lower transported \(V\) amplitudes, before division by their native square-root pivots, should then be \(1,z_D,1-v\xi\). The corresponding upper transported \(L\) amplitudes should be \(v\xi+z_Dz_E,z_E,1\), where \(v=b/(b+e)\) and \(\xi=1+(a-z_E)z_D\). These follow by multiplying the two-dimensional spatial transfers in each direction. In the \(j_2=0\) sector the first upper amplitude becomes \(q_1d/(h+d)>0\). These identities would fix the two independent remaining spatial jumps using exterior norm budgets. Deriving a contradiction in this last pattern requires additional information beyond the penultimate lattice estimate.

## Checks and scope

The limiting, shifted-moment and penultimate-axis arguments above received independent mathematical review. The six-rod continuation worksheet remains exploratory. The primitive static example has the ordered directions (L,R,L) on the right. Lean verifies its native signs, zero index and failure of full balance. [Primitive control](../lean/VacuumBlackHoles/PrimitiveRingChainWitness.lean) · [Balanced two-spin control](../lean/VacuumBlackHoles/TwoSpinRingWitness.lean)
