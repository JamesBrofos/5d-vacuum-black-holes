# A signed partition of the exterior time nodes for a ring

**Independently reviewed hand proof with exact and interval controls.** Suppose both angular momenta and the two projected horizon momenta are nonzero. Assume every ordinary exterior time weight is positive, with positive native lengths and the usual mass normalization, endpoint signs and spectral symmetry. No ordinary corner balance is used. Let \(P,S\) be the two exterior time diagonals and \((d,Y)\) the horizon. Index the finite real roots of \(PS=1\) by \(s\) and put
\[
 f(y)=(y-d)^2(y-Y)^2(PS-1),\qquad
 L_s=\frac{|P(s)-1|}{\sqrt{P(s)}\,|f'(s)|}.
\]
Both \(P(s)\) and \(L_s\) are positive. At unequal squared spins and index zero the native time measures must permit the exact partition
\[
                  \sum_s\epsilon_s L_s=0,qquad \epsilon_s\in\{-1,1\}.      \tag{1}
\]
For equal squared spins the corresponding absolute value of this sum is \(1/|f(\infty)|\). In particular (1) is a condition solely on the two positive time measures and the ordered endpoint coordinates, independent of the intermediate angular jumps, the winding coordinates, and the angular velocities. Given a time-measure candidate, even \(2\max_s L_s>\sum_s L_s\) excludes index zero in the unequal-spin case. Passing the partition test alone does not establish a signed rod system.

Put \(w=(-j_2,j_1)^T\), choose \(p\) with \(D=\det(p,w)=p\cdot j\ne0\), and write \(g=p^TGw\) for the native twist-interpolated angular matrix. The [two horizon cofactor identities](ring-split-horizon-time-projection.md) give \(f=w^TGw\) and \(\det G=(y-d)^2(y-Y)^2(2-P-S)/h^2\). At any time node
\[
 g(s)^2=-D^2\det G(s)
 =D^2(s-d)^2(s-Y)^2\frac{(P(s)-1)^2}{h^2 P(s)}.                     \tag{2}
\]
The [time-node theorem](ring-exterior-time-nodes.md) gives one simple node per finite axis and, at unequal squared spins, an additional exterior node. When one exterior list is empty the adjacent horizon pole has positive leading double-pole coefficient and supplies the same exterior sign for the count. Their number exhausts the numerator degree. At a left node \(S>1\), at a right one \(P>1\), so (2) is strictly positive. The ratio \(g/f\) is regular at every ordinary node because \(f\) has a genuine simple pole there, and \(g\) has at most a simple pole. It is regular at the two horizon endpoints since \(J_D,J_E\ne0\). Thus its finite poles are exactly the time nodes and its residue at each is \(g(s)/f'(s)\).

At unequal squared spins \(f=(j_1^2-j_2^2)y+O(1)\) and \(g=O(y)\), so \(g/f\) is bounded at infinity. Taking the difference of its two endpoint readings yields
\[
 \frac{g(d)}{f(d)}-\frac{g(Y)}{f(Y)}
 =h\sum_s \frac{g(s)}{f'(s)(d-s)(Y-s)}=D\sum_s\epsilon_s L_s .
\]
For a ring the two endpoint matrices are positive multiples of the same rank-one form \(v^\perp(v^\perp)^T\). The two readings are both \((p\cdot v^\perp)/(v\cdot j)\), proving (1).

When \(j_2=\delta j_1,\ \delta=\pm1\), the node count instead gives a finite nonzero \(f(\infty)\). The leading coefficient of \(G\) is \(-C\operatorname{diag}(1,-1)C^T\), with \(C=I+j\omega^T/h\). Since \(C^Tw=w\), \(\operatorname{diag}(1,-1)w=-\delta j\), and \(Cj=j/h\), the coefficient of \(y\) in \(g\) is \(\delta D/h\). Thus the endpoint difference has the additional contribution \(-\delta D/f(\infty)\), giving the asserted nonzero absolute value. [Native horizon expansion](general-horizon-form.md)

The argument requires nonzero projected spin and positive ordinary time atoms. The two projected-spin-zero endpoints have their own time-measure condition. The single-corner doubly spinning balanced ring also admits the partition in (1) between its two time nodes. The singly spinning four-rod ring has zero projected spin and is outside the partition hypotheses. [Exact-cancellation condition](ring-split-horizon-time-projection.md) · [Balanced ring controls](../scripts/ring_family.py)

The [checker](https://github.com/JamesBrofos/5d-vacuum-black-holes/blob/research-record/scripts/ring_split_time_node_partition.py) brackets the time roots separately on every relevant physical interval, computes \(g(s)\) in the original horizon matrix to obtain each sign, and compares the signed scalar sum by Arb arithmetic. On the balanced two-spin ring the two weights each lie between 6.69914 and 6.69915 for every choice of spin signs. A certified rotating seven-rod split has signs \((-,-,+,-,+)\) when the exterior root is placed last. An equal-squared-spin six-rod control has three finite nodes with signs \((-,-,+)\) and also needs the term at infinity.

On the rational doubly spinning four-rod control the finite nodes solve $y^2-4y/385-4/77=0$. Both squared weights are $4802/107$; opposite signs cancel exactly. This algebraic check was obtained independently of the interval root enclosures. [Lean balanced ring and both nonzero spins](../lean/VacuumBlackHoles/TwoSpinRingWitness.lean)
