# Retaining the opposite endpoint in both pressure bounds

Let both exterior ordinary corners of a split chain be smooth and balanced. All interior rods and both spins are arbitrary. In the notation of the [time budget](ring-time-budget.md), orient the chain so \(P>Q>1\), and put \(a=P-1,\ b=Q-1\) and \(U=a+(a+1)/b,\ V=b+(b+1)/a\). The larger doubled residue must exceed 7 and the normalized horizon length must satisfy \(h<1/50\).

In fact the outer time weights \(P\beta^2\ge U,\ Q\alpha^2\ge V\) enter both the [pressure laws](general-corner-products.md) and the distance-weighted time budget. Retain the farthest node on each side in the pressure sums. With \(Y=h+d,\ W=h+e,\ Z=h+d+e\), the resulting inequalities read
\[
 d(P^2-1)\ge1+WV/Z,\qquad e(Q^2-1)\ge1+YU/Z .
\]
As \(Y+W>Z\) and \(P>Q\), they imply \(dU+eV>F\), where
\[
 F=\frac{(1+V)U}{P^2-1}+\frac V{Q^2-1},\qquad
              1>h(1+U+V)+F .                                    \tag{1}
\]
For fixed \(b>0\), \(F\) decreases with \(a>0\): \(V=b+(b+1)/a\) decreases and \(U/[a(a+2)]=(1+1/b+1/(ab))/(a+2)\) decreases. At \(a=6\),
\[
 F-1=\frac{(b+1)(42b^2-155b+146)}{288b(b+2)}>0 .
\]
The quadratic has discriminant \(-503\). Thus (1) requires \(a>6\). In particular, since \(U>P\), the first outer time weight alone gives \(hP<1-h\).

Here is a uniform rational bound from the same inequality. If \(h\ge1/50\), then \(1+U+V+50(F-1)<0\) by (1). Multiplying this expression by \(a^2b(a+2)(b+2)>0\) gives the polynomial
\[
 c_4a^4+c_3a^3+c_2a^2+c_1a+c_0
\]
with \(c_4=(b+1)(b+2),\ c_3=b^3-45b^2-41b+6,\ c_2=53b^3+109b^2+208b+154,\ c_1=4(b+1)(13b^2+51b+75),\ c_0=50(b+1)(b+2)\). Only \(c_3\) can be negative. For \(b\ge46\) its first three terms give \(b^2(b-45)-41b>0\). For \(0<b\le46\) it suffices to check \(D=4c_4c_2-c_3^2>0\), since \(4c_4(c_4a^2+c_3a+c_2)=(2c_4a+c_3)^2+D\). Directly,
\[
 D=-b^6+302b^5-871b^4-1138b^3+2843b^2+4004b+1196 .
\]
On \(6\le b\le46\) the first four terms are at least \(b^3(256b^2-871b-1138)>0\). On the intervals \([0,3]\) and \([3,6]\), substitute \(b=(l+rt)/(1+t)\) for the endpoints \(l,r\) of the interval. The smallest coefficient of \((1+t)^6D((l+rt)/(1+t))\) is respectively 1196 and 10175. The leading coefficients are \(D(r)>0\), so both closed intervals are covered. Thus the quartic in \(a\) is strictly positive throughout, a contradiction. The last polynomial check is only a scalar calculation after the native equations have been used. [Exact transformations](https://github.com/JamesBrofos/5d-vacuum-black-holes/blob/research-record/scripts/ring_split_pressure_budget.py)

The four-rod balanced controls have no second exterior corner. On native signed controls the retained **unbalanced** inequalities use the actual residues of the two exterior time rows and the actual products of the unequal corner magnitudes. The checker verifies these for static six-rod and rotating five-rod split diagrams, checks that the equal-magnitude hypotheses fail there and replays both inequalities and the coefficients exactly. This bound leaves arbitrarily small positive \(h\) in the calculation. No physical family saturating \(1/50\) is asserted.

**Status.** Reviewed hand proof, with exact native and scalar checks. The independent reviewer additionally counted the roots of \(D\) on \([0,46]\) by rational Sturm division (none). The signed reflected rotating control exercises a positive time weight at the left extreme; the unreflected one exercises it at the right. The proposed scalar values \(P=100,Q=2,d=1/3000,e=1/2,h=1/100000\) satisfy this particular bound. It constrains the full class without resolving the surviving lower-horizon range.
