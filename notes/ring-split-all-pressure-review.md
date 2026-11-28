# Independent review of the all-count split-ring exclusion

**Reviewed hand proof with exact arithmetic and interval checks.** The two pressure ranges exclude a balanced diagram whenever the smaller-pivot side has at least two finite axes and the opposite list is nonempty. The argument covers Theorem S and the doubleton. It uses the signed, mass-normalized LT system, the admissible angular lattice and positive lengths. Within that system, the needed ordinary balances and unit corner determinants are those at the first two nodes of the smaller side and the last node of the opposite side. The common horizon direction, its winding, and its spin projection do not enter the final comparisons. [All-count proof](ring-split-all-pressure.md) · [Large-pressure bound](ring-split-large-first-pressure.md) · [Three-corner reduction](ring-split-first-time.md) · [Outer horizon and pivot bounds](ring-native-time-moment.md)

## The undivided pressure and spin readings

Use the notation of the proof, with \(l=d-s\), \(Y=d+h\), \(W=Z-d\), \(e=Z-Y\). In the doubled coordinate \(y=2k\), the positive pressure at \(0\) is the product of the two positive *doubled* incident magnitudes. Multiplying by \(d^2\) gives \(d^2P^2=d^2+d+B\) after balance. At \(s\) the multiplier is \(l^2\). In the right terminal pressure the multiplier is \(eW\), so its left side is \((e/W)k^2\) for \(k=Wq\). At any right pole \(\xi\), the two pressure differences used in the proof have exact coefficients

\[
 \frac l{\xi-s}-\frac{\theta d}{\xi}
 =\frac{sl(Z-\xi)}{\xi(\xi-s)(Z-s)},\qquad
 \frac Y\xi-\frac{Y-s}{\xi-s}=\frac{s(\xi-Y)}{\xi(\xi-s)}.
\]

The first coefficient vanishes at \(Z\), the second at \(Y\). Both are nonnegative at every intermediate pole. The bare difference for the second comparison is \(s(1+Y+l-Ps)>0\), since \(Ps\le d+g\) and \(g<1\). This proves the strict pressure inequality in (8), including when the only nonzero correction comes from the terminal pole. At a left pole \(i\ge s\), the extra terminal coefficient beyond \(y=W/(Z-s)\) is \(W(i-s)/[(Z-i)(Z-s)]\ge0\). Also \(Y(l+W)-Z(Y-s)=se>0\). These identities establish the terminal comparison with the first finite-axis spin for the full left and right time measures. [Native pressure equations](general-corner-products.md)

Orient the time sign so \(\alpha>0\). For the reflected shifted norm \(N\), put \(D=eN\) in this paragraph. The negative bare term is \(-W(1-q^{-2})\). The positive remote coefficients \((d-i)/(Z-i)\) are at most one, so the right angular norm gives \(D<W/(q\alpha^2)\). The native mixed spin has \(\alpha j\ge M-\sqrt{D(M-U)}\), where \(U=k\alpha^2\le M\). Completing the square gives \(k\alpha-j\le D/(4\alpha)\). With \(\alpha^2>1+2/q^2\), this already proves \(j>k>0\). For the second lower bound put \(b=\sqrt{M-U}\), \(c_0=\sqrt D\). Since \(D<U\), \(M-c_0b>0\), including at \(b=0\). The undivided certificate is

\[
 (M-c_0 b)^2-(U-D)M=M(b-c_0)^2+c_0^2 b^2.
\]

It yields \(j^2>Mk(1-q^{-2})\). The other sign of the same mixed bound gives \(\alpha j\le M+\sqrt{U(M-U)}/(q\alpha^2)<15M/14\). All three estimates include a vanishing right tail \(M-U\). [Reflected time row](ring-split-spin-cancellation.md)

The residue moment of \(A-R\) weighted about \(d\) has sole common-column contribution \(d(P-1)^2/P\) at zero. At all subsequent nodes the two native rods lie on opposite sides of the node, so their mixed residue vanishes. At \(s\) the outgoing \(A\) square consumes \(lr\). The ordinary left \(R\) squares after zero can return at most \(l\), and the ordinary right \(A\) squares can return at most \(W(P-1)\). At \(Y\) both angular squares have the positive sign. Keeping the full right \(R\) square there and at \(Z\) gives a nonnegative right angular sum \(Q_R\) satisfying

\[
 j^2\le M Q_R,\qquad Q_R\le d(P-1)^2/P-lr+l+W(P-1).
\]

This is equation (5), with the terminal cost already included. A pole with zero time weight can still consume angular cost in the moment. The estimate drops it only when its sign permits. [Spatial period moment](ring-split-lattice-moments.md) · [Finite-axis Gram](ring-finite-axis-spin.md)

## The diagonal and the two thresholds

The upper angular residues after \(s\) in the \(L+cA-C\) contraction are negative at ordinary nodes, with coefficient \((d-i)(Y-i)\ge0\) after the sign is removed. The two horizon coefficients vanish separately. The resulting nonnegative sum is exactly \(r l(Y-s)(1-|c-z|^2)-(PdY-s^2)(1-z^2)\). Combining it with (8) gives \(r(1-\tau^2)<P(1-|c-z|^2)\). The lower squared readings of \(C\) at the first two poles are \(P(c-z)^2,r\). Its angular infinity term is \(1-c^2=0\). Consequently \(r+P(c-z)^2<1+P\beta^2+r\tau^2\). The Gram estimate for the \(C\) spin therefore gives

\[
 |cj+j_2|\le E-E_0-(Y-s)r\tau^2+\tfrac12(Y-s_C)[r+P(c-z)^2].
\]

This multiplication and square bound covers zero time mass past \(s_C\). Taking \(|j_2|-j\le|cj+j_2|\) handles \(c=\pm1\) and both signs of the second spin. If \(\tau^2<1/2\), the factor \((1/2-z^2)/(1-z^2)\) is at most \(1/3\) because \(4z^2>1\). At \(\tau^2=1/2\) the entire \(r(1/2-\tau^2)\) term vanishes. This proves (9) at and on both sides of the diagonal threshold. [Affine residue calculation](ring-split-first-mixed-cost-review.md)

In the large range, \(M<1/2\) follows directly from \(g<1-M\) for \(g\ge1/2\), and from \(M\le(1+u)B<2g^2\) otherwise. The comparison \(y<k<M\) therefore gives \(u<t\). Subtracting the two positive pressure equations gives the factored identity for \(G-g\theta\) in the proof. If \(G<g\theta\), its positive second factor exceeds \(g\theta\), so \(g\theta-G<a d\max(0,1-2g)/g\). At \(g=2/5\) the ratio is \(1/2<1-x\). Hence \(G>g\theta-a xg\) everywhere in this range. Moreover \(txg>k/q^2\) follows from \(u<t\), \(1-x>1/2\), and \(q>7\). This makes (5) strictly smaller than the required lower bound on \(j^2/M\).

For \(0<g\le2/5\), the strict relation \(M(1-M)<B<g^2\) gives \(M<1/5\). The terminal pressure gives \(u<1/19\) and \(M<(20/19)B\). From the third moment, \(E>3/4\) and \(W<M/7\), one gets \(E^2-j_2^2<(8/7)M^2\), \(|j_2|>7/10\), and \(E-|j_2|<(8/49)M\). The difference between the lower coefficient in (9), divided by \(B\), and \(13/(24g)\) has numerator \(x(13-29g)\ge0\) over a strictly positive denominator. At \(g=2/5\) the resulting contradiction still has the exact margin

\[
 \frac{65}{48}-\frac{20}{19}\left(\frac{15}{14}+\frac8{49}\right)
 =\frac{2435}{44688}>0.
\]

These are finite-length inequalities. Divisions use \(g>0\), \(M>0\), \(B>0\), positive rod distances, and positive pivots. All comparisons extend across a silent horizon or ordinary time atom, zero projected spin, and either sign of each spin difference. [Third-moment identity](ring-exterior-third-moment.md)

**Independent controls.** Interpolation of LT (106), (119) at regular spectral points recovered the three pairs of doubled residues, the signed spins, the two Gram constants, the full return moment, all three pressures and the affine contraction. It passed on three seven-rod spin sheets, including a control with both horizon time atoms zero. A distinct three-plus-two eight-rod control gave a strictly positive ordinary correction between \(0.0238450\) and \(0.0238451\) in (8). Reversing time, reflecting the second asymptotic angular coordinate and composing these two operations covered all four spin quadrants and both diagonal signs with identical scalar costs. A four-plus-one rotating control included two intervening left ordinary nodes. The two balanced four-rod ring controls have only one ordinary junction. The exactly balanced real-frame \(22/91\) control has zero exterior time masses and fails the unit-lattice condition. The signed primitive four-plus-one Lean witness establishes the multi-axis rod hypotheses before the balance equations. [Independent checker](https://github.com/JamesBrofos/5d-vacuum-black-holes/blob/research-record/scripts/ring_split_all_pressure_review.py) · [Split Lean witness](../lean/VacuumBlackHoles/RingSplitLongWitness.lean) · [Balanced controls](../lean/VacuumBlackHoles/RingFiveRodClassification.lean) · [Real-frame control](../lean/VacuumBlackHoles/RingRealFrameWitness.lean)
