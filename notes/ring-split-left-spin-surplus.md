# In the small-pressure range the left spin exceeds the entire left time mass

**Hand proof with exact comparisons and native interval controls, independently reviewed.** Use the balanced primitive split data and notation of the [all-count pressure argument](ring-split-all-pressure.md). Whenever \(g=d(P-1)\le2/5\), the left exterior shifted time equation alone gives \(|j_2|>E\). This can replace the exterior third moment in the final small-pressure contradiction and removes its horizon-length hypothesis.

Let \(p=dP=g/(1-x)\), where \(x=1/P<1/2\), and \(B=g^2+d(2g-1)>0\). The two terminal estimates (1)–(4) of the all-count argument give \(M<1/5\), \(u< M^2/(1-M-M^2)< (25/19)M^2\), \(M<(20/19)B\) and \(j<(15/14)M\). These estimates do not use the third exterior moment or the bound \(h<1/50\). Since \(d<g,\ p>g,\ B<g^2,\ h<du\), they imply
\[
 M+h+u/p < \left[\frac{20}{19}
   +\frac{25}{19}\left(\frac{20}{19}\right)^2(g^3+g)\right]B
 <\frac74 B .
\]
The final rational comparison holds already at \(g=2/5\).

We also have \(g-x^2\ge 15B/8\). Indeed \(B=g[(1+x)g-x]/(1-x)\), so \(a=x/(1+x)<g\). Replace the first factor \(g\) in \(B\) by \(2/5\). It suffices to prove
\[
 (1-x)(g-x^2)-\tfrac34[(1+x)g-x]\ \ge0.
\]
For fixed \(x\) the left side is affine in \(g\). At \(g=a\) it is \((1-x)[x/(1+x)-x^2]\ge0\), since \(x+x^2<1\). At \(g=2/5\) it is \((2x-1)(10x^2-5x-2)/20>0\), since \(2x<1\). Thus with \(\kappa=1-x^2-u/p\) we have
\[
      0<\kappa<1,\qquad E_0>g>M+h+1-\kappa .
\]

Let \(b=|\beta|\), \(n=|j_2|\) and \(N_L\) be the weighted shifted-time square at zero. The native formula subtracts \(Y(1-x^2)\) and adds the distant angular squares multiplied by \(b^2(1-Y/\xi)\). Since \(b^2<1\), the total unweighted remote angular norm is at most \(1-1/(b^2+x)<x\), and all distance factors are at most \(e/Z<u\). Hence
\[
             0\le N_L\le1-b^2-d(1-x^2)+ux=1-b^2-d\kappa .
\]
The signed shifted-spin estimate now gives
\[
 E\le bn +\sqrt{d(E-E_0)}\sqrt{1-b^2-d\kappa}
   \le \sqrt{1-d\kappa}\sqrt{n^2+d(E-E_0)} .
\]
The second comparison is two-dimensional Cauchy. Here \(0<1-d\kappa<1\), since it is at least \(b^2>0\). The elementary \(1/(1-d\kappa)\ge1+d\kappa\) therefore gives
\[
 n^2\ge E^2+d[\kappa E^2-(E-E_0)]>E^2 .
\]
Indeed \(E-\kappa E^2=E(1-E)+(1-\kappa)E^2\le M+h+1-\kappa\) because \(0<E<1\). This proves the surplus for either spin sign. [Native shifted-time and spin norm](ring-split-spin-cancellation.md) · [Exterior angular bound](split-ring-outer-corners.md)

Combining with the second finite generator's cost (9) would require
\[
 \frac{65}{48}B\le E-n+j<j<\frac{15}{14}\frac{20}{19}B ,
\]
contrary to the exact rational constants. The result uses the same smooth, locally balanced three-corner sector as the all-count argument. The primitive four-rod controls have one ordinary junction, and the \(22/91\) real-frame control has vanishing time masses. The native checker reconstructs the left shifted-time norm, the signed spin inequality, the ordinary remote upper norm, and the two-dimensional Cauchy consequence on signed seven and eight rods, with the true unequal measured pivots. [Checker](https://github.com/JamesBrofos/5d-vacuum-black-holes/blob/research-record/scripts/ring_split_left_spin_surplus.py) · [Balanced Lean witnesses](../lean/VacuumBlackHoles/TwoSpinRingWitness.lean) · [Nonprimitive Lean witness](../lean/VacuumBlackHoles/RingRealFrameWitness.lean)

The independent review verified the constant comparison at the endpoint and the signed mixed-term convention on five interval controls. [Review](ring-split-left-spin-surplus-review.md)
