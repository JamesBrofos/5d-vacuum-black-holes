# A relative outer gap in terms of the horizon length

**Exact algebra, independently reviewed.** Assume the hypotheses and notation of the [outer-corner Gram calculation](five-rod-outer-gram.md). For \(m=n-1\ne0\), set \(u=2r_R^->0, q=-2r_E^+>0, v=\sqrt{1-(f_0^R)^2}\). Then
\[
 \frac{q}{u}\ \ge\ (|m|+v)^2\ \ge \left(|m|+\sqrt{\frac{h+d+e}{1+d+e}}\right)^2
 \ \ge\ (|m|+\sqrt h)^2 .
\]
Thus the cone-angle mismatch at the outer corner satisfies
\[
 b_{ER}\ge\frac{(|n-1|+\sqrt h)^2-1}{(|n-1|+\sqrt h)^2+1}.
\]
In particular at both winding zero and winding two, \(b_{ER}\ge(3/5)\sqrt h\) on every signed, symmetric positive-length point, including the entire inner-balanced surface. At winding zero this excludes exact joint balance near the extremal endpoint for every pair of spins and all relative collapse rates. There is no outer-balanced surface at that winding.

Indeed the time-row identity and the positive pressure correction give \(1\ge v^2\ge Z[1-1/P(s)]\ge(h+s)/(1+s)\), where \(s=d+e\). Hence \(h\le1\) and \((h+s)/(1+s)\ge h\). By the outer-corner determinant bound \(0<F=1-uv^2<1\) and \(q/u\ge1/u+m^2/F\). Completing the square gives
\[
 uF\left(\frac1u+\frac{m^2}{F}-(|m|+v)^2\right)
   =[1-uv(v+|m|)]^2\ge0.
\]
The relative gap is \((q/u-1)/(q/u+1)\), increasing with the positive ratio \(q/u\). For \(|m|=1\) and \(x=\sqrt h\in(0,1]\), the lower bound on \(b_{ER}/x\) is \((2+x)/(2+2x+x^2)\ge3/5\), since \(5(2+x)-3(2+2x+x^2)=(1-x)(3x+4)\).

At the winding-two rational static Lean witness \(h=d=e=1\), the outer ratio is 6 and the bound on it is 4. At the original winding-zero four-rod balanced ring, deletion of E removes one of the two finite axes and the surviving corner can balance. At winding one the physical outer-balanced rotating branch makes \(b_{ER}=0\), so the conclusion \(b_{ER}\ge(3/5)\sqrt h\) fails there. On the known winding-zero extremal branch \(b_{ER}/\sqrt h\to2\), consistent with the bound. [Static witness](../lean/VacuumBlackHoles/FiveRodCornerControls.lean) · [Winding-zero branch](five-rod-zero-extremal.md) · [Winding-one control](five-rod-two-spin-branches.md)

**Numerical control.** One of the stored winding −3 static points, at \(d=1000,e=1/1000\), has \(q/u-25\simeq-0.00018311\) at its saved coordinates. Its largest symmetry residual is \(8.66\times10^{-9}\). Resolving both lower spatial gauges in 85-digit arithmetic gives \(x=249.95834721527924\ldots,t=0.00019999999334000054\ldots\), maximum skew below \(1.5\times10^{-83}\), and \(q/u-25\simeq+0.00000166499828\). The sign at the saved coordinates is sensitive to the root residual when the two finite lengths have ratio one million.
