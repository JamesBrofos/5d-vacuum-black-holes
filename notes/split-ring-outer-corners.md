# The two exterior corners of a split chain

Consider the normalized signed symmetric single-horizon data in the [general rod system](general-conjecture.md). Assume positive rod lengths, the LT endpoint gauges and mass normalization, and unimodularity at the two outermost axis corners. There is at least one finite axis on each side. Orient the first and last finite axes as \((1,a)\) and \((b,1)\) in the exterior basis \(R=(1,0), L=(0,1)\).

**Theorem.** If both exterior corners balance with common positive doubled residues \(P\) on the left and \(Q\) on the right, then \(|P-Q|>1\). The exterior corner with the smaller residue has zero slope: \(a=0\) when \(P<Q\) and \(b=0\) when \(Q<P\). Moreover \(h<1-\sqrt3/2\). Interior balances and the horizon index are unrestricted. In particular, at full balance a split ring with arbitrary finite axis lists must have its first finite axis parallel to \(R\) or its last finite axis parallel to \(L\).

Let \(d,e\) be the total finite axis lengths on the left and right, and put \(h=\lambda_H\), \(Y=d+h\), \(W=e+h\), \(Z=d+h+e\). Translate the doubled spectral coordinate so the first junction is zero, the horizon is \((d,Y)\), and the last junction is \(Z\).

## One balanced exterior corner

Suppose the left exterior corner balances with common positive doubled residue \(P=-2r_L^+=2r_1^-\) and \(|a|\ge1\). We prove the local estimate
\[
                           Y(P+1)<e/Z.                             \tag{1}
\]
Set \(\beta=f_0^L\), \(t=\beta^2\). The left corner pressure gives \(P^2\ge 1+1/d\), so \(P>1\). Take the three native rows \(t_L-\beta L,L,v_1\), where \(t_L\) is the exterior time row and \(v_1=(1,a)\) is the first finite axis row. At zero their Gram residue is \(\mathrm{diag}(0,-P,P)\). The shifted time kills the left upper residue column; contractions with the finite axis are regular across the shared endpoint. At the other poles all three rows lie before the pole, so their residues are negative squares except for the single positive upper horizon square. The negative of the sum of these other residues therefore has at most one negative direction. From the native coefficient at infinity it equals
\[
 M=(-\beta,1,a)^T(-\beta,1,a)+\mathrm{diag}(-1,-P,P-1).
\]
Its quadratic form is strictly negative on \((1,\beta,0)\). Thus \(\det M\le0\), which gives \((P-1)(1-P+Pt)\ge Pa^2\). In particular
\[
                       t\ge t_0=1+\frac1{P(P-1)} .                 \tag{2}
\]
This argument uses the count of positive horizon poles, so the number of axial poles does not affect the determinant sign. [Native pole supports and moment at infinity, equations (2)–(3)](general-index-form.md) · [Corner pressure](general-corner-products.md)

Now take only \((t_L,L)\). Write the upper horizon residue as \((u_H,c_H)^{\otimes2}\) and each remaining residue as \(-(u_x,c_x)^{\otimes2}\); \(x\) indexes the distinct axial upper endpoints. We can choose \((u_0,c_0)=\sqrt P(\beta,1)\). The first column of the exterior matrix is regular past the upper horizon pole, because the finite axis suffix fixes the canonical time column. Thus \(u_x=0\) for \(x>Y\). The coefficient at infinity gives
\[
 u_H^2=1+\sum_x u_x^2,\qquad u_Hc_H=\sum_x u_xc_x,\qquad
 1=\sum_x c_x^2-c_H^2 .
\]
Completing the square in a real number \(k\) gives
\[
 1=\min_k\left[k^2+\sum_x(c_x-k u_x)^2\right]
 \ge \sum_{x>Y}c_x^2+\min_k\left[k^2+P(1-k\beta)^2\right]
 =\sum_{x>Y}c_x^2+\frac{P}{1+Pt}.                                \tag{3}
\]
All earlier poles other than zero were dropped as squares. This is what controls the extra right-hand poles when there are several right-hand axes. [Exterior time and angular moments](general-exterior-spin.md)

Let \(g(y)\) be the shifted time row \(t_L-\beta L\) paired with itself. Its value at infinity is one and the first inverse-power coefficient is \(1-t\). Its value at zero is \(P^{-2}\): in the left frame the third of the three native rows above is \((0,-1/y,a+f_1^L/y)\), by the first transition in the zero lower gauge. The three-row change of frame has determinant \(1/y\). The original determinant is \(-1\), so the Gram determinant is \(-1/y^2\). Its \(y^{-2}\) coefficient is \(-P^2g(0)\) by the diagonal residue just computed. The row formula uses the direction of the first finite axis alone and is valid for any choice of its unimodular complement. [Local determinant computation](five-rod-split-lens.md) · [Change of angular frame](axis-corner-unimodular.md)

The negative scalar pole weights of \(g\) are \((u_x-\beta c_x)^2\), zero at the first node. Eliminate its horizon weight between the coefficient at infinity and the value at zero:
\[
 1-t=Y(1-P^{-2})
          +\sum_{x\ne0,Y}(Y/x-1)(u_x-\beta c_x)^2 .
\]
For \(0<x<Y\) every summand is nonnegative. For \(x>Y\) we have \(u_x=0\) and \(1-Y/x\le 1-Y/Z=e/Z=:r<1\). Inequality (3) now gives
\[
 Y(1-P^{-2})\le \Phi(t),\qquad
 \Phi(t)=1-t+r t\left(1-\frac{P}{1+Pt}\right).
\]
Regroup the right side and use (2):
\[
 \Phi(t)=(1-r)(1-t)+\frac{r}{1+Pt}
       <\frac{r}{1+Pt_0}=\frac{r(P-1)}{P^2}.
\]
The strict inequality uses \(t_0>1\) and \(r<1\). Division by \(1-P^{-2}>0\) proves (1).

One balanced exterior corner with \(|a|\ge1\) already gives a horizon-length bound. Since \(P\ge u:=\sqrt{1+1/d}\), (1) gives \(h<1/(1+u)-d=(u-2)/(u^2-1)\). Write \(c=1-\sqrt3/2\); then \(c(u^2-1)-(u-2)=c(u-2-\sqrt3)^2\ge0\). Thus \(h<c\). The same conclusion holds whenever (2) follows by another argument.

## Reflection and comparison of pressures

If the right corner balances with common residue \(Q=-2r_{\rm last}^+=2r_R^-\) and \(|b|\ge1\), reverse the order, interchange the exterior axes and use the lower poles from the right. Estimate (1) becomes \(W(Q+1)<d/Z\); (2) gives \(\alpha^2>1\) for \(\alpha=-f_0^R\). Together with (1), this gives \(PQ<(P+1)(Q+1)<de/(Z^2YW)\).

At the leftmost corner the general pressure has a contribution from the rightmost time weight \(Q\alpha^2\). At the rightmost corner it has a contribution from the leftmost weight \(P\beta^2\). Keeping only these weights gives
\[
 dP^2\ge d+1+WQ\alpha^2/Z>WQ/Z,\qquad
 eQ^2\ge e+1+YP\beta^2/Z>YP/Z .
\]
Multiplying gives \(PQ>YW/(deZ^2)\), contradicting \(YW-de=hZ>0\). The estimate is pointwise for every nondegenerate horizon. For a five-rod split ring \(ab=1\), so this argument recovers the [two-corner obstruction](split-ring-closure.md). For longer chains the horizon neighbors may differ from both exterior neighbors. The four-rod balanced ring has only one populated side and zero terminal slope. Mixed-side diagrams with a vanishing exterior slope remain possible under this theorem alone. [Arbitrary-list pressure formula](general-corner-products.md) · [Four-rod control](published-ring-example.md)

## Which exterior slope must vanish?

In fact the two squared time components cannot both be at least one, irrespective of the slopes. If \(t\ge1\), the regrouped shifted-time estimate gives
\[
  Y(1-P^{-2})\le \frac{e/Z}{1+P}.
\]
The pressure bound \(d(P^2-1)\ge1\) and \(Y>d\) imply \(P^{-2}< (e/Z)/(1+P)<1/(1+P)\), so \(P^2>P+1\). Consequently \(P^3<(P+1)(P^2-1)\) and \(YP< e/Z\). Reflection gives \(WQ<d/Z\) if \(\alpha^2\ge1\). The pressure comparison in the preceding paragraph remains strict with \(\alpha^2,\beta^2\ge1\), because its additive terms \(d+1,e+1\) are positive. Hence at least one exterior time square is strictly below one.

Suppose this occurs on the left, \(t<1\). Then (2) forces \(a=0\). To order the residues, keep the farthest node in (3). Let \(v_E=(b,1)\) be the final finite axis and use its canonical native row \(s_E=(0,b,1)\), with \(s_L=(0,0,1)\). The mixed \((L,E)\) entry is \(-s_L C_0(X_E^{-1}X_R)^T s_E^T\), because the native rods leave only the final transition. Directly, \(s_E X_E^{-1}=s_E/(y-Z)\) and \(s_E X_R(Z)=(0,f_1^R,-1)\). Since \(-s_L C_0=(0,0,1)\), the mixed residue is \(-1\). The upper residue is a single negative square with native \(E\) diagonal \(-Q\), whence \(c_Z^2=1/Q\). Thus (3) implies
\[
 \frac1Q\le1-\frac{P}{1+Pt},\qquad
 t\ge1+\frac1{Q-1}-\frac1P .
\]
The inequality \(t<1\) gives \(Q>P+1\). If instead \(\alpha^2<1\), the reflected argument yields \(b=0\) and \(P>Q+1\). These two alternatives are disjoint. On the larger-residue side the reflected lower bound, with (for example) \(Q>P\), gives \(\alpha^2\ge 1+1/(P-1)-1/Q\ge 1+1/[Q(Q-1)]\). Therefore the larger side satisfies (2) and the horizon-length bound even if both slopes are zero. The smaller-residue side also has the greater total finite-axis length: if \(P>Q\), multiplying \(e>YZ(P+1)\) by \(eQ^2>YP/Z\) gives \(e^2Q^2>Y^2P(P+1)\), hence \(e>Y=d+h\). Reflection gives \(d>e+h\) when \(Q>P\).

For the remaining scalar regime take \(P=100,\ Q=2,\ d=1/3000,\ e=1/2,\ h=1/100000,\ \beta^2=199/100,\ \alpha^2=1+1/99-1/2\), with \(a=1,b=0\). These rational values satisfy the two angular-weight bounds using the far endpoints, both shifted-time upper bounds, both determinant inequalities and both retained exterior pressure lower bounds. They demonstrate the limitation of these inequalities; the example supplies no spectral solution.

**Exact controls.** On the seven-rod signed datum with left length \(3/4\) and right lengths \(1/3,7/15,119/120\), the three far axial weights \(c_x^2\) in the left exterior row are \(32/625,0,43/125\). Retaining only the last would miss a strictly positive term. The checker reconstructs the three-row moments, the shifted time rational function, its finite value, and the angular estimate (3) in both exterior orientations on three different six- or seven-rod diagrams, a nonzero-slope split solution and a rotating split solution. On the balanced four-rod ring it checks the right corner directly, including the zero far weight. [Original-matrix and symbolic checks](https://github.com/JamesBrofos/5d-vacuum-black-holes/blob/research-record/scripts/split_ring_outer_corners.py)
