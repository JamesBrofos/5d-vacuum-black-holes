# The longer side of a balanced split ring carries the larger angular momentum

**Independently reviewed hand proof with exact and interval controls.** Consider signed mass-normalized single-horizon data of any horizon index, strictly positive lengths, and at least one finite axis on each side. Assume that the two outermost ordinary corners are unimodular and balanced. Let \(P,q\) be the exterior doubled pivot magnitudes on the left and right. They differ by more than one. Orient the list so that \(P<q\), interchanging the asymptotic axes on reversal. Then
\[
                         |j_2|>|j_1|.
\]
Here \(j_2\) is the spin along the left exterior generator \(L=(0,1)\), whose finite side has the greater total length. Consequently **no split ring balances at equal absolute asymptotic spins**, at any rod count, either spin sign or positive horizon length.

For a fully balanced primitive ring, with common horizon generator \(v=(m,n)\), the already established \(|m j_1+n j_2|<\min(|j_1|,|j_2|)\) now forces \(|m|\ge|n|\). Otherwise \(|n j_2|-|m j_1|>|j_1|\) by integrality. If \(v\cdot j=0\), then \(|m|>|n|\). This excludes the entire zero-projected-momentum sheet of every split diagonal ring, including diagrams with finite axes on both sides of arbitrary count. At a diagonal common direction, orient \(v=(1,1)\), \(j_1>0>j_2\). The surviving sign is \(v\cdot j<0\). These consequences hold at positive lengths, independently of any collapse assumptions. [Prior all-count cancellation theorem](ring-split-spin-cancellation.md)

## The first finite axis carries the shorter-side spin

Use exterior and horizon coordinates \(0,d,Y=d+h,Z=Y+e\), and \(W=e+h\), respectively. The [exterior corner theorem](split-ring-outer-corners.md) gives \(v_A=R=(1,0)\) for the first finite axis \(A\) after adjusting its sign, \(d>W\), and \(\beta^2<1\) for the exterior time jump \(\beta=f_0^L\). Set \(K=P\beta^2>P-1\); the strict inequality uses the remote corner in the exterior angular bound. Write \(E=E_L\) for the left distance-weighted exterior time mass, \(U=E-YK\ge0\) for its part away from zero, and \(E_R=1-h-E\) for the right time mass. Thus \(E<1\). The first finite axis has spin \(j_1\) in the fixed angular frame. Its [native spin estimate](ring-finite-axis-spin.md) gives
\[
  j_1^2\le U B,\qquad B=(P-1)\left[Y+\frac{U}{1+K}\right].
                                                                    \tag{1}
\]
Indeed the two normalization constants of that estimate are \(P-1,1+K\), and the distances of the remaining time weights are at most \(Y\). The estimate also follows by testing the second diagonal in the [two-row spin budget](ring-split-two-angular-spin-budget.md). The [exterior spin bound](general-exterior-spin.md) gives \(j_2^2\ge Y^2(P-1)\).

Suppose \(|j_2|\le|j_1|\). Then \(Y^2\le U[Y+U/(1+K)]\), so \(U>3Y/5\), since \((3/5)(1+3/5)<1\). The first exterior pressure and the strict time mass bound imply
\[
 1>E>Y(P-1+3/5)>d(P-1+3/5),\qquad d(P^2-1)\ge1.
\]
Hence \(P(P-1)>3/5\), and in particular \(P>7/5\) and \(K>2/5\).

We shall also need \(p=dP>1/2\). The [third exterior time moment](ring-exterior-third-moment.md) gives \((2+e)E_R\ge1-h\) under the supposed spin order: the right moment correction is at most \(eE_R\) and the left one is nonnegative. In particular \(E_R+Z>1/2\), as \((2+e)Z>h+e/2\). Keep every opposite time mass in the left pressure. Since all its source distances are at most \(Z\),
\[
 p^2(1+W/d)=dZP^2\ge dZ+Z+E_R>1/2 .
\]
Since \(W<d\), this proves the bound for \(p\).

## The shifted exterior time estimate

Write \(c_x\) for the left exterior angular residue amplitudes. The [shifted time identity](ring-split-spin-cancellation.md), with the measured first column removed, gives
\[
 |E-\beta j_2|^2\le dUG,\qquad
 G=1-\beta^2-Y(1-P^{-2})+\beta^2\sum_{x>Y}(1-Y/x)c_x^2\ge0 .
\]
Here the sum contains every ordinary node to the right of the horizon. The exterior angular minimizer gives \(\sum_{x>Y} c_x^2\le1-P/(1+K)<1/(P+1)\), since \(K<P\). Also \(1-Y/x\le e/Z<1/2\). We have
\[
 Y(P+1)(1-P^{-2})>1/2 .
\]
If \(P\le2\), use \(d(P^2-1)\ge1\) to obtain the strict lower bound \((P+1)/P^2\ge3/4\). If \(P\ge2\), the left side exceeds \(p(1+1/P)(1-1/P^2)>p>1/2\). It follows that \(G<1-\beta^2\).

Now (1) and Cauchy–Schwarz give
\[
 E\le |\beta j_2|+\sqrt{dUG}
   <\sqrt U\left[|\beta|\sqrt B +\sqrt{1-\beta^2}\sqrt d\right]
   \le\sqrt{U(B+d)} .                                                  \tag{2}
\]
In fact \(E=U+YK\) gives the strict reverse bound:
\[
 E^2-U(B+d)>
 \frac{U^2}{1+K}+Y(K-1)U+Y^2K^2>0.
\]
For the first inequality use \(K>P-1\) and \(Y>d\). The last quadratic is positive for \(K\ge1\). For \(2/5<K<1\) its extreme terms sum to at least \(2KYU/\sqrt{1+K}\); the coefficient \(2K/\sqrt{1+K}\) is strictly increasing and exceeds \(1-K\) already at \(K=2/5\). This contradicts (2).

The proof uses the two distinct left native spin readings on \(L,A=R\). The four-rod ring has only one populated exterior side, and has no smaller-residue corner with this repeated spin comparison. The [checker](https://github.com/JamesBrofos/5d-vacuum-black-holes/blob/research-record/scripts/ring_split_spin_order.py) reconstructs the separate first-axis and shifted exterior time bounds on original rotating split systems and checks the scalar comparisons exactly. Singly and doubly spinning balanced four-rod controls exercise the single populated side.

Independent review checked the two projected rows directly in the original frames, both pressure orderings by reflection, and the small-pivot range by exact nonlinear real arithmetic. The spin ordering itself uses neither the horizon index nor balance or unimodularity at the other ordinary corners. [Lean signed control](../lean/VacuumBlackHoles/SplitRingWitness.lean) · [Lean balanced ring control](../lean/VacuumBlackHoles/TwoSpinRingWitness.lean)
