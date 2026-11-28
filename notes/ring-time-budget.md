# A mass-normalized sum for the two exterior time measures

Let \(A\) and \(B=A+h\) be the horizon nodes. Use the [general corner-pressure measures](general-corner-products.md). Write \(a_x\) for minus the upper residue in the left exterior time row at \(x<B\), and \(b_z\) for the lower residue in the right exterior time row at \(z>A\). They are nonnegative in the signed system. Then
\[
 \sum_{x<B}(B-x)a_x+\sum_{z>A}(z-A)b_z=1-h.                 \tag{1}
\]
This holds for arbitrary finite lists on both sides and either spin. In particular \(0<h\le1\), and at every ordinary axial corner of distance \(s>0\) from the horizon the pressure on its side satisfies
\[
  1+\frac1s \ \le P(s)\le 1+\frac1s+\frac{1-h}{s(s+h)}.
                                                                  \tag{2}
\]
It bounds even the pressure on a side with arbitrarily many distant opposite poles. In a smooth balanced diagram its doubled corner magnitude lies strictly below \(1+1/s\).

To see (1), let \(j=(j_1,j_2)\), \(v_L=(0,1)\), \(v_R=(1,0)\). If \(v_i\) is the actual angular generator of finite axis \(i\), set
\[
 u=f_0^L v_L+\sum_{i\ \mathrm{left}}f_0^i v_i,\qquad
 w=-f_0^R v_R+\sum_{i\ \mathrm{right}}f_0^i v_i.
\]
The normalized exterior jumps give \(u+w=\omega\) by taking the two spatial entries of the top row of the sum of the collected forward jumps. In the notation of the corner-pressure note, the time row \(\lambda\) approaching the horizon from the left has constant time component \(-1\) and angular part \(u/y+O(y^{-2})\). This follows by multiplying the first-order expansions: the first row of each axial jump is \((0,-f_0^i v_i)\). The right row \(\rho\) uses the inverse jumps and has angular part \(-w/y+O(y^{-2})\). The horizon column is \(c=(1,-j_1,-j_2)^T\). Hence the coefficients of \(y^{-2}\) in \(Q_{00}=1-\lambda c/(y-B)\) and \((Q^{-1})_{00}=1+\rho c/(y-A)\) are \(B+j\cdot u\) and \(-A+j\cdot w\). Their partial fractions give \(B+\sum(B-x)a_x\) and \(-A+\sum(z-A)b_z\), respectively. Addition proves (1) by \(j\cdot\omega=1-h\). In (2) each denominator in the extra pressure term is at least \(s(s+h)\). The two-spin Pomeransky–Sen’kov point has left and right distance-weighted sums \(1/7\) and \(19/28\), which add to \(23/28=1-h\). Every static control has both sums zero and pressure \(1+1/s\).

## A stronger horizon-length bound at both exterior balances

Assume at least one finite axis on each side and unimodularity and balance at the **two outermost ordinary corners**. The interior corners can be unbalanced, and the horizon index is unrestricted. Let \(d,e\) be the total finite lengths to the left and right, and \(P,Q>1\) the balanced doubled magnitudes at the left and right ends. Then
\[
                    h<1/20,\qquad d+e<\frac{1-h}{2\sqrt h}.       \tag{3}
\]
Under full balance a ring with at least two finite axes in **any** placement consequently has \(h<1/16\), using the previously proved one-sided bound. The singly and doubly spinning balanced four-rod rings each have only one ordinary corner and may lie above both thresholds.

Let \(\beta=f_0^L,\ \alpha=-f_0^R\). The exterior time weights at the two extreme nodes are \(P\beta^2,Q\alpha^2\). The two angular bounds with the farthest pole retained give
\[
 P\beta^2\ge U=P-1+P/(Q-1),\qquad Q\alpha^2\ge V=Q-1+Q/(P-1).
\]
Thus (1) gives \(1-h\ge(h+d)U+(h+e)V\). This couples the opposite angular weights directly to the fixed normalized mass. [Derivation of the two angular estimates, §“Which exterior slope must vanish?”](split-ring-outer-corners.md)

For the length estimate, (2) gives \(Q-1<1/e,\ P-1<1/d\). Hence \(U>Pe,\ V>Qd\). Also \((h+d)P> (h+d)/\sqrt{d}\ge2\sqrt h\), and symmetrically \((h+e)Q>2\sqrt h\). Combining gives the length inequality in (3).

For the horizon estimate set \(t=(P+Q)/2\) and \(g=t-1+t/(t-1)\). The lower pressures give \(d\ge1/(P^2-1),\ e\ge1/(Q^2-1)\), so
\[
  1\ge h(1+U+V)+D,\qquad D=U/(P^2-1)+V/(Q^2-1).
\]
Here \(U+V\ge2g\), by adding the two reciprocal estimates or subtracting to get \((P-Q)^2(P+Q-1)/[(P-1)(Q-1)(P+Q-2)]\). For the second term put \(s=1/(P+1)+1/(Q+1)\), \(k=(P-1)(Q-1)\). Then \(0<s<1,\ D=s+(2-s)/k\). Feasibility requires \(D<1\), so \(k>1\). Since \(s\ge2/(t+1),\,k\le(t-1)^2\) and \(D\) increases with \(s\) and decreases with \(k\) in this range, \(D\ge 2g/(t^2-1)\). If \(h\ge1/20\), it would follow that \(1+2g+20[2g/(t^2-1)-1]\le0\). Multiplication by \((t-1)^2(t+1)>0\) gives a quartic which is strictly positive for all real \(t\):
\[
 2t^4-21t^3+59t^2-19t+19
 =2(t^2-21t/4+19/21)^2+(43/168)t^2+7657/441 .
\]
This proves (3). The bound is uniform in both spins and the number of intervening rods. It leaves a small positive horizon regime. [Native measure and exact algebra controls](https://github.com/JamesBrofos/5d-vacuum-black-holes/blob/research-record/scripts/ring_time_budget.py) · [One-sided terminal estimate](six-rod-terminal-zero.md)

The checker also tests the distinct mixed horizon-row identities at zero projected angular momentum against signed split and one-sided data. A split chain with both exterior corners balanced already requires both asymptotic momentum components to be nonzero. [Mixed-row work](ring-split-repeated-axis.md) · [Exterior spin theorem](general-exterior-spin.md)

**Status.** Reviewed hand proof and exact checks. The independent review recovered both second coefficients from the original matrices, verified the endpoint time weights, and checked the scalar inequality by both its sum of squares and a rational Sturm count. The signed rotating split control of length \(h=1/5\) has the two time budgets \(1/5,3/5\) and unbalanced exterior corners. [Split native control](../scripts/general_rod_system.py) · [Balanced native two-spin ring](../lean/VacuumBlackHoles/TwoSpinRingWitness.lean)
