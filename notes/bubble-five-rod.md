# Five rods on one side of the horizon

Take the order \(L,H,D,E,R\), with \(v_L=(0,1)\), \(v_R=(1,0)\), and the signed symmetric normalized vacuum rod data of the general index theorem. Both angular momenta are free, and \(h=\lambda_H,d=\lambda_D,e=\lambda_E\) are positive. The rod \(D\) lifts to a disc with boundary on the horizon. The rod \(E\), between two ordinary axis corners, lifts to a closed two-sphere. Smooth boundary data require balance at both \(D,E\) and \(E,R\). The same conclusions hold for the reverse order after interchanging the exterior frame. [Rod classification](five-rod-structures.md) · [Published matrix inputs](trust-boundary.md)

## A spin bound for a ring with an additional two-sphere

A ring requires \(v_D=(0,1)\), up to sign. Ordinary-corner unimodularity gives \(v_E=(\pm1,1)\) up to sign. A reflection of the first angular coordinate identifies these two cases. Thus the \(n=0\) calculation in the family \(v_D=(n,1), v_E=(n-1,1)\) covers all five-rod rings in this order. Fix \(j_2\) relative to the generator that vanishes on \(L,D\).

Put \(S=d+e,\ Z=h+S,\ q=-2r_E^+,\ u=2r_R^-,\ x=q/u,\ b=(q-u)/(q+u)\), and \(\gamma=j_2 f_0^L\). Then
\[
 \boxed{\frac{4b^2}{1-b^2}>\frac{h+S+\gamma}{1+S}},\qquad
 b>\sqrt{\frac{\min(1,|j_2|)}{4+\min(1,|j_2|)}} .
\]
In particular, along *any* sequence with outer mismatch \(b\to0\), the lengths \(h,d,e\) and the angular momentum \(|j_2|\) must all be \(O(b^2)\). This implication requires no prior bounds on angular velocities or finite potentials, no restriction on the inner mismatch and no choice of limiting solution. A second angular momentum bounded away from zero keeps this outer corner uniformly away from balance even when the horizon shrinks.

To see this, write \(P=1+1/S+\gamma/(SZ)\) and \(v^2=1-(f_0^R)^2\). The outer time and spatial minors and the corner product give
\[
 qu=P,\quad v^2\ge Z(1-1/P),\quad
 0<uv^2<1,\quad x\ge\frac1u+\frac1{1-uv^2}.
\]
The first-pole time skew gives \(j_2=h\ell f_0^L\) with \(\ell=-2r_L^+>0\), so \(\gamma\ge0\). In particular \(x>1\) and \(x-1>xuv^2\). Squaring and dividing by \(x\) gives
\[
 \frac{(x-1)^2}{x}>P(v^2)^2\ge Z^2(P-1)\frac{P-1}{P}
 \ge\frac{Z(Z+\gamma)}{S(1+S)}>\frac{Z+\gamma}{1+S}.
\]
Here \((P-1)/P\ge1/(1+S)\) follows from \(P\ge1+1/S\). The left time minor gives \(\ell(1-(f_0^L)^2)\le1\), hence \(h\ell\le h+\gamma\) and \(j_2^2=h\ell\gamma\le\gamma(h+\gamma)\). The last lower bound displayed above is a weighted average of \(h+\gamma\) and 1. With \(F=(x-1)^2/x=4b^2/(1-b^2)\), this proves \(F>\min(1,|j_2|)\). If \(F<1\), rearrangement gives \(h+\gamma+(1-F)S<F\), proving the stated collapse. [Outer Gram inequalities](five-rod-outer-gram.md) · [Corner product](five-rod-time-pressure.md) · [Left time minor](five-rod-left-spin-bound.md) · [Exact identities](https://github.com/JamesBrofos/5d-vacuum-black-holes/blob/research-record/scripts/bubble_five_rod.py)

There is also a consequence for the area inferred from smooth left-end matching. In the units \(8M/(3\pi)=1\), the left-end bound is \(\omega_1^2(\mathcal A/(2\pi^2))^2\le h+\gamma\) when \(\omega_1\ne0\). Thus once \(F<1\), \(\lvert\omega_1\rvert\mathcal A/(2\pi^2)<2b/\sqrt{1-b^2}\). If that angular velocity stays bounded away from zero, the inferred area vanishes as the outer corner approaches balance. Vanishing \(h\) by itself measures the surface-gravity–area product. [Left-end area bound and normalization](five-rod-area-bound.md)

## A direct spherical obstruction for any inner slope

The [primitive-vector terminal bound](axis-corner-unimodular.md) rules out balance at \(E,R\) whenever \(v_E=(m,1)\) with \(m\ne0\). For \(m=0\), choose the sign of the preceding rod so that \(v_D=(1,a)\). Corner admissibility allows every integer \(a\), and the horizon index is one. There is an elementary extension of the three-row obstruction to all these slopes.

Assume both corners balance. Write \(r=2r_E^-=-2r_D^+=\sqrt{P(d)}\) and \(u=2r_R^-=-2r_E^+=\sqrt{P(S)}\), using \(P(l)=1+1/l+\gamma/[l(h+l)]\). Then \(r>u>1\). Let \(Y=h+d,\ z=f_1^E/e,\ B=1-z^2,\ T=1-(a-z)^2\). The terminal-zero time minor gives \(k=(u-1)/r>Y/Z\). Its proof uses only the terminal vector, the signs of the earlier residues and the outer time moment, allowing arbitrary preceding primitive directions. [Time minor for terminal zero](six-rod-terminal-zero.md)

In the spatial part of the \(E\) frame the three transported rows \(D,E,R\) are
\[
 (-1/(y-Y),a),\qquad (0,1),\qquad (-1/(y-Z),ez/(y-Z)).
\]
These follow directly by taking the last rows of the two neighboring LT transitions (106). Their Gram matrix has kernel vector \(v(y)=(y-Y,ez-a(y-Y),Z-y)^T\). Write \(w^{\otimes2}=ww^T\). The coefficient at infinity, from the two exterior angular components of the rows, is \((1,0,1)^{\otimes2}-(a,1,0)^{\otimes2}\). At \(Y\) and \(Z\) the adjacent mixed residues vanish and the adjacent self-residues are respectively \((-r,r)\), \((-u,u)\). The transported row relation determines the third row in each of the two residues. Subtracting these two residues from the infinity coefficient gives the sum \(A=C_0+C_h\) of the two remaining residues:
\[
 A=(1,0,1)^{\otimes2}-(a,1,0)^{\otimes2}
   +r[(1,0,0)^{\otimes2}-(0,1,-z)^{\otimes2}]
   +u[(a-z,1,0)^{\otimes2}-(0,0,1)^{\otimes2}].
\]
The lower horizon and lower \(D\) poles yield \(C_0\preceq0,\ C_h\succeq0\), each of rank at most one, with \(C_xv(x)=0\). Thus \(\det A=0\) and its principal two-row minors are nonpositive. [Three axial rows and native pole calculation for \(a=1\)](five-rod-one-axes.md) · [General residue moment](general-index-form.md)

For any \(i,j\),
\[
 v(i)^TAv(j)=(Y-i)(Y-j)rT+[e^2-(Z-i)(Z-j)u]B.
\]
The values at \((0,h)\) and \((h,h)\) are respectively zero and nonpositive. Subtracting \(d/Y\) times the first from the second gives \((he/Y)(e-Su)B\le0\), whence \(B\ge0\). If \(B=0\), the mixed equality gives \(T=0\), so the restriction of the quadratic form \(A\) to the plane of \(v(0),v(h)\) vanishes. More precisely each signed rank-one term annihilates both vectors: its own kernel contains one, and the vanishing diagonal contraction forces it to annihilate the other. The vectors are independent since their first and third components have determinant \(-he\). This would give \(\operatorname{rank}A\le1\), whereas its \(E,R\) minor is \(-r(u-1)(k-B)<0\) at \(B=0\). This handles the exceptional slopes \(a=0,\pm2\), where both \(B\) and \(T\) can vanish algebraically.

It follows that \(B>0\). The \(E,R\) minor gives \(k-B\ge0\). Expanding \(\det A=0\) gives
\[
 kr^3(B-kT)=r(1+kr)B(k-B)\ge0,
\]
so \(T/B\le1/k\). Put \(\theta=d/S,\ \mu=Y/Z\). The mixed equality reads
\[
 u=(1-\theta)(1-\mu)+\theta\mu\,r\,T/B.
\]
Since \(0<\theta<\mu<k\), its right side is strictly less than \(1+kr=u\), a contradiction. This proves the obstruction on the full positive-length signed two-spin domain. The count of two earlier rank-one residues is used explicitly. [Symbolic determinant and native-frame checks](https://github.com/JamesBrofos/5d-vacuum-black-holes/blob/research-record/scripts/bubble_five_rod.py)

## Individual balance and the extremal limit

For \(n=0\) the inner corner can balance with both momenta nonzero. For \(n=1\), each corner separately balances on a two-spin family. Each of these three individual balance surfaces has full open-rod signatures and points with arbitrarily small complementary *relative* mismatch. In particular, the outer junction of the closed two-sphere can balance at \(n=1\) while the inner junction fails. These data have a conical defect elsewhere. The positive-length four-rod ring with \(E\) deleted is an exact joint-balance control for the role of the extra rod. [Individual balance](five-rod-two-spin-branches.md) · [Certified outer junction away from extremality](five-rod-rotating-corner.md) · [Exact ring control](published-ring-example.md)

In the previously analyzed collapse in which all three lengths and all four finite-rod potential jumps tend to zero and \((j_1,\omega_1,j_2)\to(1,1,0)\), the sharp limiting inferior of the larger absolute relative mismatch divided by \(\sqrt h\) is \(\sqrt3\) at \(n=0\) and \(5\sqrt3/8\) at \(n=1\). With one corner held balanced, the sharp complementary constants are respectively \(\sqrt3\) (inner balance) and \(5\sqrt3/4\) (either balance). They are attained as limits of sequences with both momenta nonzero. The unconditional ring estimate above does not identify the limiting velocity, the magnitude of the first spin or the finite potentials. The sharper constants require the stated additional limits. [Ring rate](five-rod-zero-sharp-rate.md) · [Spherical rates](five-rod-one-sharp-rate.md) · [Velocity scope](five-rod-extremal-velocity.md)

### Extension of the spin estimate to any one-sided chain

The first boxed estimate and its spin consequence also hold for any number \(k\ge1\) of finite axes on the right, whenever the last finite vector is \((m,1)\) with \(|m|\ge1\). Here \(S\) is the sum of *all* finite axial lengths, and the hypothesis of a ring is unnecessary. The native one-sided corner product gives \(qu=P(S)\) at the outer corner and \(v^2\ge(h+S)(1-1/P(S))\). The terminal determinant gives the stronger \(x\ge 1/u+m^2/(1-uv^2)\), so the displayed proof applies unchanged. On the left the first time skew still gives \(j_2=h\ell f_0^L\). The exterior time moment \(1/H_+=1+\ell(f_0^L)^2\) and the empty-left principal bound \(\ell H_+\le1\) give the required left minor. These facts use one exterior adjacent to the horizon and unit determinant at the outer corner. [Arbitrary one-sided terminal estimate](axis-corner-unimodular.md) · [Exterior time and axis entries](general-horizon-form.md)

Hence a balanced one-sided ring with more than one finite axis must start and end its finite axis list on the same shrinking circle as the left exterior. Two such consecutive rods would violate ordinary unimodularity, so at least three finite axes are required. The zero-terminal-slope time estimate for the last two ordinary corners also forces \(h<1/16\) in this remaining class. The ordinary four-rod ring has just one finite axis and one ordinary corner. [Zero-slope terminal calculation](six-rod-terminal-zero.md)
