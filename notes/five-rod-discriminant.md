# A two-spin constraint independent of the finite spatial jumps

**Exact computation.** Use \(d=\lambda_D,e=\lambda_E,s=d+e,h=\lambda_H,Y=h+d,Z=h+s\), and let \(D=(n,1),E=(n-1,1),R=(1,0)\) act on \(p(y)=R^T+\omega_1(j_1,j_2)^T/y\). Write \(A_Y=Dp(Y), A_Z=Dp(Z), B_Y=Ep(Y), B_Z=Ep(Z)\). Define
\[
 \ell=d A_Z,\quad m=s A_Y,\quad k=\ell B_Y-mB_Z,\quad H=eA_Z/s.
\]
For a signed symmetric joint solution set \(r=\sqrt{P(d)}, u=\sqrt{P(s)}\), where \(P(l)=1+1/l+j_2f_0^L/[l(h+l)]\). A necessary inequality is
\[
 (\ell r+k)^2-4\ell m r(u-H)\ge0.
\]
This test uses neither finite spatial jump and retains the time jumps only through \(f_0^L=\omega_2-f_0^D-f_0^E\). It is valid even if \(A_Y\) or \(A_Z\) is zero. For example \(n=2,h=d=e=1,j_1=1/3,j_2=1/2,\omega_1=1/5,\omega_2=-2/15,f_0^L=0\) gives a strictly negative value by exact radical arithmetic. Thus this open region of the projected parameter space cannot lift to a jointly balanced solution. [Two corner products](five-rod-joint-identity.md) · [Exact discriminant](https://github.com/JamesBrofos/5d-vacuum-black-holes/blob/research-record/scripts/five_rod_discriminant.py)

More generally take the actual positive residues \(r=2r_E^-,u=2r_R^-\) and let \(X=d+f_1^D, Q_Y=XA_Y/d-B_Y,Q_Z=XA_Z/s-B_Z\). The identity \(mQ_Z=\ell Q_Y+k\) holds without divisions by either projection. The spectral gauges give \(r(u-H)=(r-Q_Y)Q_Z\). Completing the square gives the displayed discriminant exactly as \((2\ell Q_Y-\ell r+k)^2\). At \(n=0\) one also has \(Q_Z=\theta Q_Y+\theta B_Y-B_Z\) with \(\theta=dY/(sZ)>0\), even when \(A_Y=A_Z=0\). The normalized square then uses \(\ell=\theta,m=1,k=\theta B_Y-B_Z\). The four-rod balanced ring is at a deleted rod, where the distinct-corner gauges require a positive length.

## Long finite rods

**Exact limit argument.** Consider signed symmetric data with fixed integer winding, \(d\to\infty\), bounded spins and angular velocities, and \(j_2 f_0^L=o(d^2)\). No bounds on the finite spatial jumps are required. Suppose both relative gaps tend to zero, and pass to a subsequence on which \(\delta=e/(d+e)\) converges, denoting its limit by the same symbol. Then the necessary ranges are

| Winding | Necessary fraction of total finite length occupied by E |
|---|---|
| \(n\ge2\) | \(\delta\ge1/n\) |
| \(n=1\) | \(\delta=1\) |
| \(n=0\) | \(\delta\ge1/2\) |
| \(n\le-1\) | \(\delta\ge3/(4-n)\) |

Indeed \(P(d),P(s)\to1\) and the gaps force \(r,u\to1\). For \(n\ne0\) eventually \(m\ne0\). Divide the square by \(m^2\), put \(\theta=\ell/m\), and observe \(\theta\to1-\delta, k/m\to-\delta(n-1),H\to n\delta\). The limiting expression is \((1-n\delta)[-3+(4-n)\delta]\). Its sign gives the table. At \(n=0\) take the separate chart above, where \(\theta\to(1-\delta)^2, \theta B_Y-B_Z\to1-(1-\delta)^2, H\to0\). The square gives \(1-4(1-\delta)^2\ge0\).

If \(e=o(d)\), every winding in fact satisfies \(\liminf\max(|b_{DE}|,|b_{ER}|)\ge3/5\) under the same growth assumptions. In that case the normalized coefficients tend to \((\theta,k/m,H)=(1,0,0)\), using the separate chart at zero winding. If both gaps were bounded by \(c<3/5\) on a subsequence, the two positive residues would have finite positive subsequential limits. Their limiting discriminant gives \(r/u\ge4\), whereas the relative-gap bounds and \(P(d),P(s)\to1\) give \(r/u\le(1+c)/(1-c)<4\).

**Numerical surface test.** Evaluating the joint discriminant on all 17,932 stored projected coordinates at 60 decimal places, with a relative sign margin of \(10^{-12}\), gives the following counts. In winding order −3 through 4, the numbers of negative tests are 802, 869, 898, 815, 2,124, 1,661, 1,423 and 1,454. On the inner-balance surfaces they are 95/393, 133/492, 147/480, 208/908, 707/707, 926/926, 712/712 and 776/776, respectively. All 1,690 sampled outer-balanced points had a nonnegative or unresolved test. The negative counts refer to the hypothetical joint residue values at the measured parameters, not to the actual residues, whose discriminant is a square. [Accepted data and controls](five-rod-surface-map.md)
