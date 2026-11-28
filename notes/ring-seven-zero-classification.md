# Every seven-rod ring requires nonzero projected horizon spin

**Hand proof with an exact rational inequality check, independently reviewed.** In the signed, mass-normalized single-horizon system, assume positive lengths, primitive physical rod lines, unimodular ordinary junctions and full balance. At index zero, a diagram with four finite axes and both nonzero exterior angular momenta must have nonzero projection onto the common horizon rod. The one-sided case is excluded in Lean. The two-plus-two case is excluded even at nonzero projection. It remains to close the winding-two minus turn on the three-plus-one layout at exact cancellation. [One-sided classification](../lean/VacuumBlackHoles/RingOneSidedAllSpins.lean) · [Two-plus-two exclusion](ring-smaller-doubleton-classification.md) · [Previous three-plus-one reduction](ring-three-one-projected-zero.md)

Use the oriented rod list
\[
 L=(0,1),\quad A=R=(1,0),\quad B=(1,1),\quad D=(2,1),\quad H,\quad D,\quad R.
\]
At zero projection the physical spins are \((\sigma,-2\sigma)\) with \(\sigma>0\). The ordinary nodes are \(0,s,t,Z\), the horizon is \((d,Y)\), and \(W=Z-d,\ h=Y-d,\ e=Z-Y\). The common positive doubled pivot magnitudes at the ordinary nodes are \(P,r,r',q\). The previous reduction gives \(x=1/P\in(0,1/2)\) and \(1/2<z=f_1^A/s<1\). Write \(b=-f_0^L>0,\ \alpha=-f_0^R>1\) and \(\tau=f_0^A+bz\). The exterior signs, first angular Schur estimate and previous reduction give \(b^2\ge1-x,\ b<1,\ z<\tau<1\). Also \(q>P+1,\ q>7\). [Signs from the exterior time/spin product](ring-split-shifted-spins.md) · [First two ordinary pivots](ring-arbitrary-interior-time.md)

Define positive dimensionless readings
\[
 \rho=(Y-s)r\tau/\sigma,\quad k=T/\sigma,\quad m=YPb/\sigma,\quad a=(t-s)/t ,
\]
where \(T\) is the left time mass at \(t\). At zero projected spin, the horizon time masses vanish. The three left ordinary masses are \(\sigma m b,\sigma\rho\tau,\sigma k\); the right mass is \(U=\sigma\alpha\), with \(Wq\alpha=\sigma\). The local moment at \(t\) gives \((Y-t)r'=\sigma/k\) and the two-inner pressure bound gives \(0<k<1\). In particular
\[
         \sigma(\alpha+m b+\rho\tau+k)=1-h<1.                       \tag{1}
\]

**Two native readings of the first finite axis.** Choose the same sign for the upper column of every left angular row at \(t\), and write \(y=A_t/B_t\). The spin on \(B\) is \(-\sigma\), supplied solely by \(t\). The spin on \(A\) gives \(1=\rho-y\). At a later spectral coordinate \(u\), the three axial rows obey \((u-s)B=u L+[(u-s)+sz]A\). This follows by crossing the first length-\(s\) transfer on \(A\) in complement \(L\). Thus \(L_t/B_t=a-[a+(1-a)z]y\), while \(L_s/A_s=-z\). The three contributions to \(j_2=-2\sigma\) in order are \(-\sigma m, -z\sigma\rho,-\sigma L_t/B_t\). Substitution gives the signed affine relation
\[
                 m=(1-a)(2-z)+a(1-z)\rho .                            \tag{2}
\]
The earlier finite-axis Gram estimate gives \((\rho-1)^2<1+k^2\), and the weighted return of the repeated pair \(A,R\) gives \((\rho-1)^2<m b k\). Both follow before comparing \(\tau\) with one: the latter uses the cost at \(t\), strictly less than the mass at zero. Thus \(\rho<5/2\), \(m\le 2-z\le3/2\). [Finite-axis and repeated-generator estimates](ring-three-one-projected-zero.md) · [Native control of both signed moments](https://github.com/JamesBrofos/5d-vacuum-black-holes/blob/research-record/scripts/ring_seven_zero_classification.py)

**How much of the side separates its two interior readings.** Write \(l=d-s,\ l_t=d-t\). At distance \(v\) to the left of \(d\), the balanced ordinary magnitude satisfies \(p(v)^2=1+1/v+U/[v(v+W)]\). Hence \(v p(v)\) strictly increases and \(v(p(v)^2-1)\) strictly decreases. The two-node angular estimate gives \(r\le(P-1)/(1-z^2)\). Consequently
\[
 \frac l d>\frac{P^2-1}{r^2-1}>(1-z^2)^2,\qquad
 \frac{l_t}{l}<\frac{l_t/(l_t+h)}{l/(l+h)}<\frac{\rho k}{\tau}.
\]
The second inequality uses \(l_t r'<lr\) and the two local time-to-spin readings. Since \(a=(l-l_t)/t\) and \(t<d\), this implies
\[
                 a\ge(1-z^2)^2\max(0,1-\rho k/z).                     \tag{3}
\]

**Two restrictions on the mass.** The pressure at zero gives \(Y^2(P^2-1)>Y+UY/Z\). Set \(C=\rho z+k\), so that \(\sigma<1/(\alpha+mb+C)\). Also \(W=\sigma/(q\alpha),\ Y=m\sigma x/b\), whence \(Y/Z>1/[1+b/(m\alpha(1+x))]\) by \(q>P+1\). We obtain
\[
 (\alpha+C+mb)\left[\frac{b x}{m}+
     \frac{\alpha^2 b^2(1+x)}{m[m\alpha(1+x)+b]}\right]<1-x^2 .       \tag{4}
\]
Using only \(Y/Z>1/2\), the same pressure gives \(m^2\sigma(1-x^2)>\alpha b^2/2\). Since \(m\le3/2,\ b^2\ge1/2,\ \alpha\sigma<1\), this puts \(1<\alpha<3\).

The third exterior time moment gives \(3\sigma^2=1-h-(2+e)U+\sum_{u=0,s,t}(d-u)E_u>1-2\sigma\alpha-W\), using \(0<U<1\). Substitute (1) and \(W=\sigma/(q\alpha)\) to obtain, with \(M=mb+\rho\tau+k\),
\[
          M^2<3+\alpha^2+1/7+M/7,\qquad
          M<7/5+13\alpha/18.                                        \tag{5}
\]
For the last implication evaluate the first quadratic at the proposed affine upper bound. The result is concave in \(\alpha\) and takes the values \(3277/56700,433/6300\) at one and three. The affine upper bound lies above its positive root. [Third time moment](ring-exterior-third-moment.md)

**Exact scalar contradiction.** The five intervals for \((x,z,\rho,k,\alpha)\) are \([0,1/2],[1/2,1],[0,5/2],[0,1],[1,3]\). For each rational box label its lower endpoints \(x,z,r,k,\alpha\) and upper endpoints \(X,Z,R,K,\mathcal A\) in this paragraph only. Set
\[
 b_0=1-3X/5,\quad a_0=(1-Z^2)^2\max(0,1-RK/z),\qquad
 m_1=\min\left(2-z-a_0[2-z-(1-z)R],\frac{7/5+13\mathcal A/18-rz-k}{b_0}\right).
\]
On the box, \(b\ge b_0\) since \((1-3x/5)^2\le1-x\) for \(0\le x\le1/2\). Equations (2), (3) and (5) give \(m\le m_1\); the affine convex combination decreases in both the jump and the fraction \(a\). Discard a box if \(m_1\le0\) or \(m_1 K<\max(0,r-1,1-R)^2\). Otherwise test (4) at the lower \(x,\alpha\), with \(C=rz+k,b=b_0,m=m_1\). The left side increases with \(C,b,x,\alpha\) and decreases with \(m\); indeed it factors as \((b+(\alpha+C)/m)[bx+\alpha^2b^2(1+x)/(m\alpha(1+x)+b)]\). The right side decreases with \(x\). Failure of the strict inequality excludes the whole box. Bisect a remaining interval with largest width times its respective factor \((5,7,2,4,3)\), breaking ties in the written order. Exact rational arithmetic excludes all 2,023 terminal boxes within 31 bisections. The checker uses only rational arithmetic in this last comparison. [Exact subdivision and original-rod checks](https://github.com/JamesBrofos/5d-vacuum-black-holes/blob/research-record/scripts/ring_seven_zero_classification.py)

The singly and doubly spinning balanced four-rod rings have only one ordinary node and retain zero raw gaps. A rotating primitive seven-rod signed control in this same winding and turn reproduces the signed angular relation, all three original-matrix pressure products with separate pivots and the third moment. [Lean signed primitive control](../lean/VacuumBlackHoles/PrimitiveRingChainWitness.lean) · [Balanced two-spin control](../lean/VacuumBlackHoles/TwoSpinRingWitness.lean)

An independent choice of subdivision weights excluded 2,759 boxes to depth 31. A second certified winding-two minus-turn control attained \(z=0.5591742681844,\ \tau=0.7190374874849\) on the exact cancellation sheet and reproduced every signed moment. Its smallest absolute relative gap exceeded 0.29.
