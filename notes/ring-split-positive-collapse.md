# No total collapse at any fixed nonzero singleton winding on the six-rod split

**Hand extension independently reviewed.** In the signed, mass-normalized six-rod system fix the smooth ring order \(L,A=R,D=(b,1),H,E=(b,1),R\) with arbitrary nonzero integral \(b\). No sequence has both total length \(Z\to0\) and all three ordinary relative conical gaps tending to zero. The diagonal cases were [excluded separately](ring-split-six-no-diagonal-collapse.md), and the [higher-winding collapse estimates](ring-split-winding-collapse.md) exclude both winding-two sectors and the negative spatial jump at every fixed larger winding. This note handles the remaining positive jump for every \(b\ge3\), after orientation. All length ratios and absolute magnitudes of the conical errors remain unrestricted.

## The two inner pressures share the outer time mass

Pass to a subsequence as in the preceding result. Below, \(M,U,B,V,X,A\) denote the limiting right total, right outer mass, right horizon mass, left inner ordinary mass, left horizon mass, and left outer mass, respectively. Write \(Q=\lim W/Z\), \(J_*=|(b+1)M-1|\), and \(z\) for the limiting first spatial jump in the complement \(L\) on \(A\). The previous argument gives
\[
 \tfrac1{b+2}\le M\le\tfrac1b,\quad B+U=M,\quad A+V+X=1-M,
 \quad 1\le z\le b,\quad
 Q\le\min\{1/[b(b+1)],(M-J_*)^2/(1-M)\}.
\]
Also \(\alpha\to1,\ \beta\to-1,\ \tau\to z\). Before taking the limit the first pressure gives \((dP)^2\le(1+o(1))(d^2+d+E_R)\), since \(d/Y,d/Z\le1\). Thus \(\lim dP\le\sqrt M\), whence
\[
 \sqrt{(1-Q)M}\le A\le\sqrt M/(1-Q).
\]
Here the lower bound was proved in the preceding note, and for the upper bound use \(Y/d\le Z/d\to1/(1-Q)\).

Define \(K=\lim(l+h)r_0=V/z^2\) and \(\lambda=\lim l/(l+W)\). The [two inner pressures before balance](ring-split-affine-time.md), using outgoing and incoming magnitudes \(r_0,r\) and \(q,q_R\), give
\[
 (l+h)^2r_0r>B+\frac{l}{l+W}U,\qquad
 W^2qq_R>X+\frac W{l+W}V .
\]
All quantities in these two strict comparisons refer to the original data prior to passage to the limit. Since \(r/r_0,q/q_R\to1\) and \(Wq_R=U/\alpha^2\) there, in the limit
\[
 K^2\ge B+\lambda U,\qquad U^2\ge X+(1-\lambda)V.
\]
Thus \(X\le U^2\), and when \(V>0\),
\[
              K^2\ge M-U^3/V.
\]
Moreover the two horizon radicals and the unit upper bound on the limiting native determinant products give \(J_*^2\le BM\) and \(J_*^2\le X(1-M)\). In particular \(U\le M-J_*^2/M\), \(U\ge J_*/\sqrt{1-M}\).

The first native mixed pole expresses \(A\) as a convex combination of \(1-(1+z)M\) and \((b-z)V/z\). Its two provenance weights are \(\lim s/d,\lim l/d\), and either may be zero. It suffices to show that either \(z<1\) or both entries exceed \(A\).

## All windings at least five

Here \(M\le1/5,\ Q\le1/30\). The bounds above give
\[
 A<7/15,\quad V\ge1-M-A-U^2>2/7,
 \qquad K^2\ge M(1-M^2/V)>6M/7.
\]
Since \(z^2=V/K\le1/K\), we obtain \((Mz)^4<(7/6)M^3<1/81\). Thus \(1-(1+z)M>1-1/5-1/3=7/15>A\). Also \(z^4<7(b+2)/6\); the increasing function \(6b^4/[7(b+2)]\) already exceeds \((8/3)^4\) at five. Therefore \((b-z)V/z>(5/3)(2/7)>7/15>A\). This excludes the whole unbounded winding range in the positive-jump sector.

## Windings three and four

For these two integers the same comparisons close on short rational intervals of masses. For an interval \([m,m']\), first lower-bound \(J_*\) by \(j=\max(0,(b+1)m-1,1-(b+1)m')\) and upper-bound \(U\) by \(u=m'-j^2/m'\). Reject if this violates \(U\ge j/\sqrt{1-m}\). The preceding displayed bounds give
\[
 q=\min\{1/[b(b+1)],(m'-j)^2/(1-m')\},\quad
 A_+=\sqrt{m'}/(1-q),\quad A_-=\sqrt{(1-q)m},
\]
\[
 v_-=1-m'-A_+-u^2,\quad v_+=1-m-A_-,\quad
 k^2=\max\{j^2/m',\,m-u^3/v_-,\,0\}.
\]
Here \(Q\le q,\ A_-\le A\le A_+,\ v_-\le V\le v_+\). On cells using the last formula, \(v_->0\) and \(k>0\), so \(z\le z_+=\sqrt{v_+/k}\). Either \(z_+<1\), or both \(1-(1+z_+)m'>A_+\) and \((b-z_+)v_-/z_+>A_+\).

| Winding | Successive interval endpoints |
|---|---|
| 3 | \(1/5,7/30,1/4,31/120,4/15,11/40,17/60,3/10,1/3\) |
| 4 | \(1/6,5/24,1/4\) |

The [exact checker](https://github.com/JamesBrofos/5d-vacuum-black-holes/blob/research-record/scripts/ring_split_positive_collapse.py) verifies these strict rejections with outward rational square-root bounds, the all-winding constants, and the native pressure comparisons on two signed rotating controls with unequal ordinary magnitudes. The balanced one-axis ring controls have no second ordinary corner on the longer side. A positive lower bound on total length for any exactly balanced fixed winding follows by contradiction; the proof supplies no numerical value for it.

A fresh check reproduced all ten rational subdivisions at windings three and four and the uniform estimates for every larger winding. [Primitive signed Lean control](../lean/VacuumBlackHoles/PrimitiveRingChainWitness.lean) · [Doubly spinning four-rod control](../lean/VacuumBlackHoles/TwoSpinRingWitness.lean)
