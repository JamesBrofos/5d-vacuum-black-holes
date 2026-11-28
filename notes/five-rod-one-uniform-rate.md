# A relative-gap bound throughout the winding-one extremal neighborhood

**Exact limit argument, independently reviewed.** Consider the fixed-winding-one collapse \(h,d,e\to0\), \((j_1,j_2,\omega_1,\omega_2)\to(1,0,1,0)\), with both finite potential pairs tending to zero. There are a neighborhood of these data and a constant \(c>0\) such that all signed symmetric positive-length five-rod points there satisfy
\[
 g:=\max(|b_{DE}|,|b_{ER}|)\ge c\sqrt h.
\]
This applies on either exactly balanced surface and also away from both surfaces. The known signed families have \(g/\sqrt h\to5/2\), so a stronger uniform order than \(\sqrt h\) is impossible. The argument uses the signed residues of (19), (20), both corner products and the first-pole time skew in the common-endpoint transfer conventions of (106), (119), (143)–(147). [Branch and threshold controls](five-rod-extremal-surfaces.md) · [Two nonzero spins](five-rod-two-spin-branches.md)

The [pressure-difference proof](five-rod-one-extremal-rate.md) supplies explicit constants and allows bounded second velocity. The determinant proof below also gives a bound in terms of the two separate scales \(\sqrt S\) and \(h/\sqrt S\).

## Quantities controlled on an approaching sequence

Suppose there is a sequence approaching the indicated point with \(g/\sqrt h\to0\). This is precisely what failure of every local bound would give. Use \(p,r,q,u,z,Y,Z,S,\theta=d/S,\mu=Y/Z\) from the [three-axis note](five-rod-one-axes.md). Now the two raw gaps are free. The physical signs give
\[
 p=r(1+O(g)),\quad u=q(1+O(g)),\qquad pr=P(d),\quad qu=P(S).
\]
Since \(f_0^L\to0\), the [left-axis bound](five-rod-left-spin-bound.md) gives \(j_2=o(h)\) and \(P(l)/(1+1/l)\to1\) uniformly for positive \(l\). Thus \(r\sqrt d\to1,\ u\sqrt S\to1\). Write \(k_*=(q-1)/r\). The [time/E minor](five-rod-one-gram.md) gives \(k_*>\mu>\theta\), and \(k_*/\sqrt\theta\to1\).

For general gaps the combined lower-pole matrix \(A=C_0+C_h\) is still the sum of one positive and one negative rank-one matrix. The joint matrix from the three-axis note must be changed by using \(q\) for the balanced outer residue in its displayed formula, adding \(p-r\) to entry DD and subtracting \(u-q\) from entry RR. Set \(B=1-z^2, T=z(2-z)\). The kernel contractions are
\[
 dY[p-r(1-z)^2]+e^2B-SZ(u-qz^2)=0,\qquad
 d^2[p-r(1-z)^2]+e^2B-S^2(u-qz^2)\le0 .
\]
Subtract \(d/Y\) times the equality from the inequality. Then \(u-qz^2\ge(e/S)(1-z^2)\); hence \(z^2\le(u-e/S)/(q-e/S)=1+O(g)\), since \(q\to\infty\) and \(0<e/S<1\).

In the spatial coupling let \(A(y)=(1,1)p(y)\), \(B_0(y)=(0,1)p(y)\), where \(p(y)=(1,0)^T+\omega_1(j_1,j_2)^T/y\) is the projection column, distinct from the scalar residue \(p\). Then, for the actual residues,
\[
 u=H+(1-z)(\tau r z+\kappa),\qquad H=(e/S) A(Z),\quad
 \tau=dA(Z)/(S A(Y)),\quad \kappa=\tau B_0(Y)-B_0(Z).
\]
Indeed the lower E gauge gives \(Q_Y=zr\) and the outer contraction gives \(u=H+(1-z)Q_Z\). Here \(A(y)=(y+\omega_1(j_1+j_2))/y\), so \(ZA(Z)\to1,\ \tau/(\theta\mu)\to1\), and \(B_0(Y),B_0(Z)\to0\) since \(j_2=o(h)\). Thus \(\kappa=o(1)\). Also \(\tau r/u=(1+o(1))\sqrt\theta\,\mu\le1+o(1)\). Bounded \(z\) and \(z(1-z)\le1/4\) imply
\[
  3/4-o(1)\le H/u\le O(1),\qquad 1-\theta=e/S\asymp Z/\sqrt S .
\]
The constants in \(\asymp\) are positive and bounded along the sequence. [General coupling](five-rod-joint-identity.md)

After taking subsequences one can assume \(S/h\) converges in the extended nonnegative reals. If its limit is positive or infinite, \(Z/\sqrt S\to0\), so \(\theta\to1\). If \(S/h\to0\), then \(\mu\to1\), and \(\mu<k_*=(1+o(1))\sqrt\theta\) again gives \(\theta\to1\). Hence \(\mu,k_*\to1\) and \(r/q\to1\). Divide the first kernel equation by \(SZr\). Every accumulation point of bounded \(z\) obeys \(T=B\), so \(z\to1/2\).

## Stability of the determinant contradiction

Let \(J\) be the joint matrix of the three-axis note with parameters \((r,q,z)\), so the actual matrix differs diagonally by \(p-r\) and \(q-u\). Each entry of \(J\) and \(A\) is \(O(r)\), and their entrywise difference is \(O(gr)\). Since \(\det A=0\), multilinearity of the determinant gives \(\det J=O(gr^3)\). The exact joint determinant polynomial reads
\[
 \det J=k_*r^3(B-k_*T)-rq B(k_*-B).
\]
As \(z\to1/2\) and \(k_*\to1\), both \(B\) and \(k_*-B\) stay strictly positive. It follows that \(T/B\le1/k_*+O(g)\).

Put \(\delta=e^2/(SZ)=(1-\theta)(1-\mu)\to0\). The mixed kernel equality is
\[
 (q-\delta)B=\theta\mu\{rT+(p-r)\}+q-u .
\]
Using \(q=1+k_*r\), dividing by \(Br\), and applying the determinant estimate yield
\[
 (1-\delta)/r + k_*-\theta\mu/k_* \le O(g).
\]
Here \(k_*-\theta\mu/k_*\ge\mu-\theta\) by \(k_*>\mu>0\). The first term is asymptotic to \(\sqrt S\), while \(\mu-\theta=(h/Z)(e/S)\asymp h/\sqrt S\). Hence \(\sqrt S+h/\sqrt S\le O(g)\). The left side is at least \(2\sqrt h\). This contradicts the chosen sequence and proves the full-neighborhood assertion.

The fixed-winding-one analytic branches witness both kinds of separate balance under the stated hypotheses. At winding zero the known inner branch has \(d/S\to0\) and a different spatial Gram coefficient at infinity. The winding-one argument forcing \(d/S\to1\) therefore cannot be carried over to the winding-zero branch. Winding zero has a separate global estimate from the outer corner. [Winding-zero control](five-rod-zero-extremal.md) · [Global outer estimate](five-rod-winding-gap.md)
