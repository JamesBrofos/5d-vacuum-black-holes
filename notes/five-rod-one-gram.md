# Removing the lower E pole at winding one

**Exact algebra, independently reviewed.** Put \(n=1,\ m=0,\ r=2r_E^-,\ u=2r_R^-,\ q=-2r_E^+,\ a=-f_0^R,\ v^2=1-a^2,\ z=f_1^E/e\), and let \(Y=h+d,Z=Y+e,S=d+e\). The [outer-corner Gram decomposition](five-rod-outer-gram.md) implies
\[
 q>1+(Y/Z)r
\]
on the full signed symmetric winding-one system at positive lengths.

In the E frame the three outer Gram rows are time minus \(f_0^E\) times the E axis, the row \((0,-1/(y-Z), f_1^E/(y-Z))\), and the E axis. Consequently the residue at \(Y\) is \(C_Y=r(-f_0^E,-z,1)^T(-f_0^E,-z,1)\). Removing it from \(A\) leaves the sum of a negative and a positive rank-one matrix, hence each principal two-by-two minor is nonpositive. In the time and E rows the determinant is
\[
 v^2(r-q+1)-r(q-1)(f_0^E)^2\le0 .
\]
This forces \(q>1\). The time-row identity at \(Z\) gives \(v^2>(Y/e)r(f_0^E)^2\), since the pressure is strictly larger than one. Thus \(r-q+1<(q-1)e/Y\), as claimed.

**Exact consequence.** At joint balance this requires
\[
 (h+d+e)\bigl(\sqrt{P(d+e)}-1\bigr)>(h+d)\sqrt{P(d)} .
\]
Write \(\gamma=j_2 f_0^L\ge0\). On \(h+\gamma\ge1/4\), put \(T(l)=(h+l)\sqrt{P(l)}\). Then
\[
 T(l)^2=(l+h+1/2)^2+h+\gamma-1/4+h(h+\gamma)/l .
\]
Hence \(T(l)>l+h+1/2\). Its derivative is \([2l+2h+1-h(h+\gamma)/l^2]/[2T(l)]<1\). Integration from \(d\) to \(d+e\) gives \(T(d+e)-T(d)<e<Z\), incompatible with the joint inequality. Thus winding-one joint balance demands \(h+j_2 f_0^L<1/4\). The same verification works for the weaker, box-dependent test whenever \(T(d+e)-T(d)\le Z\).

At the winding-one rational rotating witness the hypotheses hold and \(h=3242529/5793154>1/4\). The signed winding-zero family approaching the balanced four-rod ring by E-collapse has q and r tending to 8/3 and Y/Z tending to one. Thus q−1−(Y/Z)r tends to −1 there, reversing the winding-one conclusion. [Winding-zero control](five-rod-collision.md) On the winding-one extremal branches \(h+\gamma\to0\) on the singly spinning slice, and both relative gaps can approach zero. [Signed witness and ring control](five-rod-singly-spinning.md) · [Extremal branches](five-rod-extremal-surfaces.md)

**Numerical.** The length and pressure test rules out every one of the 3,916 stored winding-one projections as a possible jointly balanced projection. The maximum of \(\sqrt{P(S)}-(Y/Z)\sqrt{P(d)}-1\) was about −0.000448 on the outer surface and −0.547096 on the inner surface. These finite evaluations do not establish a global bound in the remaining region.
