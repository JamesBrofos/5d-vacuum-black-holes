# Three angular rows on the two-axis side of a six-rod split ring

**Status.** Independent review accepted the kernel, signed moment and winding bounds.

Consider the original signed, mass-normalized system with order \(L,A,D,H,E,R\), \(v_L=(0,1),v_R=(1,0)\). After the two nonzero exterior slopes have been excluded, orient \(v_A=(1,a)\), \(v_D=v_E=(b,1)\), \(ab=0\). This order allows either relative ordering of the exterior residues. Use the complement \(L\) on \(A\). Put \(s=\lambda_A\), \(l=\lambda_D\), \(e=\lambda_E\), and \(h=\lambda_H\); the five nodes are \(0,s,d=s+l,Y=d+h,Z=Y+e\). Write \(z=f_1^A/s\).

**A necessary jump on the zero-slope two-axis side.** Suppose \(a=0\), so the outer axis \(A\) is parallel to \(R\). Suppose its two ordinary corners balance. If \(|z|<1\), then \(b=\pm1\), \(bz>0\), and \(|z|>1/2\). For an even integer \(b\), including \(b=0\), the stronger alternative \(\lvert f_1^A\rvert>s\) is necessary. In particular, in the spin-exterior subclass and this placement a vanishing or small spatial jump on \(A\) excludes full balance at arbitrary spins. Primitivity alone allows \(b\) to be odd. [Spin parity of rod vectors](ring-terminal-topology.md)

## Native three-row moment

In the native frame on \(A\), the adjacent angular rows give the pointwise identity
\[
       (y-s)D=yL+[b(y-s)+sz]A .
\]
Indeed \(v_D=L+b A\), since \(ab=0\). Multiplying the two neighboring transfers in LT (106) in the common \(A\) frame gives the indicated spatial upper jump and kills the time jump. Thus the three-row angular Gram matrix has affine kernel \(v(y)=(y,b(y-s)+sz,s-y)^T\). In the following all residues are in \(y=2k\) and \(v'=(1,b,-1)^T\).

Let the balanced doubled magnitudes at \(0,s\) be \(P,r\). The residues of the three rows at those nodes are
\[
 M_0=-P(1,0,0)^{\otimes2}+P(0,1,b-z)^{\otimes2},\qquad
 M_s=-r(-z,1,0)^{\otimes2}+r(0,0,1)^{\otimes2}.
\]
Each mixed entry between opposite sides of a node is regular, and the kernel fixes the extra same-side component. The coefficient at infinity is \(I=(0,1,b)^{\otimes2}-(1,a,1)^{\otimes2}\). With \(K=M_0+M_s-I\), define \(\Phi(i,j)=v(i)^TKv(j)\). Direct contraction gives
\[
 \Phi(i,j)=s^2[(1+az)^2-z^2] - P(1-z^2)ij+r[1-(b-z)^2](s-i)(s-j).
\]
Alternatively \(K=-\sum_{x=d,Y,Z}M_x\). Each such residue annihilates \(v(x)\). The derivative weights \(\gamma_x=-v'^T M_x v'\) satisfy \(\gamma_d\ge0,\gamma_Y\le0,\gamma_Z\ge0\), since the three rows precede each pole and the upper horizon pole has the exceptional sign. Consequently
\[
  \Phi(i,j)=\sum_{x=d,Y,Z}(i-x)(j-x)\gamma_x,\qquad
  \Phi(d,Y)=(Z-d)(Z-Y)\gamma_Z\ge0 .
\]
These relations also give \(\Phi(d,Z),\Phi(Y,Z)\ge0\). [Native mixed residue signs and infinity coefficient](general-index-form.md)

To see the stated jump restriction, write \(p(t)\) for the balanced unit-corner magnitude at horizon distance \(t\) on the left, so \(p(d)=P,p(l)=r\). From the time measure,
\[
 t^2 p(t)^2=t^2+t+\sum_{x>d} b_x\frac{t(x-d)}{t+x-d}
\]
is strictly increasing. In particular \(lr<dP\). This yields
\[
 P dY-r l(l+h)>Pds>s^2 .
\]
For \(a=0\), put \(B=1-z^2\), \(T=1-(b-z)^2\). If \(B>0\), the inequality \(\Phi(d,Y)\ge0\) now implies \(r l(l+h) T\ge(P dY-s^2) B>r l(l+h) B\). Hence \(|b-z|<|z|<1\), which forces the claimed sign and winding. If \(B=0\), the same pair implies \(T\ge0\). With even \(b\), integer arithmetic then gives \(T=0\): at \(z=\pm1\) the even possibilities are \(b=0,2z\). The polynomial \(\Phi\) would vanish identically. Substituting the three distinct pairs of horizon and terminal nodes isolates each \(\gamma_x\), so all three vanish. By semidefiniteness \(M_xv'=0\); together with \(M_xv(x)=0\) this puts the range of each \(M_x\) on the same line, as \(v',v(0)\) are independent. The \((L,A)\) principal minor of \(K\) at \(z^2=1,a=0\) is \(-(P-1)^2<0\), contradicting rank at most one. This excludes equality for the even windings.

## Reading the distant square

Let \(q=-2r_E^+\), without requiring the terminal corner to balance. Write \(c=-\operatorname{Res}_{Z}(A,E)\) and \(g=s/(Z-s)\). The mixed \((L,E)\) residue at \(Z\) is \(-1\). With the sign of the upper E amplitude chosen positive, the vector of upper angular projections there is exactly \((1,c,1+bc+g(1+zc))/\sqrt q\), by the kernel at \(Z\). In particular
\[
 \Phi(d,Y)=\frac{e(Z-d)g^2}{q}(1+zc)^2 .
\]
After subtracting this one square from \(K\), the remainder has rank at most two and at most one direction of each sign. This equality is specific to a solitary axis on the opposite side. When \(a=b=0\), the required \(z^2>1\) also forces
\[
 r(l+h)(Z-s)\le P YZ-s^2,\qquad
 \frac{(1+zc)^2}{q}>(P-1)(z^2-1).
\]
The first bound follows from \(\Phi(Y,Z)\ge0\). For the second, substitute the single-square formula and \(P dY-r l(l+h)>Pds\ge P s^2\); also \(e(Z-d)<(Z-s)^2\).

The [checker](https://github.com/JamesBrofos/5d-vacuum-black-holes/blob/research-record/scripts/ring_split_six_kernel.py) multiplies the original adjacent transitions symbolically for both primitive families \(ab=0\), and verifies the off-balance version of the full three-pole formula on exact signed six-rod controls. Deleting the first finite axis removes the pair of balanced corners used here, as required by the balanced four-rod ring. The strict large-jump branch remains open.

**Even-winding control.** The checker also solves the native equations at \((a,b)=(0,2)\), with each finite length, including the horizon length, equal to one. The static angular jumps are the three coordinates of a triangular rational Gröbner basis. A single degree-eleven real root isolated in \((-0.160727,-0.160725)\) yields every symmetry and lower-gauge equality and all ten strict endpoint signs, with \(0<z<1/2\). All three ordinary corners fail balance. Polynomial reduction in the same root verifies the affine moment and the distant square before imposing balance.
