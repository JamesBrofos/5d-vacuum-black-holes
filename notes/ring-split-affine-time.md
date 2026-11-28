# The first two finite axes measure both horizon time squares separately

**Independently reviewed hand proof.** Take the signed fully balanced six-rod diagram with order \(L,A=R,D=(b,1),H,E=(b,1),R\). Orient \(b,j_1>0>j_2,\ \beta=f_0^L<0\), and assume \(J=bj_1+j_2\ne0\). Let \(s,l,h,e\) be the lengths, \(d=s+l,Y=d+h,W=e+h,Z=d+W\), and \(P,r,q\) the balanced magnitudes at \(0,s,Z\). Use the integral complement \(L\) on \(A\), and put \(z=f_1^A/s,\ w=b-z\), \(m_0=-YP\beta,\ I=-j_2-zj_1\). At \(|z|\ge1\), a necessary condition at either spin is
\[
 I>\left(1-\frac{h}{2Y}\right)m_0,\qquad
 (z^2-1)(1-s/(PZ))<\frac{es}{Z(l+h)} .
\]
The second comparison bounds how close the first spatial jump must be to unit magnitude when the shorter side has little length relative to the left inner rod. The argument also gives two separate exact constraints for the finite native reconstruction. There is no assumption about the relative finite lengths or a lower cutoff on the horizon length.

## Isolating the two mixed squares

Write \(t_L\) for the left exterior time row, \(E_0,V,X\) for its weighted masses at \(0,s,d\), \(B,U\) for the right masses at \(Y,Z\), and \(C_L=1+E_0/Y+V/(l+h)\). The upper time squares on \(t_L\) at \(d,Y\) are \(X/h,(X+hC_L)/h\), respectively. The latter has the exceptional sign. Define the kernel contraction
\[
 \Phi(i,j)=(Pij-s^2)(z^2-1)+ r(s-i)(s-j)(1-w^2).
\]
For the three-axis rows \((L,A,D)\) the affine kernel vector is \(v(i)=(i,b(i-s)+sz,s-i)\), and \(\Phi(i,j)=\sum_{x=d,Y,Z}(i-x)(j-x)\gamma_x\) with \(\gamma_d,\gamma_Z\ge0,\ \gamma_Y\le0\). Thus \(\Phi(Y,Z)=hW\gamma_d\) and \(\Phi(d,Z)=he|\gamma_Y|\). [Three-axis kernel](ring-split-six-kernel.md)

Adjoin \(t_L\) and contract its mixed entries against \(v(i)\). The time/angle infinity terms vanish. The two ordinary near residues give \(-P\beta i-r\tau w(i-s)\), where \(\tau=f_0^A-\beta z\), and the distant terminal time column vanishes. Each remaining node contributes \(i-x\) times the mixed entry of its time square and the angular derivative \(v'\). Taking \(i=Y,d\) isolates the square at \(d,Y\), respectively. Since \(m_s=(l+h)r\tau\) and the first mixed reading is \(d m_0=sI+lw m_s\), the two isolated values before squaring are \(s(I-m_0)/l\) and \(s(I-dm_0/Y)/(l+h)\), respectively. Multiplication by the time and angular weights yields
\[
 W(s/l)^2(I-m_0)^2=X\Phi(Y,Z),\qquad
 e[s/(l+h)]^2(I-dm_0/Y)^2=(X+hC_L)\Phi(d,Z).
\]
[First mixed reading](ring-split-far-cross.md) · [Interior time row](ring-split-interior-time.md)

Taking \(\Phi(d,Z)/l-\Phi(Y,Z)/(l+h)\) cancels the term with \(w^2\). In the balanced system the remaining exact relation is
\[
 A(I-dm_0/Y)^2-B_*(I-m_0)^2=h(PZ/s-1)(z^2-1),\quad
 A=\frac{e}{(l+h)(X+hC_L)},\quad B_*=\frac{W}{lX}.
\]
Here \(B_*>A>0\). At \(z^2\ge1\) the right side is nonnegative. Consequently \(|I-dm_0/Y|>|I-m_0|\): equality of both squares would require \(I=dm_0/Y=m_0\), impossible. The midpoint criterion on the real line proves the strict spin comparison. Maximizing the left-hand quadratic over \(I\) gives \(AB_*(h m_0/Y)^2/(B_*-A)\) and hence
\[
 (z^2-1)(PZ/s-1)\le
 \frac{eW(P\beta)^2}{(l+W)X+W(l+h)C_L}
 <\frac{eP}{l+h}.
\]
The last comparison uses \(C_L>P\beta^2\). This proves the length bound.

## Time mass at the nearest opposite node

The two inner pressure laws also yield, with \(\lambda=l/(l+W)\),
\[
 [(l+h)r]^2>B+\lambda U,\qquad
 (Wq)^2>X+(1-\lambda)V+(W/Z)E_0.
\]
Indeed \(l(r^2-1)=1+B/(l+h)+U/(l+W)\), and \(e(q^2-1)=1+E_0/Z+V/(l+W)+X/W\). Multiply by \((l+h)^2/l\) and \(W^2/e\), respectively, and lower each coefficient. On \(|z|\ge1\), \(\tau^2>1\), and the right exterior bound gives \(\alpha^2>1\). Thus \(B<V^2,\ X<U^2\), since \(V=(l+h)r\tau^2,\ U=Wq\alpha^2\). The common radical \(N=|J|/\sqrt T\) then satisfies
\[
 N<\min\{V\sqrt{E_R+h},\ U\sqrt{E_L+h}\}.
\]
For example \(N^2=B(B+h+hU/W)\le B(E_R+h)\); the left identity gives the other comparison. [Time reconstruction](ring-split-time-reconstruction.md)

The [exact checker](https://github.com/JamesBrofos/5d-vacuum-black-holes/blob/research-record/scripts/ring_split_affine_time.py) uses unequal incoming and outgoing magnitudes on signed original-matrix controls for both diagonal and winding-two charts, at both projected-spin signs. Before balance the local expression for \(\Phi\) is \(s^2(1-z^2)+(Pz^2-P_0)ij+(r-r_0w^2)(s-i)(s-j)\), where \(P_0,r_0\) are the outgoing magnitudes at the two near nodes. The two isolated-square identities still hold with \(m_0=-YP_0\beta\). The checker verifies both mass comparisons with the native pressure products. The balanced four-rod controls satisfy their ordinary corner and lack this pair of near nodes.
