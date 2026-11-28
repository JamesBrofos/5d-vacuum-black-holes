# A positive coordinate ratio for the last two one-sided balanced corners

In any fully balanced signed one-sided ring with extra finite axes and smooth ordinary lattice junctions, let \(Y=h+s\) and \(Z=h+S\) denote the penultimate and last ordinary coordinates measured from the lower horizon endpoint. Then
\[
       \frac{Y}{Z}>\frac1{40},\qquad \frac{q}{r}>\frac1{40},\qquad
                  \frac{s}{S}>\frac{3}{6400}.                            \tag{1}
\]
Here \(r=\sqrt{P(s)},q=\sqrt{P(S)}\) are the common doubled angular magnitudes. The result concerns any number of intervening smooth axes and either spin. A four-rod ring has no penultimate ordinary coordinate. Earlier compactness arguments put the total and penultimate lengths away from zero without giving an explicit ratio. [One-sided size and spin bounds](ring-one-sided-size-spin.md)

Put \(y=1/q<1/2,\ v=q/r,\ \mu=Y/Z,\ C=Zq,\ c=Yr\), and write \(z=f_1^E/(S-s)\in(1/2,1)\). The terminal angular projections on the left upper square have \(c_Y^2=z^2/r,\ c_Z^2=1/q\). If \(w_i\) denote the shifted horizon amplitudes, write \(K_i=w_i/c_i\) at these two nodes. The native relation \(Y K_Y-ZK_Z=\omega_1(Z-Y)/z\) holds with either sign of angular velocity. In the [signed horizon ellipse](ring-prefix-sign-obstruction.md) set \(b=z\mathbf c+(Y\sqrt r/e)e_Y-(zZ\sqrt q/e)e_Z\) with \(e=Z-Y\), choosing the two upper pole orientations so \(c_Y=z/\sqrt r,c_Z=1/\sqrt q\). If \(H_i=j_2(w_i+\eta c_i)\) and \(\eta=\omega_2-f_0^L\), then
\[
 b\cdot H=j_2\omega_1,\quad b\cdot\mathbf c=-zT,\quad
 T\|b\|^2+(b\cdot\mathbf c)^2=T[(Y^2r+z^2Z^2q)/e^2-z^2].
\]
Use \(j_2^2=T\gamma(h+\gamma)>0\) and write \(w=\omega_1^2\). The ellipse therefore gives
\[
 w\le(1-w-H_-)[(Y^2r+z^2 Z^2q)/e^2-z^2] .
\]
The bracket is positive since \(w>0\). Solving for \(1-w\) and dropping the strict horizon cost yields
\[
 1-w\ge \frac{y(1-\mu)^2}{z^2+\mu^2/v+(1-z^2)y(1-\mu)^2}
 \ge y\frac{(1-\mu)^2}{1+\mu^2/v}=:yA .
\]
Writing \(m=q(1-\alpha\omega_1)\), the inequality \(2\alpha\omega_1\le\alpha^2+w\) and the terminal time value \(1-\alpha^2\ge Z(1-y^2)\) give \(2m\ge W+A\), where \(W=C(1-y^2)\). On the other hand the first-pole tail gives \(m^2<C/(1+Z)\le W\), because \(S\ge y^2/(1-y^2)\). Hence
\[
                          (1-\sqrt W)^2<1-A.                              \tag{2}
\]
[Terminal time value and starred lengths](ring-terminal-time-value.md) · [First-pole tail](ring-first-confluent-pole.md)

Suppose \(\mu\le m_0=1/40\). The terminal time value gives \(\mu<v(1-y)\), while the ratio of starred lengths gives \(\mu>s/S\ge v^2(1-y^2)/(1-v^2y^2)\). Thus \(A\ge(1-m_0)^2/[1+m_0(1-y)]\) and \(v(1-y)<\sqrt{m_0(1-y)/(1+y)}\). The terminal-pressure bound gives \(c\le[(1+y)(1+\sqrt{1-v(1-y)})^2]^{-1}\). Finally \(C^2(1-y^2)=Z+h+\gamma+h(h+\gamma)/S<Z(1+2\mu)+c^2\) since \(sS>h(h+\gamma)\), \(h,s<Y\) and \(\gamma<c^2\). In particular
\[
 W^2<y(1+2m_0)W+
 \frac{(1-y)/(1+y)}{(1+\sqrt{1-\sqrt{m_0(1-y)/(1+y)}})^4}.              \tag{3}
\]
The resulting single-variable inequalities contradict (2). For a check using only monotone endpoint evaluations, divide \([0,1/2]\) into 128 equal closed intervals \([a,b]\). On each interval put \(D\) equal to the last fraction in (3) at \(a\), \(B=b(1+2m_0)\), \(W_+=(B+\sqrt{B^2+4D})/2\), and \(A_-=(1-m_0)^2/[1+m_0(1-a)]\). Then \(W<W_+<1\), and directed interval arithmetic gives \((1-\sqrt{W_+})^2+A_--1>1/6000\) on every interval. This supplies the first inequality in (1). The remaining two follow from \(\mu<v(1-y)\) and the starred ratio. [Exact scalar subdivision and native upper-projection checks](https://github.com/JamesBrofos/5d-vacuum-black-holes/blob/research-record/scripts/ring_one_sided_coordinate_ratio.py)
