# A negative weighted prefix is necessary on a balanced returning chain

Take any fully balanced signed one-sided index-zero bubble ring with positive horizon and primitive unit lattice junctions. Orient its terminal pair as \(D=(1,1),E=L\), and write \(G,M\) for the quantities in the [global angular kernel](ring-returning-global-kernel.md) and [prefix mixed moments](ring-terminal-cross-kernel.md). In particular \(M=\sum_{h<x_i<Y}(x_i-h)a_i\) is a signed sum; the letter \(G\) includes the interior spatial jumps and the squared lower \(E\) readings. Then
\[
                         G+qM<-\gamma/2 .
\]
This sign condition is uniform in the number of preceding axes. The native estimates do not yet give its opposite on all returning chains.

Use the previous notation \(s,S,Y,Z,r,q,z,\ t=-m_Y/z, m=m_Z\), and put \(y=1/q,\ v=q/r,\ k=v(1-y),\ c=Yr,\ C=Zq\). We first record a length bound at every count:
\[
                      c<\frac{1-k}{2+v^2y(1-y)}<\frac{1-k}{2}.
\]
Indeed \(K=C/c>1/(1-y)\) by the coarse terminal time inequality. The exact pressure difference gives \(C^2-c^2<e(1+Z+Y)\), with \(e=cy(K-v),\ Z+Y=cy(K+v)\). Therefore
\[
 c<\frac{y(K-v)}{(1-y^2)K^2-(1-v^2y^2)}.
\]
The denominator is positive already at \(K=1/(1-y)\). The fraction decreases on this interval: its derivative numerator, after removing \(y>0\), is \(-(1-y^2)(K-v)^2-(1-v^2)\). Substitution at the left endpoint proves the bound. Also \(v<1-y\) and \(\gamma<(sr)c\) by the [retained time value](ring-one-sided-terminal-pressure.md) and the pressure equation. Thus
\[
          \frac{s(r-q)}{\gamma}>\frac{1-v}{c}>
               \frac{2(1-v)}{1-v+vy}>\frac2{1+v}.
\]

The global horizon square bounds the following exact reading:
\[
 G+qM+s(r-q)-v(1-z)sr t \le T\kappa\gamma/4<\gamma/4 .
\]
There is a sharper estimate of the spin term using the entire signed horizon row. At ordinary nodes let \(c_i\) be the left exterior upper amplitude, \(d_i\) the first finite upper amplitude, and \(w_i\) the shifted horizon upper amplitude. Write \(w=\omega_1^2,\ H_-= -2r_H^-,\ U=h+\gamma,\ \eta=\omega_2-f_0^L\). Set \(H_i=s_i d_i-(s_i+U)c_i=j_2(w_i+\eta c_i)\). The [two horizon row moments](ring-interior-one-side.md) give
\[
 \|c\|^2=1-T,\qquad \sum c_i w_i=T\eta,\qquad
 \sum w_i^2=1-w-H_--T\eta^2.
\]
Consequently \(\sum H_i c_i= j_2\eta=\epsilon-U\), and
\[
         \sum H_i^2-(\sum H_i c_i)^2=T\gamma U(1-w-H_-).
\]
The inverse of the positive matrix \(I-cc^T\) is \(I+cc^T/T\). Cauchy–Schwarz in this form gives, for arbitrary real \(b_i\),
\[
    (\sum b_i H_i)^2\le\gamma U(1-w-H_-)
        [T\sum b_i^2+(\sum b_i c_i)^2] .
\]

At \(Y\) choose the upper \(D\) orientation, so \(c_Y=z/\sqrt r\), \(d_Y=-t\sqrt r\). The one-coordinate reading yields
\[
 sr t+(s+U)z\le\sqrt{\gamma U(1-w-H_-)(Tr+z^2)} .
\]
For either sign of \(t\), maximizing the right side minus \(Uz\) over \(\sqrt{U/\gamma}\) gives
\[
 v(1-z) sr t<
 \frac{\gamma m(1-z)}{2z}(T+z^2/r) < \gamma/2 .
\]
Here \(1-w\le2m/q\) because \(1-\alpha\omega_1=m/q\) with \(|\alpha|<1\). Also \(T+z^2/r\le1-1/q\) by the distinct upper terminal and penultimate weights, while \(0<m<1\) by the first-pole tail estimate and \(z>1/2\). To see the uniform margin, subtract the horizon cost and spin upper estimate from \(s(r-q)\). For \(v\le1/2\) the margin divided by \(\gamma\) exceeds \(4/3-1/4-1/2>1/2\). For \(1/2\le v\le2/3\) it exceeds \(6/5-9/64-1/2>1/2\); here \(T\kappa/4<c^2<(1-v^2)^2/4\le9/64\), from the first-pole bound and \(k>v^2\). For \(v\ge2/3\), one has \(y<1/3\) and \(Y/Z>s/S\ge v^2(1-y^2)/(1-v^2y^2)\) by the starred lengths. Consequently \(C=cv/(Y/Z)<(1-v^2)/[2v(1-y^2)]\le15/32\). The tail bound \(m^2<C\) gives \(m<7/10\), reducing the spin loss to \(7/20\). The remaining margin exceeds \(1-25/324-7/20>1/2\). The global horizon square now proves the claim. The regular four-rod Pomeransky–Sen’kov ring has no pair of distinct ordinary terminal nodes. [Squared angular moments and the cross-kernel controls](https://github.com/JamesBrofos/5d-vacuum-black-holes/blob/research-record/scripts/ring_terminal_cross_kernel.py) · [Exact pressure checks](https://github.com/JamesBrofos/5d-vacuum-black-holes/blob/research-record/scripts/ring_prefix_sign_obstruction.py)

The zeroth earlier mixed sum has the opposite sign: \(G_0=\sum a_i=m+(1-z)t>0\). Indeed the terminal determinant forces \(\omega_1 f_0^E<0\) in this orientation, so \(t=-r(\omega_1f_0^E+zm/q)>-mz/v\). Since \(z(1-z)<1-z^2\le k<v\), this gives \(G_0>m[1-z(1-z)/v]>0\). The length-weighted \(M\) can be negative on signed unbalanced data. [Native seven-rod controls](ring-terminal-cross-kernel.md)

## The negative spatial jump in the seven-rod winding-two chart

Use the seven-rod order \(L,H,L,C=(1,2),D=(1,1),E=L,R\), with consecutive finite lengths \(d,a,b,e\). On \(C,D\) use complementary row \(L\); let \(u=f_1^C/a\) and \(t_D=f_1^D/b\). Then \(u\le0\) is impossible under full balance. Write \(x=d+a,\ s=x+b\), \(W(x)=(h+x)\sqrt{P(x)}\), and \(K=e[1+(1-z)t_D]/(b+e)\). The direct spatial transfers of the [seven-rod prefix](ring-returning-global-kernel.md) give
\[
 G+qM =a[1+(2-qK)u]+b(1+t_D)+q d G_0+\sum_{i<k-1}s_i E_i^2.
\]
The local \(C,D,E\) affine kernel with \(C=L+D\) gives \(t_D>-1/2\). In detail its contraction at \((h,Y)\), after subtracting the three last ordinary residues, is nonpositive by ordered lower-square support. Its explicit value is
\[
  -b^2(1+2t_D)-x b\sqrt{P(x)}[1-(t_D-1)^2]+qSe(1-m_{\rm loc})^2,
 \qquad m_{\rm loc}=1-b[1+(1-z)t_D]/(b+e).
\]
If \(t_D\le-1/2\), the first term is nonnegative and the second strictly positive. Hence \(K>(3/4)e/S\). Also \(e/S>1-Y/Z>1-k>2y-y^2\); the last inequality uses \(v<1-y\). Now \(y<1/2\) by the [terminal pressure bound](ring-one-sided-terminal-pressure.md), giving \(qK>(3/4)(2-y)>1\).

At the second ordinary node the shifted right mass is \(u^2/\sqrt{P(x)}\). The distinct first pole bounds the entire remaining lower interpolation sum strictly by \(w<1\), so \(u^2<W(x)\). Moreover \(x W(x)^2=x[(h+x)^2+x+2h+\gamma]+h(h+\gamma)\) increases strictly. Consequently
\[
  |u|<\sqrt{W(s)}(s/x)^{1/4}
     <\frac{1+b/(4a)}{\sqrt2}.
\]
Here \(W(s)<1/2\), \(x\ge a\), and \((1+t)^{1/4}\le1+t/4\). For \(u\le0\), the first two terms of the prefix are now at least \(a(1-|u|)+b/2>0\). The rest are nonnegative and \(G_0>0\). This contradicts the strict negative-prefix bound. [Exact scalar checks](https://github.com/JamesBrofos/5d-vacuum-black-holes/blob/research-record/scripts/ring_prefix_sign_obstruction.py)

In the same winding, the sector \(q\le3\) is excluded for positive \(u\) as well. Then \(y\ge1/3\), \(k<4/9\), \(z>2/3\), and the time maximum gives \(W(s)<[(4/3)(1+\sqrt5/3)^2]^{-1}<1/4\). Hence \(u<(1+b/(4a))/2\) and \(u^2<(1+b/(2a))/4\). Since \(qK\le3+\max(t_D,0)\), the full prefix is at least
\[
 a(1-u)+b/2+xp t_D^2-a u\max(t_D,0)
 \ \ge\ a(1-u-u^2/8)+b/2>0 .
\]
Here \(x\ge a,\ p>q>2\), and the last strict inequality uses the two displayed bounds on \(u\). Thus any solution in the winding-two chart would require both \(u>0\) and \(q>3\).
