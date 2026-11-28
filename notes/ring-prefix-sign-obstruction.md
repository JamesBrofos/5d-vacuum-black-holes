# A negative weighted prefix is necessary on a balanced returning chain

Take any fully balanced signed one-sided index-zero bubble ring with positive horizon and primitive unit lattice junctions. Orient its terminal pair as \(D=(1,1),E=L\), and write \(G,M\) for the quantities in the [global angular kernel](ring-returning-global-kernel.md) and [prefix mixed moments](ring-terminal-cross-kernel.md). In particular \(M=\sum_{h<x_i<Y}(x_i-h)a_i\) is a signed sum; the letter \(G\) includes the interior spatial jumps and the squared lower \(E\) readings. Then
\[
                         G+qM<-\gamma/32 .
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
The negative upper mass \(-zt\) at \(Y\) need not have a fixed sign here. Its shifted horizon relation gives
\[
 sr t+(s+\epsilon)z\le\sqrt{\gamma U}\sqrt{2m/v},\qquad
 \epsilon\ge U-\sqrt{\gamma U},\qquad U=h+\gamma .
\]
Here \(j_2^2=T\gamma U,\ T<1\), and \(|w_Y|^2\le1-\omega_1^2\le2m/q\) because \(1-\alpha\omega_1=m/q\), \(|\alpha|<1\). Maximizing the quadratic in \(\sqrt{U/\gamma}\) gives
\[
 v(1-z)sr t\le \gamma\frac{1-z}{4z}
            [\sqrt{2m}+\sqrt v\, z]^2
      \le \frac\gamma4[\sqrt{2m}+\sqrt v/2]^2.
\]
For the last inequality expand the square: \((1-z)/z\), \(1-z\) and \(z(1-z)\) are all nonincreasing for \(1/2\le z\le1\).

If \(v\le2/3\), then \(s(r-q)/\gamma>6/5\) and \(m<1\). Even replacing \(\sqrt v\) by one, subtraction of the upper spin bound and \(1/4\) leaves \(6/5-1/4-(\sqrt2+1/2)^2/4>1/32\). If \(v\ge2/3\), then \(y<1/3\). Since \(s/S\ge v^2(1-y^2)/(1-v^2y^2)\) by the starred lengths, we have \(C=cv/(Y/Z)<c/[v(1-y^2)]\). Also \(k>v^2\). The universal pressure estimate yields \(C<(1-v^2)/[2v(1-y^2)]\le15/32\). The first-pole tail gives \(m^2<C\), so \(m<7/10\). Here \(s(r-q)/\gamma>1\), leaving \(1-1/4-(\sqrt{7/5}+1/2)^2/4>1/32\). The two strict margins imply the claim. The four-rod Pomeransky–Sen'kov ring lacks the two separate terminal ordinary nodes needed by the mixed and global horizon bounds.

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
Here \(W(s)<1/2\), \(x\ge a\), and \((1+t)^{1/4}\le1+t/4\). For \(u\le0\), the first two terms of the prefix are now at least \(a(1-|u|)+b/2>0\). The rest are nonnegative and \(G_0>0\). This contradicts the strict negative-prefix bound. [Exact scalar checks](../scripts/ring_prefix_sign_obstruction.py)
