Unfinished: The projection-gap proof and its checker were written before the pause. Independent review is pending. Check the signed horizon terms in (1), the monotonicity in (2)–(4) and the rational box bounds. The proposed gap is for the normalized projection `|2j₁+j₂|/√T`, with `T` the common balanced exterior determinant, and is `j₁²/1024`. The nonzero-projection diagram outside this gap remains open.

# A quantitative gap from zero projected spin on the winding-two seven-rod ring

Consider signed mass-normalized data with all positive rod lengths, primitive axes, smooth lattice junctions, parallel horizon neighbors and full ordinary balance. With four finite axes the only remaining diagram is, up to reflection and signs,
\[
 L,\quad A=R=(1,0),\quad C=(1,1),\quad D=(2,1),\quad H,\quad D,\quad R.
\]
Orient \(\sigma=j_1>0>j_2\). Let \(T>0\) be the common exterior determinant and \(X,B\) the left and right horizon time masses. Then
\[
  \max(X,B)>\frac{\sigma^2}{1024},\qquad
        \frac{|2j_1+j_2|}{\sqrt T}>\frac{\sigma^2}{1024}.
\]
These exclusions permit both signs of the projection and have no lower length cutoff. The second statement measures the projection relative to the exterior determinant. In particular it does not by itself bound the raw projection uniformly when \(T\) tends to zero. [Diagram reduction](ring-singleton-first-time.md) · [Exclusion at exact zero projection](ring-seven-zero-classification.md)

Use the ordinary nodes \(0,s,t,Z\) and horizon \((d,Y)\). Put \(l=d-s,\ l_t=d-t,\ h=Y-d,\ e=Z-Y,\ W=Z-d\). The balanced ordinary magnitudes at the four nodes are \(P,r,r',q\). Set \(x=1/P\), \(b=-f_0^L\), \(\alpha=-f_0^R\), \(z=f_1^A/s\) in complement \(L\), \(w=1-z\) and \(\tau=f_0^A+bz\). We have
\[
  0<x<1/2,\quad 1/2<z<\tau<1,\quad 1-x\le b^2<1,\quad
  \alpha>1,\quad q>\max(7,P+1),\quad W<d.
\]
Put \(\delta=(2j_1+j_2)/\sigma\) and define the positive normalized readings
\[
 m=YPb/\sigma,\quad \rho=(Y-s)r\tau/\sigma,\quad
 k=E_t/\sigma,\quad R_*=Wq\alpha/\sigma .
\]
Here \(E_t\) is the ordinary time mass at \(t\). Its positivity under the hypothesis below follows from the nonzero reading there. The masses at \(0,s,Z\) are respectively \(\sigma m b,\sigma\rho\tau,\sigma R_*\alpha\). Write \(M=mb+\rho\tau+k\). Then \(\sigma(M+R_*\alpha)+X+B=1-h\). Also \(\sigma^2\le E_R(E_R+W)<1\), since the total left mass \(E_L\ge Y(P-1)>e\). [Exterior spin bound](ring-exterior-third-moment.md) · [Local signs](ring-split-shifted-spins.md)

## The signed spin error at each remaining pole

Write \(\varepsilon=1/32\) and suppose both \(X,B\le\varepsilon^2\sigma^2\). The horizon radical gives \(|\delta|\le\varepsilon\): indeed \(\delta^2\sigma^2=T X(X+hC_L)\), \(T\le1\) and \(X+hC_L\le X+h+E_L-X\le1\), with \(C_L=1+\sum_{i<d}a_i\) the ordinary left time weights plus one. The singleton discrepancy and the horizon contribution on \(A\) satisfy
\[
 |R_*-1|\le\varepsilon,\qquad |e_A|\le\varepsilon,\qquad
 e_A=h u_d A_d/\sigma
\]
for the signed upper amplitudes \(u_d,A_d\) of the exterior time and \(A\). Both angular costs are below \(E_0=YPb^2<1\) by the repeated generator \(A-R\), with no restriction on \(\tau\). [Two weighted angular costs](ring-singleton-first-time.md) · [Horizon radical](ring-split-repeated-axis.md)

Define similarly \(e_C=h u_d C_d/\sigma\). The finite-axis Gram budget for \(C\) is \(G_C=P w^2+r\). Its minimizing shift \(v\) satisfies \(v^2(1+Pb^2+r\tau^2)\le G_C\), and \((C_d-vu_d)^2\le G_C\). Thus \(|v|<2\), using \(w<1/2,\ b^2>1/2,\ \tau^2>1/4\). Also \(hG_C<4(E_0+E_s)<4\). Consequently
\[
 |e_C|\le [\sqrt{XhG_C}+2X]/\sigma<2\varepsilon+2\varepsilon^2 .
\]
The spin on \(C\) is \((\delta-1)\sigma\). Write \(-K\sigma\) for its ordinary mixed spin contribution at \(t\). The finite-axis spin sum gives \(K=1-\delta+e_C\), hence \(|K-1|<4\varepsilon\), in particular \(K>0\). If \(y=A_t/C_t\), the corresponding spin sum on \(A\) gives \(Ky=\rho+e_A-1\); also \((Y-t)r'=\sigma K^2/k\). [Finite-axis Gram and spin moments](ring-finite-axis-spin.md)

Set \(a=1-s/t,\ a_d=1-s/d\). The affine transfer of \((L,A,C)\) gives
\[
 (i-s)C_i=iL_i+[(i-s)+sz]A_i\qquad(i=t,d).
\]
The left exterior spin has first two contributions \(-m\sigma,-z\rho\sigma\). Substituting this affine relation at the other two nodes and the signed spin sums just obtained gives exactly
\[
 m=(1-a)(2-z-\delta)+a w\rho+(a_d-a)(e_C-w e_A).                    \tag{1}
\]
Here \(0<a_d-a<1-a\). Thus \(m\le(1-a)(2-z+4\varepsilon)+a w\rho\). This retains the contribution from each of the two later nodes when the projection is nonzero. [Native affine transport](ring-split-six-kernel.md)

## Bounds for the additional time mass and the length fraction

At \(t,Z\) retain the opposite ordinary time masses \(\sigma\alpha R_*,\sigma k\) in the balanced pressures. With \(\kappa_t=(Y-t)r'\) and \(\kappa_R=Wq\), this yields
\[
 \frac{\kappa_t^2}{\sigma\alpha R_*}+\frac{\kappa_R^2}{\sigma k}>1.
\]
Indeed the respective lower bounds include \((l_t+h)/(l_t+W)\) and \(W/(l_t+W)\). Since \(\kappa_t=\sigma K^2/k\), \(\kappa_R=\sigma R_*/\alpha\) and \(\sigma(k+\alpha R_*)<1\), we have
\[
 k+\alpha R_*<\frac{K^4}{k^2\alpha R_*}+\frac{R_*^2}{\alpha^2 k}.
\]
If \(k\ge1+7\varepsilon\), its cube exceeds \((1+4\varepsilon)^4/(1-\varepsilon)\), while \(k>R_*\). The first summand would be below \(k\), the second below \(\alpha R_*\). Thus \(k<1+7\varepsilon\). The finite-axis norm for \(A\) gives \(y^2<1+(k/K)^2\) by its early unit/time pivot \(1+Pb^2>P-1\) and its \(t\) residual at \(r'>P\); the time/pivot ratio at \(t\) has magnitude \(k/K\). Hence \(|\rho-1|<\varepsilon+\sqrt{K^2+k^2}<19/10\). In particular \(\rho<29/10\), and (1) implies \(m\le2-z+4\varepsilon\le3/2+4\varepsilon\). A second Cauchy bound from \(A-R\) is
\[
              (\rho-1)^2\le mb(k+\varepsilon^2).
\]
It uses \((\rho-1)^2\sigma^2\le(E_t+X)E_0\) and \(\sigma<1\). [Two independent bounds on the first axis](ring-three-one-projected-zero.md)

Define \(g=(1-z^2)/[z(2-z)]\in(0,1)\). The first angular kernel at \(d,Y\) yields
\[
 (PdY-s^2)(1-z^2)\le r l(l+h)z(2-z).
\]
Since \(lr<dP\), it gives \((l+h)/d>g(1+h/d-x(s/d)^2)\), whence \(l/d>2g-1-gx\) using \(h/d<1\). The ordinary pressure monotonicity and \(r\le(P-1)/(1-z^2)\) also imply \(l/d>(1-z^2)^2\). For \(\eta=\rho k/(zK^2)\) we have \(l_t/l<\eta\): indeed \(l_t r'<lr\) implies \([l_t/(l_t+h)]/[l/(l+h)]<(l+h)r/[(l_t+h)r']=\rho k/(\tau K^2)\), and the left fraction exceeds \(l_t/l\). Therefore for
\[
 H_0=\max\{(1-z^2)^2,2g-1-gx\},\qquad
 a\ge \frac{H_0(1-\eta)}{1-H_0\eta}\quad\hbox{if }\eta<1 .             \tag{2}
\]
This follows by substituting in the exact \(a=(l/d)(1-l_t/l)/[1-(l/d)(l_t/l)]\), increasing in \(l/d\) and decreasing in \(l_t/l\). For \(\eta\ge1\) we use \(a\ge0\). [Angular jump bound](ring-arbitrary-interior-time.md) · [Three-row contraction](ring-finite-axis-spin.md)

## Two exterior tests and exact subdivision

From \(Y=m\sigma x/b\), \(W=R_*\sigma/(q\alpha)\) and \(q>P+1\),
\[
 Y/Z>1/[1+bR_*/(m\alpha(1+x))].
\]
The pressure at zero gives \(Y^2(P^2-1)>Y+\sigma R_*\alpha\,Y/Z\). For \(F=1-\varepsilon\), substituting the length and mass bounds yields
\[
 (F\alpha+\rho z+k+mb)
 \left[\frac{b x}{m}+\frac{F\alpha^2 b^2(1+x)}
                   {m[m\alpha(1+x)+Fb]}\right]<1-x^2 .             \tag{3}
\]
Both terms are monotone in \(R_*\) when this variable is replaced by its lower bound \(F\). Using just \(Y/Z>1/2\) gives \(m^2\sigma(1-x^2)>\alpha R_* b^2/2\). Since \(\sigma\alpha R_*<1\), we get \(1<\alpha<(3+8\varepsilon)/(1-\varepsilon)\).

The exterior third moment gives
\[
 (3+5\varepsilon)\sigma^2>1-2\sigma R_*\alpha-2B-W .
\]
Indeed its spin difference is \([(2-\delta)^2-1]\sigma^2\), its left time correction is nonnegative and \(h+eU<W\) for the terminal mass \(U<1\). With \(W=R_*\sigma/(q\alpha)\), \(B\le\varepsilon^2\sigma^2\) this gives, for \(Q=1+\varepsilon\),
\[
  M^2<3+5\varepsilon+2\varepsilon^2+(Q\alpha)^2+Q^2/7+QM/7 .       \tag{4}
\]
To check substitution, put \(s_0=1/\sigma>M+R_*\alpha\). The positive root of \(s_0^2-[2R_*\alpha+R_*/(7\alpha)]s_0-(3+5\varepsilon+2\varepsilon^2)=0\) exceeds \(s_0\), and hence exceeds \(M+R_*\alpha\). Evaluating at the latter gives (4).

The [checker](../scripts/ring_seven_projection_gap.py) uses rational intervals in \((x,z,\rho,k,\alpha)\) in the bounds above. On each rectangle it bounds \(a\) below by (2), \(b\) below by \(1-3x/5\), and \(m\) above by the smaller of (1)'s upper bound and the positive root bound (4) after subtracting \(\rho z+k\) and dividing by the lower bound on \(b\). Each square root is rounded upward with integer arithmetic to the next multiple of \(10^{-5}\). The turn bound decreases in \(z,a\) because \(\rho<29/10\) and \(z>1/2\). Discard a box if \(m\le0\), if \((\rho-1)^2\le m(k+\varepsilon^2)\) fails with the respective extreme bounds, or if (3) fails with lower bounds on \(b,\rho,z,k,x,\alpha\) and an upper bound on \(m\). The left side of (3) factors into \([b+(F\alpha+\rho z+k)/m][bx+F\alpha^2b^2(1+x)/(m\alpha(1+x)+Fb)]\), which has precisely those monotonicities. Bisecting with widths weighted by \((5,7,2,4,3)\) discards 12,791 boxes within depth 37. There is consequently no solution satisfying the proposed two horizon mass bounds. Finally the two horizon radicals imply \(\max(X,B)\le |2j_1+j_2|/\sqrt T\).

Three original signed seven-rod controls at both projection signs and at zero reproduce (1), both angular contributions, the actual ordinary pivot at \(t\) and the original third moment, using their unequal measured corner magnitudes. The singly and doubly spinning four-rod rings retain their balanced ordinary corner and do not contain either inner left reading.
