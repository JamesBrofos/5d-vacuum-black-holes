# Two-spin energy and corner moments with the horizon between the finite axes

**Exact algebra, independently reviewed.** In the opposite-side order \(L,D,H,E,R\), set \(v_D=(1,a),v_E=(b,1)\) in the basis of the two exterior axes. Assume positive lengths, full symmetry and the eight strict endpoint signs. Use the conventions of 2020 (106), (119), (143)–(147), (203) and 2021 (19)–(20). Write
\[
 (\ell,s,D_+,H_-,H_+,R_-,q,u)
 =(-2r_L^+,2r_D^-,-2r_D^+,-2r_H^-,2r_H^+,2r_E^-,-2r_E^+,2r_R^-).
\]
Write \(Y=h+d,W=h+e,Z=h+d+e\), \((f,x)=f^D,(g,t)=f^E\), \(\beta=f_0^L=\omega_2-af-g,\ \alpha=-f_0^R=\omega_1-f-bg\), and \(J=j_1+aj_2, K=bj_1+j_2\). Then
\[
 1-h=Y\ell\beta^2+Wu\alpha^2+\frac{J^2}{hD_+}+\frac{K^2}{hR_-}. \tag{1}
\]
If both corners balance with nonzero integer \(a,b\), this forces
\[
 h+(h+d)(a^2+2|a|)+(h+e)(b^2+2|b|)\le1 . \tag{2}
\]
In particular \(h<[1+a^2+2|a|+b^2+2|b|]^{-1}\le1/7\) for a split lens. The bound holds for both angular momenta and every positive ratio of finite lengths. It leaves a small-horizon region open. [Single-spin moments](five-rod-split-one-spin.md) · [Original split bases](five-rod-split.md) · [Exact symbolic checker](https://github.com/JamesBrofos/5d-vacuum-black-holes/blob/research-record/scripts/five_rod_split_energy.py)

## The time column and the mass

In the left exterior frame the two-row moment in time and the L generator has coefficient \(\operatorname{diag}(1,-1)\) at infinity. The pole at zero is \(-\ell(\beta,1)^{\otimes2}\). At \(d\) the upper D column \(v_D\) transported to L has time entry \(P=f-\beta x/d\) and L entry \(-x/d\). Its residue is \(-D_+v_D v_D^T\). The full first column of its residue is also \(-Jv_D/h\). Indeed the last axis transfer fixes the time column, the spatial D row acting on the horizon transfer at \(d\) gives \(J/h\), and applying the exterior inverse to \((-f,d+ax,-x)^T\) gives exactly \(v_D\). This column is nonzero by invertible transport, hence \(D_+P=J/h\), including \(P=0\).

The upper horizon column has projected entries \((-1/H_+,V)\), with \(hV=d\ell\beta-j_2\), by the [horizon time sign](five-rod-split-one-spin.md). At \(Z\) the left residue is \(-qv_E v_E^T\) in three rows. In the last transition the E axial row acting on the lower right matrix is \((0,c_R,-1)\) with \(c_R=f_1^R\); multiplication by \(-C_0\) on the transpose gives \((0,-c_R,-1)^T\). The terminal rank-one product is thus \(-(0,c_R,1)^T v_E^T\), so \(qv_E=(0,c_R,1)^T\).

Consequently the left time diagonal is
\[
 Q_{00}=1-\frac{\ell\beta^2}{y}-\frac{J^2}{h^2D_+(y-d)}+\frac{1}{H_+(y-Y)}
 =1+\frac{1+\beta j_2/y}{y-Y}+\frac{J(f-\beta x/y)}{(y-d)(y-Y)} .
\]
Here and below powers of \(y\) use the doubled spectral coordinate. The first two inverse-power coefficients give
\[
 H_+^{-1}=1+\ell\beta^2+J^2/(h^2D_+),\qquad
 Jf+\beta j_2=Y\ell\beta^2+J^2/(hD_+).
\]
Reflect the rod system, exchange the angular generators, and swap \((a,d,j_2,\beta,J,f)\) with \((b,e,j_1,\alpha,K,g)\). The reflected identities include \(H_-^{-1}=1+u\alpha^2+K^2/(h^2R_-)\) and \(R_-(g-\alpha t/e)=K/h\). The second time identities add to (1) by the definitions of the exterior jumps and \(1-h=j_1\omega_1+j_2\omega_2\).

At each nonzero slope, joint balance and the three-row corner determinant give \(\ell=s>1\) and \((\ell-1)[1-\ell+\ell\beta^2]\ge\ell a^2\). Indeed the one-negative-direction principal minor gives \(1-\ell+\ell\beta^2\ge0\) as the two-dimensional form is strictly negative on the combination of time and L killing the rank-one part. If the determinant right side is positive, both this factor and \(\ell-1\) are strictly positive. Rearrangement gives \(\ell\beta^2\ge (\ell-1)+a^2+a^2/(\ell-1)\ge a^2+2|a|\). The reflected inequality is \(u\alpha^2\ge b^2+2|b|\). Substitution in (1) proves (2).

## Two additional spatial identities

The determinant of the left matrix \(F_L\) is −1, since the transition product has determinant one. The adapted right axial diagonal is the canonical spatial 11 entry of its inverse, using symmetry and the diagonal exterior normalization. At \(Z\) the time row is regular, while the L axial diagonal has residue \(-1/q\). The 11 cofactor gives \(u=Q_{00}(Z)/q\). Evaluation and reflection yield
\[
 qu=1+\frac{1+Y\ell\beta^2/Z+J^2/(hD_+W)}{e},\qquad
 s\ell=1+\frac{1+Wu\alpha^2/Z+K^2/(hR_-Y)}d .
\]
In particular these corner products exceed 1 even if a terminal slope is zero.

Let \(c_L=f_1^L\), \(z=(c_L-c_R)/Z\). In the coordinate \(-y\), take the time, L axis and transported D axis rows of the previous Gram construction, with the original unshifted time row. The infinity moment is \(\mathrm{diag}(-1,0,-1)+(0,1,a)^T(0,1,a)\). The zero pole contributes \(\ell(\beta,1,0)^{\otimes2}-s(0,0,1)^{\otimes2}\); its time–D entry is zero by the lower D gauge. The \(Z\) pole is \(q^{-1}(0,1,a+z)^{\otimes2}\), by the last column just obtained and the row \((0,-1/y,a+c_L/y)\). The two middle poles comprise one positive and one negative square, of joint rank at most two. Their determinant is therefore zero. Eliminating the strictly negative time entry yields
\[
 [a-(a+z)/q]^2
 =[s+a^2-1-(a+z)^2/q]\,[1-\ell/(1+\ell\beta^2)-1/q]. \tag{3}
\]
The reflected identity exchanges \((a,s,\ell,q,\beta)\) with \((b,q,u,s,\alpha)\), preserving \(z\) since \(c'_L=-c_R,c'_R=-c_L\). Both bracketed factors in (3) are nonnegative by the inertia of the two remaining poles. The original two-row axial moments also give \(\ell=1-1/q-D_+x^2/d^2+H_+ V^2\) and its reflection.

At the signed rational split lens \((a,b)=(1,-1), h=1,d=e=5/7,x=-1/7,t=1/7\) with time jumps and momenta zero, both corners fail to balance, in agreement with (2). The rational rotating zero-slope example \(d=9/25,e=1,j_1=1,\omega_1=4/5,f=1/5\) checks the nonzero terms of (1). The independent static control with (a,b)=(1,−1), h=d=1, e=5/4, x=−5/24, t=17/56 has z=−1/13. Its two determinants (3) have nonzero sides 25/49 and 289/576 respectively. The algebraic zero-slope example of the split note has a balanced right corner. Deleting D permits the regular winding-zero four-rod ring at \(h=3/7>1/7\); (2) requires both nonzero slopes and both positive finite lengths. The checker verifies selected symbolic projections, three original rational controls and all identities on the 1,099 stored numerical points.
