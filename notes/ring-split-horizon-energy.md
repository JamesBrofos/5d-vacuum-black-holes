# Horizon-adjacent angular rows and two exact sums over the ordinary corners

**Hand derivation, pending independent review.** In the signed native ring system with any finite axis lists, orient the two horizon-adjacent axial rows \(D,E\) to have the same primitive generator \(v\). Write \(d,Y=d+h\) for the horizon nodes and \(J=v\cdot j\). At an ordinary node \(x\), use the common real square-root column for these two rows, with the sign of its Gram residue kept outside. Write \(\Delta_x=D_x-E_x\); its square is independent of column sign. Put \(D_+=-2r_D^+,R_-=2r_E^-,H_-=-2r_H^-,H_+=2r_H^+\). Then, even off balance,
\[
 \begin{aligned}
  \sum_{x\ \mathrm{ordinary}} |x-d|\Delta_x^2 &= h R_-+H_+ J^2/h,\\
  \sum_{x\ \mathrm{ordinary}} |x-Y|\Delta_x^2 &= h D_++H_- J^2/h .
 \end{aligned}                                                     \tag{1}
\]
These are equalities among ordinary angular residues and two horizon residues, with no angular velocities or boundary potential jumps.

## The native pole expansion

The [repeated horizon rows](ring-split-repeated-axis.md) give \((y-Y)E-(y-d)D=JH\), so \((y-Y)(E-D)=hD+JH\). The mixed self-pairing of \(E-D\) is \(O(y^{-3})\): the self- and mixed pairings of the native axis or horizon rows \(D,H\) are \(O(y^{-1})\). For the latter fact, LT's (106), (119) express a native row on either side as its primitive row divided by \(y-x_i\), times the nearby endpoint factor and the collected transfers to that exterior. After collecting the intermediate rod factors (all \(I+O(1/y)\)), the exterior block product between the primitive rows is at most linear in \(y\). Each outer division contributes one inverse power. This works also when a horizon neighbor is an exterior; equivalently contract the corresponding physical endpoint matrices directly. [Native mixed moment](general-index-form.md) · [Horizon rows at infinity](general-horizon-form.md)

Thus the zeroth and first moments of these simple residues vanish. At \(x<d\) the residue is \(+\Delta_x^2\). At \(x>Y\) it is \(-\Delta_x^2\). At \(d\) the native \((D,E)\) mixed term vanishes; the upper \(D\) and lower \(E\) terms contribute \(-D_+-H_-J^2/h^2\). Indeed the horizon transfer gives \(E_d=-JH_d/h\) on the lower square. At \(Y\) the two terms are \(R_-+H_+J^2/h^2\). Weight the vanishing moments by \(x-d\) and by \(x-Y\) to obtain (1).

When all ordinary corners balance, the determinant is \(T=D_+H_+=R_-H_-\). As in the [native horizon time masses](ring-split-repeated-axis.md), put \(x_L=h a_d\), \(x_R=h b_Y\), \(C_L=1+\sum_{x<d}a_x\), \(C_R=1+\sum_{x>Y}b_x\). Substituting \(1/H_+=C_L+x_L/h\), \(1/H_-=C_R+x_R/h\), and \(x_L(x_L+hC_L)=x_R(x_R+hC_R)=J^2/T\), gives
\[
 \sum_x |x-d|\Delta_x^2=T(h C_R+x_L+x_R),\quad
 \sum_x |x-Y|\Delta_x^2=T(h C_L+x_L+x_R).
\]
Each right side is at most \(T\) by the mass identity; it is strictly smaller when both exterior ordinary corners balance on a split diagram. In particular \(\sum_{x<d}\Delta_x^2-\sum_{x>Y}\Delta_x^2=T(C_L-C_R)\).

## Direct interpretation on the open horizon

In the native horizon frame the two axial rows are \((-v^T,0)/(y-d)\) and \((-v^T,J)/(y-Y)\). Thus for the twist interpolant \(P(y)=[I,-(y-d)j/h]\) one has \(v^T P(y)=(y-d)(y-Y)(D-E)/h\). At ordinary poles this identifies the coupled weights of the [horizon interpolation formula](ring-horizon-residues.md):
\[
     v^T K(y)v=\sum_{x}\frac{|x-d|\,|x-Y|}{|x-y|}\,\Delta_x^2 .
\]
At the midpoint the endpoint multiplier \(\frac12[(D_+H_-)^{-1}+(R_-H_+)^{-1}]\) is at least \(1/T\) at balance. The determinant bound therefore implies that this positive weighted sum is at most \(T\) there. The endpoint bounds from (1) give the same conclusion at every \(y\) in the closed horizon interval: each summand is convex there, so its sum is below the maximum of the two endpoint sums.

## An explicit quadratic test for six rods

Use the six-rod split order \(L,A,D,H,E,R\) with \(A=(1,a),D=E=(b,1),ab=0\). Let \(s,l,e\) be its left outer, left inner and right finite lengths, \(z=f_1^A/s\) with complement \(L\), and \(g=s/(Z-s),Z=Y+e\). Denote by \(P,r\) the incoming doubled magnitudes at \(0,s\) and by \(q\) the outgoing one at \(Z\). Write \(c=-\operatorname{Res}_Z(A,E)\). For the formula below take \(a=0\), the surviving placement with \(b\ne0\) as well as the coordinate control. The three squared differences, before balance, are
\[
 \Delta_0^2=\frac{[P(b-z)-b-c]^2}{P},\quad
 \Delta_s^2=\frac{[r-g-bz-(1+g)zc]^2}{r},\quad
 \Delta_Z^2=\frac{[1+g+(b+gz)c-q]^2}{q}.
\]
Indeed at zero the \(A,D\) lower amplitudes are \(\sqrt P,(b-z)\sqrt P\), respectively. The mixed \((A,E)\) infinity moment then gives \(E_0=(b+c)/\sqrt P\). At \(Z\) the [three-row spatial transfer](ring-split-six-kernel.md) gives \(D_Z=[1+g+(b+gz)c]/\sqrt q\), and \(E_Z=\sqrt q\). At \(s\), \(D_s=\sqrt r\); the mixed \((D,E)\) infinity coefficient \(b^2-1\) gives \(\sqrt r E_s=g+bz+(1+g)zc\). These readings use only ordinary-index angular products.

Substitution in either equation of (1) gives an exact quadratic equation for the same real \(c\). Even if \(c\) is unmeasured, one may eliminate it from an individual bound. Write its left side as \(\sum_i w_i(A_i+B_i c)^2\), where the three positive \(w_i\) include the denominator \(P,r,q\) of each square. Its minimum is
\[
      \frac{\sum_{i<j} w_i w_j(A_i B_j-A_j B_i)^2}{\sum_i w_i B_i^2}.
\]
The denominator is positive because \(B_0=-1\). This minimum must be no greater than the corresponding right side of (1). The single-corner black ring has only one coupled ordinary weight and the general equalities still apply.

The [native checker](https://github.com/JamesBrofos/5d-vacuum-black-holes/blob/research-record/scripts/ring_split_horizon_energy.py) verifies the endpoint sums and the horizon-projected ordinary residues for both balanced four-rod spin controls, static split six- and eight-rod data and a pair of certified rotating six-rod controls. For the two-spin black ring the midpoint energy is \(32/147\); its determinant multiplier is \(75/32\).
