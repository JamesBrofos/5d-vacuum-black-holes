# An angular quadratic form on the horizon interval

For arbitrary primitive rods on both sides of a single horizon let \(A<B\) be its doubled endpoints, \(h=B-A\), \(v_-=v_H^-,v_+=v_H^+\), and \(j=(j_1,j_2)^T\). Use positive doubled endpoint magnitudes
\[
 D_+=-2r_{H\text{ left axis}}^+,\qquad H_-=-2r_H^-,\qquad
 H_+=2r_H^+,\qquad R_-=2r_{H\text{ right axis}}^- .
\]
The original signed symmetric matrices on the [general moduli space](general-conjecture.md) imply, before any axis balance is imposed,
\[
              |\det(v_-,v_+)|^2\le D_+H_-R_-H_+.                    \tag{1}
\]
More precisely, for linearly independent horizon neighbors one explicit positive definite form of determinant one bounds the squared norms of both vectors by \(\sqrt{D_+H_-R_-H_+}\). The bound is an equality on the three-rod Myers–Perry family.

## Interpolating the horizon twist

Write \(t=(y-A)/h\), \(P(y)=[I_2,-tj]\) and \(S(y)=P(y)\widetilde F_H(y)P(y)^T\). The adapted finite-pole residues are signed real rank-one matrices by (106), (119) and spectral symmetry. Both horizon poles disappear because their columns are \((0,0,1)^T\) and \((j_1,j_2,1)^T\), respectively. A pole at \(x<A\) contributes a positive semidefinite residue to \(S\), obtained using the lower axis on its horizon side. At \(x>B\) use the upper axis on its horizon side to obtain a negative semidefinite residue. All transports from the incident rod to H across other junctions are regular and invertible at \(x\).

The polynomial part of \(S\) is affine. Through the inverse native block at either horizon endpoint, \([I_2,-tj]\) becomes the constant \([-I_2,-j/h]\). The two remaining finite-axis chains on the left and right consist of collected factors tending to identity at infinity. The leading coefficient of \(-X_L C_0 X_R^T\) is \(\operatorname{diag}(0,1,-1)\) in the variable \(y\). Multiplication on the two sides by \([-I_2,-j/h]L_H^{-1}\) gives the leading coefficient
\[
       S_1=C\operatorname{diag}(1,-1)C^T,\qquad
       C=I_2+j\omega^T/h,\quad \det C=1/h,
\]
where \(\omega=(\omega_1,\omega_2)^T\) and \(h+\omega^Tj=1\).

Put \(w^\perp=(-w_2,w_1)^T\) for a lattice vector \(w\). At the endpoints,
\[
    -S(A)=\frac{v_-^\perp(v_-^\perp)^T}{D_+H_-},\qquad
    -S(B)=\frac{v_+^\perp(v_+^\perp)^T}{R_-H_+}.                  \tag{2}
\]
Indeed the physical adjoining-axis rows in the horizon frame are \((-v_-^T,0)/(y-A)\) and \((-v_+^T,v_+^Tj)/(y-B)\). Equivalently, the right row is \(-v_+^T P(y)/(y-B)-(v_+^Tj/h)e_H^T\), where \(e_H\) is the last horizon coordinate. The mixed pairing of rows taken from opposite rods at a junction is regular there, since the common transition cancels. This proves the asserted kernels by projecting against the two regular shifted angular rows. For the scale at A, take a spatial complement of \(v_-\) of lattice determinant one, the horizon generator row, and the adjoining physical axis row. The determinant of their Gram matrix is \(-1/(y-A)^2\), since \(\det\widetilde F_H=-1\). Its double pole is the regular complementary entry times \((-D_+)(-H_-)\); all mixed entries are regular. At B the double pole is instead \(R_-H_+\) times the regular complementary entry. The shift of the complementary row at B subtracts its upper twist component. This proves (2).

Since \(1/(y-x)\) has positive second derivative for \(x<A\) and negative second derivative for \(x>B\), the signs of the residues show that \(S\) is convex as a quadratic form on \([A,B]\). Applying ordinary convexity to each real row gives
\[
 G(y):=-S(y)\ \succeq\ (1-t)\frac{v_-^\perp(v_-^\perp)^T}{D_+H_-}
             +t\frac{v_+^\perp(v_+^\perp)^T}{R_-H_+}.              \tag{3}
\]

## A determinant upper bound

Define \(E(y)=\det S(y)/[(y-A)(B-y)]\). It is regular at A and B by (2). The leading coefficient above gives \(E(\infty)=1/h^2\). With \(c(y)=(t j_1,t j_2,1)^T\), the two-row cofactor identity gives \(\det S=-c^T\widetilde F_H^{-1}c\). At each remaining pole \(x\) the sign of the residue of \(E\) is the sign of the inverse-matrix residue on the horizon side, tested on a real row: the scalar multiplier \(-1/[(x-A)(B-x)]\) is strictly positive.

There is a direct sign check using the rod on the *far* side of each exterior pole. At \(x<A\) take the axis \(i\) just before \(x\); at \(x>B\) take the axis just after it. In adapted frames let \(F_i=T\widetilde F_H T^T\) and \(M=F_iT^{-T}=T\widetilde F_H\). Formula (119) expresses \(M\) as a mixed pairing with all intervening transitions canceled, so it is regular at \(x\). Its determinant has absolute value one there, since it has this constant absolute value off the poles. On the regular locus \(M\widetilde F_H^{-1}M^T=F_i\), and the same congruence holds for the residues using \(M(x)\). The signed upper axial residue gives a negative semidefinite inverse residue on the left; the signed lower axial residue gives a positive semidefinite inverse residue on the right. Every polar term of \(E\) therefore has nonpositive value on the open horizon. We have obtained
\[
                    \det G(y)\le t(1-t).                              \tag{4}
\]

For independent \(v_-,v_+\), (3) is positive definite on \(0<t<1\). Taking its determinant and applying (4) proves (1). For the common normalized form choose \(t/(1-t)=R_-H_+/(D_+H_-)\) and let \(N=G(y)/\sqrt{\det G(y)}\). Testing the two separate rank-one lower bounds in (3) with \(G^{-1}\) yields
\[
 v_-^TNv_-\le D_+H_-\sqrt{t/(1-t)},\qquad
 v_+^TNv_+\le R_-H_+\sqrt{(1-t)/t}.
\]
Both right sides equal \(\sqrt{D_+H_-R_-H_+}\). If the horizon vectors are dependent, primitivity gives \(v_+=\pm v_-\). Complete \(v_-\) to an integral unimodular basis; the form with diagonal \((s,1/s)\) in that basis has determinant one and assigns both squared norms \(s=\sqrt{D_+H_-R_-H_+}>0\).

## Implication under full balance

The [global residue product](general-index-form.md) identifies \(D_+H_+=R_-H_-\) when all ordinary corners balance. Hence (1) yields \(|\det(v_-,v_+)|\le D_+ H_+\). If every finite axis is to the right, \(D_+=\ell=-2r_L^+\), and the only negative left time residue with nonzero time component is the first one. At A the left time and axial residue is \(-\ell(\beta,1)^{\otimes2}\), \(\beta=f_0^L\). At B the positive horizon time-time entry is \(1/H_+=1+\ell\beta^2\), and its mixed time-axis entry is \(\ell\beta\) by the zero mixed moment at infinity. Its axial entry is \(H_+\ell^2\beta^2\). All other axial residues are nonpositive. Their sum in the axial entry thus yields \(1\ge\ell-H_+\ell^2\beta^2=\ell H_+\). It follows that the conjectured index bound holds for every same-side list, with both spins unrestricted. Reflection covers the reverse list.

For arbitrary populations on both sides, the two exterior principal minors in the [all-axis argument](general-index-form.md) bound the same normalized endpoint quantities. Their combination gives the [unrestricted theorem and relative gap](general-index-theorem.md).

The unbalanced static split lens \(v_-=(1,1),v_+=(-1,1)\) has index two, \(h=H_-=H_+=1,D_+=R_-=15/4\). Its determinant function \(E\) is identically one. The normalized balanced ring has index zero and \(E=7(49y-48)/[9(7y-12)]\); only its right exterior pole contributes. The rotating three-rod Myers–Perry example with \((\omega_1,\omega_2)=(1/3,-1/2)\) has index one, \(E=1/h^2\), and saturates (1). [Exact controls and variable rod counts](https://github.com/JamesBrofos/5d-vacuum-black-holes/blob/research-record/scripts/general_horizon_form.py)


For every cut of the original rod list, the mixed matrix skipping the intervening transitions and its inverse are regular at that cut. The horizon-side inverse transfers the native upper residue on its left and the native lower residue on its right by a regular congruence. Lean proves these signed inverse-pole limits directly, including the mixed determinant in normalized frames. [Original inverse-pole limits](../lean/VacuumBlackHoles/GeneralTransferInversePoles.lean) · [Mixed determinant](../lean/VacuumBlackHoles/GeneralTransferDet.lean)

The raw Lean theorem derives the shifted angular partial fractions, both signed primary and inverse residues, the two endpoint scales and the determinant coefficient at infinity from the original signed arbitrary rod lists. It gives (1) and the common normalized form. When the vectors are dependent, a positive weighted sum of outer products in any nonzero common direction and its perpendicular supplies a determinant-one form with arbitrarily small axial norms. [Original horizon theorem](../lean/VacuumBlackHoles/GeneralHorizonNative.lean) · [Dependent directions](../lean/VacuumBlackHoles/GeneralCommonNorm.lean)
