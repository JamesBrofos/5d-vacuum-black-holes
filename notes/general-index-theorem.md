# The single-horizon index bound and the relative residue mismatch

Let the rods, data and signs be those in the [precise statement](general-conjecture.md). No bound on either angular momentum, no restriction on the primitive axial vectors beyond admissibility, and no bound on the finite rod count enter the argument. For an ordinary axis–axis corner set \(U_i=-2r_i^+>0\), \(L_{i+1}=2r_{i+1}^->0\), where the two subscripts refer to its incident rods. Define
\[
 \rho_L=\prod_{\text{corners left of }H} U_i/L_{i+1},\qquad
 \rho_R=\prod_{\text{corners right of }H} U_i/L_{i+1}.
\]
An empty product is one. Then the following stronger estimate holds on the unbalanced moduli space:
\[
             |\det(v_H^-,v_H^+)|^2\ \le\ \rho_R/\rho_L.             \tag{1}
\]
In particular every axis corner balanced implies horizon index at most one.

## Proof

Write \(D_+,R_-\) for the axis residue magnitudes immediately before and after the horizon, and \(H_-,H_+\) for the horizon’s lower and upper magnitudes, all doubled and positive. Two original-matrix inequalities use complementary parts of the same rod data.

1. **The exterior axes.** Pair all native axis rows and both exterior time rows in a common spectral frame. The \(1/y\) coefficient at infinity and all signed pole contributions express one positive matrix as the Gram matrix of two different bases. At a junction, rows taken from opposite sides have regular mixed pairing there, so each signed residue column is supported on one side with a native unit entry. Restrict to the left exterior time row and all axis rows before the horizon, including its left neighbor. In the lower-end representation the surviving columns form a square triangular basis after the columns are reordered; the absolute horizon time pivot is \(1/\sqrt{H_+}\). In the upper-end representation the corresponding square minor gives a lower bound for the determinant by Cauchy–Binet. Reflection gives the other side. Thus
\[
             D_+H_+\rho_L\le1,\qquad R_-H_-/\rho_R\le1 .             \tag{2}
\]
The orientations in these two inequalities differ because the horizon is approached from opposite directions. [Native rows, time normalizations and principal minors](general-index-form.md)

2. **The horizon.** Write its doubled endpoints as \(A<B\), set \(t=(y-A)/(B-A)\), and subtract \(tj_i\) times the native horizon row from each angular row. Their two-by-two Gram matrix \(S(y)\) is regular at both endpoints. There \(-S\) is the rank-one outer product of the corresponding perpendicular axial vector, divided by \(D_+H_-\) at A and \(R_-H_+\) at B. The exterior residues of \(S\) have the signs that make it convex on the horizon. Consequently \(-S\) dominates the affine interpolation of these endpoint matrices. Its determinant is at most \(t(1-t)\): divide by \((y-A)(B-y)\), use the leading coefficient at infinity and take the signed inverse-matrix residues at the exterior poles. Taking the determinant of the interpolation yields
\[
                 |\det(v_H^-,v_H^+)|^2\le D_+H_-R_-H_+.             \tag{3}
\]
For linearly independent neighbors, the proof constructs a positive form of determinant one in which each squared norm is at most \(\sqrt{D_+H_-R_-H_+}\). [Endpoint scales, convexity and dual residues](general-horizon-form.md)

Multiplying (2) and applying (3) proves (1). The proof adds positive columns when adding rods to either side, while the triangular determinant records each new ordinary-corner ratio. At balance these factors cancel, leaving an index bound independent of chain length. For a dependent pair the index is zero. A determinant-one form with the requested norm bound is obtained by assigning a small eigenvalue along the common line and its reciprocal in the perpendicular direction. The positive upper bound permits this simultaneous rescaling.

## Relative residue gaps

Let \(p=|\det(v_H^-,v_H^+)|\ge2\), let \(k\ge1\) be the number of finite axes, and let \(g=\max_i|b_{i,i+1}|\). Then
\[
 g\ge\frac{p^{2/k}-1}{p^{2/k}+1}=\tanh(\log(p)/k).                 \tag{4}
\]
Indeed \(b=(U-L)/(U+L)\), so both \(U/L\) and its reciprocal are at most \((1+g)/(1-g)\). There are exactly \(k\) factors in (1). For index two (4) gives \(1/3\) at five rods, approximately 0.2270 at six, and approximately 0.1716 at seven. The bound concerns the normalized residue mismatch on the signed moduli space, including approaches to extremality at fixed rod count. For a reconstructed regular metric, the residue equality follows from the corner and axis regularity conditions. Assigning opening angles away from balance additionally requires geometric information about the conformal factor. The sharpness of (4) over arbitrary diagrams is open. [Conical parameters and regularity, equations (25)–(26)](https://arxiv.org/abs/2008.12761)

The original-matrix experiments include mixed-side six- and seven-rod examples, a signed non-diagonal index-two six-rod example, rotating split data, and Myers–Perry. On the signed static split index-two example the three quantities in (1)–(3) give \(4\le225/16\le400/9\). On rotating two-spin Myers–Perry both bounds are equalities with index one. The winding-zero balanced ring satisfies every surviving corner law and has index zero. The regular-spacetime consequence uses the necessity of the original normalized rod equations under the global assumptions stated in the [conjecture](general-conjecture.md).

## Lean statements

For two finite sets of native exterior pole columns satisfying their physical support, pivot and signed moment equations, and an arbitrary signed horizon partial-fraction expansion with its two native endpoint scales, Lean proves the product bound and the balanced index theorem. The proof also constructs the common determinant-one positive form from the expansion. The explicit finite-count mismatch estimate is available by taking a positive real root of the integer-power inequality. The static three-rod Myers–Perry expansion realizes all these hypotheses and attains equality. Lean derives the moment and partial-fraction equations from the original transfers. The top-level theorem takes only the normalized signed rod data and the balance equality at each ordinary axis corner. [End-to-end theorem](../lean/VacuumBlackHoles/GeneralSingleHorizon.lean) [Index from pole data](../lean/VacuumBlackHoles/GeneralIndexFromPoles.lean) · [Common form](../lean/VacuumBlackHoles/GeneralHorizonForm.lean) · [Quantitative gap](../lean/VacuumBlackHoles/GeneralIndex.lean) · [Sharp witness](../lean/VacuumBlackHoles/GeneralIndexWitness.lean)
