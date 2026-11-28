# A common positive form for arbitrary primitive axial lists and a horizon index bound

**Exact matrix argument, independently reviewed.** Consider any asymptotically flat rod diagram with one finite horizon \(H\), any number of finite axes before or after it, primitive rod bases, strictly positive lengths, spectral symmetry and the usual signed upper and lower endpoints. Order the physical axes (including the two exterior axes) as \(A_1,\ldots,A_N\), omitting \(H\), and let the two horizon-adjacent axes be \(A_d,A_{d+1}\). Use the doubled spectral coordinate \(y=2k\). Set
\[
 U_i=-2r_{A_i}^{+}\quad(i<N),\qquad L_i=2r_{A_i}^{-}\quad(i>1),\qquad
 H_-=-2r_H^-,\qquad H_+=2r_H^+.
\]
These are all positive. In the exterior basis \(R=(1,0),L=(0,1)\) put \(v_i=(m_i,n_i)\) and \(I=\det(v_d,v_{d+1})\). The original matrices imply
\[
 \boxed{\quad \mathcal D:=\frac{U_d}{H_-}\prod_{d<i<N}\frac{U_i}{L_{i+1}}
       =\frac{L_{d+1}}{H_+}\prod_{i<d}\frac{L_{i+1}}{U_i},\qquad I^2\le\mathcal D .\quad}       \tag{1}
\]
Products over an empty set equal one. Under joint balance all the corner ratios are one, giving \(I^2\le U_d/H_-=L_{d+1}/H_+\). The right side can exceed four on balanced index-one solutions. This alone excludes indices at least two only in the sector with horizon ratio below four. The two principal determinants in (5) and (6) give the stronger complementary bound \(U_dH_+=L_{d+1}H_-\le1\) at balance. The construction also supplies a common positive quadratic form on the angular lattice for any number of axes. [LT general solution, (106), (119), (143)–(147), (203)–(204)](https://arxiv.org/abs/2008.12761) · [Exact calculations](https://github.com/JamesBrofos/5d-vacuum-black-holes/blob/research-record/scripts/general_index_form.py)

## All the physical rows together

Let \(P_i\) be the forward transition across the physical endpoint \(z_i\) in doubled coordinates. At each axis use its native last adapted row, in canonical coordinates \(s_i=(0,m_i,n_i)\). At L and R include also their unshifted time rows \(s=(1,0,0)\). Order the resulting \(N+2\) rows as \(t_L,A_1,\ldots,A_N,t_R\). For native rows on rods \(i\le j\) their mixed pairing is
\[
 K_{ij}(y)=-s_i(P_1\cdots P_{i-1})^{-1} C_0(P_j\cdots P_{\rm last})^T s_j^T,
 \qquad C_0=\operatorname{diag}(-1,1,-1).
\]
This follows by transporting the second row from its native matrix in (119). The opposite triangle follows by symmetry. The two products have disjoint endpoint sets, so only simple poles occur. At any given endpoint all pairings between rods strictly on its opposite sides are regular. The residue is the direct sum of the signed upper square supported on all earlier rows and the signed lower square supported on all later rows. Each axial column is normalized to native component one. The two horizon columns use the same last-component normalization in the native horizon basis.

Let \(m,n\) denote the lists of axial components, padded by zeros in the two time slots. Let \(e_L,e_R\) denote the exterior **time** unit slots. The coefficient of \(1/y\) of the entire pairing is
\[
 mm^T-nn^T+e_Le_L^T-e_Re_R^T.                                   \tag{2}
\]
For two axial rows, the left factor \(s_i(P_1\cdots P_{i-1})^{-1}\) has leading canonical term \(n_i(0,0,1)\) and next term \((0,-m_i,*)/y\). Indeed the row of its native lower inverse contributes \(s_i/(y-z_{i-1})\). The intervening collected finite inverse transfers tend to the identity, and the final L exterior factor grows linearly in its third column. Similarly the right factor from \(j\) has leading term \(m_j(0,1,0)\) and next term \((0,*,-n_j)/y\). The same statements hold at either exterior with the absent product deleted. This proves the spatial part and shows that mixed exterior time and any axial row on another rod have zero coefficient. For the two native exterior time/axis pairs the mixed first coefficients are likewise zero by the mass-normalized asymptotics. The exterior self time coefficients are \(+1,-1\) and the opposite time pairing is constant. This proves (2) in every primitive frame.

Write \(a_i\) for the upper native axial column of \(A_i\) in all the row slots, set to zero after this endpoint. Write \(b_i\) for its lower column, set to zero before its endpoint. Let \(g_-,g_+\) be the two native horizon columns at its lower and upper endpoint, respectively. Then \(g_-\) is supported on rows after the horizon and \(g_+\) on rows before it. Summing pole coefficients and separating positive from negative terms gives the identity
\[
 \mathcal Q=mm^T+e_Le_L^T+\sum_{i<N}U_i a_i a_i^T+H_-g_-g_-^T
 =nn^T+e_Re_R^T+\sum_{i>1}L_i b_i b_i^T+H_+g_+g_+^T.          \tag{3}
\]

The exterior time components obey \(H_-^2(g_-)_{t_R}^2=H_+^2(g_+)_{t_L}^2=1\). For the upper pole, factor its forward residue as the full transported upper horizon column times the horizon covector and suffix. All later finite axis transfers fix the time column, and the right exterior sends it to its negative. The first diagonal residue of \(Q_{00}\) is therefore \(-(g_+)_{t_L}\). Its signed-square value is \(H_+(g_+)_{t_L}^2\). The left time coefficient in (2) is 1, and every other time residue in that row is nonpositive. Thus this component is nonzero, and is \(-1/H_+\). For the lower pole use the canonical inverse product directly. The inverse horizon transfer has residue \(-c_H l_H\) at its lower point, with \(c_H=(1,-j_1,-j_2)^T\) and \(l_H=(1,\omega_1,\omega_2)\). The lower horizon unit column presented to the R prefix is \(L_H(j_1,j_2,-h)^T=-c_H\) by the length normalization. The remaining suffix ends in \(X_L e_t=-e_t\), and each earlier inverse axial transfer fixes \(e_t\). Thus the first diagonal residue of \(Q^{-1}\), equal to the right time residue, is \(-(g_-)_{t_R}\). It also equals \(-H_-(g_-)_{t_R}^2\). The right time coefficient is \(-1\) and all other lower residues in that row are nonnegative, proving \(H_-(g_-)_{t_R}=1\). [Exterior horizon time-column computation](https://github.com/JamesBrofos/5d-vacuum-black-holes/blob/research-record/notes/five-rod-split-one-spin.md)

Each side of (3) is the Gram matrix of a square basis matrix. For the first take \(e_L,\sqrt{U_i}a_i (i<N),m,\sqrt{H_-}g_-\). The \(e_L\) slot and the upper axis pivots are triangular. The \(R\)-axis pivot of \(m\) is one. Only the final horizon column reaches \(t_R\), with absolute entry \(1/\sqrt{H_-}\). The second basis is lower triangular on reversal by the same argument. In particular \(\mathcal Q>0\), and
\[
                \det\mathcal Q=\frac{\prod_{i<N}U_i}{H_-}
                              =\frac{\prod_{i>1}L_i}{H_+}.         \tag{4}
\]
This immediately gives the scalar identity in (1).

## Horizon-adjacent upper and lower magnitudes

Use the principal submatrix on \(S_L=(t_L,A_1,\ldots,A_d)\), of size \(d+1\). In the lower decomposition (3), only \(n,\sqrt{L_j}b_j\) for \(2\le j\le d\), and \(\sqrt{H_+}g_+\) survive restriction to these rows. No lower axial column can reach \(t_L\), and \(n\) has zero component there. The upper horizon time pivot in this slot has magnitude \(1/\sqrt{H_+}\). On removing that row and column, \(n_1=1\) is the first axial pivot, and the remaining lower columns are triangular with diagonal entries \(\sqrt{L_j}\). Thus
\[
                 \det\mathcal Q_{S_L}=\frac{\prod_{j=2}^{d} L_j}{H_+}.
\]
In the upper decomposition on the same rows, retain \(e_L\) and the \(d\) upper axis columns \(\sqrt{U_i}a_i\) with \(1\le i\le d\). Their square matrix has determinant squared \(\prod_{i=1}^{d}U_i\), since \(e_L\) removes the time slot and every upper column has native axial pivot one. Every omitted outer product is positive semidefinite. The determinant of the full principal matrix is at least this last quantity, directly by Cauchy–Binet. This proves
\[
 U_d H_+\prod_{i<d}\frac{U_i}{L_{i+1}}\le1 .                   \tag{5}
\]
On \(S_R=(A_{d+1},\ldots,A_N,t_R)\) the upper decomposition gives the determinant \(\prod_{d<i<N} U_i/H_-\). The lower decomposition includes all the right lower columns, and \(e_R\), as a triangular square submatrix. This gives
\[
 L_{d+1}H_-\prod_{d<i<N}\frac{L_{i+1}}{U_i}\le1 .             \tag{6}
\]
In fact (4) makes the left sides of (5) and (6) equal. Under joint balance all ratios cancel, leaving the horizon bounds \(U_dH_+=L_{d+1}H_-\le1\). Empty lists are included. The two principal determinants and inequalities are checked on every exact example in the script, including two-spin Myers–Perry. The independently reviewed horizon interpolation gives \(I^2\le U_d L_{d+1}H_-H_+\). Multiplying (5) and (6) then proves the quantitative index inequality for every signed datum and \(|I|\le1\) at joint balance. [Horizon interpolation](general-horizon-form.md) · [Integrated theorem](general-index-theorem.md)

## Lean principal-minor theorem

For each side, the finite native column supports, pivots and moment identity imply the quantitative principal-minor estimate for arbitrarily many finite axes. Lean proves determinant monotonicity by adjoining nonnegative rank-one terms and applies triangular determinant formulas in the two decompositions. [Matrix lemma](../lean/VacuumBlackHoles/GeneralGramMinor.lean) · [Exterior principal minor](../lean/VacuumBlackHoles/GeneralGramPrincipal.lean)

## A lattice determinant as an orthogonal minor

Take from the first basis \(e_L,m\) and the \(\sqrt{U_i}a_i\) with \(i<d\). Take from the second \(n,e_R\) and the \(\sqrt{L_j}b_j\) with \(j>d+1\). The mixed matrix is square. Its determinant squared is
\[
 I^2 \prod_{i<d}U_i\prod_{j>d+1}L_j.
\]
Indeed the two time unit slots and the upper-left and lower-right triangular pivots leave the two horizon-adjacent coordinates of \(m,n\) as the remaining two-by-two determinant. Multiplying by \(\mathcal Q^{-1/2}\) makes the columns of each original basis orthonormal. The determinant of the mixed choice of unit columns has magnitude at most one by Hadamard's inequality. Equivalently it is, up to sign, the corresponding minor of the orthogonal transition between the two bases. This proves (1).

There is also a two-dimensional positive form without the two time slots. Drop the first and last row and column of (3), calling the positive principal block \(G\). Write \(B=[m\ n]\) with the time slots deleted and \(J=B^TG^{-1}B>0\); the exterior vectors prove column rank two. For any set of axes \(S\),
\[
            [v_iJ^{-1}v_j^T]_{i,j\in S}\;\preceq\;G_{SS}.
\]
This follows by orthogonal projection onto the columns of \(G^{-1/2}B\). Both diagonals of \(J\) are at most one since (3) has \(G\succeq mm^T\) and \(G\succeq nn^T\). In particular the *same* positive form \(J^{-1}\) controls both horizon neighbors, and \(I^2\le\det G_{\{d,d+1\}}\det J\). The mixed-basis inequality (1) additionally retains the corner weights that cancel at balance.

## Exact controls and the mixed-minor estimate

Four distinct six- and seven-rod diagonal signed diagrams with varying finite lengths and with axes on both sides verify every residue block, the entire matrix equality, each determinant in (4), and (1). Their left/right finite counts are \((1,2),(2,1),(2,2),(1,3)\). In the seven-rod \((2,2)\) diagram the two collections of outer upper and lower columns have a full-rank mixed pairing in the inverse spatial Gram form. Subtracting their two positive contributions from \(G\) at once can give an indefinite matrix. This prevents simply deleting both collections and retaining positivity. The non-diagonal signed six-rod lens, two split data, and a rotating same-side datum test varying axial vectors or time jumps. [Rational checks](https://github.com/JamesBrofos/5d-vacuum-black-holes/blob/research-record/scripts/general_index_form.py) · [Signed non-diagonal witness](https://github.com/JamesBrofos/5d-vacuum-black-holes/blob/research-record/notes/six-rod-singly-spinning.md)

For the balanced four-rod winding-zero ring with \(j_1=8/7,\omega_1=1/2\), (1) gives \(I=0,\mathcal D=1/3\). The singly spinning Myers–Perry family with \(j_1=\omega_1=t,j_2=\omega_2=0\) has \(I^2=1,\mathcal D=1/(1-t^2)\). Already at \(t=9/10\), the ratio is \(100/19>4\). This family shows why the mixed minor alone leaves index two open. The principal determinants (5)–(6) combined with the horizon interpolation give \(|I|\le1\) even along this limit. [General index theorem](general-index-theorem.md)


The exterior time pivots have now also been checked directly on the original arbitrary-list transfers. Every ordinary axial transfer fixes the time column. The one remaining horizon factor reads the negative projected horizon column as the time-time residue, while its signed-square reading gives the quadratic equation for the pivot. The native time moment forces its magnitude to be nonzero. [Time columns](../lean/VacuumBlackHoles/GeneralTimePivot.lean) · [Original pivot readings](../lean/VacuumBlackHoles/GeneralTimePivotNative.lean)

For every pair of native rows, the scalar mixed pairing has at most a simple pole at each physical node. At a node on the same exterior side of both rows, the coefficient is the product of the corresponding native column components and twice the native incident residue. At a node between the rows the residue vanishes. Summing over the original, distinct nodes produces exactly the extended matrix on the left of (3), entry by entry. [Native source coefficients](../lean/VacuumBlackHoles/GeneralTransferSources.lean) · [Indexed node sum](../lean/VacuumBlackHoles/GeneralGramMixedEntries.lean)

The collected original transfers give the coefficient of order \(1/y\) for every row pair. Two axial rows contribute their first angular component product minus their second angular component product. A mixed exterior time and axis pair gives zero. The two exterior time self-pairings give \(+1\) on the left and \(-1\) on the right. Finite polynomial interpolation equates each coefficient with the physical residue sum. The theorem `original_poleMoment` therefore gives (3) directly from the signed original problem. The theorem `principal_bounds` gives both quantitative estimates (5)–(6) with the same sole hypothesis. Balancing the ordinary axial junctions sets every corresponding ratio to one. [Original moment and both estimates](../lean/VacuumBlackHoles/GeneralGramOriginal.lean) · [Exterior time coefficients](../lean/VacuumBlackHoles/GeneralTransferMass.lean) · [Balance at physical cuts](../lean/VacuumBlackHoles/GeneralRodIndex.lean)

The two exterior time-time first inverse-power coefficients are +1 and −1. The corresponding mass-moment equations follow from the original total jump. A rotating Myers–Perry datum with momenta 9/35 and −16/35 attains equality in both adjacent estimates. [Exterior time coefficients](../lean/VacuumBlackHoles/GeneralTransferMass.lean) · [Sharp two-spin witness](../lean/VacuumBlackHoles/GeneralTransferRotatingWitness.lean)
