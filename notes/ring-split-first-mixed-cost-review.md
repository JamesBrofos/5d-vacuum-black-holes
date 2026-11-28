# Independent review of the first diagonal spin cost

**Verdict.** The two identities and both inequalities in (1)–(2) hold for arbitrary finite lists. The first inequality is an equality with one intervening node. A signed eight-rod control with two intervening nodes gives strict inequality. The time reversal of this control changes the sign of the mixed defect. [Statement under review](ring-split-first-mixed-cost.md) · [Independent checks](https://github.com/JamesBrofos/5d-vacuum-black-holes/blob/research-record/scripts/ring_split_first_mixed_cost_review.py)

Use the notation of the statement. In the canonical frame of the first finite axis, the three angular rows at a regular spectral coordinate \(y\) are
\[
 (0,0,-1/y),\qquad(0,1,0),\qquad
 \bigl(0,c+sz/(y-s),-1/(y-s)\bigr).
\]
These follow from the two adjacent transfers in LT (2020), (106). The left exterior time row transports to \((1,0,-\beta/y)\). At \(s\) its reading on the outgoing native column \((f_0^A,1,sz)\) is therefore \(\tau\), and the \(L,A\) readings on that same column are \(-z,1\). The affine angular relation has coefficients \(v(y)=(y,c(y-s)+sz,s-y)\). If \(G_x\) is the residue of the three angular rows, \(G_xv(x)=0\) at every \(x>s\). [Native row pairings from LT (119)](general-index-form.md)

In the ordered angular basis \(L,A,C\), write \(e_L,e_A,e_C\) for unit coordinate vectors. The local residues, before either balance is imposed, are
\[
 G_0=-P_0 e_L^{\otimes2}+P(e_A+w e_C)^{\otimes2},\qquad
 G_s=-r_0(e_A-z e_L)^{\otimes2}+r e_C^{\otimes2}.
\]
The coefficient at infinity is \(I=(e_A+c e_C)^{\otimes2}-(e_L+e_C)^{\otimes2}\). Direct contraction gives \(v(d)^T(G_0+G_s-I)v(Y)=\Phi\). By the residue sum, the same contraction equals \(-\sum_{x>s}(d-x)(Y-x)v'^TG_xv'\). At \(d\) the upper block on these rows is negative semidefinite, and at \(Y\) it is positive semidefinite. Each horizon term has its own zero factor. Every remaining block is a negative upper square, so the contraction is precisely \(N+Q\), with the same positive sign on both ordinary lists.

For the mixed identity, the exterior time-angular pairing has zero coefficient at order \(1/y\) and the physical spin at order \(1/y^2\). Centering the physical spin moment at \(Y\) removes the positive residue there. Each remaining time-angular residue on the left is \(-u_x b_x\), giving the spin as \(\sum_{x\le d}(Y-x)u_x b_x\). Ordinary nodes on the right have zero exterior left time reading. At \(0\) the products \(u_xb_x\) with \(L,A,C\) are \(P_0\beta,0,0\). At \(s\) their weighted values are \(-zm_s,m_s,0\). [Native spin moment](ring-finite-axis-spin.md)

At each pole \(s<x\le d\), put \(\psi_x=C_x-wA_x\). The affine relation reads \(xD_x+s\psi_x=0\). Summing the physical spins of \(L+cA-C\) and \(C-wA\) separately yields
\[
 \sum_{s<x\le d}(Y-x)u_xD_x=-YP_0\beta-wm_s,\qquad
 \sum_{s<x\le d}(Y-x)u_x\psi_x=j_2+zj_1+wm_s .
\]
Multiplying the first sum by \(d\) and adding \(s\) times the second gives the negative of the displayed defect. The summand becomes \((d-x)(Y-x)u_xD_x\). This eliminates the lower horizon pole even when \(u_dD_d\ne0\). The weighted Cauchy inequality now gives (1), including zero masses.

The combined bound (2) follows by reinserting the upper \(s\) term, whose angular reading is \(wA_s\). Before replacing each \(d-x\) by its upper bound \(l\) in one factor, Cauchy gives the angular factor
\[
 l^2(Y-s)r_0w^2+\sum_{s<x<d}(d-x)^2(Y-x)D_x^2 .
\]
The angular factor printed in (2) exceeds this expression by \(\sum_{s<x<d}(x-s)(d-x)(Y-x)D_x^2\). Imposing the two local balances gives the stated simplification after dropping \(Q\).

The independent checker interpolates the original mixed entries from (106) and (119) at regular spectral points. It recovers both raw horizon contributions before they cancel, separately verifies all three zeroth and physical spin moments, and checks the sharp Cauchy slack \(M(\Phi-Q)-\mathrm{defect}^2\). The submitted checker's original first slack dropped \(Q\). On a rotating two-plus-two control the empty-sum defect vanishes while both raw horizon readings are nonzero. On three winding-two seven-rod controls with negative, zero and positive horizon projection, the signed defect is strictly negative and the sharp slack vanishes. A rotating three-plus-two control also has nonzero opposite cost. On the rotating four-plus-one control with first two directions \((1,0),(1,1)\), both intervening time masses are positive, the defect lies between \(-0.124363\) and \(-0.124362\), and the sharp slack lies between \(0.00250289\) and \(0.00250290\). The reverse-time control has the opposite defect and the same slack. [Exact and interval checks](https://github.com/JamesBrofos/5d-vacuum-black-holes/blob/research-record/scripts/ring_split_first_mixed_cost_review.py)

For the static four-plus-one witness with \(c=0\), the forward transition on physical coordinate \(i\) is the quotient of the two incident diagonal entries of \(X\). Each entry is \(y-x\) on its generator and \(-1\) on the other two coordinates. The horizon generator here is time. Evaluating these scalar products reproduces all 14 listed incident residues exactly. Both intervening time masses vanish. The left and opposite angular costs are \(N=9249779/78840576\) and \(Q=53061120/77261806793\), with \(N+Q=\Phi=221617272667/1877963827968\). [Static witness](ring-split-long-witness.md)

Both balanced four-rod controls have a single ordinary node. The \(22/91\) witness is one-sided, and its ordinary interior determinant has absolute value \((22/91)^2\). It cannot supply the unit first frame and normalized next direction used here. These identities constrain the angular combination \(j_2+zj_1\). Theorem S still requires an argument bounding that combination against the remaining costs. [Balanced controls](../lean/VacuumBlackHoles/TwoSpinRingWitness.lean) · [Real-frame control](../lean/VacuumBlackHoles/RingRealFrameWitness.lean)
