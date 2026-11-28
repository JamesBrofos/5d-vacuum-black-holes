# The single-spin row recurrence in native frames

Use the one-sided signed chain with \(j_2=0\). For each rod \(a\), write \(v_i=(a^{-1})_{2i}\) for its last inverse-frame row. Here \(a^{-1}\) means the inverse of its supplied angular/time basis. The jump column is \(c_i=e a_{i2}-f_1 a_{i1}-f_0 a_{i0}\); \(a_{ij}\) are entries of the basis matrix itself. In the normalized axial frames \(v_0=0\) and \(c_0=-f_0\). The native forward jump equals \(c v\), with \(v c=e\) by the inverse-frame equation. At upper endpoint \(x\) the cleared transfer factor is \((y-x)I+cv\). These formulas retain the full complement and generator signs of the supplied native frames.

Let \(T\) denote the remaining product of cleared axis factors followed by the right exterior block, and let \(n\) be the product of the remaining factors \(y-x_i\). Equation (1) of the [single-spin proof](ring-one-spin-terminal-jump.md) becomes
\[
 (y+1-h,w_1,w_2)T=n(-(y+1-h),-j_1,0).
\]
At the next upper node \(x\), the right side vanishes. For a subsequent finite axis \(b\), its factor at \(x\) equals \(-e_b I+c_bv_b\); every still later factor is invertible there. If \(v\) times the remaining product vanished, taking the spatial determinant with \(v_b\) would give \(e_b\det(v,v_b)=0\). If only the exterior block remains, its last column instead tests \(\det(v,R)\). Smoothness rules out both alternatives. Thus the coefficient \((x+1-h,w_1,w_2)c\) vanishes, and dividing the remaining equation by \(y-x\) for \(y>x\) updates \(w\) to \(w-f_0v\). Induction only needs \(y\) strictly above the previous upper node, which includes the current node and avoids limits at previously removed poles.

At the final exterior block, the two angular components give \(w_*=(\alpha,0)\) and \((1+S)\alpha=j_1\), where \(\alpha=-f_0^R\). Immediately before removing the last factor, the spatial row was \(w_*+f_0 v\). Substituting \(v c=e\) into the vanished coefficient gives the native equation
\[
 (1+s)f_0 = \alpha c_1,
 \qquad c_1=e a_{12}-f_1a_{11}.
\]
Here \(s\) is the sum of the lengths of all finite axes preceding the last. Taking its frame with generator \(L\) and complement \(R\) yields \(c_1=-f_1\), as in equation (3). The native equation itself holds for any terminal direction at which the ordinary corner is smooth.

The time rows, prefix removal, and their primitive native endpoint identification are in [RingTimeJumpRows.lean](../lean/VacuumBlackHoles/RingTimeJumpRows.lean), [RingTimeJumpInduction.lean](../lean/VacuumBlackHoles/RingTimeJumpInduction.lean), and [RingTimeJumpNative.lean](../lean/VacuumBlackHoles/RingTimeJumpNative.lean). The native theorem `primitive_last_time_jump` needs no balance and uses the exterior entry \(\alpha=J_{01}\) of the total collected jump. All four modules, including the factorization in [RingTimeJumpFactor.lean](../lean/VacuumBlackHoles/RingTimeJumpFactor.lean), build with only the three standard axioms. The [native control script](https://github.com/JamesBrofos/5d-vacuum-black-holes/blob/research-record/scripts/ring_one_spin_terminal_jump.py) also checks an interval-isolated rotating returning chain with a strictly negative last time jump and three distinct nonzero corner defects.

The [penultimate source calculation](../lean/VacuumBlackHoles/RingPenultimateSource.lean) transports the native lower square across the last junction before contracting it with the three exterior rows. If \(r=2r_E^-\), \(e=\lambda_E\), and \(c_1=e a_{12}-f_1a_{11}\), its exact signed Gram pole is
\[
    G_Y=r(-f_0,c_1/e,1)^{\otimes2}.
\]
Here both spins are arbitrary; the formula also holds when the first junction of the last axis is incident on the horizon. The declaration `penultimate_gram_pole` builds from the native chain and its strict signs. In the angular product the identity \(v c=e\) supplies the final component independently of the complementary generator.

The native [right-sided exclusion](../lean/VacuumBlackHoles/RingOneSpinChart.lean) now combines the time recurrence, signed penultimate minor, and three-row spatial jump inequality. Its premises are the original signed matrix data, primitive angular lattice, an empty left finite list, at least two right axes and \(j_2=0\). It proves failure of full balance at any horizon index. The construction reads both finite generator directions from the physical lattice, permits either orientation on the terminal axis, and uses its actual complementary frame.
