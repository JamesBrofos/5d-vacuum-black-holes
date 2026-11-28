# Summing the two exterior time moments before expanding

This is a second derivation of the [distance-weighted time budget](ring-time-budget.md) suited to the matrix interface of the Lean library. Let \(T(y),S(y)\) denote the collected normalized forward and reverse products of all finite rods. Each forward factor is the inverse of its reverse factor away from the nodes, by the frame block–adjugate identities. Thus \(TS=I\). Writing \(J\) for the total forward jump, the first-order limits are \(y(T-I)\to J\), \(y(S-I)\to-J\). Consequently
\[
 y^2(T+S-2I)=y(T-I)\,y(I-S)\longrightarrow J^2.
\]
In the fixed exterior frames the left and right time entries, denoted \(F_L,F_R\), obey
\[
 F_L=T_{00}-J_{02}T_{20}/y,\qquad
 F_R=S_{00}+J_{01}S_{10}/(y-Z).
\]
These are the exact component equations used in the proof of `exterior_time_scaled`. Hence the coefficient of \(y^{-2}\) in \(F_L+F_R-2\) is \((J^2)_{00}-J_{02}J_{20}-J_{01}J_{10}=J_{00}^2=1\). The last equality uses the mass normalization on the horizon and the time-zero column of every finite axis jump.

For a finite sum of simple fractions with signed residues \(l_x,r_x\), their sums are \(1,-1\), respectively. The cancelling coefficient of \(y^{-1}\) allows the second coefficient to be read from \(\sum_x x(l_x+r_x)\), using \(y^2/(y-x)-y=x\,y/(y-x)\) away from the nodes. Thus \(\sum_x x(l_x+r_x)=1\). Subtracting \(B\sum l_x+A\sum r_x=B-A=h\) and using the one-sided time-pole supports gives \(\sum_{x<B}(B-x)(-l_x)+\sum_{x>A}(x-A)r_x=1-h\). This argument computes the sum directly. The separate measures and their endpoint signs are those read from the original exterior spectra.

**Lean.** [RingNativeTimeBudget.lean](../lean/VacuumBlackHoles/RingNativeTimeBudget.lean) proves `GeneralTransfer.total_time_budget` and `horizon_length_le_one` directly from `GeneralTransfer.Signed`, permitting arbitrary finite lists and axial frames. [RingTimeMeasureMoment.lean](../lean/VacuumBlackHoles/RingTimeMeasureMoment.lean) derives the shifted sums from the original exterior pole residues. Both modules build with only `propext`, `Classical.choice` and `Quot.sound`. The inverse-product derivation above passed fresh independent review.

The arbitrary-list consequence in [RingSplitTimeHorizon.lean](../lean/VacuumBlackHoles/RingSplitTimeHorizon.lean) is `split_outer_horizon_bound`. For any signed split diagram with unimodularity and balance at its two outer ordinary corners, it gives both \(h<1/50\) and \(\max(P,Q)>7\). Only the two exterior corner equations are used. The companion theorem `balanced_split_horizon_bound` obtains both equations and the required lattice units from full balance and primitive admissibility. [Endpoint projections](../lean/VacuumBlackHoles/RingNativeBoundaryProjection.lean), [pressures](../lean/VacuumBlackHoles/RingOuterPressureMeasure.lean), and the [scalar bound](../lean/VacuumBlackHoles/RingSplitBudgetArithmetic.lean) are separate lemmas. Both top-level statements passed the warnings-as-errors build and use the same three standard axioms. The surviving near-extremal regime still permits positive \(h\).

The pressure estimate (2) in the time budget note is `pressures_upper` in [RingTimePressureCap.lean](../lean/VacuumBlackHoles/RingTimePressureCap.lean). The strict bound on the sum of exterior finite lengths is `split_outer_finite_length_bound` in [RingSplitFiniteLength.lean](https://github.com/JamesBrofos/5d-vacuum-black-holes/blob/research-record/lean/BlackLens/RingSplitFiniteLength.lean). [RingTimeBudgetWitness.lean](../lean/VacuumBlackHoles/RingTimeBudgetWitness.lean) verifies that the normalized exterior budgets are \(1/7,19/28\) for the explicit balanced two-spin Pomeransky–Sen’kov point and zero on both sides for the index-zero, positive-length static split control. All three modules build, with only the three standard axioms in the printed statements. The static split control has unbalanced exterior corners, and the balanced two-spin ring has a single finite axis.
