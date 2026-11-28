import VacuumBlackHoles.FiveRodSpectral
import VacuumBlackHoles.FiveRodSlice

/-! Joint corner balance at winding one in the original five-rod equations. -/

namespace VacuumBlackHoles.FiveRod
noncomputable section

/-- Smooth corners require these negative sums of the incident k-residues to vanish. -/
def innerGap (n : ℝ) (p : Data) : ℝ := -(residue n p .D .DE + residue n p .E .DE)
def outerGap (n : ℝ) (p : Data) : ℝ := -(residue n p .E .ER + residue n p .R .ER)

/-- Only the lower spatial gauge entries and the two skew entries through index two at
the outermost pole are needed. The other corner signs follow on a putative joint zero. -/
theorem windingOne_no_joint_balance (p : Data) (hj : p.j2 = 0) (hd : 0 < p.lamD)
    (he : 0 < p.e) (hh : 0 < p.h)
    (hEm : 0 < residue 1 p .E .DE) (hRm : 0 < residue 1 p .R .ER)
    (gD : gaugeEntry 1 p .HD 1 = 0) (gE : gaugeEntry 1 p .DE 1 = 0)
    (s0 : skew 1 p .ER 0 2 = 0) (s1 : skew 1 p .ER 1 2 = 0) :
    ¬ (innerGap 1 p = 0 ∧ outerGap 1 p = 0) := by
  have eqs := sliceEquations_of_matrices p hj hd he hh gD gE s0 s1
  simpa only [innerGap, outerGap, neg_eq_zero] using
    (FiveRodSlice.noJointBalance _ _ _ _ _ _ _ _ _ _ hd he hh hEm hRm eqs)

/-- Spectral symmetry at all ordinary parameters and the two reconstructed
lower spatial gauge equations rule out simultaneous smooth corner matching. -/
theorem symmetric_windingOne_no_joint_balance (p : Data) (hj : p.j2 = 0)
    (hd : 0 < p.lamD) (he : 0 < p.e) (hh : 0 < p.h)
    (hEm : 0 < residue 1 p .E .DE) (hRm : 0 < residue 1 p .R .ER)
    (gD : gaugeEntry 1 p .HD 1 = 0) (gE : gaugeEntry 1 p .DE 1 = 0)
    (sym : SymmetricData 1 p) :
    ¬ (innerGap 1 p = 0 ∧ outerGap 1 p = 0) :=
  windingOne_no_joint_balance p hj hd he hh hEm hRm gD gE
    (skew_of_spectral_symmetry 1 p hh hd he sym .ER 0 2)
    (skew_of_spectral_symmetry 1 p hh hd he sym .ER 1 2)

#print axioms windingOne_no_joint_balance
#print axioms symmetric_windingOne_no_joint_balance
end
end VacuumBlackHoles.FiveRod
