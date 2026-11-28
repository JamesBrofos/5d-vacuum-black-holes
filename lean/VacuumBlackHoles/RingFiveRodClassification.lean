import VacuumBlackHoles.RingOneSidedAllSpins
import VacuumBlackHoles.SplitRingNativeWitness

/-! The native index-zero exclusions for the three horizon placements with
two finite axes, as proved in `https://github.com/JamesBrofos/5d-vacuum-black-holes/blob/research-record/notes/split-ring-closure.md`. -/
namespace VacuumBlackHoles.GeneralTransfer
noncomputable section

/-- With two finite axes in total, full balance is impossible at index zero. -/
theorem five_rod_ring_unbalanced (d : Data) (signed : Signed d) (lattice : AdmissibleLattice d)
    (count : d.leftAxes.length + d.rightAxes.length = 2) (ringIndex : d.index = 0) :
    ¬ d.Balanced := by
  intro balanced
  by_cases side : d.leftAxes = [] ∨ d.rightAxes = []
  · have one := one_sided_balanced_ring d signed lattice balanced side ringIndex
    omega
  · have left := List.length_pos_iff.mpr (fun h => side (.inl h))
    have right := List.length_pos_iff.mpr (fun h => side (.inr h))
    exact five_rod_split_ring_unbalanced d signed lattice (by omega) (by omega) ringIndex balanced

/-- The signed primitive split five-rod control realizes all hypotheses. -/
theorem five_rod_split_witness :
    ∃ d : Data, Signed d ∧ AdmissibleLattice d ∧ d.index = 0 ∧
      d.leftAxes.length + d.rightAxes.length = 2 ∧ ¬ d.Balanced := by
  obtain ⟨s,l,a,b,i,u⟩ := Split.NativeRingWitness.control
  exact ⟨_,s,l,i,by omega,u⟩

/-- Both physical balanced rings survive with exactly one finite axis. -/
theorem four_rod_balance_controls :
    (Witness.ringData.Balanced ∧ Witness.ringData.index = 0 ∧
      Witness.ringData.leftAxes.length + Witness.ringData.rightAxes.length = 1) ∧
    (TwoSpinRing.data.Balanced ∧ TwoSpinRing.data.index = 0 ∧
      TwoSpinRing.data.leftAxes.length + TwoSpinRing.data.rightAxes.length = 1) := by
  obtain ⟨_,_,a,b,_,c⟩ := balanced_one_sided_control
  obtain ⟨_,_,e,f,_,_,g⟩ := two_spin_one_sided_control
  exact ⟨⟨a,b,c⟩,⟨e,f,g⟩⟩

#print axioms five_rod_ring_unbalanced
#print axioms five_rod_split_witness
#print axioms four_rod_balance_controls

end
end VacuumBlackHoles.GeneralTransfer
