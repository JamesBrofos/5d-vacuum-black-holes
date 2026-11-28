import VacuumBlackHoles.RingReversalSigned

/-! Single-angular-momentum classification of index-zero diagrams in either
orientation of the asymptotic axial basis. -/
namespace VacuumBlackHoles.GeneralTransfer
noncomputable section
open SameSide PublishedGeometry

theorem first_momentum_zero_axis_count (d : Data) (h : Signed d) (lat : AdmissibleLattice d)
    (bal : d.Balanced) (spin : d.j1=0) : d.rightAxes=[] ∧ d.leftAxes.length≤1 := by
  have q := second_momentum_zero_axis_count (Reversal.mirror d) (Reversal.signed d h)
    (Reversal.lattice d lat) (Reversal.balanced d h bal) spin
  simpa [Reversal.mirror] using q

theorem first_momentum_zero_ring (d : Data) (h : Signed d) (lat : AdmissibleLattice d)
    (bal : d.Balanced) (spin : d.j1=0) (ring : d.index=0) :
    d.rightAxes=[] ∧ d.leftAxes.length=1 := by
  obtain ⟨r,l⟩ := first_momentum_zero_axis_count d h lat bal spin
  refine ⟨r,?_⟩
  have ne : d.leftAxes≠[] := by
    intro e
    norm_num [Data.index,Data.leftNeighbor,Data.rightNeighbor,e,r,Chain.lastRod,direction,
      General.wedge,Data.L,leftRod,Data.right] at ring
  have pos := List.length_pos_iff.mpr ne
  omega

theorem zero_momentum_ring (d : Data) (h : Signed d) (lat : AdmissibleLattice d)
    (bal : d.Balanced) (spin : d.j1=0 ∨ d.j2=0) (ring : d.index=0) :
    d.leftAxes.length+d.rightAxes.length=1 := by
  rcases spin with z|z
  · obtain ⟨r,l⟩ := first_momentum_zero_ring d h lat bal z ring
    simp [r,l]
  · obtain ⟨l,r⟩ := second_momentum_zero_ring d h lat bal z ring
    simp [l,r]

theorem ring_with_extra_axes_needs_both_spins (d : Data) (h : Signed d)
    (lat : AdmissibleLattice d) (bal : d.Balanced) (ring : d.index=0)
    (extra : 2≤d.leftAxes.length+d.rightAxes.length) : d.j1≠0 ∧ d.j2≠0 := by
  have exclude (z : d.j1=0 ∨ d.j2=0) := by
    have count := zero_momentum_ring d h lat bal z ring
    exact (show False by omega)
  exact ⟨fun z => exclude (.inl z),fun z => exclude (.inr z)⟩

theorem published_zero_momentum_ring_diagram {Q S : Type*} [TopologicalSpace Q]
    [TopologicalSpace S] {project : S → Q} {gram : Q → M}
    (i : PublishedGeometricInputs project gram)
    (spin : i.matrixForm.data.j1=0 ∨ i.matrixForm.data.j2=0)
    (ring : i.orbitRods.rods.index=0) : i.orbitRods.rods.FourRodRing := by
  obtain ⟨signed,balanced,lattice⟩ := published_admissible i
  have eq : i.matrixForm.data.index=0 := by rw [i.matrixForm.index_eq,ring,Nat.cast_zero]
  have count := zero_momentum_ring _ signed lattice balanced spin eq
  have ll := congrArg List.length i.matrixForm.leftVectors
  have rr := congrArg List.length i.matrixForm.rightVectors
  simp only [List.length_map,RodDiagram.leftLabels,RodDiagram.rightLabels] at ll rr
  exact fourRodRing_of_one_index_zero _ (by omega) ring

/-- The reflected published one-spin ring realizes the first-momentum-zero
chart, including full spectral symmetry, all endpoint signs and balance. -/
theorem reflected_ring_control :
    let d := Reversal.mirror Witness.ringData
    Signed d ∧ AdmissibleLattice d ∧ d.Balanced ∧ d.index=0 ∧
      d.j1=0 ∧ d.j2=8/7 ∧ d.leftAxes.length=1 ∧ d.rightAxes=[] := by
  dsimp only
  obtain ⟨h,b,_⟩ := Witness.ring_witness
  have lat : AdmissibleLattice Witness.ringData :=
    (published_admissible PublishedExamples.balancedRingInputs).2.2
  refine ⟨Reversal.signed _ h,Reversal.lattice _ lat,Reversal.balanced _ h b,?_,rfl,rfl,rfl,rfl⟩
  norm_num [Reversal.mirror,Witness.ringData,Witness.ringAxis,Data.index,Data.leftNeighbor,
    Data.rightNeighbor,Chain.lastRod,direction,General.wedge,Data.right,Reversal.axis,Reversal.swap]

#print axioms reflected_ring_control
#print axioms first_momentum_zero_ring
#print axioms zero_momentum_ring
#print axioms ring_with_extra_axes_needs_both_spins
#print axioms published_zero_momentum_ring_diagram
end
end VacuumBlackHoles.GeneralTransfer
