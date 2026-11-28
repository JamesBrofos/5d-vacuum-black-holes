import VacuumBlackHoles.RingOneSpinChart
import VacuumBlackHoles.RingExteriorSpinPlacement
import VacuumBlackHoles.OneAxisRing

/-! The spin labels refer to the normalized angular momenta of the native
matrix form in its asymptotic axial basis. -/
namespace VacuumBlackHoles.GeneralTransfer
noncomputable section
open SameSide PublishedGeometry

theorem second_momentum_zero_axis_count (d : Data) (h : Signed d) (lattice : AdmissibleLattice d)
    (balanced : d.Balanced) (spin : d.j2=0) :
    d.leftAxes=[] ∧ d.rightAxes.length≤1 := by
  have left := (GeneralGram.Indexed.Spin.balanced_spin_placement d h lattice balanced).1 spin
  refine ⟨left,?_⟩
  by_contra! many
  exact OneSided.one_spin_right_unbalanced d h lattice left many spin balanced

theorem second_momentum_zero_ring (d : Data) (h : Signed d) (lattice : AdmissibleLattice d)
    (balanced : d.Balanced) (spin : d.j2=0) (ring : d.index=0) :
    d.leftAxes=[] ∧ d.rightAxes.length=1 := by
  obtain ⟨left,right⟩ := second_momentum_zero_axis_count d h lattice balanced spin
  refine ⟨left,?_⟩
  have ne : d.rightAxes≠[] := by
    intro e
    norm_num [Data.index,Data.leftNeighbor,Data.rightNeighbor,left,e,Chain.lastRod,direction,
      General.wedge,Data.L,leftRod,Data.right] at ring
  have pos := List.length_pos_iff.mpr ne
  omega

theorem published_second_momentum_zero_ring_diagram {Q S : Type*} [TopologicalSpace Q]
    [TopologicalSpace S] {project : S → Q} {gram : Q → M} (i : PublishedGeometricInputs project gram)
    (spin : i.matrixForm.data.j2=0) (ring : i.orbitRods.rods.index=0) : i.orbitRods.rods.FourRodRing := by
  obtain ⟨signed,balanced,lattice⟩ := published_admissible i
  have eq : i.matrixForm.data.index=0 := by rw [i.matrixForm.index_eq,ring,Nat.cast_zero]
  obtain ⟨l,r⟩ := second_momentum_zero_ring _ signed lattice balanced spin eq
  have ll := congrArg List.length i.matrixForm.leftVectors
  have rr := congrArg List.length i.matrixForm.rightVectors
  simp only [List.length_map,RodDiagram.leftLabels,RodDiagram.rightLabels] at ll rr
  rw [l,List.length_nil] at ll
  rw [r] at rr
  exact fourRodRing_of_one_index_zero _ (by omega) ring

#print axioms second_momentum_zero_ring
#print axioms published_second_momentum_zero_ring_diagram
end
end VacuumBlackHoles.GeneralTransfer
