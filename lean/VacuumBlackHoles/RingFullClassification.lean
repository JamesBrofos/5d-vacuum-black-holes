import VacuumBlackHoles.RingTheoremS
import VacuumBlackHoles.BubbleExteriorRigidity
import VacuumBlackHoles.RingHorizonPrimitiveDirection
import VacuumBlackHoles.RingOneSidedAllSpins
import VacuumBlackHoles.RingOuterPressureMeasure
import VacuumBlackHoles.RingProjectedHorizonSpin

/-! The classification of signed, primitive, fully balanced single-horizon diagrams. -/
namespace VacuumBlackHoles.GeneralTransfer
noncomputable section
open SameSide PublishedGeometry GeneralGram.Indexed

/-- A single finite ring axis with its primitive direction in the fixed asymptotic
basis. Both signs of the generator and both Weyl orders are included. -/
def Data.FourRodRing (d : Data) : Prop :=
  (∃ a, d.leftAxes = [] ∧ d.rightAxes = [a] ∧
    (direction a = leftExterior.vector ∨ direction a = -leftExterior.vector)) ∨
  (∃ a, d.leftAxes = [a] ∧ d.rightAxes = [] ∧
    (direction a = rightExterior.vector ∨ direction a = -rightExterior.vector))

theorem Data.FourRodRing.axis_count {d : Data} (shape : d.FourRodRing) :
    d.leftAxes.length + d.rightAxes.length = 1 := by
  rcases shape with ⟨_, left, right, _⟩ | ⟨_, left, right, _⟩ <;> simp [left, right]

/-- The ordinary junction at either exterior supplies a nonzero angular column.
Strictness and the integral horizon labels then force index zero. -/
theorem admissible_index_zero_of_finite_axis (d : Data) (h : Signed d)
    (lat : AdmissibleLattice d) (bal : d.Balanced)
    (finiteAxis : d.leftAxes ≠ [] ∨ d.rightAxes ≠ []) : d.index = 0 := by
  have column : (rodSources d).leftOther ≠ 0 ∨ (rodSources d).rightOther ≠ 0 := by
    rcases finiteAxis with left | right
    · left
      have positive := List.length_pos_iff.mpr left
      have unit := left_lattice_unit d lat positive
      let i : Fin (d.leftAxes.length + 1) := ⟨1, by omega⟩
      intro zero
      have first := congrFun zero i.succ
      change (rodAt d 1).inv 2 1 = 0 at first
      simp [first] at unit
    · right
      have positive := List.length_pos_iff.mpr right
      have unit := right_lattice_unit d lat positive
      let i : Fin (d.rightAxes.length + 1) := ⟨1, by omega⟩
      have site : rightSite d i + 1 = lastRightSite d := by simp [rightSite, i, lastRightSite]
      intro zero
      have last := congrFun zero i.succ
      change (rodAt d (rightSite d i + 1)).inv 2 2 = 0 at last
      rw [site] at last
      simp [last] at unit
  have strict := balanced_horizon_index_strict d h bal column
  obtain ⟨u, v, left, right⟩ := horizon_labels d lat
  have integral := index_eq_int d u.first u.second v.first v.second left right
  rw [integral] at strict ⊢
  have less : |u.first * v.second - u.second * v.first| < (1 : ℤ) := by exact_mod_cast strict
  have lower := abs_nonneg (u.first * v.second - u.second * v.first)
  exact_mod_cast (show |u.first * v.second - u.second * v.first| = 0 by omega)

/-- The horizon determinant and primitivity identify the signed line of a sole
finite axis. The frame complementary to that generator is arbitrary. -/
theorem four_rod_ring_of_axis_count (d : Data) (lat : AdmissibleLattice d)
    (ring : d.index = 0) (count : d.leftAxes.length + d.rightAxes.length = 1) :
    d.FourRodRing := by
  have parallel := horizon_directions_eq_or_neg d lat ring
  by_cases left : d.leftAxes = []
  · obtain ⟨a, right⟩ := List.length_eq_one_iff.mp (by simpa [left] using count : d.rightAxes.length = 1)
    have outside : direction d.leftNeighbor = leftExterior.vector := by
      simp [Data.leftNeighbor, left, Chain.lastRod, direction, Data.L, leftRod, leftExterior,
        PrimitiveAxis.vector]
    have inside : d.rightNeighbor = a := by simp [Data.rightNeighbor, right]
    exact Or.inl ⟨a, left, right, by simpa only [outside, inside] using parallel⟩
  · have positive := List.length_pos_iff.mpr left
    have right : d.rightAxes = [] := List.length_eq_zero_iff.mp (by omega)
    obtain ⟨a, left⟩ := List.length_eq_one_iff.mp (by omega : d.leftAxes.length = 1)
    have outside : direction d.rightNeighbor = rightExterior.vector := by
      simp [Data.rightNeighbor, right, direction, Data.right, rightExterior, PrimitiveAxis.vector]
    have inside : d.leftNeighbor = a := by simp [Data.leftNeighbor, left, Chain.lastRod]
    rw [outside, inside] at parallel
    refine Or.inr ⟨a, left, right, ?_⟩
    rcases parallel with pos | neg
    · exact Or.inl pos.symm
    · exact Or.inr (by simp [neg])

/-- A fully balanced native datum has either the three-rod diagram of index one
or a four-rod ring. This covers arbitrary spins, spacings, and numbers of axes. -/
theorem admissible_balanced_diagram (d : Data) (h : Signed d) (lat : AdmissibleLattice d)
    (bal : d.Balanced) :
    (d.leftAxes = [] ∧ d.rightAxes = [] ∧ d.index = 1) ∨ (d.index = 0 ∧ d.FourRodRing) := by
  by_cases empty : d.leftAxes = [] ∧ d.rightAxes = []
  · refine Or.inl ⟨empty.1, empty.2, ?_⟩
    norm_num [Data.index, Data.leftNeighbor, Data.rightNeighbor, empty.1, empty.2,
      Chain.lastRod, direction, General.wedge, Data.L, leftRod, Data.right]
  · have ring := admissible_index_zero_of_finite_axis d h lat bal (not_and_or.mp empty)
    by_cases zeroSpin : d.j1 = 0 ∨ d.j2 = 0
    · exact Or.inr ⟨ring, four_rod_ring_of_axis_count d lat ring
        (zero_momentum_ring d h lat bal zeroSpin ring)⟩
    have side : d.leftAxes = [] ∨ d.rightAxes = [] := by
      by_contra! populated
      exact admissible_split_ring_unbalanced d h lat ring (List.length_pos_iff.mpr populated.1)
        (List.length_pos_iff.mpr populated.2) bal
    exact Or.inr ⟨ring, four_rod_ring_of_axis_count d lat ring
      (one_sided_balanced_ring d h lat bal side ring)⟩

/-- Two or more finite axes force an unbalanced ordinary corner. -/
theorem admissible_extra_axes_unbalanced (d : Data) (h : Signed d) (lat : AdmissibleLattice d)
    (many : 2 ≤ d.leftAxes.length + d.rightAxes.length) : ¬ d.Balanced := by
  intro bal
  rcases admissible_balanced_diagram d h lat bal with ⟨left, right, _⟩ | ⟨_, shape⟩
  · simp [left, right] at many
  · have one := shape.axis_count
    omega

theorem six_rod_ring_unbalanced (d : Data) (h : Signed d) (lat : AdmissibleLattice d)
    (count : d.leftAxes.length + d.rightAxes.length = 3) (_ring : d.index = 0) : ¬d.Balanced :=
  admissible_extra_axes_unbalanced d h lat (by omega)

theorem seven_rod_ring_unbalanced (d : Data) (h : Signed d) (lat : AdmissibleLattice d)
    (count : d.leftAxes.length + d.rightAxes.length = 4) (_ring : d.index = 0) : ¬d.Balanced :=
  admissible_extra_axes_unbalanced d h lat (by omega)

theorem seven_rod_zero_projection_unbalanced (d : Data) (h : Signed d) (lat : AdmissibleLattice d)
    (count : d.leftAxes.length + d.rightAxes.length = 4) (ring : d.index = 0)
    (_zero : ProjectedSpin.momentum d d.leftNeighbor = 0) : ¬d.Balanced :=
  seven_rod_ring_unbalanced d h lat count ring

theorem four_rod_classification_controls :
    (Signed Witness.ringData ∧ AdmissibleLattice Witness.ringData ∧ Witness.ringData.Balanced ∧
      Witness.ringData.FourRodRing) ∧
    (Signed TwoSpinRing.data ∧ AdmissibleLattice TwoSpinRing.data ∧ TwoSpinRing.data.Balanced ∧
      TwoSpinRing.data.FourRodRing) := by
  obtain ⟨h, lat, bal, idx, _, count⟩ := balanced_one_sided_control
  obtain ⟨h', lat', bal', idx', _, _, count'⟩ := two_spin_one_sided_control
  exact ⟨⟨h, lat, bal, four_rod_ring_of_axis_count _ lat idx count⟩,
    ⟨h', lat', bal', four_rod_ring_of_axis_count _ lat' idx' count'⟩⟩

/-- A balanced, primitive four-rod ring has exactly vanishing projected
angular momentum, as in the seven-rod zero-projection corollary. -/
theorem four_rod_zero_projection_control :
    Signed Witness.ringData ∧ AdmissibleLattice Witness.ringData ∧ Witness.ringData.index = 0 ∧
      Witness.ringData.Balanced ∧ Witness.ringData.FourRodRing ∧
      ProjectedSpin.momentum Witness.ringData Witness.ringData.leftNeighbor = 0 := by
  obtain ⟨h, lat, bal, idx, _, count⟩ := balanced_one_sided_control
  refine ⟨h, lat, idx, bal, four_rod_ring_of_axis_count _ lat idx count, ?_⟩
  norm_num [ProjectedSpin.momentum, Data.leftNeighbor, Witness.ringData, Chain.lastRod, Data.L, leftRod]

/-- The two-spin control also realizes the negative generator on the other
side, with the signed momenta in the exchanged asymptotic marking. -/
theorem reflected_negative_two_spin_control :
    let d := Reversal.mirror (AxialOrientation.other TwoSpinRing.data)
    Signed d ∧ AdmissibleLattice d ∧ d.Balanced ∧ d.j1 = 1/7 ∧ d.j2 = 13/14 ∧
      ∃ a, d.leftAxes = [a] ∧ d.rightAxes = [] ∧ direction a = -rightExterior.vector := by
  dsimp only
  obtain ⟨h, lat, bal, _, _, _, _⟩ := two_spin_one_sided_control
  have signed := AxialOrientation.signed _ h
  have lattice := AxialOrientation.lattice_right _ h lat rfl
  have balanced := AxialOrientation.balanced _ bal
  refine ⟨Reversal.signed _ signed, Reversal.lattice _ lattice, Reversal.balanced _ signed balanced,
    rfl, rfl, Reversal.axis (AxialOrientation.changeRod TwoSpinRing.finiteAxis), rfl, rfl, ?_⟩
  have normal := h.axes TwoSpinRing.finiteAxis (by simp [Data.axes, TwoSpinRing.data])
  rw [Reversal.axis_direction, AxialOrientation.normal_change _ normal]
  funext i
  fin_cases i <;> simp [Reversal.swapVector, direction, AxialOrientation.flip_row,
    TwoSpinRing.finiteAxis, rightExterior, PrimitiveAxis.vector]

theorem three_rod_classification_control :
    Signed Witness.spherical ∧ AdmissibleLattice Witness.spherical ∧ Witness.spherical.Balanced ∧
      Witness.spherical.leftAxes = [] ∧ Witness.spherical.rightAxes = [] ∧
      Witness.spherical.index = 1 := by
  obtain ⟨h, bal, idx⟩ := Witness.spherical_witness
  exact ⟨h, ⟨[], [], rfl, rfl, by simp, by simp⟩, bal, rfl, rfl, idx⟩

theorem nonprimitive_classification_control :
    let d := RealFrameWitness.point
    Signed d ∧ d.Balanced ∧ d.index = 0 ∧ ¬AdmissibleLattice d ∧ ¬d.FourRodRing := by
  dsimp only
  obtain ⟨h, bal, idx, _⟩ := RealFrameWitness.counterexample
  refine ⟨h, bal, idx, scaled_frame_not_admissible, ?_⟩
  intro shape
  have bad := shape.axis_count
  norm_num [RealFrameWitness.point] at bad

#print axioms admissible_index_zero_of_finite_axis
#print axioms four_rod_ring_of_axis_count
#print axioms admissible_balanced_diagram
#print axioms admissible_extra_axes_unbalanced
#print axioms six_rod_ring_unbalanced
#print axioms seven_rod_ring_unbalanced
#print axioms seven_rod_zero_projection_unbalanced
#print axioms four_rod_classification_controls
#print axioms four_rod_zero_projection_control
#print axioms reflected_negative_two_spin_control
#print axioms three_rod_classification_control
#print axioms nonprimitive_classification_control

end
end VacuumBlackHoles.GeneralTransfer

namespace VacuumBlackHoles
open PublishedGeometry GeneralTransfer

/-- All rod lists and primitive labels are those of the geometric inputs
for the same orbit map and Killing Gram matrix. -/
theorem published_admissible_rod_diagram
    {Q S : Type*} [TopologicalSpace Q] [TopologicalSpace S]
    {project : S → Q} {gram : Q → M} (inputs : PublishedGeometricInputs project gram) :
    (inputs.orbitRods.rods.leftAxes = [] ∧ inputs.orbitRods.rods.rightAxes = []) ∨
      inputs.orbitRods.rods.FourRodRing := by
  obtain ⟨h, bal, lat⟩ := published_admissible inputs
  have left := congrArg List.length inputs.matrixForm.leftVectors
  have right := congrArg List.length inputs.matrixForm.rightVectors
  simp only [List.length_map, RodDiagram.leftLabels, RodDiagram.rightLabels] at left right
  rcases admissible_balanced_diagram _ h lat bal with
    ⟨emptyLeft, emptyRight, _⟩ | ⟨idx, shape⟩
  · rw [emptyLeft, List.length_nil] at left
    rw [emptyRight, List.length_nil] at right
    exact Or.inl ⟨List.length_eq_zero_iff.mp left.symm, List.length_eq_zero_iff.mp right.symm⟩
  · have count := shape.axis_count
    rw [inputs.matrixForm.index_eq] at idx
    exact Or.inr (fourRodRing_of_one_index_zero _ (by omega) (by exact_mod_cast idx))

#print axioms published_admissible_rod_diagram
end VacuumBlackHoles
