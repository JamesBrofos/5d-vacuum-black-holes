import VacuumBlackHoles.PublishedRingExample

/-! The primitive angular lattice identifies the admissible one-finite-axis
ring diagram up to an independent sign and reversal of the Weyl interval. -/
namespace VacuumBlackHoles.PublishedGeometry
noncomputable section

/-- Directions are unoriented; the primitive component along the surviving
coordinate is allowed to be either sign. The lengths are unrestricted. -/
def RodDiagram.FourRodRing (r : RodDiagram) : Prop :=
  (∃ a, r.leftAxes = [] ∧ r.rightAxes = [a] ∧
    a.generator.first = 0 ∧ a.generator.second.natAbs = 1) ∨
  (∃ a, r.leftAxes = [a] ∧ r.rightAxes = [] ∧
    a.generator.first.natAbs = 1 ∧ a.generator.second = 0)

theorem index_zero_has_finite_axis (r : RodDiagram) (h : r.index = 0) :
    r.leftAxes ≠ [] ∨ r.rightAxes ≠ [] := by
  by_contra! hempty
  simp [RodDiagram.index,RodDiagram.leftNeighbor,RodDiagram.rightNeighbor,
    RodDiagram.leftLabels,RodDiagram.rightLabels,hempty.1,hempty.2,
    leftExterior,rightExterior,PrimitiveAxis.determinant] at h

theorem fourRodRing_of_one_index_zero (r : RodDiagram)
    (one : r.leftAxes.length + r.rightAxes.length = 1) (zero : r.index = 0) :
    r.FourRodRing := by
  by_cases empty : r.leftAxes = []
  · obtain ⟨a, axis⟩ := List.length_eq_one_iff.mp (by simpa [empty] using one : r.rightAxes.length = 1)
    have first : a.generator.first = 0 := by
      simpa [RodDiagram.index,RodDiagram.leftNeighbor,RodDiagram.rightNeighbor,
        RodDiagram.leftLabels,RodDiagram.rightLabels,empty,axis,leftExterior,PrimitiveAxis.determinant]
        using zero
    have unit := a.generator.primitive
    simp [first] at unit
    exact Or.inl ⟨a,empty,axis,first,unit⟩
  · have pos : 0 < r.leftAxes.length := List.length_pos_iff.mpr empty
    have right : r.rightAxes = [] := List.length_eq_zero_iff.mp (by omega)
    obtain ⟨a, axis⟩ := List.length_eq_one_iff.mp (by omega : r.leftAxes.length = 1)
    have second : a.generator.second = 0 := by
      simpa [RodDiagram.index,RodDiagram.leftNeighbor,RodDiagram.rightNeighbor,
        RodDiagram.leftLabels,RodDiagram.rightLabels,axis,right,rightExterior,PrimitiveAxis.determinant]
        using zero
    have unit := a.generator.primitive
    simp [second] at unit
    exact Or.inr ⟨a,axis,right,unit,second⟩

/-- The published four-rod balanced ring realizes this diagram. -/
theorem balanced_ring_diagram_control : PublishedRingExample.rods.FourRodRing := by
  apply fourRodRing_of_one_index_zero <;>
    norm_num [PublishedRingExample.rods,RodDiagram.index,RodDiagram.leftNeighbor,RodDiagram.rightNeighbor,
      RodDiagram.leftLabels,RodDiagram.rightLabels,leftExterior,PrimitiveAxis.determinant]

#print axioms index_zero_has_finite_axis
#print axioms fourRodRing_of_one_index_zero
#print axioms balanced_ring_diagram_control
end
end VacuumBlackHoles.PublishedGeometry
