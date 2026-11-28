import VacuumBlackHoles.PublishedGeometricInputs
import VacuumBlackHoles.BubbleExteriorRigidity

/-! A smooth exterior junction supplies a nonzero omitted angular column in the Gram estimate. -/

namespace VacuumBlackHoles.PublishedGeometry
noncomputable section
open GeneralTransfer GeneralGram.Indexed

private theorem left_column_ne (d : Data) {v : General.Vec}
    (member : v ∈ d.leftAxes.map direction) (nz : v 0 ≠ 0) :
    (rodSources d).leftOther ≠ 0 := by
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp member
  obtain ⟨i, hi, eq⟩ := List.mem_iff_getElem.mp ha
  let j : Fin (d.leftAxes.length + 1) := ⟨i+1, by omega⟩
  have pos : rodAt d (i+1) = a := by
    change ((d.leftAxes++d.H::d.rightAxes)++[d.right]).getD i d.L = a
    rw [List.append_assoc, List.getD_append _ _ _ _ hi, List.getD_eq_getElem _ _ hi]
    exact eq
  intro h
  have value := congrFun h j.succ
  change (rodAt d (i+1)).inv 2 1 = 0 at value
  exact nz (pos ▸ value)

private theorem right_column_ne (d : Data) {v : General.Vec}
    (member : v ∈ d.rightAxes.map direction) (nz : v 1 ≠ 0) :
    (rodSources d).rightOther ≠ 0 := by
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp member
  obtain ⟨i, hi, eq⟩ := List.mem_iff_getElem.mp ha
  let j : Fin (d.rightAxes.length + 1) := ⟨d.rightAxes.length-i, by omega⟩
  have k : rightSite d j + 1 = d.leftAxes.length + (i+1) + 1 := by
    dsimp [rightSite,j]; omega
  have pos : rodAt d (rightSite d j + 1) = a := by
    rw [k]
    change ((d.leftAxes++d.H::d.rightAxes)++[d.right]).getD (d.leftAxes.length+(i+1)) d.L = a
    rw [List.append_assoc, List.getD_append_right _ _ _ _ (by omega), Nat.add_sub_cancel_left]
    change (d.rightAxes++[d.right]).getD i d.L = a
    rw [List.getD_append _ _ _ _ hi, List.getD_eq_getElem _ _ hi]
    exact eq
  intro h
  have value := congrFun h j.succ
  change (rodAt d (rightSite d j+1)).inv 2 2 = 0 at value
  exact nz (pos ▸ value)

theorem NecessaryMatrixForm.exterior_column_nonzero {Q S : Type*} [TopologicalSpace Q]
    {project : S → Q} {gram : Q → M} {o : OrbitRods project gram} (m : NecessaryMatrixForm o)
    (finiteAxis : o.rods.leftAxes ≠ [] ∨ o.rods.rightAxes ≠ []) :
    (rodSources m.data).leftOther ≠ 0 ∨ (rodSources m.data).rightOther ≠ 0 := by
  rcases finiteAxis with left | right
  · obtain ⟨a, rest, eq⟩ := List.exists_cons_of_ne_nil left
    have labels : o.rods.leftLabels = a.generator :: rest.map FiniteAxis.generator := by
      simp [RodDiagram.leftLabels, eq]
    have chain := o.ordinaryLeft
    rw [labels] at chain
    have det := (List.isChain_cons_cons.mp chain).1
    apply Or.inl
    apply left_column_ne m.data (v := a.generator.vector)
    · rw [m.leftVectors, labels]
      exact List.mem_map_of_mem (.head _)
    · change (a.generator.first : ℝ) ≠ 0
      exact_mod_cast (show a.generator.first ≠ 0 by
        intro z; simp [PrimitiveAxis.determinant,leftExterior,z] at det)
  · obtain ⟨rest, a, eq⟩ := (List.eq_nil_or_concat' o.rods.rightAxes).resolve_left right
    have labels : o.rods.rightLabels = rest.map FiniteAxis.generator ++ [a.generator] := by
      simp [RodDiagram.rightLabels,eq]
    have chain := o.ordinaryRight
    rw [labels, List.append_assoc] at chain
    have det := (List.isChain_append_cons_cons.mp chain).2.1
    apply Or.inr
    apply right_column_ne m.data (v := a.generator.vector)
    · rw [m.rightVectors, labels]
      apply List.mem_map_of_mem
      simp
    · change (a.generator.second : ℝ) ≠ 0
      exact_mod_cast (show a.generator.second ≠ 0 by
        intro z; simp [PrimitiveAxis.determinant,rightExterior,z] at det)

#print axioms NecessaryMatrixForm.exterior_column_nonzero
end
end VacuumBlackHoles.PublishedGeometry

namespace VacuumBlackHoles
noncomputable section
open PublishedGeometry GeneralTransfer

variable {Q S : Type*} [TopologicalSpace Q] [TopologicalSpace S]
    {project : S → Q} {gram : Q → M}

/-- For a regular boundary datum with a finite axis, the integral horizon index vanishes. -/
theorem published_index_zero_of_finite_axis (inputs : PublishedGeometricInputs project gram)
    (finiteAxis : inputs.orbitRods.rods.leftAxes ≠ [] ∨ inputs.orbitRods.rods.rightAxes ≠ []) :
    inputs.orbitRods.rods.index = 0 := by
  let m := inputs.matrixForm
  let G := boundaryBlocks inputs.orbitRods.chart gram m.data
  have length : 0 < m.data.h := m.horizonLength ▸ inputs.orbitRods.rods.horizonPositive
  have signed := signed_of_native_metric m.data G length m.normalAxes m.symmetry m.metric
  have balance := balanced_of_native_metric m.data G length m.normalAxes m.metric inputs.smoothCorners
  have bound := balanced_horizon_index_strict m.data signed balance (m.exterior_column_nonzero finiteAxis)
  rw [m.index_eq] at bound
  have h : inputs.orbitRods.rods.index < 1 := by exact_mod_cast bound
  omega

/-- Any spherical section satisfying the published inputs has only the two exterior axes. -/
theorem published_spherical_section_no_finite_axes (inputs : PublishedGeometricInputs project gram)
    (sphere : Nonempty (S ≃ₜ HorizonLens.Sphere)) :
    inputs.orbitRods.rods.leftAxes = [] ∧ inputs.orbitRods.rods.rightAxes = [] := by
  obtain ⟨e⟩ := sphere
  have order := inputs.horizonTopology 1 0 (by decide) ⟨e.trans (HorizonLens.indexOneHomeomorph 0)⟩
  by_contra finiteAxis
  have zero := published_index_zero_of_finite_axis inputs (not_and_or.mp finiteAxis)
  omega

#print axioms published_index_zero_of_finite_axis
#print axioms published_spherical_section_no_finite_axes
end
end VacuumBlackHoles
