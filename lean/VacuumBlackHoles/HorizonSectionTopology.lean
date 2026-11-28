import VacuumBlackHoles.HorizonLensQuotient
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-! Common topology requirements for a compact horizon cross-section and explicit models. -/

noncomputable section

open TopologicalSpace

namespace VacuumBlackHoles.HorizonSection

abbrev Model := EuclideanSpace ℝ (Fin 3)

/-- Intrinsic topological hypotheses on the section. ConnectedSpace includes nonemptiness. -/
structure TopologyRequirements (S : Type*) [TopologicalSpace S] : Prop where
  compact : CompactSpace S
  connected : ConnectedSpace S
  hausdorff : T2Space S
  secondCountable : SecondCountableTopology S
  charts : Nonempty (ChartedSpace Model S)

theorem lens_topologyRequirements (p : ℕ) (q : ℤ) [NeZero p] (hc : p.Coprime q.natAbs) :
    TopologyRequirements (HorizonLens.Space p q) := by
  obtain ⟨compact, paths, sep⟩ := HorizonLens.space_topology p q
  exact ⟨compact, inferInstance, sep, ContinuousConstSMul.secondCountableTopology,
    ⟨HorizonLens.quotientCharts p q hc⟩⟩

theorem sphere_topologyRequirements : TopologyRequirements HorizonLens.Sphere := by
  let := HorizonLens.sphere_pathConnected
  let : Fact (Module.finrank ℝ HorizonLens.Ambient = 3 + 1) := ⟨HorizonLens.ambient_finrank⟩
  exact ⟨inferInstance, inferInstance, inferInstance, inferInstance, ⟨inferInstance⟩⟩

abbrev TwoSphere := Metric.sphere (0 : Model) 1

/-- The ring section is the product of the unit complex circle and the unit two-sphere. -/
abbrev RingSpace := Circle × TwoSphere

theorem ring_topologyRequirements : TopologyRequirements RingSpace := by
  have : PathConnectedSpace TwoSphere := by
    apply isPathConnected_iff_pathConnectedSpace.mp
    apply isPathConnected_sphere _ _ (by norm_num)
    exact Module.one_lt_rank_of_one_lt_finrank (by norm_num [Model])
  refine ⟨inferInstance, inferInstance, inferInstance, inferInstance, ⟨?_⟩⟩
  let P := ModelProd (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 2))
  let e : Model ≃ₜ P :=
    (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := 1) (m := 2)).toHomeomorph
  letI : ChartedSpace Model P := e.chartedSpace
  exact ChartedSpace.comp Model P RingSpace

#print axioms lens_topologyRequirements
#print axioms sphere_topologyRequirements
#print axioms ring_topologyRequirements

end VacuumBlackHoles.HorizonSection
