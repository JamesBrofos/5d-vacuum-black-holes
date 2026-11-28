import VacuumBlackHoles.HorizonSectionTopology
import VacuumBlackHoles.SpacetimeAsymptoticEnd

/-! The topology tested by the outer conjecture is that of the embedded
cross-section. Neither this smooth map nor its domain uses rod data. -/
open scoped Manifold ContDiff
open Set Topology
noncomputable section

namespace VacuumBlackHoles.Spacetime

/-- A compact horizon section will be modeled on a smooth three-manifold.
Compactness, connectedness, and its intersection with generators are
separate conditions. -/
abbrev SectionModel := HorizonSection.Model

structure SpacelikeEmbedding {M : Type*} [TopologicalSpace M] [ChartedSpace Model M]
    [IsManifold I ∞ M] (g : LorentzMetric M) (S : Type*) [TopologicalSpace S]
    [ChartedSpace SectionModel S] [IsManifold 𝓘(ℝ, SectionModel) ∞ S] where
  map : S → M
  embedding : IsEmbedding map
  smooth : ContMDiff 𝓘(ℝ, SectionModel) I ∞ map
  spacelike (s : S) (v : TangentSpace 𝓘(ℝ, SectionModel) s) (hv : v ≠ 0) :
    let di := mfderiv 𝓘(ℝ, SectionModel) I map s
    0 < g.form (map s) (di v) (di v)

theorem SpacelikeEmbedding.injective_differential {M S : Type*}
    [TopologicalSpace M] [ChartedSpace Model M] [IsManifold I ∞ M]
    [TopologicalSpace S] [ChartedSpace SectionModel S] [IsManifold 𝓘(ℝ, SectionModel) ∞ S]
    {g : LorentzMetric M} (i : SpacelikeEmbedding g S) (s : S) :
    Function.Injective (mfderiv 𝓘(ℝ, SectionModel) I i.map s) := by
  apply (LinearMap.ker_eq_bot.mp ?_)
  apply LinearMap.ker_eq_bot'.mpr
  intro v hv
  by_contra h
  have pos := i.spacelike s v h
  change (mfderiv 𝓘(ℝ, SectionModel) I i.map s) v = 0 at hv
  simp [hv] at pos

/-- Physical exterior hypotheses before asserting the existence of a
horizon. The causal domain is built from this record's metric and end. -/
structure StationaryVacuumExterior (M : Type*) [TopologicalSpace M] [T2Space M]
    [SecondCountableTopology M] [ConnectedSpace M] [ChartedSpace Model M] [IsManifold I ∞ M] where
  metric : LorentzMetric M
  vacuum : metric.IsVacuum
  timeOrientation : TimeOrientation metric
  flatEnd : FlatEnd metric
  symmetries : StationaryBiaxialEnd metric timeOrientation flatEnd
  hyperbolic : GloballyHyperbolicIn metric timeOrientation
    (outerCommunication metric timeOrientation flatEnd.chart.source)

/-- The intrinsic topology, spacelikeness and location of a prospective cut.
A full section must in addition meet each null generator exactly once. -/
structure SectionCandidate {M : Type*} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ConnectedSpace M] [ChartedSpace Model M] [IsManifold I ∞ M] (E : StationaryVacuumExterior M)
    (S : Type*) [TopologicalSpace S] [ChartedSpace SectionModel S]
    [IsManifold 𝓘(ℝ, SectionModel) ∞ S] extends SpacelikeEmbedding E.metric S where
  carrier : HorizonSection.TopologyRequirements S
  on_future_boundary :
    range map ⊆ futureExteriorBoundary E.metric E.timeOrientation E.flatEnd.chart.source

/-- Intended conclusion about the underlying topological space of the
section. The two indices quantify over the full coprime family. -/
def NoLensTopology (S : Type*) [TopologicalSpace S] : Prop :=
  ∀ (p : ℕ) [NeZero p], 2 ≤ p → ∀ q : ℤ, p.Coprime q.natAbs →
    ¬ Nonempty (S ≃ₜ HorizonLens.Space p q)

theorem noLensTopology_iff_of_homeomorph {S H : Type*} [TopologicalSpace S]
    [TopologicalSpace H] (e : S ≃ₜ H) : NoLensTopology S ↔ NoLensTopology H := by
  constructor
  · rintro hs p hp h₂ q hc ⟨f⟩
    exact hs p h₂ q hc ⟨e.trans f⟩
  · rintro hh p hp h₂ q hc ⟨f⟩
    exact hh p h₂ q hc ⟨e.symm.trans f⟩

theorem noLensTopology_range_iff {S M : Type*} [TopologicalSpace S] [TopologicalSpace M]
    {i : S → M} (h : IsEmbedding i) : NoLensTopology (range i) ↔ NoLensTopology S :=
  (noLensTopology_iff_of_homeomorph h.toHomeomorph).symm

/-- The same intrinsic admission condition used by SectionCandidate holds on
every coprime lens. Its proposed exclusion conclusion fails for each p ≥ 2. -/
theorem higher_index_lens_admitted (p : ℕ) [NeZero p] (h₂ : 2 ≤ p) (q : ℤ)
    (hc : p.Coprime q.natAbs) :
    HorizonSection.TopologyRequirements (HorizonLens.Space p q) ∧
      ¬ NoLensTopology (HorizonLens.Space p q) :=
  ⟨HorizonSection.lens_topologyRequirements p q hc, fun h ↦ h p h₂ q hc ⟨Homeomorph.refl _⟩⟩

/-- Every admissible higher-index lens occurs as an embedded product slice.
This tests the topology predicate on actual subspaces, independently of a metric. -/
theorem lens_slice (p : ℕ) [NeZero p] (h₂ : 2 ≤ p) (q : ℤ) (hc : p.Coprime q.natAbs) :
    ¬ NoLensTopology (range (Prod.mk (0 : ℝ × ℝ) :
      HorizonLens.Space p q → (ℝ × ℝ) × HorizonLens.Space p q)) := by
  rw [noLensTopology_range_iff (isEmbedding_prodMkRight _)]
  exact fun h ↦ h p h₂ q hc ⟨Homeomorph.refl _⟩

#print axioms SpacelikeEmbedding.injective_differential
#print axioms noLensTopology_range_iff
#print axioms higher_index_lens_admitted
#print axioms lens_slice
end VacuumBlackHoles.Spacetime
