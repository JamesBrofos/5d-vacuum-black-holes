import VacuumBlackHoles.CanonicalGenerators
import VacuumBlackHoles.RingFourRodPhysicalData

/-! Exterior comparison using one representative of each collapsing circle in the
common ordered and oriented angular basis at infinity. -/
namespace VacuumBlackHoles.PublishedGeometry
noncomputable section

def PhysicalExteriorData.canonical (x : PhysicalExteriorData) : PhysicalExteriorData :=
  let axis := fun (a : PrimitiveAxis × ℝ) => (a.1.canonical, a.2)
  {x with left := x.left.map axis, right := x.right.map axis}

@[simp] theorem PhysicalExteriorData.canonical_twice (x : PhysicalExteriorData) :
    x.canonical.canonical = x.canonical := by
  simp [canonical,List.map_map,Function.comp_def]

/-- Values of the exterior measurement in the fixed common basis. -/
abbrev CanonicalPhysicalData := {x : PhysicalExteriorData // x.canonical = x}

def PhysicalExteriorData.unmarked (x : PhysicalExteriorData) : CanonicalPhysicalData :=
  ⟨x.canonical,x.canonical_twice⟩

theorem PhysicalExteriorData.intervals (x : PhysicalExteriorData) :
    x.canonical.left.map Prod.snd = x.left.map Prod.snd ∧ x.canonical.horizon = x.horizon ∧
    x.canonical.right.map Prod.snd = x.right.map Prod.snd ∧ x.canonical.angular = x.angular := by
  simp [canonical,List.map_map,Function.comp_def]

@[simp] theorem canonical_threeIntervalData (l : ℝ) (J : ℝ × ℝ) :
    (threeIntervalData l J).canonical = threeIntervalData l J := rfl

def PomeranskySenkovParameter.reversedGenerator : PomeranskySenkovParameter → Bool
  | .single p => p.reversedGenerator
  | .double p => p.reversedGenerator

/-- The comparison chart has one choice of finite generator and still contains both
Weyl orders, all spin signs and the singly spinning boundary. -/
abbrev CanonicalRingParameter := {p : PomeranskySenkovParameter // p.reversedGenerator = false}

def PomeranskySenkovParameter.unmarked : PomeranskySenkovParameter → CanonicalRingParameter
  | .single p => ⟨.single {p with reversedGenerator := false}, rfl⟩
  | .double p => ⟨.double {p with reversedGenerator := false}, rfl⟩

private theorem generator_canonical (side : RingAxisSide) (rev : Bool) :
    (side.generator rev).canonical = side.generator false := by
  cases side <;> cases rev <;> rfl

theorem PomeranskySenkovParameter.unmarked_data (p : PomeranskySenkovParameter) (M : PositiveMass) :
    (p.unmarked.val.physicalData M) = (p.physicalData M).canonical := by
  cases p with
  | single p =>
    cases h : p.side <;>
      simp [-RingAxisSide.generator, unmarked, physicalData, EmparanReallParameter.physicalData,
        EmparanReallParameter.generator, EmparanReallParameter.angular, EmparanReallParameter.spin,
        EmparanReallParameter.axisLength, EmparanReallParameter.horizonLength,
        h, PhysicalExteriorData.canonical, generator_canonical]
  | double p =>
    cases h : p.side <;>
      simp [-RingAxisSide.generator, unmarked, physicalData, DoublySpinningRingParameter.physicalData,
        EmparanReallParameter.generator, DoublySpinningRingParameter.angular,
        DoublySpinningRingParameter.spin₁, DoublySpinningRingParameter.spin₂,
        DoublySpinningRingParameter.axisLength,DoublySpinningRingParameter.horizonLength,
        h, PhysicalExteriorData.canonical, generator_canonical]

/-- Native sign normalization reads the very same canonical interval labels as the
orbit diagram, in order and on both sides of the horizon. -/
theorem canonical_native_labels {Q S : Type*} [TopologicalSpace Q]
    {project : S → Q} {gram : Q → GeneralTransfer.M} {orbit : OrbitRods project gram}
    (m : NecessaryMatrixForm orbit) :
    (GeneralTransfer.GeneratorNormalization.data m.data).leftAxes.map GeneralTransfer.direction =
      (orbit.rods.leftLabels.map PrimitiveAxis.canonical).map PrimitiveAxis.vector ∧
    (GeneralTransfer.GeneratorNormalization.data m.data).rightAxes.map GeneralTransfer.direction =
      (orbit.rods.rightLabels.map PrimitiveAxis.canonical).map PrimitiveAxis.vector := by
  open GeneralTransfer GeneralTransfer.GeneratorNormalization in
  have read (xs : List R) (vs : List PrimitiveAxis) (normal : ∀ a ∈ xs, SameSide.Chain.NormalAxis a)
      (labels : xs.map direction = vs.map PrimitiveAxis.vector) :
      (xs.map rod).map direction = (vs.map PrimitiveAxis.canonical).map PrimitiveAxis.vector := by
    calc
      _ = (xs.map direction).map vector := by
        simp only [List.map_map]
        exact List.map_congr_left fun a ha => normal_direction a (normal a ha)
      _ = _ := by simp [labels,List.map_map,Function.comp_def,vector_primitive]
  exact ⟨read _ _ (fun a ha => m.normalAxes a (List.mem_append_left _ ha)) m.leftVectors,
    read _ _ (fun a ha => m.normalAxes a (List.mem_append_right _ ha)) m.rightVectors⟩

/-- The unchanged geometric inputs may use any signs in the native frames. Only
the extracted equality is projected to canonical physical data. -/
theorem canonical_four_rod_data {Q S : Type*} [TopologicalSpace Q] [TopologicalSpace S]
    {project : S → Q} {gram : Q → GeneralTransfer.M}
    (inputs : PublishedGeometricInputs project gram) (M : PositiveMass) (J : ℝ × ℝ)
    (normalized : NormalizedMomenta M inputs.matrixForm.data J) (ring : inputs.orbitRods.rods.FourRodRing) :
    ∃ p : CanonicalRingParameter,
      (inputs.orbitRods.rods.physicalData (physicalScale M) J).canonical = p.val.physicalData M := by
  obtain ⟨p,e⟩ := published_four_rod_physical_data inputs M J normalized ring
  exact ⟨p.unmarked, (congrArg PhysicalExteriorData.canonical e).trans (p.unmarked_data M).symm⟩

/-- Rotating uniqueness compares the canonical interval records of unmarked
exteriors. Its static field uses horizon length at vanishing angular momenta. -/
theorem canonical_exteriors {Q S E : Type*} [TopologicalSpace Q] [TopologicalSpace S]
    {project : S → Q} {gram : Q → GeneralTransfer.M}
    (inputs : PublishedGeometricInputs project gram)
    {docIsometry : Setoid E} {physical : E → CanonicalPhysicalData}
    {mp : {l : ℝ // 0 < l} → ℝ × ℝ → E}
    {ps : PositiveMass → CanonicalRingParameter → E}
    (uniqueness : PublishedExteriorUniqueness docIsometry (fun e => (physical e).val) mp)
    (memberData : ∀ M p, (physical (ps M p)).val = p.val.physicalData M)
    (x : E) (M : PositiveMass)
    (identified : (physical x).val =
      (inputs.orbitRods.rods.physicalData (physicalScale M) (physical x).val.angular).canonical)
    (normalized : NormalizedMomenta M inputs.matrixForm.data (physical x).val.angular) :
    docIsometry.r x (mp (physicalHorizonLength inputs.orbitRods.rods M) (physical x).val.angular) ∨
      ∃ p : CanonicalRingParameter, (physical x).val = p.val.physicalData M ∧ docIsometry.r x (ps M p) := by
  let r := inputs.orbitRods.rods
  rcases published_admissible_rod_diagram inputs with ⟨left,right⟩ | ring
  · left
    let y := mp (physicalHorizonLength r M) (physical x).val.angular
    have size : (r.physicalData (physicalScale M) (physical x).val.angular).canonical =
        threeIntervalData (physicalHorizonLength r M).val (physical x).val.angular := by
      change r.leftAxes = [] at left
      change r.rightAxes = [] at right
      simp [RodDiagram.physicalData, PhysicalExteriorData.canonical, threeIntervalData,
        physicalHorizonLength, left, right]
    have same : (physical x).val = (physical y).val :=
      (identified.trans size).trans (uniqueness.myersPerryData _ _).symm
    by_cases zero : (physical x).val.angular = (0,0)
    · exact uniqueness.static x y zero (same ▸ zero) (congrArg PhysicalExteriorData.horizon same)
    · exact uniqueness.rotating x y zero same
  · obtain ⟨p,e⟩ := canonical_four_rod_data inputs M _ normalized ring
    have actual := identified.trans e
    have nz : (physical x).val.angular ≠ (0,0) := by rw [actual]; exact p.val.angular_ne M
    exact Or.inr ⟨p,actual,uniqueness.rotating x (ps M p) nz (actual.trans (memberData M p).symm)⟩

#print axioms canonical_exteriors
end
end VacuumBlackHoles.PublishedGeometry
