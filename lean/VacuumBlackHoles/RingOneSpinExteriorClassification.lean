import VacuumBlackHoles.RingOneSpinFamily

/-! Conditional classification of domains of outer communication with at
least one vanishing physical asymptotic angular momentum. -/
namespace VacuumBlackHoles
noncomputable section
open PublishedGeometry GeneralTransfer

variable {Q S E : Type*} [TopologicalSpace Q] [TopologicalSpace S]
    {project : S → Q} {gram : Q → GeneralTransfer.M}
    {docIsometry : Setoid E} {physical : E → PhysicalExteriorData}
    {mp : {l : ℝ // 0<l} → ℝ × ℝ → E}
    {er : PositiveMass → EmparanReallParameter → E}

def physicalHorizonLength (r : RodDiagram) (M : PositiveMass) : {l : ℝ // 0<l} :=
  ⟨physicalScale M*r.horizonLength/2,
    div_pos (mul_pos (physicalScale_pos M) r.horizonPositive) (by norm_num)⟩

private theorem equivalent_of_data
    (uniqueness : PublishedExteriorUniqueness docIsometry physical mp) (x y : E)
    (same : physical x=physical y) : docIsometry.r x y := by
  by_cases zero : (physical x).angular=(0,0)
  · exact uniqueness.static x y zero (same ▸ zero) (congrArg PhysicalExteriorData.horizon same)
  · exact uniqueness.rotating x y zero same

/-- The input 'identified' relates the actual exterior's ordered physical
intervals to the published rod data at mass M. The normalization separately
ties the native charges to the same measured angular momenta in physical.
No premise fixes the topology, index, number of axes or ordering. -/
theorem published_one_spin_exterior
    (inputs : PublishedGeometricInputs project gram)
    (uniqueness : PublishedExteriorUniqueness docIsometry physical mp)
    (family : PublishedSingleSpinRingFamily inputs physical er) (x : E) (M : PositiveMass)
    (identified : physical x=inputs.orbitRods.rods.physicalData (physicalScale M) (physical x).angular)
    (normalized : NormalizedMomenta M inputs.matrixForm.data (physical x).angular)
    (spin : (physical x).angular.1=0 ∨ (physical x).angular.2=0) :
    docIsometry.r x (mp (physicalHorizonLength inputs.orbitRods.rods M) (physical x).angular) ∨
    ∃ p : EmparanReallParameter, (physical x).angular=p.angular M ∧ (physical x).angular≠(0,0) ∧
      docIsometry.r x (er M p) := by
  let rods := inputs.orbitRods.rods
  by_cases empty : rods.leftAxes=[] ∧ rods.rightAxes=[]
  · left
    apply equivalent_of_data uniqueness
    exact identified.trans ((by
      simp [RodDiagram.physicalData,threeIntervalData,physicalHorizonLength,
        empty.1,empty.2] : rods.physicalData (physicalScale M) (physical x).angular =
          threeIntervalData (physicalHorizonLength rods M).val (physical x).angular).trans
            (uniqueness.myersPerryData _ _).symm)
  · have ring := published_index_zero_of_finite_axis inputs (not_and_or.mp empty)
    have zero := spin.imp normalized.zeros.1.mpr normalized.zeros.2.mpr
    have diagram := published_zero_momentum_ring_diagram inputs zero ring
    obtain ⟨p,invariants⟩ := family.fourRodData M (physical x).angular normalized diagram spin
    have matched := identified.trans invariants
    have angular : (physical x).angular=p.angular M :=
      (congrArg PhysicalExteriorData.angular matched).trans (p.angular_eq M)
    have nz : (physical x).angular≠(0,0) := angular ▸ p.angular_ne M
    exact Or.inr ⟨p,angular,nz,uniqueness.rotating x (er M p) nz (matched.trans (family.memberData M p).symm)⟩

/-- The zero-momentum member of Myers–Perry is Tangherlini at the physical
horizon length. The ring branch is ruled out by its nonzero angular datum. -/
theorem published_zero_spins_tangherlini
    (inputs : PublishedGeometricInputs project gram)
    (uniqueness : PublishedExteriorUniqueness docIsometry physical mp)
    (family : PublishedSingleSpinRingFamily inputs physical er) (x : E) (M : PositiveMass)
    (identified : physical x=inputs.orbitRods.rods.physicalData (physicalScale M) (physical x).angular)
    (normalized : NormalizedMomenta M inputs.matrixForm.data (physical x).angular)
    (zero : (physical x).angular=(0,0)) :
    docIsometry.r x (mp (physicalHorizonLength inputs.orbitRods.rods M) (0,0)) := by
  rcases published_one_spin_exterior inputs uniqueness family x M identified normalized
    (.inl (by rw [zero])) with h|⟨_,_,ne,_⟩
  · simpa only [zero] using h
  · exact (ne zero).elim

/-- At ω=1/2 the one-spin ring has exactly the physical interval data of
the previously verified balanced-ring boundary for every positive mass. -/
theorem published_ring_comparison_control (M : PositiveMass) :
    let p : EmparanReallParameter := ⟨1/2,by norm_num,by norm_num,.right,false⟩
    let J : ℝ × ℝ := ((8/7)/momentumScale M,0)
    NormalizedMomenta M PublishedExamples.balancedRingInputs.matrixForm.data J ∧
      PublishedRingExample.rods.physicalData (physicalScale M) J=p.physicalData M := by
  dsimp only
  constructor
  · change 8/7=momentumScale M*((8/7)/momentumScale M) ∧ 0=momentumScale M*0
    constructor
    · field_simp [(momentumScale_pos M).ne']
    · simp
  · norm_num [PublishedRingExample.rods,RodDiagram.physicalData,
      EmparanReallParameter.physicalData,EmparanReallParameter.axisLength,
      EmparanReallParameter.horizonLength,EmparanReallParameter.angular,EmparanReallParameter.spin,
      EmparanReallParameter.generator]

theorem published_tangherlini_comparison_control (M : PositiveMass) :
    NormalizedMomenta M PublishedExamples.tangherliniInputs.matrixForm.data (0,0) ∧
    PublishedExamples.Tangherlini.rods.physicalData (physicalScale M) (0,0) =
    threeIntervalData (physicalHorizonLength PublishedExamples.Tangherlini.rods M).val (0,0) := by
  refine ⟨⟨?_,?_⟩,rfl⟩ <;> change 0=momentumScale M*0 <;> simp

#print axioms published_one_spin_exterior
#print axioms published_zero_spins_tangherlini
#print axioms published_ring_comparison_control
#print axioms published_tangherlini_comparison_control
end
end VacuumBlackHoles
