import VacuumBlackHoles.RingPomeranskySenkovFamily
import VacuumBlackHoles.RingFullClassification

/-! Physical exterior identification after the unconditional primitive
rod-diagram classification. Both comparison families share the measured
asymptotic angular frame and the class in the uniqueness hypothesis. -/
namespace VacuumBlackHoles
noncomputable section
open PublishedGeometry GeneralTransfer

/-- Every exterior with the published single-horizon geometric inputs is
isometric to Myers–Perry or a member of the balanced Pomeransky–Sen'kov
family, including its singly spinning boundary. Both physical intervals
and momenta use the same mass and marking. -/
theorem published_single_horizon_exterior_classification
    {Q S E : Type*} [TopologicalSpace Q] [TopologicalSpace S]
    {project : S → Q} {gram : Q → GeneralTransfer.M}
    (inputs : PublishedGeometricInputs project gram)
    {docIsometry : Setoid E} {physical : E → PhysicalExteriorData}
    {mp : {l : ℝ // 0 < l} → ℝ × ℝ → E}
    {ps : PositiveMass → PomeranskySenkovParameter → E}
    (uniqueness : PublishedExteriorUniqueness docIsometry physical mp)
    (family : PublishedPomeranskySenkovFamily inputs physical ps) (x : E) (M : PositiveMass)
    (identified : physical x=inputs.orbitRods.rods.physicalData (physicalScale M) (physical x).angular)
    (normalized : NormalizedMomenta M inputs.matrixForm.data (physical x).angular) :
    docIsometry.r x (mp (physicalHorizonLength inputs.orbitRods.rods M) (physical x).angular) ∨
      ∃ p : PomeranskySenkovParameter, physical x=p.physicalData M ∧ docIsometry.r x (ps M p) := by
  let r := inputs.orbitRods.rods
  rcases published_admissible_rod_diagram inputs with ⟨left,right⟩|ring
  · left
    let y := mp (physicalHorizonLength r M) (physical x).angular
    have size : r.physicalData (physicalScale M) (physical x).angular=
        threeIntervalData (physicalHorizonLength r M).val (physical x).angular := by
      change r.leftAxes=[] at left
      change r.rightAxes=[] at right
      simp [RodDiagram.physicalData,threeIntervalData,physicalHorizonLength,left,right]
    have same : physical x=physical y :=
      (identified.trans size).trans (uniqueness.myersPerryData _ _).symm
    by_cases zero : (physical x).angular=(0,0)
    · exact uniqueness.static x y zero (same ▸ zero) (congrArg PhysicalExteriorData.horizon same)
    · exact uniqueness.rotating x y zero same
  · obtain ⟨p,data⟩ := family.fourRodData M (physical x).angular normalized ring
    have actual := identified.trans data
    have nz : (physical x).angular≠(0,0) := by rw [actual];exact p.angular_ne M
    exact Or.inr ⟨p,actual,uniqueness.rotating x (ps M p) nz (actual.trans (family.memberData M p).symm)⟩

#print axioms published_single_horizon_exterior_classification
end
end VacuumBlackHoles
