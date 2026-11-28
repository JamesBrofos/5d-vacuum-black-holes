import VacuumBlackHoles.RingFullExteriorClassification
import VacuumBlackHoles.RingFourRodChartInverse
import VacuumBlackHoles.RingFourRodNativeEquations

/-! Match every marked, balanced four-rod datum to its physical ring parameters
at the measured mass and momenta. The last theorem uses only the actual
comparison metrics' invariants and the exterior uniqueness interface. -/

namespace VacuumBlackHoles.PublishedGeometry
open GeneralTransfer
noncomputable section

private def markedData (side : RingAxisSide) (rev : Bool) (M : PositiveMass)
    (a h j₁ j₂ : ℝ) : PhysicalExteriorData :=
  let rod := (RingAxisSide.generator side rev, physicalScale M*a/2)
  let horizon := physicalScale M*h/2
  let J₁ := j₁/momentumScale M
  let J₂ := j₂/momentumScale M
  match side with
  | .right => ⟨[],horizon,[rod],(J₁,J₂)⟩
  | .left => ⟨[rod],horizon,[],(J₂,J₁)⟩

private theorem physical_of_chart (x : Params) (side : RingAxisSide) (rev : Bool)
    (p : PomeranskySenkovParameter)
    (fit : p.MatchesNormalized side rev x.w1 x.w2 x.j1 x.j2 x.lamD (lamH x))
    (M : PositiveMass) :
    p.physicalData M = markedData side rev M x.lamD (lamH x) x.j1 x.j2 := by
  cases p with
  | single q =>
    obtain ⟨order,flip,_,_,a,h,j₁,j₂⟩ := fit
    cases side <;> cases rev <;>
      simp [PomeranskySenkovParameter.physicalData, EmparanReallParameter.physicalData,
        EmparanReallParameter.angular, EmparanReallParameter.generator, markedData,
        RingAxisSide.generator, order,flip,a,h,j₁,j₂]
  | double q =>
    obtain ⟨order,flip,_,_,a,h,j₁,j₂⟩ := fit
    cases side <;> cases rev <;>
      simp [PomeranskySenkovParameter.physicalData, DoublySpinningRingParameter.physicalData,
        DoublySpinningRingParameter.angular, EmparanReallParameter.generator, markedData,
        RingAxisSide.generator, order,flip,a,h,j₁,j₂]

private theorem right_marking (v : PrimitiveAxis) (z : v.first=0) (u : v.second.natAbs=1) :
    ∃ flip, RingAxisSide.generator .right flip=v := by
  obtain ⟨a,b,h⟩ := v
  change a=0 at z
  change b.natAbs=1 at u
  subst a
  rcases (by omega : b=1 ∨ b= -1) with rfl|rfl
  · exact ⟨false,rfl⟩
  · exact ⟨true,rfl⟩

private theorem left_marking (v : PrimitiveAxis) (u : v.first.natAbs=1) (z : v.second=0) :
    ∃ flip, RingAxisSide.generator .left flip=v := by
  obtain ⟨a,b,h⟩ := v
  change a.natAbs=1 at u
  change b=0 at z
  subst b
  rcases (by omega : a=1 ∨ a= -1) with rfl|rfl
  · exact ⟨false,rfl⟩
  · exact ⟨true,rfl⟩

private theorem unit_square {x : ℝ} {n : ℤ} (y : x=n) (u : n.natAbs=1) : x^2=1 := by
  rcases (by omega : n=1 ∨ n= -1) with rfl|rfl <;> norm_num [y]

private theorem singleton_rods {xs : List R} {ys : List FiniteAxis} {a : FiniteAxis}
    (lens : xs.map SameSide.Rod.length = ys.map FiniteAxis.length)
    (vectors : xs.map direction = (ys.map FiniteAxis.generator).map PrimitiveAxis.vector)
    (one : ys=[a]) :
    ∃ b, xs=[b] ∧ b.length=a.length ∧ direction b=a.generator.vector := by
  have size := congrArg List.length lens
  obtain ⟨b,eq⟩ := List.length_eq_one_iff.mp (by simpa [one] using size : xs.length=1)
  exact ⟨b,eq,by simpa [eq,one] using lens,by simpa [eq,one] using vectors⟩

private theorem extract (d : Data) (a : R) (side : RingAxisSide) (rev : Bool) (M : PositiveMass)
    (signed : Signed d) (balanced : d.Balanced) (left : d.leftAxes=[]) (right : d.rightAxes=[a])
    (zero : a.inv 2 1=0) (unit : (a.inv 2 2)^2=1) :
    ∃ p : PomeranskySenkovParameter, p.physicalData M =
      markedData side rev M a.length d.h d.j1 d.j2 := by
  obtain ⟨moduli,positive,balance⟩ := FourRod.native_equations d signed balanced a left right zero unit
  have hasAxis : a ∈ d.axes := by simp [Data.axes,left,right]
  obtain ⟨p,fit⟩ := fourRod_chart_inverse (FourRod.parameters d a) moduli signed.horizon
    (signed.axes a hasAxis).positive positive balance side rev
  exact ⟨p,physical_of_chart _ side rev p fit M⟩

/-- Both ordered physical interval lists and signed momenta agree with one
balanced ring member at the measured mass, for either Weyl order. -/
theorem published_four_rod_physical_data {Q S : Type*} [TopologicalSpace Q] [TopologicalSpace S]
    {project : S → Q} {gram : Q → GeneralTransfer.M}
    (inputs : PublishedGeometricInputs project gram)
    (M : PositiveMass) (J : ℝ × ℝ)
    (mom : NormalizedMomenta M inputs.matrixForm.data J) (ring : inputs.orbitRods.rods.FourRodRing) :
    ∃ p : PomeranskySenkovParameter,
      inputs.orbitRods.rods.physicalData (physicalScale M) J = p.physicalData M := by
  let m := inputs.matrixForm
  obtain ⟨signed,bal,_⟩ := published_admissible inputs
  have j₁ : m.data.j1/momentumScale M=J.1 :=
    (div_eq_iff (momentumScale_pos M).ne').mpr (mom.1.trans (mul_comm _ _))
  have j₂ : m.data.j2/momentumScale M=J.2 :=
    (div_eq_iff (momentumScale_pos M).ne').mpr (mom.2.trans (mul_comm _ _))
  rcases ring with ⟨a,left,right,zero,unit⟩|⟨a,left,right,unit,zero⟩
  · obtain ⟨b,one,len,vec⟩ := singleton_rods m.rightLengths m.rightVectors right
    have empty : m.data.leftAxes=[] := by simpa [left] using m.leftLengths
    have x : b.inv 2 1=0 := by simpa [direction,PrimitiveAxis.vector,zero] using congrFun vec 0
    have y : b.inv 2 2=(a.generator.second:ℝ) := congrFun vec 1
    obtain ⟨flip,sign⟩ := right_marking a.generator zero unit
    obtain ⟨p,fit⟩ := extract m.data b .right flip M signed bal empty one x (unit_square y unit)
    exact ⟨p, by rw [fit];simp [-RingAxisSide.generator,RodDiagram.physicalData,markedData,sign,left,right,len,m.horizonLength,j₁,j₂]⟩
  · obtain ⟨b,one,len,vec⟩ := singleton_rods m.leftLengths m.leftVectors left
    have empty : m.data.rightAxes=[] := by simpa [right] using m.rightLengths
    have x : (Reversal.axis b).inv 2 1=0 := by
      have eq := congrFun ((Reversal.axis_direction b).trans (congrArg Reversal.swapVector vec)) 0
      change (Reversal.axis b).inv 2 1=(a.generator.second:ℝ) at eq
      simpa [zero] using eq
    have y : (Reversal.axis b).inv 2 2=(a.generator.first:ℝ) :=
      congrFun ((Reversal.axis_direction b).trans (congrArg Reversal.swapVector vec)) 1
    obtain ⟨flip,sign⟩ := left_marking a.generator unit zero
    obtain ⟨p,fit⟩ := extract (Reversal.mirror m.data) (Reversal.axis b) .left flip M
      (Reversal.signed _ signed) (Reversal.balanced _ signed bal)
      (by simp [Reversal.mirror,empty]) (by simp [Reversal.mirror,one]) x (unit_square y unit)
    change p.physicalData M=markedData .left flip M b.length (Reversal.mirror m.data).h m.data.j2 m.data.j1 at fit
    exact ⟨p, by rw [fit,Reversal.mirror_h];simp [-RingAxisSide.generator,RodDiagram.physicalData,markedData,sign,left,right,len,m.horizonLength,j₁,j₂]⟩

#print axioms published_four_rod_physical_data
end
end VacuumBlackHoles.PublishedGeometry

namespace VacuumBlackHoles
open PublishedGeometry
noncomputable section

/-- The classification for exteriors with the published geometric inputs and
comparison metrics in the common uniqueness class. The four-rod parameter
extraction follows from the measured datum itself. -/
theorem published_single_horizon_exterior_of_member_data
    {Q S E : Type*} [TopologicalSpace Q] [TopologicalSpace S]
    {project : S → Q} {gram : Q → GeneralTransfer.M}
    (inputs : PublishedGeometricInputs project gram)
    {docIsometry : Setoid E} {physical : E → PhysicalExteriorData}
    {mp : {l : ℝ // 0 < l} → ℝ × ℝ → E}
    {ps : PositiveMass → PomeranskySenkovParameter → E}
    (uniqueness : PublishedExteriorUniqueness docIsometry physical mp)
    (memberData : ∀ M p, physical (ps M p)=p.physicalData M)
    (x : E) (M : PositiveMass)
    (identified : physical x=inputs.orbitRods.rods.physicalData (physicalScale M) (physical x).angular)
    (normalized : NormalizedMomenta M inputs.matrixForm.data (physical x).angular) :
    docIsometry.r x (mp (physicalHorizonLength inputs.orbitRods.rods M) (physical x).angular) ∨
      ∃ p : PomeranskySenkovParameter, physical x=p.physicalData M ∧ docIsometry.r x (ps M p) :=
  published_single_horizon_exterior_classification inputs uniqueness
    ⟨memberData,published_four_rod_physical_data inputs⟩ x M identified normalized

#print axioms published_single_horizon_exterior_of_member_data
end
end VacuumBlackHoles
