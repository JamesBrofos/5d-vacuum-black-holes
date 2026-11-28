import VacuumBlackHoles.SphereClassification
import VacuumBlackHoles.RingEitherMomentumClassification

/-! Physical data of the marked, balanced, singly spinning Emparan–Reall
family, in the variables of Lucietti–Tomlinson arXiv:2008.12761v2, §5.6.1. -/
namespace VacuumBlackHoles.PublishedGeometry
noncomputable section
open GeneralTransfer

abbrev PositiveMass := {M : ℝ // 0<M}

def physicalScale (M : PositiveMass) : ℝ := 8*M.val/(3*Real.pi)
def momentumScale (M : PositiveMass) : ℝ := Real.sqrt (27*Real.pi/32)/(M.val*Real.sqrt M.val)

theorem physicalScale_pos (M : PositiveMass) : 0<physicalScale M := by
  have hm := M.property
  unfold physicalScale
  positivity

theorem momentumScale_pos (M : PositiveMass) : 0<momentumScale M := by
  have hm := M.property
  unfold momentumScale
  positivity

/-- LT §5, (218), (220). The second argument is the native datum of the
same exterior whose two signed physical angular momenta form the third. -/
def NormalizedMomenta (M : PositiveMass) (d : Data) (J : ℝ × ℝ) : Prop :=
  d.j1=momentumScale M*J.1 ∧ d.j2=momentumScale M*J.2

theorem NormalizedMomenta.zeros {M : PositiveMass} {d : Data} {J : ℝ × ℝ}
    (h : NormalizedMomenta M d J) : (d.j1=0 ↔ J.1=0) ∧ (d.j2=0 ↔ J.2=0) := by
  simp [h.1,h.2,(momentumScale_pos M).ne']

inductive RingAxisSide | left | right

/-- Mark the finite shrinking circle in the common asymptotic angular basis. -/
@[simp] def RingAxisSide.generator (side : RingAxisSide) (reversed : Bool) : PrimitiveAxis :=
  match side,reversed with
  | .right,false => leftExterior
  | .right,true => ⟨0,-1,by decide⟩
  | .left,false => rightExterior
  | .left,true => ⟨-1,0,by decide⟩

/-- The sign of ω includes both spin orientations. The sign of the finite
primitive generator is an independent choice of marked representative.
The side records whether the finite axis is to the left or right. -/
structure EmparanReallParameter where
  ω : ℝ
  lower : 0<ω^2
  upper : ω^2<1
  side : RingAxisSide
  reversedGenerator : Bool

namespace EmparanReallParameter
def horizonLength (p : EmparanReallParameter) := (1-p.ω^2)/(2-p.ω^2)
def axisLength (p : EmparanReallParameter) := (1-p.ω^2)^2/(p.ω^2*(2-p.ω^2))
def spin (p : EmparanReallParameter) : ℝ := 1/(p.ω*(2-p.ω^2))
def angular (p : EmparanReallParameter) (M : PositiveMass) : ℝ × ℝ :=
  match p.side with
  | .right => (p.spin/momentumScale M,0)
  | .left => (0,p.spin/momentumScale M)

def generator (p : EmparanReallParameter) : PrimitiveAxis :=
  p.side.generator p.reversedGenerator

/-- LT §5.6.1 (256)–(259) with the two possible orderings and generator
orientations in the common asymptotic basis. -/
def physicalData (p : EmparanReallParameter) (M : PositiveMass) : PhysicalExteriorData :=
  let axis := (p.generator,physicalScale M*p.axisLength/2)
  let horizon := physicalScale M*p.horizonLength/2
  match p.side with
  | .right => ⟨[],horizon,[axis],p.angular M⟩
  | .left => ⟨[axis],horizon,[],p.angular M⟩

theorem angular_eq (p : EmparanReallParameter) (M : PositiveMass) :
    (p.physicalData M).angular=p.angular M := by cases e : p.side <;> simp [physicalData,e]

theorem spin_ne (p : EmparanReallParameter) : p.spin≠0 := by
  have pos := p.lower
  have small := p.upper
  have ne : p.ω≠0 := by intro eq;simp [eq] at pos
  exact div_ne_zero one_ne_zero (mul_ne_zero ne (by linarith))

theorem angular_ne (p : EmparanReallParameter) (M : PositiveMass) : p.angular M≠(0,0) := by
  have ne := div_ne_zero p.spin_ne (momentumScale_pos M).ne'
  cases e : p.side <;> simp [angular,e,ne]

end EmparanReallParameter

/-- The function 'emparanReall' denotes the actual regular subextremal
singly spinning Emparan–Reall exteriors with their asymptotic markings.
The first field supplies their physical invariants. The second concerns
only a four-rod regular solution with a vanishing spin component. It
identifies its data with the family formulas, without asserting isometry. -/
structure PublishedSingleSpinRingFamily {Q S E : Type*} [TopologicalSpace Q] [TopologicalSpace S]
    {project : S → Q} {gram : Q → GeneralTransfer.M} (inputs : PublishedGeometricInputs project gram)
    (physical : E → PhysicalExteriorData) (emparanReall : PositiveMass → EmparanReallParameter → E) : Prop where
  /-- LT arXiv:2008.12761v2, §5.6.1 (253)–(259), with §5 (218),(220). -/
  memberData : ∀ M p,physical (emparanReall M p)=p.physicalData M
  /-- LT §5.6.1 (250)–(259); §5.6.2 (265)–(270) excludes a zero spin
  on the open doubly spinning branch. Both Weyl orders and all allowed
  signed primitive representatives appear among the parameters. -/
  fourRodData : ∀ (M : PositiveMass) (J : ℝ × ℝ),
    NormalizedMomenta M inputs.matrixForm.data J →
    inputs.orbitRods.rods.FourRodRing → (J.1=0 ∨ J.2=0) →
    ∃ p : EmparanReallParameter,inputs.orbitRods.rods.physicalData (physicalScale M) J=p.physicalData M

end
end VacuumBlackHoles.PublishedGeometry
