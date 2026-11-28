import VacuumBlackHoles.RingOneSpinExteriorClassification
import VacuumBlackHoles.TwoSpinRingWitness

/-! Physical data of the balanced four-rod comparison family in
Lucietti–Tomlinson (266)–(276), with both angular signs and both Weyl
orders. The singly spinning boundary uses (253)–(259). -/
namespace VacuumBlackHoles.PublishedGeometry
noncomputable section
open GeneralTransfer

/-- The signed first angular velocity, marking and side are inherited from
the single-spin parameter. In the interior, equation (268) fixes the square
of the independent signed second velocity. -/
structure DoublySpinningRingParameter extends EmparanReallParameter where
  t : ℝ
  ω₂ : ℝ
  inner : 1-ω^2 < t-1
  outer : t < (1-ω^2)+1/(1-ω^2)
  secondNonzero : ω₂ ≠ 0
  secondSquare : ω₂^2 =
    t^2*(ω^4-(t-2)*(1-ω^2))/(ω^2*(t-1+ω^2)*(t-2+2*ω^2))

namespace DoublySpinningRingParameter

def axisLength (p : DoublySpinningRingParameter) := (1-p.ω^2)/(p.ω^2*(p.t+p.ω^2))
def horizonLength (p : DoublySpinningRingParameter) := p.axisLength*(p.t-2+p.ω^2)
def spin₁ (p : DoublySpinningRingParameter) :=
  (1+(p.t-1+2*p.ω^2)*(p.t-1+p.ω^2))/(p.ω*(p.t+p.ω^2)^2)
def spin₂ (p : DoublySpinningRingParameter) :=
  p.ω₂*(p.t-1+p.ω^2)*(p.t-2+2*p.ω^2)/(p.t*(p.t+p.ω^2)^2)

def angular (p : DoublySpinningRingParameter) (M : PositiveMass) : ℝ × ℝ :=
  match p.side with
  | .right => (p.spin₁/momentumScale M,p.spin₂/momentumScale M)
  | .left => (p.spin₂/momentumScale M,p.spin₁/momentumScale M)

def physicalData (p : DoublySpinningRingParameter) (M : PositiveMass) : PhysicalExteriorData :=
  let axis := (p.toEmparanReallParameter.generator,physicalScale M*p.axisLength/2)
  let horizon := physicalScale M*p.horizonLength/2
  match p.side with
  | .right => ⟨[],horizon,[axis],p.angular M⟩
  | .left => ⟨[axis],horizon,[],p.angular M⟩

/-- The open bounds (270) give both positive interval lengths in (266) and (269). -/
theorem lengths_pos (p : DoublySpinningRingParameter) : 0<p.axisLength ∧ 0<p.horizonLength := by
  have inner := p.inner
  have den : 0 < p.t+p.ω^2 := by linarith only [inner]
  have axis : 0 < p.axisLength :=
    div_pos (sub_pos.mpr p.upper) (mul_pos p.lower den)
  exact ⟨axis, mul_pos axis (by linarith only [inner])⟩

theorem spin₁_ne (p : DoublySpinningRingParameter) : p.spin₁≠0 := by
  have inner := p.inner
  have o := p.lower
  have t₁ : 0 < p.t-1+p.ω^2 := by linarith only [inner]
  have t₂ : 0 < p.t-1+2*p.ω^2 := by linarith only [t₁,o]
  have den : 0 < p.t+p.ω^2 := by linarith only [t₁]
  have omegaNe : p.ω≠0 := by intro eq;rw [eq] at o;norm_num at o
  exact div_ne_zero (by linarith only [mul_pos t₂ t₁]) (mul_ne_zero omegaNe (pow_ne_zero _ den.ne'))

theorem angular_ne (p : DoublySpinningRingParameter) (M : PositiveMass) : p.angular M≠(0,0) := by
  have nz := div_ne_zero p.spin₁_ne (momentumScale_pos M).ne'
  cases eq : p.side <;> simp [angular,eq,nz]

theorem control :
    ∃ p : DoublySpinningRingParameter,
      p.ω=TwoSpinRing.data.w1 ∧ p.ω₂=TwoSpinRing.data.w2 ∧
      p.spin₁=TwoSpinRing.data.j1 ∧ p.spin₂=TwoSpinRing.data.j2 ∧
      p.axisLength=TwoSpinRing.finiteAxis.length ∧ p.horizonLength=TwoSpinRing.data.h := by
  let p : DoublySpinningRingParameter :=
    { ω := 2/3, lower := by norm_num, upper := by norm_num, side := .right, reversedGenerator := false,
      t := 17/9, ω₂ := 17/12, inner := by norm_num, outer := by norm_num,
      secondNonzero := by norm_num, secondSquare := by norm_num }
  exact ⟨p,by norm_num [p,spin₁,spin₂,axisLength,horizonLength,TwoSpinRing.data,
    TwoSpinRing.finiteAxis,GeneralTransfer.Data.h,GeneralTransfer.Data.charges,SameSide.Data.h]⟩

end DoublySpinningRingParameter

/-- The nondegenerate balanced ring chart, including the Emparan–Reall
single-spin boundary and the open Pomeransky–Sen'kov two-spin branch. -/
inductive PomeranskySenkovParameter
  | single (member : EmparanReallParameter)
  | double (member : DoublySpinningRingParameter)

namespace PomeranskySenkovParameter

def physicalData (p : PomeranskySenkovParameter) (M : PositiveMass) : PhysicalExteriorData :=
  match p with
  | .single a => a.physicalData M
  | .double a => a.physicalData M

theorem angular_ne (p : PomeranskySenkovParameter) (M : PositiveMass) :
    (p.physicalData M).angular ≠ (0,0) := by
  cases p with
  | single a => exact (a.angular_eq M) ▸ a.angular_ne M
  | double a =>
    change (a.physicalData M).angular ≠ (0,0)
    cases eq : a.side <;> simpa only [DoublySpinningRingParameter.physicalData,eq] using a.angular_ne M

/-- The four-rod single-spin control is a member at every positive mass. -/
theorem single_control (M : PositiveMass) :
    ∃ p : EmparanReallParameter,
      let J : ℝ × ℝ := ((8/7)/momentumScale M,0)
      NormalizedMomenta M PublishedExamples.balancedRingInputs.matrixForm.data J ∧
      PublishedRingExample.rods.physicalData (physicalScale M) J=(single p).physicalData M := by
  exact ⟨⟨1/2,by norm_num,by norm_num,.right,false⟩, published_ring_comparison_control M⟩

end PomeranskySenkovParameter

/-- The family gives actual comparison exteriors in the same domain and
marking as the exterior-uniqueness input. LT §5.6 identifies the physical
invariants of the four-rod topology in these parameters. -/
structure PublishedPomeranskySenkovFamily {Q S E : Type*} [TopologicalSpace Q] [TopologicalSpace S]
    {project : S → Q} {gram : Q → M} (inputs : PublishedGeometricInputs project gram)
    (physical : E → PhysicalExteriorData) (ps : PositiveMass → PomeranskySenkovParameter → E) : Prop where
  memberData : ∀ M p, physical (ps M p)=p.physicalData M
  fourRodData : ∀ (M : PositiveMass) (J : ℝ × ℝ),
    NormalizedMomenta M inputs.matrixForm.data J → inputs.orbitRods.rods.FourRodRing →
    ∃ p : PomeranskySenkovParameter, inputs.orbitRods.rods.physicalData (physicalScale M) J=p.physicalData M

#print axioms DoublySpinningRingParameter.lengths_pos
#print axioms PomeranskySenkovParameter.single_control
#print axioms DoublySpinningRingParameter.control
#print axioms PomeranskySenkovParameter.angular_ne
end
end VacuumBlackHoles.PublishedGeometry
