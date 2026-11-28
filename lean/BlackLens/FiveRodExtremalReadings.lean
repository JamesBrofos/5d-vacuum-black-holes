import BlackLens.FiveRodExtremalSymmetry
import BlackLens.FiveRodJointBalance

namespace BlackLens.FiveRod.Extremal
noncomputable section
open Matrix
open scoped Matrix
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option linter.unusedVariables false

/-- Independent horizon length, both finite axis lengths, first spin, second
velocity and the four finite jumps of the singly spinning matrix chart. -/
structure Physical where
  h : ℝ
  d : ℝ
  e : ℝ
  j : ℝ
  v : ℝ
  f : ℝ
  x : ℝ
  g : ℝ
  t : ℝ

def Physical.data (q : Physical) : Data :=
  ⟨⟨q.d,q.f,q.x,q.j,0,(1-q.h)/q.j,q.v⟩,q.e,q.g,q.t⟩

theorem phys_h (q : Physical) (hj : q.j≠0) : q.data.h=q.h := by
  simp [Physical.data,Data.h,lamH,hj]

def physicalOther (q : Physical) : Corner→ℝ
  | .LH => -q.h*(q.h+q.d)*(q.h+q.d+q.e)
  | .HD => q.h*q.d*(q.d+q.e)
  | .DE => -(q.h+q.d)*q.d*q.e
  | .ER => (q.h+q.d+q.e)*(q.d+q.e)*q.e

theorem other_physical (q : Physical) (hj : q.j≠0) (k : Corner) :
    other q.data k (endpoint q.data k)=physicalOther q k := by
  cases k <;> simp [other,endpoint,phys_h q hj,physicalOther] <;>
    dsimp [Physical.data] <;> ring

inductive Observable where
  | leftTime | horizon01 | horizon02 | inner02 | leftDifference | innerDifference | innerBalance | outerBalance | leftPlus | horizonMinus | horizonPlus | innerMinus | innerPlus | outerMinus | outerPlus | rightMinus | leftPivot | horizonPivot | innerPivot | outerPivot deriving DecidableEq

def Observable.original (o : Observable) (p : Data) : ℝ :=
  match o with
  | .leftTime => skew 1 p .LH 0 2
  | .horizon01 => skew 1 p .HD 0 1
  | .horizon02 => skew 1 p .HD 0 2
  | .inner02 => skew 1 p .DE 0 2
  | .leftDifference => skew 1 p .LH 0 2-skew 1 p .LH 1 2
  | .innerDifference => skew 1 p .DE 0 2-skew 1 p .DE 1 2
  | .innerBalance => innerGap 1 p
  | .outerBalance => outerGap 1 p
  | .leftPlus => residue 1 p .L .LH
  | .horizonMinus => residue 1 p .H .LH
  | .horizonPlus => residue 1 p .H .HD
  | .innerMinus => residue 1 p .D .HD
  | .innerPlus => residue 1 p .D .DE
  | .outerMinus => residue 1 p .E .DE
  | .outerPlus => residue 1 p .E .ER
  | .rightMinus => residue 1 p .R .ER
  | .leftPivot => polePivot 1 p .LH 2/other p .LH (endpoint p .LH)
  | .horizonPivot => polePivot 1 p .HD 0/other p .HD (endpoint p .HD)
  | .innerPivot => polePivot 1 p .DE 2/other p .DE (endpoint p .DE)
  | .outerPivot => polePivot 1 p .ER 2/other p .ER (endpoint p .ER)

def Observable.num (o : Observable) (q : Physical) : ℝ :=
  match o with
  | .leftTime => ((q.d*((q.f*(q.t + q.x)) + (q.g*q.t) + (q.g*q.x) + (q.v*(((-1)*q.t) + ((-1)*q.x))))) + (q.h*((q.d*(q.v + ((-1)*q.f) + ((-1)*q.g))) + (q.f*q.x) + (q.g*q.x) + (q.h*(q.v + ((-1)*q.f) + ((-1)*q.g))) + ((-1)*q.v*q.x))) + (q.f*q.t*q.x) + (q.g*q.t*q.x) + ((-1)*q.t*q.v*q.x))
  | .horizon01 => ((q.d*((q.d*((-1) + ((-1)*q.t) + ((-2)*q.x) + (q.d*((-1) + (q.j*q.v))) + (q.e*((-2) + (2*q.j*q.v))) + (q.j*(q.j + ((-1)*q.f) + ((-1)*q.g) + (q.v*(q.t + (2*q.x))))))) + (q.e*((-1) + ((-2)*q.x) + (q.e*((-1) + (q.j*q.v))) + (q.j*(q.j + ((-1)*q.f) + (2*q.v*q.x))))) + (q.j*((q.f*(((-1)*q.t) + ((-1)*q.x))) + ((-1)*q.g*q.x) + (q.v*q.x*(q.x + (2*q.t))))) + (q.x*(((-1)*q.x) + ((-2)*q.t))))) + (q.h*((q.d*((q.d*(1 + q.d + q.t + (2*q.e) + (2*q.x))) + (q.e*(1 + q.e + (2*q.x))) + (q.x*(q.x + (2*q.t))))) + (q.t*(q.x^2)) + (q.x*(q.e^2)))) + (q.j*((q.t*q.v*(q.x^2)) + ((-1)*q.f*q.t*q.x))) + ((q.e^2)*(((-1)*q.x) + (q.j*(((-1)*q.f) + (q.v*q.x))))) + ((-1)*q.t*(q.x^2)))
  | .horizon02 => ((q.d*(((-1)*q.t) + ((-1)*q.x) + (q.j*(((-1)*q.f) + ((-1)*q.g) + (q.v*(q.t + q.x)))))) + (q.h*((q.d*(q.t + q.x)) + (q.t*q.x))) + (q.j*(((-1)*q.f*q.t) + (q.t*q.v*q.x))) + ((-1)*q.t*q.x))
  | .inner02 => ((q.d*((q.j*((q.f*(q.t + ((-1)*q.t*q.x))) + ((-1)*q.g*q.t*q.x))) + (q.t*q.x) + ((-1)*q.d*q.g*q.j*q.t))) + (q.h*((q.d*((q.j*((q.f*q.t) + ((-1)*q.t*q.v))) + ((-1)*q.t*q.x))) + (q.j*((q.f*q.t) + ((-1)*q.t*q.v*q.x))) + (q.t*q.x) + ((-1)*q.h*q.t*q.x))))
  | .leftDifference => ((q.d*((q.t^2) + (q.d*(((-1)*q.d) + ((-1)*q.t) + ((-2)*q.e) + ((-2)*q.x))) + (q.e*(((-1)*q.e) + ((-2)*q.x))) + (q.f*(q.t + q.x)) + (q.g*q.t) + (q.g*q.x) + (q.v*(((-1)*q.t) + ((-1)*q.x))) + (q.j*q.v*(q.t + q.x)))) + (q.h*((q.d*(q.v + ((-1)*q.d) + ((-1)*q.f) + ((-1)*q.g) + ((-1)*q.t) + ((-3)*q.x) + ((-2)*q.e) + ((-1)*q.j*q.v))) + (q.f*q.x) + (q.h*(q.v + ((-1)*q.f) + ((-1)*q.g) + ((-1)*q.t) + ((-1)*q.x) + ((-1)*q.j*q.v))) + (q.x*(q.g + q.t)) + ((-1)*q.v*q.x) + ((-2)*q.e*q.x) + (q.j*q.v*q.x))) + (q.x*((q.t^2) + (q.g*q.t))) + ((-1)*q.x*(q.e^2)) + (q.f*q.t*q.x) + ((-1)*q.t*q.v*q.x) + (q.j*q.t*q.v*q.x))
  | .innerDifference => ((q.d*((q.d*((q.j*(q.e^2)) + (q.j*(((-1)*(q.t^2)) + ((-1)*q.g*q.t) + (2*q.t*q.x))) + (q.d*q.j*q.t))) + (q.j*((q.f*(q.t + ((-1)*q.t*q.x))) + (q.x*((q.t*((-1) + ((-1)*q.t))) + ((-1)*q.g*q.t))) + ((-1)*q.f*q.j*q.t))) + (q.t*q.x) + (q.j*q.x*(q.e^2)))) + (q.h*((q.d*((q.j*((q.f*q.t) + ((-1)*q.t*q.v) + (2*q.t*q.x) + (q.j*q.t*q.v))) + ((-1)*q.t*q.x))) + (q.h*(((-1)*q.t*q.x) + (q.j*q.t*q.x))) + (q.j*((q.f*q.t) + (q.j*(((-1)*q.f*q.t) + (q.t*q.v*q.x))) + ((-1)*q.t*q.x) + ((-1)*q.t*q.v*q.x))) + (q.t*q.x))))
  | .innerBalance => ((q.e^2) + ((-1)*(q.t^2)) + (q.d*((q.e^2) + ((-1)*(q.t^2)) + (q.d*(1 + q.d + q.t + (2*q.x))) + (q.j*(((-1)*q.f) + ((-1)*q.g))) + (q.x*(1 + ((-1)*q.t))))) + (q.h*((q.d*((2*q.t) + (2*q.x) + (q.j*q.v))) + (q.h*(q.t + q.x)) + (q.j*q.v*(q.t + q.x)))) + (q.j*((q.f*(((-1)*q.t) + ((-1)*q.x))) + ((-1)*q.g*q.t) + ((-1)*q.g*q.x))) + ((-1)*q.t*q.x))
  | .outerBalance => ((q.d*((2*q.t) + (q.d*((-1) + ((-1)*q.d) + ((-1)*q.e) + ((-2)*q.x) + (2*q.t))) + (q.e*((-1) + ((-4)*q.x) + (2*q.t))) + (q.j*(q.f + q.g)) + (q.x*((-1) + (2*q.t))))) + (q.e*((q.e*((-1) + ((-2)*q.x))) + (q.x*((-1) + (2*q.t))))) + (q.h*((q.d*(((-2)*q.x) + (2*q.e) + ((-1)*q.j*q.v))) + (q.e*(((-2)*q.x) + (2*q.e))) + (q.h*(q.e + ((-1)*q.x))) + ((-1)*q.j*q.v*q.x))) + (q.j*((q.f*q.x) + (q.g*q.x))) + (2*q.t*q.x))
  | .leftPlus => ((q.d*(q.t + q.x)) + (q.h*(q.x + ((-1)*q.d) + ((-1)*q.h))) + (q.t*q.x))
  | .horizonMinus => ((q.d*(((-1)*(q.t^2)) + (q.d*(1 + q.t + (2*q.x) + (q.d*(1 + ((-1)*q.j*q.v))) + (q.e*(2 + ((-2)*q.j*q.v))) + (q.j*(q.f + q.g + ((-1)*q.j) + (q.v*(((-1)*q.t) + ((-2)*q.x))))))) + (q.e*(1 + (2*q.x) + (q.e*(1 + ((-1)*q.j*q.v))) + (q.j*(q.f + ((-1)*q.j) + ((-2)*q.v*q.x))))) + (q.j*((q.f*(((-1)*q.t) + ((-1)*q.x))) + (q.j*(((-1)*(q.g^2)) + (q.f*(((-1)*q.f) + ((-2)*q.g))) + (q.v*((q.f*(q.t + q.x)) + (q.g*q.t) + (q.g*q.x))))) + (q.v*(q.t^2)) + ((-1)*q.g*q.x) + ((-2)*q.g*q.t))))) + (q.h*(((-1)*(q.t^2)) + (q.d*(2 + (3*q.x) + (q.d*(1 + ((-4)*q.x) + ((-2)*q.t) + (q.d*((-2) + (q.j*q.v))) + (q.e*((-4) + (2*q.j*q.v))) + (q.j*(((-1)*q.f) + ((-1)*q.g) + (q.v*((-1) + q.t + (2*q.x))))))) + (q.e*(2 + ((-4)*q.x) + (q.e*((-2) + (q.j*q.v))) + (q.j*(((-1)*q.f) + (q.v*((-2) + (2*q.x))))))) + (q.j*((q.f*(1 + q.t + q.x)) + (q.g*q.x) + (q.g*(1 + (2*q.t))) + (q.j*((-2) + ((q.v^2)*(((-1)*q.t) + ((-1)*q.x))))) + (q.v*(((-1)*(q.t^2)) + ((-2)*q.x))))) + (q.t*(1 + (2*q.t))))) + (q.e*(1 + (2*q.x) + (q.e*(1 + ((-2)*q.x) + (q.j*(((-1)*q.f) + (q.v*q.x))))) + (q.j*(q.f + ((-1)*q.j) + ((-2)*q.v*q.x))))) + (q.h*(1 + (2*(q.t^2)) + (q.d*((-1) + ((-6)*q.x) + (q.d*((-5) + q.d + q.t + (2*q.e) + (2*q.x) + (q.j*q.v))) + (q.e*((-7) + q.e + (2*q.x) + (2*q.j*q.v))) + (q.j*(((-1)*q.f) + ((-1)*q.g) + (q.j*(q.v^2)) + (2*q.v*q.x))) + (q.t*((-2) + ((-1)*q.t))))) + (q.e*(((-4)*q.x) + (q.e*((-2) + q.x)) + (q.j*(((-1)*q.f) + (2*q.v*q.x))))) + (q.h*((-1) + ((-1)*(q.t^2)) + (q.d*((-4) + q.t + (3*q.d) + (3*q.x) + (4*q.e))) + (q.e*((-3) + q.e + (2*q.x))) + (q.h*((-1) + q.h + q.x + (2*q.e) + (3*q.d))) + (q.x*((-2) + ((-1)*q.t))) + ((q.j^2)*(q.v^2)))) + (q.j*((q.f*(q.x + (2*q.t))) + (q.g*q.x) + (q.j*((-1) + ((-1)*q.x*(q.v^2)))) + (2*q.g*q.t) + ((-2)*q.t*q.v*q.x))) + (q.x*(1 + (q.t*(2 + ((-1)*q.t))))))) + (q.j*((q.f*((q.t*((-2) + q.t)) + (q.x*((-1) + q.t)))) + (q.j*(((-1)*(q.g^2)) + (q.f*(((-1)*q.f) + ((-2)*q.g))) + (q.v*((q.f*(q.t + q.x)) + (q.g*q.x) + ((-1)*q.t*q.v*q.x))))) + ((-2)*q.g*q.t) + (q.g*q.x*((-1) + q.t)) + (q.t*q.v*q.x*(2 + ((-1)*q.t))))) + (q.t*q.x*((-1) + (2*q.t))))) + (q.j*((q.f*(((-1)*(q.t^2)) + ((-1)*q.t*q.x))) + (q.j*((q.f*(((-1)*q.f*q.t) + ((-1)*q.g*q.t))) + (q.v*((q.f*q.t*q.x) + (q.g*q.t*q.x))))) + (q.v*q.x*(q.t^2)) + ((-1)*q.g*q.t*q.x))) + ((q.e^2)*(q.x + (q.j*(q.f + ((-1)*q.v*q.x))))) + ((-1)*q.x*(q.t^2)))
  | .horizonPlus => ((q.d*((q.t^2) + (q.d*((-1) + ((-1)*q.t) + ((-2)*q.x) + (q.d*((-1) + (q.j*q.v))) + (q.e*((-2) + (2*q.j*q.v))) + (q.j*(q.j + ((-1)*q.f) + ((-1)*q.g) + (q.v*(q.t + (2*q.x))))))) + (q.e*((-1) + ((-2)*q.x) + (q.e*((-1) + (q.j*q.v))) + (q.j*(q.j + ((-1)*q.f) + (2*q.v*q.x))))) + (q.j*((q.f*(q.t + q.x)) + (q.g*q.x) + (q.j*((q.g^2) + (q.f*(q.f + (2*q.g))) + (q.v*((q.f*(((-1)*q.t) + ((-1)*q.x))) + ((-1)*q.g*q.t) + ((-1)*q.g*q.x))))) + ((-1)*q.v*(q.t^2)) + (2*q.g*q.t))))) + (q.h*((q.d*(((-2)*(q.t^2)) + (q.d*(2 + (2*q.t) + (4*q.x) + (q.d*(2 + ((-1)*q.j*q.v))) + (q.e*(4 + ((-2)*q.j*q.v))) + (q.j*(q.f + q.g + (q.v*(((-1)*q.t) + ((-2)*q.x))))))) + (q.e*(2 + (4*q.x) + (q.e*(2 + ((-1)*q.j*q.v))) + (q.j*(q.f + ((-2)*q.v*q.x))))) + (q.j*((q.f*(((-1)*q.t) + ((-1)*q.x))) + (q.v*(((-2)*q.x) + (q.t*((-2) + q.t)))) + ((-1)*q.g*q.x) + ((-2)*q.g*q.t) + (q.j*q.v*(((-2)*q.f) + ((-2)*q.g) + (q.v*((2*q.t) + (2*q.x))))))))) + (q.h*((q.d*((q.t^2) + (q.d*((-1) + ((-1)*q.d) + ((-1)*q.t) + ((-2)*q.e) + ((-2)*q.x))) + (q.e*((-1) + ((-1)*q.e) + ((-2)*q.x))) + (q.j*q.v*((2*q.t) + (2*q.x))))) + (q.x*(q.t^2)) + ((-1)*q.x*(q.e^2)) + (2*q.j*q.t*q.v*q.x))) + (q.j*((q.f*(((-1)*(q.t^2)) + ((-1)*q.t*q.x))) + (q.j*q.v*(((-2)*q.f*q.t) + (2*q.t*q.v*q.x))) + ((-1)*q.g*q.t*q.x) + (q.t*q.v*q.x*((-2) + q.t)))) + ((q.e^2)*((2*q.x) + (q.j*(q.f + ((-1)*q.v*q.x))))) + ((-2)*q.x*(q.t^2)))) + (q.j*((q.f*((q.t^2) + (q.t*q.x))) + (q.j*((q.f*((q.f*q.t) + (q.g*q.t))) + (q.v*(((-1)*q.f*q.t*q.x) + ((-1)*q.g*q.t*q.x))))) + (q.g*q.t*q.x) + ((-1)*q.v*q.x*(q.t^2)))) + (q.x*(q.t^2)) + ((q.e^2)*(((-1)*q.x) + (q.j*(((-1)*q.f) + (q.v*q.x))))))
  | .innerMinus => ((q.e^2) + ((-1)*(q.t^2)) + (q.d*((2*q.d) + (2*q.e) + (q.j*(((-1)*q.f) + ((-1)*q.g))))) + (q.h*((q.h*(q.d + q.t)) + (q.d*q.j*q.v) + (q.j*q.t*q.v))) + (q.j*(((-1)*q.f*q.t) + ((-1)*q.g*q.t))))
  | .innerPlus => ((q.t^2) + ((-1)*(q.e^2)) + (q.d*(((-1)*(q.e^2)) + (q.t*((-1) + q.t)) + ((-2)*q.d*q.t))) + (q.h*(((-1)*q.h*q.t) + ((-2)*q.d*q.t) + ((-1)*q.j*q.t*q.v))) + (q.j*((q.f*q.t) + (q.g*q.t))))
  | .outerMinus => ((q.d*(q.t + (q.d*((-1) + q.t + ((-1)*q.d) + ((-2)*q.x))) + (q.j*(q.f + q.g)) + (q.x*((-1) + q.t)))) + (q.h*((q.d*(((-2)*q.x) + ((-1)*q.j*q.v))) + ((-1)*q.h*q.x) + ((-1)*q.j*q.v*q.x))) + (q.j*((q.f*q.x) + (q.g*q.x))) + (q.t*q.x))
  | .outerPlus => ((q.d*(((-1)*q.t) + (q.d*(1 + q.d + ((-1)*q.t) + (2*q.x))) + (q.e*(((-1)*q.t) + ((-2)*q.e) + (3*q.x))) + (q.j*(((-1)*q.f) + ((-1)*q.g))) + (q.x*(1 + ((-1)*q.t))))) + (q.e*((q.e*(q.x + ((-1)*q.e))) + ((-1)*q.t*q.x))) + (q.h*((q.d*(((-2)*q.e) + (2*q.x) + (q.j*q.v))) + (q.e*(((-2)*q.e) + (2*q.x))) + (q.h*(q.x + ((-1)*q.e))) + (q.j*q.v*q.x))) + (q.j*(((-1)*q.f*q.x) + ((-1)*q.g*q.x))) + ((-1)*q.t*q.x))
  | .rightMinus => ((q.d*(((-1)*q.t) + (q.d*(q.e + ((-1)*q.t))) + (q.e*(1 + q.x + ((-1)*q.t) + (2*q.e))) + ((-1)*q.t*q.x))) + (q.e*((q.e*(1 + q.e + q.x)) + (q.x*(1 + ((-1)*q.t))))) + ((-1)*q.t*q.x))
  | .leftPivot => ((q.d*(((-1)*q.t) + ((-1)*q.x))) + (q.h*(q.d + q.h + ((-1)*q.x))) + ((-1)*q.t*q.x))
  | .horizonPivot => (-1)
  | .innerPivot => ((q.d*q.t) + (q.t*q.x))
  | .outerPivot => ((q.d*(q.e + ((-1)*q.t))) + (q.e*(q.e + q.x)) + ((-1)*q.t*q.x))

def Observable.den (o : Observable) (q : Physical) : ℝ :=
  match o with
  | .leftTime => ((q.d + q.h)*(q.d + q.e + q.h))
  | .horizon01 => (q.d*q.j*(q.d + q.e))
  | .horizon02 => (q.d*q.j*(q.d + q.e))
  | .inner02 => (q.d*q.e*q.j*(q.d + q.h))
  | .leftDifference => ((q.d + q.h)*(q.d + q.e + q.h))
  | .innerDifference => (q.d*q.e*q.j*(q.d + q.h))
  | .innerBalance => (2*q.d*q.e*(q.d + q.h))
  | .outerBalance => (2*q.e*(q.d + q.e)*(q.d + q.e + q.h))
  | .leftPlus => (2*(q.d + q.h)*(q.d + q.e + q.h))
  | .horizonMinus => (2*q.h*(q.j^2)*(q.d + q.h)*(q.d + q.e + q.h))
  | .horizonPlus => (2*q.d*q.h*(q.j^2)*(q.d + q.e))
  | .innerMinus => (2*q.d*q.h*(q.d + q.e))
  | .innerPlus => (2*q.d*q.e*(q.d + q.h))
  | .outerMinus => (2*q.d*q.e*(q.d + q.h))
  | .outerPlus => (2*q.e*(q.d + q.e)*(q.d + q.e + q.h))
  | .rightMinus => (2*q.e*(q.d + q.e)*(q.d + q.e + q.h))
  | .leftPivot => ((q.d + q.h)*(q.d + q.e + q.h))
  | .horizonPivot => 1
  | .innerPivot => (q.e*(q.d + q.h))
  | .outerPivot => (q.e*(q.d + q.e + q.h))

end
end BlackLens.FiveRod.Extremal
