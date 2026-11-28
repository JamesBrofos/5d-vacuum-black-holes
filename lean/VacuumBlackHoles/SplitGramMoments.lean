import VacuumBlackHoles.SplitGramMatrices
import VacuumBlackHoles.SplitUpperPoles

/-! The two signed moment formulas used at the left split corner. -/
namespace VacuumBlackHoles.Split
noncomputable section
open Matrix
open scoped Matrix

def moment (p : Data) (F : ℝ → ℝ) :=
  F 0/p.other .LD+F p.d/p.other .DH+F p.Y/p.other .HE+F p.Z/p.other .ER

theorem quartic (p : Data) (h : Signed p) (A B C D E : ℝ) :
    moment p (fun y => A*y^4+B*y^3+C*y^2+D*y+E)=A*(p.d+p.Y+p.Z)+B := by
  unfold moment
  field_simp [other_ne p h.d h.horizon h.e]
  simp only [Data.other]
  ring

theorem cubic (p : Data) (h : Signed p) (A B C D : ℝ) :
    moment p (fun y => A*y^3+B*y^2+C*y+D)=A := by
  simpa using quartic p h 0 A B C D

theorem expansions (p : Data) : ∃ A B F T U : Mat,
    (∀ y,p.full y=y^3 • (1:Mat)+y^2 • A+y • B+F) ∧
    (∀ y,p.lastTwo y=y^2 • (1:Mat)+y • T+U) ∧
    A 0 0=1-(p.d+p.Y+p.Z) ∧ A 0 2=p.beta := by
  let D := p.jump .D-p.d • (1:Mat)
  let H := p.jump .H-p.Y • (1:Mat)
  let E := p.jump .E-p.Z • (1:Mat)
  have fD (y : ℝ) : p.finite .D y=y • (1:Mat)+D := by
    change (y-p.d) • (1:Mat)+p.jump .D=_
    unfold D;module
  have fH (y : ℝ) : p.finite .H y=y • (1:Mat)+H := by
    change (y-p.Y) • (1:Mat)+p.jump .H=_
    unfold H;module
  have fE (y : ℝ) : p.finite .E y=y • (1:Mat)+E := by
    change (y-p.Z) • (1:Mat)+p.jump .E=_
    unfold E;module
  refine ⟨D+H+E,D*(H+E)+H*E,D*(H*E),H+E,H*E,?_,?_,?_,?_⟩
  · intro y
    simp only [Data.full,Data.lastTwo,fD,fH,fE,mul_add,add_mul,Matrix.smul_mul,Matrix.mul_smul,
      one_mul,mul_one]
    module
  · intro y
    simp only [Data.lastTwo,fH,fE,mul_add,add_mul,Matrix.smul_mul,Matrix.mul_smul,one_mul,mul_one]
    module
  · change (p.jump .D 0 0-p.d*1)+(p.jump .H 0 0-p.Y*1)+(p.jump .E 0 0-p.Z*1)=_
    simp [Data.jump];ring
  · change (p.jump .D 0 2-p.d*0)+(p.jump .H 0 2-p.Y*0)+(p.jump .E 0 2-p.Z*0)=_
    simp [Data.jump,Data.beta];ring

def Data.gramPole (p : Data) (i : Corner) := (p.other i)⁻¹ • p.gram (p.atY i)
def Data.sumGram (p : Data) := p.gramPole .LD+p.gramPole .DH+p.gramPole .HE+p.gramPole .ER

def atInfinity (p : Data) : Mat :=
  !![1-p.beta^2,p.beta,p.a*p.beta; p.beta,-1,-p.a; p.a*p.beta,-p.a,1-p.a^2]

private theorem cell (p : Data) (i j : Fin 3) :
    p.sumGram i j=moment p (fun y => p.gram y i j) := by
  simp [Data.sumGram,Data.gramPole,moment,Data.atY,div_eq_mul_inv,mul_comm]

theorem sumGram_eq (p : Data) (h : Signed p) : p.sumGram=atInfinity p := by
  obtain ⟨A,B,F,T,U,full,twos,ay,az⟩ := expansions p
  let v := p.onD T
  let t := p.onD U
  have v0 (y : ℝ) : p.onD (p.lastTwo y) 0=v 0*y+t 0 := by
    simp [twos,Data.onD,v,t];ring
  have v1 (y : ℝ) : p.onD (p.lastTwo y) 1=y^2+v 1*y+t 1 := by
    simp [twos,Data.onD,v,t];ring
  have v2 (y : ℝ) : p.onD (p.lastTwo y) 2=p.a*y^2+v 2*y+t 2 := by
    simp [twos,Data.onD,v,t];ring
  have m00 : p.sumGram 0 0=1-p.beta^2 := by
    rw [cell]
    convert quartic p h 1 (A 0 0-p.beta*A 0 2) (B 0 0-p.beta*B 0 2)
      (F 0 0-p.beta*F 0 2) 0 using 1
    · apply congrArg (moment p);funext y;simp [Data.gram,full];ring
    · rw [ay,az];ring
  have m01 : p.sumGram 0 1=p.beta := by
    rw [cell,←az]
    convert cubic p h (A 0 2) (B 0 2) (F 0 2) 0 using 1
    apply congrArg (moment p);funext y;simp [Data.gram,full];ring
  have m02 : p.sumGram 0 2=p.a*p.beta := by
    rw [cell]
    convert cubic p h (p.a*p.beta) (-v 0+p.beta*v 2) (-t 0+p.beta*t 2) 0 using 1
    apply congrArg (moment p);funext y;simp [Data.gram,v0,v2];ring
  have m11 : p.sumGram 1 1= -1 := by
    rw [cell]
    convert cubic p h (-1) (-(A 2 2)) (-(B 2 2)) (-(F 2 2)) using 1
    apply congrArg (moment p);funext y;simp [Data.gram,full];ring
  have m12 : p.sumGram 1 2= -p.a := by
    rw [cell]
    convert cubic p h (-p.a) (-v 2) (-t 2) 0 using 1
    apply congrArg (moment p);funext y;simp [Data.gram,v2];ring
  have m22 : p.sumGram 2 2=1-p.a^2 := by
    rw [cell]
    convert cubic p h (1-p.a^2)
      (v 1-p.Z+p.a*(p.rightX-p.leftX)-p.a*v 2)
      (p.rightT*v 0+t 1-p.Z*v 1+(p.rightX-p.leftX)*v 2-p.a*t 2)
      (p.rightT*t 0-p.Z*t 1+(p.rightX-p.leftX)*t 2) using 1
    apply congrArg (moment p);funext y;simp [Data.gram,Data.dDiagonal,v0,v1,v2];ring
  ext i j;fin_cases i <;> fin_cases j <;>
    first | exact m00 | exact m01 | exact m02 | exact m11 | exact m12 | exact m22

theorem gram_first (p : Data) (h : Signed p) :
    p.gramPole .LD=diagonal ![0,2*p.r .L .LD,2*p.r .D .LD] := by
  rw [Data.gramPole,Data.atY,gram_zero p h.symmetry]
  ext i j;fin_cases i <;> fin_cases j <;> simp [diagonal,Data.r,Data.pole,Data.atY] <;> ring

theorem gram_upper (p : Data) (h : Signed p) (i : Corner) (hi : i≠.LD) :
    p.gramPole i=(2*p.r i.lo i) • square (p.rows (p.atY i) *ᵥ p.leftVector i) := by
  have n := distinct p h.d h.horizon h.e hi
  have nz : p.atY i≠0 := by simpa [Data.atY] using n
  rw [Data.gramPole,gram_congruence p h.symmetry _ nz,←Matrix.smul_mul,←Matrix.mul_smul]
  change _*(p.pole .L i)*_=_
  rw [left_square p h i,Matrix.mul_smul,Matrix.smul_mul,FiveRod.OuterGram.square_congruence]

#print axioms sumGram_eq
end
end VacuumBlackHoles.Split
