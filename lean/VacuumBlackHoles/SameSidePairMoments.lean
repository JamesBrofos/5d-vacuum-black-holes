import VacuumBlackHoles.SameSidePairGram
import VacuumBlackHoles.SameSidePairPoles

/-! All four residue moments of the terminal Gram matrix in the arbitrary
inner-frame five-rod family. -/
namespace VacuumBlackHoles.SameSide.Pair
noncomputable section
open Matrix
open scoped Matrix

abbrev moment (p : Data) := FiveRod.OuterGram.moment p.toData

def Data.total (p : Data) := p.gramPole .LH+p.gramPole .HD+p.gramPole .DE+p.gramPole .ER

private theorem moment_entry (p : Data) (i j : Fin 3) :
    p.total i j=moment p (fun y => p.gram y i j) := by
  simp [Data.total,Data.gramPole,moment,FiveRod.OuterGram.moment,Data.other,div_eq_mul_inv,mul_comm]

private theorem shifted_quad (p : Data) (h : Signed p) (a b c : ℝ) :
    moment p (fun y => p.delta y*(a*y^2+b*y+c))=a := by
  convert FiveRod.OuterGram.cubic_moment p.toData h.horizon h.d h.e a (b-p.Z*a)
    (c-p.Z*b) (-p.Z*c) using 1
  apply congrArg (moment p);funext y;unfold Data.delta;ring

private theorem shifted_monic (p : Data) (h : Signed p) (b c d : ℝ) :
    moment p (fun y => p.delta y*(y^3+b*y^2+c*y+d))=b+p.h+p.Y := by
  convert FiveRod.OuterGram.quartic_moment p.toData h.horizon h.d h.e 1 (b-p.Z)
    (c-p.Z*b) (d-p.Z*c) (-p.Z*d) using 1
  · apply congrArg (moment p);funext y;unfold Data.delta;ring
  · ring

private theorem shifted_diagonal (p : Data) (h : Signed p) (r₀ r₁ r₂ t₀ t₁ t₂ : ℝ) :
    let m := p.m
    let v := p.Beta
    let k := p.leftX-p.rightX
    moment p (fun y => m*p.delta y*(m*y^2+r₁*y+t₁)-v*(r₀*y+t₀)-
      k*(m*y^2+r₁*y+t₁)-y*(y^2+r₂*y+t₂))=m^2-1 := by
  dsimp only
  let m := p.m
  let k := p.leftX-p.rightX
  convert FiveRod.OuterGram.cubic_moment p.toData h.horizon h.d h.e (m^2-1)
    (m*(r₁-p.Z*m)-k*m-r₂) (m*(t₁-p.Z*r₁)-p.Beta*r₀-k*r₁-t₂)
    (-m*p.Z*t₁-p.Beta*t₀-k*t₁) using 1
  apply congrArg (moment p);funext y;unfold Data.delta;dsimp [m,k];ring

theorem total_gram (p : Data) (h : Signed p) : p.total=FiveRod.OuterGram.infinityGram p.alpha p.m := by
  obtain ⟨A,B,C,R,T,full,short,aa,ab⟩ := full_expansions p h
  let r := p.project R
  let t := p.project T
  have v₀ (y : ℝ) : p.project (p.short y) 0=r 0*y+t 0 := by simp [short,Data.project,r,t];ring
  have v₁ (y : ℝ) : p.project (p.short y) 1=p.m*y^2+r 1*y+t 1 := by simp [short,Data.project,r,t];ring
  have v₂ (y : ℝ) : p.project (p.short y) 2=y^2+r 2*y+t 2 := by simp [short,Data.project,r,t];ring
  have g00 : p.total 0 0=p.alpha^2-1 := by
    rw [moment_entry]
    convert shifted_monic p h (A 0 0-p.alpha*A 0 1) (B 0 0-p.alpha*B 0 1)
      (C 0 0-p.alpha*C 0 1) using 1
    · apply congrArg (moment p);funext y;simp [Data.gram,Data.regularGram,Matrix.diagonal_mul,full]
      left;ring
    · rw [aa,ab];ring
  have g01 : p.total 0 1=p.alpha := by
    rw [moment_entry]
    convert shifted_quad p h (-A 0 1) (-B 0 1) (-C 0 1) using 1
    · apply congrArg (moment p);funext y;simp [Data.gram,Data.regularGram,Matrix.diagonal_mul,full]
      left;ring
    · rw [ab,neg_neg]
  have g02 : p.total 0 2=p.alpha*p.m := by
    rw [moment_entry]
    convert shifted_quad p h (p.alpha*p.m) (p.alpha*r 1-r 0) (p.alpha*t 1-t 0) using 1
    apply congrArg (moment p);funext y;simp [Data.gram,Data.regularGram,Matrix.diagonal_mul,v₁,v₀]
    left;ring
  have g11 : p.total 1 1=1 := by
    rw [moment_entry]
    convert FiveRod.OuterGram.cubic_moment p.toData h.horizon h.d h.e 1 (A 1 1) (B 1 1) (C 1 1) using 1
    apply congrArg (moment p);funext y;simp [Data.gram,Data.regularGram,Matrix.diagonal_mul,full];ring
  have g12 : p.total 1 2=p.m := by
    rw [moment_entry]
    convert shifted_quad p h p.m (r 1) (t 1) using 1
    apply congrArg (moment p);funext y;simp [Data.gram,Data.regularGram,Matrix.diagonal_mul,v₁]
  have g22 : p.total 2 2=p.m^2-1 := by
    rw [moment_entry]
    convert shifted_diagonal p h (r 0) (r 1) (r 2) (t 0) (t 1) (t 2) using 1
    apply congrArg (moment p);funext y;simp [Data.gram,Data.regularGram,Matrix.diagonal_mul,
      Data.outerDiagonal,v₁,v₀,v₂]
  have sym (i j : Fin 3) : p.total j i=p.total i j := by
    rw [moment_entry,moment_entry]
    apply congrArg (moment p);funext y
    fin_cases i <;> fin_cases j <;> simp [Data.gram,Data.regularGram,Matrix.diagonal_mul]
  ext i j;fin_cases i <;> fin_cases j <;>
    first | exact g00 | exact g01 | exact g02 | exact g11 | exact g12 | exact g22 |
      exact (sym 0 1).trans g01 | exact (sym 0 2).trans g02 | exact (sym 1 2).trans g12

theorem terminal_gram_pole (p : Data) (h : Signed p) :
    p.gramPole .ER=diagonal ![0,2*p.r .R .ER,2*p.r .E .ER] := by
  have e : p.atY .ER=p.Z := rfl
  rw [Data.gramPole,e,terminal_gram p h]
  ext i j;fin_cases i <;> fin_cases j <;> simp [Data.r,e,Matrix.diagonal,div_eq_mul_inv] <;>ring

theorem gram_lower_square (p : Data) (h : Signed p) (a : FiveRod.FiniteRod) :
    ∃ v : Fin 3 → ℝ, p.gramPole a.lo=(2*p.r a.rod a.lo) • poleSquare v := by
  let y := p.atY a.lo
  have nz : p.delta y≠0 := FiveRod.endpoint_distinct p.toData h.horizon h.d h.e a.lo .ER
    (by cases a <;> decide)
  obtain ⟨v,e⟩ := right_squares p h a
  refine ⟨p.rows y *ᵥ v,?_⟩
  rw [Data.gramPole,gram_congruence p h y nz,←Matrix.smul_mul,←Matrix.mul_smul]
  change _*p.pole .R a.lo*_ = _
  rw [e,Matrix.mul_smul,Matrix.smul_mul]
  exact congrArg (fun X : Mat => (2*p.r a.rod a.lo) • X)
    (FiveRod.OuterGram.square_congruence (p.rows y) v)

theorem finite_moment (p : Data) (h : Signed p) :
    p.gramPole .LH+p.gramPole .HD+p.gramPole .DE=
      outerMoment p.alpha p.m 1 (2*p.r .R .ER) (-2*p.r .E .ER) := by
  have e := eq_sub_of_add_eq (total_gram p h)
  change _+_+_=_ at e
  rw [e,terminal_gram_pole p h]
  ext i j;fin_cases i <;> fin_cases j <;>
    simp [outerMoment,FiveRod.OuterGram.infinityGram,Matrix.diagonal]
  ring

#print axioms total_gram
#print axioms finite_moment
end
end VacuumBlackHoles.SameSide.Pair
