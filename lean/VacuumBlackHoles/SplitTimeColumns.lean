import VacuumBlackHoles.SplitGramMatrices
import VacuumBlackHoles.SplitUpperPoles

/-! The angular and time projections of the transported physical columns. -/
namespace VacuumBlackHoles.Split
noncomputable section
open Matrix
open scoped Matrix

def Data.dir (p : Data) : FiniteRod → Vec
  | .D => ![-p.f,p.d+p.a*p.x,-p.x] | .H => ![1,-p.j1,-p.j2]
  | .E => ![-p.g,-p.t,p.e+p.b*p.t]

private theorem pre_column (p : Data) (m : FiniteRod) :
    ((p.frame m.rod).block (p.lower m.rod) (p.atY m.hi-p.atY m.lo) *
    (p.frame m.rod).basis) *ᵥ p.upperVector m.hi = p.dir m := by
  cases m <;> ext i <;> fin_cases i <;>
    simp [FiniteRod.rod,FiniteRod.lo,FiniteRod.hi,Corner.lo,Data.dir,Data.atY,Data.Y,Data.Z,
      Data.h,Data.upperVector,Data.frame,Data.upper,Data.lower,SameSide.Frame.block,SameSide.core,
      Matrix.mulVec,dotProduct,Fin.sum_univ_three] <;> ring

theorem vector_form (p : Data) :
    p.leftVector .DH = p.d⁻¹ • (p.leftAdj p.d *ᵥ p.dir .D) ∧
    p.leftVector .HE = (p.Y⁻¹*(p.Y-p.d)⁻¹) •
      ((p.leftAdj p.Y*p.finite .D p.Y) *ᵥ p.dir .H) ∧
    p.leftVector .ER = (p.Z⁻¹*(p.Z-p.d)⁻¹*(p.Z-p.Y)⁻¹) •
      ((p.leftAdj p.Z*p.finite .D p.Z*p.finite .H p.Z) *ᵥ p.dir .E) := by
  have seed (m : FiniteRod) := pre_column p m
  constructor
  · rw [←seed .D]
    simp [Data.leftVector,before,Data.factor,Data.step,Data.leftAdj,FiniteRod.rod,FiniteRod.lo,
      FiniteRod.hi,Corner.lo,Corner.hi,Data.atY,Matrix.mulVec_mulVec,Matrix.mul_assoc,Matrix.smul_mulVec]
  constructor
  · rw [←seed .H,←pair_forward]
    simp [Data.leftVector,before,Data.factor,Data.step,Data.leftAdj,FiniteRod.rod,FiniteRod.lo,
      FiniteRod.hi,Corner.lo,Corner.hi,Data.atY,Matrix.mulVec_mulVec,Matrix.mul_assoc,
      smul_smul,Matrix.smul_mulVec,mul_comm]
  · rw [←seed .E,←pair_forward,←pair_forward]
    simp [Data.leftVector,before,Data.factor,Data.step,Data.leftAdj,FiniteRod.rod,FiniteRod.lo,
      FiniteRod.hi,Corner.lo,Corner.hi,Data.atY,Matrix.mulVec_mulVec,smul_smul,Matrix.smul_mulVec,mul_comm,mul_assoc]

local macro "cells" : tactic =>
  `(tactic| simp [Data.leftAdj,Data.rightBlock,Data.frame,Data.lower,Data.upper,
    SameSide.Frame.adj,SameSide.adjCore,SameSide.Frame.block,SameSide.core,SameSide.infinityForm,
    Data.dir,Data.finite,FiniteRod.hi,Data.jump,Data.atY,Matrix.add_apply,Matrix.smul_apply,
    Matrix.mul_apply,Matrix.one_apply,Matrix.mulVec,dotProduct,Fin.sum_univ_three,
    Matrix.vecMul_apply_eq_sum])

theorem first_vector (p : Data) : p.leftVector .LD= ![p.beta,p.leftX,1] := by
  simp [Data.leftVector,Data.upperVector,before,Corner.lo,Data.frame,Data.upper]

def Data.V (p : Data) := (p.J*p.x-p.h*p.j2)/(p.h*p.Y)
def Data.T (p : Data) := p.beta*p.V-1-p.f*p.J/p.h

theorem left_columns (p : Data) (h : Signed p) :
    p.leftVector .DH 2= -p.x/p.d ∧ p.leftVector .HE 2=p.V ∧ p.leftVector .HE 0=p.T := by
  have hh := h.horizon.ne'
  have hy : p.Y≠0 := by dsimp [Data.Y];linarith [h.d,h.horizon]
  have yd : p.Y-p.d=p.h := by unfold Data.Y;ring
  obtain ⟨d,H,_⟩ := vector_form p
  rw [d,H]
  simp only [←Matrix.mulVec_mulVec]
  refine ⟨?_,?_,?_⟩ <;> cells
  all_goals try simp [Matrix.vecHead,Matrix.vecTail,Matrix.vecMul,dotProduct,Fin.sum_univ_three,
    Data.finite,Data.jump,FiniteRod.hi,Data.atY,yd,Data.T,Data.V,Data.J]
  all_goals field_simp [h.d.ne',hh,hy] <;> ring
  all_goals norm_num [Matrix.one_apply]

theorem last_projection (p : Data) (h : Signed p) (hj : p.j2=0) (hx : p.x=0) :
    p.leftVector .ER 2=(p.e+p.b*p.t)/p.Z := by
  have zd : p.Z-p.d≠0 := by dsimp [Data.Z,Data.Y];linarith [h.horizon,h.e]
  have zy : p.Z-p.Y≠0 := by dsimp [Data.Z];linarith [h.e]
  have zz : p.Z≠0 := by dsimp [Data.Z,Data.Y];linarith [h.d,h.horizon,h.e]
  rw [(vector_form p).2.2]
  simp only [←Matrix.mulVec_mulVec]
  cells
  try simp [Matrix.vecHead,Matrix.vecTail,Matrix.vecMul,dotProduct,Fin.sum_univ_three,
    Matrix.mul_apply,Data.finite,Data.jump,FiniteRod.hi,Data.atY,hj,hx]
  field_simp [zd,zy,zz]

theorem left_entries (p : Data) (h : Signed p) (y : ℝ) :
    p.num .L y 2 0= -(p.full y 2 0) ∧
    p.num .L y 0 0=y*p.full y 0 0-p.beta*p.full y 2 0 := by
  rw [left_group p h.symmetry];generalize p.full y=V
  constructor <;> unfold Data.leftMat <;> cells
  all_goals ring

theorem first_time_skew (p : Data) (h : Signed p) :
    (-2*p.r .L .LD)*p.beta=(p.d*p.j2+p.J*p.x)/(p.d*p.Y) := by
  have S := congrFun (congrFun (left_square p h .LD) 2) 0
  rw [first_vector] at S
  change p.pole .L .LD 2 0=2*p.r .L .LD*(1*p.beta) at S
  have raw : p.pole .L .LD 2 0= -(p.d*p.j2+p.J*p.x)/(p.d*p.Y) := by
    simp only [Data.pole,Matrix.smul_apply,smul_eq_mul,Data.atY,Data.other,(left_entries p h 0).1,
      Data.full,Data.lastTwo]
    cells
    have y0 : p.Y≠0 := by dsimp [Data.Y]; linarith [h.d,h.horizon]
    have z0 : p.Z≠0 := by dsimp [Data.Z,Data.Y];linarith [h.d,h.horizon,h.e]
    unfold Data.J;field_simp [h.d.ne',y0,z0];ring
  linear_combination S-raw

theorem horizon_time (p : Data) (h : Signed p) : p.pole .L .HE 0 0= -p.T := by
  simp only [Data.pole,Data.atY,Matrix.smul_apply,smul_eq_mul,(left_entries p h p.Y).2,
    Data.other,Data.full,Data.lastTwo]
  cells
  have yd : p.Y-p.d=p.h := by unfold Data.Y;ring
  have yz : p.Y-p.Z= -p.e := by unfold Data.Z;ring
  have yy : p.Y≠0 := by dsimp [Data.Y];linarith [h.d,h.horizon]
  simp only [yd,yz,Data.T,Data.V,Data.J]
  field_simp [yy,h.horizon.ne',h.e.ne'];ring

def Data.backwardFinite (p : Data) (m : FiniteRod) (y : ℝ) : Mat :=
  fun i j => (y-p.atY m.lo)*(1:Mat) i j-p.jump m i j

private theorem pair_backward (p : Data) (m : FiniteRod) (y : ℝ) :
    (p.frame m.rod).block (p.upper m.rod) (y-p.atY m.hi) *
      (p.frame m.rod).adj (p.lower m.rod) (y-p.atY m.lo)=p.backwardFinite m y := by
  cases m <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [FiniteRod.rod,FiniteRod.lo,FiniteRod.hi,Data.frame,Data.lower,Data.upper,
      SameSide.Frame.block,SameSide.Frame.adj,SameSide.core,SameSide.adjCore,Data.backwardFinite,
      Data.jump,Data.atY,Data.Z,Data.Y,Data.h] <;> ring

def Data.backMid (p : Data) (y : ℝ) :=
  p.backwardFinite .E y*p.backwardFinite .H y*p.backwardFinite .D y

theorem right_axial (p : Data) (y : ℝ) :
    p.num .R y 2 2=p.backMid y 1 1 := by
  let R (V : Mat) := -((p.frame .R).inv*(p.frame .R).adj (p.lower .R) (y-p.Z)*
    V*(p.frame .L).block (p.upper .L) y*C*(p.frame .R).invᵀ)
  have eq : p.num .R y=R (p.backMid y) := by
    simp only [Data.num,product,Data.step,Data.backMid,←pair_backward,R,Corner.hi,Corner.lo,
      FiniteRod.hi,FiniteRod.lo,FiniteRod.rod,Data.atY,sub_zero,↓reduceIte,Matrix.mul_neg,
      Matrix.neg_mul,Matrix.mul_assoc]
  rw [eq];generalize p.backMid y=V
  unfold R;cells

theorem equality_right_zero (p : Data) (hj : p.j2=0) (hx : p.x=0) (hg : p.e+p.b*p.t=0) :
    p.r .R .ER=0 := by
  have last : p.Z-p.Y=p.e := by dsimp [Data.Z];ring
  have ez : p.e= -(p.b*p.t) := by linarith
  have atR : p.backMid p.Z 1 1=0 := by
    simp [Data.backMid,Data.backwardFinite,Data.jump,FiniteRod.lo,Data.atY,Matrix.mul_apply,
      Fin.sum_univ_three,hj,hx,last,ez]
    ring
  simp [Data.r,Data.pole,Data.atY,right_axial,atR]

#print axioms first_time_skew
#print axioms horizon_time
end
end VacuumBlackHoles.Split
