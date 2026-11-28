import VacuumBlackHoles.GeneralHorizonForm
import VacuumBlackHoles.GeneralTransferData
import VacuumBlackHoles.SameSideDeterminants
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! The two shifted native horizon rows, their cofactor, and their factors at
both horizon ends. The angular vectors use the physical asymptotic order. -/
namespace VacuumBlackHoles.GeneralHorizonNative
noncomputable section
open Matrix General GeneralTransfer SameSide
open scoped Matrix

abbrev Rows := Matrix (Fin 2) (Fin 3) ℝ

def shifted (j : Vec) (t : ℝ) : Rows := !![1,0,-(t*j 0); 0,1,-(t*j 1)]
def normal (j : Vec) (t : ℝ) : V := ![t*j 0,t*j 1,1]
def contracted (F : M) (v : V) : ℝ := dotProduct v (F *ᵥ v)
def projected (F : M) (j : Vec) (t : ℝ) : Form := shifted j t * F * (shifted j t)ᵀ

/-- The Cauchy--Binet cofactor evaluated on the actual shifted angular rows. -/
theorem cofactor (F : M) (j : Vec) (t : ℝ) :
    (projected F j t).det = contracted F.adjugate (normal j t) := by
  simp [projected,shifted,contracted,normal,Matrix.det_fin_two,Matrix.mul_apply,
    Matrix.vecMul_apply_eq_sum,Matrix.adjugate_fin_three,Matrix.mulVec,dotProduct,Fin.sum_univ_three]
  ring

theorem inverse_cofactor (F : M) (h : F.det = -1) (j : Vec) (t : ℝ) :
    (projected F j t).det = -contracted F⁻¹ (normal j t) := by
  have inv : F⁻¹ = -F.adjugate := by simp [Matrix.inv_def,h]
  rw [cofactor,inv]
  simp [contracted,Matrix.neg_mulVec]

def constantRows (j : Vec) (h : ℝ) : Rows := !![-1,0,-(j 0/h);0,-1,-(j 1/h)]

theorem lower_shift (j : Vec) {h : ℝ} (hh : h ≠ 0) (A y : ℝ) :
    shifted j ((y-A)/h)*adjCore (0,0) (y-A) = (y-A) • constantRows j h := by
  ext i k;fin_cases i <;> fin_cases k <;>
    simp [shifted,constantRows,adjCore,Matrix.mul_apply,Fin.sum_univ_three] <;> field_simp

theorem upper_shift (j : Vec) {h : ℝ} (hh : h ≠ 0) (A y : ℝ) :
    shifted j ((y-A)/h)*adjCore (j 0,j 1) (y-(A+h)) = (y-(A+h)) • constantRows j h := by
  ext i k;fin_cases i <;> fin_cases k <;>
    simp [shifted,constantRows,adjCore,Matrix.mul_apply,Fin.sum_univ_three] <;> field_simp <;> ring

theorem projected_square (j : Vec) (t a : ℝ) (v : V) :
    projected (a • poleSquare v) j t = a • outer ((shifted j t) *ᵥ v) := by
  ext i k
  simp [projected,Matrix.mul_apply,Matrix.mulVec,outer,poleSquare,Matrix.vecMulVec,
    dotProduct,Fin.sum_univ_three]
  ring

theorem native_lower_annihilated (j : Vec) : shifted j 0 *ᵥ nativeColumn (0,0) = 0 := by
  ext i;fin_cases i <;> simp [shifted,nativeColumn,Matrix.mulVec,dotProduct,Fin.sum_univ_three]

theorem native_upper_annihilated (j : Vec) : shifted j 1 *ᵥ nativeColumn (j 0,j 1) = 0 := by
  ext i;fin_cases i <;> simp [shifted,nativeColumn,Matrix.mulVec,dotProduct,Fin.sum_univ_three]

def spins (d : GeneralTransfer.Data) : Vec := ![d.j1,d.j2]
def fixedRows (d : GeneralTransfer.Data) : Rows := constantRows (spins d) d.h * d.H.inv

def spatialLead : M := !![0,0,0;0,1,0;0,0,-1]
def projectedLead (d : GeneralTransfer.Data) : Form := fixedRows d * spatialLead * (fixedRows d)ᵀ

theorem leading_det (d : GeneralTransfer.Data) (hh : d.h ≠ 0) :
    (projectedLead d).det = -1/d.h^2 := by
  have norm : d.h+d.w1*d.j1+d.w2*d.j2=1 := by
    simp [GeneralTransfer.Data.h,GeneralTransfer.Data.charges,SameSide.Data.h];ring
  have unit : d.h^2+2*d.h*(d.w1*d.j1+d.w2*d.j2)+(d.w1*d.j1+d.w2*d.j2)^2=1 := by
    linear_combination (d.h+(d.w1*d.j1+d.w2*d.j2)+1)*norm
  simp [projectedLead,fixedRows,spatialLead,constantRows,spins,GeneralTransfer.Data.H,
    GeneralTransfer.Data.charges,SameSide.Data.horizon,Matrix.det_fin_two,
    Matrix.vecMul_apply_eq_sum,Fin.sum_univ_three]
  field_simp
  linear_combination -d.h^2*unit

#print axioms inverse_cofactor
#print axioms upper_shift
#print axioms projected_square
#print axioms leading_det
end
end VacuumBlackHoles.GeneralHorizonNative
