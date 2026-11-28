import VacuumBlackHoles.FiveRodExtremalPoles
import Mathlib.Tactic.Module

namespace VacuumBlackHoles.FiveRod.Extremal
noncomputable section
open Matrix
open scoped Matrix
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem paired (n : ℝ) (p : Data) (a : FiniteRod) (y : ℝ) :
    block n p a.rod (0,0) (y-endpoint p a.lo) *
    adj n p a.rod (leftPotential p a.hi) (y-endpoint p a.hi)=finiteNum n p a false y := by
  cases a <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [finiteNum,signedJump,jump_formula,poleAt,FiniteRod.lo,FiniteRod.hi,FiniteRod.rod,
      FiniteRod.length,leftPotential,endpoint,adj,block,basis,basisInv,winding,frame,
      FourRod.basis,FourRod.basisInv,FourRod.block,FourRod.adjBlock,FourRod.core,
      FourRod.adjCore] <;> ring

def leftEnd (l₀ l₁ y : ℝ) : Mat := !![y,0,-l₀; 0,-y,l₁; 0,0,-1]
def rightEnd (r₀ r₁ Z y : ℝ) : Mat := !![-1,r₀,0; 0,y-Z,0; 0,r₁,-1]

/-- The cleared forward spectral matrix between its two affine exterior factors. -/
theorem forward_group (n : ℝ) (p : Data) (y : ℝ) :
    spectralNumerator n p y =
    leftEnd (leftPotential p .LH).1 (leftPotential p .LH).2 y *
      groupedProduct n p false y *
      rightEnd (rightPotential n p .ER).1 (rightPotential n p .ER).2 (endpoint p .ER) y := by
  have left : FourRod.infinityMatrix * adj n p .L (leftPotential p .LH) (y-endpoint p .LH)=
      leftEnd (leftPotential p .LH).1 (leftPotential p .LH).2 y := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [adj,leftEnd,FourRod.adjBlock,FourRod.adjCore,
      FourRod.infinityMatrix,FourRod.basis,FourRod.basisInv,frame,endpoint]
  have right : block n p .R (rightPotential n p .ER) (y-endpoint p .ER)=
      rightEnd (rightPotential n p .ER).1 (rightPotential n p .ER).2 (endpoint p .ER) y := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [block,rightEnd,FourRod.block,FourRod.core,
      FourRod.basis,FourRod.basisInv,frame]
  rw [← left,← right]
  simp only [groupedProduct,Bool.false_eq_true,↓reduceIte,← paired,spectralNumerator,cleared,
    lower,upper,FiniteRod.lo,FiniteRod.hi,FiniteRod.rod,rightPotential,Matrix.mul_assoc]

def cubicMatrix (A B C : Mat) (y : ℝ) : Mat :=
  y^3 • (1:Mat)+y^2 • A+y • B+C

theorem grouped_coefficients (n : ℝ) (p : Data) : ∃ A B C : Mat,
    (∀ y, groupedProduct n p false y=cubicMatrix A B C y) ∧
    A 0 1= -(rightPotential n p .ER).1 ∧ A 0 2=(leftPotential p .LH).1 ∧
    A 1 2=(leftPotential p .LH).2 ∧ A 2 1= -(rightPotential n p .ER).2 := by
  let H := jump n p .H - endpoint p .HD • (1:Mat)
  let D := jump n p .D - endpoint p .DE • (1:Mat)
  let E := jump n p .E - endpoint p .ER • (1:Mat)
  have each (y : ℝ) (a : FiniteRod) :
      finiteNum n p a false y=y • (1:Mat)+(jump n p a-endpoint p a.hi • (1:Mat)) := by
    simp only [finiteNum,signedJump,poleAt,Bool.false_eq_true,↓reduceIte]
    module
  refine ⟨H+D+E,H*D+(H+D)*E,H*D*E,?_,?_,?_,?_,?_⟩
  · intro y
    simp only [groupedProduct,Bool.false_eq_true,↓reduceIte,each,FiniteRod.hi,H,D,E,cubicMatrix,
      mul_add,add_mul,Matrix.smul_mul,Matrix.mul_smul,one_mul,mul_one,Matrix.mul_assoc]
    module
  all_goals
    simp [H,D,E,jump_formula,FiniteRod.rod,FiniteRod.hi,FiniteRod.length,basis,basisInv,winding,
      frame,FourRod.basis,FourRod.basisInv,leftPotential,rightPotential,Data.h,lamH]
    ring

def quadratic (f : Fin 3 → ℝ) (y : ℝ) := (f 2*y+f 1)*y+f 0
def cubic (f : Fin 4 → ℝ) (y : ℝ) := ((f 3*y+f 2)*y+f 1)*y+f 0
def anti (M : Mat) (a b : Fin 3) := M a b-M b a

private theorem anti_shape (A B C : Mat) (l₀ l₁ r₀ r₁ Z : ℝ)
    (h01 : A 0 1= -r₀) (h02 : A 0 2=l₀) (h12 : A 1 2=l₁) (h21 : A 2 1= -r₁) :
    ∃ f : Fin 4 → ℝ, ∃ g h : Fin 3 → ℝ, ∀ y,
      let M := leftEnd l₀ l₁ y*cubicMatrix A B C y*rightEnd r₀ r₁ Z y
      anti M 0 1=cubic f y ∧ anti M 0 2=quadratic g y ∧ anti M 1 2=quadratic h y := by
  let f : Fin 4 → ℝ := ![-(C 2 0)*l₀*r₀ + (C 2 0)*l₁ + (C 2 1)*Z*l₀ - (C 2 2)*l₀*r₁,
    -(B 2 0)*l₀*r₀ + (B 2 0)*l₁ + (B 2 1)*Z*l₀ - (B 2 2)*l₀*r₁ + (C 0 0)*r₀ - (C 0 1)*Z + (C 0 2)*r₁ - (C 1 0) - (C 2 1)*l₀,
    -(A 2 0)*l₀*r₀ + (A 2 0)*l₁ - (A 2 2)*l₀*r₁ + (B 0 0)*r₀ - (B 0 1)*Z + (B 0 2)*r₁ - (B 1 0) - (B 2 1)*l₀ + (C 0 1) - Z*l₀*r₁,
    (A 0 0)*r₀ - (A 1 0) + (B 0 1) + Z*r₀ + l₀*r₁]
  let g : Fin 3 → ℝ := ![-(C 2 0) + (C 2 2)*l₀,
    -(B 2 0) + (B 2 2)*l₀ - (C 0 2),
    -(A 2 0) + (A 2 2)*l₀ - (B 0 2)]
  let h : Fin 3 → ℝ := ![(C 2 0)*r₀ - (C 2 1)*Z - (C 2 2)*l₁ + (C 2 2)*r₁,
    (B 2 0)*r₀ - (B 2 1)*Z - (B 2 2)*l₁ + (B 2 2)*r₁ + (C 1 2) + (C 2 1),
    (A 2 0)*r₀ - (A 2 2)*l₁ + (A 2 2)*r₁ + (B 1 2) + (B 2 1) + Z*r₁]
  refine ⟨f,g,h,?_⟩
  intro y
  dsimp only
  refine ⟨?_,?_,?_⟩ <;>
    simp [anti,leftEnd,rightEnd,cubicMatrix,cubic,quadratic,f,g,h,
      Matrix.mul_apply,Matrix.vecMul_apply_eq_sum,Fin.sum_univ_three,h01,h02,h12,h21] <;> ring

/-- Asymptotic charges cancel the highest skew coefficients. -/
theorem skew_degrees (n : ℝ) (p : Data) :
    ∃ f : Fin 4 → ℝ, ∃ g h : Fin 3 → ℝ, ∀ y,
      anti (spectralNumerator n p y) 0 1=cubic f y ∧
      anti (spectralNumerator n p y) 0 2=quadratic g y ∧
      anti (spectralNumerator n p y) 1 2=quadratic h y := by
  obtain ⟨A,B,C,shape,a01,a02,a12,a21⟩ := grouped_coefficients n p
  obtain ⟨f,g,h,eq⟩ := anti_shape A B C _ _ _ _ (endpoint p .ER) a01 a02 a12 a21
  exact ⟨f,g,h,fun y => by rw [forward_group,shape]; exact eq y⟩

#print axioms skew_degrees
end
end VacuumBlackHoles.FiveRod.Extremal
