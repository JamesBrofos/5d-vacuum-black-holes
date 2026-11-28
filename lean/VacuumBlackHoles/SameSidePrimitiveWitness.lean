import VacuumBlackHoles.SameSidePairLens
import Mathlib.Tactic

/-! An index-three static member of the primitive terminal-ratio family. -/
namespace VacuumBlackHoles.SameSide.Pair.PrimitiveWitness
noncomputable section
open Matrix
open scoped Matrix
set_option maxHeartbeats 0
set_option maxRecDepth 500000

def inner : Frame ℝ := ⟨!![1,0,0;0,-2,1;0,3,-1],!![1,0,0;0,1,1;0,3,2]⟩
def point : Pair.Data := ⟨⟨⟨2,0,-2/3,0,0,0,0⟩,2,0,0⟩,inner,1,4/3,-2⟩

private theorem axial : Axial inner := by
  constructor
  · norm_num [lowerTimeZero,inner]
  · norm_num [upperTimeZero,inner]
  · norm_num [lowerTimeZero,inner]
  · norm_num [upperTimeZero,inner]
  · ext i j; fin_cases i <;> fin_cases j <;> norm_num [inner,Matrix.mul_apply,Fin.sum_univ_three]
  · ext i j; fin_cases i <;> fin_cases j <;> norm_num [inner,Matrix.mul_apply,Fin.sum_univ_three]
  · norm_num [spatialDet,inner]

local macro "expand_point" : tactic =>
  `(tactic| norm_num [Data.num,numerator,backwardProduct,forwardProduct,Corner.backward,Corner.forward,
      Frame.adj,Frame.block,Data.prefix,Data.suffix,Data.corner,Data.rod,Data.atY,FiveRod.endpoint,
      FiveRod.lower,FiveRod.upper,Data.Beta,Data.alpha,Data.charges,SameSide.Data.horizon,
      SameSide.Data.h,leftRod,finiteRod,swapFrame,core,adjCore,infinityForm,point,inner,
      FiveRod.Data.h,lamH,Matrix.transpose_apply,Matrix.mul_apply,Matrix.vecMul_apply_eq_sum,
      Fin.sum_univ_three])

theorem symmetric (y : ℝ) : (point.spectral y).IsSymm := by
  ext i j
  simp only [Data.spectral,Matrix.transpose_apply]
  fin_cases i <;> fin_cases j <;> first | rfl | (expand_point <;> ring)

def diagonal (a : Index) (y : ℝ) : ℝ :=
  match a with
  | .L => -(y-3)^2*(y-1)
  | .H => (y-3)*(y-5)
  | .D => y*(9*(5-y)^2-4*y*(y-1))
  | .E => y*((5-y)^2-y*(y-1))
  | .R => y*(y-3)^2

theorem numerator_diagonal (a : Index) (y : ℝ) : point.num a y 2 2=diagonal a y := by
  cases a <;> simp only [diagonal] <;> expand_point <;> ring

theorem residues :
    point.r .L .LH= -3/10 ∧ point.r .H .LH= -1/2 ∧
    point.r .H .HD=1/2 ∧ point.r .D .HD=9 ∧
    point.r .D .DE= -3/2 ∧ point.r .E .DE=1/4 ∧
    point.r .E .ER= -5/4 ∧ point.r .R .ER=1/4 := by
  simp only [Data.r,numerator_diagonal]
  norm_num [diagonal,Data.other,Data.atY,FiveRod.other,FiveRod.endpoint,FiveRod.Data.h,lamH,point]

theorem signed : Signed point := by
  obtain ⟨l,hm,_,dm,_,em,ep,r⟩ := residues
  refine ⟨by norm_num [point],by norm_num [point],by norm_num [Data.h,point,FiveRod.Data.h,lamH],
    axial,rfl,symmetric,?_,?_,?_,?_,?_,?_⟩ <;> linarith

theorem ratio : (-2*point.r .E .ER)/(2*point.r .R .ER)=5 := by
  obtain ⟨_,_,_,_,_,_,ep,r⟩ := residues
  rw [ep,r]
  norm_num

theorem gauges (j : Fin 3) (hj : j<2) :
    point.num .H (point.atY .LH) 2 j=0 ∧ point.num .D (point.atY .HD) 2 j=0 ∧
    point.num .E (point.atY .DE) 2 j=0 := by
  change j.val<2 at hj
  fin_cases j <;> first | exact False.elim ((by decide : ¬(2<2)) hj) | expand_point

def interior (a : Index) (y : ℝ) : Prop :=
  match a with
  | .L => y<0
  | .H => 0<y ∧ y<1
  | .D => 1<y ∧ y<3
  | .E => 3<y ∧ y<5
  | .R => 5<y

theorem open_signs (a : Index) (y : ℝ) (hy : interior a y) :
    let value := point.num a y 2 2/(y*(y-1)*(y-3)*(y-5))
    if a=FiveRod.Rod.H then value<0 else 0<value := by
  rw [numerator_diagonal]
  cases a
  · change y<0 at hy
    have h1 : y-1<0 := by linarith
    have h3 : y-3<0 := by linarith
    exact div_pos (mul_pos_of_neg_of_neg (neg_neg_of_pos (sq_pos_of_ne_zero h3.ne)) h1)
      (mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg (mul_pos_of_neg_of_neg hy h1) h3) (by linarith))
  · obtain ⟨hl,hr⟩ := hy
    exact div_neg_of_pos_of_neg (mul_pos_of_neg_of_neg (by linarith) (by linarith))
      (mul_neg_of_pos_of_neg (mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg hl (by linarith))
        (by linarith)) (by linarith))
  · obtain ⟨hl,hr⟩ := hy
    have y0 : 0<y := by linarith
    have sq : 4<(5-y)^2 := by nlinarith [mul_pos (show 0<3-y by linarith) (show 0<7-y by linarith)]
    have yy : y*(y-1)<6 := by nlinarith [mul_pos (show 0<3-y by linarith) (show 0<y+2 by linarith)]
    exact div_pos (mul_pos y0 (by nlinarith)) (mul_pos_of_neg_of_neg
      (mul_neg_of_pos_of_neg (mul_pos y0 (by linarith)) (by linarith)) (by linarith))
  · obtain ⟨hl,hr⟩ := hy
    have y0 : 0<y := by linarith
    exact div_pos_of_neg_of_neg (mul_neg_of_pos_of_neg y0 (by nlinarith))
      (mul_neg_of_pos_of_neg (mul_pos (mul_pos y0 (by linarith)) (by linarith)) (by linarith))
  · change 5<y at hy
    have h3 : 0<y-3 := by linarith
    have y0 : 0<y := by linarith
    exact div_pos (mul_pos y0 (sq_pos_of_ne_zero h3.ne'))
      (mul_pos (mul_pos (mul_pos y0 (by linarith)) h3) (by linarith))

#print axioms gauges
#print axioms open_signs
#print axioms symmetric
#print axioms numerator_diagonal
#print axioms signed
#print axioms ratio
end
end VacuumBlackHoles.SameSide.Pair.PrimitiveWitness
