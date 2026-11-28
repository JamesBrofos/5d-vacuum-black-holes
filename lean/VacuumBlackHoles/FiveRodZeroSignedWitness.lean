import VacuumBlackHoles.FiveRodExtremalSymmetry
import VacuumBlackHoles.FiveRodWindingMatrices

/-! A fully signed winding-zero datum, including both complete exterior axes. -/
namespace VacuumBlackHoles.FiveRod.ZeroBoundary
noncomputable section
open Matrix
open scoped Matrix
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def exampleData : Data := ⟨⟨1/6,0,-1/12,0,0,0,0⟩,1/2,0,1/6⟩

private theorem lengths : 0<exampleData.h ∧ 0<exampleData.lamD ∧ 0<exampleData.e := by
  norm_num [exampleData,Data.h,lamH]

theorem symmetry : SymmetricData 0 exampleData := by
  intro y hy
  rw [spectral_fraction _ _ hy]
  apply Matrix.IsSymm.smul
  ext i j
  simp only [Matrix.transpose_apply]
  fin_cases i <;> fin_cases j <;> first | rfl | (
    simp only [spectralNumerator,Winding.forward_eq 0 exampleData (by rfl)]
    norm_num [Winding.forward,endpoint,FourRod.infinityMatrix,Data.h,lamH,exampleData,
      Matrix.mul_apply, Fin.sum_univ_three, leftPotential,rightPotential] <;> ring)

theorem gauges (r : FiniteRod) :
    gaugeEntry 0 exampleData r.lo 0=0 ∧ gaugeEntry 0 exampleData r.lo 1=0 :=
  Extremal.lower_gauges lengths.1 lengths.2.1 lengths.2.2 symmetry r

def diagonalNumerator (a : Rod) (y : ℝ) : ℝ :=
  match a with
  | .L => -(y-1)^2*(3*y-4)/3
  | .H => (3*y-5)*(6*y-7)/18
  | .D => -y^2*(3*y-4)/3
  | .E => -y*(24*y-25)/12
  | .R => y*(y-1)*(3*y-4)/3

theorem diagonal (a : Rod) (y : ℝ) :
    numerator 0 exampleData a y 2 2=diagonalNumerator a y := by
  cases a <;>
    norm_num [exampleData,diagonalNumerator,numerator,adapt,product,cleared,adj,block,
      FourRod.adjBlock,FourRod.block,FourRod.adjCore,FourRod.core,basis,basisInv,FourRod.basis,
      FourRod.basisInv,FourRod.infinityMatrix,lower,upper,leftPotential,rightPotential,frame,
      winding,other,endpoint,Data.h,lamH,Matrix.transpose_apply,Matrix.mul_apply,Matrix.vecMul_apply_eq_sum,Fin.sum_univ_three] <;> ring

theorem residues :
    residue 0 exampleData .L .LH= -12/35 ∧ residue 0 exampleData .H .LH= -1/2 ∧
    residue 0 exampleData .H .HD=1/2 ∧ residue 0 exampleData .D .HD=3/2 ∧
    residue 0 exampleData .D .DE= -7/6 ∧ residue 0 exampleData .E .DE=3/2 ∧
    residue 0 exampleData .E .ER= -15/8 ∧ residue 0 exampleData .R .ER=1/3 := by
  simp only [residue,entry,diagonal]
  norm_num [diagonalNumerator,other,endpoint,Data.h,lamH,exampleData]

def interior (a : Rod) (y : ℝ) : Prop :=
  match a with
  | .L => y<0
  | .H => 0<y ∧ y<1
  | .D => 1<y ∧ y<7/6
  | .E => 7/6<y ∧ y<5/3
  | .R => 5/3<y

/-- The adapted diagonal has the sign required by (17)–(18) on every open rod. -/
theorem open_signs (a : Rod) (y : ℝ) (hy : interior a y) :
    if a=Rod.H then adaptedF 0 exampleData a y 2 2<0 else 0<adaptedF 0 exampleData a y 2 2 := by
  have regular : ∀ i, y-endpoint exampleData i≠0 := by
    cases a <;> intro i <;> cases i <;>
      norm_num [exampleData,endpoint,Data.h,lamH,interior] at * <;> linarith
  let D := y*(y-1)*(y-7/6)*(y-5/3)
  have value : den exampleData y=D := by
    norm_num [D,den,endpoint,exampleData,Data.h,lamH]
  have finite : adaptedF 0 exampleData a y 2 2=diagonalNumerator a y/D := by
    rw [adaptedF_fraction 0 exampleData _ regular,Matrix.smul_apply,smul_eq_mul,diagonal,value]
    rw [div_eq_inv_mul]
  rw [finite]
  cases a
  · change y<0 at hy
    change 0<(-(y-1)^2*(3*y-4)/3)/D
    have a1 : y-1<0 := by linarith
    have dpos : 0<D := mul_pos_of_neg_of_neg
      (mul_neg_of_pos_of_neg (mul_pos_of_neg_of_neg hy a1) (by linarith)) (by linarith)
    exact div_pos (div_pos (mul_pos_of_neg_of_neg (neg_neg_of_pos (sq_pos_of_ne_zero a1.ne))
      (by linarith)) (by norm_num)) dpos
  · obtain ⟨hl,hr⟩ := hy
    change ((3*y-5)*(6*y-7)/18)/D<0
    have dneg : D<0 := mul_neg_of_pos_of_neg
      (mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg hl (by linarith)) (by linarith)) (by linarith)
    exact div_neg_of_pos_of_neg (div_pos (mul_pos_of_neg_of_neg (by linarith) (by linarith))
      (by norm_num)) dneg
  · obtain ⟨hl,hr⟩ := hy
    change 0<(-y^2*(3*y-4)/3)/D
    have y0 : 0<y := by linarith
    have dpos : 0<D := mul_pos_of_neg_of_neg
      (mul_neg_of_pos_of_neg (mul_pos y0 (by linarith)) (by linarith)) (by linarith)
    exact div_pos (div_pos (mul_pos_of_neg_of_neg (neg_neg_of_pos (sq_pos_of_ne_zero y0.ne'))
      (by linarith)) (by norm_num)) dpos
  · obtain ⟨hl,hr⟩ := hy
    change 0<(-y*(24*y-25)/12)/D
    have y0 : 0<y := by linarith
    have dneg : D<0 := mul_neg_of_pos_of_neg
      (mul_pos (mul_pos y0 (by linarith)) (by linarith)) (by linarith)
    exact div_pos_of_neg_of_neg (div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (neg_neg_of_pos y0)
      (by linarith)) (by norm_num)) dneg
  · change 5/3<y at hy
    change 0<(y*(y-1)*(3*y-4)/3)/D
    have y0 : 0<y := by linarith
    have y1 : 0<y-1 := by linarith
    have dpos : 0<D := mul_pos (mul_pos (mul_pos y0 y1) (by linarith)) (by linarith)
    exact div_pos (div_pos (mul_pos (mul_pos y0 y1) (by linarith)) (by norm_num)) dpos

#print axioms symmetry
#print axioms gauges
#print axioms residues
#print axioms open_signs
end
end VacuumBlackHoles.FiveRod.ZeroBoundary
