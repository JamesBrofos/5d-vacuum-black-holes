import VacuumBlackHoles.RingReversalLayout

/-! The two native axial rows at an arbitrary cut exchange places. The exterior
turns preserve their contraction, including when a path has no edges. -/
namespace VacuumBlackHoles.GeneralTransfer.Reversal
noncomputable section
open SameSide Matrix
open scoped Matrix

private def selector : M := !![0,0,0;0,0,0;0,0,1]

private theorem select_eq (U V : M) (e : ∀ j,U 2 j=V 2 j) : selector*U=selector*V := by
  ext i j
  fin_cases i <;> simp [selector,Matrix.mul_apply,Fin.sum_univ_three,e]

private def axial (a : R) (X : M) := selector*a.inv*X

private theorem read22 (a : R) (p q : List K) (y : ℝ) :
    numerator p q a y 2 2 =
    -(axial a (backwardProduct p y)*(infinityForm : M)*(axial a (forwardProduct q y))ᵀ) 2 2 := by
  have eq : axial a (backwardProduct p y)*(infinityForm : M)*(axial a (forwardProduct q y))ᵀ =
      selector*(a.inv*backwardProduct p y*(infinityForm : M)*(forwardProduct q y)ᵀ*a.invᵀ)*selectorᵀ := by
    simp only [axial,Matrix.transpose_mul,Matrix.mul_assoc]
  rw [eq]
  change -(a.inv*backwardProduct p y*(infinityForm : M)*(forwardProduct q y)ᵀ*a.invᵀ) 2 2=_
  have ev (Y : M) : (selector*Y*selectorᵀ) 2 2=Y 2 2 := by
    simp [selector,Matrix.mul_apply,Matrix.vecMul,dotProduct,Fin.sum_univ_three]
  rw [ev]

private theorem axial_mirror (p : Pair) (X H : M) (e : ℝ) :
    axial p.newRod (e • (swap*p.H*X*H*swap))= (-e) • (axial p.old X*H*swap) := by
  have row := select_eq _ _ p.row
  have neg : selector*(p.old.inv*p.H)= -(selector*p.old.inv) := by
    rw [←Matrix.mul_neg]
    exact select_eq _ _ p.negrow
  unfold axial
  rw [Matrix.mul_smul,row]
  simp only [Matrix.mul_assoc,cancel _ _ swap_sq,neg_smul]
  rw [←Matrix.mul_assoc p.old.inv p.H,←Matrix.mul_assoc selector _ _,neg,Matrix.neg_mul,smul_neg]
  simp only [Matrix.mul_assoc]

theorem exterior_form (d : Data) :
    (rightEnd d).H*swap*(infinityForm : M)*swap*(leftEnd d).Hᵀ = (infinityForm : M) := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [leftEnd,rightEnd,ofFlip,turn,gaugeTurn,Data.L,
    leftRod,Data.right,swap,infinityForm,Matrix.mul_apply,Fin.sum_univ_three]

private theorem cross (A B : M) :
    (B*(infinityForm : M)*Aᵀ) 2 2=(A*(infinityForm : M)*Bᵀ) 2 2 := by
  have trans : (A*(infinityForm : M)*Bᵀ)ᵀ=B*(infinityForm : M)*Aᵀ := by
    simp only [Matrix.transpose_mul,Matrix.transpose_transpose,Matrix.mul_assoc]
    rfl
  rw [←trans];rfl

theorem reading (d : Data) {a : Pair} (p : Path d.Z (leftEnd d) a)
    (q : Path d.Z a (rightEnd d)) (y : ℝ) :
    numerator q.back.reverse p.back.reverse a.newRod (d.Z-y) 2 2 =
      (p.eps*q.eps)*numerator p.old q.old a.old y 2 2 := by
  rw [read22,read22,(q.products y).2,(p.products y).1,axial_mirror,axial_mirror]
  let A := axial a.old (backwardProduct p.old y)
  let B := axial a.old (forwardProduct q.old y)
  let L := (leftEnd d).H
  let R := (rightEnd d).H
  have eq : B*R*swap*(infinityForm : M)*(A*L*swap)ᵀ=B*(infinityForm : M)*Aᵀ := by
    calc
      _ = B*(R*swap*(infinityForm : M)*swap*Lᵀ)*Aᵀ := by
        simp only [Matrix.transpose_mul,swap_transpose,Matrix.mul_assoc]
      _ = _ := by rw [exterior_form]
  change -(((-q.eps) • (B*R*swap))*(infinityForm : M)*((-p.eps) • (A*L*swap))ᵀ) 2 2=_
  simp only [Matrix.transpose_smul,Matrix.smul_mul,Matrix.mul_smul,Matrix.smul_apply,
    smul_eq_mul,eq]
  change _ = p.eps*q.eps* -(A*(infinityForm : M)*Bᵀ) 2 2
  rw [cross A B]
  ring

theorem residues (d : Data) {a b : Pair} (p : Path d.Z (leftEnd d) a)
    (q : Path d.Z b (rightEnd d)) (z : ℝ) :
    let k : K := ⟨z,a.old,b.old⟩
    let k' : K := ⟨d.Z-z,b.newRod,a.newRod⟩
    leftResidue q.back.reverse k' p.back.reverse = -rightResidue p.old k q.old ∧
    rightResidue q.back.reverse k' p.back.reverse = -leftResidue p.old k q.old := by
  let e : Path d.Z a b := .cons z (.nil b)
  have f := reading d (p.append e) q z
  have g := reading d p (.cons z q : Path d.Z a (rightEnd d)) z
  have ee : (p.append e).eps = -p.eps := by
    suffices ∀ {a b c : Pair} (s : Path d.Z a b) (t : Path d.Z b c), (s.append t).eps=s.eps*t.eps by
      simp [this,e,Path.eps]
    intro a b c s
    induction s with
    | nil => simp [Path.append,Path.eps]
    | cons z s ih => intro t;simp [Path.append,Path.eps,ih]
  simp only [e,Path.old_append,Path.back_append,Path.back,Path.old,List.reverse_append,
    List.reverse_cons,List.reverse_nil,List.nil_append,List.singleton_append,ee,Path.eps] at f g
  dsimp only
  unfold leftResidue rightResidue
  simp only [poleFactors_append,Path.factors,f,g]
  constructor <;> field_simp [p.eps_ne,q.eps_ne]

end
end VacuumBlackHoles.GeneralTransfer.Reversal
