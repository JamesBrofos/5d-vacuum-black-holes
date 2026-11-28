import VacuumBlackHoles.GeneralTransferFrameChange
import VacuumBlackHoles.RingOneSidedBridge
import VacuumBlackHoles.SameSideDeterminants

/-! The native cleared factors in the single-spin time recurrence. -/
namespace VacuumBlackHoles.SameSide.Chain.TimeJump
noncomputable section
open Matrix GeneralTransfer
open scoped Matrix

abbrev Row := Fin 3 → ℝ

def generator (a : R) : Row := a.inv 2
def column (a : R) (i : Fin 3) := a.length*a.basis i 2-a.upper.2*a.basis i 1-a.upper.1*a.basis i 0
def factor (a : R) (z y : ℝ) := (y-(z+a.length)) • (1:M)+forwardJump a

theorem jump_rank (a : R) : forwardJump a=vecMulVec (column a) (generator a) := by
  ext i j
  simp [forwardJump,jump,jumpCore,Matrix.mul_apply,Fin.sum_univ_three,Matrix.vecMulVec,column,generator]
  ring

theorem time_column (a : R) (n : NormalAxis a) : column a 0= -a.upper.1 := by
  simp [column,n.frame.basis_upper.1,n.frame.basis_upper.2,n.time]

theorem axial_pairing (a : R) (n : NormalAxis a) : generator a ⬝ᵥ column a=a.length := by
  have entry (j : Fin 3) := congrArg (fun B : M => B 2 j) n.frame.inv_basis
  have c0 := entry 0
  have c1 := entry 1
  have c2 := entry 2
  simp only [Matrix.mul_apply,Fin.sum_univ_three,Matrix.one_apply_ne (by decide : (2:Fin 3)≠0),
    Matrix.one_apply_ne (by decide : (2:Fin 3)≠1),Matrix.one_apply_eq] at c0 c1 c2
  simp only [generator,column,dotProduct,Fin.sum_univ_three]
  linear_combination a.length*c2-a.upper.2*c1-a.upper.1*c0

def tail (p : Data) (z : ℝ) : List R → ℝ → M
  | [],y => p.right.block p.right.lower (y-z)
  | a::as,y => factor a z y * tail p (z+a.length) as y

def scale (z : ℝ) : List R → ℝ → ℝ
  | [],_ => 1
  | a::as,y => (y-(z+a.length))*scale (z+a.length) as y

theorem grouped_tail (p : Data) (z : ℝ) (xs : List R) (y : ℝ)
    (normal : ∀ a∈xs,NormalAxis a) :
    FrameChange.forwardGroup z xs y * p.right.block p.right.lower (y-lastY z xs)=tail p z xs y := by
  induction xs generalizing z with
  | nil => simp [FrameChange.forwardGroup,tail,lastY]
  | cons a xs ih =>
    have n := normal a (.head _)
    simp only [FrameChange.forwardGroup,tail,lastY]
    rw [FrameChange.forward_one _ _ _ n.frame.valid n.gauge,Matrix.mul_assoc,ih _ (fun b hb => normal b (.tail _ hb))]
    rfl

theorem factor_row (a : R) (r : Row) (z y : ℝ) :
    r ᵥ* factor a z y = (y-(z+a.length)) • r + (r ⬝ᵥ column a) • generator a := by
  simp only [factor,jump_rank,vecMul_add,vecMul_smul,vecMul_one,vecMul_vecMulVec]

theorem right_block (p : Data) (t : ℝ) :
    p.right.block p.right.lower t=!![-1,-p.alpha,0;0,t,0;0,p.rightX,-1] := by
  ext i j;fin_cases i <;> fin_cases j <;> simp [Data.right,Frame.block,core]

theorem tail_det (p : Data) (z y : ℝ) (xs : List R) (lt : y<z)
    (normal : ∀ a∈xs,NormalAxis a) : (tail p z xs y).det≠0 := by
  induction xs generalizing z with
  | nil =>
    rw [tail,(original_determinants _ (right_axial p).valid _ _).1]
    exact sub_ne_zero.mpr lt.ne
  | cons a xs ih =>
    have n := normal a (.head _)
    have smaller : y<z+a.length := by linarith [n.positive]
    rw [tail,Matrix.det_mul]
    apply mul_ne_zero _ (ih _ smaller (fun b hb => normal b (.tail _ hb)))
    rw [factor,←FrameChange.forward_one z y a n.frame.valid n.gauge,Matrix.det_mul,
      (original_determinants _ n.frame.valid _ _).1,(original_determinants _ n.frame.valid _ _).2]
    exact mul_ne_zero (sub_ne_zero.mpr lt.ne) (pow_ne_zero _ (sub_ne_zero.mpr smaller.ne))

/-- The actual remaining angular product does not annihilate the preceding
generator at its upper end, including when only the exterior block remains. -/
theorem generator_survives (p : Data) (a : R) (z : ℝ) (xs : List R)
    (normal : ∀ b∈xs,NormalAxis b)
    (smooth : (a::xs++[p.right]).IsChain (fun v w => axisCross v.toFrame w.toFrame ≠ 0)) :
    generator a ᵥ* tail p z xs z ≠ 0 := by
  cases xs with
  | nil =>
    intro zero
    have e := congrFun zero 2
    have cross := (List.isChain_cons_cons.mp smooth).1
    rw [tail,right_block] at e
    simp [Matrix.vecMul,dotProduct,Fin.sum_univ_three,generator] at e
    simp [axisCross,Data.right,e] at cross
  | cons b xs =>
    have cross := (List.isChain_cons_cons.mp smooth).1
    have n := normal b (.head _)
    have det := tail_det p (z+b.length) z xs (by linarith [n.positive]) (fun v hv => normal v (.tail _ hv))
    have inj := Matrix.vecMul_injective_of_isUnit ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr det))
    intro zero
    rw [tail,←vecMul_vecMul] at zero
    have small := inj (zero.trans (zero_vecMul _).symm)
    rw [factor_row] at small
    have e1 := congrFun small 1
    have e2 := congrFun small 2
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply,generator] at e1 e2
    apply cross
    unfold axisCross
    apply (mul_eq_zero.mp (show b.length*(a.inv 2 1*b.inv 2 2-a.inv 2 2*b.inv 2 1)=0 by
      linear_combination -b.inv 2 2*e1+b.inv 2 1*e2)).resolve_left n.positive.ne'

#print axioms generator_survives
end
end VacuumBlackHoles.SameSide.Chain.TimeJump
