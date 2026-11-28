import VacuumBlackHoles.SameSideTransport
import VacuumBlackHoles.SameSideOuterMoment

/-! The signed finite lower residue transported to the right exterior of an
arbitrary list of raw common-endpoint matrices. -/
namespace VacuumBlackHoles.SameSide
noncomputable section
open Matrix
open scoped Matrix

def lastProjector : Mat ℝ := !![0,0,0;0,0,0;0,0,1]

theorem finite_lower_square (l : List (Corner ℝ)) (c : Corner ℝ) (r : List (Corner ℝ))
    (valid : c.right.toFrame.Valid) (zero : c.right.lower=(0,0))
    (sym : (numerator (l++[c]) r c.right c.atY).IsSymm) :
    let M := numerator (l++[c]) r c.right c.atY
    M = M 2 2 • lastProjector := by
  let K := c.right.inv
  let M := numerator (l++[c]) r c.right c.atY
  have dk : K*c.backward c.atY = lastProjector*(K*c.left.block c.left.upper 0) := by
    simp only [K,Corner.backward,sub_self,zero,Frame.adj,←Matrix.mul_assoc,valid.2,Matrix.one_mul]
    simp [adjCore,lastProjector]
  have pp : lastProjector*lastProjector=lastProjector := by
    ext i j;fin_cases i <;> fin_cases j <;> simp [lastProjector]
  have front : lastProjector*(K*c.backward c.atY)=K*c.backward c.atY := by
    rw [dk,←Matrix.mul_assoc,pp]
  have left : lastProjector*M=M := by
    simp only [M,numerator,backward_append,backward_cons,backward_nil,Matrix.one_mul,
      Matrix.mul_neg,neg_inj,←Matrix.mul_assoc]
    change ((((lastProjector*K*c.backward c.atY) * _)*_)*_)*_=_
    rw [Matrix.mul_assoc lastProjector,front]
  have pt : lastProjectorᵀ=lastProjector := by ext i j;fin_cases i <;> fin_cases j <;> rfl
  have rt : M*lastProjector=M := by
    have e := congrArg Matrix.transpose left
    simpa only [Matrix.transpose_mul,pt,show Mᵀ=M from sym.eq] using e
  have both : lastProjector*M*lastProjector=M := by rw [left,rt]
  have scalar : lastProjector*M*lastProjector=M 2 2 • lastProjector := by
    ext i j;fin_cases i <;> fin_cases j <;>
      simp [lastProjector,Matrix.mul_apply,Matrix.vecMul_apply_eq_sum,Fin.sum_univ_three]
  exact both.symm.trans scalar

theorem lower_transport_congruence (l : List (Corner ℝ)) (c : Corner ℝ) (r : List (Corner ℝ))
    (endRod : Rod ℝ) (y : ℝ) (valid : c.right.toFrame.Valid)
    (suffix : ∀ k∈r, validCorner k) :
    let B := endRod.inv*backwardProduct r y*c.right.basis
    B*numerator (l++[c]) r c.right y*Bᵀ =
      (poleFactors r y)^2 • numerator ((l++[c])++r) [] endRod y := by
  dsimp only
  have k : c.right.invᵀ*c.right.basisᵀ=1 := by
    rw [←Matrix.transpose_mul,valid.1,Matrix.transpose_one]
  have cancel : (forwardProduct r y)ᵀ*(backwardProduct r y)ᵀ =
      (poleFactors r y)^2 • (1 : Mat ℝ) := by
    rw [←Matrix.transpose_mul,cancel_prefix _ _ suffix,Matrix.transpose_smul,Matrix.transpose_one]
  simp only [numerator,forward_nil,backward_append,Matrix.transpose_one,Matrix.transpose_mul,
    Matrix.mul_one,Matrix.mul_neg,Matrix.neg_mul,Matrix.mul_assoc]
  rw [←Matrix.mul_assoc c.right.basis c.right.inv,valid.1,Matrix.one_mul,
    ←Matrix.mul_assoc c.right.invᵀ c.right.basisᵀ,k,Matrix.one_mul,
    ←Matrix.mul_assoc (forwardProduct r y)ᵀ (backwardProduct r y)ᵀ,cancel]
  simp only [Matrix.smul_mul,Matrix.one_mul,Matrix.mul_smul,smul_neg]

/-- In the right exterior frame each nonterminal pole has the sign of its
physical lower residue. Prefix and suffix are arbitrary finite lists. -/
theorem lower_right_square (l : List (Corner ℝ)) (c : Corner ℝ) (r : List (Corner ℝ))
    (endRod : Rod ℝ) (valid : c.right.toFrame.Valid) (zero : c.right.lower=(0,0))
    (suffix : ∀ k∈r, validCorner k) (nz : poleFactors r c.atY≠0)
    (sym : (numerator (l++[c]) r c.right c.atY).IsSymm) :
    ∃ v : Fin 3 → ℝ, numerator ((l++[c])++r) [] endRod c.atY =
      (numerator (l++[c]) r c.right c.atY 2 2) • poleSquare v := by
  let y := c.atY
  let M := numerator (l++[c]) r c.right y
  let B := endRod.inv*backwardProduct r y*c.right.basis
  let d := poleFactors r y
  let N := numerator ((l++[c])++r) [] endRod y
  have eq : B*M*Bᵀ=d^2 • N := lower_transport_congruence l c r endRod y valid suffix
  have me : M=M 2 2 • lastProjector := finite_lower_square l c r valid zero sym
  have product : B*lastProjector*Bᵀ=poleSquare (fun i => B i 2) := by
    ext i j
    simp [lastProjector,poleSquare,Matrix.mul_apply,Fin.sum_univ_three]
  rw [me,Matrix.mul_smul,Matrix.smul_mul,product] at eq
  refine ⟨fun i => B i 2/d,?_⟩
  ext i j
  have e := congrArg (fun X : Mat ℝ => X i j) eq
  simp only [Matrix.smul_apply,smul_eq_mul,poleSquare] at e ⊢
  change N i j = M 2 2*(B i 2/d*(B j 2/d))
  have ne : d≠0 := nz
  field_simp [ne]
  linear_combination -e

#print axioms lower_right_square
end
end VacuumBlackHoles.SameSide
