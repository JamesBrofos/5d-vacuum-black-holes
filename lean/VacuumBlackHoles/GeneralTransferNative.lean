import VacuumBlackHoles.SameSideLowerPoles
import VacuumBlackHoles.SameSideCornerProducts

/-! At either endpoint the original symmetric numerator is the physical
last entry times the square of the actual endpoint potential column. -/
namespace VacuumBlackHoles.GeneralTransfer
noncomputable section
open SameSide Matrix
open scoped Matrix

abbrev M := SameSide.Mat ℝ
abbrev R := SameSide.Rod ℝ
abbrev K := SameSide.Corner ℝ
abbrev V := Fin 3 → ℝ

def nativeColumn (b : ℝ × ℝ) : V := ![b.1,b.2,1]
def nativeProjector (b : ℝ × ℝ) : M := adjCore b 0

theorem projector_square (b : ℝ × ℝ) :
    nativeProjector b*nativeProjector b=nativeProjector b := by
  ext i j;fin_cases i <;> fin_cases j <;> simp [nativeProjector,adjCore]

theorem projector_middle (b : ℝ × ℝ) (A : M) :
    nativeProjector b*A*(nativeProjector b)ᵀ=A 2 2 • poleSquare (nativeColumn b) := by
  ext i j;fin_cases i <;> fin_cases j <;>
    simp [nativeProjector,adjCore,nativeColumn,poleSquare,Matrix.mul_apply,Matrix.vecMul_apply_eq_sum,
      Fin.sum_univ_three] <;>ring

theorem symmetric_projector {A : M} (b : ℝ × ℝ) (s : A.IsSymm)
    (p : nativeProjector b*A=A) : A=A 2 2 • poleSquare (nativeColumn b) := by
  have t := congrArg Matrix.transpose p
  simp only [Matrix.transpose_mul,s.eq] at t
  rw [←projector_middle b A,p,t]

theorem upper_native (l : List K) (c : K) (r : List K) (frame : c.left.toFrame.Valid)
    (sym : (numerator l (c::r) c.left c.atY).IsSymm) :
    let A := numerator l (c::r) c.left c.atY
    A=A 2 2 • poleSquare (nativeColumn c.left.upper) := by
  let P := nativeProjector c.left.upper
  let B := c.left.inv
  let A := numerator l (c::r) c.left c.atY
  have block : B*c.forward c.atY=P*(B*c.right.block c.right.lower 0) := by
    simp only [B,P,nativeProjector,Corner.forward,Frame.adj,sub_self,←Matrix.mul_assoc,frame.2,Matrix.one_mul]
  have ft : P*(B*c.forward c.atY)=B*c.forward c.atY := by
    rw [block,←Matrix.mul_assoc,show P*P=P from projector_square _]
  have ht : (c.forward c.atY)ᵀ*Bᵀ*Pᵀ=(c.forward c.atY)ᵀ*Bᵀ := by
    simpa only [Matrix.transpose_mul] using congrArg Matrix.transpose ft
  have right : A*Pᵀ=A := by
    simp only [A,numerator,forward_cons,Matrix.transpose_mul,Matrix.neg_mul,neg_inj,
      Matrix.mul_assoc]
    rw [←Matrix.mul_assoc (c.forward c.atY)ᵀ Bᵀ Pᵀ,ht]
  have left := congrArg Matrix.transpose right
  simp only [Matrix.transpose_mul,Matrix.transpose_transpose,show Aᵀ=A from sym.eq] at left
  exact symmetric_projector c.left.upper sym left

theorem lower_native (l : List K) (c : K) (r : List K) (frame : c.right.toFrame.Valid)
    (sym : (numerator (l++[c]) r c.right c.atY).IsSymm) :
    let A := numerator (l++[c]) r c.right c.atY
    A=A 2 2 • poleSquare (nativeColumn c.right.lower) := by
  let P := nativeProjector c.right.lower
  let B := c.right.inv
  let A := numerator (l++[c]) r c.right c.atY
  have block : B*c.backward c.atY=P*(B*c.left.block c.left.upper 0) := by
    simp only [B,P,nativeProjector,Corner.backward,Frame.adj,sub_self,←Matrix.mul_assoc,frame.2,Matrix.one_mul]
  have ft : P*(B*c.backward c.atY)=B*c.backward c.atY := by
    rw [block,←Matrix.mul_assoc,show P*P=P from projector_square _]
  have left : P*A=A := by
    simp only [A,numerator,backward_append,backward_cons,backward_nil,Matrix.one_mul,
      Matrix.mul_neg,neg_inj,←Matrix.mul_assoc]
    change ((((P*B*c.backward c.atY)*_)*_)*_)*_=_
    rw [Matrix.mul_assoc P,ft]
  exact symmetric_projector c.right.lower sym left

theorem upper_residue (l : List K) (c : K) (r : List K) (frame : c.left.toFrame.Valid)
    (sym : (numerator l (c::r) c.left c.atY).IsSymm) :
    (poleFactors (l++r) c.atY)⁻¹ • numerator l (c::r) c.left c.atY =
      (2*leftResidue l c r) • poleSquare (nativeColumn c.left.upper) := by
  rw [upper_native l c r frame sym,smul_smul]
  congr 1
  simp [leftResidue,div_eq_mul_inv,mul_comm]
  ring

theorem lower_residue (l : List K) (c : K) (r : List K) (frame : c.right.toFrame.Valid)
    (sym : (numerator (l++[c]) r c.right c.atY).IsSymm) :
    (poleFactors (l++r) c.atY)⁻¹ • numerator (l++[c]) r c.right c.atY =
      (2*rightResidue l c r) • poleSquare (nativeColumn c.right.lower) := by
  rw [lower_native l c r frame sym,smul_smul]
  congr 1
  simp [rightResidue,div_eq_mul_inv,mul_comm]
  ring

#print axioms upper_residue
#print axioms lower_residue
end
end VacuumBlackHoles.GeneralTransfer
