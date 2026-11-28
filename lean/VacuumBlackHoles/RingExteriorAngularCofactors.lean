import VacuumBlackHoles.GeneralTransferDet
import VacuumBlackHoles.GeneralTransferInversePoles
import VacuumBlackHoles.RingReturningHorizonBound

/-! The two native exterior spectral forms are cofactor-dual at every
non-node. This statement has no restrictions on either list of rods. -/
namespace VacuumBlackHoles.GeneralTransfer.ExteriorDual
noncomputable section
open SameSide Matrix
open scoped Matrix

def leftForm (d : GeneralTransfer.Data) (y : ℝ) := mixed [] d.corners d.L d.L y
def rightForm (d : GeneralTransfer.Data) (y : ℝ) := mixed d.corners [] d.right d.right y

theorem exterior_forms (d : GeneralTransfer.Data) (h : Signed d) {y : ℝ} (hy : y∉d.nodes) :
    let F := leftForm d y
    let R := rightForm d y
    F.IsSymm ∧ F.det= -1 ∧ F⁻¹ 1 1=R 2 2 ∧ F⁻¹ 0 1= -R 0 2 ∧ F⁻¹ 0 0=R 0 0 := by
  have nz := Chain.poleFactors_ne (by simpa only [GeneralTransfer.Data.nodes,List.mem_toFinset] using hy)
  have sym := numerator_symmetric [] d.corners d.L y (by simp) (by simpa only [List.nil_append,GeneralTransfer.Data.spectral] using h.symmetry)
  have fs : (leftForm d y).IsSymm := by rw [leftForm,mixed_diagonal];exact sym.smul _
  have dt := same_rod_det [] d.corners d.L y (by simp [GeneralTransfer.Data.L,leftRod]) (by simp) (all_valid d h)
    (by simp) nz
  have ctrans : centralᵀ=central := by ext i j;fin_cases i <;> fin_cases j <;> rfl
  have fwd : leftForm d y=forward d.corners y*central := by
    have eq := fs.eq.symm
    conv_rhs at eq => simp only [leftForm,mixed,paired,backward,List.nil_append,backward_nil,poleFactors_nil,
      inv_one,one_smul,Matrix.mul_one,Matrix.transpose_mul,Matrix.transpose_transpose,ctrans]
    simpa only [GeneralTransfer.Data.L,leftRod,Matrix.one_mul,Matrix.mul_one,Matrix.transpose_one] using eq
  have finv : (leftForm d y)⁻¹=central*backward d.corners y := by
    apply Matrix.inv_eq_right_inv
    rw [fwd,←Matrix.mul_assoc,Matrix.mul_assoc _ central central,central_square,Matrix.mul_one]
    exact (inverses _ _ (all_valid d h) nz).1
  refine ⟨fs,dt,?_,?_,?_⟩ <;> rw [finv] <;>
    simp only [rightForm,mixed,paired,forward,forward_nil,poleFactors_nil,inv_one,one_smul,Matrix.mul_one] <;>
    generalize backward d.corners y=B <;>
    simp [central,infinityForm,GeneralTransfer.Data.right,Matrix.mul_apply,Fin.sum_univ_three,Matrix.vecMul,dotProduct]

/-- The cofactor identities for the linear combination
u = (F₀₀ + ωF₀₁)L − F₀₂(time + ωR). -/
theorem cofactor_readings (F : M) (ω : ℝ) (sym : F.IsSymm) (det : F.det= -1) :
    let a := F 0 0+ω*F 0 1
    let b := F 0 2
    let R := F⁻¹
    let mixed := a*F 2 2-b*(F 2 0+ω*F 2 1)
    let self := a^2*F 2 2-2*a*b*(F 2 0+ω*F 2 1)+b^2*(F 0 0+2*ω*F 0 1+ω^2*F 1 1)
    F 0 0*F 2 2=b^2-R 1 1 ∧ mixed= -R 1 1+ω*R 0 1 ∧
      self=ω^2-F 0 0*(R 1 1-2*ω*R 0 1+ω^2*R 0 0) := by
  have full : F⁻¹= -F.adjugate := by
    rw [Matrix.inv_def,det]
    norm_num
  have f (i j : Fin 3) : F j i=F i j := congrFun (congrFun sym.eq i) j
  dsimp only
  rw [full]
  simp only [Matrix.neg_apply,Matrix.adjugate_fin_three]
  simp [Matrix.det_fin_three,f 0 1,f 0 2,f 1 2] at det ⊢
  constructor
  · ring
  constructor
  · ring
  · linear_combination -ω^2*det

#print axioms exterior_forms
#print axioms cofactor_readings
end
end VacuumBlackHoles.GeneralTransfer.ExteriorDual
