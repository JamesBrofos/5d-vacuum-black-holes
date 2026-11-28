import VacuumBlackHoles.RingExteriorSpinMoment
import VacuumBlackHoles.RingTimeJumpFactor

/-! Signed second coefficients of the two native exterior time–axis
entries, in the original left and right frames. -/
namespace VacuumBlackHoles.GeneralTransfer
noncomputable section
open SameSide Matrix Finset Filter Polynomial
open scoped Matrix Topology

def leftSpinPoly (d : Data) := padded [] [] d.corners d.L d.L 0 2
def rightSpinPoly (d : Data) := padded d.corners [] [] d.right d.right 2 0

private theorem spin_jumps (d : Data) (h : Signed d) :
    d.totalJump 2 0= -d.j2 ∧ d.totalJump 1 0= -d.j1 := by
  have axis (i : Fin 3) (xs : List R) (normal : ∀a∈xs,Chain.NormalAxis a) :
      (xs.map forwardJump).sum i 0=0 := by
    induction xs with
    | nil => simp
    | cons a xs ih =>
      have n := normal a (.head _)
      simp [Chain.TimeJump.jump_rank,Matrix.vecMulVec,Chain.TimeJump.generator,n.frame.inv_lower.2,
        ih (fun b hb => normal b (.tail _ hb))]
  have lhs := fun i => axis i d.leftAxes (fun a ha=>h.axes a (List.mem_append_left _ ha))
  have rhs := fun i => axis i d.rightAxes (fun a ha=>h.axes a (List.mem_append_right _ ha))
  simp only [Data.totalJump,Data.finite,List.map_append,List.sum_append,List.map_cons,List.sum_cons,Matrix.add_apply,
    lhs,rhs,add_zero,zero_add]
  constructor <;> simp [forwardJump,Chain.jump,Chain.jumpCore,Data.H,Data.charges,SameSide.Data.horizon,SameSide.Data.h]

private theorem mixed_exterior_forms (d : Data) (h : Signed d) (y : ℝ) (off : y∉d.nodes) :
    fraction d.nodes (leftSpinPoly d) y= -collectedF 0 d.finite y 2 0/y ∧
    fraction d.nodes (rightSpinPoly d) y= -collectedB 0 d.finite y 1 0/(y-d.Z) := by
  rw [leftSpinPoly,rightSpinPoly,outside_mixed d h [] [] d.corners d.L d.L 0 2 rfl off,
    outside_mixed d h d.corners [] [] d.right d.right 2 0 (by simp) off]
  have f : mixed [] d.corners d.L d.L y 0 2=forward d.corners y 2 0 := by
    unfold mixed
    rw [show backward [] y=1 by simp [backward]]
    generalize forward d.corners y=Q
    simp [paired,Data.L,leftRod,central,infinityForm,Matrix.mul_apply,Fin.sum_univ_three]
  have b : mixed d.corners [] d.right d.right y 2 0=backward d.corners y 1 0 := by
    unfold mixed
    rw [show forward [] y=1 by simp [forward]]
    generalize backward d.corners y=Q
    simp [paired,Data.right,central,infinityForm,Matrix.mul_apply,Matrix.vecMul_apply_eq_sum,Fin.sum_univ_three]
  rw [f,b,Data.corners,forward_collected,backward_collected]
  generalize collectedF 0 d.finite y=F
  generalize collectedB 0 d.finite y=B
  constructor <;> simp [Data.L,Data.right,leftRod,Frame.block,Frame.adj,core,adjCore,Data.Z,
    Matrix.mul_apply,Matrix.vecMul_apply_eq_sum,Fin.sum_univ_three,div_eq_mul_inv,mul_comm]

theorem exterior_spin_coefficients (d : Data) (h : Signed d) :
    Tendsto (fun y => y^2*fraction d.nodes (leftSpinPoly d) y) atTop (𝓝 d.j2) ∧
    Tendsto (fun y => y^2*fraction d.nodes (rightSpinPoly d) y) atTop (𝓝 (-d.j1)) := by
  obtain ⟨F,B⟩ := collected_first 0 d.finite (valid_finite d h)
  have f := matrix_elem_limit F 2 0
  have b := matrix_elem_limit B 1 0
  change Tendsto (fun y=>y*(collectedF 0 d.finite y 2 0-(1:M) 2 0)) atTop (𝓝 (d.totalJump 2 0)) at f
  change Tendsto (fun y=>y*(collectedB 0 d.finite y 1 0-(1:M) 1 0)) atTop (𝓝 (-d.totalJump 1 0)) at b
  obtain ⟨left,right⟩ := spin_jumps d h
  simp only [Matrix.one_apply_ne (by decide : (2:Fin 3)≠0),sub_zero,left] at f
  simp only [Matrix.one_apply_ne (by decide : (1:Fin 3)≠0),sub_zero,right,neg_neg] at b
  constructor
  · have lim := f.neg
    rw [neg_neg] at lim
    apply lim.congr'
    filter_upwards [eventually_outside d.nodes,eventually_gt_atTop (0:ℝ)] with y off pos
    rw [(mixed_exterior_forms d h y off).1]
    field_simp [pos.ne']
  · have lim := (kernel_tendsto d.Z).mul b.neg
    rw [one_mul] at lim
    apply lim.congr'
    filter_upwards [eventually_outside d.nodes,eventually_gt_atTop d.Z] with y off gt
    rw [(mixed_exterior_forms d h y off).2]
    field_simp [sub_ne_zero.mpr gt.ne']

theorem exterior_spin_first_moments (d : Data) (h : Signed d) :
    (∑x∈d.nodes,x*nodeResidue d.nodes (fun y=>(leftSpinPoly d).eval y) x)=d.j2 ∧
    (∑x∈d.nodes,x*nodeResidue d.nodes (fun y=>(rightSpinPoly d).eval y) x)= -d.j1 :=
  ⟨(second_moment_of_decay _ _ _ (exterior_spin_coefficients d h).1).2,
    (second_moment_of_decay _ _ _ (exterior_spin_coefficients d h).2).2⟩

#print axioms exterior_spin_first_moments
end
end VacuumBlackHoles.GeneralTransfer
