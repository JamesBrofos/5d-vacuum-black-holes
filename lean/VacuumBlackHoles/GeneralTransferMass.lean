import VacuumBlackHoles.GeneralTransferMoments
import VacuumBlackHoles.SameSideChainFactors

/-! The two physical exterior time coefficients from the entire original
normalized transfer. Their masses are +1 and −1 at every rod count. -/
namespace VacuumBlackHoles.GeneralTransfer
noncomputable section
open SameSide Matrix Filter Finset
open scoped Topology Matrix

private theorem product_first (A B : ℝ→M) (u v : M)
    (a : Tendsto (fun y => y • (A y-1)) atTop (𝓝 u))
    (b : Tendsto (fun y => y • (B y-1)) atTop (𝓝 v)) (bb : Tendsto B atTop (𝓝 1)) :
    Tendsto (fun y => y • (A y*B y-1)) atTop (𝓝 (u+v)) := by
  have lim := (a.mul bb).add b
  rw [Matrix.mul_one] at lim
  apply lim.congr
  intro y
  rw [Matrix.smul_mul,←smul_add,sub_mul,Matrix.one_mul]
  congr 1
  abel

theorem factor_first (z : ℝ) (a : R) (valid : a.toFrame.Valid) (gauge : a.lower=(0,0)) :
    Tendsto (fun y => y • (upperFactor z a y-1)) atTop (𝓝 (forwardJump a)) ∧
    Tendsto (fun y => y • (lowerFactor z a y-1)) atTop (𝓝 (-forwardJump a)) := by
  constructor
  · have lim := (kernel_tendsto (z+a.length)).smul (tendsto_const_nhds (x:=forwardJump a))
    rw [one_smul] at lim
    apply lim.congr'
    filter_upwards [eventually_gt_atTop (z+a.length)] with y hy
    simp [upper_factor z a y valid gauge (sub_ne_zero.mpr hy.ne'),smul_smul,div_eq_mul_inv]
  · have lim := (kernel_tendsto z).smul (tendsto_const_nhds (x:=-forwardJump a))
    rw [one_smul] at lim
    apply lim.congr'
    filter_upwards [eventually_gt_atTop z] with y hy
    simp [lower_factor z a y valid gauge (sub_ne_zero.mpr hy.ne'),smul_smul,div_eq_mul_inv]

theorem collected_first (z : ℝ) (xs : List R) (valid : ∀ a∈xs,a.toFrame.Valid ∧ a.lower=(0,0)) :
    Tendsto (fun y => y • (collectedF z xs y-1)) atTop (𝓝 ((xs.map forwardJump).sum)) ∧
    Tendsto (fun y => y • (collectedB z xs y-1)) atTop (𝓝 (-(xs.map forwardJump).sum)) := by
  induction xs generalizing z with
  | nil => simp [collectedF,collectedB]
  | cons a xs ih =>
    have ha := valid a (.head _)
    have ok (b : R) (hb : b∈xs) := valid b (.tail _ hb)
    have u := factor_first z a ha.1 ha.2
    have t := ih (z+a.length) ok
    have tails := collected_limits (z+a.length) xs ok
    have raw := finite_factor_limits z a ha.1 ha.2
    exact ⟨by simpa only [collectedF,List.map_cons,List.sum_cons] using product_first _ _ _ _ u.1 t.1 tails.1,
      by simpa only [collectedB,List.map_cons,List.sum_cons,neg_add_rev] using product_first _ _ _ _ t.2 u.2 raw.2⟩

theorem jump_mass (d : Data) (h : Signed d) : d.totalJump 0 0=1 := by
  have add (xs : List R) : (xs.map forwardJump).sum 0 0=(xs.map fun a => forwardJump a 0 0).sum := by
    induction xs with
    | nil => rfl
    | cons a xs ih => simp [ih]
  have axes (xs : List R) (sub : ∀a∈xs,a∈d.axes) : (xs.map fun a => forwardJump a 0 0).sum=0 := by
    have eq : (xs.map fun a => forwardJump a 0 0)=xs.map (fun _ => (0:ℝ)) := by
      apply List.map_congr_left
      intro a ha;simp [forwardJump,(Chain.frame_coefficients a (h.axes a (sub a ha))).1]
    simp [eq]
  have H : forwardJump d.H 0 0=1 := by
    simp [forwardJump,Chain.jump,Chain.jumpCore,Data.H,SameSide.Data.horizon,SameSide.Data.h,Data.charges]
  rw [Data.totalJump,add,Data.finite,List.map_append,List.sum_append,List.map_cons,List.sum_cons,H,
    axes _ (fun _ ha => List.mem_append_left _ ha),axes _ (fun _ ha => List.mem_append_right _ ha)]
  ring

theorem exterior_time_scaled (d : Data) (h : Signed d) :
    Tendsto (fun y => y*(mixed [] d.corners d.L d.L y 0 0-1)) atTop (𝓝 1) ∧
    Tendsto (fun y => y*(mixed d.corners [] d.right d.right y 0 0-1)) atTop (𝓝 (-1)) := by
  have c := collected_first 0 d.finite (valid_finite d h)
  have lim := collected_limits 0 d.finite (valid_finite d h)
  have f := matrix_elem_limit c.1 0 0
  have b := matrix_elem_limit c.2 0 0
  have tw := matrix_elem_limit lim.1 2 0
  have sw := matrix_elem_limit lim.2 1 0
  change Tendsto (fun y => y*(collectedF 0 d.finite y 0 0-1)) atTop (𝓝 (d.totalJump 0 0)) at f
  change Tendsto (fun y => y*(collectedB 0 d.finite y 0 0-1)) atTop (𝓝 (-d.totalJump 0 0)) at b
  rw [jump_mass d h] at f b
  have lhs (y : ℝ) (nz : y≠0) : y*(mixed [] d.corners d.L d.L y 0 0-1)=
      y*(collectedF 0 d.finite y 0 0-1)-d.totalJump 0 2*collectedF 0 d.finite y 2 0 := by
    rw [mixed_row_entry]
    unfold leftRow rightRow
    rw [Data.corners,forward_collected]
    generalize collectedF 0 d.finite y=T
    simp [backward,Data.right,Data.L,leftRod,Frame.block,Frame.adj,core,adjCore,Matrix.vecMul_apply_eq_sum,Matrix.mul_apply,
      Fin.sum_univ_three]
    field_simp [nz];ring
  have rhs (y : ℝ) (nz : y-d.Z≠0) : y*(mixed d.corners [] d.right d.right y 0 0-1)=
      y*(collectedB 0 d.finite y 0 0-1)-(-d.totalJump 0 1)*(y/(y-d.Z))*collectedB 0 d.finite y 1 0 := by
    rw [mixed_row_entry]
    unfold leftRow rightRow
    rw [Data.corners,backward_collected]
    generalize collectedB 0 d.finite y=T
    change y-Chain.lastY 0 d.finite≠0 at nz
    simp [forward,Data.right,Data.L,leftRod,Frame.block,Frame.adj,core,adjCore,Matrix.vecMul_apply_eq_sum,Matrix.mul_apply,
      Fin.sum_univ_three,Data.Z]
    field_simp [nz];ring
  constructor
  · have res := f.sub (tw.const_mul (d.totalJump 0 2))
    simp only [Matrix.one_apply_ne (by decide : (2:Fin 3)≠0),mul_zero,sub_zero] at res
    exact res.congr' ((eventually_gt_atTop (0:ℝ)).mono (fun y hy => (lhs y hy.ne').symm))
  · have res := b.sub (((kernel_tendsto d.Z).const_mul (-d.totalJump 0 1)).mul sw)
    simp only [Matrix.one_apply_ne (by decide : (1:Fin 3)≠0),mul_zero,sub_zero] at res
    exact res.congr' ((eventually_gt_atTop d.Z).mono (fun y hy => (rhs y (sub_ne_zero.mpr hy.ne')).symm))

theorem left_time_sum (d : Data) (h : Signed d) :
    (∑z∈d.nodes,nodeResidue d.nodes (fun y => (padded [] [] d.corners d.L d.L 0 0).eval y) z)=1 :=
  native_sum d h [] [] d.corners d.L d.L 0 0 rfl 1 1 (exterior_time_scaled d h).1

theorem right_time_sum (d : Data) (h : Signed d) :
    (∑z∈d.nodes,nodeResidue d.nodes (fun y => (padded d.corners [] [] d.right d.right 0 0).eval y) z)= -1 :=
  native_sum d h d.corners [] [] d.right d.right 0 0 (by simp) 1 (-1) (exterior_time_scaled d h).2

#print axioms exterior_time_scaled
#print axioms left_time_sum
#print axioms right_time_sum
end
end VacuumBlackHoles.GeneralTransfer
