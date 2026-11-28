import VacuumBlackHoles.RingTimeMeasureMoment

/-! Exact total of the two distance-weighted time measures, for every
mass-normalized signed original matrix datum. -/
namespace VacuumBlackHoles.GeneralTransfer
noncomputable section
open SameSide Matrix Filter
open scoped Matrix Topology

private theorem one_factor_cancel (a : R) (valid : a.toFrame.Valid) (z y : ℝ)
    (lo : y-z≠0) (hi : y-(z+a.length)≠0) :
    upperFactor z a y*lowerFactor z a y=1 := by
  simp only [upperFactor,lowerFactor,Matrix.smul_mul,Matrix.mul_smul,smul_smul,Matrix.mul_assoc]
  rw [←Matrix.mul_assoc (a.adj a.upper _) (a.block a.upper _),Frame.adj_block valid,
    Matrix.smul_mul,Matrix.one_mul,Matrix.mul_smul,Frame.block_adj valid,smul_smul,smul_smul]
  have scalar : (y-z)⁻¹*(y-(z+a.length))⁻¹*(y-(z+a.length))*(y-z)=1 := by field_simp
  rw [scalar,one_smul]

private theorem collected_cancel (z : ℝ) (xs : List R)
    (valid : ∀ a∈xs,a.toFrame.Valid) :
    ∀ᶠ y in atTop, collectedF z xs y*collectedB z xs y=1 := by
  induction xs generalizing z with
  | nil => simp [collectedF,collectedB]
  | cons a xs ih =>
    filter_upwards [ih (z+a.length) (fun b hb => valid b (.tail _ hb)),
      eventually_gt_atTop z,eventually_gt_atTop (z+a.length)] with y tail lo hi
    simp only [collectedF,collectedB,Matrix.mul_assoc]
    rw [←Matrix.mul_assoc (collectedF _ _ _) (collectedB _ _ _),tail,Matrix.one_mul]
    exact one_factor_cancel a (valid a (.head _)) z y (sub_ne_zero.mpr lo.ne') (sub_ne_zero.mpr hi.ne')

private theorem exterior_entries (d : Data) (h : Signed d) {y : ℝ} (hy : y∉d.nodes)
    (lo : y≠0) (hi : y-d.Z≠0) :
    fraction d.nodes (leftTimePoly d) y = collectedF 0 d.finite y 0 0 -
      d.totalJump 0 2/y*collectedF 0 d.finite y 2 0 ∧
    fraction d.nodes (rightTimePoly d) y = collectedB 0 d.finite y 0 0 +
      d.totalJump 0 1/(y-d.Z)*collectedB 0 d.finite y 1 0 := by
  rw [(time_fractions d h hy).1,(time_fractions d h hy).2,Data.corners,forward_collected,backward_collected]
  generalize collectedF 0 d.finite y=T
  generalize collectedB 0 d.finite y=S
  change y-Chain.lastY 0 d.finite≠0 at hi
  constructor <;> simp [Data.L,Data.right,leftRod,Frame.block,Frame.adj,core,adjCore,Data.Z,
    Matrix.mul_apply,Matrix.vecMul_apply_eq_sum,Fin.sum_univ_three] <;> field_simp [lo,hi] <;> ring

private theorem total_time_limit (d : Data) (h : Signed d) :
    Tendsto (fun y => y^2*(fraction d.nodes (leftTimePoly d) y+fraction d.nodes (rightTimePoly d) y-2))
      atTop (𝓝 1) := by
  let T := collectedF 0 d.finite
  let S := collectedB 0 d.finite
  let J := d.totalJump
  have f := (collected_first 0 d.finite (valid_finite d h)).1
  have b := (collected_first 0 d.finite (valid_finite d h)).2
  change Tendsto (fun y => y • (T y-1)) atTop (𝓝 J) at f
  change Tendsto (fun y => y • (S y-1)) atTop (𝓝 (-J)) at b
  have neg : Tendsto (fun y => y • (1-S y)) atTop (𝓝 J) := by
    simpa only [←smul_neg,neg_sub,neg_neg] using b.neg
  have co : Tendsto (fun y => y^2*(T y 0 0+S y 0 0-2)) atTop (𝓝 ((J*J) 0 0)) := by
    apply (matrix_elem_limit (f.mul neg) 0 0).congr'
    filter_upwards [collected_cancel 0 d.finite (fun a ha => (valid_finite d h a ha).1)] with y eq
    change T y*S y=1 at eq
    have xy : (T y-1)*(1-S y)=T y+S y-1-1 := by rw [sub_mul,mul_sub,Matrix.mul_one,eq,Matrix.one_mul]; abel
    simp only [Matrix.smul_mul,Matrix.mul_smul,xy,Matrix.smul_apply,smul_eq_mul,
      Matrix.sub_apply,Matrix.add_apply,Matrix.one_apply_eq]
    ring
  have t20 := matrix_elem_limit f 2 0
  have s10 := matrix_elem_limit b 1 0
  change Tendsto (fun y => y*(T y 2 0-(1:M) 2 0)) atTop (𝓝 (J 2 0)) at t20
  change Tendsto (fun y => y*(S y 1 0-(1:M) 1 0)) atTop (𝓝 (-J 1 0)) at s10
  simp only [Matrix.one_apply_ne (by decide : (2:Fin 3)≠0),sub_zero] at t20
  simp only [Matrix.one_apply_ne (by decide : (1:Fin 3)≠0),sub_zero] at s10
  have lim := (co.sub (t20.const_mul (J 0 2))).add (((kernel_tendsto d.Z).mul s10).const_mul (J 0 1))
  have one : (J*J) 0 0-J 0 2*J 2 0+J 0 1*(1*(-J 1 0))=1 := by
    simp [Matrix.mul_apply,Fin.sum_univ_three,J,jump_mass d h]
  rw [one] at lim
  apply lim.congr'
  filter_upwards [eventually_outside d.nodes,eventually_gt_atTop (0:ℝ),eventually_gt_atTop d.Z]
    with y absent lo hi
  obtain ⟨l,r⟩ := exterior_entries d h absent lo.ne' (sub_ne_zero.mpr hi.ne')
  rw [l,r]
  dsimp only [T,S,J]
  field_simp [lo.ne',sub_ne_zero.mpr hi.ne']
  ring

theorem total_time_budget (d : Data) (h : Signed d) : leftBudget d+rightBudget d=1-d.h := by
  have eq := tendsto_nhds_unique (time_measure_limit d h) (total_time_limit d h)
  linarith

theorem horizon_length_le_one (d : Data) (h : Signed d) : d.h≤1 := by
  linarith [(budgets_nonneg d h).1,(budgets_nonneg d h).2,total_time_budget d h]

#print axioms total_time_budget
#print axioms horizon_length_le_one
end
end VacuumBlackHoles.GeneralTransfer
