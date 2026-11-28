import VacuumBlackHoles.GeneralTransferCollected
import VacuumBlackHoles.GeneralTransferPartial

/-! First two native row asymptotics for any raw finite prefix or suffix.
The product of an earlier and a later axial row has coefficient mᵢmⱼ−nᵢnⱼ. -/
namespace VacuumBlackHoles.GeneralTransfer
noncomputable section
open SameSide Matrix Filter
open scoped Matrix Topology

def leftRow (l : List K) (a : R) (i : Fin 3) (y : ℝ) : V := (a.inv*backward l y) i
def rightRow (r : List K) (a : R) (i : Fin 3) (y : ℝ) : V := (a.inv*forward r y) i

structure LeftLimit (f : ℝ → V) (m n : ℝ) : Prop where
  time : Tendsto (fun y => y*f y 0) atTop (𝓝 0)
  first : Tendsto (fun y => y*f y 1) atTop (𝓝 (-m))
  second : Tendsto (fun y => f y 2) atTop (𝓝 n)

structure RightLimit (f : ℝ → V) (m n : ℝ) : Prop where
  time : Tendsto (fun y => y*f y 0) atTop (𝓝 0)
  first : Tendsto (fun y => f y 1) atTop (𝓝 m)
  second : Tendsto (fun y => y*f y 2) atTop (𝓝 (-n))

theorem unscale (f : ℝ→ℝ) (m : ℝ) (h : Tendsto (fun y => y*f y) atTop (𝓝 m)) :
    Tendsto f atTop (𝓝 0) := by
  have lim := (tendsto_inv_atTop_zero (𝕜:=ℝ)).mul h
  rw [zero_mul] at lim
  apply lim.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with y hy
  simp [hy.ne']

theorem matrix_elem_limit {T : ℝ→M} {A : M} (h : Tendsto T atTop (𝓝 A)) (i j : Fin 3) :
    Tendsto (fun y => T y i j) atTop (𝓝 (A i j)) := by
  have ev : Continuous (fun A : M => A i j) := (continuous_apply j).comp (continuous_apply i)
  exact ev.continuousAt.tendsto.comp h

theorem left_exterior_axis (d : Data) : LeftLimit (leftRow [] d.L 2) 0 1 := by
  constructor <;> simp [leftRow,backward,Data.L,leftRod]

theorem right_exterior_axis (d : Data) : RightLimit (rightRow [] d.right 2) 1 0 := by
  constructor <;> simp [rightRow,forward,Data.right]

theorem left_axis_limit (d : Data) (xs : List R) (a : R) (ax : Axial a.toFrame)
    (valid : ∀ b∈xs,b.toFrame.Valid ∧ b.lower=(0,0)) :
    LeftLimit (leftRow (junctions 0 d.L (xs++[a])) a 2) (a.inv 2 1) (a.inv 2 2) := by
  let F := fun y => a.inv*collectedB 0 xs y
  let z := Chain.lastY 0 xs
  let b := d.totalJump 0 2
  let x := d.totalJump 1 2
  have Fct : Tendsto F atTop (𝓝 a.inv) := by
    simpa [F] using ((tendsto_const_nhds (x:=a.inv)).mul (collected_limits 0 xs valid).2)
  have u := matrix_elem_limit Fct 2 0
  have v := matrix_elem_limit Fct 2 1
  have w := matrix_elem_limit Fct 2 2
  have form (y : ℝ) (i : Fin 3) : leftRow (junctions 0 d.L (xs++[a])) a 2 y i =
      (y-z)⁻¹*(F y*d.L.block d.L.upper y) 2 i := by
    simpa only [leftRow,F,z,sub_zero] using native_left_row 0 d.L xs a y ax.valid i
  have t (y : ℝ) : y*leftRow (junctions 0 d.L (xs++[a])) a 2 y 0=y/(y-z)*(-F y 2 0) := by
    rw [form];simp [Data.L,leftRod,Frame.block,core,Matrix.mul_apply,Fin.sum_univ_three,div_eq_mul_inv];ring
  have m (y : ℝ) : y*leftRow (junctions 0 d.L (xs++[a])) a 2 y 1=y/(y-z)*(-F y 2 1) := by
    rw [form];simp [Data.L,leftRod,Frame.block,core,Matrix.mul_apply,Fin.sum_univ_three,div_eq_mul_inv];ring
  have n (y : ℝ) : leftRow (junctions 0 d.L (xs++[a])) a 2 y 2=
      (y-z)⁻¹*(F y 2 0*b+F y 2 1*x)+y/(y-z)*F y 2 2 := by
    rw [form];simp [Data.L,leftRod,Frame.block,core,Matrix.mul_apply,Fin.sum_univ_three,b,x,div_eq_mul_inv];ring
  constructor
  · simp only [t];simpa only [ax.inv_lower.2,neg_zero,mul_zero] using (kernel_tendsto z).mul u.neg
  · simp only [m];simpa only [one_mul] using (kernel_tendsto z).mul v.neg
  · simp only [n];simpa using ((reciprocal_tendsto z).mul ((u.mul_const b).add (v.mul_const x))).add
      ((kernel_tendsto z).mul w)

theorem right_axis_limit (d : Data) (z : ℝ) (a : R) (xs : List R) (ax : Axial a.toFrame)
    (valid : ∀ b∈xs,b.toFrame.Valid ∧ b.lower=(0,0)) :
    RightLimit (rightRow (junctions z a (xs++[d.right])) a 2) (a.inv 2 1) (a.inv 2 2) := by
  let F := fun y => a.inv*collectedF z xs y
  let last := Chain.lastY z xs
  let b := -d.totalJump 0 1
  let x := -d.totalJump 2 1
  have Fct : Tendsto F atTop (𝓝 a.inv) := by
    simpa [F] using ((tendsto_const_nhds (x:=a.inv)).mul (collected_limits z xs valid).1)
  have u := matrix_elem_limit Fct 2 0
  have v := matrix_elem_limit Fct 2 1
  have w := matrix_elem_limit Fct 2 2
  have form (y : ℝ) (i : Fin 3) : rightRow (junctions z a (xs++[d.right])) a 2 y i=
      (y-z)⁻¹*(F y*d.right.block d.right.lower (y-last)) 2 i :=
    native_right_row z a xs d.right y ax.valid i
  have t (y : ℝ) : y*rightRow (junctions z a (xs++[d.right])) a 2 y 0=y/(y-z)*(-F y 2 0) := by
    rw [form];simp [Data.right,Frame.block,core,Matrix.mul_apply,Fin.sum_univ_three,div_eq_mul_inv];ring
  have n (y : ℝ) : y*rightRow (junctions z a (xs++[d.right])) a 2 y 2=y/(y-z)*(-F y 2 2) := by
    rw [form];simp [Data.right,Frame.block,core,Matrix.mul_apply,Fin.sum_univ_three,div_eq_mul_inv];ring
  have m (y : ℝ) : rightRow (junctions z a (xs++[d.right])) a 2 y 1=
      (y-z)⁻¹*(F y 2 0*b+F y 2 2*x-F y 2 1*last)+y/(y-z)*F y 2 1 := by
    rw [form];simp [Data.right,Frame.block,core,Matrix.mul_apply,Fin.sum_univ_three,b,x,div_eq_mul_inv];ring
  constructor
  · simp only [t];simpa only [ax.inv_lower.2,neg_zero,mul_zero] using (kernel_tendsto z).mul u.neg
  · simp only [m];simpa using ((reciprocal_tendsto z).mul
      (((u.mul_const b).add (w.mul_const x)).sub (v.mul_const last))).add ((kernel_tendsto z).mul v)
  · simp only [n];simpa only [one_mul] using (kernel_tendsto z).mul w.neg

theorem mixed_row_entry (l r : List K) (a b : R) (i j : Fin 3) (y : ℝ) :
    mixed l r a b y i j=leftRow l a i y 0*rightRow r b j y 0-
      leftRow l a i y 1*rightRow r b j y 1+leftRow l a i y 2*rightRow r b j y 2 := by
  simp [mixed,paired,central,infinityForm,leftRow,rightRow,Matrix.mul_apply,Fin.sum_univ_three]
  ring

theorem axial_scaled (l r : List K) (a b : R) (i j : Fin 3) (m n s t : ℝ)
    (hl : LeftLimit (leftRow l a i) m n) (hr : RightLimit (rightRow r b j) s t) :
    Tendsto (fun y => y*mixed l r a b y i j) atTop (𝓝 (m*s-n*t)) := by
  have lim := ((hl.time.mul (unscale _ _ hr.time)).sub (hl.first.mul hr.first)).add (hl.second.mul hr.second)
  rw [show 0*0- -m*s+n*(-t)=m*s-n*t from by ring] at lim
  exact lim.congr (fun y => by rw [mixed_row_entry];ring)

theorem left_time_axial_scaled (d : Data) (r : List K) (b : R) (j : Fin 3) (s t : ℝ)
    (hr : RightLimit (rightRow r b j) s t) :
    Tendsto (fun y => y*mixed [] r d.L b y 0 j) atTop (𝓝 0) := by
  simpa [mixed_row_entry,leftRow,backward,Data.L,leftRod] using hr.time

theorem right_time_axial_scaled (d : Data) (l : List K) (a : R) (i : Fin 3) (m n : ℝ)
    (hl : LeftLimit (leftRow l a i) m n) :
    Tendsto (fun y => y*mixed l [] a d.right y i 0) atTop (𝓝 0) := by
  simpa [mixed_row_entry,rightRow,forward,Data.right] using hl.time

#print axioms left_axis_limit
#print axioms right_axis_limit
#print axioms axial_scaled
end
end VacuumBlackHoles.GeneralTransfer
