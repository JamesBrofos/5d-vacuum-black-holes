import VacuumBlackHoles.GeneralGramMixedEntries
import VacuumBlackHoles.GeneralTransferMoments

/-! First native moments for the horizon generator and the axial rows.
The time component of the generator is retained in each single-row limit
and its product with the opposite row still decays by an extra power. -/
namespace VacuumBlackHoles.GeneralTransfer.HorizonInfinity
noncomputable section
open SameSide Matrix Filter
open scoped Matrix Topology

structure LeftFrameLimit (f : ℝ→V) (t m n : ℝ) : Prop where
  time : Tendsto (fun y=>y*f y 0) atTop (𝓝 (-t))
  first : Tendsto (fun y=>y*f y 1) atTop (𝓝 (-m))
  second : Tendsto (fun y=>f y 2) atTop (𝓝 n)
structure RightFrameLimit (f : ℝ→V) (t m n : ℝ) : Prop where
  time : Tendsto (fun y=>y*f y 0) atTop (𝓝 (-t))
  first : Tendsto (fun y=>f y 1) atTop (𝓝 m)
  second : Tendsto (fun y=>y*f y 2) atTop (𝓝 (-n))

theorem valid_left_limit (d : Data) (xs : List R) (a : R) (frame : a.toFrame.Valid)
    (valid : ∀ b∈xs,b.toFrame.Valid ∧ b.lower=(0,0)) :
    LeftFrameLimit (leftRow (junctions 0 d.L (xs++[a])) a 2) (a.inv 2 0) (a.inv 2 1) (a.inv 2 2) := by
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
    simpa only [leftRow,F,z,sub_zero] using native_left_row 0 d.L xs a y frame i
  have t (y : ℝ) : y*leftRow (junctions 0 d.L (xs++[a])) a 2 y 0=y/(y-z)*(-F y 2 0) := by
    rw [form];simp [Data.L,leftRod,Frame.block,core,Matrix.mul_apply,Fin.sum_univ_three,div_eq_mul_inv];ring
  have m (y : ℝ) : y*leftRow (junctions 0 d.L (xs++[a])) a 2 y 1=y/(y-z)*(-F y 2 1) := by
    rw [form];simp [Data.L,leftRod,Frame.block,core,Matrix.mul_apply,Fin.sum_univ_three,div_eq_mul_inv];ring
  have n (y : ℝ) : leftRow (junctions 0 d.L (xs++[a])) a 2 y 2=
      (y-z)⁻¹*(F y 2 0*b+F y 2 1*x)+y/(y-z)*F y 2 2 := by
    rw [form];simp [Data.L,leftRod,Frame.block,core,Matrix.mul_apply,Fin.sum_univ_three,b,x,div_eq_mul_inv];ring
  constructor
  · simp only [t];simpa only [one_mul] using (kernel_tendsto z).mul u.neg
  · simp only [m];simpa only [one_mul] using (kernel_tendsto z).mul v.neg
  · simp only [n];simpa using ((reciprocal_tendsto z).mul ((u.mul_const b).add (v.mul_const x))).add
      ((kernel_tendsto z).mul w)

theorem valid_right_limit (d : Data) (z : ℝ) (a : R) (xs : List R) (frame : a.toFrame.Valid)
    (valid : ∀ b∈xs,b.toFrame.Valid ∧ b.lower=(0,0)) :
    RightFrameLimit (rightRow (junctions z a (xs++[d.right])) a 2) (a.inv 2 0) (a.inv 2 1) (a.inv 2 2) := by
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
    native_right_row z a xs d.right y frame i
  have t (y : ℝ) : y*rightRow (junctions z a (xs++[d.right])) a 2 y 0=y/(y-z)*(-F y 2 0) := by
    rw [form];simp [Data.right,Frame.block,core,Matrix.mul_apply,Fin.sum_univ_three,div_eq_mul_inv];ring
  have n (y : ℝ) : y*rightRow (junctions z a (xs++[d.right])) a 2 y 2=y/(y-z)*(-F y 2 2) := by
    rw [form];simp [Data.right,Frame.block,core,Matrix.mul_apply,Fin.sum_univ_three,div_eq_mul_inv];ring
  have m (y : ℝ) : rightRow (junctions z a (xs++[d.right])) a 2 y 1=
      (y-z)⁻¹*(F y 2 0*b+F y 2 2*x-F y 2 1*last)+y/(y-z)*F y 2 1 := by
    rw [form];simp [Data.right,Frame.block,core,Matrix.mul_apply,Fin.sum_univ_three,b,x,div_eq_mul_inv];ring
  constructor
  · simp only [t];simpa only [one_mul] using (kernel_tendsto z).mul u.neg
  · simp only [m];simpa using ((reciprocal_tendsto z).mul
      (((u.mul_const b).add (w.mul_const x)).sub (v.mul_const last))).add ((kernel_tendsto z).mul v)
  · simp only [n];simpa only [one_mul] using (kernel_tendsto z).mul w.neg

theorem scaled_pair {l r : List K} {a b : R} {i j : Fin 3} {u m n v p q : ℝ}
    (L : LeftFrameLimit (leftRow l a i) u m n) (R' : RightFrameLimit (rightRow r b j) v p q) :
    Tendsto (fun y=>y*mixed l r a b y i j) atTop (𝓝 (m*p-n*q)) := by
  have lim := ((L.time.mul (unscale _ _ R'.time)).sub (L.first.mul R'.first)).add (L.second.mul R'.second)
  rw [show -u*0- -m*p+n*(-q)=m*p-n*q by ring] at lim
  exact lim.congr (fun y=>by rw [mixed_row_entry];ring)

end
end VacuumBlackHoles.GeneralTransfer.HorizonInfinity
