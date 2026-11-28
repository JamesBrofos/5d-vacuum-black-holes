import VacuumBlackHoles.RingHorizonInfinity
import VacuumBlackHoles.GeneralTransferMass

/-! After its leading constant spatial component is removed, each native
axial row has a finite first correction. Both physical exteriors may be
used as the reference for a common asymptotic period relation. -/
namespace VacuumBlackHoles.GeneralTransfer.SpatialMoment
noncomputable section
open Matrix SameSide Filter
open scoped Matrix Topology

private theorem first_entry {F : ℝ→M} {J : M} (A : M)
    (jet : Tendsto (fun y=>y • (F y-1)) atTop (𝓝 J)) (i j : Fin 3) :
    Tendsto (fun y=>y*((A*F y) i j-A i j)) atTop (𝓝 ((A*J) i j)):=by
  have eq:=matrix_elem_limit ((tendsto_const_nhds (x:=A)).mul jet) i j
  simpa only [Matrix.mul_smul,mul_sub,Matrix.mul_one,Matrix.smul_apply,smul_eq_mul,Matrix.sub_apply] using eq

theorem left_correction (d : Data) (xs : List R) (a : R) (ax : Axial a.toFrame)
    (valid : ∀ b∈xs,b.toFrame.Valid ∧ b.lower=(0,0)) :
    ∃ k : ℝ,Tendsto (fun y=>y*(leftRow (junctions 0 d.L (xs++[a])) a 2 y 2-a.inv 2 2)) atTop (𝓝 k):=by
  let F:=fun y=>a.inv*collectedB 0 xs y
  let z:=Chain.lastY 0 xs
  let b:=d.totalJump 0 2
  let q:=d.totalJump 1 2
  have Fct : Tendsto F atTop (𝓝 a.inv):=by
    simpa [F] using (tendsto_const_nhds (x:=a.inv)).mul (collected_limits 0 xs valid).2
  have corr:=first_entry a.inv (collected_first 0 xs valid).2 2 2
  have loc:=(((matrix_elem_limit Fct 2 0).mul_const b).add ((matrix_elem_limit Fct 2 1).mul_const q)).add corr
  have fin:=(kernel_tendsto z).mul (loc.add_const (z*a.inv 2 2))
  refine ⟨_,fin.congr' ?_⟩
  filter_upwards [eventually_gt_atTop z] with y hy
  have src:=native_left_row 0 d.L xs a y ax.valid 2
  change (y/(y-z))*(F y 2 0*b+F y 2 1*q+y*(F y 2 2-a.inv 2 2)+z*a.inv 2 2)=y*(_-a.inv 2 2)
  unfold leftRow
  rw [src]
  change _=y*((y-z)⁻¹*((F y)*d.L.block d.L.upper (y-0)) 2 2-a.inv 2 2)
  have val : (F y*d.L.block d.L.upper (y-0)) 2 2=F y 2 0*b+F y 2 1*q+F y 2 2*y:=by
    simp [Data.L,leftRod,Frame.block,core,b,q,Matrix.mul_apply,Fin.sum_univ_three]
  rw [val]
  field_simp [(sub_pos.mpr hy).ne'];ring

theorem right_correction (d : Data) (z : ℝ) (a : R) (xs : List R) (ax : Axial a.toFrame)
    (valid : ∀ b∈xs,b.toFrame.Valid ∧ b.lower=(0,0)) :
    ∃ k : ℝ,Tendsto (fun y=>y*(rightRow (junctions z a (xs++[d.right])) a 2 y 1-a.inv 2 1)) atTop (𝓝 k):=by
  let F:=fun y=>a.inv*collectedF z xs y
  let t:=Chain.lastY z xs
  let b:= -d.totalJump 0 1
  let q:= -d.totalJump 2 1
  have Fct : Tendsto F atTop (𝓝 a.inv):=by
    simpa [F] using (tendsto_const_nhds (x:=a.inv)).mul (collected_limits z xs valid).1
  have corr:=first_entry a.inv (collected_first z xs valid).1 2 1
  have loc:=((((matrix_elem_limit Fct 2 0).mul_const b).add ((matrix_elem_limit Fct 2 2).mul_const q)).sub
    ((matrix_elem_limit Fct 2 1).mul_const t)).add corr
  have fin:=(kernel_tendsto z).mul (loc.add_const (z*a.inv 2 1))
  refine ⟨_,fin.congr' ?_⟩
  filter_upwards [eventually_gt_atTop z] with y hy
  have src:=native_right_row z a xs d.right y ax.valid 1
  change (y/(y-z))*(F y 2 0*b+F y 2 2*q-F y 2 1*t+y*(F y 2 1-a.inv 2 1)+z*a.inv 2 1)=y*(_-a.inv 2 1)
  unfold rightRow
  rw [src]
  change _=y*((y-z)⁻¹*((F y)*d.right.block d.right.lower (y-t)) 2 1-a.inv 2 1)
  have val : (F y*d.right.block d.right.lower (y-t)) 2 1=F y 2 0*b+F y 2 2*q+F y 2 1*(y-t):=by
    simp [Data.right,Frame.block,core,b,q,Matrix.mul_apply,Fin.sum_univ_three];ring
  rw [val];field_simp [(sub_pos.mpr hy).ne'];ring

#print axioms left_correction
#print axioms right_correction
end
end VacuumBlackHoles.GeneralTransfer.SpatialMoment
