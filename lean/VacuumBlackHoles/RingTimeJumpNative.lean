import VacuumBlackHoles.RingTimeJumpInduction

/-! The one-sided time-jump theorem for the original primitive native list. -/
namespace VacuumBlackHoles.GeneralTransfer.OneSided
noncomputable section
open SameSide Matrix PublishedGeometry Chain.TimeJump
open scoped Matrix

theorem right_independent (d : GeneralTransfer.Data) (lat : AdmissibleLattice d) :
    (d.rightAxes++[d.right]).IsChain Independent := by
  obtain ⟨_,rs,_,coords,_,corner⟩ := lat
  let rel (v w : General.Vec) := General.wedge v w≠0
  have smooth := List.isChain_map_of_isChain PrimitiveAxis.vector
    (S:=rel) (fun v w hw => (show rel v.vector w.vector by
      have nz : v.determinant w≠0 := by intro e;simp [e] at hw
      have cast : ((v.determinant w : ℤ):ℝ)≠0 := by exact_mod_cast nz
      simpa [rel,General.wedge,PrimitiveAxis.vector,PrimitiveAxis.determinant] using cast)) corner
  have endRow : direction d.right=rightExterior.vector := by
    funext i;fin_cases i <;> norm_num [direction,Data.right,rightExterior,PrimitiveAxis.vector]
  have axes : (d.rightAxes++[d.right]).map direction=(rs++[rightExterior]).map PrimitiveAxis.vector := by
    simp [coords,endRow]
  rw [←axes] at smooth
  exact List.isChain_of_isChain_map direction (S:=rel) (fun a b ab => ab) smooth

theorem primitive_chain_last_jump (d : GeneralTransfer.Data) (h : Signed d) (lat : AdmissibleLattice d)
    (inner : List R) (last : R) (left : d.leftAxes=[]) (right : d.rightAxes=inner++[last])
    (spin : d.j2=0) :
    let p := chain d inner last
    (1+p.Y-p.h)*last.upper.1=p.alpha*column last 1 ∧ (1+p.S)*p.alpha=d.j1 := by
  let p := chain d inner last
  have smooth := right_independent d lat
  have turn : (p.axes++[p.right]).IsChain Independent := by
    rw [right] at smooth
    have labels : ((inner++[last])++[d.right]).map direction =
        (p.axes++[p.right]).map direction := by simp [p,chain,Chain.Data.axes];rfl
    have pulled := List.isChain_map_of_isChain direction (S:=fun v w => General.wedge v w≠0)
      (fun a b ab => ab) smooth
    rw [labels] at pulled
    exact List.isChain_of_isChain_map direction (S:=fun v w => General.wedge v w≠0) (fun a b ab => ab) pulled
  exact last_time_jump p (signed d h inner last left right) spin turn

/-- In particular these are physical transfer entries, including arbitrary
complement gauges and orientations on every finite axis. -/
theorem primitive_last_time_jump (d : GeneralTransfer.Data) (h : Signed d) (lat : AdmissibleLattice d)
    (inner : List R) (last : R) (left : d.leftAxes=[]) (right : d.rightAxes=inner++[last])
    (spin : d.j2=0) :
    let α := d.totalJump 0 1
    (1+(inner.map Rod.length).sum)*last.upper.1=
      α*(last.length*last.basis 1 2-last.upper.2*last.basis 1 1) ∧
    (1+(d.rightAxes.map Rod.length).sum)*α=d.j1 := by
  let p := chain d inner last
  obtain ⟨jump,rot⟩ := primitive_chain_last_jump d h lat inner last left right spin
  have axis (a : R) (ha : a∈d.rightAxes) := h.axes a (List.mem_append_right d.leftAxes ha)
  have sum (xs : List R) (normals : ∀ a∈xs,Chain.NormalAxis a) :
      (xs.map forwardJump).sum 0 1= -(xs.map fun a => a.inv 2 1*a.upper.1).sum := by
    induction xs with
    | nil => simp
    | cons a xs ih =>
      have n := normals a (.head _)
      simp [jump_rank,Matrix.vecMulVec,generator,time_column a n,ih (fun b hb=>normals b (.tail _ hb)),mul_comm,add_comm]
  have horizon : forwardJump d.H 0 1=d.w1 := by
    simp [forwardJump,Chain.jump,Chain.jumpCore,Data.H,Data.charges,SameSide.Data.horizon,SameSide.Data.h];ring
  have ang : d.totalJump 0 1=p.alpha := by
    simp only [Data.totalJump,Data.finite,left,List.nil_append,List.map_cons,List.sum_cons,Matrix.add_apply,horizon,sum _ axis]
    rw [right];rfl
  have len : p.Y=p.h+(inner.map Rod.length).sum := by
    simp [p,chain,Chain.Data.Y,Chain.Data.preRods,Chain.lastY_value,Chain.Data.H,Chain.Data.h,SameSide.Data.horizon]
  have n : Chain.NormalAxis last := axis last (by simp [right])
  change (1+p.Y-p.h)*last.upper.1=p.alpha*column last 1 at jump
  change (1+p.S)*p.alpha=d.j1 at rot
  rw [len,show 1+(p.h+(inner.map Rod.length).sum)-p.h=1+(inner.map Rod.length).sum by ring] at jump
  rw [ang,right]
  exact ⟨by simpa only [column,n.frame.basis_lower.1,mul_zero,sub_zero] using jump,rot⟩

#print axioms primitive_last_time_jump
end
end VacuumBlackHoles.GeneralTransfer.OneSided
