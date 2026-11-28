import VacuumBlackHoles.RingProjectedHorizonSpin
import VacuumBlackHoles.RingExteriorSpinCoefficients

/-! The signed mixed first moment of the left exterior time row and any
finite axis between that exterior and the horizon. No balance or lattice
condition enters the coefficient at infinity. -/
namespace VacuumBlackHoles.GeneralGram.Indexed.ProjectedSpin
noncomputable section
open Matrix SameSide GeneralTransfer Finset Filter
open scoped Matrix Topology

private theorem axis_sum_column (xs : List R) (ok : ∀a∈xs,Chain.NormalAxis a) (i : Fin 3) :
    (xs.map forwardJump).sum i 0=0 :=by
  induction xs with
  | nil=>simp
  | cons a xs ih=>
    have n:=ok a (.head _)
    simp [Chain.TimeJump.jump_rank,Matrix.vecMulVec,Chain.TimeJump.generator,n.frame.inv_lower.2,
      ih (fun b hb=>ok b (.tail _ hb))]

theorem finite_tail_coefficient (d : GeneralTransfer.Data) (h : Signed d) (a : R) (rest : List R) (z : ℝ)
    (normal : Chain.NormalAxis a) (inside : ∀b∈rest,b∈d.leftAxes) :
    let tail:=rest++d.H::d.rightAxes
    let rs:=junctions z a (tail++[d.right])
    Tendsto (fun y=>y^2*mixed [] rs d.L a y 0 2) atTop (𝓝 (momentum d a)):=by
  let tail:=rest++d.H::d.rightAxes
  let F:=collectedF z tail
  let J:=(tail.map forwardJump).sum
  have hn (b : R) (hb : b∈tail) : b.toFrame.Valid ∧ b.lower=(0,0):=by
    apply valid_finite d h
    rcases List.mem_append.mp hb with early|late
    · exact List.mem_append_left _ (inside b early)
    · exact List.mem_append_right _ late
  have lim:=matrix_elem_limit ((tendsto_const_nhds (x:=a.inv)).mul (collected_first z tail hn).1) 2 0
  have zero:=normal.frame.inv_lower.2
  have l : Tendsto (fun y=>y*(a.inv*F y) 2 0) atTop (𝓝 ((a.inv*J) 2 0)):=by
    apply lim.congr
    intro y
    simp [mul_sub,Matrix.sub_apply,zero,F]
  have col (i : Fin 3) : J i 0=forwardJump d.H i 0:=by
    simp [J,tail,List.sum_append,axis_sum_column rest (fun b hb=>h.axes b (List.mem_append_left _ (inside _ hb))),
      axis_sum_column d.rightAxes (fun b hb=>h.axes b (List.mem_append_right _ hb))]
  have projected : (a.inv*J) 2 0= -momentum d a:=by
    simp [Matrix.mul_apply,Fin.sum_univ_three,col,zero,forwardJump,Chain.jump,Chain.jumpCore,
      GeneralTransfer.Data.H,GeneralTransfer.Data.charges,SameSide.Data.horizon,momentum]
  rw [projected] at l
  have goal:=(kernel_tendsto z).mul l.neg
  simp only [neg_neg,one_mul] at goal
  apply goal.congr
  intro y
  have entry:=native_right_row z a tail d.right y normal.frame.valid 0
  have mix : mixed [] (junctions z a (tail++[d.right])) d.L a y 0 2=
      (a.inv*forward (junctions z a (tail++[d.right])) y) 2 0:=by
    simp [mixed_row_entry,leftRow,rightRow,backward,GeneralTransfer.Data.L,leftRod]
  rw [mix,entry]
  change y/(y-z)* -(y*(a.inv*F y) 2 0)=y^2*((y-z)⁻¹*((a.inv*F y)*d.right.block d.right.lower _) 2 0)
  simp [GeneralTransfer.Data.right,Frame.block,core,Matrix.mul_apply,Fin.sum_univ_three,div_eq_mul_inv]
  ring

theorem finite_spin_moment (d : GeneralTransfer.Data) (h : Signed d) (pre : List R) (a : R) (rest : List R)
    (eq : d.leftAxes=pre++a::rest) :
    let p:=pre.length+1
    let f:=fun i=>upperWeight d i*upperCol d i 0 0*upperCol d i p 2
    (∑i∈range d.corners.length,f i)=0 ∧
    (∑i∈range d.corners.length,(d.B-(nodeAt d i).atY)*f i)=momentum d a:=by
  let p:=pre.length+1
  let preR:=pre++[a]
  let tail:=rest++d.H::d.rightAxes
  let z:=Chain.lastY 0 preR
  have fin : d.finite=preR++tail:=by simp [GeneralTransfer.Data.finite,eq,preR,tail,List.append_assoc]
  have rod : rodAt d p=a:=by
    change ((d.finite++[d.right]).getD pre.length d.L)=_
    rw [fin];simp [preR,List.append_assoc]
  let parts:=junctions 0 d.L preR
  have length : parts.length=p:=by simp [parts,preR,p,length_junctions]
  have path : d.corners=parts++junctions z a (tail++[d.right]):=by
    rw [GeneralTransfer.Data.corners,fin,List.append_assoc,Chain.junctions_append]
    simp [parts,preR,z,Chain.lastRod_append,Chain.lastRod]
  have drop : d.corners.drop p=junctions z a (tail++[d.right]):=by rw [path,←length];simp
  have ok : Chain.NormalAxis a:=h.axes a (by simp [GeneralTransfer.Data.axes,eq])
  have native:=finite_tail_coefficient d h a rest z ok (fun b hb=>by simp [eq,hb])
  let g:=entryNumerator d 0 p 0 2
  have decay : Tendsto (fun y=>y^2*fraction d.nodes g y) atTop (𝓝 (momentum d a)):=by
    apply native.congr'
    filter_upwards [eventually_outside d.nodes] with y hy
    rw [show fraction d.nodes g y=_ from outside_mixed d h _ _ _ _ _ 0 2 (full_path d (Nat.zero_le p)) hy,
      drop,rod,rodAt_left];rfl
  obtain ⟨mass,mix⟩:=second_moment_of_decay d.nodes g _ decay
  let f:=fun i=>upperWeight d i*upperCol d i 0 0*upperCol d i p 2
  have pole (i : ℕ) (hi : i∈range d.corners.length) :
      nodeResidue d.nodes (fun y=>g.eval y) (nodeAt d i).atY= -f i:=by
    change entryResidue d 0 p 0 2 _=_
    rw [entry_source d h (Nat.zero_le p) (mem_range.mp hi),lower_outside d i 0 0 (Nat.zero_le _)]
    simp [f,mul_assoc]
  rw [nodes_sum_to_range d h,sum_congr rfl pole,sum_neg_distrib,neg_eq_zero] at mass
  rw [nodes_sum_to_range d h,sum_congr rfl (fun i hi=>by rw [pole i hi,mul_neg]),sum_neg_distrib] at mix
  refine ⟨mass,?_⟩
  change (∑i∈range d.corners.length,(d.B-(nodeAt d i).atY)*f i)=momentum d a
  simp only [sub_mul,sum_sub_distrib,←mul_sum,mass,mul_zero,zero_sub]
  exact mix

#print axioms finite_spin_moment
end
end VacuumBlackHoles.GeneralGram.Indexed.ProjectedSpin
