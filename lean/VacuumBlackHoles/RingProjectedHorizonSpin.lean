import VacuumBlackHoles.RingReturningHorizonBound
import VacuumBlackHoles.RingOneSidedHorizonMass

/-! The two exterior time measures at the adjacent horizon nodes in an
arbitrary signed diagram, prior to angular-lattice or balance assumptions. -/
namespace VacuumBlackHoles.GeneralGram.Indexed.ProjectedSpin
noncomputable section
open Matrix SameSide GeneralTransfer GeneralHorizonNative HorizonRow ReturningRow Spin Finset
open scoped Matrix

def momentum (d : GeneralTransfer.Data) (a : R) : ℝ := a.inv 2 1*d.j1+a.inv 2 2*d.j2

theorem adjacent_columns (d : GeneralTransfer.Data) (h : Signed d) :
    let n:=d.firstPart.length
    upperCol d (n+1) n 2= -momentum d d.leftNeighbor/d.h ∧
    lowerCol d n (n+2) 2= -momentum d d.rightNeighbor/d.h :=by
  let n:=d.firstPart.length
  have hi:=horizon_index_lt d
  have vl := (all_valid d h _ (show d.horizonLower∈d.corners by rw [corners_horizon];simp)).1
  have vr := (all_valid d h _ (show d.horizonUpper∈d.corners by rw [corners_horizon,afterH_start];simp)).2
  have l:=upper_across d h (k:=n) (i:=n+1) (Nat.lt_succ_self n) hi
  have r:=lower_across d h (i:=n) (k:=n+1) (Nat.lt_succ_self n) hi
  change upperCol d (d.firstPart.length+1) d.firstPart.length=_ at l
  change lowerCol d d.firstPart.length (d.firstPart.length+2)=_ at r
  simp only [n,node_horizon_lower,node_horizon_upper,transition_upper,transition_lower,
    upper_own_vector d h _ hi,lower_own_vector d h _ (Nat.lt_of_succ_lt hi)] at l r
  have L:=congrFun l 2
  have R':=congrFun r 2
  change _=dotProduct (transition d.leftNeighbor d.leftNeighbor.upper d.H d.H.lower (d.B-d.A) 2) (nativeColumn d.H.upper) at L
  change _=dotProduct (transition d.rightNeighbor d.rightNeighbor.lower d.H d.H.upper (d.A-d.B) 2) (nativeColumn d.H.lower) at R'
  rw [show d.H.lower=(0*d.j1,0*d.j2) by simp [GeneralTransfer.Data.H,SameSide.Data.horizon],
    axis_transfer_row d d.leftNeighbor d.leftNeighbor.upper 0 (d.B-d.A) vl (left_time d h)] at L
  rw [show d.H.upper=(1*d.j1,1*d.j2) by simp [GeneralTransfer.Data.H,GeneralTransfer.Data.charges,SameSide.Data.horizon],
    axis_transfer_row d d.rightNeighbor d.rightNeighbor.lower 1 (d.A-d.B) vr (right_time d h)] at R'
  constructor
  · convert L using 1
    simp [neighborRow,GeneralHorizonNative.direction,GeneralTransfer.direction,spins,vdot,dotProduct,
      Fin.sum_univ_three,nativeColumn,GeneralTransfer.Data.H,GeneralTransfer.Data.charges,SameSide.Data.horizon,
      GeneralTransfer.Data.B,div_eq_mul_inv,momentum]
    ring
  · convert R' using 1
    simp [neighborRow,GeneralHorizonNative.direction,GeneralTransfer.direction,spins,vdot,dotProduct,
      Fin.sum_univ_three,nativeColumn,GeneralTransfer.Data.H,GeneralTransfer.Data.charges,SameSide.Data.horizon,
      GeneralTransfer.Data.B,div_eq_mul_inv,momentum]
    ring

theorem time_spatial_zero (d : GeneralTransfer.Data) (h : Signed d) {s : RawSlot d}
    (hs : Spatial d s) :
    (∑i∈range d.corners.length,upperWeight d i*upperCol d i 0 0*upperCol d i (position d s) 2)=0 ∧
    (∑i∈range d.corners.length,lowerWeight d i*lowerCol d i d.corners.length 0*
      lowerCol d i (position d s) 2)=0 :=by
  have t (u : RawSlot d) :=congrArg (fun q : Matrix (RawSlot d) (RawSlot d) ℝ=>q u s)
    ((raw_node_sum d).trans (original_poleMoment d h))
  have l:=t (leftTime d)
  have r:=t (rightTime d)
  have lc:=leftTime_coords d
  have rc:=rightTime_coords d
  have sc:=spatial_coords d hs
  simp only [Matrix.sum_apply,infinity_entry,lc.1,lc.2.1,lc.2.2.1,lc.2.2.2,rc.1,rc.2.1,rc.2.2.1,
    rc.2.2.2,sc.2.2.1,sc.2.2.2,mul_zero,zero_mul,sub_zero,add_zero] at l r
  have rn : nativeRow d (rightTime d)=0:=rfl
  have ln : nativeRow d (leftTime d)=0:=rfl
  have sl (i : ℕ) : rawPole d i (leftTime d) s= -(upperWeight d i*upperCol d i 0 0*
      upperCol d i (position d s) 2) :=by
    simp [rawPole,square_entry,allLower,allUpper,leftTime_pos,ln,spatial_row d hs,
      lower_outside d i 0 0 (Nat.zero_le _),mul_assoc]
  have sr (i : ℕ) (hi : i∈range d.corners.length) : rawPole d i (rightTime d) s=
      lowerWeight d i*lowerCol d i d.corners.length 0*lowerCol d i (position d s) 2 :=by
    simp [rawPole,square_entry,allLower,allUpper,rightTime_pos,rn,spatial_row d hs,
      upper_outside d i d.corners.length 0 (mem_range.mp hi),mul_assoc]
  rw [sum_congr rfl (fun i _=>sl i),sum_neg_distrib,neg_eq_zero] at l
  rw [sum_congr rfl sr] at r
  exact ⟨l,r⟩

theorem earlier_time_zero (d : GeneralTransfer.Data) (h : Signed d) {i : ℕ} (early : i<d.firstPart.length) :
    lowerCol d i d.corners.length 0=0 :=by
  have hn:=horizon_index_lt d
  have hi : i<d.corners.length:=by omega
  have oy:=ordered d h _ _ (Nat.lt_of_succ_lt hn) early
  rw [node_horizon_lower] at oy
  have mem:=(node_parts d h _ _ _ (cutAt d i hi)).1
  have w:=(indexed_time_poles d h i hi).2
  rw [leftPressureWeight,(time_poles_outside d h mem).2 oy] at w
  have pos:=ordinary_weight End.right d h i hi early.ne
  simpa using (mul_eq_zero.mp w.symm).resolve_left pos.ne'

private theorem two_only {n N : ℕ} (f : ℕ→ℝ) (top : n+1<N)
    (vanish : ∀i∈range N,i≠n → i≠n+1 → f i=0) :
    (∑i∈range N,f i)=f n+f (n+1) :=by
  have a : n∈range N:=mem_range.mpr (by omega)
  have b : n+1∈(range N).erase n:=mem_erase.mpr ⟨by omega,mem_range.mpr top⟩
  rw [←add_sum_erase _ f a,←add_sum_erase _ f b]
  have zero:=sum_eq_zero (s:=((range N).erase n).erase (n+1)) (f:=f)
    (fun i hi=>vanish i (mem_of_mem_erase (mem_of_mem_erase hi))
      (ne_of_mem_erase (mem_of_mem_erase hi)) (ne_of_mem_erase hi))
  rw [zero,add_zero]

/-- The mixed horizon poles identify the signed projected spin on either
neighbor without any agreement of their angular directions. -/
theorem adjacent_momenta (d : GeneralTransfer.Data) (h : Signed d) :
    let n:=d.firstPart.length
    d.h*d.Dplus*upperCol d n 0 0=momentum d d.leftNeighbor ∧
    d.h*d.Rminus*lowerCol d (n+1) d.corners.length 0= -momentum d d.rightNeighbor :=by
  let n:=d.firstPart.length
  have hi:=horizon_index_lt d
  have sL:= (time_spatial_zero d h (Spatial.left (Fin.last d.leftAxes.length))).1
  have sR:= (time_spatial_zero d h (Spatial.right (Fin.last d.rightAxes.length))).2
  change (∑i∈range d.corners.length,upperWeight d i*upperCol d i 0 0*upperCol d i d.leftAxes.length 2)=0 at sL
  change (∑i∈range d.corners.length,lowerWeight d i*lowerCol d i d.corners.length 0*
    lowerCol d i (rightSite d (Fin.last d.rightAxes.length)+1) 2)=0 at sR
  rw [←firstPart_length d] at sL
  rw [rightSite_last] at sR
  rw [two_only _ hi] at sL sR
  rotate_left
  · intro i mem l r
    by_cases p : i<d.firstPart.length
    · rw [earlier_time_zero d h p];ring
    · rw [lower_outside d i (d.firstPart.length+1+1) 2 (by omega)];ring
  · intro i mem l r
    by_cases p : i<d.firstPart.length
    · rw [upper_outside d i _ _ p];ring
    · rw [later_time_zero d h (mem_range.mp mem) (by omega)];ring
  · obtain ⟨cl,cr⟩:=adjacent_columns d h
    obtain ⟨bl,br⟩:=exterior_time_bounds d h (original_poleMoment d h)
    obtain ⟨pl,pr⟩:=horizon_time_pivots d h bl br
    have L : upperCol d (n+1) 0 0=d.leftPivot:=left_horizon_col d
    have R : lowerCol d n d.corners.length 0=d.rightPivot:=by
      rw [corner_count];exact right_horizon_col d
    have oL:=upper_own d h n (Nat.lt_of_succ_lt hi)
    have oR:=lower_own d h (n+1) hi
    change upperCol d n n 2=1 at oL
    change lowerCol d (n+1) (n+2) 2=1 at oR
    dsimp only at cl cr ⊢
    change upperCol d d.firstPart.length d.firstPart.length 2=1 at oL
    change lowerCol d (d.firstPart.length+1) (d.firstPart.length+1+1) 2=1 at oR
    rw [oL,mul_one] at sL
    rw [oR,mul_one] at sR
    rw [(weights_horizon_lower d).1,(weights_horizon_upper d).1,L,cl,neg_mul,pl] at sL
    rw [(weights_horizon_lower d).2,(weights_horizon_upper d).2,R,cr,neg_mul,pr] at sR
    constructor <;> field_simp [h.horizon.ne'] at sL sR ⊢ <;> linarith only [sL,sR]

#print axioms adjacent_columns
#print axioms adjacent_momenta
end
end VacuumBlackHoles.GeneralGram.Indexed.ProjectedSpin
