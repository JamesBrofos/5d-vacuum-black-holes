import VacuumBlackHoles.RingRepeatedAxisRow
import VacuumBlackHoles.RingShiftedHorizonNorm

/-! The lower horizon square on the first finite axis, and its sharp
quadratic bound on an affine kernel. The first rod's complement is arbitrary. -/
namespace VacuumBlackHoles.GeneralGram.Indexed.ReturningRow
noncomputable section
open Matrix SameSide GeneralTransfer GeneralHorizonNative Finset
open scoped Matrix

theorem axial_pair_sum (d : GeneralTransfer.Data) (h : Signed d) {a b : ℕ}
    (ord : a≤b) (top : b≤d.corners.length) (ax : Axial (rodAt d a).toFrame)
    (bx : Axial (rodAt d b).toFrame) :
    (∑i∈range d.corners.length,HorizonRow.pair d a b i)=
      (rodAt d a).inv 2 1*(rodAt d b).inv 2 1-(rodAt d a).inv 2 2*(rodAt d b).inv 2 2 := by
  have m := axial_sum d h _ _ _ _ _ 2 2 (full_path d ord) _ _ _ _
    (axial_left_limit d h (ord.trans top) ax) (axial_right_limit d h top bx)
  change (∑z∈d.nodes,entryResidue d a b 2 2 z)=_ at m
  rw [nodes_sum_to_range d h] at m
  exact (sum_congr rfl (fun i hi=>(entry_source d h ord (mem_range.mp hi) 2 2).symm)).trans m

theorem lower_own_vector (d : GeneralTransfer.Data) (h : Signed d) (i : ℕ) (hi : i<d.corners.length) :
    lowerCol d i (i+1)=nativeColumn (nodeAt d i).right.lower := by
  have frame := (all_valid d h (nodeAt d i) (by rw [nodeAt,List.getD_eq_getElem _ _ hi];exact List.getElem_mem _)).2
  funext j
  simp [lowerCol,between,toLater,backward,←right_node_part d i hi,frame.2]

theorem first_finite_lower_from_horizon (d : GeneralTransfer.Data) (h : Signed d)
    (left : d.leftAxes=[]) (first : GeneralTransfer.direction d.rightNeighbor=![0,1]) :
    lowerCol d 0 2 2= -d.j2/d.h := by
  obtain ⟨n,a,b,_⟩ := HorizonRow.head_sites d left
  have top : 1<d.corners.length := by simpa [n] using horizon_index_lt d
  have init : nodeAt d 0=d.horizonLower := by simpa [n] using node_horizon_lower d
  have up : nodeAt d 1=d.horizonUpper := by simpa [n] using node_horizon_upper d
  have vr := (all_valid d h _ (show d.horizonUpper∈d.corners by rw [corners_horizon,afterH_start];simp)).2
  have l := lower_across d h (i:=0) (k:=1) (by decide) top
  rw [up,transition_lower,lower_own_vector d h 0 (by omega),init] at l
  have read := congrFun l 2
  change lowerCol d 0 2 2 = dotProduct (transition d.rightNeighbor _ d.H d.H.upper (d.A-d.B) 2)
    (nativeColumn d.H.lower) at read
  rw [show d.H.upper=(1*d.j1,1*d.j2) by simp [GeneralTransfer.Data.H,GeneralTransfer.Data.charges,SameSide.Data.horizon],
    axis_transfer_row d d.rightNeighbor _ 1 _ vr (right_time d h),a,b] at read
  simpa [neighborRow,GeneralHorizonNative.direction,first,spins,vdot,dotProduct,Fin.sum_univ_three,
    nativeColumn,GeneralTransfer.Data.H,GeneralTransfer.Data.charges,SameSide.Data.horizon,
    div_eq_mul_inv,mul_comm] using read

/-- At zero the affine kernel annihilates the lower column. At h the value
of that functional is h times the first-minus-last reading. Completing the
square in the last reading bounds the surviving horizon contraction. -/
theorem horizon_defect_bound (d : GeneralTransfer.Data) (h : Signed d)
    (left : d.leftAxes=[]) (first : GeneralTransfer.direction d.rightNeighbor=![0,1])
    (last : ℝ) :
    4*d.h*(d.Hminus*last*(d.h*(lowerCol d 0 2 2-last))) ≤ d.Hminus*d.j2^2 := by
  rw [first_finite_lower_from_horizon d h left first]
  have id : d.h*(-d.j2/d.h-last)= -d.j2-d.h*last := by field_simp [h.horizon.ne']
  rw [id]
  nlinarith only [mul_nonneg h.lowerH.le (sq_nonneg (d.j2+2*d.h*last))]

#print axioms axial_pair_sum
#print axioms first_finite_lower_from_horizon
#print axioms horizon_defect_bound
end
end VacuumBlackHoles.GeneralGram.Indexed.ReturningRow
