import VacuumBlackHoles.GeneralHorizonNativeEndpoints
import VacuumBlackHoles.GeneralGramMixedEntries
import VacuumBlackHoles.RingReversalFrames

/-! Native transfer of the repeated axial generator on the two sides of the
horizon, to every ordinary pole on its right, at any finite rod count. -/
namespace VacuumBlackHoles.GeneralGram.Indexed.HorizonRow
noncomputable section
open SameSide GeneralTransfer GeneralHorizonNative Matrix
open scoped Matrix

theorem upper_across (d : GeneralTransfer.Data) (h : Signed d) {k i : ℕ}
    (ki : k < i) (hi : i<d.corners.length) :
    upperCol d i k = (toEarlier (nodeAt d k).left (nodeAt d k).right [nodeAt d k]
      (nodeAt d i).atY) *ᵥ upperCol d i (k+1) := by
  have hk := ki.trans hi
  have frame := (all_valid d h (nodeAt d k) (by rw [nodeAt,List.getD_eq_getElem _ _ hk]; exact List.getElem_mem _)).2
  have left := left_node_part d k hk
  have right := right_node_part d k hk
  have path : between d k i=[nodeAt d k]++between d (k+1) i := by
    rw [←between_single d hk,between_join d (Nat.le_succ _) ki]
  have proj (j : ℕ) (hj : j ≤ i) : upperCol d i j =
      toEarlier (rodAt d j) (nodeAt d i).left (between d j i) (nodeAt d i).atY
        *ᵥ nativeColumn (nodeAt d i).left.upper := by funext u;simp [upperCol,hj]
  rw [proj k ki.le,proj (k+1) ki,Matrix.mulVec_mulVec,path,←right,←left]
  simp only [toEarlier,forward_join,Matrix.mul_assoc,GeneralTransfer.Reversal.cancel _ _ frame.1]

theorem upper_back_across (d : GeneralTransfer.Data) (h : Signed d) {k i : ℕ}
    (ki : k < i) (hi : i<d.corners.length) :
    upperCol d i (k+1) = (toLater (nodeAt d k).right (nodeAt d k).left [nodeAt d k]
      (nodeAt d i).atY) *ᵥ upperCol d i k := by
  have hk := ki.trans hi
  have f := all_valid d h (nodeAt d k) (by rw [nodeAt,List.getD_eq_getElem _ _ hk];exact List.getElem_mem _)
  have ord := ordered d h k i hi ki
  conv_rhs => rw [upper_across d h ki hi,Matrix.mulVec_mulVec]
  rw [path_inverse _ _ _ _ f.1 f.2 (by simpa) (by simp [sub_ne_zero.mpr ord.ne']),Matrix.one_mulVec]

theorem horizon_neighbor_upper (d : GeneralTransfer.Data) (h : Signed d) {i : ℕ}
    (later : d.firstPart.length+1 < i) (hi : i<d.corners.length)
    (same : GeneralTransfer.direction d.rightNeighbor=GeneralTransfer.direction d.leftNeighbor) :
    ((nodeAt d i).atY-d.B)*upperCol d i (d.firstPart.length+2) 2 -
      ((nodeAt d i).atY-d.A)*upperCol d i d.firstPart.length 2 =
    vdot (GeneralTransfer.direction d.leftNeighbor) (spins d)*upperCol d i (d.firstPart.length+1) 2 := by
  let n := d.firstPart.length
  let y := (nodeAt d i).atY
  have early : n < i := by omega
  have l := upper_across d h early hi
  have r := upper_back_across d h later hi
  change upperCol d i d.firstPart.length=_ at l
  rw [node_horizon_lower,transition_upper] at l
  rw [node_horizon_upper,transition_lower] at r
  have lrow := congrFun l 2
  have rrow := congrFun r 2
  let g := upperCol d i (n+1)
  let v := GeneralTransfer.direction d.leftNeighbor
  let J := vdot v (spins d)
  have vl := (all_valid d h _ (show d.horizonLower∈d.corners by rw [corners_horizon];simp)).1
  have vr := (all_valid d h _ (show d.horizonUpper∈d.corners by rw [corners_horizon,afterH_start];simp)).2
  have rowL : upperCol d i n 2=dotProduct (neighborRow v (spins d) 0 (y-d.A)) g := by
    convert lrow using 1
    change _ = dotProduct (transition d.leftNeighbor d.leftNeighbor.upper d.H d.H.lower (y-d.A) 2) g
    rw [show d.H.lower=(0*d.j1,0*d.j2) by simp [GeneralTransfer.Data.H,SameSide.Data.horizon],
      axis_transfer_row d d.leftNeighbor d.leftNeighbor.upper 0 (y-d.A) vl (left_time d h)]
  have rowR : upperCol d i (n+2) 2=dotProduct (neighborRow v (spins d) 1 (y-d.B)) g := by
    convert rrow using 1
    change _ = dotProduct (transition d.rightNeighbor d.rightNeighbor.lower d.H d.H.upper (y-d.B) 2) g
    rw [show d.H.upper=(1*d.j1,1*d.j2) by simp [GeneralTransfer.Data.H,GeneralTransfer.Data.charges,
      SameSide.Data.horizon],axis_transfer_row d d.rightNeighbor d.rightNeighbor.lower 1 (y-d.B) vr (right_time d h)]
    change _=neighborRow (GeneralTransfer.direction d.rightNeighbor) (spins d) 1 (y-d.B) ⬝ᵥ g
    rw [same]
  have ya := ordered d h _ _ hi early
  have yb := ordered d h _ _ hi later
  change (nodeAt d d.firstPart.length).atY<_ at ya
  rw [node_horizon_lower] at ya
  rw [node_horizon_upper] at yb
  have na : y-d.A≠0 := sub_ne_zero.mpr ya.ne'
  have nb : y-d.B≠0 := sub_ne_zero.mpr yb.ne'
  change (y-d.B)*upperCol d i (n+2) 2-(y-d.A)*upperCol d i n 2=J*g 2
  rw [rowL,rowR]
  simp [neighborRow,dotProduct,Fin.sum_univ_three,J]
  field_simp [na,nb]
  ring

/-- On the one-sided zero-index orientation the ordinary mixed residue
satisfies the shifted horizon readout used at the penultimate node. -/
theorem shifted_ordinary_readout (d : GeneralTransfer.Data) (h : Signed d) {i : ℕ}
    (left : d.leftAxes=[]) (first : GeneralTransfer.direction d.rightNeighbor=![0,1])
    (later : 1 < i) (hi : i<d.corners.length) :
    let s := (nodeAt d i).atY-d.h
    let c := upperCol d i 0 2
    let b := upperCol d i 1 2
    let f := upperCol d i 2 2
    s*(upperWeight d i*c*f)=(s+d.h+d.w2*d.j2)*(upperWeight d i*c^2)+
      d.j2*(upperWeight d i*c*(b-d.w2*c)) := by
  have n : d.firstPart.length=0 := by simp [firstPart_length,left]
  have dl : GeneralTransfer.direction d.leftNeighbor=![0,1] := by
    simp [GeneralTransfer.Data.leftNeighbor,left,Chain.lastRod,GeneralTransfer.direction,GeneralTransfer.Data.L,leftRod]
  have eq := horizon_neighbor_upper d h (by simpa [n] using later) hi (first.trans dl.symm)
  have a : d.A=0 := by simp [GeneralTransfer.Data.A,left,Chain.lastY]
  simp only [n,dl,vdot,spins,Matrix.cons_val_zero,Matrix.cons_val_one,
    zero_mul,one_mul,zero_add,GeneralTransfer.Data.B,a,sub_zero] at eq
  dsimp only
  linear_combination upperWeight d i * upperCol d i 0 2 * eq

#print axioms horizon_neighbor_upper
#print axioms shifted_ordinary_readout
end
end VacuumBlackHoles.GeneralGram.Indexed.HorizonRow
