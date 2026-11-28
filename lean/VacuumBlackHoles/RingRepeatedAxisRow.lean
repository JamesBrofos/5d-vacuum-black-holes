import VacuumBlackHoles.RingHorizonRowTransport
import VacuumBlackHoles.RingTimeJumpFactor

/-! Two occurrences of the same native generator on the sides of a finite
rod satisfy an affine dependence. This is valid in arbitrary complementary
frames before imposing any balances or placing the horizon. -/
namespace VacuumBlackHoles.GeneralGram.Indexed.ReturningRow
noncomputable section
open Matrix SameSide GeneralTransfer GeneralHorizonNative
open scoped Matrix

private theorem weighted_row (a b : R) (f g : ℝ × ℝ) (s : ℝ) (v : V)
    (ha : a.toFrame.Valid) (hb : b.toFrame.Valid) (nz : s≠0) :
    s*((transition a f b g s)*ᵥv) 2 =
      ((a.inv 2 ᵥ* b.basis) ᵥ* core g s) ⬝ᵥ v := by
  have eq : transition a f b g s = s⁻¹ • ((a.inv*a.adj f s)*b.basis*core g s) := by
    simp only [transition,Matrix.mul_smul,Matrix.smul_mul,Frame.block,Matrix.mul_assoc,hb.2,Matrix.mul_one]
  rw [eq,Matrix.smul_mulVec,Pi.smul_apply,smul_eq_mul,←mul_assoc,mul_inv_cancel₀ nz,one_mul]
  change (((a.inv*a.adj f s)*b.basis*core g s) 2) ⬝ᵥ v=_
  rw [matrix_row_unit,matrix_row_unit]
  congr 3
  funext j
  exact native_adj_row _ _ _ ha j

theorem repeated_in_middle_frame (a b c : R) (va : a.toFrame.Valid) (vb : b.toFrame.Valid)
    (vc : c.toFrame.Valid) (same : c.inv 2=a.inv 2) (gauge : b.lower=(0,0))
    (X y : ℝ) (first : y≠X) (second : y≠X+b.length) (v : V) :
    (y-(X+b.length))*((transition c c.lower b b.upper (y-(X+b.length)))*ᵥv) 2 -
      (y-X)*((transition a a.upper b b.lower (y-X))*ᵥv) 2 =
      -(a.inv 2 ⬝ᵥ Chain.TimeJump.column b)*v 2 := by
  rw [weighted_row _ _ _ _ _ _ vc vb (sub_ne_zero.mpr second),
    weighted_row _ _ _ _ _ _ va vb (sub_ne_zero.mpr first),same,gauge]
  simp [core,Matrix.vecMul,dotProduct,Fin.sum_univ_three,Chain.TimeJump.column]
  ring

theorem lower_across (d : GeneralTransfer.Data) (h : Signed d) {i k : ℕ}
    (ik : i<k) (hk : k<d.corners.length) :
    lowerCol d i (k+1) = (toLater (nodeAt d k).right (nodeAt d k).left [nodeAt d k]
      (nodeAt d i).atY) *ᵥ lowerCol d i k := by
  have frame := (all_valid d h (nodeAt d k) (by rw [nodeAt,List.getD_eq_getElem _ _ hk]; exact List.getElem_mem _)).1
  have left := left_node_part d k hk
  have right := right_node_part d k hk
  have path : between d (i+1) (k+1)=between d (i+1) k++[nodeAt d k] := by
    rw [←between_single d hk,between_join d ik (Nat.le_succ _)]
  have proj (j : ℕ) (hj : i<j) : lowerCol d i j =
      toLater (rodAt d j) (nodeAt d i).right (between d (i+1) j) (nodeAt d i).atY
        *ᵥ nativeColumn (nodeAt d i).right.lower := by funext u;simp [lowerCol,hj]
  rw [proj (k+1) (by omega),proj k ik,Matrix.mulVec_mulVec,path,←right,←left]
  simp only [toLater,backward_join,Matrix.mul_assoc,GeneralTransfer.Reversal.cancel _ _ frame.1]

theorem lower_back_across (d : GeneralTransfer.Data) (h : Signed d) {i k : ℕ}
    (ik : i<k) (hk : k<d.corners.length) :
    lowerCol d i k = (toEarlier (nodeAt d k).left (nodeAt d k).right [nodeAt d k]
      (nodeAt d i).atY) *ᵥ lowerCol d i (k+1) := by
  have f := all_valid d h (nodeAt d k) (by rw [nodeAt,List.getD_eq_getElem _ _ hk];exact List.getElem_mem _)
  have ord := ordered d h i k hk ik
  have inv := path_inverse [nodeAt d k] _ _ (nodeAt d i).atY f.1 f.2 (by simpa) (by simp [sub_ne_zero.mpr ord.ne])
  conv_rhs => rw [lower_across d h ik hk,Matrix.mulVec_mulVec,mul_eq_one_comm.mp inv,Matrix.one_mulVec]

theorem earlier_dependence (d : GeneralTransfer.Data) (h : Signed d) {k i : ℕ} {a b c : R} {X : ℝ}
    (ik : i<k) (hk : k+1<d.corners.length)
    (atX : nodeAt d k=⟨X,a,b⟩) (atY : nodeAt d (k+1)=⟨X+b.length,b,c⟩)
    (same : c.inv 2=a.inv 2) (gauge : b.lower=(0,0)) :
    let y := (nodeAt d i).atY
    (y-X)*lowerCol d i k 2-(a.inv 2 ⬝ᵥ Chain.TimeJump.column b)*lowerCol d i (k+1) 2+
      (X+b.length-y)*lowerCol d i (k+2) 2=0 := by
  have ha := all_valid d h (nodeAt d k) (by rw [nodeAt,List.getD_eq_getElem _ _ (Nat.lt_of_succ_lt hk)];exact List.getElem_mem _)
  have hb := all_valid d h (nodeAt d (k+1)) (by rw [nodeAt,List.getD_eq_getElem _ _ hk];exact List.getElem_mem _)
  have xf := ordered d h i k (Nat.lt_of_succ_lt hk) ik
  have yf := ordered d h i (k+1) hk (by omega)
  rw [atX] at ha xf
  rw [atY] at hb yf
  have pre := lower_back_across d h ik (Nat.lt_of_succ_lt hk)
  have post := lower_across d h (i:=i) (k:=k+1) (by omega) hk
  rw [atX,transition_upper] at pre
  rw [atY,transition_lower] at post
  have eq := repeated_in_middle_frame a b c ha.1 ha.2 hb.2 same gauge X (nodeAt d i).atY xf.ne yf.ne
    (lowerCol d i (k+1))
  rw [pre,post]
  dsimp only
  linarith only [eq]

theorem later_dependence (d : GeneralTransfer.Data) (h : Signed d) {k i : ℕ} {a b c : R} {X : ℝ}
    (ik : k+1 < i) (hi : i<d.corners.length)
    (atX : nodeAt d k=⟨X,a,b⟩) (atY : nodeAt d (k+1)=⟨X+b.length,b,c⟩)
    (same : c.inv 2=a.inv 2) (gauge : b.lower=(0,0)) :
    let y := (nodeAt d i).atY
    (y-X)*upperCol d i k 2-(a.inv 2 ⬝ᵥ Chain.TimeJump.column b)*upperCol d i (k+1) 2+
      (X+b.length-y)*upperCol d i (k+2) 2=0 := by
  have hk : k+1<d.corners.length := ik.trans hi
  have ha := all_valid d h (nodeAt d k) (by rw [nodeAt,List.getD_eq_getElem _ _ (Nat.lt_of_succ_lt hk)];exact List.getElem_mem _)
  have hb := all_valid d h (nodeAt d (k+1)) (by rw [nodeAt,List.getD_eq_getElem _ _ hk];exact List.getElem_mem _)
  have xf := ordered d h k i hi (by omega)
  have yf := ordered d h (k+1) i hi ik
  rw [atX] at ha xf
  rw [atY] at hb yf
  have pre := HorizonRow.upper_across d h (k:=k) (i:=i) (by omega) hi
  have post := HorizonRow.upper_back_across d h ik hi
  rw [atX,transition_upper] at pre
  rw [atY,transition_lower] at post
  have eq := repeated_in_middle_frame a b c ha.1 ha.2 hb.2 same gauge X (nodeAt d i).atY xf.ne' yf.ne'
    (upperCol d i (k+1))
  rw [pre,post]
  dsimp only
  linarith only [eq]

#print axioms earlier_dependence
#print axioms later_dependence
end
end VacuumBlackHoles.GeneralGram.Indexed.ReturningRow
