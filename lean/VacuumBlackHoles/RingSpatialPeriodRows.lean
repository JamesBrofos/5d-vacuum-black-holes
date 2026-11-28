import VacuumBlackHoles.RingSpatialRowFirstCorrection
import VacuumBlackHoles.RingExteriorAngularCofactors

/-! Every actual axial position has the two native first corrections, and
the two unrestricted orderings of any cross pairing are transposes off the nodes. -/
namespace VacuumBlackHoles.GeneralGram.Indexed.SpatialPeriod
noncomputable section
open SameSide GeneralTransfer Matrix Filter
open scoped Matrix Topology
set_option maxHeartbeats 1000000

def L (d : GeneralTransfer.Data) (p : ℕ) :=leftRow (beforeAt d p) (rodAt d p) 2
def Rr (d : GeneralTransfer.Data) (p : ℕ) :=rightRow (d.corners.drop p) (rodAt d p) 2
def cross (d : GeneralTransfer.Data) (p q : ℕ) (y : ℝ) :=
  mixed (beforeAt d p) (d.corners.drop q) (rodAt d p) (rodAt d q) y

theorem cross_symmetry (d : GeneralTransfer.Data) (h : Signed d) {y : ℝ} (off : y∉d.nodes) (p q : ℕ) :
    (cross d p q y)ᵀ=cross d q p y:=by
  let A:=fun p=>(rodAt d p).inv*backward (beforeAt d p) y
  let S:=central*(forward d.corners y)ᵀ
  have sy : S.IsSymm:=by
    simpa only [S,ExteriorDual.leftForm,GeneralTransfer.mixed,paired,backward,backward_nil,poleFactors_nil,inv_one,one_smul,
      GeneralTransfer.Data.L,leftRod,Matrix.one_mul,Matrix.mul_one] using (ExteriorDual.exterior_forms d h off).1
  have transfer (j : ℕ) : (rodAt d j).inv*forward (d.corners.drop j) y=A j*forward d.corners y:=by
    let pre:=beforeAt d j
    let post:=d.corners.drop j
    have full : d.corners=pre++post:=(List.take_append_drop _ _).symm
    have cut : d.corners=pre++[]++post:=by simpa using full
    have inv:=(inverses pre y (valid_parts d h _ _ _ cut).1 (outside_parts d _ _ _ cut off).1).2
    change _=((rodAt d j).inv*backward pre y)*forward d.corners y
    conv_rhs=>rw [full,forward_join]
    rw [Matrix.mul_assoc,←Matrix.mul_assoc (backward pre _) _ _,inv,Matrix.one_mul]
  have form (i j : ℕ) : cross d i j y=A i*S*(A j)ᵀ:=by
    unfold cross GeneralTransfer.mixed paired
    rw [transfer,Matrix.transpose_mul];simp only [A,S,Matrix.mul_assoc]
  rw [form,form]
  simp only [Matrix.transpose_mul,Matrix.transpose_transpose,sy.eq,Matrix.mul_assoc]

/-- Tangents of the dominant spatial components in the left and right exterior expansions. -/
theorem corrections (d : GeneralTransfer.Data) (h : Signed d) (p : ℕ) (hp : p≤d.corners.length)
    (ax : Axial (rodAt d p).toFrame) :
    (∃ z : ℝ,Tendsto (fun y=>y*(L d p y 2-(rodAt d p).inv 2 2)) atTop (𝓝 z)) ∧
    (∃ z : ℝ,Tendsto (fun y=>y*(Rr d p y 1-(rodAt d p).inv 2 1)) atTop (𝓝 z)):=by
  rcases p with _|i
  · rw [rodAt_left] at ax ⊢
    constructor
    · exact ⟨0,by simp [L,beforeAt,leftRow,backward,rodAt_left,GeneralTransfer.Data.L,leftRod]⟩
    · simpa only [Rr,List.drop_zero,rodAt_left,GeneralTransfer.Data.corners] using SpatialMoment.right_correction d 0 d.L d.finite ax (valid_finite d h)
  rcases lt_or_eq_of_le hp with lt|top
  · have hi : i<d.finite.length:=by rw [finite_count] at lt;omega
    let pre:=d.finite.take i
    let rest:=d.finite.drop (i+1)
    let a:=d.finite[i]
    have split : d.finite=pre++a::rest:=by
      dsimp [pre,a,rest];rw [←List.drop_eq_getElem_cons hi,List.take_append_drop]
    have length : pre.length=i:=by simp [pre,hi.le]
    have rod : rodAt d (i+1)=a:=by
      change (d.finite++[d.right]).getD i d.L=_
      rw [List.getD_append _ _ _ _ hi,List.getD_eq_getElem _ _ hi]
    have paths : d.corners=junctions 0 d.L (pre++[a])++
        junctions (Chain.lastY 0 (pre++[a])) a (rest++[d.right]):=by
      rw [GeneralTransfer.Data.corners,split,show (pre++a::rest)++[d.right]=(pre++[a])++(rest++[d.right]) by simp,
        Chain.junctions_append,Chain.lastRod_append];rfl
    have size : (junctions 0 d.L (pre++[a])).length=i+1:=by simp [length_junctions,length]
    rw [rod] at ax ⊢
    have prePath : beforeAt d (i+1)=junctions 0 d.L (pre++[a]):=by rw [beforeAt,paths,←size,List.take_left]
    have restPath : d.corners.drop (i+1)=junctions (Chain.lastY 0 (pre++[a])) a (rest++[d.right]):=by rw [paths,←size,List.drop_left]
    constructor
    · simpa only [L,prePath,rod] using
        SpatialMoment.left_correction d pre a ax (fun b hb=>valid_finite d h b (List.mem_of_mem_take hb))
    · simpa only [Rr,restPath,rod] using
        SpatialMoment.right_correction d _ a rest ax (fun b hb=>valid_finite d h b (List.mem_of_mem_drop hb))
  · rw [top,rodAt_end] at ax ⊢
    constructor
    · simp only [L,beforeAt,List.take_length,rodAt_end]
      exact SpatialMoment.left_correction d d.finite d.right ax (valid_finite d h)
    · exact ⟨0,by simp [Rr,rightRow,forward,rodAt_end,GeneralTransfer.Data.right]⟩

#print axioms cross_symmetry
#print axioms corrections
end
end VacuumBlackHoles.GeneralGram.Indexed.SpatialPeriod
