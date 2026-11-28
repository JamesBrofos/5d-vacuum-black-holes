import VacuumBlackHoles.GeneralGramAxialLimits

/-! The physical row list consists of the time row on each semi-infinite
axis, followed on its side by the axial rows indexed toward the horizon. -/
namespace VacuumBlackHoles.GeneralGram.Indexed
noncomputable section
open Matrix SameSide GeneralTransfer

def leftTime (d : GeneralTransfer.Data) : RawSlot d := Sum.inl 0
def rightTime (d : GeneralTransfer.Data) : RawSlot d := Sum.inr 0

inductive Spatial (d : GeneralTransfer.Data) : RawSlot d → Prop where
  | left (i : Fin (d.leftAxes.length+1)) : Spatial d (.inl i.succ)
  | right (i : Fin (d.rightAxes.length+1)) : Spatial d (.inr i.succ)

theorem row_cases (d : GeneralTransfer.Data) (s : RawSlot d) :
    s=leftTime d ∨ s=rightTime d ∨ Spatial d s := by
  cases s with
  | inl i => exact Fin.cases (.inl rfl) (fun a => .inr (.inr (.left a))) i
  | inr i => exact Fin.cases (.inr (.inl rfl)) (fun a => .inr (.inr (.right a))) i

theorem leftTime_pos (d : GeneralTransfer.Data) : position d (leftTime d)=0 := rfl
theorem rightTime_pos (d : GeneralTransfer.Data) : position d (rightTime d)=d.corners.length :=
  (corner_count d).symm

private theorem left_frame (d : GeneralTransfer.Data) : Axial d.L.toFrame := by
  constructor <;> norm_num [GeneralTransfer.Data.L,leftRod,lowerTimeZero,upperTimeZero,spatialDet]

private theorem right_frame (d : GeneralTransfer.Data) : Axial d.right.toFrame :=
  SameSide.right_axial (⟨0,0,0,0,[]⟩ : SameSide.Data ℝ)

private theorem left_axis_frame (d : GeneralTransfer.Data) (h : Signed d) {a : ℕ}
    (ha : a≤d.leftAxes.length) : Axial (rodAt d a).toFrame := by
  cases a with
  | zero => exact left_frame d
  | succ i =>
    have hi : i<d.leftAxes.length := ha
    have eq : rodAt d (i+1)=d.leftAxes[i] := by
      change ((d.leftAxes++d.H::d.rightAxes)++[d.right]).getD i d.L=_
      rw [List.append_assoc,List.getD_append _ _ _ _ hi,List.getD_eq_getElem _ _ hi]
    rw [eq]
    exact (h.axes _ (List.mem_append_left _ (List.getElem_mem hi))).frame

private theorem right_axis_frame (d : GeneralTransfer.Data) (h : Signed d) {a : ℕ}
    (ha : d.leftAxes.length+2≤a) (bound : a≤d.corners.length) : Axial (rodAt d a).toFrame := by
  rcases lt_or_eq_of_le bound with lt|rfl
  · rw [corner_count] at lt
    let k := a-(d.leftAxes.length+2)
    have hk : k<d.rightAxes.length := by dsimp [k];omega
    have eq : rodAt d a=d.rightAxes[k] := by
      rw [show a=(d.leftAxes.length+(k+1))+1 by dsimp [k];omega]
      change ((d.leftAxes++d.H::d.rightAxes)++[d.right]).getD (d.leftAxes.length+(k+1)) d.L=_
      rw [List.append_assoc,List.getD_append_right _ _ _ _ (by omega),Nat.add_sub_cancel_left]
      change (d.rightAxes++[d.right]).getD k d.L=_
      rw [List.getD_append _ _ _ _ hk,List.getD_eq_getElem _ _ hk]
    rw [eq]
    exact (h.axes _ (List.mem_append_right _ (List.getElem_mem hk))).frame
  · rw [rodAt_end];exact right_frame d

theorem spatial_row (d : GeneralTransfer.Data) {s : RawSlot d} (hs : Spatial d s) : nativeRow d s=2 := by
  cases hs <;> rfl

theorem spatial_pos (d : GeneralTransfer.Data) {s : RawSlot d} (hs : Spatial d s) :
    position d s≤d.corners.length := by
  rw [corner_count]
  cases hs with
  | left i => change i.val≤_;omega
  | right i => change rightSite d i+1≤_;unfold rightSite;omega

theorem spatial_frame (d : GeneralTransfer.Data) (h : Signed d) {s : RawSlot d} (hs : Spatial d s) :
    Axial (rodAt d (position d s)).toFrame := by
  cases hs with
  | left i => exact left_axis_frame d h (Nat.le_of_lt_succ i.isLt)
  | right i =>
    apply right_axis_frame d h _ (spatial_pos d (.right i))
    change _≤rightSite d i+1
    unfold rightSite;omega

def mCoord (d : GeneralTransfer.Data) : RawSlot d → ℝ :=
  Sum.elim (rodSources d).leftOther (rodSources d).right.axisCoord
def nCoord (d : GeneralTransfer.Data) : RawSlot d → ℝ :=
  Sum.elim (rodSources d).left.axisCoord (rodSources d).rightOther
def leftTimeCoord (d : GeneralTransfer.Data) : RawSlot d → ℝ :=
  Sum.elim (timeSlot _) 0
def rightTimeCoord (d : GeneralTransfer.Data) : RawSlot d → ℝ :=
  Sum.elim 0 (timeSlot _)

theorem infinity_entry (d : GeneralTransfer.Data) (s t : RawSlot d) :
    (rodSources d).infinity s t=mCoord d s*mCoord d t-nCoord d s*nCoord d t+
      leftTimeCoord d s*leftTimeCoord d t-rightTimeCoord d s*rightTimeCoord d t := by
  simp only [Sources.infinity,Matrix.add_apply,Matrix.sub_apply,square_entry,one_mul]
  rfl

theorem spatial_coords (d : GeneralTransfer.Data) {s : RawSlot d} (hs : Spatial d s) :
    mCoord d s=(rodAt d (position d s)).inv 2 1 ∧
    nCoord d s=(rodAt d (position d s)).inv 2 2 ∧ leftTimeCoord d s=0 ∧ rightTimeCoord d s=0 := by
  cases hs <;> simp [mCoord,nCoord,leftTimeCoord,rightTimeCoord,timeSlot,position,leftPos,
    rightPos,rodSources,leftSide,rightSide,leftSite]

theorem leftTime_coords (d : GeneralTransfer.Data) :
    mCoord d (leftTime d)=0 ∧ nCoord d (leftTime d)=0 ∧
    leftTimeCoord d (leftTime d)=1 ∧ rightTimeCoord d (leftTime d)=0 := by
  simp [leftTime,mCoord,nCoord,leftTimeCoord,rightTimeCoord,timeSlot,rodSources,leftSide]

theorem rightTime_coords (d : GeneralTransfer.Data) :
    mCoord d (rightTime d)=0 ∧ nCoord d (rightTime d)=0 ∧
    leftTimeCoord d (rightTime d)=0 ∧ rightTimeCoord d (rightTime d)=1 := by
  simp [rightTime,mCoord,nCoord,leftTimeCoord,rightTimeCoord,timeSlot,rodSources,rightSide]

end
end VacuumBlackHoles.GeneralGram.Indexed
