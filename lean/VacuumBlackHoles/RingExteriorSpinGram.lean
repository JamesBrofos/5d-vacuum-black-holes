import VacuumBlackHoles.RingEndpointTimeRows

/-! The exterior time and angular moments of both original semi-infinite
axes, with each side oriented toward the horizon. -/
namespace VacuumBlackHoles.GeneralGram.Indexed.Spin
noncomputable section
open Matrix SameSide GeneralTransfer RingExterior Finset
open scoped Matrix

inductive End | left | right

def End.rod (e : End) (d : GeneralTransfer.Data) := match e with | .left => 0 | .right => d.corners.length
def End.outer (e : End) (d : GeneralTransfer.Data) := match e with | .left => 0 | .right => lastRightSite d
def End.horizon (e : End) (d : GeneralTransfer.Data) := match e with
  | .left => d.firstPart.length+1 | .right => d.firstPart.length
def End.weight (e : End) (d : GeneralTransfer.Data) := match e with | .left => upperWeight d | .right => lowerWeight d
def End.col (e : End) (d : GeneralTransfer.Data) (i : ℕ) := match e with
  | .left => upperCol d i 0 | .right => lowerCol d i d.corners.length
def End.sgn (e : End) : ℝ := match e with | .left => -1 | .right => 1

def End.timeSlot (e : End) (d : GeneralTransfer.Data) : RawSlot d := match e with
  | .left => leftTime d | .right => rightTime d
def End.angularSlot (e : End) (d : GeneralTransfer.Data) : RawSlot d := match e with
  | .left => .inl (axisSlot _) | .right => .inr (axisSlot _)

theorem exterior_slot_data (e : End) (d : GeneralTransfer.Data) :
    let s:=e.timeSlot d
    let t:=e.angularSlot d
    position d s=e.rod d ∧ position d t=e.rod d ∧ nativeRow d s=0 ∧ nativeRow d t=2 ∧
    (rodSources d).infinity s s= -e.sgn ∧ (rodSources d).infinity s t=0 ∧
    (rodSources d).infinity t t=e.sgn := by
  cases e with
  | left =>
    have ts := leftTime_coords d
    have as' := spatial_coords d (Spatial.left (0:Fin (d.leftAxes.length+1)))
    let t : RawSlot d := Sum.inl (axisSlot _)
    change mCoord d t=_ ∧ nCoord d t=_ ∧ leftTimeCoord d t=0 ∧ rightTimeCoord d t=0 at as'
    have pos : position d t=0 := rfl
    rw [pos,rodAt_left] at as'
    norm_num [t,GeneralTransfer.Data.L,leftRod] at as'
    obtain ⟨tm,tn,tl,tr⟩ := as'
    refine ⟨rfl,rfl,rfl,rfl,?_,?_,?_⟩ <;>
      norm_num [End.timeSlot,End.angularSlot,End.sgn,infinity_entry,ts.1,ts.2.1,ts.2.2.1,ts.2.2.2,tm,tn,tl,tr]
  | right =>
    have ts := rightTime_coords d
    have as' := spatial_coords d (Spatial.right (0:Fin (d.rightAxes.length+1)))
    let t : RawSlot d := Sum.inr (axisSlot _)
    change mCoord d t=_ ∧ nCoord d t=_ ∧ leftTimeCoord d t=0 ∧ rightTimeCoord d t=0 at as'
    have pos : position d t=d.corners.length := by
      change rightSite d 0+1=d.corners.length
      simp [rightSite,corner_count]
    rw [pos,rodAt_end] at as'
    norm_num [t,GeneralTransfer.Data.right] at as'
    obtain ⟨tm,tn,tl,tr⟩ := as'
    refine ⟨rightTime_pos d,pos,rfl,rfl,?_,?_,?_⟩ <;>
      norm_num [End.timeSlot,End.angularSlot,End.sgn,infinity_entry,ts.1,ts.2.1,ts.2.2.1,ts.2.2.2,tm,tn,tl,tr]

theorem at_position (e : End) (d : GeneralTransfer.Data) (i : ℕ) (hi : i<d.corners.length)
    (s t : RawSlot d) (ps : position d s=e.rod d) (pt : position d t=e.rod d) :
    rawPole d i s t=e.sgn*(e.weight d i*e.col d i (nativeRow d s)*e.col d i (nativeRow d t)) := by
  cases e with
  | left =>
    change position d s=0 at ps
    change position d t=0 at pt
    simp [rawPole,square_entry,allLower,allUpper,ps,pt,lower_outside d i 0 _ (Nat.zero_le i),
      End.sgn,End.col,End.weight];ring
  | right =>
    change position d s=d.corners.length at ps
    change position d t=d.corners.length at pt
    simp [rawPole,square_entry,allLower,allUpper,ps,pt,upper_outside d i d.corners.length _ hi,
      End.sgn,End.col,End.weight];ring

theorem exterior_moments (e : End) (d : GeneralTransfer.Data) (h : Signed d) :
    (∑i∈range d.corners.length,e.weight d i*(e.col d i 0)^2)= -1 ∧
    (∑i∈range d.corners.length,e.weight d i*e.col d i 0*e.col d i 2)=0 ∧
    (∑i∈range d.corners.length,e.weight d i*(e.col d i 2)^2)=1 := by
  obtain ⟨ps,pt,rs,rt,ss,st,tt⟩ := exterior_slot_data e d
  have entry (s t : RawSlot d) (us : position d s=e.rod d) (ut : position d t=e.rod d) :
      e.sgn*(∑i∈range d.corners.length,e.weight d i*e.col d i (nativeRow d s)*e.col d i (nativeRow d t))=
        (rodSources d).infinity s t := by
    rw [mul_sum]
    have moment := congrArg (fun M : Matrix (RawSlot d) (RawSlot d) ℝ => M s t)
      ((raw_node_sum d).trans (original_poleMoment d h))
    simp only [Matrix.sum_apply] at moment
    exact (sum_congr rfl (fun i hi => (at_position e d i (mem_range.mp hi) s t us ut).symm)).trans moment
  have a := entry _ _ ps ps
  have b := entry _ _ ps pt
  have c := entry _ _ pt pt
  rw [rs,ss] at a
  rw [rs,rt,st] at b
  rw [rt,tt] at c
  cases e <;> simp only [End.sgn,one_mul,neg_one_mul,neg_neg,neg_zero,neg_eq_iff_eq_neg,
    mul_assoc,←sq] at a b c ⊢ <;> exact ⟨a,b,c⟩

#print axioms exterior_moments
end
end VacuumBlackHoles.GeneralGram.Indexed.Spin
