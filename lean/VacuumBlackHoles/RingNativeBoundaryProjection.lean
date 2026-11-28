import VacuumBlackHoles.RingEndpointTimeRows
import VacuumBlackHoles.RingBoundaryProjection

/-! The exterior finite-axis time weights bounded from below by the
two native endpoint angular readings. -/
namespace VacuumBlackHoles.GeneralGram.Indexed
noncomputable section
open SameSide GeneralTransfer RingExterior
open scoped Matrix

private theorem native_pair (d : GeneralTransfer.Data) (h : Signed d) :
    Native (leftSide d) ∧ Native (rightSide d) := by
  obtain ⟨lb,rb⟩ := exterior_time_bounds d h (original_poleMoment d h)
  obtain ⟨lp,rp⟩ := horizon_time_pivots d h lb rb
  constructor
  · apply native_left d h; rw [left_horizon_col]
    change (d.Hplus*d.leftPivot)^2=1; rw [lp];norm_num
  · apply native_right d h; rw [right_horizon_col]
    change (d.Hminus*d.rightPivot)^2=1; rw [rp];norm_num

theorem extreme_time_projection (d : GeneralTransfer.Data) (h : Signed d)
    (l : 0<d.leftAxes.length) (r : 0<d.rightAxes.length)
    (smoothL : ((rodAt d 1).inv 2 1)^2=1)
    (smoothR : ((rodAt d (lastRightSite d)).inv 2 2)^2=1) :
    let z := lastRightSite d
    upperWeight d 0/(1+upperWeight d 0*(upperCol d 0 0 0)^2)+1/upperWeight d z≤1 ∧
    lowerWeight d z/(1+lowerWeight d z*(lowerCol d z d.corners.length 0)^2)+1/lowerWeight d 0≤1 := by
  let z := lastRightSite d
  let i : Fin d.leftAxes.length := ⟨0,l⟩
  let j : Fin d.rightAxes.length := ⟨0,r⟩
  have rz : rightSite d j.castSucc=z := by simp [rightSite,z,lastRightSite,j]
  have rz0 : rightSite d 0=z := by simp [rightSite,z,lastRightSite]
  have boundary : rightPos d (axisSlot d.rightAxes.length)=d.corners.length := by
    change rightSite d 0+1=d.corners.length
    rw [rz0,corner_count];rfl
  have tb : rightPos d 0=d.corners.length := (corner_count d).symm
  obtain ⟨nl,nr⟩ := native_pair d h
  obtain ⟨timeR,timeL⟩ := split_extreme_columns d h l r
  have U := first_remote_projection (leftSide d) nl (rodSources d).leftOther _ (rodSources d).rightAcross
    (fun a => (right_upper_pos d h a).le) ((rodSources d).left_moment (original_poleMoment d h)) j
    (by change upperCol d (rightSite d j.castSucc) 0 0=0; rw [rz]; exact timeR)
  have V := first_remote_projection (rightSide d) nr (rodSources d).rightOther _ (rodSources d).leftAcross
    (fun a => (left_lower_pos d h a).le) ((rodSources d).right_moment (original_poleMoment d h)) i
    (by change lowerCol d 0 (rightPos d 0) 0=0; rw [tb]; exact timeL)
  change upperWeight d 0/(1+upperWeight d 0*(upperCol d 0 0 0)^2)+upperWeight d (rightSite d j.castSucc)*
      (upperCol d (rightSite d j.castSucc) 0 2)^2≤1 at U
  change lowerWeight d (rightSite d 0)/(1+lowerWeight d (rightSite d 0)*
      (lowerCol d (rightSite d 0) (rightPos d 0) 0)^2)+lowerWeight d 0*
      (lowerCol d 0 (rightPos d (axisSlot d.rightAxes.length)) 2)^2≤1 at V
  rw [rz] at U
  rw [rz0,tb,boundary] at V
  have posU := right_upper_pos d h j
  rw [rz] at posU
  have posL : 0<lowerWeight d 0 := left_lower_pos d h i
  have reciprocal {w c t : ℝ} (p : 0<w) (eq : w*c=t) (unit : t^2=1) : w*c^2=1/w := by
    rw [eq_div_iff p.ne',←unit,←eq];ring
  rw [reciprocal posU (terminal_mixed_weight d h r) smoothR] at U
  rw [reciprocal posL (initial_mixed_weight d h l) smoothL] at V
  exact ⟨U,V⟩

private theorem strength {P Q x : ℝ} (gt : 1<Q) (xpos : 0≤x)
    (projection : P/(1+x)+1/Q≤1) : P-1+P/(Q-1)≤x := by
  have Pq : P*Q≤(1+x)*(Q-1) := by
    have q : 0<Q := by linarith
    have t : P/(1+x) ≤ (Q-1)/Q := by rw [sub_div,div_self q.ne']; linarith
    exact (div_le_div_iff₀ (by positivity) q).mp t |>.trans (le_of_eq (mul_comm _ _))
  have z : P/(Q-1)≤x-(P-1) := (div_le_iff₀ (by linarith : 0<Q-1)).mpr (by nlinarith only [Pq])
  linarith only [z]

theorem boundary_time_weights (d : GeneralTransfer.Data) (h : Signed d)
    (l : 0<d.leftAxes.length) (r : 0<d.rightAxes.length)
    (smoothL : ((rodAt d 1).inv 2 1)^2=1) (smoothR : ((rodAt d (lastRightSite d)).inv 2 2)^2=1)
    (leftBal : upperWeight d 0=lowerWeight d 0)
    (rightBal : upperWeight d (lastRightSite d)=lowerWeight d (lastRightSite d))
    (lp : 1<upperWeight d 0) (rq : 1<lowerWeight d (lastRightSite d)) :
    let P := upperWeight d 0
    let Q := lowerWeight d (lastRightSite d)
    P-1+P/(Q-1)≤P*(upperCol d 0 0 0)^2 ∧
    Q-1+Q/(P-1)≤Q*(lowerCol d (lastRightSite d) d.corners.length 0)^2 := by
  obtain ⟨U,V⟩ := extreme_time_projection d h l r smoothL smoothR
  rw [rightBal] at U
  rw [←leftBal] at V
  exact ⟨strength rq (mul_nonneg (by linarith) (sq_nonneg _)) U,
    strength lp (mul_nonneg (by linarith) (sq_nonneg _)) V⟩

#print axioms boundary_time_weights
end
end VacuumBlackHoles.GeneralGram.Indexed
