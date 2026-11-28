import VacuumBlackHoles.RingReturningHorizonBound
import VacuumBlackHoles.RingSixPressureDifference
import VacuumBlackHoles.GeneralCornerPressureProduct

/-! At every finite axis of a one-sided diagram, the time measure on the
opposite side has one point. This identifies the pressure in the general
signed corner theorem with the scalar pressure used in the ring bounds. -/
namespace VacuumBlackHoles.GeneralGram.Indexed.HorizonRow
noncomputable section
open SameSide GeneralTransfer Matrix Finset
open scoped Matrix

theorem one_sided_time_support (d : GeneralTransfer.Data) (h : Signed d) (left : d.leftAxes=[]) :
    leftTimeNodes d={0} := by
  obtain ⟨_,a,b,_⟩ := head_sites d left
  have first : d.firstPart=[] := by simp [GeneralTransfer.Data.firstPart,left,junctions]
  have zero : (0:ℝ)∈d.nodes := a ▸ (node_parts d h _ _ _ (corners_horizon d)).1
  ext z
  simp only [leftTimeNodes,mem_filter,mem_singleton]
  constructor
  · rintro ⟨hz,lt⟩
    have mem : z=d.A ∨ z=d.B ∨ z∈d.lastPart.map Corner.atY := by
      simpa [GeneralTransfer.Data.nodes,corners_horizon d,afterH_start d,first,
        GeneralTransfer.Data.horizonLower,GeneralTransfer.Data.horizonUpper] using hz
    rcases mem with eq|eq|other
    · exact eq.trans a
    · exact (lt.ne eq).elim
    · obtain ⟨k,hk,rfl⟩ := List.mem_map.mp other
      exact ((after_horizon d h hk).not_gt lt).elim
  · rintro rfl
    exact ⟨zero,b ▸ h.horizon⟩

theorem right_pressure_one_sided (d : GeneralTransfer.Data) (h : Signed d) (left : d.leftAxes=[]) (s : ℝ) :
    rightPressure d s=SixSpin.pressure d.h (d.j2*d.L.upper.1) s := by
  obtain ⟨n,a,b,_⟩ := head_sites d left
  have top : 1<d.corners.length := by simpa [n] using horizon_index_lt d
  have init : nodeAt d 0=d.horizonLower := by simpa [n] using node_horizon_lower d
  have w := (indexed_time_poles d h 0 (by omega)).1
  have u : upperWeight d 0=d.Dplus := by simpa [n] using (weights_horizon_lower d).1
  rw [init,show d.horizonLower.atY=0 from a,u,(first_two_columns d h left).1] at w
  rw [rightPressure,pressureSum,one_sided_time_support d h left]
  simp only [sum_singleton,w,b,sub_zero,SixSpin.pressure,(first_time_identities d h left).2]
  ring

theorem nonnegative_weighted_spin (d : GeneralTransfer.Data) (h : Signed d) (left : d.leftAxes=[]) :
    0≤d.j2*d.L.upper.1 := by
  rw [(first_time_identities d h left).2]
  nlinarith only [mul_nonneg (mul_pos h.horizon (adjacent_positive d h).1).le (sq_nonneg d.L.upper.1)]

theorem right_ordinary_pressure (d : GeneralTransfer.Data) (h : Signed d) (left : d.leftAxes=[])
    (balanced : d.Balanced) (j : ℕ) (hj : j<d.lastPart.length)
    (smooth : (axisCross (nodeAt d (j+2)).left.toFrame (nodeAt d (j+2)).right.toFrame)^2=1) :
    let i := j+2
    let s := (nodeAt d i).atY-d.h
    0<s ∧ 0<upperWeight d i ∧ lowerWeight d i=upperWeight d i ∧
      (upperWeight d i)^2=SixSpin.pressure d.h (d.j2*d.L.upper.1) s := by
  let pre := d.lastPart.take j
  let node := d.lastPart[j]
  let post := d.lastPart.drop (j+1)
  have cut : d.lastPart=pre++node::post := by
    rw [←List.drop_eq_getElem_cons hj,List.take_append_drop]
  have first : d.firstPart=[] := by simp [GeneralTransfer.Data.firstPart,left,junctions]
  have rods : d.corners=d.horizonLower::d.horizonUpper::d.lastPart := by rw [corners_horizon,afterH_start,first];rfl
  have hi : j+2<d.corners.length := by simp [rods];omega
  have n : nodeAt d (j+2)=node := by
    simp only [nodeAt,rods,List.getD_cons_succ]
    exact List.getD_eq_getElem _ _ hj
  have t : d.toUpper++d.horizonUpper::pre=beforeAt d (j+2) := by simp [GeneralTransfer.Data.toUpper,first,beforeAt,rods,pre]
  have z : post=afterAt d (j+2) := by simp [post,afterAt,rods]
  rw [n] at smooth
  have e := right_corner_pressure d h pre node post cut
  have bl := (head_sites d left).2.2.1
  have gap : 0<node.atY-d.h := by simpa only [bl] using e.1
  have lo : d.A<node.atY := by linarith [h.horizon,(head_sites d left).2.1]
  have k := balanced _ _ _ (cutAt d (j+2) hi)
    (by rw [n];exact lo.ne') (by rw [n,bl];exact (sub_pos.mp gap).ne')
  have up : 0<upperWeight d (j+2) := mul_pos_of_neg_of_neg (by norm_num) (h.upperAxis _ _ _ (cutAt d _ hi)
    (by rw [n,bl];exact (sub_pos.mp gap).ne'))
  have eq : lowerWeight d (j+2)=upperWeight d (j+2) := by unfold lowerWeight upperWeight;linarith only [k]
  have prod := e.2.1
  rw [t,z,←n] at prod
  change upperWeight d (j+2)*lowerWeight d (j+2)=_ at prod
  rw [eq,←sq,n,smooth,one_mul,bl,right_pressure_one_sided d h left] at prod
  exact ⟨n ▸ gap,up,eq,by simpa only [n] using prod⟩

#print axioms right_pressure_one_sided
#print axioms right_ordinary_pressure
end
end VacuumBlackHoles.GeneralGram.Indexed.HorizonRow
