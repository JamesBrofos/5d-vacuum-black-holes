import VacuumBlackHoles.RingNativeBoundaryProjection
import VacuumBlackHoles.RingOuterPressureMeasure
import VacuumBlackHoles.RingSplitBudgetArithmetic

/-! A bound on the normalized horizon from only the two extreme ordinary
corner balances of a split native diagram, with arbitrary interior axes. -/
namespace VacuumBlackHoles.GeneralGram.Indexed
noncomputable section
open GeneralTransfer PublishedGeometry RingSplitBudget

theorem split_pressure_squares (d : GeneralTransfer.Data) (h : Signed d)
    (l : 0<d.leftAxes.length) (r : 0<d.rightAxes.length)
    (smoothL : ((rodAt d 1).inv 2 1)^2=1) (smoothR : ((rodAt d (lastRightSite d)).inv 2 2)^2=1)
    (leftBal : upperWeight d 0=lowerWeight d 0)
    (rightBal : upperWeight d (lastRightSite d)=lowerWeight d (lastRightSite d)) :
    let P := upperWeight d 0
    let Q := lowerWeight d (lastRightSite d)
    P^2=leftPressure d (firstDistance d) ∧ Q^2=rightPressure d (lastDistance d) ∧ 1<P ∧ 1<Q := by
  obtain ⟨L,R⟩ := outer_pressure_products d h l r smoothL smoothR
  rw [←leftBal,←sq] at L
  rw [rightBal,←sq] at R
  have p : 0<upperWeight d 0 := left_upper_pos d h 0
  have q := right_lower_pos d h 0
  rw [show rightSite d 0=lastRightSite d by simp [rightSite,lastRightSite]] at q
  obtain ⟨_,_,xl,xr⟩ := split_locations d h l r
  have pd : 0<firstDistance d := sub_pos.mpr xl
  have pe : 0<lastDistance d := sub_pos.mpr xr
  have bp := (pressures_lower d h _ pd).2
  have bq := (pressures_lower d h _ pe).1
  rw [←L] at bp
  rw [←R] at bq
  have gt {x s : ℝ} (px : 0<x) (ps : 0<s) (scale : 1+1/s≤x^2) : 1<x := by
    by_contra! small
    nlinarith only [scale,one_div_pos.mpr ps,mul_nonneg (sub_nonneg.mpr small) (show 0≤1+x by positivity)]
  exact ⟨L,R,gt p pd bp,gt q pe bq⟩

/-- Every signed split diagram with both outer ordinary corners smooth and
balanced has a short normalized horizon and a large exterior doubled residue. -/
theorem split_outer_horizon_bound (d : GeneralTransfer.Data) (h : Signed d)
    (l : 0<d.leftAxes.length) (r : 0<d.rightAxes.length)
    (smoothL : ((rodAt d 1).inv 2 1)^2=1) (smoothR : ((rodAt d (lastRightSite d)).inv 2 2)^2=1)
    (leftBal : upperWeight d 0=lowerWeight d 0)
    (rightBal : upperWeight d (lastRightSite d)=lowerWeight d (lastRightSite d)) :
    d.h<1/50 ∧ 7<max (upperWeight d 0) (lowerWeight d (lastRightSite d)) := by
  let P := upperWeight d 0
  let Q := lowerWeight d (lastRightSite d)
  let a := P-1
  let b := Q-1
  let dd := firstDistance d
  let ee := lastDistance d
  let X := P*(upperCol d 0 0 0)^2
  let Y := Q*(lowerCol d (lastRightSite d) d.corners.length 0)^2
  obtain ⟨lp,rq,pgt,qgt⟩ := split_pressure_squares d h l r smoothL smoothR leftBal rightBal
  obtain ⟨_,_,xl,xr⟩ := split_locations d h l r
  have pd : 0<dd := sub_pos.mpr xl
  have pe : 0<ee := sub_pos.mpr xr
  have pa : 0<a := sub_pos.mpr pgt
  have pb : 0<b := sub_pos.mpr qgt
  have ph := h.horizon
  have hZ : 0<dd+d.h+ee := by positivity
  obtain ⟨U,V⟩ := boundary_time_weights d h l r smoothL smoothR leftBal rightBal pgt qgt
  have hu : outer a b≤X := by simpa [outer,a,b,P,Q,X] using U
  have hv : outer b a≤Y := by simpa [outer,a,b,P,Q,Y] using V
  have budget := split_extreme_budget d h l r
  have farL : d.B-(nodeAt d 0).atY=d.h+dd := by dsimp [dd,firstDistance,GeneralTransfer.Data.B];ring
  have farR : (nodeAt d (lastRightSite d)).atY-d.A=d.h+ee := by
    dsimp [ee,lastDistance,GeneralTransfer.Data.B];ring
  rw [farL,farR] at budget
  have mass : (d.h+dd)*outer a b+(d.h+ee)*outer b a≤1-d.h :=
    (add_le_add (mul_le_mul_of_nonneg_left hu (by positivity : 0≤d.h+dd))
      (mul_le_mul_of_nonneg_left hv (by positivity : 0≤d.h+ee))).trans budget
  obtain ⟨L,R⟩ := retained_endpoint_pressures d h l r
  rw [(indexed_time_poles d h _ (by rw [lastRightSite,corner_count];omega)).2,←lp] at L
  rw [(indexed_time_poles d h 0 (by rw [corner_count];omega)).1,←rq] at R
  have recL := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hv (by positivity : 0≤d.h+ee)) hZ.le
  have recR := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hu (by positivity : 0≤d.h+dd)) hZ.le
  change 1+Y*(d.h+ee)/(dd+d.h+ee)≤dd*(P^2-1) at L
  change 1+X*(d.h+dd)/(dd+d.h+ee)≤ee*(Q^2-1) at R
  have pressureD : 1+(d.h+ee)*outer b a/(dd+d.h+ee)≤dd*(a*(a+2)) := by
    rw [show a*(a+2)=P^2-1 by dsimp [a];ring]
    rw [mul_comm Y] at L
    exact (add_le_add_right recL 1).trans L
  have pressureE : 1+(d.h+dd)*outer a b/(dd+d.h+ee)≤ee*(b*(b+2)) := by
    rw [show b*(b+2)=Q^2-1 by dsimp [b];ring]
    rw [mul_comm X] at R
    exact (add_le_add_right recR 1).trans R
  rcases le_total b a with order|order
  · obtain ⟨bound,big⟩ := split_bound pd pe ph pa pb order pressureD pressureE mass
    exact ⟨bound,(show 7<P by dsimp [a] at big;linarith only [big]).trans_le (le_max_left _ _)⟩
  · have flip : dd+d.h+ee=ee+d.h+dd := by ring
    rw [flip] at pressureD pressureE
    rw [add_comm ((d.h+dd)*_)] at mass
    obtain ⟨bound,big⟩ := split_bound pe pd ph pb pa order pressureE pressureD mass
    exact ⟨bound,(show 7<Q by dsimp [b] at big;linarith only [big]).trans_le (le_max_right _ _)⟩

/-- In particular the estimate applies to every fully balanced admissible
native split diagram. No restriction on horizon index or spin is needed. -/
theorem balanced_split_horizon_bound (d : GeneralTransfer.Data) (h : Signed d)
    (lat : AdmissibleLattice d) (bal : d.Balanced) (l : 0<d.leftAxes.length) (r : 0<d.rightAxes.length) :
    d.h<1/50 ∧ 7<max (upperWeight d 0) (lowerWeight d (lastRightSite d)) := by
  obtain ⟨sL,sR⟩ := split_lattice_units d lat l r
  obtain ⟨_,_,xl,xr⟩ := split_locations d h l r
  have gap : d.A<d.B := lt_add_of_pos_right _ h.horizon
  apply split_outer_horizon_bound d h l r sL sR
  · have p := bal _ _ _ (cutAt d 0 (by rw [corner_count];omega)) xl.ne (xl.trans gap).ne
    unfold upperWeight lowerWeight
    linarith only [p]
  · have p := bal _ _ _ (cutAt d (lastRightSite d) (by rw [lastRightSite,corner_count];omega))
      (gap.trans xr).ne' xr.ne'
    unfold upperWeight lowerWeight
    linarith only [p]

#print axioms split_outer_horizon_bound
#print axioms balanced_split_horizon_bound
end
end VacuumBlackHoles.GeneralGram.Indexed
