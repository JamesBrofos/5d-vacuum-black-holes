import VacuumBlackHoles.RingNativeTimePartitions
import VacuumBlackHoles.RingReflectedTimeMeasures

/-! The terminal shifted exterior spin reading, with its distance-weighted
mass from every earlier pole of the same time row. -/
namespace VacuumBlackHoles.GeneralGram.Indexed.SpatialPeriod
noncomputable section
open GeneralTransfer SameSide Spin ProjectedSpin

theorem terminal_time_column (d : GeneralTransfer.Data) (h : Signed d) :
    lowerCol d (lastRightSite d) d.corners.length 0=d.right.lower.1 := by
  let z := lastRightSite d
  have endN : z+1=d.corners.length := by dsimp only [z];rw [lastRightSite,corner_count]
  have it : z < d.corners.length := by omega
  have own := congrFun (ReturningRow.lower_own_vector d h z it) 0
  rwa [right_node_part d z it,endN,rodAt_end] at own

theorem reflected_initial_time (d : GeneralTransfer.Data) :
    (Reversal.mirror d).L.upper.1= -d.right.lower.1 := by
  rw [←Reversal.right_new]
  change ((0 : ℝ×ℝ)-d.right.lower).1= -d.right.lower.1
  simp

theorem reflected_initial_mass (d : GeneralTransfer.Data) (h : Signed d) :
    (Reversal.mirror d).B*initialMass (Reversal.mirror d)=rightTimeMassAt d (lastRightSite d) := by
  let m := Reversal.mirror d
  let z := lastRightSite d
  have mh := Reversal.signed d h
  have it : z < d.corners.length := by dsimp [z,lastRightSite];rw [corner_count];omega
  have atZ := (outer_positions d).2
  have member := (node_parts d h _ _ _ (cutAt d z it)).1
  change (nodeAt d (lastRightSite d)).atY∈d.nodes at member
  rw [atZ] at member
  have pole := Reversal.reflected_time_pole d h member
  rw [sub_self] at pole
  have x := (indexed_time_poles m mh 0 (by rw [corner_count];omega)).1
  rw [(outer_positions m).1,(initial_shift m mh).1] at x
  have y := (indexed_time_poles d h z it).2
  change leftPressureWeight d (nodeAt d (lastRightSite d)).atY=_ at y
  rw [atZ] at y
  change m.B*(upperWeight m 0*m.L.upper.1^2)=_
  rw [←x,show rightPressureWeight m 0=leftPressureWeight d d.Z from pole,y,Reversal.sites d |>.2]
  simp only [rightTimeMassAt,atZ,mul_assoc,z]

/-- Completing the exterior time direction costs at most the right length
times its entire nonterminal mass, before choosing either physical spin sign. -/
theorem terminal_shifted_cauchy (d : GeneralTransfer.Data) (h : Signed d) (lat : AdmissibleLattice d)
    (bal : d.Balanced) (left : 0 < d.leftAxes.length) (right : 0 < d.rightAxes.length) :
    (rightBudget d+d.right.lower.1*d.j1)^2 ≤
      (d.Z-d.B)*(rightBudget d-rightTimeMassAt d (lastRightSite d)) := by
  let m := Reversal.mirror d
  have mh := Reversal.signed d h
  have mb := Reversal.balanced d h bal
  have ml := Reversal.lattice d lat
  have le : 0 < m.leftAxes.length := by simpa [m,Reversal.mirror] using right
  have ri : 0 < m.rightAxes.length := by simpa [m,Reversal.mirror] using left
  obtain ⟨lu,ru⟩ := split_lattice_units m ml le ri
  obtain ⟨lb,rb⟩ := extreme_balances m mh mb le ri
  have pg := (split_pressure_squares m mh le ri lu ru lb rb).2.2.1
  have value : firstValue m (timeSquare m) 1 < 1 := by
    rw [first_shifted_value m mh le lu,←lb]
    have pp := zero_lt_one.trans pg
    exact (div_lt_iff₀ (mul_pos pp pp)).mpr (by nlinarith only [pg,mul_pos pp (sub_pos.mpr pg)])
  have cap := positive_cost_bound m mh mb value
  have cost : shiftedCost m ≤ 1 := by
    have tp := mul_pos (adjacent_positive m mh).1 mh.upperH
    linarith only [cap,mul_nonneg (sq_nonneg m.L.upper.1) tp.le]
  obtain ⟨mass,_,cs⟩ := inner_cauchy m mh
  have extent : 0≤m.A := by
    have loc := (split_locations m mh le ri).2.2.1
    rw [(outer_positions m).1] at loc;exact loc.le
  have bound := cs.trans (mul_le_of_le_one_right (mul_nonneg extent mass) cost)
  have measure : m.B*initialMass m+innerMass m=rightBudget d :=
    (left_budget_as_inner m mh).symm.trans (Reversal.reflected_time_budget d h)
  have total : innerMass m=rightBudget d-rightTimeMassAt d (lastRightSite d) := by
    have head := reflected_initial_mass d h
    change m.B*initialMass m=_ at head
    linarith only [measure,head]
  rw [measure,total,Reversal.sites d |>.1,reflected_initial_time] at bound
  change (rightBudget d- -d.right.lower.1*d.j1)^2 ≤ _ at bound
  simpa only [neg_mul,sub_neg_eq_add] using bound

/-- The larger terminal pivot forces a time reading of magnitude above one. -/
theorem larger_terminal_time (d : GeneralTransfer.Data) (h : Signed d) (lat : AdmissibleLattice d)
    (bal : d.Balanced) (left : 0 < d.leftAxes.length) (right : 0 < d.rightAxes.length)
    (order : upperWeight d 0 ≤ lowerWeight d (lastRightSite d)) : 1 < |d.right.lower.1| := by
  let P := upperWeight d 0
  let Q := lowerWeight d (lastRightSite d)
  obtain ⟨lu,ru⟩ := split_lattice_units d lat left right
  obtain ⟨lb,rb⟩ := extreme_balances d h bal left right
  obtain ⟨_,_,pg,qg⟩ := split_pressure_squares d h left right lu ru lb rb
  have time := (boundary_time_weights d h left right lu ru lb rb pg qg).2
  rw [terminal_time_column d h] at time
  have frac : 1 < Q/(P-1) := (lt_div_iff₀ (sub_pos.mpr pg)).mpr (by change upperWeight d 0 ≤ _ at order;dsimp [P,Q];linarith only [order])
  have sq : 1 < d.right.lower.1^2 := by
    apply (mul_lt_mul_iff_right₀ (zero_lt_one.trans qg)).mp
    change Q-1+Q/(P-1) ≤ Q*d.right.lower.1^2 at time
    change Q*1 < Q*d.right.lower.1^2
    linarith only [time,frac]
  exact (sq_lt_sq₀ zero_le_one (abs_nonneg _)).mp (by simpa only [one_pow,sq_abs] using sq)

private theorem shifted_reading_bound {E X e j α u : ℝ} (ep : 0 < e) (xp : 0≤X) (ap : 1 < |α|)
    (mass : E=|α| * u+X) (shift : (E-α*j)^2≤e*X) (size : e < u^2) : u-|j| < u^2/4 := by
  let t := |α|
  have tp : 0 < t := zero_lt_one.trans ap
  have sa := Real.sq_sqrt ep.le
  have sx := Real.sq_sqrt xp
  have sqrtBound : E-α*j≤Real.sqrt e*Real.sqrt X := by
    apply (le_abs_self _).trans
    apply (sq_le_sq₀ (abs_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).mp
    simpa only [sq_abs,mul_pow,sa,sx] using shift
  have comp : α*j≤t * |j| := by simpa only [t,abs_mul] using le_abs_self (α*j)
  have completed : t*(u-|j|)≤e/4 := by
    change E=t*u+X at mass
    nlinarith only [sqrtBound,comp,mass,sa,sx,sq_nonneg (Real.sqrt e/2-Real.sqrt X)]
  have scale : e < t*u^2 := size.trans_le (le_mul_of_one_le_left (sq_nonneg u) ap.le)
  apply (mul_lt_mul_iff_right₀ tp).mp
  linarith only [completed,scale]

theorem terminal_shifted_reading (d : GeneralTransfer.Data) (h : Signed d) (lat : AdmissibleLattice d)
    (bal : d.Balanced) (left : 2≤d.leftAxes.length) (right : 0 < d.rightAxes.length)
    (order : upperWeight d 0 ≤ lowerWeight d (lastRightSite d)) :
    |terminalSpinReading d|-|d.j1| < |terminalSpinReading d|^2/4 := by
  let z := lastRightSite d
  let Q := lowerWeight d z
  let a := d.right.lower.1
  let e := d.Z-d.B
  let W := d.Z-d.A
  let u := |terminalSpinReading d|
  have loc := (split_locations d h (by omega) right).2.2.2
  rw [(outer_positions d).2] at loc
  have ep : 0 < e := sub_pos.mpr loc
  have wp : 0 < W := sub_pos.mpr ((lt_add_of_pos_right d.A h.horizon).trans loc)
  have ew : e < W := by dsimp only [e,W,GeneralTransfer.Data.B];linarith only [h.horizon]
  obtain ⟨lu,ru⟩ := split_lattice_units d lat (by omega) right
  obtain ⟨lb,rb⟩ := extreme_balances d h bal (by omega) right
  obtain ⟨_,pq,_,qg⟩ := split_pressure_squares d h (by omega) right lu ru lb rb
  have qpos : 0 < Q := zero_lt_one.trans qg
  have ap := larger_terminal_time d h lat bal (by omega) right order
  have cap := (pressures_lower d h e ep).1
  have len : lastDistance d=e := by simp [lastDistance,e,(outer_positions d).2]
  rw [len] at pq
  rw [←pq] at cap
  change 1+1/e ≤ Q^2 at cap
  have qsq : 1 < e*Q^2 := by
    have b := mul_le_mul_of_nonneg_left cap ep.le
    have en : e*(1+1/e)=e+1 := by field_simp
    rw [en] at b;linarith only [b,ep]
  have val : u=W*Q * |a| := by
    simp only [u,terminalSpinReading,terminal_time_column d h,abs_mul,abs_neg,abs_of_pos wp,abs_of_pos qpos,W,Q,a,z]
  have size : e < u^2 := by
    have one : 1 < (W*Q)^2/e := (lt_div_iff₀ ep).mpr (by
      have t₁ := mul_lt_mul_of_pos_left qsq ep
      have t₂ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ep.le ew.le 2) (sq_nonneg Q)
      nlinarith only [t₁,t₂])
    have g := (lt_div_iff₀ ep).mp one
    have larg : 1 ≤ |a|^2 := (one_le_sq_iff₀ (abs_nonneg a)).mpr ap.le
    rw [val,mul_pow]
    exact (show e < (W*Q)^2 by simpa only [one_mul] using g).trans_le (le_mul_of_one_le_right (sq_nonneg _) larg)
  obtain ⟨_,budget,_⟩ := split_time_partitions d h left right
  have term : rightTimeMassAt d z=|a| * u := by
    rw [rightTimeMassAt,(outer_positions d).2,terminal_time_column d h,val]
    change W*Q*a^2=|a| * (W*Q * |a|)
    rw [show |a| * (W*Q * |a|)=(W*Q) * |a|^2 by ring,sq_abs]
  have cs := terminal_shifted_cauchy d h lat bal (by omega) right
  apply shifted_reading_bound (X:=terminalTailMass d) (E:=rightBudget d) (e:=e) (α:= -a) ep _ (by simpa only [abs_neg] using ap) _ _ size
  · have bound := (split_time_partitions d h left right).2.2
    have yn : 0≤leftPressureWeight d d.B := (pressure_weights_nonneg d h).2 _ (by
      have atB := (node_parts d h _ _ _ (cutAt d (d.firstPart.length+1) (horizon_index_lt d))).1
      rw [node_horizon_upper] at atB
      exact Finset.mem_filter.mpr ⟨atB,lt_add_of_pos_right _ h.horizon⟩)
    exact (mul_nonneg h.horizon.le yn).trans bound
  · rw [abs_neg];exact budget.trans (by rw [term])
  · rw [budget] at cs
    simp only [add_sub_cancel_left,neg_mul,sub_neg_eq_add] at cs ⊢
    simpa only [budget,a,e] using cs

#print axioms terminal_shifted_cauchy
#print axioms larger_terminal_time
#print axioms terminal_shifted_reading
end
end VacuumBlackHoles.GeneralGram.Indexed.SpatialPeriod
