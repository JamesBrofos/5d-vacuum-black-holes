import VacuumBlackHoles.RingExteriorSpinBound
import VacuumBlackHoles.RingOuterPressureMeasure

/-! In a balanced primitive diagram a vanishing asymptotic angular momentum
forbids every finite axis between the corresponding exterior axis and horizon. -/
namespace VacuumBlackHoles.GeneralGram.Indexed.Spin
noncomputable section
open Matrix SameSide GeneralTransfer
open scoped Matrix

private theorem incompatible {u s g : ℝ} (spos : 0<s) (up : 0<u) (small : u≤1)
    (lower : 1+1/s≤g) (eq : u^2=g) : False := by
  rw [←eq] at lower
  nlinarith only [lower,one_div_pos.mpr spos,mul_nonneg (sub_nonneg.mpr small) (show 0≤1+u by positivity)]

theorem left_balance_needs_spin (d : GeneralTransfer.Data) (h : Signed d) (l : 0<d.leftAxes.length)
    (unit : ((rodAt d 1).inv 2 1)^2=1) (balance : upperWeight d 0=lowerWeight d 0) : d.j2≠0 := by
  intro spin
  have upper := (exterior_spin_bounds d h).1
  rw [spin,zero_div,zero_pow (by decide : 2≠0),add_zero] at upper
  have same := left_outer_product d h l unit
  rw [←balance,←sq] at same
  have loc := ordered d h 0 d.firstPart.length (Nat.lt_of_succ_lt (horizon_index_lt d)) (by rwa [firstPart_length])
  rw [node_horizon_lower] at loc
  have s : 0<firstDistance d := sub_pos.mpr loc
  exact incompatible s (left_upper_pos d h 0) upper (pressures_lower d h _ s).2 same

theorem right_balance_needs_spin (d : GeneralTransfer.Data) (h : Signed d) (r : 0<d.rightAxes.length)
    (unit : ((rodAt d (lastRightSite d)).inv 2 2)^2=1)
    (balance : upperWeight d (lastRightSite d)=lowerWeight d (lastRightSite d)) : d.j1≠0 := by
  intro spin
  have upper := (exterior_spin_bounds d h).2
  rw [spin,zero_div,zero_pow (by decide : 2≠0),add_zero] at upper
  have same := right_outer_product d h r unit
  rw [balance,←sq] at same
  have hi : lastRightSite d<d.corners.length := (exceptional_lt End.right d).2.1
  have loc := ordered d h (d.firstPart.length+1) (lastRightSite d) hi (by rw [firstPart_length,lastRightSite];omega)
  rw [node_horizon_upper] at loc
  have s : 0<lastDistance d := sub_pos.mpr loc
  have positive := right_lower_pos d h 0
  rw [show rightSite d 0=lastRightSite d by simp [rightSite,lastRightSite]] at positive
  exact incompatible s positive upper (pressures_lower d h _ s).1 same

theorem balanced_spin_placement (d : GeneralTransfer.Data) (h : Signed d) (lat : AdmissibleLattice d)
    (bal : d.Balanced) : (d.j2=0→d.leftAxes=[]) ∧ (d.j1=0→d.rightAxes=[]) := by
  have gap : d.A<d.B := lt_add_of_pos_right _ h.horizon
  constructor
  · intro spin
    by_contra nonempty
    have l : 0<d.leftAxes.length := List.length_pos_iff.mpr nonempty
    have hi : 0<d.corners.length := (exceptional_lt End.left d).2.1
    have lt := ordered d h 0 d.firstPart.length (Nat.lt_of_succ_lt (horizon_index_lt d)) (by rwa [firstPart_length])
    rw [node_horizon_lower] at lt
    have atO := bal _ _ _ (cutAt d 0 hi) lt.ne (lt.trans gap).ne
    apply left_balance_needs_spin d h l (left_lattice_unit d lat l) _ spin
    unfold upperWeight lowerWeight
    linarith only [atO]
  · intro spin
    by_contra nonempty
    have r : 0<d.rightAxes.length := List.length_pos_iff.mpr nonempty
    have hi : lastRightSite d<d.corners.length := (exceptional_lt End.right d).2.1
    have gt := ordered d h (d.firstPart.length+1) (lastRightSite d) hi (by rw [firstPart_length,lastRightSite];omega)
    rw [node_horizon_upper] at gt
    have atO := bal _ _ _ (cutAt d _ hi) (gap.trans gt).ne' gt.ne'
    apply right_balance_needs_spin d h r (right_lattice_unit d lat r) _ spin
    unfold upperWeight lowerWeight
    linarith only [atO]

#print axioms left_balance_needs_spin
#print axioms right_balance_needs_spin
#print axioms balanced_spin_placement
end
end VacuumBlackHoles.GeneralGram.Indexed.Spin
