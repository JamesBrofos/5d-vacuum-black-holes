import BlackLens.RingRightShiftedInterpolation
import BlackLens.RingTerminalDualMass
import BlackLens.RingOneSidedPressureFormula
import BlackLens.GeneralExteriorEquality

/-! Under full balance, interpolation bounds the horizon factor in the
six-rod middle contraction strictly below one. -/
namespace BlackLens.GeneralGram.Indexed.ReturningSix
noncomputable section
open Matrix SameSide GeneralTransfer General HorizonRow

theorem horizon_factor_lt_one (d : GeneralTransfer.Data) (h : Signed d) (c : Chart d)
    (balance : d.Balanced) (spin : d.j2≠0) : d.Dplus*d.Hminus<1 := by
  obtain ⟨l,r⟩ := ordinary_balance d h balance
  have L : leftRatios d=1 := sideRatio_of_balance _ l
  have R' : rightRatios d=1 := sideRatio_of_balance _ r
  have id := principal_equality d h
  rw [L,R',mul_one,mul_one] at id
  have remote := (remote_exterior_bound d h).1
  rw [L,mul_one] at remote
  have finite : 0<d.rightAxes.length := by simp [c.right]
  have far := last_right_weight_le_sum d h finite
  have tag : lastRightSite d=4 := by simp [lastRightSite,c.left,c.right]
  rw [tag,c.positions.2.2,c.last] at far
  change (1:ℝ)^2/upperWeight d 4≤farRightAngularWeight d at far
  have n := (head_sites d c.left).1
  have positive := Spin.ordinary_weight Spin.End.left d h 4 (by rw [c.count];decide)
    (by change 4≠d.firstPart.length+1;rw [n];decide)
  change 0<upperWeight d 4 at positive
  have strict : d.Dplus*d.Hplus<1 := by linarith only [remote,far,div_pos (by norm_num : (0:ℝ)<1^2) positive]
  have ord := ExteriorDual.horizon_product_order d h c.left c.A [c.D,c.E] c.right c.first spin
  have dp := (adjacent_positive d h).1
  have ratio : d.Hminus≤d.Hplus := by
    have p := mul_le_mul_of_nonneg_right ord h.lowerH.le
    have e := congrArg (fun x : ℝ=>x*d.Hplus) id
    apply le_of_sq_le_sq _ h.upperH.le
    apply (mul_le_mul_iff_right₀ dp).mp
    nlinarith only [p,e]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left ratio dp.le) strict

theorem balanced_middle_barrier (d : GeneralTransfer.Data) (h : Signed d) (c : Chart d)
    (balance : d.Balanced) (spin : d.j2≠0) : defect d c<(d.j2*d.L.upper.1)/4 := by
  have eq := (first_time_identities d h c.left).2
  have beta : d.L.upper.1≠0 := by intro e;rw [eq,e,mul_zero] at spin;exact spin rfl
  have dp := (adjacent_positive d h).1
  have gamma : 0<d.j2*d.L.upper.1 := by
    rw [eq]
    nlinarith only [mul_pos (mul_pos h.horizon dp) (sq_pos_of_ne_zero beta)]
  have bound := middle_horizon_barrier d h c
  have cap := mul_lt_mul_of_pos_right (horizon_factor_lt_one d h c balance spin) gamma
  apply (mul_lt_mul_iff_right₀ (show 0<4*d.h by linarith [h.horizon])).mp
  have factor : d.Hminus*d.j2^2=d.h*(d.Dplus*d.Hminus*(d.j2*d.L.upper.1)) := by rw [eq];ring
  nlinarith only [bound,factor,mul_lt_mul_of_pos_left cap h.horizon]

#print axioms horizon_factor_lt_one
#print axioms balanced_middle_barrier
end
end BlackLens.GeneralGram.Indexed.ReturningSix
