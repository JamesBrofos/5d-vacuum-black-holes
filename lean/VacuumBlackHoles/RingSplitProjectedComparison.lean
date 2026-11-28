import VacuumBlackHoles.RingSplitLeftDeterminant
import VacuumBlackHoles.RingSplitShiftedCost
import VacuumBlackHoles.RingSplitSpinRoot
import VacuumBlackHoles.RingProjectedSpinArithmetic

/-! Assembly of the native quantities for the left exterior projected-spin
comparison; the sole interpolation input is the value at the initial pole. -/
namespace VacuumBlackHoles.GeneralGram.Indexed.ProjectedSpin
noncomputable section
open SameSide GeneralTransfer Spin

theorem extreme_balances (d : GeneralTransfer.Data) (h : Signed d) (bal : d.Balanced)
    (l : 0<d.leftAxes.length) (r : 0<d.rightAxes.length) :
    upperWeight d 0=lowerWeight d 0 ∧ upperWeight d (lastRightSite d)=lowerWeight d (lastRightSite d):=by
  obtain ⟨_,_,xl,xr⟩:=split_locations d h l r
  have gap : d.A<d.B:=lt_add_of_pos_right _ h.horizon
  have p:=bal _ _ _ (cutAt d 0 (by rw [corner_count];omega)) xl.ne (xl.trans gap).ne
  have q:=bal _ _ _ (cutAt d (lastRightSite d) (by rw [lastRightSite,corner_count];omega)) (gap.trans xr).ne' xr.ne'
  unfold upperWeight lowerWeight;exact ⟨by linarith only [p],by linarith only [q]⟩

theorem comparison_from_value (d : GeneralTransfer.Data) (h : Signed d) (lat : AdmissibleLattice d)
    (bal : d.Balanced) (ring : d.index=0) (l : 0<d.leftAxes.length) (r : 0<d.rightAxes.length)
    (first : firstValue d (timeSquare d) 1<1) :
    |momentum d d.leftNeighbor| < |d.j2|:=by
  let P:=upperWeight d 0
  let T:=d.Dplus*d.Hplus
  let Q:=lowerWeight d (lastRightSite d)
  have tp:0<T:=mul_pos (adjacent_positive d h).1 h.upperH
  obtain ⟨lu,ru⟩:=split_lattice_units d lat l r
  obtain ⟨lb,rb⟩:=extreme_balances d h bal l r
  obtain ⟨ps,_,pg,qg⟩:=split_pressure_squares d h l r lu ru lb rb
  have d0 : 0<d.A:=by
    have x:=(split_locations d h l r).2.2.1
    rwa [(outer_positions d).1] at x
  have y0 : 0<d.B:=d0.trans (lt_add_of_pos_right _ h.horizon)
  have dist : firstDistance d=d.A:=by simp [firstDistance,(outer_positions d).1]
  rw [dist] at ps
  have press:=(pressures_lower d h d.A d0).2
  rw [←ps] at press
  have prec : 1≤d.A*(P^2-1):=by
    have div : 1/d.A≤P^2-1:=by linarith only [press]
    simpa [mul_comm] using (div_le_iff₀ d0).mp div
  have ex:=(exterior_spin_bounds d h).1
  have ext : d.B^2*(P-1)≤d.j2^2:=by
    have f : P-1≤d.j2^2/d.B^2:=by simpa [div_pow] using (sub_le_iff_le_add'.mpr ex)
    simpa [mul_comm] using (le_div_iff₀ (sq_pos_of_pos y0)).mp f
  have ang:=(boundary_time_weights d h l r lu ru lb rb pg qg).1
  rw [(initial_shift d h).1] at ang
  have bound : P-1≤P*d.L.upper.1^2:=by
    have frac : 0≤P/(Q-1):=div_nonneg (zero_lt_one.trans pg).le (sub_pos.mpr qg).le
    linarith only [ang,frac]
  have strict:=left_terminal_strict d h lat bal l r
  rw [←lb] at strict
  obtain ⟨up,gp,cauchy⟩:=inner_cauchy d h
  obtain ⟨np,rad,half,near⟩:=normalized_spin_bounds d h lat bal ring l
  exact RingSplitBudget.projected_spin_lt_exterior d0 h.horizon rfl pg tp strict prec ext bound
    up gp (positive_cost_bound d h bal first) cauchy rad np half near

#print axioms comparison_from_value
end
end VacuumBlackHoles.GeneralGram.Indexed.ProjectedSpin
