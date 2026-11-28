import VacuumBlackHoles.RingSmallerExteriorOrdering
import VacuumBlackHoles.RingMeasuredCornerPressures

/-! Exterior signed spin Cauchy inequalities retaining the native shifted
angular norm, the true time reading, and every atom on the corresponding side. -/
namespace VacuumBlackHoles.GeneralGram.Indexed.SpatialPeriod
noncomputable section
open GeneralTransfer SameSide Spin ProjectedSpin

theorem left_spin_cost (d : GeneralTransfer.Data) (h : Signed d) :
    0≤leftBudget d-d.B*initialMass d ∧ 0≤shiftedCost d ∧
    (leftBudget d-d.L.upper.1*d.j2)^2≤d.A*(leftBudget d-d.B*initialMass d)*shiftedCost d := by
  obtain ⟨mass,norm,cs⟩ := inner_cauchy d h
  have eq := left_budget_as_inner d h
  rw [←eq] at cs
  have charge : leftBudget d-d.B*initialMass d=innerMass d := by linarith only [eq]
  rw [charge]
  exact ⟨mass,norm,cs⟩

theorem terminal_spin_cost (d : GeneralTransfer.Data) (h : Signed d) :
    0≤rightBudget d-rightTimeMassAt d (lastRightSite d) ∧ 0≤shiftedCost (Reversal.mirror d) ∧
    (rightBudget d+d.right.lower.1*d.j1)^2 ≤
      (d.Z-d.B)*(rightBudget d-rightTimeMassAt d (lastRightSite d))*shiftedCost (Reversal.mirror d) := by
  let m := Reversal.mirror d
  obtain ⟨mass,norm,bound⟩ := inner_cauchy m (Reversal.signed d h)
  have measure : m.B*initialMass m+innerMass m=rightBudget d :=
    (left_budget_as_inner m (Reversal.signed d h)).symm.trans (Reversal.reflected_time_budget d h)
  have total : innerMass m=rightBudget d-rightTimeMassAt d (lastRightSite d) := by
    have head := reflected_initial_mass d h
    change m.B*initialMass m=_ at head
    linarith only [measure,head]
  rw [measure,total,Reversal.sites d |>.1,reflected_initial_time] at bound
  change (rightBudget d- -d.right.lower.1*d.j1)^2 ≤ _ at bound
  exact ⟨total ▸ mass,norm,by simpa only [neg_mul,sub_neg_eq_add] using bound⟩

/-- The far-node angular contribution and the ordered pivot gap give
the strict excess over unit terminal time needed in the return-spin estimate. -/
theorem terminal_time_gap (d : GeneralTransfer.Data) (h : Signed d) (lat : AdmissibleLattice d)
    (bal : d.Balanced) (left : 0 < d.leftAxes.length) (right : 0 < d.rightAxes.length)
    (order : upperWeight d 0 ≤ lowerWeight d (lastRightSite d)) :
    let q := lowerWeight d (lastRightSite d)
    2 < q^2*(d.right.lower.1^2-1) := by
  let P := upperWeight d 0
  let q := lowerWeight d (lastRightSite d)
  obtain ⟨lu,ru⟩ := split_lattice_units d lat left right
  obtain ⟨lb,rb⟩ := extreme_balances d h bal left right
  obtain ⟨_,_,pg,qg⟩ := split_pressure_squares d h left right lu ru lb rb
  have qp : 0 < q := zero_lt_one.trans qg
  have gp : 0 < P-1 := sub_pos.mpr pg
  have ordered := (smaller_exterior_bounds d h lat bal left right order).2.1
  have small : P-1 < q-2 := by linarith only [ordered]
  have cross := mul_lt_mul_of_pos_left small (show 0<q+2 by linarith only [qp])
  have frac : (q+2)/q < q/(P-1) := (div_lt_div_iff₀ qp gp).mpr (by linarith only [cross])
  have improved := (div_lt_iff₀ qp).mp frac
  have time := (boundary_time_weights d h left right lu ru lb rb pg qg).2
  rw [terminal_time_column d h] at time
  change q-1+q/(P-1)≤q*d.right.lower.1^2 at time
  have large := mul_le_mul_of_nonneg_left time qp.le
  change 2 < q^2*(d.right.lower.1^2-1)
  linarith only [improved,large]

/-- Strong signed terminal discrepancy, with the factor one plus the
terminal pivot times the actual time square. -/
theorem sharp_terminal_signed_spin (d : GeneralTransfer.Data) (h : Signed d) (lat : AdmissibleLattice d)
    (bal : d.Balanced) (left : 0 < d.leftAxes.length) (right : 0 < d.rightAxes.length)
    (order : upperWeight d 0 ≤ lowerWeight d (lastRightSite d)) :
    let q := lowerWeight d (lastRightSite d)
    let α := d.right.lower.1
    (1+q*α^2)*(rightBudget d+α*d.j1)^2 ≤ (d.Z-d.B)*(rightBudget d-rightTimeMassAt d (lastRightSite d)) := by
  let q := lowerWeight d (lastRightSite d)
  let t := d.right.lower.1^2
  let ρ := d.A/d.Z
  let N := shiftedCost (Reversal.mirror d)
  let D := d.A
  let e := d.Z-d.B
  have ext := smaller_exterior_bounds d h lat bal left right order
  have qg : 7 < q := ext.2.2.1
  have qp : 0 < q := by linarith only [qg]
  have tp : 0≤t := sq_nonneg _
  have den : 0 < 1+q*t := add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg qp.le tp)
  have large : 1 ≤ t := by
    simpa only [one_pow,sq_abs] using (sq_le_sq₀ zero_le_one (abs_nonneg _)).mpr ext.2.2.2.le
  obtain ⟨_,_,early,late⟩ := split_locations d h left right
  rw [(outer_positions d).1] at early
  rw [(outer_positions d).2] at late
  have ab : d.A < d.B := lt_add_of_pos_right _ h.horizon
  have dz := ab.trans late
  have zp := early.trans dz
  have ep : 0 < e := sub_pos.mpr late
  have top : ρ≤1 := (div_le_one zp).mpr dz.le
  have sharp := sharp_right_shifted_cost d h lat bal left right
  change N+(d.Z-d.A)*(1-1/q^2)≤(1-ρ)*(1-t)+ρ/(1+q*t) at sharp
  have sq : 1≤q^2 := by nlinarith only [qg,sq_nonneg (q-1)]
  have pos := mul_nonneg (sub_nonneg.mpr dz.le) (sub_nonneg.mpr ((div_le_one (sq_pos_of_pos qp)).mpr sq))
  have a := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr top) (sub_nonpos.mpr large)
  have b := div_le_div_of_nonneg_right top den.le
  have tiny : N≤1/(1+q*t) := by linarith only [sharp,pos,a,b]
  obtain ⟨rn,_,cs⟩ := terminal_spin_cost d h
  have cost := mul_le_mul_of_nonneg_left tiny (mul_nonneg ep.le rn)
  have cap : (rightBudget d+d.right.lower.1*d.j1)^2 ≤ (e*(rightBudget d-rightTimeMassAt d (lastRightSite d)))/(1+q*t) := by
    rw [div_eq_mul_one_div (e*_)]
    exact cs.trans cost
  have done := (le_div_iff₀ den).mp cap
  dsimp only
  linarith only [done]

/-- The absolute discrepancy obeys the same inequality independent of
the spin and terminal time signs. -/
theorem sharp_terminal_absolute_spin (d : GeneralTransfer.Data) (h : Signed d) (lat : AdmissibleLattice d)
    (bal : d.Balanced) (left : 0 < d.leftAxes.length) (right : 0 < d.rightAxes.length)
    (order : upperWeight d 0 ≤ lowerWeight d (lastRightSite d)) :
    let q := lowerWeight d (lastRightSite d)
    let α := |d.right.lower.1|
    (1+q*α^2)*(rightBudget d-α*|d.j1|)^2 ≤ (d.Z-d.B)*(rightBudget d-rightTimeMassAt d (lastRightSite d)) := by
  have signed := sharp_terminal_signed_spin d h lat bal left right order
  have budget := (budgets_nonneg d h).2
  have est := pow_le_pow_left₀ (abs_nonneg _) (abs_abs_sub_abs_le_abs_sub (rightBudget d) (-(d.right.lower.1*d.j1))) 2
  rw [abs_of_nonneg budget,abs_neg,abs_mul,sub_neg_eq_add,sq_abs,sq_abs] at est
  have qp := zero_lt_one.trans ((split_pressure_squares d h left right (left_lattice_unit d lat left)
    (right_lattice_unit d lat right) (extreme_balances d h bal left right).1 (extreme_balances d h bal left right).2).2.2.2)
  dsimp only at signed ⊢
  rw [sq_abs]
  exact (mul_le_mul_of_nonneg_left est (add_nonneg zero_le_one (mul_nonneg qp.le (sq_nonneg _)))).trans signed

/-- The left exterior quantities in the small-pressure spin surplus,
including the normalized distance upper bound for its remote term. -/
theorem surplus_left_spin_inputs (d : GeneralTransfer.Data) (h : Signed d) (lat : AdmissibleLattice d)
    (bal : d.Balanced) (left : 0 < d.leftAxes.length) (right : 0 < d.rightAxes.length)
    (order : upperWeight d 0 ≤ lowerWeight d (lastRightSite d)) :
    let P := upperWeight d 0
    let β := d.L.upper.1
    let E := leftBudget d
    let E₀ := d.B*initialMass d
    let N := shiftedCost d
    0≤N ∧ 0≤E-E₀ ∧ (E-|β| *|d.j2|)^2 ≤ d.A*(E-E₀)*N ∧
    β^2+N ≤ 1-d.A*(1-1/P^2)+((d.Z-d.A)/d.A)/P := by
  have small := (smaller_exterior_bounds d h lat bal left right order).1
  have surplus := surplus_left_shifted_cost d h lat bal left right small.le
  obtain ⟨_,_,early,late⟩ := split_locations d h left right
  rw [(outer_positions d).1] at early
  rw [(outer_positions d).2] at late
  have ab : d.A < d.B := lt_add_of_pos_right _ h.horizon
  have dz := ab.trans late
  have zp := early.trans dz
  have ew : d.Z-d.B ≤ d.Z-d.A := sub_le_sub_left ab.le _
  have ratio := (div_le_div_of_nonneg_right ew zp.le).trans
    (div_le_div_of_nonneg_left (sub_nonneg.mpr dz.le) early dz.le)
  have pp : 0 < upperWeight d 0 := left_upper_pos d h 0
  have q := div_le_div_of_nonneg_right ratio pp.le
  obtain ⟨rem,norm,native⟩ := left_spin_cost d h
  have est := pow_le_pow_left₀ (abs_nonneg _)
    (abs_abs_sub_abs_le_abs_sub (leftBudget d) (d.L.upper.1*d.j2)) 2
  rw [abs_of_nonneg (budgets_nonneg d h).1,abs_mul,sq_abs,sq_abs] at est
  refine ⟨norm,rem,est.trans native,?_⟩
  dsimp only at surplus ⊢
  linarith only [surplus,q]

#print axioms surplus_left_spin_inputs
#print axioms terminal_time_gap
#print axioms left_spin_cost
#print axioms terminal_spin_cost
#print axioms sharp_terminal_signed_spin
#print axioms sharp_terminal_absolute_spin
end
end VacuumBlackHoles.GeneralGram.Indexed.SpatialPeriod
