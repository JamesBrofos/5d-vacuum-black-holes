import VacuumBlackHoles.RingExteriorShiftedBounds
import VacuumBlackHoles.RingSplitPressureLeftSpin
import VacuumBlackHoles.RingFirstTurnRows

/-! The opposite-spin surplus uses the measured left exterior shifted row,
including the horizon pole whenever its time weight is nonzero. -/
namespace VacuumBlackHoles.GeneralGram.Indexed.FirstTurn
noncomputable section
open GeneralTransfer ProjectedSpin SpatialPeriod Spin

theorem left_measured_norm (d : GeneralTransfer.Data) (h : Signed d) (lat : AdmissibleLattice d)
    (bal : d.Balanced) (left : 0 < d.leftAxes.length) (right : 0 < d.rightAxes.length)
    (short : d.L.upper.1^2≤1) :
    let P := upperWeight d 0
    let E := leftBudget d
    let E₀ := d.B*initialMass d
    let N := shiftedCost d
    0 ≤ N ∧ (E-|d.L.upper.1| * |d.j2|)^2 ≤ d.A*(E-E₀)*N ∧
    |d.L.upper.1|^2+N ≤ 1-d.A*(1-(1/P)^2)+(d.Z-d.A)/d.A*(1/P) := by
  have cap := surplus_left_shifted_cost d h lat bal left right short
  obtain ⟨_,nn,cs⟩ := inner_cauchy d h
  have eq := left_budget_as_inner d h
  have epos := (budgets_nonneg d h).1
  have absb := SplitPressure.absolute_shift_discrepancy (b:=d.L.upper.1) (j:=d.j2) epos
  rw [←eq] at cs
  have mass : innerMass d=leftBudget d-d.B*initialMass d := by linarith only [eq]
  rw [mass] at cs
  obtain ⟨_,_,early,late⟩ := split_locations d h left right
  rw [(outer_positions d).1] at early
  rw [(outer_positions d).2] at late
  have ab : d.A < d.B := lt_add_of_pos_right _ h.horizon
  have az := ab.trans late
  have zz := early.trans az
  let P := upperWeight d 0
  have pp : 0 < P := left_upper_pos d h 0
  have ratios : (d.Z-d.B)/d.Z ≤ (d.Z-d.A)/d.A := by
    rw [div_le_div_iff₀ zz early]
    nlinarith only [mul_pos early (sub_pos.mpr ab),sq_nonneg (d.Z-d.A)]
  have weak := div_le_div_of_nonneg_right ratios pp.le
  dsimp only at cap
  change shiftedCost d ≤ 1-d.L.upper.1^2-d.A*(1-1/P^2)+((d.Z-d.B)/d.Z)/P at cap
  dsimp only
  refine ⟨nn,absb.trans cs,?_⟩
  rw [sq_abs,div_pow,one_pow]
  change d.L.upper.1^2+shiftedCost d ≤ 1-d.A*(1-1/P^2)+(d.Z-d.A)/d.A*(1/P)
  rw [mul_one_div]
  linarith only [weak,cap]

#print axioms left_measured_norm
end
end VacuumBlackHoles.GeneralGram.Indexed.FirstTurn
