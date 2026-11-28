import VacuumBlackHoles.RingSplitNativeMeasurements
import VacuumBlackHoles.RingSplitLeftMeasuredNorm
import VacuumBlackHoles.RingSplitSharpReturn
import VacuumBlackHoles.RingExteriorSpinEstimates

/-! The small-time alternative at the first internal ordinary corner is
impossible for any populated opposite list. -/
namespace VacuumBlackHoles.GeneralGram.Indexed.FirstTurn
noncomputable section
open SameSide GeneralTransfer ProjectedSpin SpatialPeriod Spin SplitPressure

theorem short_first_time_excluded (d : GeneralTransfer.Data) (h : Signed d) (lat : AdmissibleLattice d)
    (left : 2 ≤ d.leftAxes.length) (right : 0 < d.rightAxes.length)
    (order : upperWeight d 0 ≤ lowerWeight d (lastRightSite d))
    (short : (firstInteriorTime d)^2≤1) : ¬ d.Balanced := by
  intro bal
  obtain ⟨a,b,tail,eq⟩ : ∃ a b tail, d.leftAxes=a::b::tail := by
    rcases q:d.leftAxes with _|⟨a,_|⟨b,tail⟩⟩ <;> simp [q] at left
    exact ⟨a,b,tail,rfl⟩
  let p : Sites d := ⟨a,b,tail,eq⟩
  let m := p.measurements
  have n : 0 < d.leftAxes.length := by omega
  have length := smaller_side_longer d h lat bal n right order
  have unit := left_lattice_unit d lat n
  have aligned := smaller_first_generator d h lat bal n right order
  have initial := (extreme_balances d h bal n right).1
  have rawn := sharp_return_spin d h left unit aligned
  rw [←initial] at rawn
  have value : (nodeAt d 1).atY=p.s := congrArg Corner.atY p.nodes.2
  rw [value] at rawn
  have returnSpin : m.j^2 ≤ m.M*((1-m.x+m.u)*m.g-m.G) := by
    simpa only [m,Sites.measurements,Measurements.x,Measurements.u,Measurements.g,Measurements.G,sq_abs] using rawn
  have rawShift := sharp_terminal_absolute_spin d h lat bal n right order
  have terminal : rightTimeMassAt d (lastRightSite d)=m.k*m.alpha^2 := by
    simp [rightTimeMassAt,(outer_positions d).2,terminal_time_column d h,m,Sites.measurements,Measurements.k]
  rw [terminal] at rawShift
  have span : m.W-m.h=d.Z-d.B := by dsimp [m,Sites.measurements,GeneralTransfer.Data.B];ring
  have shift : (1+m.q*m.alpha^2)*(m.M-m.alpha*m.j)^2 ≤ (m.W-m.h)*(m.M-m.k*m.alpha^2) := by
    rw [span];exact rawShift
  have bounds : m.Bounds := p.bounds_of_spin_estimates h lat bal right order short length shift returnSpin
  have shortL := (smaller_exterior_bounds d h lat bal n right order).1
  obtain ⟨hn,cs,cap⟩ := left_measured_norm d h lat bal n right shortL.le
  exact m.no_pressure_measurements_left bounds (L:=|d.L.upper.1|) hn cs cap

#print axioms short_first_time_excluded
end
end VacuumBlackHoles.GeneralGram.Indexed.FirstTurn
