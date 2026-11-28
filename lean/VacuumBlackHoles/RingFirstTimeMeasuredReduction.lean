import VacuumBlackHoles.RingFirstInteriorShiftScalar
import VacuumBlackHoles.RingNativeLargeTime

/-! The native contradiction from the two ordinary pressures, mass budget,
both signed spins, and the shifted estimate at the larger reading. -/
namespace VacuumBlackHoles.GeneralGram.Indexed.SpatialPeriod
noncomputable section
open GeneralTransfer SameSide ProjectedSpin Spin

/-- Once the first interior shifted row is bounded, either ordering of the
two absolute readings forces a strict subunit first interior time. -/
theorem first_time_of_shifted_reading (d : GeneralTransfer.Data) (h : Signed d) (lat : AdmissibleLattice d)
    (bal : d.Balanced) (left : 2≤d.leftAxes.length) (right : 0<d.rightAxes.length)
    (smaller : upperWeight d 0≤lowerWeight d (lastRightSite d))
    (shift : 1≤|firstInteriorTime d| → |firstSpinReading d|-|d.j1| < |firstSpinReading d|^2/2) :
    |firstInteriorTime d|<1 := by
  by_contra! large
  obtain ⟨up,vp,xn,yn,ep,lp,lh,pressV,pressU,mass,costU,costV⟩ :=
    large_inner_reading_budget d h lat bal left right smaller large
  have radV := shift large
  have radU := terminal_shifted_reading d h lat bal left right smaller
  rcases le_total |terminalSpinReading d| |firstSpinReading d| with uv|vu
  · exact RingFirstTime.measured_first_time_contradiction up uv xn yn ep.le lh
      pressV pressU (by simpa only [mul_comm] using costV) (by simpa only [mul_comm] using costU)
      (by linarith only [mass]) radV
  · apply RingFirstTime.measured_first_time_contradiction vp vu yn xn ep.le
      (by linarith only [lp] : 1-pressureFraction d<1) pressU
      (by simpa only [sub_sub_cancel] using pressV) (by simpa only [mul_comm] using costU)
      (by simpa only [mul_comm] using costV) (by linarith only [mass])
    nlinarith only [radU,sq_nonneg |terminalSpinReading d|]

#print axioms first_time_of_shifted_reading
end
end VacuumBlackHoles.GeneralGram.Indexed.SpatialPeriod
