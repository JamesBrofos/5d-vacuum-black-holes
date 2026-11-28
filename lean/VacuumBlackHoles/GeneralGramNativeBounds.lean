import VacuumBlackHoles.GeneralGramTimeSquares
import VacuumBlackHoles.GeneralTimePivotNative

/-! The actual exterior time rows determine both nonzero horizon time
components. Only the rowwise residue moment remains in this interface. -/

namespace VacuumBlackHoles.GeneralGram.Indexed
noncomputable section
open GeneralTransfer

theorem principal_bounds_of_native_moment (d : Data) (h : Signed d)
    (mom : (rodSources d).poleMoment) :
    d.Dplus*d.Hplus*leftRatios d≤1 ∧ d.Rminus*d.Hminus*rightRatios d≤1 := by
  obtain ⟨left,right⟩ := exterior_time_bounds d h mom
  obtain ⟨lt,rt⟩ := horizon_time_pivots d h left right
  apply native_principal_bounds d h _ _ mom
  · change (d.Hplus*d.leftPivot)^2=1
    rw [lt];norm_num
  · change (d.Hminus*d.rightPivot)^2=1
    rw [rt];norm_num

#print axioms principal_bounds_of_native_moment

end
end VacuumBlackHoles.GeneralGram.Indexed
