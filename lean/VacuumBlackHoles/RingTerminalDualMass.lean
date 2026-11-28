import VacuumBlackHoles.RingExteriorDualPairings
import VacuumBlackHoles.RingTerminalLeftReading

/-! The native ordinary mixed masses of the first finite axis and the
left exterior axis, in terms of the shifted opposite exterior reading. -/
namespace VacuumBlackHoles.GeneralTransfer.ExteriorDual
noncomputable section
open Matrix SameSide GeneralGram.Indexed
open scoped Matrix

theorem ordinary_mixed_mass (d : GeneralTransfer.Data) (h : Signed d) (left : d.leftAxes=[])
    (a : R) (rest : List R) (order : d.rightAxes=a::rest) (dir : a.inv 2=![0,0,1])
    {i : ℕ} (hi : i<d.corners.length) :
    let n := d.corners.length
    upperWeight d i*upperCol d i 0 2*upperCol d i 2 2 =
      lowerWeight d i*lowerCol d i n 2*(lowerCol d i n 2+d.w1*lowerCol d i n 0) := by
  have mix := native_mixed_pole d h left a rest order dir hi
  dsimp only at mix ⊢
  rw [entry_source d h (by decide : 0≤2) hi 2 2,entry_source d h (le_refl _) hi 2 2,
    entry_source d h (le_refl _) hi 0 2,lower_outside d i 0 2 (Nat.zero_le _),
    upper_outside d i d.corners.length 2 hi,upper_outside d i d.corners.length 0 hi] at mix
  linarith only [mix]

theorem terminal_mixed_mass (d : GeneralTransfer.Data) (h : Signed d) (left : d.leftAxes=[])
    (a : R) (rest : List R) (order : d.rightAxes=a::rest) (dir : a.inv 2=![0,0,1]) :
    let i := lastRightSite d
    (rodAt d i).inv 2 2*upperCol d i 2 2=lowerWeight d i*(1+d.w1*d.right.lower.1) := by
  let i := lastRightSite d
  have last : i+1=d.corners.length := by rw [corner_count];rfl
  have hi : i<d.corners.length := by omega
  have finite : 0<d.rightAxes.length := by simp [order]
  have col := ReturningRow.lower_own_vector d h i hi
  have rod := right_node_part d i hi
  rw [last,rodAt_end] at rod
  rw [last,rod] at col
  have read := ordinary_mixed_mass d h left a rest order dir hi
  dsimp only at read
  rw [col,terminal_mixed_weight d h finite] at read
  simpa only [nativeColumn,Matrix.cons_val_zero,show (![d.right.lower.1,d.right.lower.2,1]:V) 2=1 from rfl,
    mul_one] using read

#print axioms ordinary_mixed_mass
#print axioms terminal_mixed_mass
end
end VacuumBlackHoles.GeneralTransfer.ExteriorDual

namespace VacuumBlackHoles.GeneralGram.Indexed.ReturningSix
noncomputable section
open SameSide GeneralTransfer

theorem terminal_mass_velocity (d : GeneralTransfer.Data) (h : Signed d) (c : Chart d) :
    c.m=lowerWeight d 4*(1+d.w1*d.right.lower.1) := by
  have i : lastRightSite d=4 := by simp [lastRightSite,c.left,c.right]
  have e := ExteriorDual.terminal_mixed_mass d h c.left c.A [c.D,c.E] c.right c.first
  dsimp only at e
  rw [i,c.positions.2.2,c.last,(ordinary_columns d h c).2.2.2] at e
  simpa using e

#print axioms terminal_mass_velocity
end
end VacuumBlackHoles.GeneralGram.Indexed.ReturningSix
