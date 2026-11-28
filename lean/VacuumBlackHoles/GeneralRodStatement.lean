import VacuumBlackHoles.GeneralTransferData
import VacuumBlackHoles.GeneralHorizonForm

/-! Physical balance and the invariant of the two horizon neighbors for the
original arbitrary-list rod data. A primitive integral axial frame can be
viewed as a real frame. The index inequality holds at this greater generality. -/
namespace VacuumBlackHoles.GeneralTransfer
noncomputable section
open SameSide

def direction (a : R) : General.Vec := ![a.inv 2 1,a.inv 2 2]
def Data.index (d : Data) := |General.wedge (direction d.leftNeighbor) (direction d.rightNeighbor)|

/-- The horizon endpoints themselves are excluded. Each finite axis gives
one ordinary corner, including the junction with an exterior axis. -/
def Data.Balanced (d : Data) : Prop :=
  ∀ l c r, d.corners=l++c::r → c.atY ≠ d.A → c.atY ≠ d.B →
    leftResidue l c r + rightResidue l c r = 0

theorem index_eq_det (d : Data) : d.index = |axisCross d.leftNeighbor.toFrame d.rightNeighbor.toFrame| := by
  rfl

/-- For primitive integral axial generators this is their usual integral
lattice index, expressed in the exterior angular basis. -/
theorem index_eq_int (d : Data) (m n p q : ℤ)
    (hl : direction d.leftNeighbor = ![(m:ℝ),(n:ℝ)])
    (hr : direction d.rightNeighbor = ![(p:ℝ),(q:ℝ)]) :
    d.index = (|m*q-n*p| : ℤ) := by
  rw [Data.index,hl,hr]
  simp [General.wedge]

#print axioms index_eq_int
end
end VacuumBlackHoles.GeneralTransfer
