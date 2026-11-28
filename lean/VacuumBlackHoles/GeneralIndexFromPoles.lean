import VacuumBlackHoles.GeneralIndex
import VacuumBlackHoles.GeneralGramPrincipal

/-! The all-length index theorem from the two original pole expansions.
Outer, horizon and angular row normalizations use the same doubled residues
on both sides. Each side is enumerated from the exterior toward the horizon. -/
namespace VacuumBlackHoles.General
noncomputable section
open GeneralGram

def cornersOfSide {k : ℕ} (p : Side k) (h : Native p) (i : Fin k) : AxisCorner :=
  ⟨p.nearerWeight i.castSucc,p.fartherWeight i,h.nearer_pos i.castSucc,h.farther_pos i⟩

/-- A positive sum of residue squares on each exterior principal block. -/
structure ExteriorPoles (k : ℕ) where
  side : Side k
  native : Native side
  count : ℕ
  weight : Fin count → ℝ
  column : Fin count → Row k
  nonneg : ∀ i, 0 ≤ weight i
  moment : Moment side weight column

namespace ExteriorPoles
def adjacent {k : ℕ} (p : ExteriorPoles k) := p.side.nearerWeight (Fin.last k)
def corners {k : ℕ} (p : ExteriorPoles k) := cornersOfSide p.side p.native

theorem estimate {k : ℕ} (p : ExteriorPoles k) :
    p.adjacent*p.side.H*sideRatio p.corners ≤ 1 :=
  side_ratio_le_one p.side p.native p.weight p.column p.nonneg p.moment
end ExteriorPoles

variable {k l : ℕ} (L : ExteriorPoles k) (R : ExteriorPoles l) (E : HorizonExpansion)
  (v w : Vec)

theorem index_from_poles
    (endpoints : E.Endpoints v w (L.adjacent*R.side.H) (R.adjacent*L.side.H)) :
    (wedge v w)^2 ≤ 1/(sideRatio L.corners*sideRatio R.corners) :=
  corner_product_bound L.corners R.corners v w L.adjacent R.side.H L.side.H R.adjacent
    ⟨L.native.nearer_pos _,R.native.horizon_pos,L.native.horizon_pos,R.native.nearer_pos _⟩
    L.estimate R.estimate endpoints.index_sq_le

theorem balanced_index_from_poles
    (endpoints : E.Endpoints v w (L.adjacent*R.side.H) (R.adjacent*L.side.H))
    (left : ∀ i, (L.corners i).outerSide=(L.corners i).horizonSide)
    (right : ∀ i, (R.corners i).outerSide=(R.corners i).horizonSide) : |wedge v w| ≤ 1 :=
  balanced_index L.corners R.corners v w (index_from_poles L R E v w endpoints) left right

#print axioms index_from_poles
#print axioms balanced_index_from_poles
end
end VacuumBlackHoles.General
