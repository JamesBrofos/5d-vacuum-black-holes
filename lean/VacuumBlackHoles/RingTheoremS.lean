import VacuumBlackHoles.RingUniversalFirstTime
import VacuumBlackHoles.RingSplitSmallTimeExclusion
import VacuumBlackHoles.RingSmallerSideReflection

/-! The all-count split-ring exclusion and its unoriented index-zero form. -/
namespace VacuumBlackHoles.GeneralTransfer
noncomputable section
open GeneralGram.Indexed GeneralGram.Indexed.SpatialPeriod

/-- Theorem S in its stronger two-axis form. The complete opposite finite
axis list is arbitrary. Both physical spins and all positive horizon
lengths are included. -/
theorem smaller_side_split_unbalanced (d : Data) (h : Signed d) (lat : AdmissibleLattice d)
    (left : 2 ≤ d.leftAxes.length) (right : 0 < d.rightAxes.length)
    (order : upperWeight d 0 ≤ lowerWeight d (lastRightSite d)) : ¬ d.Balanced := by
  intro bal
  have time := universal_first_time_square d h lat bal left right order
  exact FirstTurn.short_first_time_excluded d h lat left right order time.le bal

/-- Every populated primitive split ring is unbalanced, in either Weyl
orientation and for arbitrary horizon winding. -/
theorem admissible_split_ring_unbalanced (d : Data) (h : Signed d) (lat : AdmissibleLattice d)
    (ring : d.index=0) (left : 0 < d.leftAxes.length) (right : 0 < d.rightAxes.length) :
    ¬ d.Balanced :=
  orient_smaller_pivot (fun e eh el _ le ri ord => smaller_side_split_unbalanced e eh el le ri ord)
    d h lat ring left right

/-- The formerly separate arbitrary-opposite smaller-side doubleton exclusion. -/
theorem smaller_doubleton_unbalanced (d : Data) (h : Signed d) (lat : AdmissibleLattice d)
    (left : d.leftAxes.length=2) (right : 0 < d.rightAxes.length)
    (order : upperWeight d 0 ≤ lowerWeight d (lastRightSite d)) : ¬ d.Balanced :=
  smaller_side_split_unbalanced d h lat left.ge right order

#print axioms smaller_side_split_unbalanced
#print axioms admissible_split_ring_unbalanced
#print axioms smaller_doubleton_unbalanced
end
end VacuumBlackHoles.GeneralTransfer
