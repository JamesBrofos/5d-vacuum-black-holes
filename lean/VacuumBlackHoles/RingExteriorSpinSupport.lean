import VacuumBlackHoles.RingExteriorSpinInequality

/-! The normalized weights in the exterior spin estimate, with the
two exterior orientations measured inward from their own endpoints. -/
namespace VacuumBlackHoles.ExteriorSpin
noncomputable section
open Finset

theorem coordinate_moment_bound {ι : Type*} [DecidableEq ι] (S : Finset ι) (H o : ι)
    (g t c x : ι→ℝ) (D J : ℝ) (hH : H∈S) (ho : o∈S) (different : o≠H)
    (positive : ∀i∈S,i≠H→0≤g i) (coordinates : ∀i∈S,0≤x i)
    (extent : 0<D) (horizon : x H=D) (origin : x o=0)
    (support : ∀i∈S,D<x i→g i*t i*c i=0) (axis : (c o)^2=1)
    (time : ∑i∈S,g i*(t i)^2= -1) (mixed : ∑i∈S,g i*t i*c i=0)
    (angular : ∑i∈S,g i*(c i)^2=1) (spin : ∑i∈S,x i*(g i*t i*c i)=J) :
    g o≤1+(J/D)^2 := by
  let u (i : ι) := min 1 (x i/D)
  have range (i : ι) (hi : i∈S) : (u i)^2≤1 := by
    have lo : 0≤u i := le_min (by norm_num) (div_nonneg (coordinates i hi) extent.le)
    have up : u i≤1 := min_le_left _ _
    nlinarith only [mul_nonneg (sub_nonneg.mpr up) (show 0≤1+u i by positivity)]
  have spin' : ∑i∈S,(1-u i)*(g i*t i*c i)= -J/D := by
    have part (i : ι) (hi : i∈S) : (1-u i)*(g i*t i*c i)=g i*t i*c i-x i*(g i*t i*c i)/D := by
      by_cases inRange : x i≤D
      · rw [show u i=x i/D from min_eq_right ((div_le_one extent).mpr inRange)]
        ring
      · rw [support i hi (lt_of_not_ge inRange)]
        ring
    rw [sum_congr rfl part,sum_sub_distrib,←sum_div,mixed,spin]
    ring
  have b := weighted_moment_bound S H o g t c u _ hH ho different positive range
    (by simp [u,horizon,extent.ne']) (by simp [u,origin]) axis time mixed angular spin'
  simpa only [neg_div,neg_sq] using b

#print axioms coordinate_moment_bound
end
end VacuumBlackHoles.ExteriorSpin
