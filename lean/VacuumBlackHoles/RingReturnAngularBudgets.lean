import VacuumBlackHoles.RingFirstAxisReturn
import VacuumBlackHoles.RingFiniteAxisSpinBound

/-! The two nonnegative ordinary angular sums used to compare the complete
opposite lists in the repeated-axis spin cost. The estimates precede balance. -/
namespace VacuumBlackHoles.GeneralGram.Indexed.SpatialPeriod
noncomputable section
open GeneralTransfer SameSide Matrix Finset ReturningRow ProjectedSpin Spin

/-- The ordinary poles before the lower, and after the upper, horizon endpoint. -/
def leftOrdinary (d : GeneralTransfer.Data) := range d.firstPart.length
def rightOrdinary (d : GeneralTransfer.Data) := (range d.corners.length).filter (d.firstPart.length+1<·)

private theorem remote_angular_sum (S T : Finset ℕ) (H : ℕ) (w t a : ℕ → ℝ) (C : ℝ)
    (head : H∈S) (inside : T⊆S.erase H) (pos : ∀ i∈S.erase H, 0≤w i)
    (remote : ∀ i∈T, t i=0) (tt : (∑ i∈S, w i*(t i)^2) = -1)
    (ta : (∑ i∈S, w i*t i*a i)=0) (aa : (∑ i∈S, w i*(a i)^2)=C) :
    (∑ i∈T, w i*(a i)^2) ≤ C := by
  have tn : t H ≠ 0 := by
    intro zero
    have non := sum_nonneg (s:=S.erase H) (fun i hi => mul_nonneg (pos i hi) (sq_nonneg (t i)))
    rw [←add_sum_erase _ _ head] at tt
    simp only [zero,zero_pow (by decide : 2≠0),mul_zero,zero_add] at tt
    linarith
  let c := a H/t H
  let f := fun i => a i-c*t i
  have vanish : f H=0 := by simp [f,c,tn]
  have all : (∑ i∈S, w i*(f i)^2) = C-c^2 := by
    calc _ = (∑ i∈S, w i*(a i)^2)-2*c*(∑ i∈S, w i*t i*a i)+c^2*(∑ i∈S, w i*(t i)^2) := by
               simp only [mul_sum,←sum_sub_distrib,←sum_add_distrib]
               exact sum_congr rfl fun _ _ => by dsimp only [f]; ring
         _ = _ := by rw [tt,ta,aa]; ring
  rw [←add_sum_erase _ _ head,vanish,zero_pow (by decide : 2≠0),mul_zero,zero_add] at all
  have retained := sum_le_sum_of_subset_of_nonneg (f:=fun i => w i*(f i)^2) inside
    (fun i hi _ => mul_nonneg (pos i hi) (sq_nonneg _))
  have atRemote (i : ℕ) (hi : i∈T) : w i*(f i)^2=w i*(a i)^2 := by simp [f,remote i hi]
  rw [sum_congr rfl atRemote,all] at retained
  linarith only [retained,sq_nonneg c]

/-- All left ordinary readings of the right exterior cost at most one, and
all right ordinary readings of the first left finite axis cost at most its
first incoming pivot minus one. Either list can contain arbitrarily many poles. -/
theorem opposite_angular_budgets (d : GeneralTransfer.Data) (h : Signed d) (l : 0<d.leftAxes.length)
    (unit : ((rodAt d 1).inv 2 1)^2=1) (aligned : (rodAt d 1).inv 2 2=0) :
    (∑ i∈leftOrdinary d, rightSquare d i) ≤ 1 ∧
    (∑ i∈rightOrdinary d, firstSquare d i) ≤ lowerWeight d 0-1 := by
  let S := range d.corners.length
  let n := d.firstPart.length
  have nH : n+1<d.corners.length := horizon_index_lt d
  have member : 0 ∈ S := mem_range.mpr (by omega)
  have weights (e : End) (i : ℕ) (hi : i∈S.erase (e.horizon d)) : 0≤e.weight d i :=
    (ordinary_weight e d h i (mem_range.mp (mem_of_mem_erase hi)) (ne_of_mem_erase hi)).le
  obtain ⟨rtt,rta,raa⟩ := exterior_moments End.right d h
  constructor
  · apply remote_angular_sum S (leftOrdinary d) n (lowerWeight d)
      (fun i => lowerCol d i d.corners.length 0) (fun i => lowerCol d i d.corners.length 2) 1
      (mem_range.mpr (by omega)) _ (weights End.right) _ rtt rta raa
    · intro i hi
      have early : i<n := mem_range.mp hi
      exact mem_erase.mpr ⟨early.ne,mem_range.mpr (by omega)⟩
    · intro i hi; exact earlier_time_zero d h (mem_range.mp hi)
  · obtain ⟨a,rest,eq⟩ := List.exists_cons_of_ne_nil (List.length_pos_iff.mp l)
    have f := (finite_spin_moment d h [] a rest (by simpa using eq)).1
    have t := (exterior_moments End.left d h).1
    let near := fun i => lowerWeight d i*(lowerCol d i 1 2)^2
    have first : (∑ i∈S,near i)=lowerWeight d 0 := by
      rw [sum_eq_single 0]
      · dsimp only [near]; rw [lower_own d h 0 (mem_range.mp member)]; ring
      · intro i _ nz; simp [near,lower_outside d i 1 2 (Nat.pos_of_ne_zero nz)]
      · exact fun absent => (absent member).elim
    have ax := first_axis_axial d h l
    have pair := axial_pair_sum d h (a:=1) le_rfl (by omega) ax ax
    change (∑ i∈S, HorizonRow.pair d 1 1 i)=_ at pair
    simp only [HorizonRow.pair,←sq,sum_sub_distrib,aligned,zero_pow (by decide : 2≠0),sub_zero] at pair
    have aa : (∑ i∈S, upperWeight d i*(upperCol d i 1 2)^2)=lowerWeight d 0-1 := by
      change (∑ i∈S,near i)-(∑ i∈S,upperWeight d i*(upperCol d i 1 2)^2)=_ at pair
      rw [first,unit] at pair; linarith only [pair]
    apply remote_angular_sum S (rightOrdinary d) (n+1) (upperWeight d)
      (fun i => upperCol d i 0 0) (fun i => upperCol d i 1 2) _
      (mem_range.mpr nH) _ (weights End.left) _ t f aa
    · intro i hi
      obtain ⟨bound,late⟩ := mem_filter.mp hi
      exact mem_erase.mpr ⟨late.ne',bound⟩
    · intro i hi
      obtain ⟨bound,late⟩ := mem_filter.mp hi
      exact HorizonRow.later_time_zero d h (mem_range.mp bound) late

#print axioms opposite_angular_budgets
end
end VacuumBlackHoles.GeneralGram.Indexed.SpatialPeriod
