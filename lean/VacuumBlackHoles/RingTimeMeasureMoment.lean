import VacuumBlackHoles.GeneralCornerPressure

/-! The sum of the two distance-weighted exterior time measures, expressed
as the second coefficient of the original time diagonals at infinity. -/
namespace VacuumBlackHoles.GeneralTransfer
noncomputable section
open SameSide Finset Filter
open scoped Topology

def leftBudget (d : Data) :=
  ∑ x ∈ leftTimeNodes d, (d.B-x)*rightPressureWeight d x

def rightBudget (d : Data) :=
  ∑ x ∈ rightTimeNodes d, (x-d.A)*leftPressureWeight d x

theorem budgets_nonneg (d : Data) (h : Signed d) : 0≤leftBudget d ∧ 0≤rightBudget d :=
  ⟨sum_nonneg (fun x hx => mul_nonneg ((weight_distances d).1 x hx) ((pressure_weights_nonneg d h).1 x hx)),
   sum_nonneg (fun x hx => mul_nonneg ((weight_distances d).2 x hx) ((pressure_weights_nonneg d h).2 x hx))⟩

private theorem budget_moment (d : Data) (h : Signed d) :
    (∑x∈d.nodes,x*(leftTimePole d x+rightTimePole d x)) = d.h+leftBudget d+rightBudget d := by
  have signedL : (∑x∈d.nodes,leftTimePole d x)=1 := left_time_sum d h
  have signedR : (∑x∈d.nodes,rightTimePole d x)= -1 := right_time_sum d h
  have left := sum_right_time_support d h (fun x => (x-d.B)*leftTimePole d x)
    (fun x hx gt => by rw [(time_poles_outside d h hx).1 gt,mul_zero])
  have right := sum_left_time_support d h (fun x => (x-d.A)*rightTimePole d x)
    (fun x hx lt => by rw [(time_poles_outside d h hx).2 lt,mul_zero])
  have same (x : ℝ) : (x-d.B)*leftTimePole d x=(d.B-x)*rightPressureWeight d x := by
    unfold rightPressureWeight; ring
  simp only [sub_self,zero_mul,zero_add] at left
  have selected : (∑x∈leftTimeNodes d,(x-d.B)*leftTimePole d x)=leftBudget d :=
    Finset.sum_congr rfl (fun x _ => same x)
  rw [selected] at left
  simp only [sub_self,zero_mul,zero_add] at right
  change (∑ x∈d.nodes,(x-d.B)*leftTimePole d x)=leftBudget d at left
  change (∑ x∈d.nodes,(x-d.A)*rightTimePole d x)=rightBudget d at right
  simp only [sub_mul,sum_sub_distrib,←mul_sum,signedL,signedR,mul_one,mul_neg,sub_neg_eq_add] at left right
  simp only [mul_add,sum_add_distrib,Data.B] at *
  linarith

theorem time_measure_limit (d : Data) (h : Signed d) :
    Tendsto (fun y => y^2*(fraction d.nodes (leftTimePoly d) y+fraction d.nodes (rightTimePoly d) y-2))
      atTop (𝓝 (d.h+leftBudget d+rightBudget d)) := by
  let l := leftTimePole d
  let r := rightTimePole d
  have L : ∑x∈d.nodes,l x=1 := left_time_sum d h
  have R : ∑x∈d.nodes,r x= -1 := right_time_sum d h
  have zero : (∑x∈d.nodes,(l x+r x))=0 := by rw [sum_add_distrib,L,R]; ring
  obtain ⟨cl,cr⟩ := time_constants d h
  have lim : Tendsto (fun y => ∑x∈d.nodes,x*(l x+r x)*(y/(y-x))) atTop
      (𝓝 (∑x∈d.nodes,x*(l x+r x))) :=
    tendsto_finsetSum _ (fun x _ => by simpa using (kernel_tendsto x).const_mul (x*(l x+r x)))
  rw [←budget_moment d h]
  apply lim.congr'
  filter_upwards [eventually_outside d.nodes] with y hy
  rw [partial_of_constant d.nodes _ 1 cl hy,partial_of_constant d.nodes _ 1 cr hy]
  change (∑x∈d.nodes,x*(l x+r x)*(y/(y-x)))=y^2*((1+∑x∈d.nodes,l x/(y-x))+(1+∑x∈d.nodes,r x/(y-x))-2)
  have eq (x : ℝ) (hx : x∈d.nodes) : x*(l x+r x)*(y/(y-x))=
      y^2*(l x/(y-x)+r x/(y-x))-y*(l x+r x) := by
    field_simp [sub_ne_zero.mpr (show y≠x from fun e => hy (e.symm ▸ hx))]; ring
  rw [sum_congr rfl eq,sum_sub_distrib,←mul_sum,←mul_sum,zero,sum_add_distrib]
  ring

#print axioms time_measure_limit
end
end VacuumBlackHoles.GeneralTransfer
