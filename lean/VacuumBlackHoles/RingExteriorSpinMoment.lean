import VacuumBlackHoles.RingTimeMeasureMoment

/-! A scalar second coefficient of the simple-pole expansion at infinity. -/
namespace VacuumBlackHoles.GeneralTransfer
noncomputable section
open SameSide Filter Finset Polynomial
open scoped Topology

theorem second_moment_of_decay (s : Finset ℝ) (P : ℝ[X]) (m : ℝ)
    (atInf : Tendsto (fun y => y^2*fraction s P y) atTop (𝓝 m)) :
    (∑x∈s,nodeResidue s (fun y=>P.eval y) x)=0 ∧
    (∑x∈s,x*nodeResidue s (fun y=>P.eval y) x)=m := by
  let r := nodeResidue s (fun y=>P.eval y)
  have first : Tendsto (fun y => y*fraction s P y) atTop (𝓝 0) := by
    apply unscale _ m
    simpa only [sq,mul_assoc] using atInf
  have base := unscale _ 0 first
  have mass : (∑x∈s,r x)=0 := sum_of_infinity s P 0 0 base (by simpa only [sub_zero] using first)
  refine ⟨mass,?_⟩
  have shift : Tendsto (fun y => ∑x∈s,x*r x*(y/(y-x))) atTop (𝓝 (∑x∈s,x*r x)) :=
    tendsto_finsetSum _ (fun x _ => by simpa using (kernel_tendsto x).const_mul (x*r x))
  apply tendsto_nhds_unique shift
  apply atInf.congr'
  filter_upwards [eventually_outside s] with y hy
  rw [partial_of_constant s P 0 base hy,zero_add]
  change y^2*(∑x∈s,r x/(y-x))=∑x∈s,x*r x*(y/(y-x))
  have term (x : ℝ) (hx : x∈s) : x*r x*(y/(y-x))=y^2*(r x/(y-x))-y*r x := by
    field_simp [sub_ne_zero.mpr (show y≠x from fun e=>hy (e.symm ▸ hx))];ring
  rw [sum_congr rfl term,sum_sub_distrib,←mul_sum,←mul_sum,mass,mul_zero,sub_zero]

#print axioms second_moment_of_decay
end
end VacuumBlackHoles.GeneralTransfer
