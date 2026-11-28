import VacuumBlackHoles.RingOneSidedHorizonMass

/-! The exact squared norm of the shifted horizon row on every ordinary
pole, for any number and choice of axes after the horizon. -/
namespace VacuumBlackHoles.GeneralGram.Indexed.HorizonRow
noncomputable section
open GeneralTransfer SameSide Matrix Finset Spin
open scoped Matrix

def shifted (d : GeneralTransfer.Data) (i : ℕ) := upperCol d i 1 2-d.w2*upperCol d i 0 2

theorem shifted_norm (d : GeneralTransfer.Data) (h : Signed d) (left : d.leftAxes=[]) :
    (∑i∈ordinary d,upperWeight d i*(shifted d i)^2)=
      1-d.Hminus-d.w1^2-d.Dplus*d.Hplus*(d.w2-d.L.upper.1)^2 := by
  obtain ⟨n,_,_,_⟩ := head_sites d left
  have top : 1<d.corners.length := by simpa [n] using horizon_index_lt d
  obtain ⟨hh,lh⟩ := horizon_moments d h
  simp only [n,Nat.zero_add] at hh lh
  have ll := (exterior_moments End.left d h).2.2
  change (∑i∈range d.corners.length,upperWeight d i*(upperCol d i 0 2)^2)=1 at ll
  rw [partition d _ top] at hh lh ll
  have lo := weights_horizon_lower d
  have up := weights_horizon_upper d
  simp only [n,Nat.zero_add] at lo up
  have u0 := upper_own d h 0 (by omega)
  have u1 := upper_own d h 1 top
  have a0 : pair d 1 1 0= -d.Hminus := by
    simp [pair,lower_own d h 0 (by omega),upper_outside d 0 1 2 (by decide),lo.2]
  have b0 : pair d 0 1 0=0 := by
    simp [pair,lower_outside d 0 0 2 (by decide),upper_outside d 0 1 2 (by decide)]
  have a1 : pair d 1 1 1=d.Hplus := by
    simp [pair,u1,lower_outside d 1 1 2 (by decide),up.1]
  have b1 : pair d 0 1 1=d.Hplus*upperCol d 1 0 2 := by
    simp [pair,u1,lower_outside d 1 0 2 (by decide),up.1]
  have inner (i : ℕ) (hi : i∈ordinary d) : 1 ≤ i := (show 1 < i from (mem_filter.mp hi).2).le
  have oh (i : ℕ) (hi : i∈ordinary d) : pair d 1 1 i= -(upperWeight d i*(upperCol d i 1 2)^2) := by
    simp [pair,lower_outside d i 1 2 (inner i hi),pow_two]
  have ol (i : ℕ) (_hi : i∈ordinary d) : pair d 0 1 i= -(upperWeight d i*upperCol d i 0 2*upperCol d i 1 2) := by
    simp [pair,lower_outside d i 0 2 (Nat.zero_le _),mul_assoc]
  rw [a0,a1,sum_congr rfl oh,sum_neg_distrib] at hh
  rw [b0,b1,sum_congr rfl ol,sum_neg_distrib] at lh
  rw [lo.1,up.1,u0,one_pow,mul_one] at ll
  have eq : (∑i∈ordinary d,upperWeight d i*shifted d i^2)=
      (∑i∈ordinary d,upperWeight d i*upperCol d i 1 2^2) -
      2*d.w2*(∑i∈ordinary d,upperWeight d i*upperCol d i 0 2*upperCol d i 1 2)+
      d.w2^2*(∑i∈ordinary d,upperWeight d i*upperCol d i 0 2^2) := by
    simp only [mul_sum,←sum_sub_distrib,←sum_add_distrib]
    exact sum_congr rfl (fun _ _=>by unfold shifted;ring)
  have form : (∑i∈ordinary d,upperWeight d i*shifted d i^2)=
      d.Hplus*(1-d.w2*upperCol d 1 0 2)^2-d.Hminus-d.w1^2-d.Dplus*d.w2^2 := by
    rw [eq]
    linear_combination -hh + 2*d.w2*lh + d.w2^2*ll
  have ⟨mass,spin⟩ := first_time_identities d h left
  obtain ⟨_,_,_,readout⟩ := first_two_columns d h left
  have col : upperCol d 1 0 2= -d.Dplus*d.L.upper.1 := by
    rw [readout,spin];field_simp [h.horizon.ne']
  rw [form,col]
  linear_combination (1+d.Dplus*d.w2^2)*mass

theorem shifted_component_bound (d : GeneralTransfer.Data) (h : Signed d) (left : d.leftAxes=[])
    {i : ℕ} (hi : i∈ordinary d) :
    upperWeight d i*shifted d i^2 < 1-d.w1^2 := by
  obtain ⟨n,_,_,_⟩ := head_sites d left
  have non (k : ℕ) (hk : k∈ordinary d) : 0≤upperWeight d k*shifted d k^2 := by
    have kt : 1<k := (mem_filter.mp hk).2
    have wt := ordinary_weight End.left d h k (mem_range.mp (mem_filter.mp hk).1)
      (by change k≠d.firstPart.length+1;simp only [n,Nat.zero_add];omega)
    exact mul_nonneg wt.le (sq_nonneg _)
  have le := single_le_sum non hi
  rw [shifted_norm d h left] at le
  nlinarith only [le,h.lowerH,mul_nonneg (mul_nonneg (adjacent_positive d h).1.le h.upperH.le)
    (sq_nonneg (d.w2-d.L.upper.1))]

#print axioms shifted_norm
#print axioms shifted_component_bound
end
end VacuumBlackHoles.GeneralGram.Indexed.HorizonRow
