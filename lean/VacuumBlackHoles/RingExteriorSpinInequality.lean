import VacuumBlackHoles.RingNativeTimeBudget

/-! Weighted exterior time and axis moments with one exceptional horizon pole. -/
namespace VacuumBlackHoles.ExteriorSpin
noncomputable section
open Finset

theorem weighted_moment_bound {ι : Type*} [DecidableEq ι] (S : Finset ι) (H o : ι)
    (g t c u : ι→ℝ) (J : ℝ) (hH : H∈S) (ho : o∈S) (different : o≠H)
    (positive : ∀i∈S,i≠H → 0≤g i) (range : ∀i∈S,(u i)^2≤1)
    (atH : u H=1) (atO : u o=0) (axis : (c o)^2=1)
    (time : ∑i∈S,g i*(t i)^2= -1) (mixed : ∑i∈S,g i*t i*c i=0)
    (angular : ∑i∈S,g i*(c i)^2=1) (spin : ∑i∈S,(1-u i)*(g i*t i*c i)=J) :
    g o≤1+J^2 := by
  let A := S.erase H
  let T := A.erase o
  have oA : o∈A := mem_erase.mpr ⟨different,ho⟩
  have aw (i : ι) (hi : i∈A) : 0≤g i := positive i (mem_of_mem_erase hi) (ne_of_mem_erase hi)
  have split (v : ι→ℝ) : (∑i∈S,v i)=v H+v o+∑i∈T,v i := by
    rw [←add_sum_erase _ v hH]
    change v H+∑i∈A,v i=_
    rw [←add_sum_erase _ v oA,add_assoc]
  rw [split] at time mixed angular spin
  simp only [atH,sub_self,zero_mul,zero_add,atO,sub_zero,one_mul] at spin
  rw [axis,mul_one] at angular
  have base : 0≤∑i∈T,g i*(t i)^2 :=
    sum_nonneg fun i hi=>mul_nonneg (aw i (mem_of_mem_erase hi)) (sq_nonneg _)
  have head := mul_nonneg (aw o oA) (sq_nonneg (t o))
  have nz : t H≠0 := by intro z;rw [z] at time; nlinarith only [time,head,base]
  let k := c H/t H
  have useK : k*t H=c H := by dsimp [k];field_simp
  let X := ∑i∈T,g i*(u i*t i)^2
  let Y := ∑i∈T,g i*u i*t i*c i
  let Z := ∑i∈T,g i*(c i)^2
  have xBound : X≤∑i∈T,g i*(t i)^2 := by
    apply sum_le_sum
    intro i hi
    rw [mul_pow]
    have bound := mul_le_mul_of_nonneg_right (range i (mem_of_mem_erase (mem_of_mem_erase hi))) (sq_nonneg (t i))
    exact mul_le_mul_of_nonneg_left (by simpa using bound) (aw i (mem_of_mem_erase hi))
  have mix : J+Y= -(g H*t H*c H) := by
    have decomp : (∑ i∈T,(1-u i)*(g i*t i*c i))=(∑i∈T,g i*t i*c i)-Y := by
      dsimp only [Y]
      rw [←sum_sub_distrib]
      exact sum_congr rfl (fun _ _ => by ring)
    rw [decomp] at spin
    linarith only [spin,mixed]
  have squares : 0≤Z-2*k*Y+k^2*X := by
    have cert : Z-2*k*Y+k^2*X=∑i∈T,g i*(c i-k*u i*t i)^2 := by
      simp only [Z,Y,X,mul_sum,←sum_sub_distrib,←sum_add_distrib]
      exact sum_congr rfl (fun _ _ => by ring)
    rw [cert]
    exact sum_nonneg (fun i hi => mul_nonneg (aw i (mem_of_mem_erase hi)) (sq_nonneg _))
  have upper := mul_le_mul_of_nonneg_left
    (show 1+X≤ -(g H*(t H)^2) by linarith only [xBound,time,head]) (sq_nonneg k)
  have dotEq : k*(J+Y)= -(g H*(c H)^2) := by rw [mix,←useK];ring
  have timeEq : k^2*(-(g H*t H^2))= -(g H*c H^2) := by rw [←useK];ring
  change g H*(c H)^2+g o+Z=1 at angular
  nlinarith only [squares,sq_nonneg (J-k),upper,dotEq,timeEq,angular]

#print axioms weighted_moment_bound
end
end VacuumBlackHoles.ExteriorSpin
