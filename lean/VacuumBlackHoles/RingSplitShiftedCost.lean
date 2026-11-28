import VacuumBlackHoles.RingSplitSpinWeightedSums

/-! Eliminating the single exceptional upper horizon weight retains all
ordinary distant angular poles with their reflected signs. -/
namespace VacuumBlackHoles.GeneralGram.Indexed.ProjectedSpin
noncomputable section
open Matrix SameSide GeneralTransfer HorizonRow Spin Finset RingExterior General
open scoped Matrix

theorem shift_moment (d : GeneralTransfer.Data) (h : Signed d) :
    (∑i∈range d.corners.length,timeSquare d i)=d.L.upper.1^2-1:=by
  obtain ⟨tt,tc,cc⟩:=exterior_moments End.left d h
  change (∑i∈range d.corners.length,upperWeight d i*(upperCol d i 0 0)^2)= -1 at tt
  change (∑i∈range d.corners.length,upperWeight d i*upperCol d i 0 0*upperCol d i 0 2)=0 at tc
  change (∑i∈range d.corners.length,upperWeight d i*(upperCol d i 0 2)^2)=1 at cc
  calc
    _ = (∑i∈range d.corners.length,upperWeight d i*(upperCol d i 0 0)^2)-
        2*d.L.upper.1*(∑i∈range d.corners.length,upperWeight d i*upperCol d i 0 0*upperCol d i 0 2)+
        d.L.upper.1^2*(∑i∈range d.corners.length,upperWeight d i*(upperCol d i 0 2)^2):=by
      simp only [mul_sum,←sum_add_distrib,←sum_sub_distrib]
      exact sum_congr rfl fun i _=>by unfold timeSquare shiftedComponent;ring
    _ = _:=by rw [tt,tc,cc];ring

theorem cost_at_first_value (d : GeneralTransfer.Data) (h : Signed d) :
    shiftedCost d=1-d.L.upper.1^2+d.B*(firstValue d (timeSquare d) 1-1)+
      ∑j : Fin d.rightAxes.length,
      (1-d.B/(nodeAt d (rightSite d j.castSucc)).atY)*timeSquare d (rightSite d j.castSucc):=by
  let S:=range d.corners.length
  have h0 : 0∈S:=mem_range.mpr (by rw [corner_count];omega)
  have t0 : timeSquare d 0=0:=by simp [timeSquare,(initial_shift d h).2.2]
  have divsum : (∑i∈S,timeSquare d i/(nodeAt d i).atY)=firstValue d (timeSquare d) 1-1:=by
    unfold firstValue
    rw [←add_sum_erase S _ h0,t0,zero_div,zero_add];ring
  let term:=fun i=>(d.B/(nodeAt d i).atY-1)*timeSquare d i
  have all : (∑i∈S,term i)=d.B*(firstValue d (timeSquare d) 1-1)-(d.L.upper.1^2-1):=by
    rw [←divsum,←shift_moment d h,mul_sum,←sum_sub_distrib]
    exact sum_congr rfl fun i _=>by dsimp [term];ring
  rw [show (∑i∈S,term i)=_ from split_sum d term] at all
  have first : term 0=0:=by dsimp [term];rw [t0,mul_zero]
  have pos : 0<d.B:=(node_distances End.left d h).2.1
  have endH : term (d.firstPart.length+1)=0:=by
    dsimp [term];rw [node_horizon_upper,show d.horizonUpper.atY=d.B from rfl,div_self pos.ne'];ring
  have near : (∑i∈beforeUpper d,term i)=shiftedCost d:=by
    apply sum_congr rfl
    intro i hi
    have y:=(near_positions d h hi).1
    dsimp [term,distance];field_simp [y.ne']
  have far : (∑j : Fin d.rightAxes.length,term (rightSite d j.castSucc))=
      -(∑j : Fin d.rightAxes.length,(1-d.B/(nodeAt d (rightSite d j.castSucc)).atY)*timeSquare d (rightSite d j.castSucc)):=by
    rw [←sum_neg_distrib];exact sum_congr rfl fun _ _=>by dsimp [term];ring
  rw [first,near,endH,far] at all
  linarith only [all]

theorem positive_cost_bound (d : GeneralTransfer.Data) (h : Signed d) (bal : d.Balanced)
    (first : firstValue d (timeSquare d) 1<1) :
    shiftedCost d<1-d.L.upper.1^2*(d.Dplus*d.Hplus) :=by
  have B : 0<d.B:=(node_distances End.left d h).2.1
  have far : (∑j : Fin d.rightAxes.length,(1-d.B/(nodeAt d (rightSite d j.castSucc)).atY)*
      timeSquare d (rightSite d j.castSucc))≤d.L.upper.1^2*farRightAngularWeight d:=by
    unfold farRightAngularWeight
    rw [mul_sum]
    apply sum_le_sum
    intro i _
    let k:=rightSite d i.castSucc
    obtain ⟨yx,pos,nul⟩:=remote_positions d h i
    have decay : 1-d.B/(nodeAt d k).atY≤1:=sub_le_self _ (div_nonneg B.le (B.trans yx).le)
    have factor : timeSquare d k=d.L.upper.1^2*(upperWeight d k*(upperCol d k 0 2)^2):=by
      simp [timeSquare,shiftedComponent,k,nul];ring
    change (1-d.B/(nodeAt d k).atY)*timeSquare d k≤d.L.upper.1^2*(upperWeight d k*(upperCol d k 0 2)^2)
    rw [factor]
    exact mul_le_of_le_one_left (mul_nonneg (sq_nonneg _) (mul_nonneg pos.le (sq_nonneg _))) decay
  have weak:=(remote_exterior_bound d h).1
  rw [show leftRatios d=1 from sideRatio_of_balance _ (ordinary_balance d h bal).1,mul_one] at weak
  have w:=mul_le_mul_of_nonneg_left weak (sq_nonneg d.L.upper.1)
  rw [cost_at_first_value d h]
  nlinarith only [w,far,mul_neg_of_pos_of_neg B (sub_neg.mpr first)]

#print axioms cost_at_first_value
#print axioms positive_cost_bound
end
end VacuumBlackHoles.GeneralGram.Indexed.ProjectedSpin
