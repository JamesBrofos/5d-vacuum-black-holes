import VacuumBlackHoles.RingTerminalShiftedReading

/-! The distance and full remote upper-angular sum in the exterior
shifted-time interpolation. The reciprocal denominator retains the actual
outer time value in each orientation. -/
namespace VacuumBlackHoles.GeneralGram.Indexed.SpatialPeriod
noncomputable section
open GeneralTransfer SameSide Spin ProjectedSpin Finset

set_option maxHeartbeats 500000 in
private theorem remote_first_cost (d : GeneralTransfer.Data) (h : Signed d) :
    let P := upperWeight d 0
    let β := d.L.upper.1
    P/(1+P*β^2)+(∑ j : Fin d.rightAxes.length, upperWeight d (rightSite d j.castSucc)*
      (upperCol d (rightSite d j.castSucc) 0 2)^2) ≤ 1 := by
  let S := range d.corners.length
  let H := d.firstPart.length+1
  let w := upperWeight d
  let t := fun i => upperCol d i 0 0
  let a := fun i => upperCol d i 0 2
  let P := upperWeight d 0
  let β := d.L.upper.1
  have hi : H < d.corners.length := horizon_index_lt d
  have inH : H∈S := mem_range.mpr hi
  obtain ⟨tt,ta,aa⟩ := exterior_moments End.left d h
  change (∑ i∈S,w i*(t i)^2)= -1 at tt
  change (∑ i∈S,w i*t i*a i)=0 at ta
  change (∑ i∈S,w i*(a i)^2)=1 at aa
  have inv : t H≠0 := by
    intro z
    have good := sum_nonneg (s:=S.erase H) (fun i hh => mul_nonneg
      (ordinary_weight End.left d h i (mem_range.mp (mem_of_mem_erase hh)) (ne_of_mem_erase hh)).le (sq_nonneg (t i)))
    rw [←add_sum_erase _ _ inH,z,zero_pow (by decide : 2≠0),mul_zero,zero_add] at tt
    change 0≤∑ i∈S.erase H,w i*(t i)^2 at good
    linarith only [good,tt]
  let k := a H/t H
  let g := fun i => a i-k*t i
  let f := fun i => w i*(g i)^2
  have all : (∑ i∈S,f i)=1-k^2 := by
    calc _ = (∑ i∈S,w i*(a i)^2)-2*k*(∑ i∈S,w i*t i*a i)+k^2*(∑ i∈S,w i*(t i)^2) := by
               simp only [mul_sum,←sum_sub_distrib,←sum_add_distrib]
               exact sum_congr rfl fun i _ => by dsimp [f,g];ring
         _ = _ := by rw [tt,ta,aa];ring
  have zer : f H=0 := by simp [f,g,k,inv]
  have initial : f 0=P*(1-k*β)^2 := by simp only [f,g,a,t,(initial_shift d h).1,(initial_shift d h).2.1,P,β,w]
  have near := sum_nonneg (s:=beforeUpper d) (fun i hi => mul_nonneg (near_positions d h hi).2.2.le (sq_nonneg (g i)))
  change 0≤∑ i∈beforeUpper d,f i at near
  have remote (j : Fin d.rightAxes.length) :
      f (rightSite d j.castSucc)=w (rightSite d j.castSucc)*(a (rightSite d j.castSucc))^2 := by
    dsimp only [f,g,t];rw [(remote_positions d h j).2.2];ring
  change (∑ i∈range d.corners.length,f i)=_ at all
  rw [split_sum d f,initial,show f (d.firstPart.length+1)=0 from zer,add_zero] at all
  simp only [remote] at all
  have pos : 0 < P := left_upper_pos d h 0
  have den : 0 < 1+P*β^2 := add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg pos.le (sq_nonneg _))
  have min : P/(1+P*β^2)≤k^2+P*(1-k*β)^2 := (div_le_iff₀ den).mpr
    (by nlinarith only [sq_nonneg ((1+P*β^2)*k-P*β)])
  change P/(1+P*β^2)+(∑ j : Fin d.rightAxes.length,w (rightSite d j.castSucc)*(a (rightSite d j.castSucc))^2)≤1
  linarith only [all,near,min]

/-- The full shifted angular cost at the left exterior, retaining the
opposite extent and optimized contribution of the first time/axis pair. -/
theorem sharp_left_shifted_cost (d : GeneralTransfer.Data) (h : Signed d) (lat : AdmissibleLattice d)
    (bal : d.Balanced) (left : 0 < d.leftAxes.length) (right : 0 < d.rightAxes.length) :
    let P := upperWeight d 0
    let t := d.L.upper.1^2
    let ρ := (d.Z-d.B)/d.Z
    shiftedCost d+d.B*(1-1/P^2) ≤ (1-ρ)*(1-t)+ρ/(1+P*t) := by
  let P := upperWeight d 0
  let t := d.L.upper.1^2
  let ρ := (d.Z-d.B)/d.Z
  let a := fun (j : Fin d.rightAxes.length) => upperWeight d (rightSite d j.castSucc)*
    (upperCol d (rightSite d j.castSucc) 0 2)^2
  have lu := left_lattice_unit d lat left
  have lb := (extreme_balances d h bal left right).1
  have pp : 0 < P := left_upper_pos d h 0
  have bp := (node_distances End.left d h).2.1
  change 0 < d.B at bp
  have zp := (split_locations d h left right).2.2.2
  rw [(outer_positions d).2] at zp
  have zz := bp.trans zp
  have rp : 0≤ρ := div_nonneg (sub_nonneg.mpr zp.le) zz.le
  have tp : 0≤t := sq_nonneg _
  have den : 0 < 1+P*t := add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg pp.le (sq_nonneg _))
  have far := remote_first_cost d h
  change P/(1+P*t)+(∑ j : Fin d.rightAxes.length,a j)≤1 at far
  have weights (j : Fin d.rightAxes.length) :
      (1-d.B/(nodeAt d (rightSite d j.castSucc)).atY)*timeSquare d (rightSite d j.castSucc) ≤ ρ*t*a j := by
    let i := rightSite d j.castSucc
    obtain ⟨above,weight,vanish⟩ := remote_positions d h j
    have reach := (node_distances End.right d h).1 i (rightSite_lt d _)
    change 0≤d.Z-(nodeAt d i).atY at reach
    have q := div_le_div_of_nonneg_left bp.le (bp.trans above) (sub_nonneg.mp reach)
    have eq : ρ=1-d.B/d.Z := by dsimp [ρ];field_simp [zz.ne']
    have small : 1-d.B/(nodeAt d i).atY≤ρ := by rw [eq];linarith only [q]
    have value : timeSquare d i=t*a j := by dsimp only [timeSquare,shiftedComponent,i,t,a];rw [vanish];ring
    have non : 0≤t*a j := mul_nonneg tp (mul_nonneg weight.le (sq_nonneg _))
    change (1-d.B/(nodeAt d i).atY)*timeSquare d i≤_
    rw [value,mul_assoc]
    exact mul_le_mul_of_nonneg_right small non
  have total := sum_le_sum (s:=univ) (fun j _ => weights j)
  rw [←mul_sum] at total
  have weight := mul_le_mul_of_nonneg_left (show (∑ j : Fin d.rightAxes.length,a j)≤1-P/(1+P*t) by linarith only [far])
    (mul_nonneg rp tp)
  have localValue := first_shifted_value d h left lu
  rw [←lb,←sq] at localValue
  have formula := cost_at_first_value d h
  rw [localValue] at formula
  have id : 1-t+ρ*t*(1-P/(1+P*t))=(1-ρ)*(1-t)+ρ/(1+P*t) := by field_simp;ring
  change shiftedCost d+d.B*(1-1/P^2) ≤ (1-ρ)*(1-t)+ρ/(1+P*t)
  rw [←id]
  change shiftedCost d=1-t+d.B*(1/P^2-1)+_ at formula
  linarith only [total,weight,formula]

/-- The remote ordinary upper-angular norm is strictly below the reciprocal
of the first pivot when the exterior time has magnitude at most one. -/
theorem remote_first_cost_lt_inv (d : GeneralTransfer.Data) (h : Signed d)
    (short : d.L.upper.1^2 ≤ 1) :
    (∑ j : Fin d.rightAxes.length, upperWeight d (rightSite d j.castSucc)*
      (upperCol d (rightSite d j.castSucc) 0 2)^2) < 1/upperWeight d 0 := by
  let P := upperWeight d 0
  let t := d.L.upper.1^2
  have pp : 0 < P := left_upper_pos d h 0
  have tn : 0≤t := sq_nonneg _
  have den : 0 < 1+P*t := add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg pp.le (sq_nonneg _))
  have top : 1+P*t≤1+P := by linarith only [mul_le_mul_of_nonneg_left short pp.le]
  have cap := div_le_div_of_nonneg_left pp.le den top
  have bound := remote_first_cost d h
  have one : 1-P/(1+P)=1/(1+P) := by field_simp;ring
  have inv : 1/(1+P) < 1/P := one_div_lt_one_div_of_lt pp (by linarith only)
  rw [←one] at inv
  dsimp only at bound
  linarith only [bound,cap,inv]

set_option maxHeartbeats 700000 in
/-- A short initial time bounds the entire distant shifted contribution
by its relative extent divided by the first pivot. -/
theorem surplus_left_shifted_cost (d : GeneralTransfer.Data) (h : Signed d) (lat : AdmissibleLattice d)
    (bal : d.Balanced) (left : 0 < d.leftAxes.length) (right : 0 < d.rightAxes.length)
    (short : d.L.upper.1^2≤1) :
    let P := upperWeight d 0
    let t := d.L.upper.1^2
    let ρ := (d.Z-d.B)/d.Z
    shiftedCost d ≤ 1-t-d.A*(1-1/P^2)+ρ/P := by
  let P := upperWeight d 0
  let t := d.L.upper.1^2
  let ρ := (d.Z-d.B)/d.Z
  have lb := (extreme_balances d h bal left right).1
  obtain ⟨lu,ru⟩ := split_lattice_units d lat left right
  have rb := (extreme_balances d h bal left right).2
  have pg := (split_pressure_squares d h left right lu ru lb rb).2.2.1
  have pp : 0 < P := zero_lt_one.trans pg
  have tp : 0≤t := sq_nonneg _
  have den : 0 < 1+P*t := add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg pp.le (sq_nonneg _))
  have top : 1+P*t≤1+P := by linarith only [mul_le_mul_of_nonneg_left short pp.le]
  have dec := div_le_div_of_nonneg_left pp.le den top
  have one : 1-P/(1+P)=1/(1+P) := by field_simp;ring
  have cap : 1-P/(1+P*t) ≤ 1/P := by
    have inv := one_div_le_one_div_of_le pp (show P≤1+P by linarith only)
    rw [←one] at inv
    linarith only [inv,dec]
  have norm : t*(1-P/(1+P*t))≤1/P := (mul_le_mul_of_nonneg_left cap tp).trans
    (by simpa using mul_le_mul_of_nonneg_right short (one_div_nonneg.mpr pp.le))
  have zp := (split_locations d h left right).2.2.2
  rw [(outer_positions d).2] at zp
  have bp := (node_distances End.left d h).2.1
  change 0 < d.B at bp
  have rp : 0≤ρ := div_nonneg (sub_nonneg.mpr zp.le) (bp.trans zp).le
  have add := mul_le_mul_of_nonneg_left norm rp
  have id : (1-ρ)*(1-t)+ρ/(1+P*t)=1-t+ρ*(t*(1-P/(1+P*t))) := by field_simp;ring
  have sharp := sharp_left_shifted_cost d h lat bal left right
  change shiftedCost d+d.B*(1-1/P^2) ≤ (1-ρ)*(1-t)+ρ/(1+P*t) at sharp
  rw [id] at sharp
  have oneP : 1≤P^2 := by nlinarith only [pg,mul_pos pp (sub_pos.mpr pg)]
  have nn : 0≤1-1/P^2 := sub_nonneg.mpr ((div_le_one (sq_pos_of_pos pp)).mpr oneP)
  have dist := mul_le_mul_of_nonneg_right (show d.A≤d.B from le_add_of_nonneg_right h.horizon.le) nn
  change shiftedCost d ≤ 1-t-d.A*(1-1/P^2)+ρ/P
  rw [div_eq_mul_one_div ρ]
  linarith only [sharp,add,dist]

theorem mirror_total_length (d : GeneralTransfer.Data) : (Reversal.mirror d).Z=d.Z := by
  simp only [GeneralTransfer.Data.Z,Chain.lastY_value,GeneralTransfer.Data.finite,List.map_append,List.map_cons,
    List.sum_append,List.sum_cons,Reversal.mirror,List.map_map,Function.comp_def,Reversal.axis,List.map_reverse,List.sum_reverse,zero_add]
  change _+((Reversal.mirror d).h+_)=_+(d.h+_)
  rw [Reversal.mirror_h];ring

theorem mirror_outer_weights (d : GeneralTransfer.Data) (h : Signed d) :
    upperWeight (Reversal.mirror d) 0=lowerWeight d (lastRightSite d) ∧
    lowerWeight (Reversal.mirror d) 0=upperWeight d (lastRightSite d) := by
  let m := Reversal.mirror d
  let z := lastRightSite d
  have h0 : 0 < m.corners.length := by rw [corner_count];omega
  have zt : z < d.corners.length := by dsimp only [z];rw [lastRightSite,corner_count];omega
  obtain ⟨pre,c,post,site,loc,up,lo⟩ := Reversal.corresponding_cut d h _ _ _ (cutAt m 0 h0)
  rw [(outer_positions m).1] at loc
  have top : pre.length < d.corners.length := by rw [site];simp
  have active : nodeAt d pre.length=c := by simp [nodeAt,site]
  have eq : pre.length=z := by
    by_contra ne
    have sep := strictly_ordered d h top zt ne
    rw [active,show (nodeAt d z).atY=d.Z from (outer_positions d).2] at sep
    exact sep (by linarith only [loc])
  have cut1 : beforeAt d z=pre := by rw [←eq];simp [beforeAt,site]
  have cut2 : afterAt d z=post := by rw [←eq];simp [afterAt,site,List.drop_append]
  change upperWeight m 0=lowerWeight d z ∧ lowerWeight m 0=upperWeight d z
  unfold upperWeight lowerWeight
  rw [cut1,cut2,←eq,active,up,lo]
  constructor <;> ring

/-- The mirrored estimate has denominator one plus the terminal residue
times the actual squared terminal time reading. -/
theorem sharp_right_shifted_cost (d : GeneralTransfer.Data) (h : Signed d) (lat : AdmissibleLattice d)
    (bal : d.Balanced) (left : 0 < d.leftAxes.length) (right : 0 < d.rightAxes.length) :
    let q := lowerWeight d (lastRightSite d)
    let t := d.right.lower.1^2
    let ρ := d.A/d.Z
    shiftedCost (Reversal.mirror d)+(d.Z-d.A)*(1-1/q^2) ≤ (1-ρ)*(1-t)+ρ/(1+q*t) := by
  let m := Reversal.mirror d
  have sharp := sharp_left_shifted_cost m (Reversal.signed d h) (Reversal.lattice d lat) (Reversal.balanced d h bal)
    (by simpa [m,Reversal.mirror] using right) (by simpa [m,Reversal.mirror] using left)
  dsimp only at sharp ⊢
  rw [(mirror_outer_weights d h).1,reflected_initial_time,neg_sq,(Reversal.sites d).2,mirror_total_length,
    sub_sub_cancel] at sharp
  exact sharp

#print axioms remote_first_cost_lt_inv
#print axioms surplus_left_shifted_cost
#print axioms sharp_left_shifted_cost
#print axioms sharp_right_shifted_cost
#print axioms mirror_outer_weights
end
end VacuumBlackHoles.GeneralGram.Indexed.SpatialPeriod
