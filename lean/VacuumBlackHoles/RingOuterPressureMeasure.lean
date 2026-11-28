import VacuumBlackHoles.RingEndpointTimeRows
import VacuumBlackHoles.GeneralCornerPressureProduct

/-! The pressure and the retained opposite time weight at the first
and last ordinary nodes of an arbitrary split native diagram. -/
namespace VacuumBlackHoles.GeneralGram.Indexed
noncomputable section
open Matrix SameSide GeneralTransfer Finset PublishedGeometry
open scoped Matrix

def firstDistance (d : GeneralTransfer.Data) := d.A-(nodeAt d 0).atY
def lastDistance (d : GeneralTransfer.Data) := (nodeAt d (lastRightSite d)).atY-d.B

private theorem real_unit (i : ℤ) (hi : i.natAbs=1) : (i:ℝ)^2=1 := by
  rcases Int.natAbs_eq_natAbs_iff.mp (show i.natAbs=(1:ℤ).natAbs from hi) with he|he <;> norm_num [he]

theorem left_lattice_unit (d : GeneralTransfer.Data) (lat : AdmissibleLattice d)
    (l : 0<d.leftAxes.length) : ((rodAt d 1).inv 2 1)^2=1 := by
  obtain ⟨ls,_,left,_,sl,_⟩ := lat
  obtain ⟨v,rest,row⟩ := List.exists_cons_of_ne_nil (show d.leftAxes≠[] by intro e;simp [e] at l)
  rw [row,List.map_cons] at left
  cases ls with
  | nil => simp at left
  | cons w chain =>
    have dir := congrFun (List.cons.inj left).1 0
    have unit := (List.isChain_cons_cons.mp sl).1
    change (0*w.second-1*w.first).natAbs=1 at unit
    have rod : rodAt d 1=v := by simp [rodAt,rods,GeneralTransfer.Data.finite,row]
    rw [rod,show v.inv 2 1=(w.first:ℝ) from dir]
    exact real_unit _ (by simpa using unit)

theorem right_lattice_unit (d : GeneralTransfer.Data) (lat : AdmissibleLattice d)
    (r : 0<d.rightAxes.length) : ((rodAt d (lastRightSite d)).inv 2 2)^2=1 := by
  obtain ⟨_,rs,_,right,_,sr⟩ := lat
  obtain ⟨rest,v,row⟩ := (List.eq_nil_or_concat' d.rightAxes).resolve_left
    (show d.rightAxes≠[] by intro e; simp [e] at r)
  rw [row,List.map_append] at right
  obtain ⟨chain,w,rsEq⟩ := (List.eq_nil_or_concat' rs).resolve_left (by intro e; simp [e] at right)
  rw [rsEq,List.map_append] at right
  have last := List.append_inj_right' right (by simp)
  have vec : direction v=w.vector := by simpa using last
  rw [rsEq,List.append_assoc] at sr
  have unit := (List.isChain_append_cons_cons.mp sr).2.1
  change (w.first*0-w.second*1).natAbs=1 at unit
  have rod : rodAt d (lastRightSite d)=v := by
    unfold lastRightSite rodAt rods
    simp only [row,List.length_append,List.length_cons,List.length_nil,Nat.zero_add,
      List.getD_cons_succ,GeneralTransfer.Data.finite,List.append_assoc]
    rw [List.getD_append_right _ _ _ _ (by omega),Nat.add_sub_cancel_left]
    change ((rest++[v])++[d.right]).getD rest.length d.L=v
    simp
  rw [rod,show v.inv 2 2=(w.second:ℝ) from congrFun vec 1]
  exact real_unit _ (by simpa using unit)

theorem split_lattice_units (d : GeneralTransfer.Data) (lat : AdmissibleLattice d)
    (l : 0<d.leftAxes.length) (r : 0<d.rightAxes.length) :
    ((rodAt d 1).inv 2 1)^2=1 ∧ ((rodAt d (lastRightSite d)).inv 2 2)^2=1 :=
  ⟨left_lattice_unit d lat l,right_lattice_unit d lat r⟩

theorem left_outer_product (d : GeneralTransfer.Data) (h : Signed d) (l : 0<d.leftAxes.length)
    (smoothL : ((rodAt d 1).inv 2 1)^2=1) :
    upperWeight d 0*lowerWeight d 0=leftPressure d (firstDistance d) := by
  have h0 : 0<d.corners.length := by rw [corner_count]; omega
  obtain ⟨c,cs,e⟩ := List.exists_cons_of_ne_nil (show d.firstPart≠[] by
    intro empty; have v := firstPart_length d; rw [empty] at v; simp at v;omega)
  have form : d.corners=c::(cs++d.horizonLower::d.afterH) := by rw [corners_horizon,e]; rfl
  have node : nodeAt d 0=c := by simp [nodeAt,form]
  have cr : (axisCross c.left.toFrame c.right.toFrame)^2=1 := by
    rw [←node,left_node_part d 0 h0,right_node_part d 0 h0,rodAt_left]
    simpa [axisCross,GeneralTransfer.Data.L,leftRod] using smoothL
  have product := (left_corner_pressure d h [] c cs (by simpa using e)).2.1
  rw [cr,one_mul] at product
  simpa [upperWeight,lowerWeight,beforeAt,afterAt,node,form,firstDistance] using product

theorem right_outer_product (d : GeneralTransfer.Data) (h : Signed d) (r : 0<d.rightAxes.length)
    (smoothR : ((rodAt d (lastRightSite d)).inv 2 2)^2=1) :
    upperWeight d (lastRightSite d)*lowerWeight d (lastRightSite d)=rightPressure d (lastDistance d) := by
  have hz : lastRightSite d<d.corners.length := by rw [lastRightSite,corner_count]; omega
  have rightLen : d.lastPart.length=d.rightAxes.length := by
    have eq := congrArg List.length (afterH_start d)
    simpa [GeneralTransfer.Data.afterH,length_junctions] using eq.symm
  obtain ⟨pre,c,e⟩ := (List.eq_nil_or_concat' d.lastPart).resolve_left
    (by intro empty; simp [empty] at rightLen;omega)
  let front := d.toUpper++d.horizonUpper::pre
  have form : d.corners=front++[c] := by
    simp [front,GeneralTransfer.Data.toUpper,corners_horizon d,afterH_start d,e,List.append_assoc]
  have size : front.length=lastRightSite d := by
    have eq := congrArg List.length form
    rw [corner_count,List.length_append,List.length_singleton] at eq
    unfold lastRightSite;omega
  have node : nodeAt d (lastRightSite d)=c := by rw [nodeAt,form,←size];simp
  have cr : (axisCross c.left.toFrame c.right.toFrame)^2=1 := by
    rw [←node,left_node_part d _ hz,right_node_part d _ hz]
    have ext : rodAt d (lastRightSite d+1)=d.right := rodAt_right d
    rw [ext]
    simpa [axisCross,GeneralTransfer.Data.right] using smoothR
  have product := (right_corner_pressure d h pre c [] e).2.1
  rw [cr,one_mul] at product
  have pref : beforeAt d (lastRightSite d)=front := by simp [beforeAt,form,←size]
  have post : afterAt d (lastRightSite d)=[] := by simp [afterAt,form,←size]
  simpa only [upperWeight,lowerWeight,node,pref,post,lastDistance,front] using product

theorem outer_pressure_products (d : GeneralTransfer.Data) (h : Signed d)
    (l : 0<d.leftAxes.length) (r : 0<d.rightAxes.length)
    (smoothL : ((rodAt d 1).inv 2 1)^2=1) (smoothR : ((rodAt d (lastRightSite d)).inv 2 2)^2=1) :
    upperWeight d 0*lowerWeight d 0=leftPressure d (firstDistance d) ∧
    upperWeight d (lastRightSite d)*lowerWeight d (lastRightSite d)=rightPressure d (lastDistance d) :=
  ⟨left_outer_product d h l smoothL,right_outer_product d h r smoothR⟩

private theorem pressure_keep (S : Finset ℝ) (w δ : ℝ→ℝ) (s z : ℝ) (hs : 0<s) (hz : z∈S)
    (hw : ∀x∈S,0≤w x) (hd : ∀x∈S,0≤δ x) :
    1+w z*δ z/(s+δ z)≤s*(pressureSum S w δ s-1) := by
  have bound := Finset.single_le_sum (f:=fun x => w x*δ x/(s*(s+δ x)))
    (fun x hx => div_nonneg (mul_nonneg (hw x hx) (hd x hx)) (by nlinarith [mul_nonneg hs.le (hd x hx),sq_nonneg s])) hz
  have gain := mul_le_mul_of_nonneg_left bound hs.le
  have conv : s*(w z*δ z/(s*(s+δ z)))=w z*δ z/(s+δ z) := by
    field_simp [hs.ne']
  rw [conv] at gain
  unfold pressureSum
  have unit : s*(1/s)=1 := by field_simp
  nlinarith [gain,unit]

theorem retained_endpoint_pressures (d : GeneralTransfer.Data) (h : Signed d)
    (l : 0<d.leftAxes.length) (r : 0<d.rightAxes.length) :
    let x := (nodeAt d 0).atY
    let z := (nodeAt d (lastRightSite d)).atY
    1+leftPressureWeight d z*(d.h+lastDistance d)/(firstDistance d+d.h+lastDistance d)
      ≤firstDistance d*(leftPressure d (firstDistance d)-1) ∧
    1+rightPressureWeight d x*(d.h+firstDistance d)/(firstDistance d+d.h+lastDistance d)
      ≤lastDistance d*(rightPressure d (lastDistance d)-1) := by
  obtain ⟨mx,mz,lt,gt⟩ := split_locations d h l r
  have gap : d.A<d.B := lt_add_of_pos_right _ h.horizon
  have hl : (nodeAt d 0).atY∈leftTimeNodes d := mem_filter.mpr ⟨mx,lt.trans gap⟩
  have hr : (nodeAt d (lastRightSite d)).atY∈rightTimeNodes d := mem_filter.mpr ⟨mz,gap.trans gt⟩
  have L := pressure_keep _ _ (·-d.A) (firstDistance d) _ (sub_pos.mpr lt) hr
    (pressure_weights_nonneg d h).2 (weight_distances d).2
  have R := pressure_keep _ _ (d.B-·) (lastDistance d) _ (sub_pos.mpr gt) hl
    (pressure_weights_nonneg d h).1 (weight_distances d).1
  have farL : d.B-(nodeAt d 0).atY=d.h+firstDistance d := by unfold firstDistance GeneralTransfer.Data.B;ring
  have farR : (nodeAt d (lastRightSite d)).atY-d.A=d.h+lastDistance d := by
    unfold lastDistance GeneralTransfer.Data.B;ring
  change 1+_*(d.B-_)/(lastDistance d+(d.B-_))≤_ at R
  change 1+_*(_-d.A)/(firstDistance d+(_-d.A))≤_ at L
  rw [farL] at R
  rw [farR] at L
  exact ⟨by simpa only [leftPressure,add_assoc] using L,
    by simpa only [rightPressure,add_assoc,add_left_comm,add_comm] using R⟩

#print axioms outer_pressure_products
#print axioms retained_endpoint_pressures
end
end VacuumBlackHoles.GeneralGram.Indexed
