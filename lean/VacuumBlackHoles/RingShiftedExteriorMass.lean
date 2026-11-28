import VacuumBlackHoles.RingRightShiftedInterpolation
import VacuumBlackHoles.RingExteriorSpinGram

/-! The total shifted exterior norm and its mixed pairing with every native
spatial row. The two horizon poles are removable on the right-only ring chart. -/
namespace VacuumBlackHoles.GeneralTransfer.ExteriorDual
noncomputable section
open Matrix SameSide GeneralGram GeneralGram.Indexed HorizonRow Spin Filter Finset
open scoped Matrix Topology

def shiftedColumn (d : GeneralTransfer.Data) (i : ℕ) :=
  lowerCol d i d.corners.length 2+d.w1*lowerCol d i d.corners.length 0

theorem shifted_total (d : GeneralTransfer.Data) (h : Signed d) :
    (∑i∈range d.corners.length,shiftedWeight d i)=1-d.w1^2 := by
  have ⟨tt,tr,rr⟩:=exterior_moments .right d h
  simp only [End.col,End.weight] at tt tr rr
  calc
    _=(∑i∈range d.corners.length,lowerWeight d i*(lowerCol d i d.corners.length 2)^2)+
        (2*d.w1)*(∑i∈range d.corners.length,lowerWeight d i*lowerCol d i d.corners.length 0*lowerCol d i d.corners.length 2)+
        d.w1^2*(∑i∈range d.corners.length,lowerWeight d i*(lowerCol d i d.corners.length 0)^2) := by
      simp only [mul_sum,←sum_add_distrib]
      exact sum_congr rfl fun i _=>by unfold shiftedWeight;ring
    _=_ := by rw [tt,tr,rr];ring

theorem horizon_columns_zero (d : GeneralTransfer.Data) (h : Signed d) (left : d.leftAxes=[])
    (a : R) (rest : List R) (order : d.rightAxes=a::rest) (dir : a.inv 2=![0,0,1]) (spin : d.j2≠0) :
    shiftedColumn d 0=0 ∧ shiftedColumn d 1=0 := by
  obtain ⟨n,ab,bb,_⟩:=head_sites d left
  have top : 1<d.corners.length := by simpa [n] using horizon_index_lt d
  have n0 : (nodeAt d 0).atY=0 := (by simpa [n,GeneralTransfer.Data.horizonLower] using congrArg Corner.atY (node_horizon_lower d) : (nodeAt d 0).atY=d.A) |>.trans ab
  have nh : (nodeAt d 1).atY=d.h := (by simpa [n,GeneralTransfer.Data.horizonUpper] using congrArg Corner.atY (node_horizon_upper d) : (nodeAt d 1).atY=d.B) |>.trans bb
  obtain ⟨l0,lh⟩:=shifted_limits d h left a rest order dir spin
  have removable (i : ℕ) (hi : i<d.corners.length) (x v : ℝ) (eq : (nodeAt d i).atY=x)
      (lim : Tendsto (shiftedRight d) (𝓝[≠] x) (𝓝 v)) (wt : lowerWeight d i≠0) : shiftedColumn d i=0 := by
    have orig:=shifted_pole_limit d h hi
    dsimp only at orig
    rw [eq] at orig
    have z : Tendsto (fun y=>y-x) (𝓝[≠] x) (𝓝 0) := by
      simpa using (continuous_id.continuousWithinAt.tendsto (s:={x}ᶜ) (x:=x)).sub (tendsto_const_nhds (x:=x))
    have zero : shiftedWeight d i=0 := by simpa using tendsto_nhds_unique orig (z.mul lim)
    change lowerWeight d i*(shiftedColumn d i)^2=0 at zero
    have sq:=(mul_eq_zero.mp zero).resolve_left wt
    simpa using sq
  have w0 : lowerWeight d 0= -d.Hminus := by simpa [n] using (weights_horizon_lower d).2
  have wh : lowerWeight d 1=d.Rminus := by simpa [n] using (weights_horizon_upper d).2
  exact ⟨removable 0 (by omega) _ _ n0 l0 (w0 ▸ neg_ne_zero.mpr h.lowerH.ne'),
    removable 1 top _ _ nh lh (wh ▸ (adjacent_positive d h).2.ne')⟩

theorem spatial_mixed_sum (d : GeneralTransfer.Data) (h : Signed d) {s : RawSlot d} (axial : Spatial d s) :
    (∑i∈range d.corners.length,lowerWeight d i*(lowerCol d i (position d s) 2)*shiftedColumn d i)=
      (rodAt d (position d s)).inv 2 1 := by
  let a:=End.right.angularSlot d
  let t:=rightTime d
  have ⟨pt,pa,rt,ra,_,_,_⟩:=exterior_slot_data .right d
  change position d t=d.corners.length at pt
  change position d a=d.corners.length at pa
  have m (b : RawSlot d) : (∑i∈range d.corners.length, rawPole d i s b)=(rodSources d).infinity s b := by
    simpa only [Matrix.sum_apply] using congrArg (fun A:Matrix (RawSlot d) (RawSlot d) ℝ=>A s b)
      ((raw_node_sum d).trans (original_poleMoment d h))
  have aspatial : Spatial d a:=Spatial.right 0
  have ac:=spatial_coords d aspatial
  rw [pa,rodAt_end] at ac
  have sc:=spatial_coords d axial
  have tc:=rightTime_coords d
  have ms:=(m a).trans (infinity_entry d s a)
  have ts:=(m t).trans (infinity_entry d s t)
  simp [sc.1,sc.2.1,sc.2.2.1,sc.2.2.2,ac.1,ac.2.1,ac.2.2.1,ac.2.2.2,GeneralTransfer.Data.right] at ms
  change (∑i∈range d.corners.length,rawPole d i s a)=(rodAt d (position d s)).inv 2 1 at ms
  change mCoord d t=0 ∧ nCoord d t=0 ∧ leftTimeCoord d t=0 ∧ rightTimeCoord d t=1 at tc
  simp only [tc.1,tc.2.1,tc.2.2.1,tc.2.2.2,sc.2.2.2,mul_zero,zero_mul,sub_zero,add_zero] at ts
  calc
    _=(∑i∈range d.corners.length,rawPole d i s a)+d.w1*(∑i∈range d.corners.length,rawPole d i s t) := by
      rw [mul_sum,←sum_add_distrib]
      apply sum_congr rfl
      intro i hi
      have top:=mem_range.mp hi
      change nativeRow d a=2 at ra
      change nativeRow d t=0 at rt
      simp only [rawPole,Matrix.sub_apply,square_entry,allLower,allUpper,pa,pt,ra,rt,spatial_row d axial,
        upper_outside d i d.corners.length 2 top,upper_outside d i d.corners.length 0 top,mul_zero,sub_zero,shiftedColumn]
      ring
    _=_ := by rw [ms,ts];ring

#print axioms shifted_total
#print axioms horizon_columns_zero
#print axioms spatial_mixed_sum
end
end VacuumBlackHoles.GeneralTransfer.ExteriorDual
