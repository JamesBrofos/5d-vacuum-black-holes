import VacuumBlackHoles.RingHorizonRowTransport
import VacuumBlackHoles.RingHorizonRowMoments
import VacuumBlackHoles.RingExteriorSpinNodes

/-! On an empty left finite chain only the two horizon endpoints carry left
exterior time. The normalized mixed and time moments fix both horizon
quantities, including the sign of the j₂ relation. -/
namespace VacuumBlackHoles.GeneralGram.Indexed.HorizonRow
noncomputable section
open GeneralTransfer SameSide Spin Matrix Finset
open scoped Matrix

theorem head_sites (d : GeneralTransfer.Data) (left : d.leftAxes=[]) :
    d.firstPart.length=0 ∧ d.A=0 ∧ d.B=d.h ∧ d.leftNeighbor=d.L := by
  simp [firstPart_length,GeneralTransfer.Data.B,GeneralTransfer.Data.A,
    GeneralTransfer.Data.leftNeighbor,left,Chain.lastY,Chain.lastRod]

theorem upper_own_vector (d : GeneralTransfer.Data) (h : Signed d) (i : ℕ) (hi : i<d.corners.length) :
    upperCol d i i=nativeColumn (nodeAt d i).left.upper := by
  have frame := (all_valid d h (nodeAt d i) (by rw [nodeAt,List.getD_eq_getElem _ _ hi];exact List.getElem_mem _)).1
  funext j
  simp [upperCol,between,toEarlier,forward,←left_node_part d i hi,frame.2]

theorem first_two_columns (d : GeneralTransfer.Data) (h : Signed d) (left : d.leftAxes=[]) :
    upperCol d 0 0 0=d.L.upper.1 ∧ upperCol d 0 0 2=1 ∧
    d.Hplus*upperCol d 1 0 0= -1 ∧ upperCol d 1 0 2= -d.j2/d.h := by
  obtain ⟨n,a,b,near⟩ := head_sites d left
  have top : 1<d.corners.length := by simpa [n] using horizon_index_lt d
  have init : nodeAt d 0=d.horizonLower := by simpa [n] using node_horizon_lower d
  have up : nodeAt d 1=d.horizonUpper := by simpa [n] using node_horizon_upper d
  have col := upper_own_vector d h 0 (by omega)
  rw [init] at col
  have points := exterior_time_bounds d h (original_poleMoment d h)
  have pivot := (horizon_time_pivots d h points.1 points.2).1
  have time : upperCol d 1 0 0=d.leftPivot := by
    have eq := left_horizon_col d
    change upperCol d (d.firstPart.length+1) 0 0=d.leftPivot at eq
    simpa [n] using eq
  have axes := upper_across d h (k:=0) (i:=1) (by decide) top
  rw [init,GeneralHorizonNative.transition_upper,upper_own_vector d h 1 top,up] at axes
  have ang := congrFun axes 2
  change upperCol d 1 0 2=dotProduct (GeneralHorizonNative.transition d.leftNeighbor _ d.H d.H.lower (d.B-d.A) 2)
    (nativeColumn d.H.upper) at ang
  have frame : d.leftNeighbor.toFrame.Valid := near ▸ left_valid _
  rw [show d.H.lower=(0*d.j1,0*d.j2) by simp [GeneralTransfer.Data.H,SameSide.Data.horizon],
    GeneralHorizonNative.axis_transfer_row d d.leftNeighbor _ 0 _ frame (GeneralHorizonNative.left_time d h),near,a,b,sub_zero] at ang
  refine ⟨?_,?_,by rwa [time],?_⟩
  · simpa [GeneralTransfer.Data.horizonLower,near,nativeColumn] using congrFun col 0
  · exact congrFun col 2
  · simpa [GeneralHorizonNative.neighborRow,GeneralHorizonNative.direction,direction,
      GeneralTransfer.Data.L,leftRod,dotProduct,Fin.sum_univ_three,nativeColumn,
      GeneralTransfer.Data.H,GeneralTransfer.Data.charges,SameSide.Data.horizon,div_eq_mul_inv,mul_comm] using ang

theorem later_time_zero (d : GeneralTransfer.Data) (h : Signed d) {i : ℕ}
    (hi : i<d.corners.length) (gt : d.firstPart.length+1 < i) : upperCol d i 0 0=0 := by
  have olt := ordered d h _ _ hi gt
  rw [node_horizon_upper] at olt
  have mem := (node_parts d h _ _ _ (cutAt d i hi)).1
  have weight := (indexed_time_poles d h i hi).1
  rw [rightPressureWeight,(time_poles_outside d h mem).1 olt,neg_zero] at weight
  have pos := ordinary_weight End.left d h i hi (show i≠d.firstPart.length+1 from gt.ne')
  simpa using (mul_eq_zero.mp weight.symm).resolve_left pos.ne'

def ordinary (d : GeneralTransfer.Data) := (range d.corners.length).filter (fun i=>1 < i)

theorem partition (d : GeneralTransfer.Data) (f : ℕ→ℝ) (top : 1<d.corners.length) :
    (∑i∈range d.corners.length,f i)=f 0+f 1+∑i∈ordinary d,f i := by
  let S := range d.corners.length
  have h0 : 0∈S := mem_range.mpr (by omega)
  have h1 : 1∈S.erase 0 := mem_erase.mpr ⟨by decide,mem_range.mpr top⟩
  have ord : (S.erase 0).erase 1=ordinary d := by
    ext i;simp [ordinary,S];omega
  rw [←add_sum_erase S f h0,←add_sum_erase (S.erase 0) f h1,ord,add_assoc]

theorem first_time_identities (d : GeneralTransfer.Data) (h : Signed d) (left : d.leftAxes=[]) :
    d.Hplus*(1+d.Dplus*d.L.upper.1^2)=1 ∧ d.j2=d.h*d.Dplus*d.L.upper.1 := by
  obtain ⟨n,_,_,_⟩ := head_sites d left
  have top : 1<d.corners.length := by simpa [n] using horizon_index_lt d
  obtain ⟨tt,ta,_⟩ := exterior_moments End.left d h
  change (∑i∈range d.corners.length,upperWeight d i*(upperCol d i 0 0)^2)= -1 at tt
  change (∑i∈range d.corners.length,upperWeight d i*upperCol d i 0 0*upperCol d i 0 2)=0 at ta
  rw [partition d _ top] at tt ta
  have later (i : ℕ) (hi : i∈ordinary d) : upperCol d i 0 0=0 :=
    later_time_zero d h (mem_range.mp (mem_filter.mp hi).1) (by simpa [n] using (mem_filter.mp hi).2)
  have st := sum_eq_zero (s:=ordinary d) (f:=fun i=>upperWeight d i*(upperCol d i 0 0)^2)
    (fun i hi=>by simp [later i hi])
  have sm := sum_eq_zero (s:=ordinary d) (f:=fun i=>upperWeight d i*upperCol d i 0 0*upperCol d i 0 2)
    (fun i hi=>by simp [later i hi])
  have first : upperWeight d 0=d.Dplus := by simpa [n] using (weights_horizon_lower d).1
  have second : upperWeight d 1= -d.Hplus := by simpa [n] using (weights_horizon_upper d).1
  obtain ⟨time,axis,piv,ang⟩ := first_two_columns d h left
  rw [st,add_zero,first,second,time] at tt
  rw [sm,add_zero,first,second,time,axis,mul_one,ang] at ta
  constructor
  · have eq := congrArg (fun x : ℝ=>x^2) piv
    nlinarith only [congrArg (fun x : ℝ=>d.Hplus*x) tt,eq]
  · rw [neg_mul,piv] at ta
    field_simp [h.horizon.ne'] at ta
    linarith

theorem spin_square (d : GeneralTransfer.Data) (h : Signed d) (left : d.leftAxes=[]) :
    let γ := d.j2*d.L.upper.1
    d.j2^2=d.Dplus*d.Hplus*γ*(d.h+γ) := by
  obtain ⟨mass,spin⟩ := first_time_identities d h left
  dsimp only
  rw [spin]
  linear_combination -(d.Dplus*d.h*d.L.upper.1)^2*mass

#print axioms first_time_identities
#print axioms spin_square
end
end VacuumBlackHoles.GeneralGram.Indexed.HorizonRow
