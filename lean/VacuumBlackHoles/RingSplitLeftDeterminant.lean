import VacuumBlackHoles.RingProjectedSpinMass
import VacuumBlackHoles.RingSplitTimeHorizon

/-! Reciprocal strict determinant bound from the leftmost native pole.
The right principal form retains the transverse column of the rightmost axis. -/
namespace VacuumBlackHoles.GeneralGram.Indexed.ProjectedSpin
noncomputable section
open GeneralTransfer RingExterior Finset General

theorem initial_reciprocal (d : GeneralTransfer.Data) (h : Signed d) (l : 0<d.leftAxes.length)
    (unit : ((rodAt d 1).inv 2 1)^2=1) :
    lowerWeight d 0*(lowerCol d 0 d.corners.length 2)^2=1/lowerWeight d 0:=by
  have p : 0<lowerWeight d 0:=left_lower_pos d h (⟨0,l⟩ : Fin d.leftAxes.length)
  rw [eq_div_iff p.ne',←unit,←initial_mixed_weight d h l];ring

theorem left_terminal_strict (d : GeneralTransfer.Data) (h : Signed d) (lat : AdmissibleLattice d)
    (bal : d.Balanced) (l : 0<d.leftAxes.length) (r : 0<d.rightAxes.length) :
    d.Dplus*d.Hplus+1/lowerWeight d 0<1:=by
  obtain ⟨lu,ru⟩:=split_lattice_units d lat l r
  have non : (rodSources d).rightOther≠0:=by
    let j : Fin (d.rightAxes.length+1):=⟨1,by omega⟩
    have n : rightSite d j+1=lastRightSite d:=by simp [rightSite,j,lastRightSite]
    intro z
    have hit:=congrFun z j.succ
    change (rodAt d (rightSite d j+1)).inv 2 2=0 at hit
    rw [n] at hit;rw [hit] at ru;norm_num at ru
  obtain ⟨lb,rb⟩:=exterior_time_bounds d h (original_poleMoment d h)
  obtain ⟨_,pr⟩:=horizon_time_pivots d h lb rb
  have nr : Native (rightSide d):=by
    apply native_right d h
    rw [right_horizon_col]
    change (d.Hminus*d.rightPivot)^2=1;rw [pr,one_pow]
  have tail (i : Fin d.leftAxes.length) : (rodSources d).leftAcross i 0=0:=by
    have ez:=earlier_time_zero d h (i:=i.val) (by rw [firstPart_length];exact i.isLt)
    simpa only [Fin.val_castSucc,leftSite,rodSources,localRow,Fin.cases_zero,rightPos,←corner_count] using ez
  have side:=(side_far_bound (rightSide d) nr (rodSources d).rightOther (leftSide d).fartherWeight
    (rodSources d).leftAcross (fun i=>(left_lower_pos d h i).le) tail
    ((rodSources d).right_moment (original_poleMoment d h))).2 non
  have sr : sideRatio (rightSide d)=d.Rminus*d.Hminus*rightRatios d:=by
    change (lowerWeight d (rightSite d (Fin.last _))*d.Hminus)*rightRatios d=_
    rw [rightSite_last,(weights_horizon_upper d).2]
  have ratios: rightRatios d=1:=sideRatio_of_balance _ (ordinary_balance d h bal).2
  rw [sr,ratios,mul_one,←balanced_horizon_products d h bal] at side
  let f:=fun i : Fin d.leftAxes.length=>(leftSide d).fartherWeight i*((rodSources d).leftAcross i
    (axisSlot d.rightAxes.length))^2
  let zero : Fin d.leftAxes.length:=⟨0,l⟩
  have bnd:=single_le_sum (f:=f) (fun i (_ : i∈Finset.univ)=>mul_nonneg (left_lower_pos d h i).le (sq_nonneg _))
    (mem_univ zero)
  have edge : f zero=1/lowerWeight d 0:=by
    have pos : rightPos d (axisSlot d.rightAxes.length)=d.corners.length:=by
      change rightSite d 0+1=d.corners.length;simp [rightSite,corner_count]
    change lowerWeight d 0*(lowerCol d 0 (rightPos d (axisSlot d.rightAxes.length)) 2)^2=_
    rw [pos,initial_reciprocal d h l lu]
  exact lt_of_le_of_lt (add_le_add_right (edge ▸ bnd) _) side

#print axioms left_terminal_strict
end
end VacuumBlackHoles.GeneralGram.Indexed.ProjectedSpin
