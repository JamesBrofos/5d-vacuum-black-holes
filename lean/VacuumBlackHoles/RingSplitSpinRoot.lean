import VacuumBlackHoles.RingSplitSpinWeightedSums

/-! The smaller-root estimates for the horizon projection in terms of the
retained exterior time mass after the first ordinary node. -/
namespace VacuumBlackHoles.GeneralGram.Indexed.ProjectedSpin
noncomputable section
open Matrix SameSide GeneralTransfer HorizonRow Spin Finset
open scoped Matrix

theorem normalized_inner (d : GeneralTransfer.Data) (h : Signed d) :
    1+initialMass d+∑i∈beforeUpper d,timeWeight d i=1/d.Hplus:=by
  have moment:=(exterior_moments End.left d h).1
  change (∑i∈range d.corners.length,timeWeight d i)= -1 at moment
  rw [split_sum d] at moment
  have tail : (∑j : Fin d.rightAxes.length,timeWeight d (rightSite d j.castSucc))=0:=
    sum_eq_zero fun j _=>by simp [timeWeight,(remote_positions d h j).2.2]
  have u : upperCol d (d.firstPart.length+1) 0 0=d.leftPivot:=left_horizon_col d
  obtain ⟨lb,rb⟩:=exterior_time_bounds d h (original_poleMoment d h)
  have eq:=(horizon_time_pivots d h lb rb).1
  have node : timeWeight d (d.firstPart.length+1)= -(1/d.Hplus):=by
    rw [timeWeight,(weights_horizon_upper d).1,u]
    field_simp [h.upperH.ne']
    nlinarith only [congrArg (fun v : ℝ=>v^2) eq]
  have zero : timeWeight d 0=initialMass d:=by rw [timeWeight,(initial_shift d h).1];rfl
  rw [tail,node,zero] at moment;linarith only [moment]

theorem distance_bounds (d : GeneralTransfer.Data) (h : Signed d) (left : 0<d.leftAxes.length) :
    d.h*rightPressureWeight d d.A≤ innerMass d ∧ d.h/d.Hplus≤d.h*(1+initialMass d)+innerMass d:=by
  let n:=d.firstPart.length
  have hi : n∈beforeUpper d:=mem_erase.mpr ⟨(show 0<n by simpa [n,firstPart_length] using left).ne',
    mem_range.mpr (Nat.lt_succ_self _)⟩
  have non (i : ℕ) (hi : i∈beforeUpper d) : 0≤timeWeight d i:=
    mul_nonneg (near_positions d h hi).2.2.le (sq_nonneg _)
  have reach (i : ℕ) (hi : i∈beforeUpper d) : d.h≤distance d i:=by
    have p:=(near_positions d h hi).2.1
    unfold distance GeneralTransfer.Data.B;linarith only [p]
  have bound:=single_le_sum (f:=fun i=>distance d i*timeWeight d i)
    (fun i hi=>mul_nonneg (h.horizon.le.trans (reach i hi)) (non i hi)) hi
  have time:=(indexed_time_poles d h n (Nat.lt_of_succ_lt (horizon_index_lt d))).1
  change rightPressureWeight d (nodeAt d d.firstPart.length).atY=timeWeight d n at time
  rw [node_horizon_lower] at time
  change rightPressureWeight d d.A=timeWeight d n at time
  have dist : distance d n=d.h:=by simp [distance,n,node_horizon_lower,GeneralTransfer.Data.horizonLower,GeneralTransfer.Data.B]
  have start : d.h/d.Hplus=d.h*(1+initialMass d)+d.h*∑i∈beforeUpper d,timeWeight d i:=by
    rw [←mul_add,normalized_inner d h];ring
  rw [start]
  refine ⟨by simpa [dist,time,innerMass] using bound,add_le_add_right ?_ _⟩
  rw [mul_sum]
  exact sum_le_sum fun i hi=>mul_le_mul_of_nonneg_right (reach i hi) (non i hi)

def normalizedSpin (d : GeneralTransfer.Data) :=
  |momentum d d.leftNeighbor|/Real.sqrt (d.Dplus*d.Hplus)

theorem normalized_spin_bounds (d : GeneralTransfer.Data) (h : Signed d) (lat : AdmissibleLattice d)
    (bal : d.Balanced) (ring : d.index=0) (left : 0<d.leftAxes.length) :
    let N:=normalizedSpin d
    0≤N ∧ N^2*(d.Dplus*d.Hplus)=(momentum d d.leftNeighbor)^2 ∧ 2*N≤1 ∧
      N≤ innerMass d+d.h*(1+initialMass d)/2:=by
  let T:=d.Dplus*d.Hplus
  let J:=momentum d d.leftNeighbor
  let N:=normalizedSpin d
  let x:=d.h*rightPressureWeight d d.A
  let p:=d.h/d.Hplus
  have Tp : 0<T:=mul_pos (adjacent_positive d h).1 h.upperH
  have Np : 0≤N:=div_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)
  have sq : N^2=J^2/T:=by
    simp only [N,normalizedSpin,div_pow,sq_abs,Real.sq_sqrt Tp.le,J,T]
  have radical : N^2*T=J^2:=(eq_div_iff Tp.ne').mp sq
  have ⟨em,lim,mass⟩:=projected_spin_budget d h lat bal ring
  have gap : 0≤1-ordinaryMass d:=h.horizon.le.trans lim
  have maxsq : (1-ordinaryMass d)^2≤1:=by
    have le : 1-ordinaryMass d≤1:=by linarith only [em]
    simpa using pow_le_pow_left₀ gap le 2
  change d.h^2+4*J^2/T≤_ at mass
  rw [mul_div_assoc,←sq] at mass
  have half : 2*N≤1:=by nlinarith only [mass,maxsq,sq_nonneg d.h,sq_nonneg (N-1/2)]
  obtain ⟨_,_,l,_⟩:=side_masses d h
  have ph : p>0:=div_pos h.horizon h.upperH
  have fund:=(native_root_identities d h).1
  change x*(d.h*rightPressureWeight d d.A+d.h*leftBase d)=J^2/T at fund
  rw [←mul_add,add_comm (rightPressureWeight d d.A),l,←sq] at fund
  change x*p=N^2 at fund
  have xp : 0≤x:=by
    have eq:=(indexed_time_poles d h d.firstPart.length (Nat.lt_of_succ_lt (horizon_index_lt d))).1
    rw [node_horizon_lower,(weights_horizon_lower d).1] at eq
    change rightPressureWeight d d.A=_ at eq
    exact mul_nonneg h.horizon.le (eq ▸ mul_nonneg (adjacent_positive d h).1.le (sq_nonneg _))
  have ag : 2*N≤x+p:=(sq_le_sq₀ (by positivity) (by positivity)).mp (by nlinarith only [fund,sq_nonneg (x-p)])
  obtain ⟨xb,pb⟩:=distance_bounds d h left
  change x≤_ at xb;change p≤_ at pb
  exact ⟨Np,radical,half,by linarith only [ag,xb,pb]⟩

#print axioms normalized_spin_bounds
end
end VacuumBlackHoles.GeneralGram.Indexed.ProjectedSpin
