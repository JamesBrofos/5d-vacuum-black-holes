import VacuumBlackHoles.RingWeightedTerminalSources

/-! The pole-level weighted Cauchy inequality for the entire one-sided
chain. Each factor is evaluated in the original signed matrix data. -/
namespace VacuumBlackHoles.GeneralTransfer.TerminalAngular
noncomputable section
open Matrix SameSide SameSide.Chain GeneralGram GeneralGram.Indexed HorizonRow ExteriorDual Spin Finset

def shiftedFactor (d : GeneralTransfer.Data) (s : LastSites d) (i : ℕ) :=
  (s.Y-(nodeAt d i).atY)/(nodeAt d i).atY*shiftedWeight d i

def angularFactor (d : GeneralTransfer.Data) (s : LastSites d) (i : ℕ) :=
  (nodeAt d i).atY/(s.Y-(nodeAt d i).atY)*lowerWeight d i*(tailReading d s i)^2

theorem interior_positions (d : GeneralTransfer.Data) (h : Signed d) (s : LastSites d) (left : d.leftAxes=[])
    {i : ℕ} (mem : i∈interiorOrdinary s) :
    0<(nodeAt d i).atY ∧ (nodeAt d i).atY<s.Y ∧ 0<lowerWeight d i := by
  have n:=(head_sites d left).1
  have ab:=(head_sites d left).2.1
  have a0 : (nodeAt d 0).atY=0 := by rw [show nodeAt d 0=d.horizonLower by simpa [n] using node_horizon_lower d];exact ab
  have ir:=mem_range.mp (mem_filter.mp mem).1
  have after:= (mem_filter.mp mem).2
  have top : s.i<d.corners.length:=by rw [s.count];omega
  refine ⟨a0 ▸ ordered d h 0 i (ir.trans top) (by omega),?_,?_⟩
  · simpa [s.dNode] using ordered d h i s.i top ir
  · apply ordinary_weight End.right d h i (ir.trans top)
    change i≠d.firstPart.length;rw [n];omega

theorem angular_factor_bound (d : GeneralTransfer.Data) (h : Signed d) (s : LastSites d) (left : d.leftAxes=[])
    (many : 2≤d.rightAxes.length) (dn : NormalAxis s.D) (en : NormalAxis s.E)
    (ez : s.E.inv 2 1=0) (tu : (s.E.inv 2 2)^2=1) (nz : s.D.inv 2 1≠0)
    (bal : upperWeight d (s.i+1)=lowerWeight d (s.i+1)) :
    let e:=s.E.length
    let c:=TimeJump.column s.E 1
    let q:=lowerWeight d (s.i+1)
    (∑i∈interiorOrdinary s,angularFactor d s i)≤((s.Y+e)*q-e)*(e^2-c^2)/e := by
  have eq:=weighted_angular_identity d h s many dn en ez tu nz bal
  change (∑j∈range s.i,angularFactor d s j)=_ at eq
  rw [decompose_prefix d s many] at eq
  obtain ⟨n,ab,bb,_⟩:=head_sites d left
  have a0 : (nodeAt d 0).atY=0 := by rw [show nodeAt d 0=d.horizonLower by simpa [n] using node_horizon_lower d];exact ab
  have bh : (nodeAt d 1).atY=d.h := by rw [show nodeAt d 1=d.horizonUpper by simpa [n] using node_horizon_upper d];exact bb
  have order:=s.count.symm.trans (corner_count d)
  have dy : d.h<s.Y := by simpa [bh,s.dNode] using ordered d h 1 s.i (by rw [s.count];omega) (by omega)
  have wt : lowerWeight d 1=d.Rminus := by simpa [n] using (weights_horizon_upper d).2
  have low : angularFactor d s 0=0 := by simp [angularFactor,a0]
  have high : 0≤angularFactor d s 1 := by
    unfold angularFactor;rw [bh,wt]
    exact mul_nonneg (mul_nonneg (div_nonneg h.horizon.le (sub_pos.mpr dy).le) (adjacent_positive d h).2.le) (sq_nonneg _)
  rw [low,zero_add] at eq
  linarith only [eq,high]

theorem shifted_factor_identity (d : GeneralTransfer.Data) (h : Signed d) (s : LastSites d) (left : d.leftAxes=[])
    (a : R) (rest : List R) (order : d.rightAxes=a::rest) (dir : a.inv 2=![0,0,1])
    (spin : d.j2≠0) (many : 2≤d.rightAxes.length) (en : NormalAxis s.E) :
    (∑i∈interiorOrdinary s,shiftedFactor d s i)=
      s.Y*(d.w1^2+d.Dplus*d.Hminus)-(1-d.w1^2)+
      s.E.length*(lastMass d s)^2/((s.Y+s.E.length)*lowerWeight d (s.i+1)) := by
  obtain ⟨n,ab,_,_⟩:=head_sites d left
  have ⟨c0,c1⟩:=horizon_columns_zero d h left a rest order dir spin
  have zero (i : ℕ) (col : shiftedColumn d i=0) : shiftedWeight d i=0 := by
    change lowerWeight d i*(shiftedColumn d i)^2=0;simp [col]
  have full:=shifted_total d h
  rw [partition d _ (by rw [s.count];omega),zero 0 c0,zero 1 c1,zero_add,zero_add] at full
  have val:=(endpoint_interpolation d h left a rest order dir spin).1
  simp only [interpolant,sub_zero] at val
  have a0 : (nodeAt d 0).atY=0 := by rw [show nodeAt d 0=d.horizonLower by simpa [n] using node_horizon_lower d];exact ab
  have total : (∑i∈ordinary d,shiftedFactor d s i)=s.Y*(d.w1^2+d.Dplus*d.Hminus)-(1-d.w1^2) := by
    rw [←val,←full,mul_sum,←sum_sub_distrib]
    apply sum_congr rfl
    intro i hi
    have ip : 1 < i := (mem_filter.mp hi).2
    have xp : 0<(nodeAt d i).atY := a0 ▸ ordered d h 0 i (mem_range.mp (mem_filter.mp hi).1) (by omega)
    unfold shiftedFactor;field_simp [xp.ne']
  rw [decompose_ordinary d s many] at total
  have O:=s.count.symm.trans (corner_count d)
  have Yp : 0<s.Y := by simpa [a0,s.dNode] using ordered d h 0 s.i (by rw [s.count];omega) (by omega)
  have zp:=add_pos Yp en.positive
  have wt : 0<lowerWeight d (s.i+1) := ordinary_weight End.right d h _ (by rw [s.count];omega)
    (by change s.i+1≠d.firstPart.length;rw [n];omega)
  have termY : shiftedFactor d s s.i=0 := by simp [shiftedFactor,s.dNode]
  have termZ : shiftedFactor d s (s.i+1)= -(s.E.length*(lastMass d s)^2/((s.Y+s.E.length)*lowerWeight d (s.i+1))) := by
    rw [shiftedFactor,s.eNode,terminal_square_mass d h s wt]
    dsimp only
    field_simp [zp.ne',wt.ne'];ring
  rw [termY,termZ,add_zero] at total
  linarith only [total]

theorem weighted_terminal_cauchy (d : GeneralTransfer.Data) (h : Signed d) (s : LastSites d) (left : d.leftAxes=[])
    (a : R) (rest : List R) (order : d.rightAxes=a::rest) (dir : a.inv 2=![0,0,1]) (spin : d.j2≠0)
    (many : 2≤d.rightAxes.length) (dn : NormalAxis s.D) (en : NormalAxis s.E)
    (ez : s.E.inv 2 1=0) (tu : (s.E.inv 2 2)^2=1) (nz : s.D.inv 2 1≠0)
    (bal : upperWeight d (s.i+1)=lowerWeight d (s.i+1)) :
    let e:=s.E.length
    let Z:=s.Y+e
    let c:=TimeJump.column s.E 1
    let q:=lowerWeight d (s.i+1)
    let m:=lastMass d s
    (e*(1-m))^2≤(s.Y*(d.w1^2+d.Dplus*d.Hminus)-(1-d.w1^2)+e*m^2/(Z*q))*((Z*q-e)*(e^2-c^2)/e) := by
  have non (i : ℕ) (hi : i∈interiorOrdinary s) : 0≤shiftedFactor d s i ∧ 0≤angularFactor d s i := by
    have ⟨xp,xy,wt⟩:=interior_positions d h s left hi
    exact ⟨mul_nonneg (div_nonneg (sub_pos.mpr xy).le xp.le) (mul_nonneg wt.le (sq_nonneg _)),
      mul_nonneg (mul_nonneg (div_nonneg xp.le (sub_pos.mpr xy).le) wt.le) (sq_nonneg _)⟩
  have bound:=sum_sq_le_sum_mul_sum_of_sq_le_mul (interiorOrdinary s) (fun i hi=>(non i hi).1)
    (fun i hi=>(non i hi).2) (r:=weightedMixed d s) (fun i hi=>by
      have ⟨xp,xy,_⟩:=interior_positions d h s left hi
      apply le_of_eq
      unfold weightedMixed shiftedFactor angularFactor
      change (lowerWeight d i*shiftedColumn d i*tailReading d s i)^2=
        ((s.Y-(nodeAt d i).atY)/(nodeAt d i).atY*(lowerWeight d i*(shiftedColumn d i)^2))*_
      field_simp [xp.ne',(sub_pos.mpr xy).ne'])
  have final := bound.trans (mul_le_mul_of_nonneg_left (angular_factor_bound d h s left many dn en ez tu nz bal)
    (sum_nonneg (fun i hi=>(non i hi).1)))
  rw [prefix_mixed_identity d h s left a rest order dir spin many dn en ez,
    shifted_factor_identity d h s left a rest order dir spin many en] at final
  exact final

#print axioms weighted_terminal_cauchy
end
end VacuumBlackHoles.GeneralTransfer.TerminalAngular
