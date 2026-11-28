import VacuumBlackHoles.RingProjectedHorizonSpin
import VacuumBlackHoles.RingHorizonPrimitiveDirection
import VacuumBlackHoles.GeneralExteriorEquality
import VacuumBlackHoles.GeneralSingleHorizon
import VacuumBlackHoles.RingTimePressureCap

/-! A quantitative projected-momentum budget for every balanced, primitive
index-zero diagram. Both horizon-adjacent time poles and all ordinary time
mass are read from the original transfer matrices. -/
namespace VacuumBlackHoles.GeneralGram.Indexed.ProjectedSpin
noncomputable section
open GeneralTransfer Finset General

def leftBase (d : GeneralTransfer.Data) :=
  1+∑x∈(leftTimeNodes d).erase d.A,rightPressureWeight d x
def rightBase (d : GeneralTransfer.Data) :=
  1+∑x∈(rightTimeNodes d).erase d.B,leftPressureWeight d x
def ordinaryMass (d : GeneralTransfer.Data) :=
  (∑x∈leftTimeNodes d,(d.B-x-d.h)*rightPressureWeight d x)+
  ∑x∈rightTimeNodes d,(x-d.A-d.h)*leftPressureWeight d x

theorem side_masses (d : GeneralTransfer.Data) (h : Signed d) :
    1≤leftBase d ∧ 1≤rightBase d ∧
    leftBase d+rightPressureWeight d d.A=d.Hplus⁻¹ ∧
    rightBase d+leftPressureWeight d d.B=d.Hminus⁻¹ :=by
  obtain ⟨ls,rs⟩:=normalized_time_measures d h
  obtain ⟨lp,rp⟩:=pressure_weights_nonneg d h
  have ab : d.A<d.B:=lt_add_of_pos_right _ h.horizon
  have a : d.A∈leftTimeNodes d:=mem_filter.mpr ⟨(node_parts d h _ _ _ (corners_horizon d)).1,ab⟩
  have cut : d.corners=(d.firstPart++[d.horizonLower])++d.horizonUpper::d.lastPart:=by
    simp [corners_horizon d,afterH_start d]
  have b : d.B∈rightTimeNodes d:=mem_filter.mpr ⟨(node_parts d h _ _ _ cut).1,ab⟩
  rw [←sum_erase_add _ _ a] at ls
  rw [←sum_erase_add _ _ b] at rs
  exact ⟨le_add_of_nonneg_right (sum_nonneg fun x hx=>lp x (mem_of_mem_erase hx)),
    le_add_of_nonneg_right (sum_nonneg fun x hx=>rp x (mem_of_mem_erase hx)),
    by simpa [leftBase,add_assoc] using ls,by simpa [rightBase,add_assoc] using rs⟩

theorem horizon_time_weights (d : GeneralTransfer.Data) (h : Signed d) :
    d.h^2*d.Dplus*rightPressureWeight d d.A=(momentum d d.leftNeighbor)^2 ∧
    d.h^2*d.Rminus*leftPressureWeight d d.B=(momentum d d.rightNeighbor)^2 :=by
  have top:=horizon_index_lt d
  have l:=(indexed_time_poles d h d.firstPart.length (Nat.lt_of_succ_lt top)).1
  have r:=(indexed_time_poles d h (d.firstPart.length+1) top).2
  rw [node_horizon_lower,(weights_horizon_lower d).1] at l
  rw [node_horizon_upper,(weights_horizon_upper d).2] at r
  change rightPressureWeight d d.A=_ at l
  change leftPressureWeight d d.B=_ at r
  obtain ⟨sl,sr⟩:=adjacent_momenta d h
  constructor
  · rw [l,←sl];ring
  · rw [r];nlinarith only [congrArg (fun x : ℝ=>x^2) sr]

theorem ordinary_mass_reading (d : GeneralTransfer.Data) (h : Signed d) :
    0≤ordinaryMass d ∧ ordinaryMass d+d.h/d.Hplus+d.h/d.Hminus=1+d.h :=by
  obtain ⟨l,r⟩:=normalized_time_measures d h
  obtain ⟨ld,rd⟩:=time_weight_gaps d h
  obtain ⟨lw,rw'⟩:=pressure_weights_nonneg d h
  have total:=total_time_budget d h
  unfold leftBudget rightBudget at total
  constructor
  · exact add_nonneg (sum_nonneg fun x hx=>mul_nonneg (sub_nonneg.mpr (ld x hx)) (lw x hx))
      (sum_nonneg fun x hx=>mul_nonneg (sub_nonneg.mpr (rd x hx)) (rw' x hx))
  · simp only [ordinaryMass,sub_mul,sum_sub_distrib,←mul_sum,div_eq_mul_inv,←l,←r]
    simp only [sub_mul,sum_sub_distrib,←mul_sum] at total
    linarith only [total]

theorem native_root_identities (d : GeneralTransfer.Data) (h : Signed d) :
    let x:=d.h*rightPressureWeight d d.A
    let y:=d.h*leftPressureWeight d d.B
    x*(x+d.h*leftBase d)=(momentum d d.leftNeighbor)^2/(d.Dplus*d.Hplus) ∧
    y*(y+d.h*rightBase d)=(momentum d d.rightNeighbor)^2/(d.Rminus*d.Hminus) :=by
  obtain ⟨_,_,l,r⟩:=side_masses d h
  obtain ⟨s,t⟩:=horizon_time_weights d h
  obtain ⟨lp,rp⟩:=adjacent_positive d h
  dsimp only
  constructor
  · rw [←mul_add,add_comm (rightPressureWeight d d.A),l,←s]
    field_simp [lp.ne',h.upperH.ne']
  · rw [←mul_add,add_comm (leftPressureWeight d d.B),r,←t]
    field_simp [rp.ne',h.lowerH.ne']

theorem balanced_horizon_products (d : GeneralTransfer.Data) (h : Signed d) (bal : d.Balanced) :
    d.Dplus*d.Hplus=d.Rminus*d.Hminus:=by
  obtain ⟨l,r⟩:=ordinary_balance d h bal
  simpa [show leftRatios d=1 from sideRatio_of_balance _ l,
    show rightRatios d=1 from sideRatio_of_balance _ r] using principal_equality d h

theorem balanced_horizon_square (d : GeneralTransfer.Data) (lat : AdmissibleLattice d) (ring : d.index=0) :
    momentum d d.rightNeighbor^2=momentum d d.leftNeighbor^2:=by
  have formula (a : GeneralTransfer.R) : momentum d a=GeneralHorizonNative.vdot (direction a) (GeneralHorizonNative.spins d):=rfl
  rw [formula,formula]
  rcases horizon_directions_eq_or_neg d lat ring with pos|neg
  · rw [pos]
  · rw [neg];simp [GeneralHorizonNative.vdot];ring

private theorem quadratic_mass {H X Y A B M E : ℝ}
    (hp : 0<H) (a : 1≤A) (b : 1≤B) (x : 0≤X) (y : 0≤Y)
    (l : X*(X+H*A)=M) (r : Y*(Y+H*B)=M)
    (budget : E+(X+H*A)+(Y+H*B)=1+H) :
    H≤1-E ∧ H^2+4*M≤(1-E)^2 :=by
  have ha:=mul_le_mul_of_nonneg_left a hp.le
  have hb:=mul_le_mul_of_nonneg_left b hp.le
  have base : H≤1-E:=by linarith only [ha,hb,x,y,budget]
  have one {t c other : ℝ} (ct : 1≤c) (tn : 0≤t) (small : t+H*c≤other)
      (total : E+(t+H*c)+other=1+H) (eq : t*(t+H*c)=M) : H^2+4*M≤(1-E)^2:=by
    have hct:=mul_le_mul_of_nonneg_left ct hp.le
    have half : 2*(t+H*c)≤1+H-E:=by linarith only [small,total]
    have above : 0≤2*(t+H*c)-H:=by linarith only [tn,hct,hp]
    have dom : (2*(t+H*c)-H)^2≤(1-E)^2:=by
      apply sq_le_sq' <;> linarith only [above,half,base,hp]
    have prod:=mul_nonneg (show 0≤t+H*c by positivity) (show 0≤H*c-H by linarith only [hct])
    nlinarith only [dom,prod,eq]
  refine ⟨base,?_⟩
  rcases le_total (X+H*A) (Y+H*B) with order|order
  · exact one a x order budget l
  · exact one b y order (by linarith only [budget]) r

/-- The ordinary time cost and both original angular momenta are retained.
For the four-rod ring only one side has ordinary time mass. -/
theorem projected_spin_budget (d : GeneralTransfer.Data) (h : Signed d)
    (lat : AdmissibleLattice d) (bal : d.Balanced) (ring : d.index=0) :
    0≤ordinaryMass d ∧ d.h≤1-ordinaryMass d ∧
    d.h^2+4*(momentum d d.leftNeighbor)^2/(d.Dplus*d.Hplus)≤(1-ordinaryMass d)^2 :=by
  obtain ⟨a,b,l,r⟩:=side_masses d h
  obtain ⟨ls,rs⟩:=native_root_identities d h
  obtain ⟨em,tot⟩:=ordinary_mass_reading d h
  have top:=horizon_index_lt d
  have wa:=(indexed_time_poles d h d.firstPart.length (Nat.lt_of_succ_lt top)).1
  have wb:=(indexed_time_poles d h (d.firstPart.length+1) top).2
  rw [node_horizon_lower,(weights_horizon_lower d).1] at wa
  rw [node_horizon_upper,(weights_horizon_upper d).2] at wb
  change rightPressureWeight d d.A=_ at wa
  change leftPressureWeight d d.B=_ at wb
  have ph:=h.horizon
  obtain ⟨dp,rp⟩:=adjacent_positive d h
  have xp : 0≤d.h*rightPressureWeight d d.A:=by rw [wa];positivity
  have yp : 0≤d.h*leftPressureWeight d d.B:=by rw [wb];positivity
  rw [balanced_horizon_square d lat ring,←balanced_horizon_products d h bal] at rs
  have eq : ordinaryMass d+(d.h*rightPressureWeight d d.A+d.h*leftBase d)+
      (d.h*leftPressureWeight d d.B+d.h*rightBase d)=1+d.h:=by
    rw [←mul_add,add_comm (rightPressureWeight d d.A),l,←mul_add,add_comm (leftPressureWeight d d.B),r]
    exact tot
  obtain ⟨bound,gap⟩:=quadratic_mass h.horizon a b xp yp ls rs eq
  exact ⟨em,bound,by simpa only [mul_div_assoc] using gap⟩

#print axioms native_root_identities
#print axioms projected_spin_budget
end
end VacuumBlackHoles.GeneralGram.Indexed.ProjectedSpin
