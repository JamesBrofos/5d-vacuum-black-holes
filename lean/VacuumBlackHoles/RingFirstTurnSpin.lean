import VacuumBlackHoles.RingFirstTurnRows
import VacuumBlackHoles.RingTwoCornerSchur
import VacuumBlackHoles.RingNativeTimePartitions
import VacuumBlackHoles.RingFiniteAxisSpinBound

/-! The two native finite-axis Gram inequalities at the first ordinary
turn, with both preceding time atoms retained in the second inequality. -/
namespace VacuumBlackHoles.GeneralGram.Indexed.FirstTurn
noncomputable section
open SameSide GeneralTransfer Spin ProjectedSpin SpatialPeriod Finset
namespace Sites
variable {d : GeneralTransfer.Data} (p : Sites d)

theorem native_mass_one (h : Signed d) :
    axisTimeMass d 1=leftBudget d-d.B*initialMass d := by
  have members : active d 1=beforeUpper d := by
    ext i
    simp only [active,beforeUpper,mem_filter,mem_range,mem_erase]
    omega
  have eq := left_budget_as_inner d h
  rw [axisTimeMass,members]
  change innerMass d=_
  linarith only [eq]

theorem native_mass_two (h : Signed d) (right : 0 < d.rightAxes.length) :
    axisTimeMass d 2=leftBudget d-d.B*initialMass d-
      (d.B-p.s)*upperWeight d 1*(firstInteriorTime d)^2 := by
  have members : active d 2=firstTailIndices d := by
    ext i
    simp only [active,firstTailIndices,mem_filter,mem_range,mem_erase,corner_count,firstPart_length]
    omega
  have eq := (split_time_partitions d h p.size right).1
  have second : leftTimeMassAt d 1=(d.B-p.s)*upperWeight d 1*(firstInteriorTime d)^2 := by
    simp only [leftTimeMassAt,firstInteriorTime,p.nodes.2]
  have same : axisTimeMass d 2=firstTailMass d := by
    simp only [axisTimeMass,members,firstTailMass,distance,timeWeight,mul_assoc]
  rw [same,←second]
  linarith only [eq]

theorem first_spin_bound (h : Signed d) (aligned : p.A.inv 2 2=0) (unit : p.k^2=1)
    (bal : upperWeight d 0=lowerWeight d 0) :
    let P := upperWeight d 0
    let U := leftBudget d-d.B*initialMass d
    d.j1^2 ≤ (P-1)*U*(U/(1+initialMass d)+d.B-p.s) := by
  have result := finite_axis_spin_bound d h [] p.A (p.C::p.tail) p.order
  have budget := result.2.2.1.trans result.2.2.2
  change (momentum d p.A)^2 ≤ axisConstant d 1*axisTimeMass d 1*
    (axisTimeMass d 1/pastTime d 1+distance d 1) at budget
  have count : 0<d.corners.length := by rw [corner_count];omega
  have cost : axisConstant d 1=upperWeight d 0-1 := by
    simp only [axisConstant,sum_range_succ,sum_range_zero,zero_add,p.positions.2.1,aligned,
      lower_own d h 0 count,zero_pow (by decide : 2≠0),one_pow,mul_one,←bal]
    change 0-p.k^2+_=_
    rw [unit];ring
  have time : pastTime d 1=1+initialMass d := by
    simp [pastTime,timeWeight,initialMass,(initial_shift d h).1]
  have ang : (momentum d p.A)^2=d.j1^2 := by
    simp only [momentum,aligned,zero_mul,add_zero,mul_pow]
    change p.k^2*_=_
    rw [unit,one_mul]
  rw [cost,time,native_mass_one h,ang,distance,p.nodes.2] at budget
  dsimp only
  linarith only [budget]

theorem second_spin_bound (h : Signed d) (aligned : p.A.inv 2 2=0) (unit : p.k^2=1)
    (tu : p.t^2=1) (cu : p.c^2=1) (b0 : upperWeight d 0=lowerWeight d 0)
    (b1 : upperWeight d 1=lowerWeight d 1) :
    let P := upperWeight d 0
    let r := upperWeight d 1
    let D := 1+initialMass d+r*(firstInteriorTime d)^2
    let U := axisTimeMass d 2
    let J := |momentum d p.C|
    0≤U ∧ |d.j2|-|d.j1| ≤ J ∧ J^2 ≤ (r+P*(p.c-p.z)^2)*U*(U/D+d.B-p.s) := by
  have result := finite_axis_spin_bound d h [p.A] p.C p.tail p.order
  have budget := result.2.2.1.trans result.2.2.2
  change (momentum d p.C)^2 ≤ axisConstant d 2*axisTimeMass d 2*
    (axisTimeMass d 2/pastTime d 2+distance d 2) at budget
  have tC : (p.C.inv 2 1)^2=1 := by
    have defc : p.c^2=p.t^2*(p.C.inv 2 1)^2*p.k^2 := by unfold c;ring
    rw [cu,tu,unit,one_mul,mul_one] at defc;exact defc.symm
  have lcol := (p.local_columns h unit aligned tu).2
  have cols : (lowerCol d 0 2 2)^2=(p.c-p.z)^2 := by
    rw [←lcol,mul_pow,tu,one_mul]
  have len : 1 < d.corners.length := by rw [corner_count];omega
  have cost : axisConstant d 2=upperWeight d 1+upperWeight d 0*(p.c-p.z)^2 := by
    simp only [axisConstant,sum_range_succ,sum_range_zero,zero_add,p.positions.2.2,cols,
      lower_own d h 1 len,one_pow,mul_one,←b0,←b1,tC]
    change p.t^2-1+_=_
    rw [tu];ring
  have time : pastTime d 2=1+initialMass d+upperWeight d 1*(firstInteriorTime d)^2 := by
    simp [pastTime,timeWeight,initialMass,firstInteriorTime,sum_range_succ,(initial_shift d h).1,add_assoc]
  have n := p.size
  have high : 2<d.corners.length := by rw [corner_count];omega
  have loc : p.s ≤ (nodeAt d 2).atY := by
    simpa only [p.nodes.2] using (ordered d h 1 2 high (by decide)).le
  have Upos : 0≤axisTimeMass d 2 := by
    apply sum_nonneg
    intro i hi
    have ix := mem_range.mp (mem_filter.mp hi).1
    have it : i < d.corners.length := by rw [corner_count];rw [firstPart_length] at ix;omega
    have earlier := ordered d h i (d.firstPart.length+1) (horizon_index_lt d) ix
    have pos : 0 < distance d i := by
      simpa only [distance,sub_pos,node_horizon_upper,GeneralTransfer.Data.horizonUpper] using earlier
    exact mul_nonneg pos.le (mul_nonneg (ordinary_weight .left d h i it ix.ne).le (sq_nonneg _))
  have costPos : 0≤axisConstant d 2 := result.2.1
  have shifted := mul_le_mul_of_nonneg_left (sub_le_sub_left loc d.B) (mul_nonneg costPos Upos)
  rw [cost,time,distance] at budget
  rw [cost] at shifted
  have tAbs : |p.t|=1 := by rcases sq_eq_one_iff.mp tu with hh|hh <;> simp [hh]
  have cAbs : |p.C.inv 2 1|=1 := by rcases sq_eq_one_iff.mp tC with hh|hh <;> simp [hh]
  have anti := abs_sub_abs_le_abs_sub (p.t*d.j2) (-p.C.inv 2 1*d.j1)
  rw [abs_mul,tAbs,one_mul,abs_mul,abs_neg,cAbs,one_mul] at anti
  have diff : p.t*d.j2- -p.C.inv 2 1*d.j1=momentum d p.C := by dsimp only [t,momentum];ring
  rw [diff] at anti
  dsimp only
  refine ⟨Upos,anti,?_⟩
  rw [sq_abs]
  linarith only [budget,shifted]

end Sites
#print axioms Sites.first_spin_bound
#print axioms Sites.second_spin_bound
end
end VacuumBlackHoles.GeneralGram.Indexed.FirstTurn
