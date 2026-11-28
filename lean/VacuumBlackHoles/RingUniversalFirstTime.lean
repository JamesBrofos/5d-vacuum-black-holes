import VacuumBlackHoles.RingFirstInteriorShiftReading
import VacuumBlackHoles.RingFirstInteriorShiftScalar
import VacuumBlackHoles.RingFirstTimeMeasuredReduction
import VacuumBlackHoles.RingFiveRodClassification
import VacuumBlackHoles.RingDoubletonWitness
import VacuumBlackHoles.RingRealFrameWitness

/-! The first interior time ratio on the smaller-pivot side of a balanced
split. Both sides can have arbitrarily many ordinary nodes. -/
namespace VacuumBlackHoles.GeneralGram.Indexed.SpatialPeriod
noncomputable section
open GeneralTransfer SameSide FirstTurn FirstInteriorShift ProjectedSpin Spin

/-- The native smaller-side time ratio has magnitude below one for every
opposite list, either physical spin sign, and every positive horizon length. -/
theorem universal_first_time (d : GeneralTransfer.Data) (h : Signed d) (lat : AdmissibleLattice d)
    (bal : d.Balanced) (left : 2≤d.leftAxes.length) (right : 0<d.rightAxes.length)
    (smaller : upperWeight d 0≤lowerWeight d (lastRightSite d)) : |firstInteriorTime d|<1 := by
  apply first_time_of_shifted_reading d h lat bal left right smaller
  intro large
  obtain ⟨a,b,tail,order⟩ : ∃a b tail,d.leftAxes=a::b::tail := by
    rcases eq:d.leftAxes with _|⟨a,_|⟨b,tail⟩⟩ <;> simp [eq] at left
    exact ⟨a,b,tail,rfl⟩
  let p : Sites d := ⟨a,b,tail,order⟩
  exact first_shifted_reading p h lat bal right smaller large

theorem universal_first_time_square (d : GeneralTransfer.Data) (h : Signed d) (lat : AdmissibleLattice d)
    (bal : d.Balanced) (left : 2≤d.leftAxes.length) (right : 0<d.rightAxes.length)
    (smaller : upperWeight d 0≤lowerWeight d (lastRightSite d)) : (firstInteriorTime d)^2<1 := by
  have bound := universal_first_time d h lat bal left right smaller
  simpa only [sq_abs,one_pow] using (sq_lt_sq₀ (abs_nonneg _) zero_le_one).mpr bound

/-- A signed primitive smaller-left split with two left and three right
axes realizes the physical and arithmetic hypotheses before balance. -/
theorem universal_first_time_witness :
    let d := DoubletonWitness.data
    Signed d ∧ AdmissibleLattice d ∧ d.index=0 ∧
    2≤d.leftAxes.length ∧ 0<d.rightAxes.length ∧
    upperWeight d 0 < lowerWeight d (lastRightSite d) ∧
    0<FirstInteriorShift.value d ∧ FirstInteriorShift.value d<1 ∧ ¬d.Balanced := by
  let d := DoubletonWitness.data
  obtain ⟨h,lat,ind,ll,rr,order,bal⟩ := DoubletonWitness.control
  have lp : 2≤d.leftAxes.length := ll.ge
  obtain ⟨a,b,tail,ord⟩ : ∃a b tail,d.leftAxes=a::b::tail := by
    rcases eq:d.leftAxes with _|⟨a,_|⟨b,tail⟩⟩ <;> simp [eq] at lp
    exact ⟨a,b,tail,rfl⟩
  let p : Sites d := ⟨a,b,tail,ord⟩
  have smooth : (axisCross p.A.toFrame p.C.toFrame)^2=1 := by
    rw [show p.A=rodAt d 1 from p.positions.2.1.symm,show p.C=rodAt d 2 from p.positions.2.2.symm]
    change (((1:ℝ)*1-0*0)^2=1)
    norm_num
  have co := shifted_cofactor p h
  rw [smooth] at co
  obtain ⟨_,early,prd,_⟩ := first_interior_pressure d h lat lp
  have high := (pressures_lower d h _ (sub_pos.mpr early)).2
  rw [←prd] at high
  have strong : 1<upperWeight d 1*lowerWeight d 1 := by linarith only [high,one_div_pos.mpr (sub_pos.mpr early)]
  have pos := zero_lt_one.trans strong
  have val := (eq_div_iff pos.ne').mpr co
  have positive : 0<FirstInteriorShift.value d := by rw [val];exact div_pos zero_lt_one pos
  have short : FirstInteriorShift.value d<1 := by rw [val];exact (div_lt_one pos).mpr strong
  exact ⟨h,lat,ind,lp,by omega,order,positive,short,bal⟩

/-- The two balanced four-rod rings miss the populated-side hypothesis.
The real-frame counterexample is balanced and has three finite rods, while
its original frames fail the admissible-lattice condition. -/
theorem universal_first_time_controls :
    (Witness.ringData.Balanced ∧ Witness.ringData.leftAxes.length+Witness.ringData.rightAxes.length=1) ∧
    (TwoSpinRing.data.Balanced ∧ TwoSpinRing.data.leftAxes.length+TwoSpinRing.data.rightAxes.length=1) ∧
    (RealFrameWitness.point.Balanced ∧ RealFrameWitness.point.axes.length=3 ∧
      ¬AdmissibleLattice RealFrameWitness.point) := by
  obtain ⟨a,b⟩ := four_rod_balance_controls
  obtain ⟨h,bal,i,k⟩ := RealFrameWitness.counterexample
  refine ⟨⟨a.1,a.2.2⟩,⟨b.1,b.2.2⟩,bal,k,?_⟩
  intro lat
  have one := one_sided_balanced_ring _ h lat bal (Or.inl rfl) i
  change 0+3=1 at one
  omega

#print axioms universal_first_time
#print axioms universal_first_time_square
#print axioms universal_first_time_witness
#print axioms universal_first_time_controls
end
end VacuumBlackHoles.GeneralGram.Indexed.SpatialPeriod
