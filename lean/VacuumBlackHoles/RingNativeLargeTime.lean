import VacuumBlackHoles.RingSmallerExteriorOrdering
import VacuumBlackHoles.RingDoubletonLargeTime
import VacuumBlackHoles.RingMeasuredSpinDifferences
import VacuumBlackHoles.RingMeasuredCornerPressures

/-! The signed inner and terminal spin readings at a large first interior
time, retaining every ordinary node of both lists. -/
namespace VacuumBlackHoles.GeneralGram.Indexed.SpatialPeriod
noncomputable section
open GeneralTransfer SameSide Spin ProjectedSpin

/-- The exact masses and absolute spin readings of the first inner
and opposite last node use the same two measured pressure scales. -/
theorem measured_reading_scales (d : GeneralTransfer.Data) (h : Signed d) (lat : AdmissibleLattice d)
    (bal : d.Balanced) (left : 2≤d.leftAxes.length) (right : 0 < d.rightAxes.length) :
    |firstSpinReading d|=firstPressureScale d*|firstInteriorTime d| ∧
    leftTimeMassAt d 1=firstPressureScale d*(firstInteriorTime d)^2 ∧
    |terminalSpinReading d|=terminalPressureScale d*|d.right.lower.1| ∧
    rightTimeMassAt d (lastRightSite d)=terminalPressureScale d*d.right.lower.1^2 := by
  have lu := left_lattice_unit d lat (by omega)
  have un : |(rodAt d 1).inv 2 1|=1 := (sq_eq_sq₀ (abs_nonneg _) zero_le_one).mp (by simpa only [sq_abs,one_pow] using lu)
  obtain ⟨_,_,gp,kp,_⟩ := measured_corner_pressures d h lat bal left right
  have initial : firstSpinReading d=(rodAt d 1).inv 2 1*(firstPressureScale d*firstInteriorTime d) := rfl
  have terminal : terminalSpinReading d= -(terminalPressureScale d)*lowerCol d (lastRightSite d) d.corners.length 0 := by
    dsimp only [terminalSpinReading,terminalPressureScale];ring
  refine ⟨?_,rfl,?_,?_⟩
  · rw [initial,abs_mul,abs_mul,un,abs_of_pos gp,one_mul]
  · rw [terminal,abs_mul,abs_neg,abs_of_pos kp,terminal_time_column d h]
  · rw [rightTimeMassAt,terminalPressureScale,(outer_positions d).2,terminal_time_column d h]

private theorem large_reading {k a : ℝ} (kp : 0 < k) (ap : 1≤|a|) :
    0 < k*|a| ∧ k*|a|≤k*a^2 ∧ k^2≤(k*|a|)^2 := by
  have aa : 0 < |a| := zero_lt_one.trans_le ap
  have sq : |a|≤a^2 := calc
    _ = |a| *1 := by ring
    _ ≤ |a| *|a| := mul_le_mul_of_nonneg_left ap aa.le
    _ = a^2 := by rw [←sq,sq_abs]
  have scale : k≤k*|a| := by simpa using mul_le_mul_of_nonneg_left ap kp.le
  exact ⟨mul_pos kp aa,by nlinarith only [mul_le_mul_of_nonneg_left sq kp.le],pow_le_pow_left₀ kp.le scale 2⟩

/-- All-count large-time input with the horizon atoms retained at their
stronger coefficient one on the two pressure sides. -/
theorem large_reading_pressures (d : GeneralTransfer.Data) (h : Signed d) (lat : AdmissibleLattice d)
    (bal : d.Balanced) (left : 2≤d.leftAxes.length) (right : 0 < d.rightAxes.length)
    (order : upperWeight d 0 ≤ lowerWeight d (lastRightSite d)) (large : 1≤|firstInteriorTime d|) :
    let u := |terminalSpinReading d|
    let v := |firstSpinReading d|
    let X := terminalTailMass d
    let Y := firstTailMass d
    let E := d.B*initialMass d
    let H₁ := lowerTimeMass d
    let H₂ := upperTimeMass d
    let lam := pressureFraction d
    0<u ∧ 0<v ∧ 0<lam ∧ lam<1 ∧ 0≤H₁ ∧ 0≤H₂ ∧ H₂≤X ∧
    H₂+lam*(u+X-H₂)<v^2 ∧ H₁+(1-lam)*(v+Y-H₁)<u^2 ∧ E+X+Y<1-u-v := by
  obtain ⟨lp,lh,gp,kp,hL,hR,rest,lpr,rpr⟩ := measured_corner_pressures d h lat bal left right
  obtain ⟨ma,va,mb,vb⟩ := measured_reading_scales d h lat bal left right
  have terminal := larger_terminal_time d h lat bal (by omega) right order
  obtain ⟨vp,vle,vscale⟩ := large_reading gp large
  obtain ⟨up,ule,uscale⟩ := large_reading kp terminal.le
  rw [←ma] at vp vle vscale
  rw [←mb] at up ule uscale
  rw [←va] at vle
  rw [←vb] at ule
  have lcost := (add_le_add (le_rfl (a:=upperTimeMass d))
    (mul_le_mul_of_nonneg_left (add_le_add ule (le_rfl (a:=terminalTailMass d-upperTimeMass d))) lp.le)).trans_lt lpr
  have rcost := (add_le_add (le_rfl (a:=lowerTimeMass d))
    (mul_le_mul_of_nonneg_left (sub_le_sub_right (add_le_add vle (le_rfl (a:=firstTailMass d))) (lowerTimeMass d))
      (sub_nonneg.mpr lh.le))).trans_lt rpr
  obtain ⟨ml,mr,_⟩ := split_time_partitions d h left right
  have total := total_time_budget d h
  rw [ml,mr] at total
  refine ⟨up,vp,lp,lh,hL,hR,sub_nonneg.mp rest,?_,rcost.trans_le uscale,?_⟩
  · linarith only [lcost.trans_le vscale]
  · linarith only [vle,ule,total,h.horizon]

/-- The absolute signed spin budgets and two ordinary retained-tail
pressures for arbitrary opposite and inner lists, in undivided form. -/
theorem large_inner_reading_budget (d : GeneralTransfer.Data) (h : Signed d) (lat : AdmissibleLattice d)
    (bal : d.Balanced) (left : 2≤d.leftAxes.length) (right : 0 < d.rightAxes.length)
    (order : upperWeight d 0 ≤ lowerWeight d (lastRightSite d)) (large : 1≤|firstInteriorTime d|) :
    let u := |terminalSpinReading d|
    let v := |firstSpinReading d|
    let X := terminalTailMass d
    let Y := firstTailMass d
    let E := d.B*initialMass d
    let lam := pressureFraction d
    let j := |d.j1|
    0<u ∧ 0<v ∧ 0≤X ∧ 0≤Y ∧ 0<E ∧ 0<lam ∧ lam<1 ∧
    lam*(u+X)<v^2 ∧ (1-lam)*(v+Y)<u^2 ∧ E+X+Y<1-u-v ∧
    (j-u)^2≤E*X ∧ (j-v)^2≤E*Y := by
  obtain ⟨up,vp,lp,lh,hL,hR,_,boundL,boundR,mass⟩ := large_reading_pressures d h lat bal left right order large
  have aligned := smaller_first_generator d h lat bal (by omega) right order
  obtain ⟨yn,xn,ep,first,last⟩ := measured_spin_differences d h lat bal left right order aligned
  have absolute (a T E : ℝ) (given : (d.j1-a)^2≤T*E) : (|d.j1|-|a|)^2 ≤ E*T := by
    have shr := pow_le_pow_left₀ (abs_nonneg _) (abs_abs_sub_abs_le_abs_sub d.j1 a) 2
    rw [sq_abs,sq_abs] at shr
    exact shr.trans (by simpa only [mul_comm] using given)
  refine ⟨up,vp,xn,yn,ep,lp,lh,?_,?_,mass,absolute _ _ _ last,absolute _ _ _ first⟩
  · linarith only [boundL,mul_nonneg (sub_nonneg.mpr lh.le) hR]
  · linarith only [boundR,mul_nonneg lp.le hL]

/-- A smaller-pivot doubleton cannot balance with first inner time of
magnitude at least one, for any populated finite list across the horizon. -/
theorem doubleton_large_time_excluded (d : GeneralTransfer.Data) (h : Signed d) (lat : AdmissibleLattice d)
    (two : d.leftAxes.length=2) (right : 0 < d.rightAxes.length)
    (order : upperWeight d 0 ≤ lowerWeight d (lastRightSite d)) (large : 1≤|firstInteriorTime d|) : ¬d.Balanced := by
  intro bal
  have count : 2≤d.leftAxes.length := two.ge
  let u := |terminalSpinReading d|
  let v := |firstSpinReading d|
  let x := Real.sqrt (terminalTailMass d)
  let y := Real.sqrt (firstTailMass d)
  let B := upperTimeMass d
  let R := terminalTailMass d-B
  let lam := pressureFraction d
  let E := d.B*initialMass d
  obtain ⟨up,vp,lp,lh,_,bn,rem,lpr,rpr,total⟩ := large_reading_pressures d h lat bal count right order large
  have aligned := smaller_first_generator d h lat bal (by omega) right order
  obtain ⟨yn,xn,ep,first,last⟩ := measured_spin_differences d h lat bal count right order aligned
  have sx : x^2=terminalTailMass d := Real.sq_sqrt xn
  have sy : y^2=firstTailMass d := Real.sq_sqrt yn
  have tiny : E<1-u-v := by linarith only [total,xn,yn]
  have span : u+v<1 := by linarith only [tiny,ep]
  obtain ⟨one,gap⟩ := absolute_spin_comparison xn yn ep.le tiny first last
  have sole : firstTailMass d=lowerTimeMass d := doubleton_horizon_mass d h two
  have price : y^2+(1-lam)*v<u^2 := by
    rw [sole] at rpr
    rw [sy,sole]
    linarith only [rpr]
  apply VacuumBlackHoles.RingDoubleton.large_time_impossible up vp span (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    bn (sub_nonneg.mpr rem) lp.le lh (B:=B) (R:=R) (j:=|d.j1|)
  · change x^2=B+(terminalTailMass d-B)
    linarith only [sx]
  · change B+lam*(u+(terminalTailMass d-B))<v^2
    linarith only [lpr]
  · exact price
  · exact gap
  · exact terminal_shifted_reading d h lat bal count right order
  · change (|d.j1|-v)^2≤(1-u-v)*y^2
    rw [sy];exact one

#print axioms measured_reading_scales
#print axioms large_reading_pressures
#print axioms large_inner_reading_budget
#print axioms doubleton_large_time_excluded
end
end VacuumBlackHoles.GeneralGram.Indexed.SpatialPeriod
