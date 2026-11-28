import VacuumBlackHoles.RingSplitPressureSectors
import VacuumBlackHoles.RingFirstTurnMeasuredSpin
import VacuumBlackHoles.RingSplitStieltjesComparison
import VacuumBlackHoles.RingSmallerExteriorOrdering

/-! Evaluation of the all-count scalar bounds on a single original
signed and balanced native rod datum. -/
namespace VacuumBlackHoles.GeneralGram.Indexed.FirstTurn
noncomputable section
open SameSide GeneralTransfer ProjectedSpin SpatialPeriod Spin SplitPressure
namespace Sites
variable {d : GeneralTransfer.Data} (p : Sites d)

def measurements : Measurements where
  d := d.A
  l := d.A-p.s
  h := d.h
  W := d.Z-d.A
  P := upperWeight d 0
  r := upperWeight d 1
  q := lowerWeight d (lastRightSite d)
  alpha := |d.right.lower.1|
  j := |d.j1|
  j2 := |d.j2|
  E := leftBudget d
  M := rightBudget d
  E0 := d.B*initialMass d

/-- Only the two shifted exterior comparisons, the repeated-generator
cost, and the short interior time are left as inputs at this stage. -/
theorem bounds_of_spin_estimates (h : Signed d) (lat : AdmissibleLattice d)
    (bal : d.Balanced) (right : 0 < d.rightAxes.length)
    (order : upperWeight d 0 ≤ lowerWeight d (lastRightSite d))
    (short : (firstInteriorTime d)^2 ≤ 1) (extent : d.Z-d.A < d.A)
    (shift : (1+p.measurements.q*p.measurements.alpha^2)*
      (p.measurements.M-p.measurements.alpha*p.measurements.j)^2 ≤
      (p.measurements.W-p.measurements.h)*(p.measurements.M-p.measurements.k*p.measurements.alpha^2))
    (returning : p.measurements.j^2 ≤ p.measurements.M*
      ((1-p.measurements.x+p.measurements.u)*p.measurements.g-p.measurements.G)) :
    p.measurements.Bounds := by
  let m := p.measurements
  have n := p.size
  have left : 0 < d.leftAxes.length := by omega
  obtain ⟨β,sep,qBig,αBig⟩ := smaller_exterior_bounds d h lat bal left right order
  have al0 := smaller_first_generator d h lat bal left right order
  have aligned : p.A.inv 2 2=0 := p.positions.2.1 ▸ al0
  have piv := first_pivots_ordered d h lat bal n right
  have pLarge := (aligned_two_corner_bounds d h lat bal n right al0).2.2.2.2.2 short
  have init := p.initial_mass_bounds h lat bal right aligned
  obtain ⟨lb,rb⟩ := extreme_balances d h bal left right
  obtain ⟨lu,ru⟩ := split_lattice_units d lat left right
  obtain ⟨p0,q0,pg,qg⟩ := split_pressure_squares d h left right lu ru lb rb
  rw [firstDistance,(outer_positions d).1,sub_zero] at p0
  rw [lastDistance,(outer_positions d).2] at q0
  obtain ⟨s0,early,r0,bs⟩ := first_interior_pressure d h lat n
  rw [p.nodes.2] at s0 early r0
  rw [←(bs bal).1,←sq] at r0
  obtain ⟨_,_,_,late₀⟩ := split_locations d h left right
  rw [(outer_positions d).2] at late₀
  have ab : d.A < d.B := lt_add_of_pos_right _ h.horizon
  have eqB : d.A+d.h=d.B := rfl
  have Z : d.A+(d.Z-d.A)=d.Z := by ring
  have eh : d.Z-d.A-d.h=d.Z-d.B := by unfold GeneralTransfer.Data.B;ring
  have cap := left_pressure_masses d h s0 early (ab.trans late₀) p0 r0
  have terminal := terminal_pressure_masses d h (congrArg Corner.atY p.nodes.2) s0 early late₀ q0
  have alpha := (boundary_time_weights d h left right lu ru lb rb pg qg).2
  rw [terminal_time_column d h] at alpha
  have qpos : 0 < m.q := zero_lt_one.trans qg
  have pp : 0 < m.P-1 := sub_pos.mpr pg
  have αineq : 2 < m.q^2*(m.alpha^2-1) := by
    change m.q-1+m.q/(m.P-1) ≤ m.q*d.right.lower.1^2 at alpha
    have hsec : 2 < m.q-(m.P-1) := by change 2 < lowerWeight d (lastRightSite d)-(upperWeight d 0-1);linarith only [sep]
    have gt : 2 < m.q*((m.q/(m.P-1))-1) := by
      have inv : 1 < m.q/(m.P-1) := (lt_div_iff₀ pp).mpr (by linarith only [hsec])
      have id : m.q*((m.q/(m.P-1))-1)=m.q/(m.P-1)*(m.q-(m.P-1)) := by field_simp [pp.ne']
      rw [id]
      exact lt_trans hsec (lt_mul_of_one_lt_left (by linarith only [hsec]) inv)
    have scale := mul_le_mul_of_nonneg_left alpha qpos.le
    change 2 < m.q^2*(|d.right.lower.1|^2-1)
    rw [sq_abs];linarith only [gt,scale]
  obtain ⟨_,masseq,_⟩ := split_time_partitions d h n right
  obtain ⟨_,tail,_,_⟩ := spin_reading_differences d h n right lu al0
  have massEnd : rightTimeMassAt d (lastRightSite d)=m.k*m.alpha^2 := by
    simp [rightTimeMassAt,(outer_positions d).2,terminal_time_column d h,m,measurements,Measurements.k]
  have E0min := mul_le_mul_of_nonneg_left init.1 (show 0 ≤ d.B from (node_distances End.left d h).2.1.le)
  refine ⟨sub_pos.mpr early,sub_lt_self _ s0,h.horizon,?_,extent,pLarge,(bs bal).2,qBig,αBig,αineq,
    abs_nonneg _,abs_nonneg _,total_time_budget d h,?_,init.2.1,?_,?_,?_,?_,?_,shift,returning,?_⟩
  · change d.h < d.Z-d.A
    unfold GeneralTransfer.Data.B at late₀;linarith only [late₀]
  · simpa only [measurements,eqB] using E0min
  · change m.k*m.alpha^2 ≤ rightBudget d
    linarith only [masseq,tail,massEnd]
  · exact cap.1
  · simpa only [measurements,Measurements.a,Measurements.y,Measurements.B,Measurements.G,Measurements.g,
      sub_sub_cancel] using cap.2
  · change _ < (d.Z-d.A-d.h)/(d.Z-d.A)*((d.Z-d.A)*lowerWeight d (lastRightSite d))^2
    simp only [measurements,Measurements.y,Z,eh]
    exact terminal
  · have measured := p.measured_first_spin h lat bal right aligned
    simpa only [measurements,sq_abs,GeneralTransfer.Data.B,sub_add_eq_add_sub] using measured
  · exact p.measured_second_spin h lat bal right aligned short

end Sites
#print axioms Sites.bounds_of_spin_estimates
end
end VacuumBlackHoles.GeneralGram.Indexed.FirstTurn
