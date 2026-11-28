import VacuumBlackHoles.RingFirstTurnDiagonal
import VacuumBlackHoles.RingFirstTurnSpin
import VacuumBlackHoles.RingSplitPressureSpinScalars

/-! Both finite-generator contributions to the two-range spin comparison
come directly from the mass-normalized primitive rod datum. -/
namespace VacuumBlackHoles.GeneralGram.Indexed.FirstTurn
noncomputable section
open SameSide GeneralTransfer ProjectedSpin SpatialPeriod Spin
namespace Sites
variable {d : GeneralTransfer.Data} (p : Sites d)

theorem initial_mass_bounds (h : Signed d) (lat : AdmissibleLattice d) (bal : d.Balanced)
    (right : 0 < d.rightAxes.length) (aligned : p.A.inv 2 2=0) :
    upperWeight d 0-1 ≤ initialMass d ∧
    d.B*initialMass d ≤ leftBudget d ∧ d.A*(upperWeight d 0-1) < 1 := by
  have n := p.size
  have al : (rodAt d 1).inv 2 2=0 := p.positions.2.1 ▸ aligned
  have base := aligned_two_corner_bounds d h lat bal n right al
  have z := (first_pivots_ordered d h lat bal n right).1
  have up : 0 < upperWeight d 0 := zero_lt_one.trans z
  have init : upperWeight d 0-1 ≤ initialMass d := by
    unfold initialMass
    have eq : upperWeight d 0*(1-1/upperWeight d 0)=upperWeight d 0-1 := by field_simp [up.ne']
    rw [←eq];exact mul_le_mul_of_nonneg_left base.1 up.le
  obtain ⟨unit,_,_⟩ := p.units lat aligned
  have parts := (split_time_partitions d h n right).1
  obtain ⟨Y,_,_,_⟩ := spin_reading_differences d h n right (p.positions.2.1 ▸ unit) al
  obtain ⟨_,early,_,b⟩ := first_interior_pressure d h lat n
  have val : 0 ≤ leftTimeMassAt d 1 := by
    have ab : d.A < d.B := lt_add_of_pos_right _ h.horizon
    exact mul_nonneg (mul_nonneg (sub_pos.mpr (early.trans ab)).le (zero_lt_one.trans (b bal).2).le) (sq_nonneg _)
  have upper : d.B*initialMass d ≤ leftBudget d := by linarith only [parts,Y,val]
  have posB : 0 < d.B := (node_distances End.left d h).2.1
  have lower := mul_le_mul_of_nonneg_left init posB.le
  have ab : d.A < d.B := lt_add_of_pos_right _ h.horizon
  refine ⟨init,upper,?_⟩
  linarith only [mul_lt_mul_of_pos_right ab (sub_pos.mpr z),lower,upper,
    total_time_budget d h,(budgets_nonneg d h).2,h.horizon]

theorem measured_first_spin (h : Signed d) (lat : AdmissibleLattice d) (bal : d.Balanced)
    (right : 0 < d.rightAxes.length) (aligned : p.A.inv 2 2=0) :
    let P := upperWeight d 0
    let U := leftBudget d-d.B*initialMass d
    d.j1^2 ≤ U*((d.B-p.s)*(P-1)+U) := by
  have n := p.size
  obtain ⟨unit,_,_⟩ := p.units lat aligned
  obtain ⟨lb,_⟩ := extreme_balances d h bal (by omega) right
  obtain ⟨low,up,_⟩ := p.initial_mass_bounds h lat bal right aligned
  have a := p.first_spin_bound h aligned unit lb
  let P := upperWeight d 0
  let U := leftBudget d-d.B*initialMass d
  have positive := (first_pivots_ordered d h lat bal n right).1
  have dp : 0 < 1+initialMass d := by linarith only [low,positive]
  have un : 0 ≤ U := sub_nonneg.mpr up
  have cheap : (P-1)*(U/(1+initialMass d)) ≤ U := by
    rw [←mul_div_assoc,div_le_iff₀ dp]
    have c : P-1 ≤ 1+initialMass d := by dsimp only [P];linarith only [low]
    linarith only [mul_le_mul_of_nonneg_right c un]
  change d.j1^2 ≤ (P-1)*U*(U/(1+initialMass d)+d.B-p.s) at a
  change d.j1^2 ≤ U*((d.B-p.s)*(P-1)+U)
  linarith only [a,mul_le_mul_of_nonneg_left cheap un]

theorem measured_second_spin (h : Signed d) (lat : AdmissibleLattice d) (bal : d.Balanced)
    (right : 0 < d.rightAxes.length) (aligned : p.A.inv 2 2=0)
    (small : (firstInteriorTime d)^2 ≤ 1) :
    d.A*(13*upperWeight d 0/24-2/3) ≤ leftBudget d-|d.j2|+|d.j1| := by
  let P := upperWeight d 0
  let r := upperWeight d 1
  let T := firstInteriorTime d
  let U := axisTimeMass d 2
  let D := 1+initialMass d+r*T^2
  let E₀ := d.B*initialMass d
  have n := p.size
  have al : (rodAt d 1).inv 2 2=0 := p.positions.2.1 ▸ aligned
  obtain ⟨lo,_,mass⟩ := p.initial_mass_bounds h lat bal right aligned
  obtain ⟨ua,uc,_⟩ := p.units lat aligned
  obtain ⟨cu,zLow,zSquare,dom⟩ := p.diagonal_jump h lat bal right aligned small mass
  have base := aligned_two_corner_bounds d h lat bal n right al
  have pLarge := base.2.2.2.2.2 small
  have zEq : firstSpatialJump d=p.z := by simp [firstSpatialJump,(p.local_columns h ua aligned uc).1]
  have angular := base.2.2.1
  rw [zEq] at angular
  have piv := first_pivots_ordered d h lat bal n right
  have rp : 0 < r := (zero_lt_one.trans piv.1).trans piv.2
  obtain ⟨lb,rb⟩ := extreme_balances d h bal (by omega) right
  obtain ⟨lu,ru⟩ := split_lattice_units d lat (by omega) right
  have initial := (split_pressure_squares d h (by omega) right lu ru lb rb).1
  rw [firstDistance,(outer_positions d).1,sub_zero] at initial
  obtain ⟨s0,sd,next,balances⟩ := first_interior_pressure d h lat n
  rw [p.nodes.2] at s0 sd next
  have b1 := (balances bal).1
  rw [←b1,←sq] at next
  have diff := pressure_difference_pos d h s0 sd (zero_lt_one.trans piv.1) mass initial next
  have kernel := p.affine_contraction h ua aligned uc lb b1
  rw [zSquare] at kernel
  have finite := p.second_spin_bound h aligned ua uc cu lb b1
  obtain ⟨un,spin,J⟩ := finite
  rw [zSquare] at J
  have ang : r*(1-|p.z|^2) ≤ P-1 := by
    rw [sq_abs]
    change 1-(P-1)/r ≤ p.z^2 at angular
    have val : (1-p.z^2)*r ≤ P-1 := (le_div_iff₀ rp).mp (by linarith only [angular])
    linarith only [val]
  have part := p.native_mass_two h right
  have early := mul_le_mul_of_nonneg_left lo ((node_distances End.left d h).2.1.le)
  have ab : d.A ≤ d.B := le_add_of_nonneg_right h.horizon.le
  apply SplitPressure.second_axis_spin_deficit (U:=U) (D:=D) (v:=|p.z|) (T:=T) (r:=r)
    (E₀:=E₀) (s:=p.s) (Y:=d.B) (J:=|momentum d p.C|) (sub_pos.mpr sd) ab pLarge rp zLow
  · apply (sq_lt_sq₀ (abs_nonneg _) zero_le_one).mp
    simpa only [sq_abs,one_pow] using dom.trans_le small
  · simpa only [sq_abs] using dom.le
  · exact ang
  · simpa only [sq_abs] using kernel
  · exact diff
  · dsimp only [D];linarith only [lo]
  · exact un
  · change axisTimeMass d 2+E₀+(d.B-p.s)*r*T^2 ≤ leftBudget d
    dsimp only [E₀,r,T];linarith only [part]
  · exact early
  · exact s0.le
  · exact spin
  · exact abs_nonneg _
  · exact J

end Sites
#print axioms Sites.measured_first_spin
#print axioms Sites.measured_second_spin
end
end VacuumBlackHoles.GeneralGram.Indexed.FirstTurn
