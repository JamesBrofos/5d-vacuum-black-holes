import VacuumBlackHoles.RingReturnSpinCosts
import VacuumBlackHoles.RingFirstInteriorPressure

/-! Both signed readings of the repeated generator share the native
outermost left time mass. Zero tail masses are allowed. -/
namespace VacuumBlackHoles.GeneralGram.Indexed.SpatialPeriod
noncomputable section
open GeneralTransfer SameSide Spin ProjectedSpin

theorem measured_spin_differences (d : GeneralTransfer.Data) (h : Signed d) (lat : AdmissibleLattice d)
    (bal : d.Balanced) (left : 2≤d.leftAxes.length) (right : 0 < d.rightAxes.length)
    (smaller : upperWeight d 0 ≤ lowerWeight d (lastRightSite d)) (aligned : (rodAt d 1).inv 2 2=0) :
    let E₀ := d.B*initialMass d
    0≤firstTailMass d ∧ 0≤terminalTailMass d ∧ 0 < E₀ ∧
    (d.j1-firstSpinReading d)^2 ≤ firstTailMass d*E₀ ∧
    (d.j1-terminalSpinReading d)^2 ≤ terminalTailMass d*E₀ := by
  have lu := left_lattice_unit d lat (by omega)
  have lb := (extreme_balances d h bal (by omega) right).1
  have inner := ((first_interior_pressure d h lat left).2.2.2 bal).2
  have big : lowerWeight d 0-1 < lowerWeight d (lastRightSite d) := by linarith only [smaller,lb]
  have ab : d.A≤d.B := le_add_of_nonneg_right h.horizon.le
  have charges {y : ℝ} (low : d.A≤y) (high : y≤d.B) :=
    (return_tail_cost d h left right lu aligned inner big low high).trans
      (return_below_initial_mass d h lat bal (by omega) right high)
  obtain ⟨xm,ym,s1,s2⟩ := spin_reading_differences d h left right lu aligned
  have B := charges ab le_rfl
  have A := charges le_rfl ab
  obtain ⟨pc,qc⟩ := tail_costs_nonneg d h ab le_rfl
  have ac := (tail_costs_nonneg d h le_rfl ab).1
  have leftCap : firstTailCost d d.B < d.B*initialMass d := by linarith only [B,qc]
  have rightCap : terminalTailCost d d.A < d.B*initialMass d := by linarith only [A,ac]
  exact ⟨xm,ym,pc.trans_lt leftCap,s1.trans (mul_le_mul_of_nonneg_left leftCap.le xm),
    s2.trans (mul_le_mul_of_nonneg_left rightCap.le ym)⟩

/-- Triangle and one-sided costs for the absolute values of the two native
readings. The unequal-reading hypothesis makes the distance gap strict even
when one or both horizon time readings vanish. -/
theorem absolute_spin_comparison {j a b X Y E C : ℝ} (x : 0≤X) (y : 0≤Y) (e : 0≤E) (strict : E<C)
    (left : (j-a)^2≤Y*E) (right : (j-b)^2≤X*E) :
    (|j|-|a|)^2≤C*Y ∧
    (|b|≠|a| → (|b|-|a|)^2 < C*(Real.sqrt X+Real.sqrt Y)^2) := by
  have half (v M : ℝ) (mn : 0≤M) (bd : (j-v)^2≤M*E) : |j-v|≤Real.sqrt M*Real.sqrt E := by
    apply (sq_le_sq₀ (abs_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).mp
    simpa only [sq_abs,mul_pow,Real.sq_sqrt mn,Real.sq_sqrt e] using bd
  have shr := pow_le_pow_left₀ (abs_nonneg _) (abs_abs_sub_abs_le_abs_sub j a) 2
  simp only [sq_abs] at shr
  refine ⟨shr.trans (left.trans (by simpa [mul_comm] using mul_le_mul_of_nonneg_left strict.le y)),?_⟩
  intro diff
  have absolute := (abs_abs_sub_abs_le_abs_sub b a).trans (abs_sub_le b j a)
  rw [abs_sub_comm b j] at absolute
  have dist := absolute.trans (add_le_add (half _ _ x right) (half _ _ y left))
  rw [←add_mul] at dist
  have pos : 0 < (Real.sqrt X+Real.sqrt Y)^2 := by
    apply sq_pos_of_ne_zero
    intro zero
    rw [zero,zero_mul] at dist
    exact diff (sub_eq_zero.mp (abs_nonpos_iff.mp dist))
  have squared := pow_le_pow_left₀ (abs_nonneg _) dist 2
  rw [sq_abs,mul_pow,Real.sq_sqrt e] at squared
  exact squared.trans_lt (by simpa only [mul_comm] using mul_lt_mul_of_pos_left strict pos)

#print axioms measured_spin_differences
#print axioms absolute_spin_comparison
end
end VacuumBlackHoles.GeneralGram.Indexed.SpatialPeriod
