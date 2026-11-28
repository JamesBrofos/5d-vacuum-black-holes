import VacuumBlackHoles.RingFirstTurnRows
import VacuumBlackHoles.RingNativeTimePartitions

/-! The two smaller-side pressures as evaluations of one finite positive
measure. The residue at the upper horizon endpoint is included. -/
namespace VacuumBlackHoles.GeneralGram.Indexed.FirstTurn
noncomputable section
open SameSide GeneralTransfer Spin Finset

def oppositeMass (d : GeneralTransfer.Data) (y : ℝ) := (y-d.A)*leftPressureWeight d y

theorem opposite_mass_nonneg (d : GeneralTransfer.Data) (h : Signed d) {y : ℝ}
    (hy : y ∈ rightTimeNodes d) : 0 ≤ oppositeMass d y :=
  mul_nonneg ((weight_distances d).2 _ hy) ((pressure_weights_nonneg d h).2 _ hy)

/-- The unweighted numerator of the Stieltjes form of the ordinary pressure. -/
theorem pressure_read (d : GeneralTransfer.Data) {x : ℝ} (early : x < d.A) :
    (d.A-x)*leftPressure d (d.A-x) =
      (d.A-x)+1+∑ y ∈ rightTimeNodes d, oppositeMass d y/(y-x) := by
  unfold leftPressure pressureSum
  rw [mul_add,mul_add,mul_sum]
  have each (y : ℝ) (hy : y∈rightTimeNodes d) :
      (d.A-x)*(leftPressureWeight d y*(y-d.A)/((d.A-x)*(d.A-x+(y-d.A))))=
        oppositeMass d y/(y-x) := by
    have pos := early.trans (mem_filter.mp hy).2
    rw [show d.A-x+(y-d.A)=y-x by ring]
    unfold oppositeMass
    field_simp [(sub_pos.mpr early).ne',(sub_pos.mpr pos).ne']
  rw [sum_congr rfl each]
  field_simp [(sub_pos.mpr early).ne']

theorem pressure_difference (d : GeneralTransfer.Data) {s P r : ℝ} (s0 : 0 < s) (sd : s < d.A)
    (head : P^2=leftPressure d d.A) (next : r^2=leftPressure d (d.A-s)) :
    P*(P*d.A*d.B-s^2)-r^2*(d.A-s)*(d.B-s) =
      s*(1+d.B+(d.A-s)-P*s+∑ y ∈ rightTimeNodes d,oppositeMass d y*(y-d.B)/(y*(y-s))) := by
  have p0 := pressure_read d (s0.trans sd)
  simp only [sub_zero,←head] at p0
  have p1 := pressure_read d sd
  rw [←next] at p1
  have gap : d.B*(∑ y ∈ rightTimeNodes d,oppositeMass d y/y)-
      (d.B-s)*(∑ y ∈ rightTimeNodes d,oppositeMass d y/(y-s)) =
      s*(∑ y ∈ rightTimeNodes d,oppositeMass d y*(y-d.B)/(y*(y-s))) := by
    rw [mul_sum,mul_sum,mul_sum,←sum_sub_distrib]
    apply sum_congr rfl
    intro y hy
    have sp := sd.trans (mem_filter.mp hy).2
    field_simp [(s0.trans sp).ne',(sub_pos.mpr sp).ne']; ring
  linear_combination d.B*p0-(d.B-s)*p1+gap

theorem pressure_difference_pos (d : GeneralTransfer.Data) (h : Signed d) {s P r : ℝ}
    (s0 : 0 < s) (sd : s < d.A) (pp : 0 < P) (mass : d.A*(P-1) < 1)
    (head : P^2=leftPressure d d.A) (next : r^2=leftPressure d (d.A-s)) :
    r^2*(d.A-s)*(d.B-s) < P*(P*d.A*d.B-s^2) := by
  apply sub_pos.mp
  rw [pressure_difference d s0 sd head next]
  apply mul_pos s0
  have sum : 0 ≤ ∑ y ∈ rightTimeNodes d,oppositeMass d y*(y-d.B)/(y*(y-s)) := by
    apply sum_nonneg
    intro y hy
    have far := (time_weight_gaps d h).2 y hy
    have yB : d.B ≤ y := by unfold GeneralTransfer.Data.B; linarith only [far]
    have sy := sd.trans (mem_filter.mp hy).2
    exact div_nonneg (mul_nonneg (opposite_mass_nonneg d h hy) (sub_nonneg.mpr yB))
      (mul_nonneg (s0.trans sy).le (sub_pos.mpr sy).le)
  have ab : d.A < d.B := lt_add_of_pos_right _ h.horizon
  linarith only [sd,ab,sum,mass,mul_pos pp (sub_pos.mpr sd)]

#print axioms pressure_difference
#print axioms pressure_difference_pos
end
end VacuumBlackHoles.GeneralGram.Indexed.FirstTurn
