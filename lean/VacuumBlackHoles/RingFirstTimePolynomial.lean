import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Exact eight-box sign calculation for the first interior time ratio
of a split ring, uniform in the numbers of finite axes. -/
namespace VacuumBlackHoles.RingFirstTime
noncomputable section
set_option maxRecDepth 12000
set_option maxHeartbeats 0

def deficit (M t : ℝ):=M*(1-t-M/2)^2*(1-t^2*M)-(1-(1+t)*M)*(M*(1+t^3)-t)

private def chart (a b x : ℝ):=(a+b*x)/(1+x)

private theorem rectangle {M t : ℝ} (a b c d : ℝ)
    (ml : a≤M) (mh : M<b) (tl : c≤t) (th : t<d)
    (sign : ∀x y : ℝ,0≤x→0≤y→0≤deficit (chart a b x) (chart c d y)) : 0≤deficit M t:=by
  have coord (a b z : ℝ) (l : a≤z) (r : z<b) :
      ∃ w : ℝ,0≤w ∧ z=chart a b w:=by
    let w:=(z-a)/(b-z)
    have wn : 0≤w:=div_nonneg (sub_nonneg.mpr l) (sub_pos.mpr r).le
    refine ⟨w,wn,?_⟩
    unfold chart
    apply (eq_div_iff (show 0<1+w by linarith).ne').mpr
    dsimp only [w]
    field_simp [(sub_pos.mpr r).ne'];ring
  obtain ⟨x,xn,xe⟩:=coord a b M ml mh
  obtain ⟨y,yn,ye⟩:=coord c d t tl th
  rw [xe,ye];exact sign x y xn yn

local macro "certify" : tactic => `(tactic|(
  intro x y hx hy
  have xp : 0<1+x:=by linarith
  have yp : 0<1+y:=by linarith
  unfold deficit chart
  field_simp
  ring_nf
  positivity))

theorem first_time_deficit {M t : ℝ} (mn : 0≤M) (mh : M<1) (tn : 0≤t) (th : t<13/25) :
    0≤deficit M t:=by
  by_cases s0 : M<1/2
  · apply rectangle (0) (1/2) (0) (13/25) <;> first | linarith | certify
  · by_cases s1 : t<13/50
    · apply rectangle (1/2) (1) (0) (13/50) <;> first | linarith | certify
    · by_cases s2 : M<3/4
      · by_cases s3 : t<39/100
        · apply rectangle (1/2) (3/4) (13/50) (39/100) <;> first | linarith | certify
        · by_cases s4 : M<5/8
          · by_cases s5 : t<91/200
            · apply rectangle (1/2) (5/8) (39/100) (91/200) <;> first | linarith | certify
            · by_cases s6 : M<9/16
              · apply rectangle (1/2) (9/16) (91/200) (13/25) <;> first | linarith | certify
              · apply rectangle (9/16) (5/8) (91/200) (13/25) <;> first | linarith | certify
          · apply rectangle (5/8) (3/4) (39/100) (13/25) <;> first | linarith | certify
      · apply rectangle (3/4) (1) (13/50) (13/25) <;> first | linarith | certify

/-- The ratio restriction is active. At M=t=3/5 the deficit is negative. -/
theorem first_time_deficit_control : deficit (3/5) (3/5) = -3/6250 := by
  norm_num [deficit]

/-- A point strictly inside the rectangle with both measured readings positive. -/
theorem first_time_deficit_witness :
    (0:ℝ)<1/2 ∧ (1:ℝ)/2<1 ∧ (0:ℝ)<1/3 ∧ (1:ℝ)/3<13/25 ∧
      deficit (1/2) (1/3) = 35/1728 := by
  norm_num [deficit]

#print axioms first_time_deficit_witness
#print axioms first_time_deficit_control
#print axioms first_time_deficit
end
end VacuumBlackHoles.RingFirstTime
