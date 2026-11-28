import VacuumBlackHoles.RingFirstTimePolynomial
import Mathlib.Analysis.Real.Sqrt

/-! Scalar comparison of the larger and smaller measured spins at the
first interior and opposite terminal ordinary corners. -/
namespace VacuumBlackHoles.RingFirstTime
noncomputable section

/-- The two pressure fractions, the two signed spin costs and the estimate
at the larger reading are incompatible with the strict physical mass budget.
The smaller reading can occur on either side. -/
theorem measured_first_time_contradiction {M m X Y E lam j : ℝ}
    (mp : 0 < m) (order : m≤M) (xn : 0≤X) (yn : 0≤Y) (en : 0≤E)
    (lh : lam < 1)
    (bigPress : lam*(m+X)<M^2) (smallPress : (1-lam)*(M+Y)<m^2)
    (bigCost : (j-M)^2≤E*Y) (smallCost : (j-m)^2≤E*X)
    (budget : E+X+Y<1-M-m) (shift : M-j<M^2/2) : False := by
  let t := m/M
  have Mp := mp.trans_le order
  have tp : 0 < t := div_pos mp Mp
  have th : t≤1 := (div_le_one Mp).mpr order
  have expr : m=t*M := (div_mul_cancel₀ m Mp.ne').symm
  have Mh : M<1 := by linarith only [budget,mp,xn,yn,en]
  have mass : E+X+Y < 1-(1+t)*M := by rw [expr] at budget;linarith only [budget]
  have sumlt : (1+t)*M<1 := by linarith only [mass,en,xn,yn]
  have t2 : t^2≤1 := (sq_le_one_iff₀ tp.le).mpr th
  have Kp : 0<1-t^2*M := sub_pos.mpr ((mul_le_of_le_one_left Mp.le t2).trans_lt Mh)
  have frac : 1-lam<t^2*M := by
    apply (mul_lt_mul_iff_left₀ Mp).mp
    have drop := mul_nonneg (sub_nonneg.mpr lh.le) yn
    rw [expr] at smallPress
    nlinarith only [smallPress,drop]
  have upper : (1-t^2*M)*(t*M+X)<M^2 := by
    rw [expr] at bigPress
    exact (mul_lt_mul_of_pos_right (by linarith only [frac] : 1-t^2*M<lam) (by positivity)).trans bigPress
  have positive : t<M*(1+t^3) := by
    apply (mul_lt_mul_iff_left₀ Mp).mp
    nlinarith only [upper,mul_nonneg Kp.le xn]
  have strictT : t<1 := by
    rcases th.lt_or_eq with yes|same
    · exact yes
    · rw [same] at positive sumlt;norm_num at positive sumlt;linarith
  have ab : (M-m)^2≤2*E*(X+Y) := by
    nlinarith only [bigCost,smallCost,sq_nonneg ((j-M)+(j-m))]
  have md : 0≤M-m := sub_nonneg.mpr order
  have total : 0≤E+X+Y := by positivity
  have scaled : (141/100)*(M-m)≤E+X+Y := by
    apply (sq_le_sq₀ (mul_nonneg (by norm_num) md) total).mp
    nlinarith only [ab,sq_nonneg (E-X-Y),sq_nonneg (M-m)]
  rw [expr] at scaled
  have cv : (1+t+(141/100)*(1-t))*M<1 := by linarith only [scaled,mass]
  have cf : 0<1+t+(141/100)*(1-t) := by linarith only [tp,th]
  have pc := mul_lt_mul_of_pos_left positive cf
  have cm := mul_lt_mul_of_pos_right cv (by positivity : 0<1+t^3)
  have ratio : 0<(1-t)*(1-t^2-(141/100)*t) := by nlinarith only [pc,cm]
  have ri := pos_of_mul_pos_right ratio (sub_pos.mpr strictT).le
  have bound : t<13/25 := by
    by_contra! large
    have a := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤13/25) large 2
    nlinarith only [ri,a,large]
  have factor : 0<1-t-M/2 := by
    have tp2 := pow_le_pow_left₀ tp.le bound.le 2
    have hh : 0<(1+t)*(1-t-M/2) := by nlinarith only [sumlt,tp2]
    exact pos_of_mul_pos_right hh (by linarith only [tp])
  have clos : M*(1-t-M/2)<j-m := by rw [expr];linarith only [shift]
  have gap := (sq_lt_sq₀ (mul_nonneg Mp.le factor.le) ((mul_pos Mp factor).trans clos).le).mpr clos
  have ecap : E≤1-(1+t)*M := by linarith only [mass,xn,yn]
  have aff := mul_le_mul_of_nonneg_right ecap xn
  have inc := mul_lt_mul_of_pos_right (gap.trans_le (smallCost.trans aff)) Kp
  have wupper : X*(1-t^2*M)<M*(M*(1+t^3)-t) := by linarith only [upper]
  have opt := mul_lt_mul_of_pos_left wupper (sub_pos.mpr sumlt)
  have neg : M*deficit M t<0 := by unfold deficit;nlinarith only [inc,opt]
  exact neg.not_ge (mul_nonneg Mp.le (first_time_deficit Mp.le Mh tp.le bound))

#print axioms measured_first_time_contradiction
end
end VacuumBlackHoles.RingFirstTime
