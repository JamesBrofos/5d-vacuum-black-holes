import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.LinearCombination

/-! Scalar consequences of the signed middle-row and shifted-horizon
identities on the six-rod one-sided ring chart. -/
namespace VacuumBlackHoles.SixSpin
noncomputable section

/-- The prefactor at z=1/2 bounds the completed square throughout the
permitted terminal interval. This factorization avoids differentiating. -/
theorem terminal_factor (C z : ℝ) (hc : 0≤C) (hz : 1/2≤z) :
    (1-z)*(C+z)^2≤z*(C+1/2)^2 := by
  have zz : 0≤z*(2*z-1) := mul_nonneg (by linarith) (by linarith)
  have cert : 0≤(2*z-1)*(4*C^2+4*C*z+z*(2*z-1)) :=
    mul_nonneg (by linarith) (by nlinarith only [sq_nonneg C,mul_nonneg hc (show 0≤z by linarith),zz])
  nlinarith only [cert]

theorem mixed_mass_bound (s S r q v m γ : ℝ) (hs : 0<s) (hS : 0<S) (hr : 0<r)
    (vr : q=v*r) (vv : 2/3<v) (small : S<1/4) (shape : S*v^2≤s*(1+S))
    (sr : 2*γ<s*r) (middle : s*r-S*q*(1-m)<γ/4) : m<8/15 := by
  have vpos : 0<v := by linarith
  have ratio : 7*s<8*S*v*(1-m) := by
    apply lt_of_mul_lt_mul_right (a:=r) (by nlinarith only [sr,middle,show S*q*(1-m)=S*v*(1-m)*r by rw [vr];ring]) hr.le
  have comp := mul_lt_mul_of_pos_right ratio (show 0<1+S by linarith)
  have shape' := mul_le_mul_of_nonneg_left shape (by norm_num : (0:ℝ)≤7)
  have scaled : (S*v)*(7*v)<(S*v)*(8*(1-m)*(1+S)) := by nlinarith only [comp,shape']
  have target := lt_of_mul_lt_mul_left scaled (mul_nonneg hS.le vpos.le)
  have pos : 0<1-m := by by_contra! bad;nlinarith only [ratio,hs,mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (by linarith : 0≤8*S) vpos.le) bad]
  nlinarith only [target,mul_lt_mul_of_pos_left small pos,vv]

theorem middle_barrier (s S r q v z t m γ : ℝ) (hq : 0<q)
    (vr : q=v*r) (shape : S*(1-m)<s*(1+(1-z)*t))
    (difference : γ<s*(r-q)) (middle : s*r-S*q*(1-m)<γ/4) :
    3*γ/4<v*(1-z)*s*r*t := by
  have h := mul_lt_mul_of_pos_right shape hq
  rw [vr] at h middle difference
  nlinarith only [h,middle,difference]

/-- Here L²=(h+γ)/γ and v C²=2m. The two input bounds on ε and on the
shifted horizon row give a strict upper barrier for the very same quantity
that the middle-row inequality bounds below. -/
theorem shifted_barrier (s r t v z m γ ε L C : ℝ)
    (hs : 0<s) (hv : 0<v) (vsmall : v<1) (hz : 1/2≤z) (zsmall : z<1)
    (mass : m<8/15) (gpos : 0<γ) (hc : 0≤C) (size : v*C^2=2*m)
    (eps : γ*(L^2-L)≤ε) (shifted : s*r*t+(s+ε)*z≤γ*L*C) :
    v*(1-z)*s*r*t<3*γ/4 := by
  have zp : 0<z := by linarith
  have factor := terminal_factor C z hc hz
  have vc2 : (v*C)^2≤v*C^2 := by
    nlinarith only [mul_le_mul_of_nonneg_right vsmall.le (mul_nonneg hv.le (sq_nonneg C))]
  have vc : v*C<6/5 := by nlinarith only [vc2,size,mass,sq_nonneg (v*C-6/5)]
  have limit : v*(C+1/2)^2<3 := by nlinarith only [vc,size,mass,vsmall]
  have term := mul_le_mul_of_nonneg_right eps zp.le
  have a : s*r*t≤γ*(L*(C+z)-z*L^2) := by nlinarith only [shifted,term,mul_pos hs zp]
  have square : 4*z*(L*(C+z)-z*L^2)≤(C+z)^2 := by
    nlinarith only [sq_nonneg (2*z*L-C-z)]
  have v1 := mul_nonneg hv.le (show 0≤1-z by linarith)
  have b := mul_le_mul_of_nonneg_left a (mul_nonneg (show 0≤4*z by linarith) v1)
  have c := mul_le_mul_of_nonneg_left square (mul_nonneg gpos.le v1)
  have f := mul_le_mul_of_nonneg_left factor (mul_nonneg gpos.le hv.le)
  have lt := mul_lt_mul_of_pos_left limit (mul_pos gpos zp)
  apply lt_of_mul_lt_mul_left (a:=4*z) _ (by linarith : 0≤4*z)
  nlinarith only [b,c,f,lt]

#print axioms shifted_barrier
#print axioms middle_barrier
#print axioms mixed_mass_bound
end
end VacuumBlackHoles.SixSpin
