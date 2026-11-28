import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The integral horizon-vector obstruction from the two split corner forms. -/
namespace VacuumBlackHoles.Split
noncomputable section

def cornerRemainder (P Q z a : ℝ) := P+a^2-1-(a+z)^2/Q

private def energy (l k z x y : ℝ) := k*x^2-2*x*y*z+l*y^2

private theorem corner_expand (P Q z a : ℝ) (hQ : Q ≠ 0) :
    Q*cornerRemainder P Q z a =
    (P-1)*(Q-1)-z^2+energy (P-1) (Q-1) z a 1 := by
  unfold cornerRemainder energy
  field_simp
  ring

private theorem first_close (l k z x : ℝ) (hl : 0<l) (hk : 0<k)
    (h : energy l k z x 1 * (l*k) < (l+k)*(l*k-z^2)) : |x*k-z|<k := by
  have small : l*(x*k-z)^2 < l*k^2 := by
    unfold energy at h
    nlinarith only [h,mul_nonneg hk.le (sq_nonneg z)]
  exact abs_lt_of_sq_lt_sq ((mul_lt_mul_iff_right₀ hl).mp small) hk.le

private theorem second_close (l k z y : ℝ) (hl : 0<l) (hk : 0<k)
    (h : energy l k z 1 y * (l*k) < (l+k)*(l*k-z^2)) : |y*l-z|<l := by
  apply first_close k l z y hk hl
  convert h using 1 <;> (try unfold energy) <;> ring

private theorem separate_unit (a b : ℤ) (k z : ℝ) (hk : 0<k)
    (ca : |(a:ℝ)*k-z|<k) (cb : |(b:ℝ)*k-z|<k) : |a-b|<2 := by
  have U := abs_lt.mp ca
  have V := abs_lt.mp cb
  have lo : -2 < (a:ℝ)-b :=
    (mul_lt_mul_iff_left₀ hk).mp (by nlinarith only [U.1,V.2])
  have hi : (a:ℝ)-b < 2 :=
    (mul_lt_mul_iff_left₀ hk).mp (by nlinarith only [U.2,V.1])
  exact_mod_cast (abs_lt.mpr ⟨lo,hi⟩)

private theorem far_axis (a : ℤ) (k z : ℝ) (hk : 0<k)
    (large : 2≤|a|) (close : |(a:ℝ)*k-z|<k) : k < |z| := by
  have q : (2:ℝ) ≤ |(a:ℝ)| := by exact_mod_cast large
  have tri : |(a:ℝ)*k| ≤ |(a:ℝ)*k-z|+|z| := by
    simpa using abs_add_le ((a:ℝ)*k-z) z
  rw [abs_mul,abs_of_pos hk] at tri
  nlinarith only [tri,close,mul_le_mul_of_nonneg_right q hk.le]

private theorem lattice_positive (a b : ℤ) (l k z : ℝ) (hl : 0<l) (hk : 0<k)
    (det : 0<l*k-z^2)
    (ha : energy l k z a 1*(l*k)<(l+k)*(l*k-z^2))
    (hb : energy l k z 1 b*(l*k)<(l+k)*(l*k-z^2)) : |1-a*b|≤1 := by
  have ca := first_close l k z a hl hk ha
  have cb := second_close l k z b hl hk hb
  by_cases az : a=0
  · simp [az]
  by_cases bz : b=0
  · simp [bz]
  by_cases bu : b=1 ∨ b= -1
  · rcases bu with rfl|rfl
    · have close : |(1:ℝ)*k-z|<k := first_close l k z 1 hl hk (by simpa using hb)
      have h := separate_unit a 1 k z hk ca (by simpa using close)
      rw [mul_one,abs_sub_comm]
      omega
    · have close : |(-1:ℝ)*k-z|<k := first_close l k z (-1) hl hk (by
        simpa [energy] using hb)
      have h := separate_unit a (-1) k z hk ca (by simpa using close)
      simp only [mul_neg_one,sub_neg_eq_add,add_comm 1 a] at *
      omega
  by_cases au : a=1 ∨ a= -1
  · rcases au with rfl|rfl
    · have close : |(1:ℝ)*l-z|<l := second_close l k z 1 hl hk (by simpa using ha)
      have h := separate_unit b 1 l z hl cb (by simpa using close)
      rw [one_mul,abs_sub_comm]
      omega
    · have close : |(-1:ℝ)*l-z|<l := second_close l k z (-1) hl hk (by
        simpa [energy] using ha)
      have h := separate_unit b (-1) l z hl cb (by simpa using close)
      simp only [neg_one_mul,sub_neg_eq_add,add_comm 1 b] at *
      omega
  have big (x : ℤ) (zx : x≠0) (ux : ¬(x=1 ∨ x= -1)) : 2≤|x| := by
    by_cases sx : x<0
    · rw [abs_of_neg sx]; omega
    · rw [abs_of_nonneg (by omega : 0≤x)]; omega
  have ksmall := far_axis a k z hk (big a az au) ca
  have lsmall := far_axis b l z hl (big b bz bu) cb
  have bad := mul_lt_mul_of_pos_right lsmall hk
  have bad' := mul_lt_mul_of_pos_left ksmall (lt_trans hl lsmall)
  nlinarith only [det,bad,bad',sq_abs z]

private theorem energy_bound (P Q z a β : ℝ) (hP : 1<P) (hQ : 1<Q)
    (det : 0<(P-1)*(Q-1)-z^2) (bound : β^2<1+1/(Q-1))
    (eq : (1+P*β^2)*((P-1)*(Q-1)-z^2)=P*Q*cornerRemainder P Q z a) :
    energy (P-1) (Q-1) z a 1*((P-1)*(Q-1))<
      ((P-1)+(Q-1))*((P-1)*(Q-1)-z^2) := by
  have hP0 : 0<P := by linarith
  have hQ0 : 0<Q := by linarith
  have hp : 0<P-1 := by linarith
  have hq : 0<Q-1 := by linarith
  rw [mul_assoc,corner_expand _ _ _ _ hQ0.ne'] at eq
  have value : energy (P-1) (Q-1) z a 1/((P-1)*(Q-1)-z^2) = β^2-1+1/P := by
    field_simp [det.ne',hP0.ne']
    linear_combination -eq
  have hp' : 1/P<1/(P-1) := one_div_lt_one_div_of_lt hp (by linarith)
  have frac : energy (P-1) (Q-1) z a 1/((P-1)*(Q-1)-z^2) <
      ((P-1)+(Q-1))/((P-1)*(Q-1)) := by
    have split : ((P-1)+(Q-1))/((P-1)*(Q-1))=1/(P-1)+1/(Q-1) := by
      field_simp; ring
    rw [value,split]
    linarith
  exact (div_lt_div_iff₀ det (mul_pos hp hq)).mp frac

/-- Two strict time bounds and the two split spatial determinant identities force
the absolute value of the horizon lattice determinant to be at most one. -/
theorem lattice_index (a b : ℤ) (P Q z β α : ℝ) (hP : 1<P) (hQ : 1<Q)
    (bL : β^2<1+1/(Q-1)) (bR : α^2<1+1/(P-1))
    (tL : 0≤cornerRemainder P Q z a)
    (eL : (1+P*β^2)*((P-1)*(Q-1)-z^2)=P*Q*cornerRemainder P Q z a)
    (eR : (1+Q*α^2)*((Q-1)*(P-1)-z^2)=Q*P*cornerRemainder Q P z b) :
    |1-a*b|≤1 := by
  have hp : 0<P-1 := by linarith
  have hq : 0<Q-1 := by linarith
  have hP0 : 0<P := by linarith
  have hQ0 : 0<Q := by linarith
  have nonneg : 0≤(P-1)*(Q-1)-z^2 := by
    apply nonneg_of_mul_nonneg_right (a:=1+P*β^2)
    · rw [eL]
      positivity
    · positivity
  rcases nonneg.eq_or_lt with zero|pos
  · have dz : (P-1)*(Q-1)-z^2=0 := zero.symm
    have dz' : (Q-1)*(P-1)-z^2=0 := by rwa [mul_comm]
    rw [dz,mul_zero,mul_assoc,corner_expand _ _ _ _ hQ0.ne',dz,zero_add] at eL
    rw [dz',mul_zero,mul_assoc,corner_expand _ _ _ _ hP0.ne',dz',zero_add] at eR
    have ea : energy (P-1) (Q-1) z a 1=0 := (mul_eq_zero.mp eL.symm).resolve_left hP0.ne'
    have eb : energy (Q-1) (P-1) z b 1=0 := (mul_eq_zero.mp eR.symm).resolve_left hQ0.ne'
    unfold energy at ea eb
    have xa : ((Q-1)*a-z)^2=0 := by linear_combination (Q-1)*ea-dz
    have xb : ((P-1)*b-z)^2=0 := by linear_combination (P-1)*eb-dz
    have za : (Q-1)*a=z := by nlinarith [sq_eq_zero_iff.mp xa]
    have zb : (P-1)*b=z := by nlinarith [sq_eq_zero_iff.mp xb]
    have xy : ((a:ℝ)*b-1)*((P-1)*(Q-1))=0 := by
      linear_combination ((P-1)*b)*za+z*zb-dz
    have ab : a*b=1 := by exact_mod_cast sub_eq_zero.mp ((mul_eq_zero.mp xy).resolve_right (mul_pos hp hq).ne')
    simp [ab]
  · apply lattice_positive a b (P-1) (Q-1) z hp hq pos
    · exact energy_bound P Q z a β hP hQ pos bL eL
    · have rev := energy_bound Q P z b α hQ hP (by rwa [mul_comm]) bR eR
      convert rev using 1 <;> (try unfold energy) <;> ring

#print axioms lattice_index
end
end VacuumBlackHoles.Split
