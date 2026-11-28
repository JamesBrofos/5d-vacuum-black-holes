import VacuumBlackHoles.RingSixSpinBarrier
import Mathlib.Tactic.FieldSimp

/-! Difference of two positive one-sided corner pressures, using the
strict terminal time value. All lengths remain strictly positive. -/
namespace VacuumBlackHoles.SixSpin
noncomputable section

def pressure (h γ s : ℝ) := 1+1/s+γ/(s*(h+s))

theorem pressure_identities (h γ s S r q : ℝ) (hh : 0<h) (hs : 0<s) (seq : s<S)
    (r2 : r^2=pressure h γ s) (q2 : q^2=pressure h γ S) :
    ((h+S)*q)^2-((h+s)*r)^2 =
      (S-s)*(1+(h+S)+(h+s)-h*(h+γ)/(s*S)) ∧
    (r^2-q^2)*s*S*(h+s)*(h+S)=(S-s)*((h+s)*(h+S)+γ*((h+s)+S)) ∧
    (s*r)*((h+s)*r)=s*(h+s)+(h+s)+γ := by
  have sp := hs.trans seq
  have yp := add_pos hh hs
  have zp := add_pos hh sp
  constructor
  · rw [mul_pow,mul_pow,r2,q2,pressure,pressure]
    field_simp [hs.ne',sp.ne',yp.ne',zp.ne']
    ring
  · constructor
    · rw [r2,q2,pressure,pressure]
      field_simp [hs.ne',sp.ne',yp.ne',zp.ne']
      ring
    · rw [show (s*r)*((h+s)*r)=(s*(h+s))*r^2 by ring,r2,pressure]
      field_simp [hs.ne',yp.ne']

theorem pressure_gap (h γ s S r q : ℝ) (hh : 0<h) (hs : 0<s) (seq : s<S)
    (hg : 0≤γ) (hr : 0<r) (hq : 0<q)
    (r2 : r^2=pressure h γ s) (q2 : q^2=pressure h γ S)
    (terminal : h+S<(h+S)*q-(h+s)*r) :
    ((h+S)*(h+s)+γ*((h+s)+S))/(S*(1+(h+S)+(h+s))) < s*(r-q) := by
  obtain ⟨w,rd,_⟩ := pressure_identities h γ s S r q hh hs seq r2 q2
  let Y := h+s
  let Z := h+S
  let F := 1+Z+Y
  let K := Y*Z+γ*(Y+S)
  change (Z*q)^2-(Y*r)^2=(S-s)*(F-h*(h+γ)/(s*S)) at w
  change (r^2-q^2)*s*S*Y*Z=(S-s)*K at rd
  change Z<Z*q-Y*r at terminal
  have Spos := hs.trans seq
  have yp : 0<Y := add_pos hh hs
  have zp : 0<Z := add_pos hh Spos
  have fp : 0<F := by dsimp [F];linarith
  have kp : 0<K := add_pos_of_pos_of_nonneg (mul_pos yp zp) (mul_nonneg hg (add_nonneg yp.le Spos.le))
  have compare := mul_lt_mul_of_pos_right terminal (add_pos (mul_pos zp hq) (mul_pos yp hr))
  have e := mul_nonneg (sub_nonneg.mpr seq.le) (div_nonneg (mul_nonneg hh.le (add_nonneg hh.le hg))
    (mul_nonneg hs.le Spos.le))
  have cross : Z*Y*(q+r)<(S-s)*F := by
    have zyd : Y<Z := by dsimp [Y,Z];linarith
    nlinarith only [compare,w,e,mul_pos (mul_pos zp (sub_pos.mpr zyd)) hq]
  have weighted := mul_lt_mul_of_pos_right cross kp
  rw [mul_comm (h+S) (h+s)]
  change K/(S*F)<s*(r-q)
  apply (div_lt_iff₀ (mul_pos Spos fp)).mpr
  have id : (Y*Z*(r+q))*(s*(r-q))*S=(S-s)*K := by nlinarith only [rd]
  apply lt_of_mul_lt_mul_left (a:=Y*Z*(r+q)) _ (by positivity)
  nlinarith only [weighted,congrArg (fun x : ℝ=>x*F) id]

theorem pressure_gap_strong (h γ s S r q : ℝ) (hh : 0<h) (hs : 0<s) (seq : s<S)
    (hg : 0≤γ) (hr : 0<r) (hq : 0<q)
    (r2 : r^2=pressure h γ s) (q2 : q^2=pressure h γ S)
    (terminal : h+S<(h+S)*q-(h+s)*r) (short : (h+s)*r<1/2)
    (angular : γ<1) (shape : S*(h+S)<s) :
    γ<s*(r-q) ∧ 2*γ<s*r := by
  have diff := pressure_gap h γ s S r q hh hs seq hg hr hq r2 q2 terminal
  have bound : γ<((h+S)*(h+s)+γ*((h+s)+S))/(S*(1+(h+S)+(h+s))) := by
    apply (lt_div_iff₀ (by have t:=hs.trans seq;positivity)).mpr
    have gap : 0< h+S-γ*S := by nlinarith only [hh,mul_pos (hs.trans seq) (sub_pos.mpr angular)]
    nlinarith only [mul_pos (add_pos hh hs) gap,mul_nonneg hg (show 0≤(h+s)-S*(h+S) by linarith)]
  have sr := (pressure_identities h γ s S r q hh hs seq r2 q2).2.2
  have small := mul_lt_mul_of_pos_left short (mul_pos hs hr)
  exact ⟨bound.trans diff,by nlinarith only [sr,small,add_pos hh hs,mul_pos hs (add_pos hh hs)]⟩

#print axioms pressure_gap_strong
end
end VacuumBlackHoles.SixSpin
