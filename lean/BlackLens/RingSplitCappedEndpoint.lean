import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The endpoint of the capped ellipse. On the cap write u=v²−c² and
t=c/v. The verified two-rectangle polynomial is the signed squared gap. -/
namespace BlackLens.RingSplitEllipse
noncomputable section
set_option maxRecDepth 12000
set_option maxHeartbeats 0

private theorem coord {x : ℝ} (lt : x<1) : x=(x/(1-x))/(1+x/(1-x)):=by
  field_simp [(sub_pos.mpr lt).ne'];ring

private def capPoly (v t : ℝ) : ℝ:=
  (1-v*(1-t^2))^2-(1-v-v^2*(1-t^2))*(t+v*(1-t^2))^2

private theorem cap_poly_nonneg {v t : ℝ} (vp : 0≤v) (vlt : v<1) (tn : 0≤t) (tlt : t<1) :
    0≤capPoly v t:=by
  let y:=t/(1-t)
  have yn : 0≤y:=div_nonneg tn (sub_pos.mpr tlt).le
  have yp : 0<1+y:=by linarith
  have ty : t=y/(1+y):=coord tlt
  by_cases small : 2*v<1
  · let x:=2*v/(1-2*v)
    have xn : 0≤x:=div_nonneg (by positivity) (sub_pos.mpr small).le
    have xp : 0<1+x:=by linarith
    have vx : v=x/(2*(1+x)):=by
      have l : 2*v=x/(1+x):=coord small
      field_simp at l ⊢;linarith only [l]
    rw [vx,ty]
    unfold capPoly
    field_simp
    ring_nf
    positivity
  · let s:=2*v-1
    have sn : 0≤s:=by dsimp [s];linarith
    have sl : s<1:=by dsimp [s];linarith
    let x:=s/(1-s)
    have xn : 0≤x:=div_nonneg sn (sub_pos.mpr sl).le
    have xp : 0<1+x:=by linarith
    have vx : v=(1+2*x)/(2*(1+x)):=by
      have l : s=x/(1+x):=coord sl
      dsimp only [s] at l
      field_simp at l ⊢;linarith only [l]
    rw [vx,ty]
    unfold capPoly
    field_simp
    ring_nf
    positivity

theorem capped_endpoint {v u c : ℝ} (vp : 0<v) (vl : v<1) (cn : 0≤c) (cp : c<v)
    (circle : u=v^2-c^2) : (1-u-v)*(u+c)^2≤(v-u)^2:=by
  let t:=c/v
  have tn : 0≤t:=div_nonneg cn vp.le
  have tl : t<1:=(div_lt_one vp).mpr cp
  have ct : c=v*t:=by dsimp [t];field_simp
  have ut : u=v^2*(1-t^2):=by rw [circle,ct];ring
  have non:=mul_nonneg (sq_nonneg v) (cap_poly_nonneg vp.le vl tn tl)
  rw [ct,ut];unfold capPoly at non
  linarith only [non]

#print axioms capped_endpoint
end
end BlackLens.RingSplitEllipse
