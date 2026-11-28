import BlackLens.RingSplitCappedEndpoint
import Mathlib.Analysis.Real.Sqrt

/-! The coupled two-pressure and repeated-direction spin inequalities are
incompatible, even at a vanishing horizon time reading. -/
namespace BlackLens.RingSplitEllipse
noncomputable section

private theorem unrestricted {a S : ℝ} (lo : 3/8≤a) (hi : a<1) :
    (1-S)*(1+a)^2*(S*(1-a+a^2)-a)≤a*S*(1-a)^2:=by
  let A:=(1+a)^2*(1-a+a^2)
  let B:=(1-a)^2*(a+(1+a)^2)
  let C:=a*(1-a)^2
  have ap : 0<a:=by linarith
  have lead : 0<A:=mul_pos (sq_pos_of_pos (by linarith)) (by nlinarith [sq_nonneg (a-1/2)])
  have minus : a^3-2*a^2-2*a-1<0:=by
    nlinarith only [mul_nonneg (sq_nonneg a) (sub_pos.mpr hi).le,ap,sq_nonneg a]
  have plus : 0<a^3+2*a^2+2*a-1:=by
    have q:=pow_le_pow_left₀ (by norm_num : (0:ℝ)≤3/8) lo 2
    have t:=pow_le_pow_left₀ (by norm_num : (0:ℝ)≤3/8) lo 3
    nlinarith only [q,t,lo]
  have discr : B^2-4*A*C=(1-a)^2*(a^3-2*a^2-2*a-1)*(a^3+2*a^2+2*a-1):=by
    dsimp [A,B,C];ring
  have neg : B^2-4*A*C<0:=by
    rw [discr]
    exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (sq_pos_of_pos (sub_pos.mpr hi)) minus) plus
  have nn : 0≤A*(1-S)^2-B*(1-S)+C:=by
    by_contra! bad
    nlinarith only [mul_neg_of_pos_of_neg lead bad,sq_nonneg (2*A*(1-S)-B),neg]
  dsimp only [A,B,C] at nn
  linarith only [nn]

private theorem ordered_gap {u v x y : ℝ} (up : 0<u) (uv : u<v) (span : u+v<1)
    (xp : 0≤x) (yp : 0≤y) (cap : y≤u)
    (pressure : v*x^2+u*y^2 < v^3+u^3-u*v) :
    (1-u-v)*(x+y)^2≤(v-u)^2:=by
  have vp:=up.trans uv
  have sp : 0<1-u-v:=by linarith
  have vl : v<1:=by linarith
  let a:=u/v
  have ap : 0<a:=div_pos up vp
  have ah : a<1:=(div_lt_one vp).mpr uv
  have ua : u=a*v:=by dsimp [a];field_simp
  by_cases big : 3/8≤a
  · have scalar:=unrestricted (S:=u+v) big ah
    have main : (1-u-v)*(u+v)*(v^3+u^3-u*v) ≤ u*v*(v-u)^2:=by
      have scaled:=mul_le_mul_of_nonneg_right scalar (pow_nonneg vp.le 3)
      rw [ua] at scaled ⊢
      apply (mul_le_mul_iff_right₀ (show 0<(1+a) by linarith)).mp
      linarith only [scaled]
    have cauchy : u*v*(x+y)^2≤(u+v)*(v*x^2+u*y^2):=by
      nlinarith only [sq_nonneg (v*x-u*y)]
    have comp:=mul_le_mul_of_nonneg_left cauchy sp.le
    have pres:=mul_lt_mul_of_pos_left pressure (mul_pos sp (add_pos up vp))
    apply (mul_le_mul_iff_right₀ (mul_pos up vp)).mp
    linarith only [comp,pres,main]
  · have small : a<3/8:=lt_of_not_ge big
    by_cases low : x+y≤(1+a)*u
    · have b : (1+a)*a<1-a:=by
        have bound:=mul_le_mul small.le (add_le_add_right small.le 1) (by positivity : 0≤1+a) (by norm_num : (0:ℝ)≤3/8)
        nlinarith only [bound,small]
      have scaled:=mul_lt_mul_of_pos_right b vp
      have gap : x+y≤v-u:=by rw [ua] at low ⊢;linarith only [low,scaled]
      have dom:=pow_le_pow_left₀ (add_nonneg xp yp) gap 2
      have size : 1-u-v≤1:=by linarith
      exact (mul_le_mul_of_nonneg_right size (sq_nonneg _)).trans (by simpa using dom)
    · have high:=lt_of_not_ge low
      have ease : v*(1+a)*u<(x+y)*v:=by linarith only [mul_lt_mul_of_pos_right high vp]
      have bracket : 0≤v*(2*(x+y)-u-y)-u*(u+y):=by
        have before:=mul_le_mul_of_nonneg_left cap (add_pos up vp).le
        have au:=congrArg (fun t : ℝ=>t*u) ua
        linarith only [ease,before,au]
      have energy:=mul_nonneg (sub_nonneg.mpr cap) bracket
      have lim : (x+y-u)^2<v^2-u:=by
        apply (mul_lt_mul_iff_of_pos_left vp).mp
        linarith only [pressure,energy]
      let c:=Real.sqrt (v^2-u)
      have pos : 0≤v^2-u:=(sq_nonneg _).trans lim.le
      have cs : c^2=v^2-u:=Real.sq_sqrt pos
      have cn : 0≤c:=Real.sqrt_nonneg _
      have cv : c<v:=(sq_lt_sq₀ cn vp.le).mp (by linarith only [cs,up])
      have endpoint:=capped_endpoint (u:=u) vp vl cn cv (by linarith only [cs])
      have sub : 0≤x+y-u:=by linarith only [high,mul_nonneg ap.le up.le]
      have below : x+y-u≤c:=(sq_le_sq₀ sub cn).mp (by linarith only [lim,cs])
      have sum : x+y≤u+c:=by linarith only [below]
      exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (add_nonneg xp yp) sum 2) sp.le).trans endpoint

/-- The endgame for the two pressures is symmetric in the two measured sides. -/
theorem capped_ellipse_impossible {u v x y : ℝ} (up : 0<u) (vp : 0<v) (span : u+v<1)
    (xp : 0≤x) (yp : 0≤y) (xcap : x≤v) (ycap : y≤u)
    (pressure : u*v<v*(v^2-x^2)+u*(u^2-y^2))
    (spin : (v-u)^2<(1-u-v)*(x+y)^2) : False:=by
  rcases lt_trichotomy u v with less|eq|more
  · have cmp:=ordered_gap up less span xp yp ycap (by linarith only [pressure])
    exact spin.not_ge cmp
  · subst v
    have n:=mul_nonneg (sq_nonneg u) (show 0≤1-2*u by linarith only [span])
    nlinarith only [pressure,n,mul_nonneg up.le (sq_nonneg x),mul_nonneg up.le (sq_nonneg y)]
  · have cmp:=ordered_gap vp more (by linarith only [span]) yp xp xcap (by linarith only [pressure])
    linarith only [cmp,spin]

#print axioms capped_ellipse_impossible
end
end BlackLens.RingSplitEllipse
