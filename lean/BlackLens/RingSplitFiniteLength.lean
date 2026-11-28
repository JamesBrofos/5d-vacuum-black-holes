import BlackLens.RingSplitTimeHorizon
import BlackLens.RingTimePressureCap

/-! The sum of the two finite exterior lengths under just the outer
smoothness and balance conditions of a split native diagram. -/
namespace BlackLens.GeneralGram.Indexed
noncomputable section
open GeneralTransfer

private theorem scalar_length {d e h P Q : ℝ} (pd : 0<d) (pe : 0<e) (ph : 0<h)
    (pgt : 1<P) (qgt : 1<Q) (pLow : 1+1/d≤P^2) (qLow : 1+1/e≤Q^2)
    (pHigh : P<1+1/d) (qHigh : Q<1+1/e)
    (mass : (h+d)*(P-1+P/(Q-1))+(h+e)*(Q-1+Q/(P-1))≤1-h) :
    d+e<(1-h)/(2*Real.sqrt h) := by
  have lower {p q s : ℝ} (pg : 1<p) (qg : 1<q) (ps : 0<s) (qh : q<1+1/s) :
      p*s < p-1+p/(q-1) := by
    have inverse : q-1<1/s := by linarith only [qh]
    have inv : (q-1)*s<1 := (lt_div_iff₀ ps).mp inverse
    have u : p*s<p/(q-1) := (lt_div_iff₀ (sub_pos.mpr qg)).mpr (by
      nlinarith only [mul_pos (show 0<p by linarith) (sub_pos.mpr inv)])
    linarith only [u,pg]
  have length_factor {p s : ℝ} (pp : 1<p) (ss : 0<s) (lo : 1+1/s≤p^2) :
      2*Real.sqrt h < (h+s)*p := by
    have rs := Real.sq_sqrt ss.le
    have rh := Real.sq_sqrt ph.le
    have px : 0<p := by linarith
    have product := (div_le_iff₀ ss).mp (show 1/s≤p^2-1 by linarith only [lo])
    have big : 1 < Real.sqrt s*p := by
      have sq : 1 < (Real.sqrt s*p)^2 := by rw [mul_pow,rs];nlinarith only [product,ss]
      by_contra! small
      have zero : 0≤Real.sqrt s*p := by positivity
      nlinarith only [sq,mul_nonneg (sub_nonneg.mpr small) (show 0≤1+Real.sqrt s*p by positivity)]
    have amgm : 2*Real.sqrt h*Real.sqrt s≤h+s := by nlinarith only [sq_nonneg (Real.sqrt h-Real.sqrt s),rs,rh]
    have z := mul_lt_mul_of_pos_left big (show 0<2*Real.sqrt h by positivity)
    have y := mul_le_mul_of_nonneg_right amgm px.le
    nlinarith only [z,y]
  have U := mul_lt_mul_of_pos_left (lower pgt qgt pe qHigh) (show 0<h+d by positivity)
  have V := mul_lt_mul_of_pos_left (lower qgt pgt pd pHigh) (show 0<h+e by positivity)
  have dBound := mul_lt_mul_of_pos_right (length_factor pgt pd pLow) pe
  have eBound := mul_lt_mul_of_pos_right (length_factor qgt pe qLow) pd
  apply (lt_div_iff₀ (by positivity : 0<2*Real.sqrt h)).mpr
  nlinarith only [U,V,dBound,eBound,mass]

theorem split_outer_finite_length_bound (d : GeneralTransfer.Data) (h : Signed d)
    (l : 0<d.leftAxes.length) (r : 0<d.rightAxes.length)
    (smoothL : ((rodAt d 1).inv 2 1)^2=1) (smoothR : ((rodAt d (lastRightSite d)).inv 2 2)^2=1)
    (leftBal : upperWeight d 0=lowerWeight d 0)
    (rightBal : upperWeight d (lastRightSite d)=lowerWeight d (lastRightSite d)) :
    firstDistance d+lastDistance d<(1-d.h)/(2*Real.sqrt d.h) := by
  let P := upperWeight d 0
  let Q := lowerWeight d (lastRightSite d)
  let dd := firstDistance d
  let ee := lastDistance d
  obtain ⟨lp,rq,pgt,qgt⟩ := split_pressure_squares d h l r smoothL smoothR leftBal rightBal
  obtain ⟨_,_,xl,xr⟩ := split_locations d h l r
  have pd : 0<dd := sub_pos.mpr xl
  have pe : 0<ee := sub_pos.mpr xr
  have lb := (pressures_lower d h dd pd).2
  have rb := (pressures_lower d h ee pe).1
  have lc := (pressures_lt_square d h dd pd).2
  have rc := (pressures_lt_square d h ee pe).1
  rw [←lp] at lb lc
  rw [←rq] at rb rc
  have ph := h.horizon
  obtain ⟨U,V⟩ := boundary_time_weights d h l r smoothL smoothR leftBal rightBal pgt qgt
  have mass := split_extreme_budget d h l r
  have farL : d.B-(nodeAt d 0).atY=d.h+dd := by dsimp [dd,firstDistance,GeneralTransfer.Data.B];ring
  have farR : (nodeAt d (lastRightSite d)).atY-d.A=d.h+ee := by
    dsimp [ee,lastDistance,GeneralTransfer.Data.B];ring
  rw [farL,farR] at mass
  apply scalar_length pd pe ph pgt qgt lb rb
  · exact (abs_lt_of_sq_lt_sq' lc (by positivity)).2
  · exact (abs_lt_of_sq_lt_sq' rc (by positivity)).2
  · exact (add_le_add (mul_le_mul_of_nonneg_left U (by positivity : 0≤d.h+dd))
      (mul_le_mul_of_nonneg_left V (by positivity : 0≤d.h+ee))).trans mass

#print axioms split_outer_finite_length_bound
end
end BlackLens.GeneralGram.Indexed
