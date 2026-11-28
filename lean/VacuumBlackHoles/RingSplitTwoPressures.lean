import VacuumBlackHoles.RingOuterPressureMeasure
import VacuumBlackHoles.RingTimePressureCap

/-! At two ordinary corners on opposite sides, each pressure retains the
time mass at the opposite horizon endpoint and the mass of the other corner.
Both remaining ordinary chains can have arbitrary lengths. -/
namespace VacuumBlackHoles.GeneralTransfer
noncomputable section
open SameSide Finset

private theorem retain_two (S : Finset ℝ) (w δ : ℝ→ℝ) {s h t a b : ℝ}
    (sp : 0<s) (hp : 0<h) (tp : 0<t) (aS : a∈S) (bS : b∈S) (diff : a≠b)
    (wa : ∀x∈S,0≤w x) (da : ∀x∈S,0≤δ x) (origin : δ a=h) (ordinary : δ b=t) :
    h*w a+(s+h)/(s+t)*(t*w b)<(s+h)^2*pressureSum S w δ s:=by
  let f:=fun x=>w x*δ x/(s*(s+δ x))
  have non (x : ℝ) (hx : x∈S) : 0≤f x:=div_nonneg (mul_nonneg (wa x hx) (da x hx))
    (mul_nonneg sp.le (add_nonneg sp.le (da x hx)))
  have incl : {a,b}⊆S:=by simpa only [insert_subset_iff,singleton_subset_iff] using And.intro aS bS
  have two:=sum_le_sum_of_subset_of_nonneg (f:=f) incl (fun i hi _=>non i hi)
  rw [sum_insert (by simpa using diff),sum_singleton] at two
  let p:=s+h
  have pp : 0<p:=add_pos sp hp
  have st : 0<s+t:=add_pos sp tp
  have first : h*w a≤p^2*f a:=by
    dsimp only [p,f];rw [origin]
    field_simp
    linarith only [mul_nonneg (wa a aS) hp.le]
  have second : p/(s+t)*(t*w b)≤p^2*f b:=by
    dsimp only [p,f];rw [ordinary]
    field_simp
    linarith only [mul_nonneg (wa b bS) hp.le]
  have strict : 0<p^2*(1+1/s):=by positivity
  have scaled:=mul_le_mul_of_nonneg_left two (sq_nonneg p)
  change _<p^2*((1+1/s)+∑x∈S,f x)
  linarith only [first,second,scaled,strict]

/-- The two inequalities use the native left and right time measures before
corner balance. The stronger numerator on the first fraction also retains h. -/
theorem two_measured_pressures (d : Data) (h : Signed d) (x z : ℝ)
    (xn : x∈d.nodes) (zn : z∈d.nodes) (early : x<d.A) (late : d.B<z) :
    let l:=d.A-x
    let e:=z-d.B
    let W:=e+d.h
    let U:=(z-d.A)*leftPressureWeight d z
    let V:=(d.B-x)*rightPressureWeight d x
    d.h*leftPressureWeight d d.B+(l+d.h)/(l+W)*U < (l+d.h)^2*leftPressure d l ∧
    d.h*rightPressureWeight d d.A+W/(l+W)*V < W^2*rightPressure d e:=by
  let l:=d.A-x
  let e:=z-d.B
  let W:=e+d.h
  have gap : d.A<d.B:=lt_add_of_pos_right _ h.horizon
  have an:=(node_parts d h _ _ _ (corners_horizon d)).1
  have cut : d.corners=(d.firstPart++[d.horizonLower])++d.horizonUpper::d.lastPart:=by
    simp [corners_horizon d,afterH_start d]
  have bn:=(node_parts d h _ _ _ cut).1
  have ha : d.A∈leftTimeNodes d:=mem_filter.mpr ⟨an,gap⟩
  have hb : d.B∈rightTimeNodes d:=mem_filter.mpr ⟨bn,gap⟩
  have lx : x∈leftTimeNodes d:=mem_filter.mpr ⟨xn,early.trans gap⟩
  have rz : z∈rightTimeNodes d:=mem_filter.mpr ⟨zn,gap.trans late⟩
  have horiz : d.B-d.A=d.h:=by simp [Data.B]
  have tl : z-d.A=W:=by dsimp [W,e,Data.B];ring
  have tr : d.B-x=l+d.h:=by dsimp [l,Data.B];ring
  have left:=retain_two (rightTimeNodes d) (leftPressureWeight d) (·-d.A)
    (sub_pos.mpr early) h.horizon (sub_pos.mpr (gap.trans late)) hb rz late.ne
    (pressure_weights_nonneg d h).2 (weight_distances d).2 horiz rfl
  have right:=retain_two (leftTimeNodes d) (rightPressureWeight d) (d.B-·)
    (sub_pos.mpr late) h.horizon (sub_pos.mpr (early.trans gap)) ha lx early.ne'
    (pressure_weights_nonneg d h).1 (weight_distances d).1 horiz rfl
  change d.h*_+(l+d.h)/(l+(z-d.A))*_ < (l+d.h)^2*leftPressure d l at left
  change d.h*_+W/(e+(d.B-x))*_ < W^2*rightPressure d e at right
  have denom : e+(d.B-x)=l+W:=by dsimp [l,W,e,Data.B];ring
  simpa only [tl,denom] using And.intro left right

#print axioms two_measured_pressures
end
end VacuumBlackHoles.GeneralTransfer
