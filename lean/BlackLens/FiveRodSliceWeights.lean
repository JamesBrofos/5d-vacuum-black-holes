import BlackLens.FiveRodSliceWitness

/-! Strict bounds for both weights in the winding-one singly spinning corner identity. -/
namespace BlackLens.FiveRod

noncomputable section
open Matrix

private def rightWeight (e X t : ℝ) := e^2 + X*(e-t)

private def weightTerm (u e X t : ℝ) :=
  X*(e-t)^2 + 2*t*u*e + 2*X*u*(e-t) + (t-e)*u^2

/-- The two strict weight signs and the separate upper bounds for the axis potentials. -/
def SliceWeightBounds (p : Data) : Prop :=
  let X := p.lamD+p.f1
  let u := p.lamD+p.h
  0 < p.g1 ∧ p.g1 < p.e ∧ 0 < X ∧ X < u^2/(2*u+p.e-p.g1) ∧
    u^2/(2*u+p.e-p.g1) < u/2 ∧ 0 < X+p.g1

private def dTop (p : Data) (c : Fin 3) :=
  numerator 1 p .D (endpoint p .HD) 2 c

private def outerSkewTop (p : Data) (i : Fin 3) :=
  let R := spectralNumerator 1 p (endpoint p .ER)
  R i 2 - R 2 i

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 32000 in
/-- The integer-polynomial cofactor before imposing the matrix equations. -/
private theorem weight_cofactor (p : Data) (hj : p.j2 = 0) :
    let d := p.lamD
    let e := p.e
    let s := d+e
    let u := d+p.h
    let X := d+p.f1
    let Y := rightWeight e X p.g1
    s*X*Y*dTop p 2 + s^2*d^2*weightTerm u e X p.g1 =
      s*Y*dTop p 1+d^2*(p.j1*outerSkewTop p 0-(s+1)*outerSkewTop p 1) := by
  dsimp only
  simp [dTop, outerSkewTop, numerator, spectralNumerator, adapt, product,
    forward_eq _ hj, backward_eq _ hj, forward, backward, basisInv, frame, winding, FourRod.basisInv,
    FourRod.infinityMatrix, Matrix.mul_apply, Matrix.transpose_apply, Matrix.vecMul_apply_eq_sum,
    Fin.sum_univ_three, endpoint, rightWeight, weightTerm, Data.h, lamH, hj]
  ring

private theorem scalar_bounds (d e h X t rD rE rR : ℝ)
    (hd : 0 < d) (he : 0 < e) (hh : 0 < h) (hrD : 0 < rD) (hrE : 0 < rE) (hrR : 0 < rR)
    (obstruction : 2*h*X*rightWeight e X t*rD+d*weightTerm (d+h) e X t=0)
    (gauge : 2*t*rE*(d*(d+h))=X*(d+1)*e)
    (right : 2*e*(d+e)*(d+e+h)*rR=(d+e+1)*rightWeight e X t) :
    let u := d+h
    0 < t ∧ t < e ∧ 0 < X ∧ X < u^2/(2*u+e-t) ∧ u^2/(2*u+e-t) < u/2 ∧ 0 < X+t := by
  let u := d+h
  have hu : 0 < u := add_pos hd hh
  change 2*h*X*rightWeight e X t*rD+d*weightTerm u e X t=0 at obstruction
  change 2*t*rE*(d*u)=X*(d+1)*e at gauge
  have hY : 0 < rightWeight e X t := pos_of_mul_pos_right
    (right ▸ (show 0 < 2*e*(d+e)*(d+e+h)*rR by positivity)) (by positivity)
  have gauge' : t*(2*rE*d*u)=X*((d+1)*e) := by linear_combination gauge
  have Xpos : 0 < X := by
    by_contra! hX
    have nonpos := mul_nonpos_of_nonpos_of_nonneg hX (show 0 ≤ (d+1)*e by positivity)
    have ht : t ≤ 0 := by
      by_contra! hpos
      exact (not_lt_of_ge nonpos) (gauge' ▸ (show 0 < t*(2*rE*d*u) by positivity))
    have hδ : 0 < e-t := by linarith
    have h1 := mul_nonpos_of_nonpos_of_nonneg hX (sq_nonneg (e-t))
    have h2 := mul_nonpos_of_nonpos_of_nonneg ht (show 0 ≤ 2*u*e by positivity)
    have h3 := mul_nonpos_of_nonpos_of_nonneg hX (show 0 ≤ 2*u*(e-t) by positivity)
    have h4 := mul_neg_of_neg_of_pos (show t-e<0 by linarith) (sq_pos_of_ne_zero hu.ne')
    have hW : weightTerm u e X t < 0 := by
      unfold weightTerm
      nlinarith only [h1,h2,h3,h4]
    have left := mul_nonpos_of_nonpos_of_nonneg hX (show 0 ≤ 2*h*rightWeight e X t*rD by positivity)
    nlinarith only [left, mul_neg_of_pos_of_neg hd hW, obstruction]
  have tpos : 0 < t := pos_of_mul_pos_left
    (gauge' ▸ (show 0 < X*((d+1)*e) by positivity)) (by positivity)
  have hW : weightTerm u e X t < 0 := by
    by_contra! hw
    have left : 0 < 2*h*X*rightWeight e X t*rD := by positivity
    linarith only [mul_nonneg hd.le hw, left, obstruction]
  have hte : t < e := by
    by_contra! hge
    have hn := sub_nonneg.mpr hge
    have middle : 0 < e*(t-e)+rightWeight e X t := by positivity
    have identity : weightTerm u e X t =
        X*(e-t)^2+2*u*(e*(t-e)+rightWeight e X t)+(t-e)*u^2 := by
      unfold weightTerm rightWeight
      ring
    rw [identity] at hW
    have positive : 0 < X*(e-t)^2+2*u*(e*(t-e)+rightWeight e X t)+(t-e)*u^2 := by positivity
    linarith only [hW, positive]
  have hδ := sub_pos.mpr hte
  have ident : weightTerm u e X t = 2*t*u*e-(e-t)*(u^2-X*(2*u+e-t)) := by
    unfold weightTerm
    ring
  rw [ident] at hW
  have strict : 0 < (e-t)*(u^2-X*(2*u+e-t)) := by
    linarith only [hW, show 0 < 2*t*u*e by positivity]
  have hbracket := pos_of_mul_pos_right strict hδ.le
  have hden : 0 < 2*u+e-t := by linarith
  exact ⟨tpos, hte, Xpos, (lt_div_iff₀ hden).2 (by linarith only [hbracket]),
    (div_lt_iff₀ hden).2 (by nlinarith only [mul_pos hu hδ]), add_pos Xpos tpos⟩

/-- Original matrix gauges, last-pole symmetry and three positive axis residues
give strict positivity of both singly spinning corner weights. -/
theorem windingOne_slice_weight_bounds (p : Data) (hj : p.j2 = 0)
    (hd : 0 < p.lamD) (he : 0 < p.e) (hh : 0 < p.h)
    (hrD : 0 < residue 1 p .D .HD) (hrE : 0 < residue 1 p .E .DE)
    (hrR : 0 < residue 1 p .R .ER) (gD : gaugeEntry 1 p .HD 1=0)
    (gE : gaugeEntry 1 p .DE 1=0)
    (s0 : skew 1 p .ER 0 2=0) (s1 : skew 1 p .ER 1 2=0) : SliceWeightBounds p := by
  let d := p.lamD
  let e := p.e
  let s := d+e
  let u := d+p.h
  let X := d+p.f1
  let Y := rightWeight e X p.g1
  have hD0 : dTop p 1=0 := by
    simpa [dTop, gaugeEntry, entry, upper, other_ne p hh hd he] using gD
  have hS0 : outerSkewTop p 0=0 := by
    simpa [outerSkewTop, skew, other_ne p hh hd he] using s0
  have hS1 : outerSkewTop p 1=0 := by
    simpa [outerSkewTop, skew, other_ne p hh hd he] using s1
  have raw := weight_cofactor p hj
  change s*X*Y*dTop p 2+s^2*d^2*weightTerm u e X p.g1 =
    s*Y*dTop p 1+d^2*(p.j1*outerSkewTop p 0-(s+1)*outerSkewTop p 1) at raw
  rw [hD0,hS0,hS1] at raw
  have hs : 0 < s := add_pos hd he
  have otherHD : other p .HD (endpoint p .HD) = p.h*d*s := by dsimp [other, endpoint, d, s, e]; ring
  have diag : 2*(p.h*d*s)*residue 1 p .D .HD = dTop p 2 := by
    change 2*(p.h*d*s)*(dTop p 2/(2*other p .HD (endpoint p .HD))) = _
    rw [otherHD]
    field_simp [hh.ne', show d ≠ 0 from hd.ne', hs.ne']
  have identity : 2*p.h*X*Y*residue 1 p .D .HD + d*weightTerm u e X p.g1=0 := by
    apply mul_left_cancel₀ (show d*s^2 ≠ 0 from mul_ne_zero hd.ne' (pow_ne_zero _ hs.ne'))
    linear_combination raw + s*X*Y*diag
  have eqs := sliceEquations_of_matrices p hj hd he hh gD gE s0 s1
  exact scalar_bounds _ _ _ _ _ _ _ _ hd he hh hrD hrE hrR identity eqs.gaugeE eqs.residueRm

theorem rotatingWitness_weight_bounds : SliceWeightBounds rationalRotatingWitness := by
  obtain ⟨hd,he,hh,_,hj⟩ := rotatingWitness_lengths_spin
  obtain ⟨_,_,_,rD,_,rE,_,rR⟩ := rotatingWitness_endpoint_signs
  obtain ⟨_,_,_,gD,_,gE⟩ := rotatingWitness_gauges
  obtain ⟨_,s0,s1⟩ := rotatingWitness_symmetry .ER
  exact windingOne_slice_weight_bounds _ hj hd he (by rw [hh]; norm_num) rD rE rR gD gE s0 s1

/-- Inserting a zero-length D with zero jumps next to the balanced four-rod ring
makes both weights vanish. The strict weight theorem requires an interior D. -/
theorem balancedRing_collapsed_weights_control :
    let p : Data := ⟨{ balancedRing with lamD := 0, f0 := 0, f1 := 0 },
      balancedRing.lamD, balancedRing.f0, balancedRing.f1⟩
    balance 0 balancedRing = 0 ∧ p.h = 3/7 ∧ p.e = 9/7 ∧ p.lamD = 0 ∧
      p.lamD + p.f1 = 0 ∧ p.g1 = 0 ∧ ¬ SliceWeightBounds p := by
  exact ⟨balancedRing_spec.2, by norm_num [balancedRing, SliceWeightBounds, Data.h, lamH]⟩

#print axioms windingOne_slice_weight_bounds
#print axioms rotatingWitness_weight_bounds
#print axioms balancedRing_collapsed_weights_control

end
end BlackLens.FiveRod
