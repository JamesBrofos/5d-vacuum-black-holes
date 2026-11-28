import VacuumBlackHoles.FiveRodSliceSigns

namespace VacuumBlackHoles.FiveRodSlice

set_option maxHeartbeats 0
set_option maxRecDepth 100000

/-- The spatial D gauge after eliminating the common time term and homogenizing lengths. -/
private def homogenizedD (L d e u X t a z : ℝ) : ℝ :=
  (d^2-X*(d+t)) * (a^2*z*(2*d*u+L*d-(d+L)*t)+d*(e-a*u)) +
  a^2*z*L*(X*(2*d^2+2*d*e+e^2-t^2)-d^3+d^2*t)

/-- The corresponding E upper residue after outer balance. -/
private def homogenizedE (d e u X t a b : ℝ) : ℝ :=
  b*d*u + a*b*(u^2+2*(d+e)*u+(d+e)*e-X*(d+e+2*u-t)) - a*(d+e)*(u+e)

private theorem scaleD (L d e u X t a z : ℝ) :
    homogenizedD L (L*d) (L*e) (L*u) (L*X) (L*t) a z = L^4*homogenizedD 1 d e u X t a z := by
  unfold homogenizedD
  ring

private theorem scaleE (L d e u X t a b : ℝ) :
    homogenizedE (L*d) (L*e) (L*u) (L*X) (L*t) a b = L^2*homogenizedE d e u X t a b := by
  unfold homogenizedE
  ring

private theorem clear_polynomials (a b z : ℝ) :
    let Δ := b-a*z+a*z^2
    let L := (1-a^2)*(1-b^2)*Δ
    let D := a^2*(1-b^2)*Δ
    let E := (b^2-a^2)*Δ
    let U := (b^2-a^2)*(1-b)
    homogenizedD L D E U (a*U*z) (E*z) a z =
      a^4*b*(a^2-b^2)*(b-1)^2*(b+1)*Δ^2*polyP a b z ∧
    homogenizedE D E U (a*U*z) (E*z) a b =
      a^2*b*(a^2-b^2)*(b-1)^2*polyQ a b z := by
  dsimp only
  constructor
  · unfold homogenizedD polyP p0 p1 p2 p3 p4 p5 p6
    ring
  · unfold homogenizedE polyQ q0 q1 q2 q3 q4
    ring

private theorem scaled_impossible (d e u X t a b z : ℝ)
    (ha : 0 < a) (hab : a < b) (hb : b < 1)
    (hd : d*(1-a^2)=a^2) (hs : (d+e)*(1-b^2)=b^2)
    (hu : u*(b-a*z+a*z^2)=e*(1-b))
    (hx : X=a*u*z) (ht : t=e*z)
    (hD : homogenizedD 1 d e u X t a z=0) (hE : homogenizedE d e u X t a b=0) : False := by
  let Δ := b-a*z+a*z^2
  let L := (1-a^2)*(1-b^2)*Δ
  have hΔ : 0 < Δ := by
    dsimp [Δ]
    nlinarith only [mul_nonneg ha.le (sq_nonneg (2*z-1)), hab, ha]
  have hda : L*d=a^2*(1-b^2)*Δ := by
    unfold L
    linear_combination (1-b^2)*Δ*hd
  have hee : L*e=(b^2-a^2)*Δ := by
    unfold L
    linear_combination (1-a^2)*Δ*hs - (1-b^2)*Δ*hd
  have huu : L*u=(b^2-a^2)*(1-b) := by
    dsimp only [L, Δ]
    linear_combination (1-a^2)*(1-b^2)*hu +
      (1-b)*(1-a^2)*hs - (1-b)*(1-b^2)*hd
  have hxx : L*X=a*((b^2-a^2)*(1-b))*z := by rw [hx, ← huu]; ring
  have htt : L*t=((b^2-a^2)*Δ)*z := by rw [ht, ← hee]; ring
  have scaledD : homogenizedD L (L*d) (L*e) (L*u) (L*X) (L*t) a z = 0 := by
    rw [scaleD, hD, mul_zero]
  have scaledE : homogenizedE (L*d) (L*e) (L*u) (L*X) (L*t) a b = 0 := by
    rw [scaleE, hE, mul_zero]
  rw [hda, hee, huu, hxx, htt] at scaledD scaledE
  have both := clear_polynomials a b z
  change homogenizedD L _ _ _ _ _ a z = _ ∧ homogenizedE _ _ _ _ _ a b = _ at both
  have eqP := both.1.symm.trans scaledD
  have eqQ := both.2.symm.trans scaledE
  have hb0 := lt_trans ha hab
  have hab2 : a^2-b^2 ≠ 0 := by
    nlinarith only [mul_pos (sub_pos.mpr hab) (add_pos ha hb0)]
  have hb1 : b-1 ≠ 0 := by linarith
  have hbp : b+1 ≠ 0 := by linarith
  apply reduced_impossible a b z ha hab hb
  · apply (mul_eq_zero.mp eqP).resolve_left
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ ha.ne')
      hb0.ne') hab2) (pow_ne_zero _ hb1)) hbp) (pow_ne_zero _ hΔ.ne')
  · apply (mul_eq_zero.mp eqQ).resolve_left
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ ha.ne') hb0.ne') hab2) (pow_ne_zero _ hb1)

/-- The two positive lower endpoint residues fix both square roots without choosing a spin chart. -/
theorem noJointBalance (d e h X t K rDp rEm rEp rRm : ℝ)
    (hd : 0 < d) (he : 0 < e) (hh : 0 < h) (hEm : 0 < rEm) (hRm : 0 < rRm)
    (eqs : SliceEquations d e h X t K rDp rEm rEp rRm) :
    ¬ (rDp+rEm=0 ∧ rEp+rRm=0) := by
  rintro ⟨jointD, jointE⟩
  let a := (2*rEm)⁻¹
  let b := (2*rRm)⁻¹
  let z := t/e
  let u := d+h
  have ha : 0 < a := by dsimp [a]; positivity
  have hb : 0 < b := by dsimp [b]; positivity
  have hu : 0 < u := add_pos hd hh
  have ea : 2*rEm*a=1 := by dsimp [a]; field_simp
  have eb : 2*rRm*b=1 := by dsimp [b]; field_simp
  have ht : t=e*z := by dsimp [z]; field_simp
  have hdlen : a^2*(d+1)=d := by
    have prod := eqs.innerProduct
    have balanced : rDp = -rEm := by linarith
    rw [balanced] at prod
    linear_combination -a^2*prod + d*(2*rEm*a+1)*ea
  have hslen : b^2*(d+e+1)=d+e := by
    have prod := eqs.outerProduct
    have balanced : rEp = -rRm := by linarith
    rw [balanced] at prod
    linear_combination -b^2*prod + (d+e)*(2*rRm*b+1)*eb
  have hab : a < b := by
    have pos : 0 < (b^2-a^2)*((d+1)*(d+e+1)) := by
      have ident : (b^2-a^2)*((d+1)*(d+e+1))=e := by
        linear_combination (d+1)*hslen - (d+e+1)*hdlen
      rw [ident]; exact he
    have hdiff := pos_of_mul_pos_left pos (by positivity : 0 ≤ (d+1)*(d+e+1))
    by_contra! hle
    nlinarith only [hdiff, mul_nonneg (sub_nonneg.mpr hle) (add_pos ha hb).le]
  have hb1 : b < 1 := by
    have pos : 0 < (1-b^2)*(d+e+1) := by nlinarith only [hslen]
    have hlt := pos_of_mul_pos_left pos (by positivity : 0 ≤ d+e+1)
    by_contra! hh'
    nlinarith only [hlt, mul_nonneg (sub_nonneg.mpr hh') (show 0 ≤ b+1 by positivity)]
  have hx : X=a*u*z := by
    apply mul_left_cancel₀ (show (d+1)*e ≠ 0 by positivity)
    calc
      (d+1)*e*X = 2*t*rEm*(d*u) := by dsimp [u]; linear_combination -eqs.gaugeE
      _ = (d+1)*e*(a*u*z) := by
        rw [ht]
        linear_combination -(2*e*z*rEm*u)*hdlen + (d+1)*e*a*u*z*ea
  have outerDiag : e^2+X*(e-t) = b*e*(d+e+h) := by
    apply mul_left_cancel₀ (show b*(d+e+1) ≠ 0 by positivity)
    linear_combination -b*eqs.residueRm + e*(d+e)*(d+e+h)*eb - e*(d+e+h)*hslen
  have huChart : u*(b-a*z+a*z^2)=e*(1-b) := by
    apply mul_left_cancel₀ he.ne'
    rw [hx, ht] at outerDiag
    dsimp [u] at *
    linear_combination -outerDiag
  have hM : a*(X*cornerTerm d h t K) = d*u*(e-a*u) := by
    dsimp [u]
    linear_combination -a*eqs.residueEm + d*e*(d+h)*ea
  have hM' : a^2*z*cornerTerm d h t K = d*(e-a*u) := by
    apply mul_left_cancel₀ hu.ne'
    rw [hx] at hM
    linear_combination hM
  have hD : homogenizedD 1 d e u X t a z = 0 := by
    unfold homogenizedD
    dsimp [u] at hM' ⊢
    unfold cornerTerm at hM'
    linear_combination a^2*z*eqs.gaugeD - (d^2-X*(d+t))*hM'
  have hEp : b*(X*cornerTerm d h t K - X*e*(d+e+2*u-t)+(d+e)*(u+e)^2) =
      e*(d+e)*(u+e) := by
    have balanced : rEp = -rRm := by linarith
    have residue := eqs.residueEp
    rw [balanced] at residue
    dsimp [u]
    linear_combination -b*residue + e*(d+e)*(d+e+h)*eb
  have hE : homogenizedE d e u X t a b=0 := by
    apply mul_left_cancel₀ he.ne'
    unfold homogenizedE
    linear_combination a*hEp - b*hM
  exact scaled_impossible d e u X t a b z ha hab hb1
    (by linear_combination -hdlen) (by linear_combination -hslen) huChart hx ht hD hE

#print axioms noJointBalance

end VacuumBlackHoles.FiveRodSlice
