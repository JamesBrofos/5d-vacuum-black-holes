import BlackLens.FiveRodOpenRodCertificates

/-! The eight endpoint signs supply the eight finite endpoint coefficients;
the two coefficients at infinity equal one. Only the ten middle coefficients
require separate verification. -/
namespace BlackLens.FiveRod.OpenRods
noncomputable section
open Extremal Matrix
open scoped Matrix
set_option maxHeartbeats 0

structure EndpointSigns (n : ℝ) (p : Data) : Prop where
  leftPlus : residue n p .L .LH<0
  horizonMinus : residue n p .H .LH<0
  horizonPlus : 0<residue n p .H .HD
  innerMinus : 0<residue n p .D .HD
  innerPlus : residue n p .D .DE<0
  outerMinus : 0<residue n p .E .DE
  outerPlus : residue n p .E .ER<0
  rightMinus : 0<residue n p .R .ER

/-- A positive lower endpoint residue and a negative upper endpoint residue
have the expected cubic coefficient signs after multiplication by the signed
spectral denominator. -/
theorem certificate_of_middle {n : ℝ} {p : Data} (hh : 0<p.h) (hd : 0<p.lamD) (he : 0<p.e)
    (h : EndpointSigns n p) (mid : ∀ r, 0<weight n p r 1 ∧ 0<weight n p r 2) : certificate n p := by
  have dL : other p .LH (endpoint p .LH)<0 := by
    simp only [other,endpoint,zero_sub]
    exact mul_neg_of_pos_of_neg (mul_pos_of_neg_of_neg (by linarith) (by linarith)) (by linarith)
  have dH : 0<other p .HD (endpoint p .HD) := by
    simp only [other,endpoint,sub_zero]
    exact mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg hh (by linarith)) (by linarith)
  have dD : other p .DE (endpoint p .DE)<0 := by
    simp only [other,endpoint,sub_zero]
    exact mul_neg_of_pos_of_neg (mul_pos (by linarith) (by linarith)) (by linarith)
  have dE : 0<other p .ER (endpoint p .ER) := by
    simp only [other,endpoint,sub_zero]
    exact mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)
  have num (r : Rod) (i : Corner) : cubic (coefficients n p r) (endpoint p i)=
      2*other p i (endpoint p i)*residue n p r i := by
    rw [← diagonal,residue,entry]
    field_simp [other_ne p hh hd he i]
  have left : 0<cubic (coefficients n p .L) (endpoint p .LH) := by
    rw [num]; exact mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg (by norm_num) dL) h.leftPlus
  have h₀ : 0<cubic (coefficients n p .H) (endpoint p .LH) := by
    rw [num]; exact mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg (by norm_num) dL) h.horizonMinus
  have h₁ : 0<cubic (coefficients n p .H) (endpoint p .HD) := by
    rw [num]; exact mul_pos (mul_pos (by norm_num) dH) h.horizonPlus
  have d₀ : 0<cubic (coefficients n p .D) (endpoint p .HD) := by
    rw [num]; exact mul_pos (mul_pos (by norm_num) dH) h.innerMinus
  have d₁ : 0<cubic (coefficients n p .D) (endpoint p .DE) := by
    rw [num]; exact mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg (by norm_num) dD) h.innerPlus
  have e₀ : cubic (coefficients n p .E) (endpoint p .DE)<0 := by
    rw [num]; exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by norm_num) dD) h.outerMinus
  have e₁ : cubic (coefficients n p .E) (endpoint p .ER)<0 := by
    rw [num]; exact mul_neg_of_pos_of_neg (mul_pos (by norm_num) dE) h.outerPlus
  have right : 0<cubic (coefficients n p .R) (endpoint p .ER) := by
    rw [num]; exact mul_pos (mul_pos (by norm_num) dE) h.rightMinus
  intro r i
  fin_cases i
  · cases r
    · simpa [weight,cubic,endpoint] using left
    · simpa [weight,bounded,endpoint] using h₀
    · simpa [weight,bounded,endpoint] using d₀
    · simpa [weight,bounded,endpoint] using e₀
    · exact right
  · exact (mid r).1
  · exact (mid r).2
  · cases r
    · norm_num [weight,coefficients]
    · simpa [weight,bounded,endpoint] using h₁
    · simpa [weight,bounded,endpoint] using d₁
    · simpa [weight,bounded,endpoint] using e₁
    · norm_num [weight,coefficients]

#print axioms certificate_of_middle
end
end BlackLens.FiveRod.OpenRods
