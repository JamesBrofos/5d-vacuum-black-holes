import VacuumBlackHoles.FiveRodSliceElimination

namespace VacuumBlackHoles.FiveRodSlice

set_option maxHeartbeats 0
set_option maxRecDepth 100000

/-- Positive-coefficient form of the last resultant factor on 0 < a < b < 1. -/
private def positiveForm (a da b db : ℝ) : ℝ :=
    192 * a ^ 10 * b ^ 12 +
    768 * a ^ 10 * b ^ 11 * db +
    1296 * a ^ 10 * b ^ 10 * db ^ 2 +
    1152 * a ^ 10 * b ^ 9 * db ^ 3 +
    564 * a ^ 10 * b ^ 8 * db ^ 4 +
    144 * a ^ 10 * b ^ 7 * db ^ 5 +
    15 * a ^ 10 * b ^ 6 * db ^ 6 +
    1152 * a ^ 9 * da * b ^ 12 +
    5184 * a ^ 9 * da * b ^ 11 * db +
    9728 * a ^ 9 * da * b ^ 10 * db ^ 2 +
    9760 * a ^ 9 * da * b ^ 9 * db ^ 3 +
    5608 * a ^ 9 * da * b ^ 8 * db ^ 4 +
    1828 * a ^ 9 * da * b ^ 7 * db ^ 5 +
    308 * a ^ 9 * da * b ^ 6 * db ^ 6 +
    20 * a ^ 9 * da * b ^ 5 * db ^ 7 +
    3264 * a ^ 8 * da ^ 2 * b ^ 12 +
    16000 * a ^ 8 * da ^ 2 * b ^ 11 * db +
    32848 * a ^ 8 * da ^ 2 * b ^ 10 * db ^ 2 +
    36512 * a ^ 8 * da ^ 2 * b ^ 9 * db ^ 3 +
    23716 * a ^ 8 * da ^ 2 * b ^ 8 * db ^ 4 +
    9008 * a ^ 8 * da ^ 2 * b ^ 7 * db ^ 5 +
    1855 * a ^ 8 * da ^ 2 * b ^ 6 * db ^ 6 +
    160 * a ^ 8 * da ^ 2 * b ^ 5 * db ^ 7 +
    5696 * a ^ 7 * da ^ 3 * b ^ 12 +
    29920 * a ^ 7 * da ^ 3 * b ^ 11 * db +
    66288 * a ^ 7 * da ^ 3 * b ^ 10 * db ^ 2 +
    80296 * a ^ 7 * da ^ 3 * b ^ 9 * db ^ 3 +
    57492 * a ^ 7 * da ^ 3 * b ^ 8 * db ^ 4 +
    24380 * a ^ 7 * da ^ 3 * b ^ 7 * db ^ 5 +
    5685 * a ^ 7 * da ^ 3 * b ^ 6 * db ^ 6 +
    564 * a ^ 7 * da ^ 3 * b ^ 5 * db ^ 7 +
    6736 * a ^ 6 * da ^ 4 * b ^ 12 +
    37536 * a ^ 6 * da ^ 4 * b ^ 11 * db +
    88776 * a ^ 6 * da ^ 4 * b ^ 10 * db ^ 2 +
    115572 * a ^ 6 * da ^ 4 * b ^ 9 * db ^ 3 +
    89521 * a ^ 6 * da ^ 4 * b ^ 8 * db ^ 4 +
    41314 * a ^ 6 * da ^ 4 * b ^ 7 * db ^ 5 +
    10537 * a ^ 6 * da ^ 4 * b ^ 6 * db ^ 6 +
    1148 * a ^ 6 * da ^ 4 * b ^ 5 * db ^ 7 +
    5616 * a ^ 5 * da ^ 5 * b ^ 12 +
    32952 * a ^ 5 * da ^ 5 * b ^ 11 * db +
    82424 * a ^ 5 * da ^ 5 * b ^ 10 * db ^ 2 +
    113962 * a ^ 5 * da ^ 5 * b ^ 9 * db ^ 3 +
    94105 * a ^ 5 * da ^ 5 * b ^ 8 * db ^ 4 +
    46440 * a ^ 5 * da ^ 5 * b ^ 7 * db ^ 5 +
    12693 * a ^ 5 * da ^ 5 * b ^ 6 * db ^ 6 +
    1484 * a ^ 5 * da ^ 5 * b ^ 5 * db ^ 7 +
    3328 * a ^ 4 * da ^ 6 * b ^ 12 +
    20428 * a ^ 4 * da ^ 6 * b ^ 11 * db +
    53592 * a ^ 4 * da ^ 6 * b ^ 10 * db ^ 2 +
    77901 * a ^ 4 * da ^ 6 * b ^ 9 * db ^ 3 +
    67771 * a ^ 4 * da ^ 6 * b ^ 8 * db ^ 4 +
    35295 * a ^ 4 * da ^ 6 * b ^ 7 * db ^ 5 +
    10193 * a ^ 4 * da ^ 6 * b ^ 6 * db ^ 6 +
    1260 * a ^ 4 * da ^ 6 * b ^ 5 * db ^ 7 +
    1376 * a ^ 3 * da ^ 7 * b ^ 12 +
    8780 * a ^ 3 * da ^ 7 * b ^ 11 * db +
    23976 * a ^ 3 * da ^ 7 * b ^ 10 * db ^ 2 +
    36323 * a ^ 3 * da ^ 7 * b ^ 9 * db ^ 3 +
    32973 * a ^ 3 * da ^ 7 * b ^ 8 * db ^ 4 +
    17937 * a ^ 3 * da ^ 7 * b ^ 7 * db ^ 5 +
    5415 * a ^ 3 * da ^ 7 * b ^ 6 * db ^ 6 +
    700 * a ^ 3 * da ^ 7 * b ^ 5 * db ^ 7 +
    376 * a ^ 2 * da ^ 8 * b ^ 12 +
    2479 * a ^ 2 * da ^ 8 * b ^ 11 * db +
    7000 * a ^ 2 * da ^ 8 * b ^ 10 * db ^ 2 +
    10974 * a ^ 2 * da ^ 8 * b ^ 9 * db ^ 3 +
    10316 * a ^ 2 * da ^ 8 * b ^ 8 * db ^ 4 +
    5815 * a ^ 2 * da ^ 8 * b ^ 7 * db ^ 5 +
    1820 * a ^ 2 * da ^ 8 * b ^ 6 * db ^ 6 +
    244 * a ^ 2 * da ^ 8 * b ^ 5 * db ^ 7 +
    60 * a * da ^ 9 * b ^ 12 +
    407 * a * da ^ 9 * b ^ 11 * db +
    1183 * a * da ^ 9 * b ^ 10 * db ^ 2 +
    1910 * a * da ^ 9 * b ^ 9 * db ^ 3 +
    1850 * a * da ^ 9 * b ^ 8 * db ^ 4 +
    1075 * a * da ^ 9 * b ^ 7 * db ^ 5 +
    347 * a * da ^ 9 * b ^ 6 * db ^ 6 +
    48 * a * da ^ 9 * b ^ 5 * db ^ 7 +
    4 * da ^ 10 * b ^ 12 +
    28 * da ^ 10 * b ^ 11 * db +
    84 * da ^ 10 * b ^ 10 * db ^ 2 +
    140 * da ^ 10 * b ^ 9 * db ^ 3 +
    140 * da ^ 10 * b ^ 8 * db ^ 4 +
    84 * da ^ 10 * b ^ 7 * db ^ 5 +
    28 * da ^ 10 * b ^ 6 * db ^ 6 +
    4 * da ^ 10 * b ^ 5 * db ^ 7

private theorem wFactor_pos (a b : ℝ) (ha : 0 < a) (hab : a < b) (hb : b < 1) :
    0 < wFactor a b := by
  have hda : 0 < b - a := sub_pos.mpr hab
  have hdb : 0 < 1 - b := sub_pos.mpr hb
  have hp : 0 < b := lt_trans ha hab
  have id : b ^ 10 * wFactor a b = positiveForm a (b-a) b (1-b) := by
    unfold wFactor positiveForm
    ring
  have h : 0 < positiveForm a (b-a) b (1-b) := by unfold positiveForm; positivity
  rw [← id] at h
  exact pos_of_mul_pos_right h (by positivity : 0 ≤ b ^ 10)

private theorem vFactor_ne (a b : ℝ) (ha : 0 < a) (ha' : a < 1) : vFactor a b ≠ 0 := by
  intro hzero
  let A := -(3*a^3 + a^2 + 4*a + 1)
  let B := a^5 + 11*a^3 + 4*a^2 + 2*a
  have ident :
      4 * A * vFactor a b = (2*A*b^2+B)^2 - a^3*(a-4)*(a^2-1)^2*(a+2)^2 := by
    unfold A B vFactor
    ring
  have ha1 : a ^ 2 < 1 := by nlinarith only [mul_pos (sub_pos.mpr ha') (show 0 < 1 + a by linarith)]
  have ha2 : a ^ 2 - 1 ≠ 0 := by linarith
  have neg : a^3*(a-4)*(a^2-1)^2*(a+2)^2 < 0 := by
    have hlt : a - 4 < 0 := by linarith
    exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by positivity) hlt)
      (sq_pos_of_ne_zero ha2)) (by positivity)
  rw [hzero, mul_zero] at ident
  linarith only [ident, neg, sq_nonneg (2*A*b^2+B)]

theorem reduced_impossible (a b z : ℝ) (ha : 0 < a) (hab : a < b) (hb : b < 1)
    (hP : polyP a b z = 0) (hQ : polyQ a b z = 0) : False := by
  have hb0 : 0 < b := lt_trans ha hab
  have ha1 : a < 1 := lt_trans hab hb
  have ha2 : a^2-1 ≠ 0 := by
    nlinarith only [mul_pos (sub_pos.mpr ha1) (show 0 < 1+a by linarith)]
  have hab2 : a^2-b^2 ≠ 0 := by
    nlinarith only [mul_pos (sub_pos.mpr hab) (add_pos ha hb0)]
  have f1 : 0 < a*b-a+b := by nlinarith only [mul_pos ha hb0, hab]
  have f2 : 0 < 4*a*b-2*a+1 := by
    nlinarith only [sq_nonneg (4*a-1), mul_pos ha (sub_pos.mpr hab)]
  have zero := eliminant_zero a b z hP hQ
  unfold eliminant at zero
  have w := (wFactor_pos a b ha hab hb).ne'
  have v := vFactor_ne a b ha ha1
  have b1 : b-1 ≠ 0 := by linarith
  have bp : b+1 ≠ 0 := by linarith
  simp only [mul_eq_zero, pow_eq_zero_iff, OfNat.ofNat_ne_zero, hb0.ne', b1, bp, ha2, hab2,
    f1.ne', f2.ne', v, w, or_false, ne_eq, not_false_eq_true,
    neg_eq_zero] at zero

end VacuumBlackHoles.FiveRodSlice
