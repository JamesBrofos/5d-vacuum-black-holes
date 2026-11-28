import VacuumBlackHoles.LensCoordinates
import Mathlib.Tactic.Linarith

/-! Positivity of the rescaled balance on the two coordinate charts for s = n².
See `notes/all-rods.md` for the polynomial identities and the sharp generic bound. -/

namespace VacuumBlackHoles

open NOneCoordinates

private noncomputable def scaledX (c : NOneCoordinates) (s : ℝ) : ℝ :=
  c.F * c.x - c.w ^ 2 * c.F ^ 2 + s * c.r ^ 2 * (c.w - c.a) ^ 2 +
    c.q * (c.F - c.r - (s - 1) * c.r * (1 - c.F))

private noncomputable def scaledY (c : NOneCoordinates) : ℝ :=
  c.x - c.w * c.W + c.a * c.K

private noncomputable def scaledT (c : NOneCoordinates) (s : ℝ) : ℝ := c.F + s * c.r

private theorem scaledX_zero (c : NOneCoordinates) (s : ℝ) (hc : c.ScaledValid s)
    (hL : c.L ≠ 0) : scaledX c s = 0 := by
  apply (mul_eq_zero.mp ?_).resolve_left hL
  have hJ := hc.rod
  have hE := hc.angular
  have hN := hc.den
  dsimp only [scaledX, F, A, W, K, I, L] at hJ hE hN ⊢
  linear_combination hN - (c.w - c.r * (1 - c.w*c.a) * c.a) * hE +
    (c.x - 2*c.w*(c.w - c.r*(1-c.w*c.a)*c.a) + c.w*c.r*(c.w-c.a-c.q*c.a)) * hJ

private theorem scaled_quadratic (c : NOneCoordinates) (s : ℝ) (hc : c.ScaledValid s) :
    c.r * scaledY c * (scaledY c - c.H) = scaledT c s * c.K ^ 2 := by
  have hJ := hc.rod
  have hE := hc.angular
  calc
    _ = scaledT c s * c.K ^ 2 +
        c.r * c.K * ((c.x - c.w * c.W) * c.b - c.W + c.q * c.a + c.a * c.x - (s - 1) * c.K) +
        c.r * (c.a * c.K - scaledY c) * (c.I - c.x - c.K * (c.a - c.b)) := by
      dsimp only [scaledT, scaledY, F, H, W, K, I, L]
      ring
    _ = _ := by rw [hJ, hE]; ring

private theorem scaled_F_pos (c : NOneCoordinates) (s : ℝ) (hc : c.ScaledValid s) :
    0 < c.F := by
  have hSquare := mul_nonneg hc.r_pos.le (sq_nonneg c.L)
  have hw : 0 < 1 - c.w ^ 2 := by
    have hh := hc.H_pos
    unfold H at hh
    linarith only [hh, hSquare]
  have hF : c.F * (1 - c.w ^ 2) = c.H + c.r * (c.w - c.a) ^ 2 := by
    dsimp only [F, H, L]
    ring
  apply pos_of_mul_pos_left _ hw.le
  rw [hF]
  exact add_pos_of_pos_of_nonneg hc.H_pos (mul_nonneg hc.r_pos.le (sq_nonneg _))

private theorem scaled_generic_relations (c : NOneCoordinates) (s : ℝ) (hc : c.ScaledValid s)
    (hL : c.L ≠ 0) :
    scaledT c s * c.PL = s * c.r * (c.H + c.q) * scaledY c ∧
    c.F * scaledY c = s * c.r * c.q - scaledT c s * (c.F * c.q + c.r * (c.w - c.a) ^ 2) ∧
    c.F * c.scaledC s = (c.H + c.q) * (c.F + c.r * (s - c.F)) := by
  have hX := scaledX_zero c s hc hL
  have hQuad := scaled_quadratic c s hc
  have hPL : c.r * c.PL = c.F * (c.r * (1 - c.w ^ 2 + c.q) * scaledY c + c.K ^ 2) := by
    dsimp only [PL, scaledY, F, H, A, W, K, I, L]
    ring
  have hTotal : c.F * (scaledT c s * (1 - c.w ^ 2 + c.q) + scaledY c - c.H) =
      s * c.r * (c.H + c.q) := by
    calc
      _ = s * c.r * (c.H + c.q) + scaledX c s := by
        dsimp only [scaledX, scaledY, scaledT, F, H, W, K, L]
        ring
      _ = _ := by rw [hX, add_zero]
  refine ⟨?_, ?_, ?_⟩
  · apply mul_left_cancel₀ hc.r_pos.ne'
    linear_combination scaledT c s * hPL + (c.r * scaledY c) * hTotal - c.F * hQuad
  · calc
      _ = s * c.r * c.q - scaledT c s * (c.F * c.q + c.r * (c.w - c.a) ^ 2) +
          scaledX c s := by
        dsimp only [scaledX, scaledY, scaledT, F, W, K, L]
        ring
      _ = _ := by rw [hX, add_zero]
  · calc
      _ = (c.H + c.q) * (c.F + c.r * (s - c.F)) + scaledX c s := by
        dsimp only [scaledC, scaledX, C, A, F, H, W, K, I, L]
        ring
      _ = _ := by rw [hX, add_zero]

private theorem scaled_generic_constraints (c : NOneCoordinates) (s : ℝ) (hs : 0 < s)
    (hc : c.ScaledValid s) (hL : c.L ≠ 0) :
    c.F < 1 ∧ c.F ^ 2 < s * c.r * (1 - c.F) := by
  obtain ⟨hPL, hY, _⟩ := scaled_generic_relations c s hc hL
  have hF := scaled_F_pos c s hc
  have hT : 0 < scaledT c s := add_pos hF (mul_pos hs hc.r_pos)
  have hY_pos : 0 < scaledY c := by
    apply pos_of_mul_pos_right _ (mul_pos (mul_pos hs hc.r_pos) (add_pos hc.H_pos hc.q_pos)).le
    rw [← hPL]
    exact mul_pos hT hc.PL_pos
  have hGap : 0 < (s * c.r - scaledT c s * c.F) * c.q := by
    calc
      0 < c.F * scaledY c + scaledT c s * c.r * (c.w - c.a) ^ 2 :=
        add_pos_of_pos_of_nonneg (mul_pos hF hY_pos)
          (mul_nonneg (mul_pos hT hc.r_pos).le (sq_nonneg _))
      _ = _ := by linear_combination hY
  have hBound : c.F ^ 2 < s * c.r * (1 - c.F) := by
    have h := pos_of_mul_pos_left hGap hc.q_pos.le
    unfold scaledT at h
    linarith only [h]
  have := pos_of_mul_pos_right ((sq_nonneg c.F).trans_lt hBound) (mul_pos hs hc.r_pos).le
  exact ⟨by linarith only [this], hBound⟩

/-- Exact ratio of the balance to the product of lengths on the generic chart. -/
theorem scaledC_generic_ratio (c : NOneCoordinates) (s : ℝ) (hc : c.ScaledValid s)
    (hL : c.L ≠ 0) :
    c.scaledC s / (c.H + c.q) = 1 + c.r * (s / c.F - 1) := by
  have hC := (scaled_generic_relations c s hc hL).2.2
  field_simp [(scaled_F_pos c s hc).ne', (add_pos hc.H_pos hc.q_pos).ne']
  linear_combination hC

private theorem scaledC_exceptional_pos (c : NOneCoordinates) (s : ℝ) (hs : 1 ≤ s)
    (hc : c.ScaledValid s) (hL : c.L = 0) : 0 < c.scaledC s := by
  have hH : c.H = 1 - c.w ^ 2 := by simp [H, hL]
  have hp : 0 < 1 - c.w ^ 2 := hH ▸ hc.H_pos
  have hPL : c.PL = c.F * ((1 - c.w ^ 2 + c.q) * c.x - c.w ^ 2 * (c.H + c.q)) := by
    dsimp only [PL, F, H, A, W, K, I, L]
    ring
  have hProd : c.PL = (c.F * (1 - c.w ^ 2 + c.q)) * (c.x - c.w ^ 2) := by
    rw [hPL, hH]
    ring
  have hx := pos_of_mul_pos_right (hProd ▸ hc.PL_pos)
    (mul_pos (scaled_F_pos c s hc) (add_pos hp hc.q_pos)).le
  let Z := c.a * c.K
  have hK : c.K = -(c.r * (c.H + c.q)) * c.a := by
    rw [hH]
    unfold L at hL
    unfold K
    linear_combination c.r * c.w * hL
  have ha : c.a ≠ 0 := by
    intro hzero
    simp [L, hzero] at hL
  have hZ : Z < 0 := by
    dsimp only [Z]
    rw [hK]
    nlinarith only [mul_pos (mul_pos hc.r_pos (add_pos hc.H_pos hc.q_pos)) (sq_pos_of_ne_zero ha)]
  have hYZ : 0 < scaledY c - Z := by
    have hid : scaledY c - Z = c.x - c.w ^ 2 := by
      simp only [scaledY, Z, W, hL, mul_zero, zero_mul, sub_zero]
      ring
    exact hid ▸ hx
  have hprod : (scaledY c - Z) * (scaledY c + Z - c.H) =
      (s - 1) * c.K ^ 2 - c.q * Z := by
    apply mul_left_cancel₀ hc.r_pos.ne'
    have hquad := scaled_quadratic c s hc
    dsimp only [Z, scaledT, F] at hquad ⊢
    linear_combination hquad + c.K * hK
  have hsum : 0 < scaledY c + Z - c.H := by
    apply pos_of_mul_pos_right _ hYZ.le
    rw [hprod]
    exact sub_pos.mpr ((mul_neg_of_pos_of_neg hc.q_pos hZ).trans_le
      (mul_nonneg (sub_nonneg.mpr hs) (sq_nonneg _)))
  have hY : 0 < scaledY c := by linarith only [hsum, hZ, hc.H_pos]
  have hC : c.scaledC s = scaledY c + (1 - c.w ^ 2) * c.F + c.q * (1 + c.F) +
      (s - 1) * c.r * (1 - c.w ^ 2 + c.q) := by
    dsimp only [scaledC, C, scaledY, H, F, A, W, I, K]
    dsimp only [L] at hL ⊢
    linear_combination c.r ^ 2 * (1 - c.w * c.a) * hL
  rw [hC]
  have hF := scaled_F_pos c s hc
  exact add_pos_of_pos_of_nonneg
    (add_pos (add_pos hY (mul_pos hp hF)) (mul_pos hc.q_pos (add_pos one_pos hF)))
    (mul_nonneg (mul_nonneg (sub_nonneg.mpr hs) hc.r_pos.le) (add_pos hp hc.q_pos).le)

/-- Positivity on both charts for every s ≥ 1, including the unit rod parameters. -/
theorem scaledC_pos_of_one_le (c : NOneCoordinates) (s : ℝ) (hs : 1 ≤ s)
    (hc : c.ScaledValid s) : 0 < c.scaledC s := by
  by_cases hL : c.L = 0
  · exact scaledC_exceptional_pos c s hs hc hL
  · have hF := scaled_F_pos c s hc
    have hs' : 0 < s := by linarith only [hs]
    have hFlt := (scaled_generic_constraints c s hs' hc hL).1
    have hC := (scaled_generic_relations c s hc hL).2.2
    apply pos_of_mul_pos_right _ hF.le
    rw [hC]
    exact mul_pos (add_pos hc.H_pos hc.q_pos)
      (add_pos hF (mul_pos hc.r_pos (by linarith only [hs, hFlt])))

/-- The certificate also applies to the original range s ≥ 2. -/
theorem scaledC_pos (c : NOneCoordinates) (s : ℝ) (hs : 2 ≤ s) (hc : c.ScaledValid s) :
    0 < c.scaledC s :=
  scaledC_pos_of_one_le c s (by linarith only [hs]) hc

private theorem scaled_generic_gap (m F r : ℝ) (hm : 1 ≤ m) (hF : 0 < F) (hFlt : F < 1)
    (hr : 1 - F ≤ r) (hGap : F ^ 2 < m ^ 2 * r * (1 - F)) :
    0 < (m + 1) * r * (m ^ 2 - F) - (m ^ 2 + m - 1) * F := by
  have hm_pos : 0 < m := by linarith only [hm]
  have hm_sq : 1 ≤ m ^ 2 := by nlinarith only [hm, sq_nonneg (m - 1)]
  have hdiff : 0 < m ^ 2 - F := by linarith only [hFlt, hm_sq]
  have hinc : 0 < m + 1 := by linarith only [hm]
  by_cases hlow : (m + 1) * F < m
  · calc
      0 < (m ^ 2 + m - F) * (m - (m + 1) * F) :=
        mul_pos (by linarith only [hdiff, hm_pos]) (sub_pos.mpr hlow)
      _ ≤ _ := by
        nlinarith only [mul_nonneg (mul_nonneg hinc.le (sub_nonneg.mpr hr)) hdiff.le]
  · have hcube : 1 ≤ m ^ 3 := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr hm_sq) hm_pos.le, hm]
    have hfactor : 0 ≤ m ^ 3 + m ^ 2 - m - F := by
      nlinarith only [hcube, mul_nonneg hm_pos.le (sub_nonneg.mpr hm), hFlt]
    have hpos := mul_pos (mul_pos hinc hdiff) (sub_pos.mpr hGap)
    have hnonneg := mul_nonneg (mul_nonneg hF.le (sub_nonneg.mpr (le_of_not_gt hlow))) hfactor
    have h := add_pos_of_pos_of_nonneg hpos hnonneg
    apply pos_of_mul_pos_left _ (mul_pos (sq_pos_of_pos hm_pos) (sub_pos.mpr hFlt)).le
    nlinarith only [h]

/-- For s = m² and m ≥ 1, the generic ratio strictly exceeds the sharp static limit
m(m + 2)/(m + 1). Both denominators have been cleared. -/
theorem scaledC_generic_sharp_bound (c : NOneCoordinates) (m : ℝ) (hm : 1 ≤ m)
    (hc : c.ScaledValid (m ^ 2)) (hL : c.L ≠ 0) :
    m * (m + 2) * (c.H + c.q) < (m + 1) * c.scaledC (m ^ 2) := by
  have hF := scaled_F_pos c (m ^ 2) hc
  have hm_pos : 0 < m := by linarith only [hm]
  obtain ⟨hFlt, hGap⟩ := scaled_generic_constraints c (m^2) (sq_pos_of_pos hm_pos) hc hL
  have hr : 1 - c.F ≤ c.r := by
    unfold F
    nlinarith only [mul_nonneg hc.r_pos.le (sq_nonneg c.a)]
  have h := scaled_generic_gap m c.F c.r hm hF hFlt hr hGap
  have hPos := mul_pos (add_pos hc.H_pos hc.q_pos) h
  have hC := (scaled_generic_relations c (m ^ 2) hc hL).2.2
  apply (mul_lt_mul_iff_right₀ hF).mp
  linear_combination (norm := linarith only [hPos]) -(m + 1) * hC

#print axioms scaledC_generic_sharp_bound
#print axioms scaledC_generic_ratio
#print axioms scaledC_pos_of_one_le
#print axioms scaledC_pos

end VacuumBlackHoles
