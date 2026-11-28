import VacuumBlackHoles.NOneCoordinates
import Mathlib.Tactic.Linarith

/-! The left axis residue and the balance multiplier in the generic n = 1 chart.
See the derivation in https://github.com/JamesBrofos/5d-vacuum-black-holes/blob/research-record/notes/n1-parametrization.md. -/

namespace VacuumBlackHoles

open NOneCoordinates

private noncomputable def chartY (c : NOneCoordinates) : ℝ :=
  c.x - c.w * c.W + c.a * c.K

private noncomputable def chartX (c : NOneCoordinates) : ℝ :=
  c.F * c.x - c.w ^ 2 * c.F ^ 2 + c.r ^ 2 * (c.w - c.a) ^ 2 + c.q * (c.F - c.r)

private theorem chartX_zero (c : NOneCoordinates) (hc : c.Valid) (hL : c.L ≠ 0) :
    chartX c = 0 := by
  apply (mul_eq_zero.mp ?_).resolve_left hL
  calc
    c.L * chartX c =
        ((c.x - c.w * c.A) * (c.x - c.A * (c.a - c.b)) -
          c.x * c.W * (c.w - c.a) + (2 * c.q - c.w * c.K) * c.I - c.q) -
        c.W * ((c.x - c.w * c.W) * c.b - c.W + c.q * c.a + c.a * c.x) +
        (c.x - 2 * c.w * c.W + c.w * c.K) * (c.I - c.x - c.K * (c.a - c.b)) := by
          dsimp only [chartX, F, A, W, K, I, L]
          ring
    _ = 0 := by rw [hc.den, hc.angular, hc.rod]; ring

private theorem chart_quadratic (c : NOneCoordinates) (hc : c.Valid) :
    c.r * chartY c * (chartY c - c.H) = c.P * c.K ^ 2 := by
  apply sub_eq_zero.mp
  calc
    _ = c.r * c.K * ((c.x - c.w * c.W) * c.b - c.W + c.q * c.a + c.a * c.x) +
        c.r * (c.a * c.K - chartY c) * (c.I - c.x - c.K * (c.a - c.b)) := by
          dsimp only [chartY, H, W, K, I, L, P]
          ring
    _ = 0 := by rw [hc.angular, hc.rod]; ring

private theorem generic_relations (c : NOneCoordinates) (hc : c.Valid) (hL : c.L ≠ 0) :
    c.P * c.PL = c.r * (c.H + c.q) * chartY c ∧
    c.F * chartY c = c.r * c.q - c.P * (c.F * c.q + c.r * (c.w - c.a) ^ 2) ∧
    c.F * c.C = (c.H + c.q) * (c.F + c.r * (1 - c.F)) := by
  have hX := chartX_zero c hc hL
  have hQuad := chart_quadratic c hc
  have hPL : c.r * c.PL = c.F * (c.r * (c.q + 1 - c.w ^ 2) * chartY c + c.K ^ 2) := by
    dsimp only [PL, chartY, F, H, A, W, K, I, L]
    ring
  have hTotal : c.F * (c.P * (c.q + 1 - c.w ^ 2) + chartY c - c.H) =
      c.r * (c.H + c.q) := by
    calc
      _ = c.r * (c.H + c.q) + chartX c := by
        dsimp only [chartX, chartY, F, P, H, W, K, L]
        ring
      _ = _ := by rw [hX, add_zero]
  refine ⟨?_, ?_, ?_⟩
  · apply mul_left_cancel₀ hc.r_pos.ne'
    linear_combination c.P * hPL + (c.r * chartY c) * hTotal - c.F * hQuad
  · calc
      _ = c.r * c.q - c.P * (c.F * c.q + c.r * (c.w - c.a) ^ 2) + chartX c := by
        dsimp only [chartX, chartY, F, P, W, K, L]
        ring
      _ = _ := by rw [hX, add_zero]
  · calc
      _ = (c.H + c.q) * (c.F + c.r * (1 - c.F)) + chartX c := by
        dsimp only [chartX, C, A, F, H, W, K, I, L]
        ring
      _ = _ := by rw [hX, add_zero]

private theorem chartF_pos (c : NOneCoordinates) (hc : c.Valid) : 0 < c.F := by
  have hSquare : 0 ≤ c.r * c.L ^ 2 := mul_nonneg hc.r_pos.le (sq_nonneg _)
  have hw : 0 < 1 - c.w ^ 2 := by
    have hh := hc.H_pos
    dsimp only [H] at hh
    linarith only [hh, hSquare]
  have hF : c.F * (1 - c.w ^ 2) = c.H + c.r * (c.w - c.a) ^ 2 := by
    dsimp only [F, H, L]
    ring
  apply pos_of_mul_pos_left _ hw.le
  rw [hF]
  exact add_pos_of_pos_of_nonneg hc.H_pos (mul_nonneg hc.r_pos.le (sq_nonneg _))

private theorem chartP_eq (c : NOneCoordinates) : c.P = c.F + c.r := by
  dsimp only [P, F]
  ring

/-- The exact multiplier certificate for (37) in the chart 1 − ω₁(ω₁ − f₀ᴰ) ≠ 0. -/
theorem nOne_generic_multiplier (c : NOneCoordinates) (hc : c.Valid) (hL : c.L ≠ 0) :
    c.q * c.F * c.r * c.C = c.q * c.r * (c.H + c.q) * c.F * (1 + c.F) +
      c.F * c.P * c.PL + c.r ^ 2 * (c.H + c.q) * c.P * (c.w - c.a) ^ 2 := by
  obtain ⟨hPL, hY, hC⟩ := generic_relations c hc hL
  linear_combination c.q * c.r * hC - c.F * hPL - c.r * (c.H + c.q) * hY +
    c.r * (c.H + c.q) * c.q * c.F * (chartP_eq c)

/-- The normalized balance strictly exceeds the sum of the two normalized rod lengths. -/
theorem nOne_generic_length_bound (c : NOneCoordinates) (hc : c.Valid) (hL : c.L ≠ 0) :
    c.H + c.q < c.C := by
  obtain ⟨hPL, hY, hC⟩ := generic_relations c hc hL
  have hF := chartF_pos c hc
  have hP : 0 < c.P := by rw [chartP_eq]; exact add_pos hF hc.r_pos
  have hY_pos : 0 < chartY c := by
    apply pos_of_mul_pos_right _ (mul_pos hc.r_pos (add_pos hc.H_pos hc.q_pos)).le
    rw [← hPL]
    exact mul_pos hP hc.PL_pos
  have hPF : 0 < (c.r - c.P * c.F) * c.q := by
    calc
      0 < c.F * chartY c + c.P * c.r * (c.w - c.a) ^ 2 :=
        add_pos_of_pos_of_nonneg (mul_pos hF hY_pos)
          (mul_nonneg (mul_pos hP hc.r_pos).le (sq_nonneg _))
      _ = _ := by linear_combination hY
  have hF_lt : c.F < 1 := by
    by_contra! hge
    have hge' := mul_le_mul_of_nonneg_left hge hP.le
    rw [mul_one] at hge'
    have hl := pos_of_mul_pos_left hPF hc.q_pos.le
    linarith only [hge', hl, chartP_eq c, hF]
  by_contra! hsmall
  have hbad := mul_le_mul_of_nonneg_left hsmall hF.le
  rw [hC] at hbad
  linarith only [hbad, mul_pos (mul_pos (add_pos hc.H_pos hc.q_pos) hc.r_pos) (sub_pos.mpr hF_lt)]

/-- Positivity of the normalized balance on the generic n = 1 chart. -/
theorem nOne_generic_positive (c : NOneCoordinates) (hc : c.Valid) (hL : c.L ≠ 0) :
    0 < c.C :=
  lt_trans (add_pos hc.H_pos hc.q_pos) (nOne_generic_length_bound c hc hL)

#print axioms nOne_generic_multiplier
#print axioms nOne_generic_length_bound
#print axioms nOne_generic_positive

end VacuumBlackHoles
