import BlackLens.Statement
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-! The second singly spinning sector, §3.3 of Lucietti and Tomlinson.
The proof of positivity in `notes/second-singly-spinning.md` uses the two residues
of the finite axis rod and covers the static overlap.
-/

namespace BlackLens

/-- Equation (37) is strictly positive on the admissible sector `j₂ = −n j₁`. -/
theorem balance_pos_of_second_singly_spinning (n : ℤ) (hn : n ≠ 0) (p : Params)
    (hp : Admissible n p) (hspin : p.j2 = -(n : ℝ) * p.j1) : 0 < balance n p := by
  rcases hp with ⟨⟨⟨ha₁, ha₂⟩, he₀, he₁⟩, hh, hd, _, _, _, hminus, hplus, _⟩
  let N := (n : ℝ) ^ 2
  let x := p.w1 * p.j1
  let s := (n : ℝ) * p.f1
  let W := p.w1 - (n : ℝ) * p.f0
  let P := 1 + 2 * N * p.lamD + (N - 1) * (s + x)
  let Q := P - N * p.lamD
  let B := Q + p.lamD
  have hNint : 0 < n ^ 2 := sq_pos_of_ne_zero hn
  have hN : 0 < N := by
    dsimp only [N]
    exact_mod_cast hNint
  -- Equations (67) and (68), with the positive horizon length cancelled.
  have hR : rodFactor n p = n * lamH p := by
    unfold rodFactor lamH
    rw [hspin]
    ring
  have hD : denominator n p = lamH p * P := by
    dsimp only [denominator, rodFactor, lamH, P, N, s, x]
    rw [hspin]
    ring
  have hP : 0 < P := by
    apply pos_of_mul_pos_right _ hh.le
    rw [← hD, denominator_eq_residue n p hh hd]
    positivity
  have hef₁ : P * p.f1 = -(n : ℝ) * p.lamD ^ 2 := by
    apply mul_left_cancel₀ hh.ne'
    rw [hD, hR] at he₁
    linear_combination he₁
  have hsP : s * P = -N * p.lamD ^ 2 := by
    dsimp only [s, N]
    linear_combination (n : ℝ) * hef₁

  -- The upper finite axis residue gives B > 0.
  have hV : finiteAxisNumerator n p (lamH p + p.lamD) = (lamH p + p.lamD) * B := by
    dsimp only [finiteAxisNumerator, lamH, B, Q, P, N, s, x]
    rw [hspin]
    ring
  have hB : 0 < B := by
    unfold rDPlus at hplus
    rw [hV] at hplus
    have hnum := (div_lt_iff₀ (show 0 < 2 * p.lamD * (lamH p + p.lamD) by positivity)).mp hplus
    rw [zero_mul, neg_lt_zero] at hnum
    exact pos_of_mul_pos_right hnum (add_pos hh hd).le
  have hcoeff : P * (Q - s) = Q ^ 2 + N * p.lamD * B := by
    dsimp only [B, Q]
    linear_combination -hsP
  have hqs : 0 < Q - s := by
    apply pos_of_mul_pos_right _ hP.le
    rw [hcoeff]
    exact add_pos_of_nonneg_of_pos (sq_nonneg Q) (mul_pos (mul_pos hN hd) hB)
  have hC : balance n p = lamH p * (Q - s) + p.lamD * (Q - s - x) := by
    dsimp only [balance, rodFactor, lamH, Q, P, N, s, x]
    rw [hspin]
    ring
  rw [hC]
  refine add_pos (mul_pos hh hqs) (mul_pos hd ?_)
  by_cases hunit : n ^ 2 = 1
  · have hNunit : N = 1 := by
      dsimp only [N]
      exact_mod_cast hunit
    have hPunit : P = 1 + 2 * p.lamD := by
      dsimp only [P]
      rw [hNunit]
      ring
    have hQunit : Q = 1 + p.lamD := by
      dsimp only [Q]
      rw [hPunit, hNunit]
      ring
    have hef₀ : P * p.f0 = -(n : ℝ) * p.lamD * W := by
      apply mul_left_cancel₀ hh.ne'
      rw [hD, hR, hspin] at he₀
      dsimp only [W]
      linear_combination he₀
    have hfW : p.f1 * W = p.lamD * p.f0 := by
      apply mul_left_cancel₀ hP.ne'
      linear_combination W * hef₁ - p.lamD * hef₀
    have hW : (1 + p.lamD) * W = P * p.w1 := by
      rw [← hQunit]
      dsimp only [Q, N, W] at hef₀ ⊢
      linear_combination -(n : ℝ) * hef₀
    -- Add n times the second equation of (26) to the first.
    have ha₁' : p.j1 = (1 + p.lamD) * p.w1 + n * x * (p.w2 - p.f0) := by
      rw [hspin] at ha₁
      dsimp only [W, x] at hfW ⊢
      linear_combination ha₁ + (n : ℝ) * hfW
    have ha₂' : -(n : ℝ) * p.j1 = -(1 + p.lamD) * p.f0 + (1 - x) * (p.w2 - p.f0) := by
      rw [hspin] at ha₂
      dsimp only [W, x] at hfW ⊢
      linear_combination ha₂ - hfW
    have hsum : -(1 + p.lamD) * W = n * (p.w2 - p.f0) := by
      have hnReal : (n : ℝ) ^ 2 = 1 := hNunit
      dsimp only [W]
      linear_combination ha₁' + (n : ℝ) * ha₂' + p.j1 * hnReal
    have hj : p.j1 = (1 + p.lamD) * p.w1 - P * x * p.w1 := by
      linear_combination ha₁' - x * hsum - x * hW
    have hprod : x * (1 + P * p.w1 ^ 2) = (1 + p.lamD) * p.w1 ^ 2 := by
      dsimp only [x] at hj ⊢
      linear_combination p.w1 * hj
    have hdiff : (1 + P * p.w1 ^ 2) * (Q - x) = Q * (1 + (P - 1) * p.w1 ^ 2) := by
      rw [hQunit]
      linear_combination -hprod
    have hqx : 0 < Q - x := by
      apply pos_of_mul_pos_right _ (show 0 ≤ 1 + P * p.w1 ^ 2 by positivity)
      rw [hdiff, hQunit, hPunit]
      have hnonneg : 0 ≤ 1 + 2 * p.lamD - 1 := by linarith only [hd]
      positivity
    have hsneg : s < 0 := by
      have hsPneg : s * P < 0 := by
        rw [hsP, hNunit]
        exact mul_neg_of_neg_of_pos (by norm_num) (sq_pos_of_ne_zero hd.ne')
      by_contra! hs
      exact (not_lt.mpr (mul_nonneg hs hP.le)) hsPneg
    linarith only [hqx, hsneg]
  · have hNint₂ : 2 ≤ n ^ 2 := by omega
    have hN₂ : 2 ≤ N := by
      dsimp only [N]
      exact_mod_cast hNint₂
    have hid : (N - 1) * (Q - s - x) = 1 + 2 * p.lamD + (N - 2) * B := by
      dsimp only [B, Q, P]
      ring
    apply pos_of_mul_pos_right _ (show 0 ≤ N - 1 by linarith only [hN₂])
    rw [hid]
    exact add_pos_of_pos_of_nonneg (by positivity) (mul_nonneg (sub_nonneg.mpr hN₂) hB.le)

/-- No admissible point with `j₂ = −n j₁` satisfies the balance condition (36). -/
theorem noRegularSecondSinglySpinningBlackLens (n : ℤ) (hn : n ≠ 0) :
    ¬ ∃ p : Params, Admissible n p ∧ p.j2 = -(n : ℝ) * p.j1 ∧ balance n p = 0 := by
  rintro ⟨p, hp, hspin, hzero⟩
  exact (balance_pos_of_second_singly_spinning n hn p hp hspin).ne' hzero

#print axioms balance_pos_of_second_singly_spinning
#print axioms noRegularSecondSinglySpinningBlackLens

end BlackLens
