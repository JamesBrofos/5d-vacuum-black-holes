import BlackLens.Statement
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-! Positive balance for the singly spinning case `j₂ = 0` of §3.2.
The polynomial identity and its relation to (62)–(64) are derived in
`notes/first-singly-spinning.md`.
-/

namespace BlackLens

/-- Equations (27), (28) and (37) express λ_D C as a sum of four terms at j₂ = 0. -/
theorem firstSinglySpinning_balance_identity (n : ℝ) (p : Params) (hj : p.j2 = 0)
    (he : ErnstPotentialEquations n p) :
    p.lamD * balance n p =
      (p.lamD + n * p.f1) * (denominator n p - p.lamD) + 2 * p.lamD ^ 2 * lamH p +
        n ^ 2 * p.lamD ^ 2 * (p.lamD + n * p.f1) + 2 * (-n * p.f1) * p.lamD ^ 2 := by
  have hf := he.2
  simp only [denominator, rodFactor, hj] at hf
  simp only [balance, denominator, lamH, rodFactor, hj]
  linear_combination -n * hf

/-- Every admissible singly spinning point with j₂ = 0 and nonzero integer n has C > 0. -/
theorem balance_pos_of_j2_eq_zero (n : ℤ) (hn : n ≠ 0) (p : Params)
    (hp : Admissible n p) (hj : p.j2 = 0) : 0 < balance n p := by
  obtain ⟨⟨_, he⟩, hh, hd, _, _, _, hDm, _, hRm⟩ := hp
  let a := -(n : ℝ) * p.f1
  let b := p.lamD + (n : ℝ) * p.f1
  have hN : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by
    exact_mod_cast Int.add_one_le_of_lt (sq_pos_of_ne_zero hn)
  have hD : 0 < denominator n p := by
    rw [denominator_eq_residue n p hh hd]
    exact mul_pos (mul_pos (mul_pos (by norm_num) hh) hd) hDm
  have hb : 0 < b := by
    have hright : 0 < rightAxisNumerator n p :=
      (div_pos_iff_of_pos_right (by positivity : 0 < 2 * p.lamD * (lamH p + p.lamD))).mp hRm
    have hnum : 0 < b * (1 + p.lamD) := by
      simpa [b, rightAxisNumerator, hj] using hright
    exact pos_of_mul_pos_left hnum (by positivity)
  have hf : p.f1 * denominator n p = -p.lamD ^ 2 * (n : ℝ) := by
    simpa [rodFactor, hj] using he.2
  have haD : a * denominator n p = (n : ℝ) ^ 2 * p.lamD ^ 2 := by
    dsimp [a]
    linear_combination -(n : ℝ) * hf
  have ha : 0 < a := by
    apply pos_of_mul_pos_left (b := denominator n p) _ hD.le
    rw [haD]
    exact mul_pos (lt_of_lt_of_le zero_lt_one hN) (pow_pos hd 2)
  have hbD : b * denominator n p = p.lamD * (denominator n p - (n : ℝ) ^ 2 * p.lamD) := by
    dsimp [b]
    linear_combination (n : ℝ) * hf
  have hgap : 0 < denominator n p - p.lamD := by
    have hmul := mul_pos hb hD
    rw [hbD] at hmul
    have hlarge := sub_pos.mp (pos_of_mul_pos_right hmul hd.le)
    have hle : p.lamD ≤ (n : ℝ) ^ 2 * p.lamD := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hN hd.le
    exact sub_pos.mpr (hle.trans_lt hlarge)
  apply pos_of_mul_pos_right (a := p.lamD) _ hd.le
  rw [firstSinglySpinning_balance_identity n p hj he]
  change 0 < b * (denominator n p - p.lamD) + 2 * p.lamD ^ 2 * lamH p +
    (n : ℝ) ^ 2 * p.lamD ^ 2 * b + 2 * a * p.lamD ^ 2
  positivity

/-- The nonexistence statement for j₂ = 0, as in §3.2. -/
theorem noRegularFirstSinglySpinningBlackLens (n : ℤ) (hn : n ≠ 0) :
    ¬ ∃ p : Params, Admissible n p ∧ p.j2 = 0 ∧ balance n p = 0 := by
  rintro ⟨p, hp, hj, hzero⟩
  exact (ne_of_gt (balance_pos_of_j2_eq_zero n hn p hp hj)) hzero

#print axioms firstSinglySpinning_balance_identity
#print axioms balance_pos_of_j2_eq_zero
#print axioms noRegularFirstSinglySpinningBlackLens

end BlackLens
