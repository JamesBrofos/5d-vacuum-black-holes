import VacuumBlackHoles.Statement
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-! The exceptional fiber at n = 1 where ω₁(ω₁ − f₀ᴰ) = 1.
Equations (1)–(6) of `https://github.com/JamesBrofos/5d-vacuum-black-holes/blob/research-record/notes/n1-exceptional.md` derive its positive balance from
the finite axis lower residue and the left and right axis residues. -/

namespace VacuumBlackHoles

private theorem exceptional_ernst_one (p : Params) (eqs : ModuliEquations 1 p)
    (hh : 0 < lamH p) (hd : 0 < p.lamD) (hL : 1 - p.w1 * (p.w1 - p.f0) = 0) :
    p.f1 = -p.lamD := by
  obtain ⟨⟨ha, _⟩, he₀, he₁⟩ := eqs
  simp only [one_mul] at ha he₀
  have hspin : p.f1 * (p.j2 + p.j1) +
      (p.lamD * p.f0 - p.f1 * (p.w1 - p.f0)) * rodFactor 1 p = 0 := by
    apply mul_left_cancel₀ hd.ne'
    linear_combination p.f0 * he₁ - p.f1 * he₀
  have hid : (1 - p.w1 * (p.w1 - p.f0)) * rightAxisNumerator 1 p =
      (p.lamD + p.f1) * (lamH p + p.lamD) := by
    unfold rightAxisNumerator lamH
    unfold rodFactor at hspin
    linear_combination p.w1 * (hspin + p.lamD * ha)
  rw [hL, zero_mul] at hid
  have hzero := (mul_eq_zero.mp hid.symm).resolve_right (add_pos hh hd).ne'
  linarith only [hzero]

/-- At n = 1, the two rod lengths bound C from below on the exceptional angular fiber. -/
theorem length_product_lt_balance_of_one_minus_w1_a_eq_zero (p : Params) (hp : Admissible 1 p)
    (hL : 1 - p.w1 * (p.w1 - p.f0) = 0) : p.lamD * (lamH p + p.lamD) < balance 1 p := by
  obtain ⟨eqs, hh, hd, hleft, _, _, hminus, _, hright⟩ := hp
  simp only [Int.cast_one] at eqs hleft hminus hright
  have hf := exceptional_ernst_one p eqs hh hd hL
  obtain ⟨⟨ha₁, ha₂⟩, he₀, he₁⟩ := eqs
  simp only [one_mul] at ha₁ ha₂ he₀
  rw [hf] at he₁
  let t := rodFactor 1 p
  let B := -p.w1 * p.j2
  let q := t * p.w1 ^ 2
  let X := p.w1 * (p.w2 - p.f0)

  have hD : denominator 1 p = p.lamD * t := by
    apply mul_left_cancel₀ hd.ne'
    dsimp only [t]
    linear_combination -he₁
  have ht : 0 < t := by
    apply pos_of_mul_pos_right _ hd.le
    rw [← hD, denominator_eq_residue 1 p hh hd]
    positivity
  have hS : p.j2 + p.j1 = t * p.w1 := by
    rw [hD] at he₀
    apply mul_left_cancel₀ hd.ne'
    dsimp only [t] at he₀ ⊢
    linear_combination -he₀
  have hH : lamH p = t * (1 - p.w1 ^ 2) := by
    calc
      lamH p = t - p.w1 * (p.j2 + p.j1) := by dsimp [lamH, t, rodFactor]; ring
      _ = _ := by rw [hS]; ring
  have hw : p.w1 ≠ 0 := by
    intro hz
    simp [hz] at hL
  have hq : 0 < q := mul_pos ht (sq_pos_of_ne_zero hw)
  have hwlt : 0 < 1 - p.w1 ^ 2 := pos_of_mul_pos_right (hH ▸ hh) ht.le
  have hB : 0 < B := by
    have hnum : 0 < rightAxisNumerator 1 p := by
      unfold rRMinus at hright
      exact (div_pos_iff_of_pos_right (by positivity)).mp hright
    have hid : rightAxisNumerator 1 p = p.lamD * B := by
      unfold rightAxisNumerator
      rw [hf]
      dsimp only [B]
      ring
    rw [hid] at hnum
    exact pos_of_mul_pos_right hnum hd.le

  have hwS : p.w1 * (p.j2 + p.j1) = q := by rw [hS]; dsimp only [q]; ring
  have hwj : p.w1 * p.j1 = q + B := by
    dsimp only [B]
    linear_combination hwS
  have hX : B * (X - 1) = q - p.w1 ^ 2 := by
    dsimp only [B, X, q, t, rodFactor]
    linear_combination p.w1 * p.j2 * hL
  have hsum : (p.j2 + p.j1) * (1 + X) =
      (1 + p.lamD) * (p.w1 - p.f0) + (p.w2 - p.f0) := by
    dsimp only [X]
    linear_combination ha₁ + ha₂
  have hrod : p.lamD = (q - 1) * (1 + X) := by
    dsimp only [X] at hsum ⊢
    linear_combination -p.w1 * hsum + (1 + p.lamD) * hL +
      (1 + p.w1 * (p.w2 - p.f0)) * hwS

  -- Clear q from (5). The left residue then forces q < 1.
  have hf₀ : q * (p.j2 * p.f0) = lamH p * B := by
    rw [hH]
    dsimp only [q, B]
    linear_combination t * p.w1 * p.j2 * hL
  have hleftNum : 0 < lamH p * (1 - (q + B)) + p.j2 * p.f0 - p.lamD * (q - 1) := by
    unfold rLPlus at hleft
    simp only [one_mul, hwS, hwj, hf, neg_mul] at hleft
    have hnum := (div_lt_iff₀ (show 0 < 2 * lamH p * (lamH p + p.lamD) by positivity)).mp hleft
    linarith only [hnum]
  have hfac : q * (lamH p * (1 - (q + B)) + p.j2 * p.f0 - p.lamD * (q - 1)) =
      (1 - q) * (q * (lamH p + p.lamD) + lamH p * B) := by
    linear_combination hf₀
  have hprod := mul_pos hq hleftNum
  rw [hfac] at hprod
  have hq1 : 0 < 1 - q := pos_of_mul_pos_left hprod (by positivity)
  have hneg : 1 + X < 0 := by
    by_contra! hnonneg
    have := mul_nonpos_of_nonpos_of_nonneg (show q - 1 ≤ 0 by linarith only [hq1]) hnonneg
    linarith only [hrod, hd, this]
  have hbound : 2 * B < p.w1 ^ 2 - q := by
    linarith only [hX, mul_neg_of_pos_of_neg hB hneg]
  have hC : balance 1 p = p.lamD * (lamH p + 1 - p.w1 * p.j1 + 2 * p.lamD) := by
    dsimp only [t] at hD
    unfold denominator at hD
    unfold balance lamH
    rw [hf]
    unfold rodFactor at hD ⊢
    linear_combination hD
  rw [hC, hwj]
  exact mul_lt_mul_of_pos_left (by linarith only [hd, hB, hwlt, hbound]) hd

/-- The exceptional angular fiber has positive balance at n = 1. -/
theorem balance_pos_of_one_minus_w1_a_eq_zero (p : Params) (hp : Admissible 1 p)
    (hL : 1 - p.w1 * (p.w1 - p.f0) = 0) : 0 < balance 1 p :=
  lt_trans (mul_pos hp.2.2.1 (add_pos hp.2.1 hp.2.2.1))
    (length_product_lt_balance_of_one_minus_w1_a_eq_zero p hp hL)

#print axioms length_product_lt_balance_of_one_minus_w1_a_eq_zero
#print axioms balance_pos_of_one_minus_w1_a_eq_zero

end VacuumBlackHoles
