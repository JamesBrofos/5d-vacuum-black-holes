import VacuumBlackHoles.Statement
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-! Right axis residue coordinates for the four-rod system at n = 1.
The exact change of variables and the balance certificate are in
`https://github.com/JamesBrofos/5d-vacuum-black-holes/blob/research-record/notes/n1-positivity.md`. -/

namespace VacuumBlackHoles

/-- The coordinates w, a, b, r, q, x in the n = 1 positivity argument. -/
structure NOneCoordinates where
  w : ℝ
  a : ℝ
  b : ℝ
  r : ℝ
  q : ℝ
  x : ℝ

namespace NOneCoordinates

noncomputable section

def L (c : NOneCoordinates) : ℝ := 1 - c.w * c.a
def F (c : NOneCoordinates) : ℝ := 1 + c.r * (c.a ^ 2 - 1)
def P (c : NOneCoordinates) : ℝ := 1 + c.r * c.a ^ 2
def H (c : NOneCoordinates) : ℝ := 1 - c.w ^ 2 - c.r * c.L ^ 2
def I (c : NOneCoordinates) : ℝ := 1 - c.r * c.L
def W (c : NOneCoordinates) : ℝ := c.w - c.r * c.L * c.a
def K (c : NOneCoordinates) : ℝ := c.r * (c.w - c.a - c.q * c.a)
def A (c : NOneCoordinates) : ℝ := c.W - c.K

/-- The signed left axis numerator divided by (D/λ_D)². -/
def PL (c : NOneCoordinates) : ℝ :=
  c.H * (c.x - c.w * c.A) + c.x * c.K * (c.w - c.a) +
    c.q * c.I * (c.x - c.w * c.W)

/-- The balance divided by λ_D(D/λ_D). -/
def C (c : NOneCoordinates) : ℝ :=
  (c.r * c.L) ^ 2 + c.H + c.x - c.w * c.A + c.q * (1 + c.I)

/-- The positive factors and polynomial relations used in the certificate. -/
structure Valid (c : NOneCoordinates) : Prop where
  r_pos : 0 < c.r
  q_pos : 0 < c.q
  x_pos : 0 < c.x
  H_pos : 0 < c.H
  PL_pos : 0 < c.PL
  rod : c.I - c.x - c.K * (c.a - c.b) = 0
  angular : (c.x - c.w * c.W) * c.b - c.W + c.q * c.a + c.a * c.x = 0
  den : (c.x - c.w * c.A) * (c.x - c.A * (c.a - c.b)) -
    c.x * c.W * (c.w - c.a) + (2 * c.q - c.w * c.K) * c.I - c.q = 0

end

end NOneCoordinates

/-- Every admissible physical point at n = 1 gives valid coordinates on both fibers. -/
theorem nOneCoordinates_of_admissible (p : Params) (hp : Admissible 1 p) :
    ∃ c : NOneCoordinates, c.Valid ∧ c.L = 1 - p.w1 * (p.w1 - p.f0) ∧
      c.H + c.q = c.x * (lamH p + p.lamD) ∧
      balance 1 p = (p.lamD / c.x) * c.C := by
  obtain ⟨⟨ha, he⟩, hh, hd, hL, _, _, hDm, _, hRm⟩ := hp
  simp only [Int.cast_one] at ha he hL hDm hRm
  have hD : 0 < denominator 1 p := by
    rw [denominator_eq_residue 1 p hh hd]
    positivity
  let x := p.lamD / denominator 1 p
  let c : NOneCoordinates := ⟨p.w1, p.w1 - p.f0, p.w2 - p.f0, 2 * rRMinus 1 p,
    p.lamD * x, x⟩
  let I₀ := x * rodFactor 1 p
  let W₀ := x * (p.j1 + p.j2)
  let K₀ := x * p.j2
  let H₀ := x * lamH p
  let U := 1 - I₀
  have hx : 0 < x := div_pos hd hD
  have hxD : x * denominator 1 p = p.lamD := div_mul_cancel₀ _ (ne_of_gt hD)
  have hH₀ : 0 < H₀ := mul_pos hx hh
  have hq : 0 < c.q := mul_pos hd hx
  have he₀ : p.f0 = x * (p.j2 + p.j1 - rodFactor 1 p * (p.w1 - p.f0)) := by
    dsimp only [x]
    field_simp [ne_of_gt hD]
    linear_combination he.1
  have hf₁ : p.f1 = -p.lamD * I₀ := by
    dsimp only [I₀, x]
    field_simp [ne_of_gt hD]
    linear_combination he.2
  have hW₀ : W₀ = c.w - U * c.a := by
    dsimp only [W₀, U, I₀, c]
    linear_combination -he₀
  have hH₁ : H₀ = 1 - c.w ^ 2 - U * c.L := by
    have h := show H₀ = I₀ - c.w * W₀ by
      dsimp only [H₀, I₀, W₀, c, lamH, rodFactor]
      ring
    rw [h, hW₀]
    dsimp only [U, NOneCoordinates.L]
    ring
  have hFirst : W₀ - K₀ =
      c.w * (I₀ - K₀ * c.a) + c.q * (1 - I₀) * c.a := by
    have h := ha.1
    rw [hf₁] at h
    dsimp only [W₀, K₀, I₀, c, rodFactor] at h ⊢
    linear_combination x * h
  have hkL : K₀ * c.L = U * (c.w - (1 + c.q) * c.a) := by
    dsimp only [U, NOneCoordinates.L] at hW₀ ⊢
    linear_combination hW₀ - hFirst
  have hAr : rightAxisNumerator 1 p =
      p.lamD * ((1 - I₀) * (rodFactor 1 p + p.lamD) - p.w1 * p.j2) := by
    rw [rightAxisNumerator, hf₁]
    unfold rodFactor
    ring
  have hRight : c.r * (H₀ + c.q) = U * (I₀ + c.q) - c.w * K₀ := by
    dsimp only [c, H₀, U, K₀, rRMinus]
    rw [hAr]
    field_simp [ne_of_gt hd, ne_of_gt (add_pos hh hd)]
    dsimp only [I₀]
    ring
  have hU : U = c.r * c.L := by
    apply mul_right_cancel₀ (ne_of_gt (add_pos hH₀ hq))
    dsimp only [NOneCoordinates.L, U] at hkL hRight hH₁ ⊢
    linear_combination -(1-c.w*c.a) * hRight + c.w * hkL + (1-I₀) * hH₁
  have hK : c.K = K₀ := by
    have hk : K₀ = U * (c.w - U * c.a) - c.a * c.r * (H₀ + c.q) := by
      dsimp only [U, NOneCoordinates.L] at hkL hRight ⊢
      linear_combination hkL + c.a * hRight
    rw [hk, hH₁, hU]
    dsimp only [NOneCoordinates.K, NOneCoordinates.L]
    ring
  have hI : c.I = I₀ := by
    unfold NOneCoordinates.I
    rw [← hU]
    dsimp only [U]
    ring
  have hW : c.W = W₀ := by rw [hW₀, hU, NOneCoordinates.W]
  have hH : c.H = H₀ := by
    rw [hH₁, hU, NOneCoordinates.H]
    ring
  have hA : c.A = x * p.j1 := by
    rw [NOneCoordinates.A, hW, hK]
    dsimp only [W₀, K₀]
    ring
  have hRawLeft : 0 < lamH p * (1 - p.w1 * p.j1) + p.j2 * p.f0 +
      p.f1 * (p.w1 * (p.j2 + p.j1) - 1) := by
    unfold rLPlus at hL
    simp only [one_mul] at hL
    rw [neg_div, neg_neg_iff_pos] at hL
    exact (div_pos_iff_of_pos_right (by positivity)).mp hL
  have hPL : c.PL = x ^ 2 * (lamH p * (1 - p.w1 * p.j1) + p.j2 * p.f0 +
      p.f1 * (p.w1 * (p.j2 + p.j1) - 1)) := by
    rw [NOneCoordinates.PL, hH, hA, hI, hW, hK, hf₁]
    dsimp only [H₀, K₀, W₀, c]
    ring
  have hValid : c.Valid := by
    refine ⟨mul_pos (by norm_num) hRm, hq, hx, hH ▸ hH₀, ?_, ?_, ?_, ?_⟩
    · rw [hPL]
      exact mul_pos (sq_pos_of_pos hx) hRawLeft
    · rw [hI, hK]
      dsimp only [I₀, K₀, c, rodFactor]
      ring
    · rw [hW]
      dsimp only [W₀, c]
      linear_combination -x * ha.1 - x * ha.2
    · rw [hA, hI, hW, hK]
      dsimp only [I₀, W₀, K₀, c]
      unfold denominator at hxD
      linear_combination x * hxD
  have hDI : denominator 1 p * I₀ = p.lamD * rodFactor 1 p := by
    dsimp only [I₀]
    linear_combination rodFactor 1 p * hxD
  have hc₀ : balance 1 p =
      denominator 1 p * (1 - I₀) ^ 2 +
        p.lamD * (lamH p + 1 - p.w1 * p.j1 + p.lamD - p.f1) := by
    simp only [balance, denominator, lamH, rodFactor, hf₁] at hDI ⊢
    linear_combination (2-I₀) * hDI
  refine ⟨c, hValid, rfl, ?_, ?_⟩
  · rw [hH]
    dsimp only [H₀, c]
    ring
  · have h : x * balance 1 p = p.lamD * c.C := by
      rw [hc₀, NOneCoordinates.C, hH, hA, hI, ← hU, hf₁]
      dsimp only [H₀, U, c]
      linear_combination (1-I₀)^2 * hxD
    change balance 1 p = (p.lamD / x) * c.C
    field_simp [ne_of_gt hx]
    linear_combination h

#print axioms nOneCoordinates_of_admissible

end VacuumBlackHoles
