import VacuumBlackHoles.FiveRodMatrices

/-! Regrouping the four five-rod junctions into the three finite factors of
2020 (143)–(147). The left charge uses the last row, and the right charge uses
the last column. -/

namespace VacuumBlackHoles.FiveRod
noncomputable section
open Matrix
open scoped Matrix

inductive FiniteRod | H | D | E
def FiniteRod.rod : FiniteRod → Rod | .H => .H | .D => .D | .E => .E
def FiniteRod.lo : FiniteRod → Corner | .H => .LH | .D => .HD | .E => .DE
def FiniteRod.hi : FiniteRod → Corner | .H => .HD | .D => .DE | .E => .ER
def FiniteRod.length (p : Data) : FiniteRod → ℝ | .H => p.h | .D => p.lamD | .E => p.e

private def jumpCore (b : ℝ × ℝ) (l : ℝ) : Mat := !![0,0,-b.1; 0,0,-b.2; 0,0,l]

/-- The rank-one finite-rod matrix U in (146), in the global basis. -/
def jump (n : ℝ) (p : Data) (a : FiniteRod) : Mat :=
  basis n p a.rod * jumpCore (leftPotential p a.hi) (a.length p) * basisInv n p a.rod

theorem finite_length (p : Data) (a : FiniteRod) :
    endpoint p a.hi - endpoint p a.lo = a.length p := by
  cases a <;> simp [FiniteRod.lo, FiniteRod.hi, FiniteRod.length, endpoint]

private theorem core_pair (b : ℝ × ℝ) (l s : ℝ) :
    FourRod.core (0,0) (s+l) * FourRod.adjCore b s = s • 1 + jumpCore b l ∧
    FourRod.core b (s-l) * FourRod.adjCore (0,0) s = s • 1 - jumpCore b l := by
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [FourRod.core, FourRod.adjCore, jumpCore]

private theorem conjugate_mul (n : ℝ) (p : Data) (a : Rod) (A B : Mat) :
    (basis n p a * A * basisInv n p a) * (basis n p a * B * basisInv n p a) =
      basis n p a * (A*B) * basisInv n p a := by
  have h := (FourRod.basis_cancel (winding n a) p.toParams (frame a)).1
  change basisInv n p a * basis n p a = 1 at h
  simp only [Matrix.mul_assoc, ← Matrix.mul_assoc (basisInv n p a) (basis n p a), h, Matrix.one_mul]

private theorem conform_identity (n : ℝ) (p : Data) (a : Rod) (s : ℝ) :
    basis n p a * (s • (1 : Mat)) * basisInv n p a = s • 1 := by
  simp only [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]
  rw [(show basis n p a * basisInv n p a = 1 from
    (FourRod.basis_cancel (winding n a) p.toParams (frame a)).2)]

theorem jump_sq (n : ℝ) (p : Data) (a : FiniteRod) :
    jump n p a * jump n p a = a.length p • jump n p a := by
  have h (b : ℝ × ℝ) (l : ℝ) : jumpCore b l * jumpCore b l = l • jumpCore b l := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [jumpCore] <;> ring
  unfold jump
  rw [conjugate_mul, h, Matrix.mul_smul, Matrix.smul_mul]

private def rodPair (n : ℝ) (p : Data) (a : FiniteRod) (rev : Bool) (x : ℝ) : Mat :=
  let lo := block n p a.rod (0,0) (x-endpoint p a.lo)
  let hi := block n p a.rod (leftPotential p a.hi) (x-endpoint p a.hi)
  if rev then hi * lo⁻¹ else lo * hi⁻¹

def poleAt (a : FiniteRod) (rev : Bool) : Corner := if rev then a.lo else a.hi

def signedJump (n : ℝ) (p : Data) (a : FiniteRod) (rev : Bool) : Mat :=
  if rev then -jump n p a else jump n p a

def finiteNum (n : ℝ) (p : Data) (a : FiniteRod) (rev : Bool) (x : ℝ) : Mat :=
  (x-endpoint p (poleAt a rev)) • 1 + signedJump n p a rev

private theorem rod_pair_eq (n : ℝ) (p : Data) (a : FiniteRod) (rev : Bool) (x : ℝ)
    (hx : x - endpoint p (poleAt a rev) ≠ 0) :
    rodPair n p a rev x = (x-endpoint p (poleAt a rev))⁻¹ • finiteNum n p a rev x := by
  have hi := finite_length p a
  have fwd : x - endpoint p a.lo = (x-endpoint p a.hi) + a.length p := by linarith
  have revd : x - endpoint p a.hi = (x-endpoint p a.lo) - a.length p := by linarith
  cases rev with
  | false =>
    simp only [rodPair, Bool.false_eq_true, ↓reduceIte, poleAt, signedJump, finiteNum] at hx ⊢
    rw [show (block n p a.rod (leftPotential p a.hi) (x-endpoint p a.hi))⁻¹ =
      _ from FourRod.block_inverse _ _ _ _ hx, Matrix.mul_smul]
    congr 1
    unfold block FourRod.block FourRod.adjBlock
    change (basis n p a.rod * _ * basisInv n p a.rod) * (basis n p a.rod * _ * basisInv n p a.rod) = _
    rw [conjugate_mul, fwd, (core_pair _ _ _).1, Matrix.mul_add, Matrix.add_mul, conform_identity]
    rfl
  | true =>
    simp only [rodPair, ↓reduceIte, poleAt, signedJump, finiteNum] at hx ⊢
    rw [show (block n p a.rod (0,0) (x-endpoint p a.lo))⁻¹ =
      _ from FourRod.block_inverse _ _ _ _ hx, Matrix.mul_smul]
    congr 1
    unfold block FourRod.block FourRod.adjBlock
    change (basis n p a.rod * _ * basisInv n p a.rod) * (basis n p a.rod * _ * basisInv n p a.rod) = _
    rw [conjugate_mul, revd, (core_pair _ _ _).2, Matrix.mul_sub, Matrix.sub_mul, conform_identity]
    rfl

def groupedProduct (n : ℝ) (p : Data) (rev : Bool) (x : ℝ) : Mat :=
  let m a := finiteNum n p a rev x
  if rev then m .E * m .D * m .H else m .H * m .D * m .E

private def exteriorProduct (n : ℝ) (p : Data) (rev : Bool) (x : ℝ) (M : Mat) : Mat :=
  let l := leftPotential p .LH
  let r := rightPotential n p .ER
  let u := x - endpoint p .LH
  let v := x - endpoint p .ER
  if rev then adapt n p .R (-(adj n p .R r v * M * block n p .L l u * FourRod.infinityMatrix))
  else adapt n p .L (-FourRod.infinityMatrix * (adj n p .L l u * M * block n p .R r v)ᵀ)

private theorem forward_pairs (n : ℝ) (p : Data) (x : ℝ) :
    transfer n p .LH x false * transfer n p .HD x false * transfer n p .DE x false *
      transfer n p .ER x false =
    (block n p .L (leftPotential p .LH) (x-endpoint p .LH))⁻¹ *
      (rodPair n p .H false x * rodPair n p .D false x * rodPair n p .E false x) *
      block n p .R (rightPotential n p .ER) (x-endpoint p .ER) := by
  simp only [transfer, rodPair, FiniteRod.rod, FiniteRod.lo, FiniteRod.hi, lower, upper, rightPotential, Bool.false_eq_true, ↓reduceIte, Matrix.mul_assoc]

private theorem reverse_pairs (n : ℝ) (p : Data) (x : ℝ) :
    transfer n p .ER x true * transfer n p .DE x true * transfer n p .HD x true *
      transfer n p .LH x true =
    (block n p .R (rightPotential n p .ER) (x-endpoint p .ER))⁻¹ *
      (rodPair n p .E true x * rodPair n p .D true x * rodPair n p .H true x) *
      block n p .L (leftPotential p .LH) (x-endpoint p .LH) := by
  simp only [transfer, rodPair, FiniteRod.rod, FiniteRod.lo, FiniteRod.hi, lower, upper, rightPotential, ↓reduceIte, Matrix.mul_assoc]

/-- Both exterior spectral matrices are obtained from the original junctions. -/
private theorem adapted_grouped (n : ℝ) (p : Data) (rev : Bool) (x : ℝ)
    (hx : ∀ i, x - endpoint p i ≠ 0) :
    adaptedF n p (if rev then .R else .L) x =
      (den p x)⁻¹ • exteriorProduct n p rev x (groupedProduct n p rev x) := by
  have hb (a : Rod) (b : ℝ × ℝ) (i : Corner) :
      (block n p a b (x-endpoint p i))⁻¹ =
        (x-endpoint p i)⁻¹ • adj n p a b (x-endpoint p i) :=
    FourRod.block_inverse _ _ _ _ (hx i)
  cases rev <;>
    simp only [adaptedF, product, Bool.false_eq_true, ↓reduceIte, forward_pairs, reverse_pairs,
      rod_pair_eq _ _ _ _ _ (hx _), hb, adapt, groupedProduct, exteriorProduct,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.transpose_smul, ← smul_neg, smul_smul, den,
      poleAt, FiniteRod.lo, FiniteRod.hi, _root_.mul_inv_rev] <;> congr 1 <;> ring

def timePotential (n : ℝ) (p : Data) (rev : Bool) (x : ℝ) : ℝ :=
  if rev then adaptedF n p .R x 0 2 / adaptedF n p .R x 2 2
  else adaptedF n p .L x 2 0 / adaptedF n p .L x 2 2

def chargeIndex (rev : Bool) : Fin 3 := if rev then 1 else 2
def chargeShift (p : Data) (rev : Bool) : ℝ := if rev then endpoint p .ER else 0
def exteriorTime (n : ℝ) (p : Data) (rev : Bool) : ℝ :=
  if rev then (rightPotential n p .ER).1 else (leftPotential p .LH).1

/-- With the time entry taken from the appropriate row or column, every
spectral denominator cancels. The quotient form remains valid when its
diagonal is zero, under Lean's total division. -/
theorem timePotential_eq (n : ℝ) (p : Data) (rev : Bool) (x : ℝ)
    (hx : ∀ i, x - endpoint p i ≠ 0) :
    let i := chargeIndex rev
    let M := groupedProduct n p rev x
    timePotential n p rev x =
      (exteriorTime n p rev * M i i - (x-chargeShift p rev) * M 0 i) / M i i := by
  have hd : (den p x)⁻¹ ≠ 0 := inv_ne_zero (mul_ne_zero
    (mul_ne_zero (mul_ne_zero (hx .LH) (hx .HD)) (hx .DE)) (hx .ER))
  have hl := adapted_grouped n p false x hx
  have hr := adapted_grouped n p true x hx
  simp only [Bool.false_eq_true, ↓reduceIte] at hl hr
  cases rev <;>
    simp only [timePotential, chargeIndex, chargeShift, exteriorTime, Bool.false_eq_true, ↓reduceIte] <;>
    simp only [hl, hr, Matrix.smul_apply, smul_eq_mul, mul_div_mul_left _ _ hd] <;>
    generalize groupedProduct n p _ x = M <;>
    simp only [exteriorProduct, adapt, adj, block, FourRod.adjBlock, FourRod.block,
      basisInv, frame, FourRod.basis, FourRod.basisInv, FourRod.core,
      FourRod.adjCore, FourRod.infinityMatrix, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.neg_apply, Fin.sum_univ_three, Matrix.one_apply, endpoint, Bool.false_eq_true, ↓reduceIte] <;>
    simp <;> ring

#print axioms timePotential_eq
end
end VacuumBlackHoles.FiveRod
