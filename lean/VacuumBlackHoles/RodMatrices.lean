import VacuumBlackHoles.Statement
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases

/-! The four-rod transfer matrices of 2020 (106), (119) in the units of 2021 (24).
Matrix arguments `x` are twice the spectral parameter. -/

namespace VacuumBlackHoles.FourRod

noncomputable section

open Matrix
open scoped Matrix

abbrev Mat := Matrix (Fin 3) (Fin 3) ℝ

inductive Rod | left | horizon | finite | right deriving DecidableEq
inductive Junction | first | second | third deriving DecidableEq

def lower : Junction → Rod
  | .first => .left | .second => .horizon | .third => .finite

def upper : Junction → Rod
  | .first => .horizon | .second => .finite | .third => .right

def endpoint (p : Params) : Junction → ℝ
  | .first => 0 | .second => lamH p | .third => lamH p + p.lamD

def basis (n : ℝ) (p : Params) : Rod → Mat
  | .left => 1
  | .horizon => !![-p.w1, -p.w2, 1; 1, 0, 0; 0, 1, 0]
  | .finite => !![1, 0, 0; 0, 1, 0; 0, -n, 1]
  | .right => !![1, 0, 0; 0, 0, 1; 0, 1, 0]

def basisInv (n : ℝ) (p : Params) : Rod → Mat
  | .left => 1
  | .horizon => !![0, 1, 0; 0, 0, 1; 1, p.w1, p.w2]
  | .finite => !![1, 0, 0; 0, 1, 0; 0, n, 1]
  | .right => !![1, 0, 0; 0, 0, 1; 0, 1, 0]

def infinityMatrix : Mat := !![-1, 0, 0; 0, 1, 0; 0, 0, -1]

def lowerPotential (p : Params) : Junction → ℝ × ℝ
  | .first => (p.w2 - p.f0, -p.w2 * p.j1 - p.f1)
  | .second => (p.j1, p.j2)
  | .third => (p.f0, p.f1)

def upperPotential (n : ℝ) (p : Params) : Junction → ℝ × ℝ
  | .first | .second => (0, 0)
  | .third => (-p.w1 + n * p.f0, p.w1 * p.j2 - n * (p.lamD + n * p.f1))

def core (b : ℝ × ℝ) (y : ℝ) : Mat := !![-1, 0, b.1; 0, -1, b.2; 0, 0, y]
def adjCore (b : ℝ × ℝ) (y : ℝ) : Mat := !![-y, 0, b.1; 0, -y, b.2; 0, 0, 1]

def block (n : ℝ) (p : Params) (a : Rod) (b : ℝ × ℝ) (y : ℝ) : Mat :=
  basis n p a * core b y * basisInv n p a

/-- The rod spectral matrix at unrestricted z and k. -/
def X (n : ℝ) (p : Params) (a : Rod) (b : ℝ × ℝ) (z k : ℝ) : Mat :=
  block n p a b (2 * (k - z))

def adjBlock (n : ℝ) (p : Params) (a : Rod) (b : ℝ × ℝ) (y : ℝ) : Mat :=
  basis n p a * adjCore b y * basisInv n p a

def transition (n : ℝ) (p : Params) (i : Junction) (x : ℝ) : Mat :=
  let y := x - endpoint p i
  (block n p (lower i) (lowerPotential p i) y)⁻¹ *
    block n p (upper i) (upperPotential n p i) y

def reverseTransition (n : ℝ) (p : Params) (i : Junction) (x : ℝ) : Mat :=
  let y := x - endpoint p i
  (block n p (upper i) (upperPotential n p i) y)⁻¹ *
    block n p (lower i) (lowerPotential p i) y

def forwardNum (n : ℝ) (p : Params) (i : Junction) (x : ℝ) : Mat :=
  let y := x - endpoint p i
  adjBlock n p (lower i) (lowerPotential p i) y * block n p (upper i) (upperPotential n p i) y

def backwardNum (n : ℝ) (p : Params) (i : Junction) (x : ℝ) : Mat :=
  let y := x - endpoint p i
  adjBlock n p (upper i) (upperPotential n p i) y * block n p (lower i) (lowerPotential p i) y

/-- Formula (119), using the reverse transition for every junction already crossed. -/
def product (t u : Junction → Mat) : Rod → Mat
  | .left => -infinityMatrix * (t .first * t .second * t .third)ᵀ
  | .horizon => -(u .first * infinityMatrix) * (t .second * t .third)ᵀ
  | .finite => -(u .second * u .first * infinityMatrix) * (t .third)ᵀ
  | .right => -(u .third * u .second * u .first * infinityMatrix)

def F (n : ℝ) (p : Params) (a : Rod) (x : ℝ) : Mat :=
  product (fun i => transition n p i x) (fun i => reverseTransition n p i x) a

def adapt (n : ℝ) (p : Params) (a : Rod) (m : Mat) : Mat :=
  basisInv n p a * m * (basisInv n p a)ᵀ

def adaptedF (n : ℝ) (p : Params) (a : Rod) (x : ℝ) : Mat := adapt n p a (F n p a x)

def numerator (n : ℝ) (p : Params) (a : Rod) (x : ℝ) : Mat :=
  adapt n p a (product (fun i => forwardNum n p i x) (fun i => backwardNum n p i x) a)

def commonDen (p : Params) (x : ℝ) : ℝ :=
  (x - endpoint p .first) * (x - endpoint p .second) * (x - endpoint p .third)

def otherFactors (p : Params) (i : Junction) (x : ℝ) : ℝ :=
  match i with
  | .first => (x - endpoint p .second) * (x - endpoint p .third)
  | .second => (x - endpoint p .first) * (x - endpoint p .third)
  | .third => (x - endpoint p .first) * (x - endpoint p .second)

def residue (n : ℝ) (p : Params) (a : Rod) (i : Junction) : ℝ :=
  numerator n p a (endpoint p i) 2 2 / (2 * otherFactors p i (endpoint p i))

theorem basis_cancel (n : ℝ) (p : Params) (a : Rod) :
    basisInv n p a * basis n p a = 1 ∧ basis n p a * basisInv n p a = 1 := by
  cases a <;> constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [basis, basisInv, Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply]

private theorem core_cancel (b : ℝ × ℝ) (y : ℝ) : adjCore b y * core b y = y • 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [core, adjCore, Matrix.mul_apply, Fin.sum_univ_three] <;> ring

theorem block_adj_mul (n : ℝ) (p : Params) (a : Rod) (b : ℝ × ℝ) (y : ℝ) :
    adjBlock n p a b y * block n p a b y = y • 1 := by
  let L := basis n p a
  let K := basisInv n p a
  change L * adjCore b y * K * (L * core b y * K) = _
  calc
    _ = L * adjCore b y * (K * L) * core b y * K := by simp only [Matrix.mul_assoc]
    _ = L * (adjCore b y * core b y) * K := by
      rw [(basis_cancel n p a).1, Matrix.mul_one]
      simp only [Matrix.mul_assoc]
    _ = _ := by rw [core_cancel, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul,
      (basis_cancel n p a).2]

theorem block_inverse (n : ℝ) (p : Params) (a : Rod) (b : ℝ × ℝ) {y : ℝ} (hy : y ≠ 0) :
    (block n p a b y)⁻¹ = y⁻¹ • adjBlock n p a b y := by
  apply Matrix.inv_eq_left_inv
  rw [Matrix.smul_mul, block_adj_mul, smul_smul, inv_mul_cancel₀ hy, one_smul]


/-- Expanded entries of the forward polynomial transfer. -/
def forwardFormula (n : ℝ) (p : Params) (i : Junction) (x : ℝ) : Mat :=
  let y := x - endpoint p i
  let h := lamH p
  let fL1 := -p.w2 * p.j1 - p.f1
  let fR1 := p.w1 * p.j2 - n * (p.lamD + n * p.f1)
  match i with
  | .first =>
    !![-y^2, -p.w1 * y * (y + 1), p.f0 - p.w2 - p.w2 * y * (y + 1);
       0, y, -fL1;
       0, 0, -1]
  | .second =>
    !![-h, (n * p.w2 * (y + 1) - p.w1) * (h + y), p.w2 * y * (h + y);
       -p.j1, p.j1 * (n * p.w2 * (y + 1) - p.w1) + y, p.j1 * p.w2 * y;
       -p.j2, -p.j2 * p.w1 + n * (y + 1) * (p.j2 * p.w2 - y), y * (p.j2 * p.w2 - y)]
  | .third =>
    !![y, p.w1 * y + p.f0 * fR1, -p.f0;
       0, p.f1 * fR1 + y * (n * p.f1 - y), -p.f1;
       0, n * y * (y + 1 - n * p.f1) + (1 - n * p.f1) * fR1, n * p.f1 - 1]

theorem forwardNum_eq (n : ℝ) (p : Params) (i : Junction) (x : ℝ) :
    forwardNum n p i x = forwardFormula n p i x := by
  cases i <;> ext r c <;> fin_cases r <;> fin_cases c <;>
    simp [forwardNum, forwardFormula, adjBlock, block, basis, basisInv, adjCore, core,
      lower, upper, lowerPotential, upperPotential, lamH] <;> ring_nf

/-- Expanded entries of the backward polynomial transfer. -/
def backwardFormula (n : ℝ) (p : Params) (i : Junction) (x : ℝ) : Mat :=
  let y := x - endpoint p i
  let h := lamH p
  let fL1 := -p.w2 * p.j1 - p.f1
  let fR0 := n * p.f0 - p.w1
  let fR1 := p.w1 * p.j2 - n * (p.lamD + n * p.f1)
  match i with
  | .first =>
    !![-1, -p.w1 * (y + 1), p.w2 - p.f0 + (p.w1 * fL1 + p.w2 * y) * (y + 1);
       0, y, -y * fL1;
       0, 0, -y^2]
  | .second =>
    !![-y * (h + y - 1), -p.w1 * y * (h + y), -p.w2 * y * (h + y);
       -p.j1 * y, y * (1 - p.j1 * p.w1), -p.j1 * p.w2 * y;
       p.j1 * n * (y + 1) + p.j2, p.j2 * p.w1 + n * (y + 1) * (p.j1 * p.w1 - 1),
       p.j1 * n * p.w2 * (y + 1) + p.j2 * p.w2 - 1]
  | .third =>
    !![y, -p.f0 * n * y + fR0 * (n * p.f1 - 1), -p.f0 * y + p.f1 * fR0;
       0, n * p.f1 - 1, p.f1;
       0, -n * y * (y + 1 - n * p.f1) + (n * p.f1 - 1) * fR1,
       p.f1 * fR1 - y * (y - n * p.f1)]

theorem backwardNum_eq (n : ℝ) (p : Params) (i : Junction) (x : ℝ) :
    backwardNum n p i x = backwardFormula n p i x := by
  cases i <;> ext r c <;> fin_cases r <;> fin_cases c <;>
    simp [backwardNum, backwardFormula, adjBlock, block, basis, basisInv, adjCore, core,
      lower, upper, lowerPotential, upperPotential, lamH] <;> ring_nf
  simp

private theorem block_left (n : ℝ) (p : Params) (a : Rod) (b : ℝ × ℝ) {y : ℝ} (hy : y ≠ 0) :
    (block n p a b y)⁻¹ * block n p a b y = 1 := by
  rw [block_inverse n p a b hy, Matrix.smul_mul, block_adj_mul, smul_smul,
    inv_mul_cancel₀ hy, one_smul]

theorem transition_inverse (n : ℝ) (p : Params) (i : Junction) {x : ℝ}
    (hy : x - endpoint p i ≠ 0) :
    (transition n p i x)⁻¹ = reverseTransition n p i x := by
  apply Matrix.inv_eq_left_inv
  let A := block n p (lower i) (lowerPotential p i) (x - endpoint p i)
  let B := block n p (upper i) (upperPotential n p i) (x - endpoint p i)
  change B⁻¹ * A * (A⁻¹ * B) = 1
  have ha : A * A⁻¹ = 1 := mul_eq_one_comm.mp (block_left n p _ _ hy)
  calc
    _ = B⁻¹ * (A * A⁻¹) * B := by simp only [Matrix.mul_assoc]
    _ = 1 := by rw [ha, Matrix.mul_one]; exact block_left n p _ _ hy

private theorem transition_fraction (n : ℝ) (p : Params) (i : Junction) {x : ℝ}
    (hy : x - endpoint p i ≠ 0) :
    transition n p i x = (x - endpoint p i)⁻¹ • forwardNum n p i x ∧
    reverseTransition n p i x = (x - endpoint p i)⁻¹ • backwardNum n p i x := by
  constructor <;> simp only [transition, reverseTransition, forwardNum, backwardNum,
    block_inverse _ _ _ _ hy, Matrix.smul_mul]

theorem transition_at (n : ℝ) (p : Params) (i : Junction) (k : ℝ) :
    transition n p i (2*k) =
      (X n p (lower i) (lowerPotential p i) (endpoint p i / 2) k)⁻¹ *
        X n p (upper i) (upperPotential n p i) (endpoint p i / 2) k := by
  simp only [transition, X, show 2 * (k - endpoint p i / 2) = 2*k - endpoint p i by ring]

theorem infinity_inverse : infinityMatrix⁻¹ = infinityMatrix := by
  apply Matrix.inv_eq_left_inv
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [infinityMatrix, Matrix.one_apply]

/-- Products (10)–(11) in the notation of the 2021 paper and the transition order of 2020. -/
theorem F_source_products (n : ℝ) (p : Params) (a : Rod) {x : ℝ}
    (hx : ∀ i, x - endpoint p i ≠ 0) :
    let P := fun i => transition n p i x
    F n p a x = match a with
      | .left => -infinityMatrix⁻¹ * (P .first * P .second * P .third)ᵀ
      | .horizon => -((P .first)⁻¹ * infinityMatrix⁻¹) * (P .second * P .third)ᵀ
      | .finite => -((P .first * P .second)⁻¹ * infinityMatrix⁻¹) * (P .third)ᵀ
      | .right => -((P .first * P .second * P .third)⁻¹ * infinityMatrix⁻¹) := by
  cases a <;> simp only [F, product, infinity_inverse, Matrix.mul_inv_rev, Matrix.mul_assoc,
    transition_inverse _ _ _ (hx _)]

/-- Ordinary and cleared transfer products agree away from the three junctions. -/
theorem adaptedF_fraction (n : ℝ) (p : Params) (a : Rod) {x : ℝ}
    (hx : ∀ i, x - endpoint p i ≠ 0) :
    adaptedF n p a x = (commonDen p x)⁻¹ • numerator n p a x := by
  have ht (i) := (transition_fraction n p i (hx i)).1
  have hu (i) := (transition_fraction n p i (hx i)).2
  cases a <;>
    simp only [adaptedF, adapt, F, numerator, product, ht, hu, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.transpose_smul, smul_smul, ← smul_neg, commonDen,
      _root_.mul_inv_rev] <;>
    congr 1 <;> ring

theorem regularized_fraction (n : ℝ) (p : Params) (a : Rod) (i : Junction)
    (r c : Fin 3) {x : ℝ} (hx : ∀ j, x - endpoint p j ≠ 0) :
    ((x - endpoint p i) / 2) * adaptedF n p a x r c =
      numerator n p a x r c / (2 * otherFactors p i x) := by
  rw [adaptedF_fraction n p a hx, Matrix.smul_apply, smul_eq_mul]
  cases i <;> dsimp only [otherFactors, commonDen] <;>
    field_simp [hx .first, hx .second, hx .third]

/-- The denominator left after cancelling the pole is nonzero at its junction. -/
theorem otherFactors_ne_zero (p : Params) (hh : 0 < lamH p) (hd : 0 < p.lamD)
    (i : Junction) : otherFactors p i (endpoint p i) ≠ 0 := by
  cases i <;> simp only [otherFactors, endpoint] <;> apply mul_ne_zero <;> linarith

#print axioms F_source_products
#print axioms transition_inverse
#print axioms adaptedF_fraction
#print axioms regularized_fraction

end
end VacuumBlackHoles.FourRod
