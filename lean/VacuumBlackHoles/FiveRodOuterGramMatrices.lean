import VacuumBlackHoles.FiveRodOuterPoles
import VacuumBlackHoles.FiveRodCornerProducts

/-! Three exterior rows and the polynomial matrix measuring their Gram products. -/
namespace VacuumBlackHoles.FiveRod.OuterGram
noncomputable section
open Matrix CornerSpatial
open scoped Matrix

def rightTime (n : ℝ) (p : Data) := -(rightPotential n p .ER).1
def delta (p : Data) (y : ℝ) := y - endpoint p .ER
def shortProduct (n : ℝ) (p : Data) (y : ℝ) :=
  finiteNum n p .D true y * finiteNum n p .H true y
def onOuterAxis (n : ℝ) (M : Mat) (j : Fin 3) := (n-1)*M 1 j + M 2 j

def movingRows (n : ℝ) (p : Data) (y : ℝ) : Mat :=
  !![1,0,rightTime n p; 0,0,1; 0,-1/delta p y,(n-1)+(rightPotential n p .ER).2/delta p y]

def outerDiagonal (n : ℝ) (p : Data) (y : ℝ) (T : Mat) :=
  let v := onOuterAxis n T
  (n-1)*delta p y*v 1 - (leftPotential p .LH).1*v 0 -
    ((leftPotential p .LH).2-(rightPotential n p .ER).2)*v 1 - y*v 2

/-- The first row of the cleared symmetric Gram matrix has an extra factor y-Z. -/
def regularGram (n : ℝ) (p : Data) (y : ℝ) : Mat :=
  let T := shortProduct n p y
  let V := groupedProduct n p true y
  let v := onOuterAxis n T
  let a := rightTime n p
  let t := a*v 1 - v 0
  let z := delta p y
  !![V 0 0-a*V 0 1, -V 0 1, t;
    -z*V 0 1, V 1 1, z*v 1;
    z*t, z*v 1, outerDiagonal n p y T]

def gramNum (n : ℝ) (p : Data) (y : ℝ) : Mat :=
  diagonal ![delta p y,1,1] * regularGram n p y

def leftBlock (n : ℝ) (p : Data) (y : ℝ) :=
  block n p .L (leftPotential p .LH) (y-endpoint p .LH)
def rightBlock (n : ℝ) (p : Data) (y : ℝ) :=
  block n p .R (rightPotential n p .ER) (delta p y)
private def outerR (n : ℝ) (p : Data) (y : ℝ) (V : Mat) :=
  -(basisInv n p .R * adj n p .R (rightPotential n p .ER) (delta p y) *
    V * leftBlock n p y * FourRod.infinityMatrix * (basisInv n p .R)ᵀ)
def outerE (n : ℝ) (p : Data) (y : ℝ) (T : Mat) :=
  -(basisInv n p .E * adj n p .E (0,0) (y-endpoint p .DE) * T *
    leftBlock n p y * FourRod.infinityMatrix * (rightBlock n p y)ᵀ *
    (adj n p .E (leftPotential p .ER) (delta p y))ᵀ * (basisInv n p .E)ᵀ)

set_option maxHeartbeats 3000000 in
theorem pair_reverse (n : ℝ) (p : Data) (b : FiniteRod) (y : ℝ) :
    block n p b.rod (leftPotential p b.hi) (y-endpoint p b.hi) *
    adj n p b.rod (0,0) (y-endpoint p b.lo) = finiteNum n p b true y := by
  cases b <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [finiteNum, signedJump, jump_formula, poleAt, FiniteRod.lo, FiniteRod.hi, FiniteRod.rod,
      FiniteRod.length, leftPotential, endpoint, adj, block, basis, basisInv, winding, frame,
      FourRod.basis, FourRod.basisInv, FourRod.block, FourRod.adjBlock, FourRod.core, FourRod.adjCore] <;> ring

private theorem grouped_R (n : ℝ) (p : Data) (y : ℝ) :
    numerator n p .R y = outerR n p y (groupedProduct n p true y) := by
  simp only [groupedProduct, outerR, ← pair_reverse, numerator, adapt, product, cleared, lower,
    upper, leftBlock, FiniteRod.lo, FiniteRod.hi, FiniteRod.rod, rightPotential, delta,
    ↓reduceIte, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]

theorem grouped_E (n : ℝ) (p : Data) (y : ℝ) :
    numerator n p .E y = outerE n p y (shortProduct n p y) := by
  simp only [shortProduct, outerE, ← pair_reverse, numerator, adapt, product, cleared,
    lower, upper, leftBlock, rightBlock, FiniteRod.lo, FiniteRod.hi, FiniteRod.rod,
    rightPotential, delta, Bool.false_eq_true, ↓reduceIte, Matrix.transpose_mul,
    Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]

local macro "expand_frames" : tactic =>
  `(tactic| (simp [outerR, outerE, leftBlock, rightBlock, basisInv, adj, block, basis, frame,
    winding, FourRod.basis, FourRod.basisInv, FourRod.block, FourRod.adjBlock, FourRod.core,
    FourRod.adjCore, FourRod.infinityMatrix, Matrix.mul_apply, Matrix.vecMul_apply_eq_sum,
    Fin.sum_univ_three, endpoint, rightTime, movingRows, delta, outerDiagonal, onOuterAxis]))

theorem original_diagonals (n : ℝ) (p : Data) (y : ℝ) :
    numerator n p .R y 2 2 = groupedProduct n p true y 1 1 ∧
    numerator n p .E y 2 2 = outerDiagonal n p y (shortProduct n p y) := by
  rw [grouped_R, grouped_E]
  generalize groupedProduct n p true y = V
  generalize shortProduct n p y = T
  constructor <;> expand_frames
  all_goals ring

private theorem project_factor (n : ℝ) (p : Data) (y : ℝ) (T : Mat) (j : Fin 3) :
    onOuterAxis n (finiteNum n p .E true y*T) j = delta p y * onOuterAxis n T j := by
  simp [onOuterAxis, finiteNum, signedJump, jump_formula, poleAt, FiniteRod.lo,
    FiniteRod.hi, FiniteRod.rod, FiniteRod.length, leftPotential, endpoint, basis, basisInv, frame,
    winding, FourRod.basis, FourRod.basisInv, delta, Matrix.mul_apply,
    Fin.sum_univ_three, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply]
  ring

private theorem contracted (n : ℝ) (p : Data) (y : ℝ) (V : Mat) (hy : delta p y ≠ 0) :
    let G := movingRows n p y * outerR n p y V * (movingRows n p y)ᵀ
    let a := rightTime n p
    let z := delta p y
    let v := onOuterAxis n V
    G 0 0 = z*(V 0 0-a*V 0 1) ∧ G 0 1 = -z*V 0 1 ∧
    G 2 0 = a*v 1-v 0 ∧ G 1 1 = V 1 1 ∧ G 2 1 = v 1 ∧
    z*G 2 2 = outerDiagonal n p y V := by
  have hn : y-(p.h+p.lamD+p.e) ≠ 0 := hy
  dsimp only
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> expand_frames <;> field_simp [hn] <;> ring

set_option maxHeartbeats 1400000 in
theorem gram_congruence (n : ℝ) (p : Data) (y : ℝ) (hy : delta p y ≠ 0)
    (hs : (numerator n p .R y).IsSymm) :
    gramNum n p y = movingRows n p y * numerator n p .R y * (movingRows n p y)ᵀ := by
  let M := numerator n p .R y
  let W := movingRows n p y
  let G := W*M*Wᵀ
  have sym : Gᵀ = G := by simp only [G, Matrix.transpose_mul, Matrix.transpose_transpose,
    show Mᵀ=M from hs.eq, Matrix.mul_assoc]
  have cs := contracted n p y (groupedProduct n p true y) hy
  rw [← grouped_R] at cs
  change G 0 0 = _ ∧ G 0 1 = _ ∧ G 2 0 = _ ∧ G 1 1 = _ ∧ G 2 1 = _ ∧
    delta p y * G 2 2 = _ at cs
  obtain ⟨h00,h01,h20,h11,h21,h22⟩ := cs
  have v (j : Fin 3) : onOuterAxis n (groupedProduct n p true y) j =
      delta p y * onOuterAxis n (shortProduct n p y) j := by
    simpa only [groupedProduct, shortProduct, ↓reduceIte, Matrix.mul_assoc] using
      project_factor n p y (shortProduct n p y) j
  simp only [v] at h20 h21
  have dd : outerDiagonal n p y (groupedProduct n p true y) =
      delta p y * outerDiagonal n p y (shortProduct n p y) := by
    simp only [outerDiagonal, v]; ring
  rw [dd, mul_right_inj' hy] at h22
  have s (i j : Fin 3) : G j i = G i j := congrFun (congrFun sym i) j
  change gramNum n p y = G
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [gramNum, regularGram, Matrix.diagonal_mul, h00, h01, h20, h11, h21, h22,
      ← s 1 0, ← s 0 2, ← s 1 2] <;> ring

theorem gram_outer (n : ℝ) (p : Data) :
    gramNum n p (endpoint p .ER) =
      diagonal ![0, numerator n p .R (endpoint p .ER) 2 2, numerator n p .E (endpoint p .ER) 2 2] := by
  obtain ⟨r,e⟩ := original_diagonals n p (endpoint p .ER)
  rw [r,e]
  ext i j
  fin_cases i <;> fin_cases j <;> simp only [gramNum, Matrix.diagonal_mul] <;>
    simp [regularGram, delta, Matrix.diagonal]

#print axioms gram_congruence
#print axioms gram_outer
end
end VacuumBlackHoles.FiveRod.OuterGram
