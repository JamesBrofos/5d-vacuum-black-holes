import Mathlib.Algebra.Order.Star.Real
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Tactic

/-! Determinant estimates for arbitrary finite collections of real pole columns. -/

namespace VacuumBlackHoles.GeneralGram
noncomputable section
open Matrix
open scoped Matrix BigOperators

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι]

/-- The moment contribution of a real column with its (nonnegative) residue magnitude. -/
def square (q : ℝ) (u : ι → ℝ) : Matrix ι ι ℝ := q • vecMulVec u u

omit [Fintype ι] [DecidableEq ι] in
theorem square_entry (q : ℝ) (u : ι → ℝ) (i j : ι) :
    square q u i j = q * (u i * u j) := rfl

omit [DecidableEq ι] in
theorem square_nonneg (q : ℝ) (hq : 0 ≤ q) (u : ι → ℝ) : (square q u).PosSemidef := by
  simpa [square] using (posSemidef_vecMulVec_self_star u).smul hq

/-- Adding the square of one column increases the determinant of a positive
definite Gram matrix. This is the rank-one matrix determinant lemma. -/
private theorem det_le_add_unweighted {A : Matrix ι ι ℝ} (hA : A.PosDef) (x : ι → ℝ) :
    A.det ≤ (A + vecMulVec x x).det := by
  have hdet : IsUnit A.det := isUnit_iff_ne_zero.mpr hA.det_pos.ne'
  rw [vecMulVec_eq Unit, det_add_replicateCol_mul_replicateRow hdet,
    Matrix.mul_assoc, ← replicateCol_mulVec, det_unique (n := Unit)]
  have hpos : 0 ≤ x ⬝ᵥ (A⁻¹ *ᵥ x) := by
    simpa using hA.inv.posSemidef.dotProduct_mulVec_nonneg x
  simpa only [Matrix.add_apply, Matrix.one_apply_eq, replicateRow_mul_replicateCol_apply] using
    (le_mul_of_one_le_right hA.det_pos.le (show 1 ≤ 1 + x ⬝ᵥ (A⁻¹ *ᵥ x) by linarith))

theorem det_le_add_square {A : Matrix ι ι ℝ} (hA : A.PosDef) (q : ℝ) (hq : 0 ≤ q)
    (u : ι → ℝ) : A.det ≤ (A + square q u).det := by
  have eq : square q u = vecMulVec (fun i => Real.sqrt q * u i) (fun i => Real.sqrt q * u i) := by
    ext i j
    change q * (u i*u j) = (Real.sqrt q*u i)*(Real.sqrt q*u j)
    calc _ = Real.sqrt q ^ 2 * (u i*u j) := by rw [Real.sq_sqrt hq]
         _ = _ := by ring
  rw [eq]
  exact det_le_add_unweighted hA _

/-- The determinant of a chosen square block of columns gives a lower bound
after adding any finite collection of nonnegative weighted squares. -/
theorem det_le_sum_squares (s : Finset κ) (q : κ → ℝ) (u : κ → ι → ℝ)
    (hq : ∀ i ∈ s, 0 ≤ q i) {A : Matrix ι ι ℝ} (hA : A.PosDef) :
    A.det ≤ (A + ∑ i ∈ s, square (q i) (u i)).det := by
  classical
  induction s using Finset.induction_on generalizing A with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, ← add_assoc]
    have hqi := hq i (Finset.mem_insert_self _ _)
    exact (det_le_add_square hA _ hqi _).trans
      (ih (fun j hj => hq _ (Finset.mem_insert_of_mem hj)) (hA.add_posSemidef (square_nonneg _ hqi _)))

/-- A square family of arbitrary real columns with positive weights. -/
def gram (A : Matrix ι ι ℝ) (q : ι → ℝ) := A * diagonal q * Aᵀ

theorem gram_eq_squares (A : Matrix ι ι ℝ) (q : ι → ℝ) :
    gram A q = ∑ j, square (q j) (A.col j) := by
  ext i k
  rw [gram, Matrix.mul_apply, Matrix.sum_apply]
  apply Finset.sum_congr rfl
  intro j _
  rw [Matrix.mul_diagonal, square_entry]
  change (A i j*q j)* A k j = q j*(A i j*A k j)
  ring

theorem gram_det (A : Matrix ι ι ℝ) (q : ι → ℝ) :
    (gram A q).det = A.det ^ 2 * ∏ i, q i := by
  rw [gram, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, Matrix.det_diagonal]
  ring

theorem gram_posDef (A : Matrix ι ι ℝ) (q : ι → ℝ) (hA : A.det ≠ 0) (hq : ∀ i, 0 < q i) :
    (gram A q).PosDef := by
  have hunit : IsUnit A := A.isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr hA)
  simpa only [gram, conjTranspose_eq_transpose_of_trivial] using
    (Matrix.PosDef.diagonal hq).mul_mul_conjTranspose_same (Matrix.vecMul_injective_of_isUnit hunit)

end
end VacuumBlackHoles.GeneralGram
