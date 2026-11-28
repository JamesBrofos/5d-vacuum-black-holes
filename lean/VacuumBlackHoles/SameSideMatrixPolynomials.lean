import VacuumBlackHoles.SameSideMatrices
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Basic.Real.Basic

/-! Leading coefficients of products of any number of collected affine rod
factors yI+B. Their coefficients determine the exterior residue moments. -/
namespace VacuumBlackHoles.SameSide
noncomputable section
open Matrix Polynomial
open scoped Matrix

abbrev Poly := Polynomial ℝ

def polynomialMatrix (xs : List (Mat ℝ)) : Mat Poly :=
  (xs.map (fun B => (X : Poly) • (1 : Mat Poly)+C.mapMatrix B)).prod

def entryCoeff (M : Mat Poly) (n : ℕ) : Mat ℝ := fun i j => (M i j).coeff n

private theorem coeff_constant_mul (B : Mat ℝ) (M : Mat Poly) (n : ℕ) :
    entryCoeff (C.mapMatrix B*M) n=B*entryCoeff M n := by
  ext i j
  simp only [entryCoeff,Matrix.mul_apply,Fin.sum_univ_three,coeff_add,
    RingHom.mapMatrix_apply,Matrix.map_apply,coeff_C_mul]

private theorem coeff_add_matrix (A B : Mat Poly) (n : ℕ) :
    entryCoeff (A+B) n=entryCoeff A n+entryCoeff B n := by ext i j;simp [entryCoeff]

private theorem coeff_x_matrix (A : Mat Poly) (n : ℕ) :
    entryCoeff ((X : Poly) • A) (n+1)=entryCoeff A n := by ext i j;simp [entryCoeff,coeff_X_mul]

private theorem coeff_x_matrix_zero (A : Mat Poly) :
    entryCoeff ((X : Poly) • A) 0=0 := by ext i j;simp [entryCoeff]

private theorem poly_cons (B : Mat ℝ) (xs : List (Mat ℝ)) :
    polynomialMatrix (B::xs)=(X : Poly) • polynomialMatrix xs+C.mapMatrix B*polynomialMatrix xs := by
  simp [polynomialMatrix,add_mul]

private theorem coeff_step (B : Mat ℝ) (xs : List (Mat ℝ)) (n : ℕ) :
    entryCoeff (polynomialMatrix (B::xs)) (n+1)=
      entryCoeff (polynomialMatrix xs) n+B*entryCoeff (polynomialMatrix xs) (n+1) := by
  rw [poly_cons,coeff_add_matrix,coeff_x_matrix,coeff_constant_mul]

theorem higher_coeff_zero (xs : List (Mat ℝ)) (n : ℕ) (hn : xs.length<n) :
    entryCoeff (polynomialMatrix xs) n=0 := by
  induction xs generalizing n with
  | nil =>
    have pos : n≠0 := by simpa using Nat.ne_of_gt hn
    ext i j
    by_cases h : i=j <;> simp [polynomialMatrix,entryCoeff,h,pos,coeff_one]
  | cons B xs ih =>
    cases n with
    | zero => omega
    | succ n =>
      have h₁ : xs.length<n := by simpa using hn
      rw [coeff_step,ih n h₁,ih (n+1) (by omega),mul_zero,add_zero]

theorem leading_matrix (xs : List (Mat ℝ)) :
    entryCoeff (polynomialMatrix xs) xs.length=1 := by
  induction xs with
  | nil => ext i j;by_cases h : i=j <;> simp [polynomialMatrix,entryCoeff,Matrix.one_apply,h]
  | cons B xs ih =>
    rw [List.length_cons,coeff_step,ih,higher_coeff_zero xs (xs.length+1) (by omega),mul_zero,add_zero]

theorem subleading_matrix (B : Mat ℝ) (xs : List (Mat ℝ)) :
    entryCoeff (polynomialMatrix (B::xs)) xs.length=B+xs.sum := by
  induction xs generalizing B with
  | nil =>
    rw [List.length_nil,poly_cons,coeff_add_matrix,coeff_x_matrix_zero,coeff_constant_mul]
    simpa only [List.length_nil,List.sum_nil,add_zero,zero_add,Matrix.mul_one] using
      congrArg (fun T : Mat ℝ => B*T) (leading_matrix [])
  | cons C xs ih =>
    rw [List.length_cons,coeff_step,ih,show xs.length+1=(C::xs).length by rfl,
      leading_matrix,Matrix.mul_one,List.sum_cons,add_comm B]

theorem degree_matrix_entry (xs : List (Mat ℝ)) (i j : Fin 3) :
    ((polynomialMatrix xs) i j).degree<(xs.length+1 : ℕ) := by
  apply (degree_lt_iff_coeff_zero _ _).2
  intro n hn
  exact congrArg (fun A : Mat ℝ => A i j) (higher_coeff_zero xs n (by omega))

theorem evaluate_matrix_product (xs : List (Mat ℝ)) (y : ℝ) :
    (evalRingHom y).mapMatrix (polynomialMatrix xs) =
      (xs.map fun B => y • (1:Mat ℝ)+B).prod := by
  have xmul (A : Mat Poly) : (evalRingHom y).mapMatrix ((X:Poly) • A) =
      y • (evalRingHom y).mapMatrix A := by ext i j;simp
  have constant (B : Mat ℝ) : (evalRingHom y).mapMatrix (C.mapMatrix B)=B := by ext i j;simp
  induction xs with
  | nil => simp [polynomialMatrix,-RingHom.mapMatrix_apply]
  | cons B xs ih =>
    rw [poly_cons,map_add,xmul,map_mul,constant,ih,List.map_cons,List.prod_cons,add_mul,
      Matrix.smul_mul,Matrix.one_mul]

#print axioms leading_matrix
#print axioms subleading_matrix
#print axioms evaluate_matrix_product
end
end VacuumBlackHoles.SameSide
