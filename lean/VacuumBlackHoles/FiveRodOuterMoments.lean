import VacuumBlackHoles.FiveRodOuterGramMatrices
import Mathlib.Tactic.Module

/-! Coefficients at infinity and the three-pole interpolation of the time row. -/
namespace VacuumBlackHoles.FiveRod.OuterGram
noncomputable section
open Matrix CornerSpatial
open scoped Matrix

def gramPole (n : ℝ) (p : Data) (i : Corner) : Mat :=
  (other p i (endpoint p i))⁻¹ • gramNum n p (endpoint p i)

def totalPole (n : ℝ) (p : Data) : Mat :=
  gramPole n p .LH + gramPole n p .HD + gramPole n p .DE + gramPole n p .ER

def infinityGram (a m : ℝ) : Mat :=
  !![a^2-1,a,a*m; a,1,m; a*m,m,m^2-1]

def moment (p : Data) (f : ℝ → ℝ) :=
  f (endpoint p .LH) / other p .LH (endpoint p .LH) +
  f (endpoint p .HD) / other p .HD (endpoint p .HD) +
  f (endpoint p .DE) / other p .DE (endpoint p .DE) +
  f (endpoint p .ER) / other p .ER (endpoint p .ER)

private theorem total_moment (n : ℝ) (p : Data) (i j : Fin 3) :
    totalPole n p i j = moment p (fun y => gramNum n p y i j) := by
  simp [moment, totalPole, gramPole, div_eq_mul_inv, mul_comm]

theorem quartic_moment (p : Data) (hh : 0<p.h) (hd : 0<p.lamD) (he : 0<p.e)
    (A B C D E : ℝ) :
    moment p (fun x => A*x^4+B*x^3+C*x^2+D*x+E) =
      A * (p.h+Y p+Z p) + B := by
  unfold moment
  field_simp [other_ne p hh hd he]
  simp only [other,endpoint,Y,Z]
  ring

theorem cubic_moment (p : Data) (hh : 0<p.h) (hd : 0<p.lamD) (he : 0<p.e)
    (A B C D : ℝ) :
    moment p (fun x => A*x^3+B*x^2+C*x+D) = A := by
  simpa using quartic_moment p hh hd he 0 A B C D

private theorem shifted_quad (p : Data) (hh : 0<p.h) (hd : 0<p.lamD) (he : 0<p.e)
    (A B C : ℝ) :
    moment p (fun x => delta p x * (A*x^2+B*x+C)) = A := by
  convert cubic_moment p hh hd he A (B-Z p*A) (C-Z p*B) (-Z p*C) using 1
  apply congrArg (moment p); funext x
  unfold delta endpoint Z Y; ring

private theorem shifted_monic (p : Data) (hh : 0<p.h) (hd : 0<p.lamD) (he : 0<p.e)
    (B C D : ℝ) :
    moment p (fun x => delta p x * (x^3+B*x^2+C*x+D)) = B+p.h+Y p := by
  convert quartic_moment p hh hd he 1 (B-Z p) (C-Z p*B) (D-Z p*C) (-Z p*D) using 1
  · apply congrArg (moment p); funext x
    unfold delta endpoint Z Y;ring
  · ring

theorem finite_expansions (n : ℝ) (p : Data) :
    ∃ A B C R T : Mat,
    (∀ y, groupedProduct n p true y = y^3 • (1:Mat) + y^2 • A + y • B + C) ∧
    (∀ y, shortProduct n p y = y^2 • (1:Mat) + y • R + T) ∧
    A 0 0 = -1-p.h-Y p ∧ A 0 1 = -rightTime n p := by
  let H := -jump n p .H
  let D := -jump n p .D - p.h • (1:Mat)
  let E := -jump n p .E - Y p • (1:Mat)
  have fh (y : ℝ) : finiteNum n p .H true y = y • (1:Mat)+H := by
    simp [finiteNum,signedJump,poleAt,FiniteRod.lo,endpoint,H]
  have fd (y : ℝ) : finiteNum n p .D true y = y • (1:Mat)+D := by
    simp only [finiteNum,signedJump,poleAt,FiniteRod.lo,endpoint,D,↓reduceIte]
    module
  have fe (y : ℝ) : finiteNum n p .E true y = y • (1:Mat)+E := by
    simp only [finiteNum,signedJump,poleAt,FiniteRod.lo,endpoint,E,Y,↓reduceIte]
    module
  refine ⟨E+D+H, D*H+E*(D+H), E*(D*H), D+H,D*H, ?_,?_,?_,?_⟩
  · intro y
    simp only [groupedProduct, ↓reduceIte, fh,fd,fe, mul_add, add_mul, Matrix.smul_mul,
      Matrix.mul_smul, one_mul,mul_one, Matrix.mul_assoc]
    module
  · intro y
    simp only [shortProduct,fh,fd,mul_add,add_mul,Matrix.smul_mul,Matrix.mul_smul,
      one_mul,mul_one]
    module
  all_goals
    simp [E,D,H,jump_formula,FiniteRod.rod,FiniteRod.hi,FiniteRod.length,basis,basisInv,winding,
      frame,FourRod.basis,FourRod.basisInv,leftPotential,rightPotential,rightTime,Data.h,lamH]
    all_goals ring

private theorem shifted_diagonal (p : Data) (hh : 0<p.h) (hd : 0<p.lamD) (he : 0<p.e)
    (m l k r₀ r₁ r₂ t₀ t₁ t₂ : ℝ) :
    moment p (fun y => m*delta p y*(m*y^2+r₁*y+t₁)-l*(r₀*y+t₀)-
      k*(m*y^2+r₁*y+t₁)-y*(y^2+r₂*y+t₂)) = m^2-1 := by
  convert cubic_moment p hh hd he (m^2-1) (m*(r₁-Z p*m)-k*m-r₂)
    (m*(t₁-Z p*r₁)-l*r₀-k*r₁-t₂) (-m*Z p*t₁-l*t₀-k*t₁) using 1
  apply congrArg (moment p); funext x
  unfold delta Z Y endpoint;ring

/-- Sum of the four residue matrices, computed as the inverse-distance coefficient. -/
theorem total_gram (n : ℝ) (p : Data) (hh : 0 < p.h) (hd : 0 < p.lamD) (he : 0 < p.e) :
    totalPole n p = infinityGram (rightTime n p) (n-1) := by
  obtain ⟨A,B,C,R,T,full,short,aa,ab⟩ := finite_expansions n p
  let a := rightTime n p
  let m := n-1
  let r := onOuterAxis n R
  let t := onOuterAxis n T
  have v₀ (y : ℝ) : onOuterAxis n (shortProduct n p y) 0 = r 0*y+t 0 := by
    simp [short,onOuterAxis,r,t];ring
  have v₁ (y : ℝ) : onOuterAxis n (shortProduct n p y) 1 = m*y^2+r 1*y+t 1 := by
    simp [short,onOuterAxis,r,t,m];ring
  have v₂ (y : ℝ) : onOuterAxis n (shortProduct n p y) 2 = y^2+r 2*y+t 2 := by
    simp [short,onOuterAxis,r,t];ring
  have h00 : totalPole n p 0 0 = a^2-1 := by
    rw [total_moment]
    convert shifted_monic p hh hd he (A 0 0-a*A 0 1) (B 0 0-a*B 0 1) (C 0 0-a*C 0 1) using 1
    · apply congrArg (moment p); funext y
      simp [gramNum,regularGram,Matrix.diagonal_mul,full,a]
      left;ring
    · rw [aa,ab];unfold a;ring
  have h01 : totalPole n p 0 1 = a := by
    rw [total_moment]
    convert shifted_quad p hh hd he (-A 0 1) (-B 0 1) (-C 0 1) using 1
    · apply congrArg (moment p); funext y
      simp [gramNum,regularGram,Matrix.diagonal_mul,full]
      left;ring
    · rw [ab,neg_neg]
  have h02 : totalPole n p 0 2 = a*m := by
    rw [total_moment]
    convert shifted_quad p hh hd he (a*m) (a*r 1-r 0) (a*t 1-t 0) using 1
    apply congrArg (moment p); funext y
    simp [gramNum,regularGram,Matrix.diagonal_mul,v₁,v₀,a]
    left;ring
  have h11 : totalPole n p 1 1 = 1 := by
    rw [total_moment]
    convert cubic_moment p hh hd he 1 (A 1 1) (B 1 1) (C 1 1) using 1
    apply congrArg (moment p); funext y
    simp [gramNum,regularGram,Matrix.diagonal_mul,full];ring
  have h12 : totalPole n p 1 2 = m := by
    rw [total_moment]
    convert shifted_quad p hh hd he m (r 1) (t 1) using 1
    apply congrArg (moment p); funext y
    simp [gramNum,regularGram,Matrix.diagonal_mul,v₁]
  have h22 : totalPole n p 2 2 = m^2-1 := by
    rw [total_moment]
    convert shifted_diagonal p hh hd he m (leftPotential p .LH).1
      ((leftPotential p .LH).2-(rightPotential n p .ER).2) (r 0) (r 1) (r 2) (t 0) (t 1) (t 2) using 1
    apply congrArg (moment p); funext y
    simp [gramNum,regularGram,Matrix.diagonal_mul,outerDiagonal,v₁,v₀,v₂,m]
  have sym (i j : Fin 3) : totalPole n p j i = totalPole n p i j := by
    rw [total_moment,total_moment]
    apply congrArg (moment p);funext y
    fin_cases i <;> fin_cases j <;> simp [gramNum,regularGram,Matrix.diagonal_mul]
  ext i j
  fin_cases i <;> fin_cases j <;>
    first | exact h00 | exact h01 | exact h02 | exact h11 | exact h12 | exact h22 |
      exact (sym 0 1).trans h01 | exact (sym 0 2).trans h02 | exact (sym 1 2).trans h12

#print axioms total_gram
end
end VacuumBlackHoles.FiveRod.OuterGram
