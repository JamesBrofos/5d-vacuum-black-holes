import VacuumBlackHoles.FiveRodReductionCharges

/-! Spatial contractions giving the two incident residues at each axis corner.
All entries are polynomials after clearing the four original pole factors. -/

namespace VacuumBlackHoles.FiveRod.CornerSpatial
noncomputable section
open Matrix
open scoped Matrix

abbrev Vec := ℝ × ℝ
def D (n : ℝ) : Vec := (n,1)
def E (n : ℝ) : Vec := (n-1,1)
def R : Vec := (1,0)
def Y (p : Data) := p.h+p.lamD
def Z (p : Data) := Y p+p.e
def S (p : Data) := p.lamD+p.e
def X (p : Data) := p.lamD+p.f1
def leftTime (p : Data) := p.w2-p.f0-p.g0
def rightSpatial (n : ℝ) (p : Data) := (rightPotential n p .ER).2

private def leftX (n : ℝ) (p : Data) (y : ℝ) :=
  block n p .L (leftPotential p .LH) (y-endpoint p .LH)
private def rightX (n : ℝ) (p : Data) (y : ℝ) :=
  block n p .R (rightPotential n p .ER) (y-endpoint p .ER)
private def core (n : ℝ) (p : Data) (y : ℝ) :=
  finiteNum n p .H true y * leftX n p y * FourRod.infinityMatrix

private def ungroup (n : ℝ) (p : Data) (a : FiniteRod) (rev : Bool) (y : ℝ) : Mat :=
  let l := y - endpoint p a.lo
  let h := y - endpoint p a.hi
  if rev then block n p a.rod (leftPotential p a.hi) h * adj n p a.rod (0,0) l
  else block n p a.rod (0,0) l * adj n p a.rod (leftPotential p a.hi) h

set_option maxHeartbeats 3000000 in
private theorem ungroup_eq (n : ℝ) (p : Data) (a : FiniteRod) (rev : Bool) (y : ℝ) :
    ungroup n p a rev y = finiteNum n p a rev y := by
  cases a <;> cases rev <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [ungroup, finiteNum, signedJump, jump_formula, poleAt, FiniteRod.lo,
      FiniteRod.hi, FiniteRod.rod, FiniteRod.length, leftPotential, endpoint, adj, block,
      basis, basisInv, winding, frame, FourRod.basis, FourRod.basisInv, FourRod.block,
      FourRod.adjBlock, FourRod.core, FourRod.adjCore] <;> ring

private def al (n : ℝ) (p : Data) (a : FiniteRod) (y : ℝ) :=
  adj n p a.rod (0,0) (y-endpoint p a.lo)
private def au (n : ℝ) (p : Data) (a : FiniteRod) (y : ℝ) :=
  adj n p a.rod (leftPotential p a.hi) (y-endpoint p a.hi)

private theorem grouped_D (n : ℝ) (p : Data) (y : ℝ) :
    numerator n p .D y =
    -(basisInv n p .D * al n p .D y * core n p y * (rightX n p y)ᵀ *
      (finiteNum n p .E false y)ᵀ * (au n p .D y)ᵀ * (basisInv n p .D)ᵀ) := by
  simp only [core, ← ungroup_eq, ungroup, numerator, adapt, product, cleared, lower, upper,
    leftX, rightX, al, au, FiniteRod.lo, FiniteRod.hi, FiniteRod.rod, rightPotential,
    Bool.false_eq_true, ↓reduceIte, Matrix.transpose_mul, Matrix.mul_neg, Matrix.neg_mul,
    Matrix.mul_assoc]

private theorem grouped_E (n : ℝ) (p : Data) (y : ℝ) :
    numerator n p .E y =
    -(basisInv n p .E * al n p .E y * finiteNum n p .D true y * core n p y *
      (rightX n p y)ᵀ * (au n p .E y)ᵀ * (basisInv n p .E)ᵀ) := by
  simp only [core, ← ungroup_eq, ungroup, numerator, adapt, product, cleared, lower, upper,
    leftX, rightX, al, au, FiniteRod.lo, FiniteRod.hi, FiniteRod.rod, rightPotential,
    Bool.false_eq_true, ↓reduceIte, Matrix.transpose_mul, Matrix.mul_neg, Matrix.neg_mul,
    Matrix.mul_assoc]

private theorem grouped_R (n : ℝ) (p : Data) (y : ℝ) :
    numerator n p .R y =
    -(basisInv n p .R * adj n p .R (rightPotential n p .ER) (y-endpoint p .ER) *
      finiteNum n p .E true y * finiteNum n p .D true y * core n p y * (basisInv n p .R)ᵀ) := by
  simp only [core, ← ungroup_eq, ungroup, numerator, adapt, product, cleared, lower, upper,
    leftX, FiniteRod.lo, FiniteRod.hi, FiniteRod.rod, rightPotential,
    ↓reduceIte, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]

/-- Numerators of the two columns in the spatial block, evaluated on a spatial row. -/
private def prCore (W : Mat) (v : Vec) := -(v.1*W 1 1+v.2*W 2 1)
private def qrCore (W : Mat) (f : ℝ) (v : Vec) :=
  v.1*(f*W 1 1-W 1 2)+v.2*(f*W 2 1-W 2 2)

def H1 (n : ℝ) (p : Data) :=
  n*p.lamD+(n-1)*p.e+(n^2-1)*p.f1+((n-1)^2-1)*p.g1
def timeTerm (n : ℝ) (p : Data) :=
  p.f0+p.g0-p.w2-p.w1*(H1 n p-p.j1*p.w2-p.j2*p.w1)
def pr (p : Data) (y : ℝ) (v : Vec) :=
  v.1*(y+p.j1*p.w1)+v.2*p.j2*p.w1
def qr (n : ℝ) (p : Data) (y : ℝ) (v : Vec) :=
  v.1*(y*(H1 n p-p.j2*p.w1)-p.j1*timeTerm n p)+
  v.2*(y*(y+p.j2*p.w2)-p.j2*timeTerm n p)
def bilinear (n : ℝ) (p : Data) (y : ℝ) (u v : Vec) :=
  -(y-Z p)*pr p y u*v.1+qr n p y u*v.2

set_option maxHeartbeats 2000000 in
private theorem core_columns (n : ℝ) (p : Data) (y : ℝ) (v : Vec) :
    prCore (core n p y) v = pr p y v ∧
    qrCore (core n p y) (rightSpatial n p) v = qr n p y v := by
  constructor <;> simp [prCore, qrCore, core, finiteNum, signedJump, jump_formula, leftX,
    poleAt, FiniteRod.lo, FiniteRod.hi, FiniteRod.rod, FiniteRod.length, leftPotential,
    endpoint, block, basis, basisInv, frame, FourRod.block, FourRod.basis,
    FourRod.basisInv, FourRod.core, FourRod.infinityMatrix, Matrix.mul_apply, Fin.sum_univ_three,
    rightSpatial, rightPotential, H1, timeTerm, pr, qr, Data.h, lamH] <;> ring

def sigma (n : ℝ) (p : Data) : Vec := (p.e+p.g1*(n-1),p.g1)
def lambda (n : ℝ) (p : Data) (s : ℝ) : Vec := (s*(n-1)-X p*n,s-X p)
def nu (n : ℝ) (p : Data) : Vec :=
  (p.e*S p+p.g1*S p*(n-1)+(p.e*p.f1-X p*p.g1)*n,
   p.g1*S p+p.e*p.f1-X p*p.g1)

def top (n : ℝ) (p : Data) (a : Rod) (i : Corner) (u v : Fin 3) :=
  numerator n p a (endpoint p i) u v

local macro "expand_outer" : tactic =>
  `(tactic| (simp [basisInv, al, au, finiteNum, signedJump, jump_formula, poleAt, FiniteRod.lo,
    FiniteRod.hi, FiniteRod.rod, FiniteRod.length, adj, block, basis, frame, winding, leftPotential,
    rightPotential, FourRod.basis, FourRod.basisInv, FourRod.block, FourRod.adjBlock,
    FourRod.adjCore, FourRod.core, rightX, Matrix.transpose_apply, Matrix.mul_apply,
    Matrix.vecMul_apply_eq_sum, Matrix.smul_apply, Matrix.one_apply, Fin.sum_univ_three,
    rightSpatial, endpoint, D, E, R, X, S, Y, Z, prCore, qrCore,
    sigma, lambda, nu] <;> ring))

set_option maxHeartbeats 3500000 in
theorem inner_entries (n : ℝ) (p : Data) :
    top n p .D .DE 2 2 = bilinear n p (Y p) (D n) (sigma n p) ∧
    top n p .E .DE 2 2 = -bilinear n p (Y p) (lambda n p p.lamD) (E n) ∧
    top n p .E .DE 2 1 = -bilinear n p (Y p) (lambda n p p.lamD) (sigma n p) ∧
    top n p .E .DE 1 2 = 0 := by
  unfold top bilinear
  simp only [grouped_D, grouped_E, show endpoint p .DE = Y p by rfl,
    ← (core_columns n p (Y p) _).1, ← (core_columns n p (Y p) _).2]
  generalize core n p (Y p) = W
  refine ⟨?_,?_,?_,?_⟩ <;> expand_outer

set_option maxHeartbeats 3500000 in
theorem outer_entries (n : ℝ) (p : Data) :
    top n p .E .ER 2 2 = -qr n p (Z p) (lambda n p (S p)) ∧
    top n p .R .ER 2 2 = pr p (Z p) (nu n p) ∧
    top n p .R .ER 2 1-rightSpatial n p*top n p .R .ER 2 2 = qr n p (Z p) (nu n p) ∧
    top n p .R .ER 1 2 = rightSpatial n p*top n p .R .ER 2 2 := by
  unfold top
  simp only [grouped_E, grouped_R, show endpoint p .ER = Z p by rfl,
    ← (core_columns n p (Z p) _).1, ← (core_columns n p (Z p) _).2]
  generalize core n p (Z p) = W
  refine ⟨?_,?_,?_,?_⟩ <;> expand_outer

#print axioms inner_entries
#print axioms outer_entries
end
end VacuumBlackHoles.FiveRod.CornerSpatial
