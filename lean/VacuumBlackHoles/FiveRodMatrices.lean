import VacuumBlackHoles.RodMatrices
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FunProp

/-! The five same-side rods of 2020 (106), (119), in the variable x = 2k. -/

namespace VacuumBlackHoles.FiveRod

noncomputable section

open Matrix Filter
open scoped Matrix Topology

abbrev Mat := FourRod.Mat

structure Data extends Params where
  e : ℝ
  g0 : ℝ
  g1 : ℝ

def Data.h (p : Data) : ℝ := lamH p.toParams

inductive Rod | L | H | D | E | R deriving DecidableEq
inductive Corner | LH | HD | DE | ER deriving DecidableEq

def lower : Corner → Rod | .LH => .L | .HD => .H | .DE => .D | .ER => .E
def upper : Corner → Rod | .LH => .H | .HD => .D | .DE => .E | .ER => .R

def endpoint (p : Data) : Corner → ℝ
  | .LH => 0 | .HD => p.h | .DE => p.h + p.lamD | .ER => p.h + p.lamD + p.e

def frame : Rod → FourRod.Rod
  | .L => .left | .H => .horizon | .D | .E => .finite | .R => .right

def winding (n : ℝ) : Rod → ℝ | .E => n - 1 | _ => n

def basis (n : ℝ) (p : Data) (a : Rod) := FourRod.basis (winding n a) p.toParams (frame a)
def basisInv (n : ℝ) (p : Data) (a : Rod) := FourRod.basisInv (winding n a) p.toParams (frame a)

def leftPotential (p : Data) : Corner → ℝ × ℝ
  | .LH => (p.w2 - p.f0 - p.g0, -p.w2*p.j1 - p.f1 - p.g1)
  | .HD => (p.j1, p.j2) | .DE => (p.f0,p.f1) | .ER => (p.g0,p.g1)

def rightPotential (n : ℝ) (p : Data) : Corner → ℝ × ℝ
  | .LH | .HD | .DE => (0,0)
  | .ER => (-p.w1 + n*p.f0 + (n-1)*p.g0,
      p.w1*p.j2 - n*(p.lamD+n*p.f1) - (n-1)*(p.e+(n-1)*p.g1))

def block (n : ℝ) (p : Data) (a : Rod) := FourRod.block (winding n a) p.toParams (frame a)
def adj (n : ℝ) (p : Data) (a : Rod) := FourRod.adjBlock (winding n a) p.toParams (frame a)

def transfer (n : ℝ) (p : Data) (i : Corner) (x : ℝ) (rev : Bool) : Mat :=
  let s := x-endpoint p i
  let A := block n p (lower i) (leftPotential p i) s
  let B := block n p (upper i) (rightPotential n p i) s
  if rev then B⁻¹*A else A⁻¹*B

def cleared (n : ℝ) (p : Data) (i : Corner) (x : ℝ) (rev : Bool) : Mat :=
  let s := x-endpoint p i
  if rev then adj n p (upper i) (rightPotential n p i) s * block n p (lower i) (leftPotential p i) s
  else adj n p (lower i) (leftPotential p i) s * block n p (upper i) (rightPotential n p i) s

theorem transfer_eq (n : ℝ) (p : Data) (i : Corner) {x : ℝ} (hx : x-endpoint p i ≠ 0) (rev : Bool) :
    transfer n p i x rev = (x-endpoint p i)⁻¹ • cleared n p i x rev := by
  cases rev <;> simp [transfer, cleared, block, adj, FourRod.block_inverse _ _ _ _ hx]

def product (f g : Corner → Mat) : Rod → Mat
  | .L => -FourRod.infinityMatrix * (f .LH * f .HD * f .DE * f .ER)ᵀ
  | .H => -(g .LH * FourRod.infinityMatrix) * (f .HD * f .DE * f .ER)ᵀ
  | .D => -(g .HD * g .LH * FourRod.infinityMatrix) * (f .DE * f .ER)ᵀ
  | .E => -(g .DE * g .HD * g .LH * FourRod.infinityMatrix) * (f .ER)ᵀ
  | .R => -(g .ER * g .DE * g .HD * g .LH * FourRod.infinityMatrix)

def adapt (n : ℝ) (p : Data) (a : Rod) (A : Mat) := basisInv n p a * A * (basisInv n p a)ᵀ

def adaptedF (n : ℝ) (p : Data) (a : Rod) (x : ℝ) : Mat :=
  adapt n p a (product (fun i => transfer n p i x false) (fun i => transfer n p i x true) a)

def numerator (n : ℝ) (p : Data) (a : Rod) (x : ℝ) : Mat :=
  adapt n p a (product (fun i => cleared n p i x false) (fun i => cleared n p i x true) a)

def den (p : Data) (x : ℝ) := (x-endpoint p .LH)*(x-endpoint p .HD)*(x-endpoint p .DE)*(x-endpoint p .ER)

def other (p : Data) (i : Corner) (x : ℝ) :=
  match i with
  | .LH => (x-endpoint p .HD)*(x-endpoint p .DE)*(x-endpoint p .ER)
  | .HD => (x-endpoint p .LH)*(x-endpoint p .DE)*(x-endpoint p .ER)
  | .DE => (x-endpoint p .LH)*(x-endpoint p .HD)*(x-endpoint p .ER)
  | .ER => (x-endpoint p .LH)*(x-endpoint p .HD)*(x-endpoint p .DE)

theorem adaptedF_fraction (n : ℝ) (p : Data) (a : Rod) {x : ℝ} (hx : ∀ i, x-endpoint p i ≠ 0) :
    adaptedF n p a x = (den p x)⁻¹ • numerator n p a x := by
  cases a <;> simp only [adaptedF, numerator, adapt, product, transfer_eq _ _ _ (hx _),
    Matrix.smul_mul, Matrix.mul_smul, Matrix.transpose_smul, smul_smul, ← smul_neg, den,
    _root_.mul_inv_rev] <;> congr 1 <;> ring

def entry (n : ℝ) (p : Data) (a : Rod) (i : Corner) (r c : Fin 3) : ℝ :=
  numerator n p a (endpoint p i) r c / (2*other p i (endpoint p i))

def residue (n : ℝ) (p : Data) (a : Rod) (i : Corner) : ℝ := entry n p a i 2 2

theorem other_ne (p : Data) (hh : 0 < p.h) (hd : 0 < p.lamD) (he : 0 < p.e) (i : Corner) :
    other p i (endpoint p i) ≠ 0 := by
  cases i <;> simp only [other, endpoint] <;>
    apply mul_ne_zero <;> first | (apply mul_ne_zero <;> linarith) | linarith

theorem regularized (n : ℝ) (p : Data) (a : Rod) (i : Corner) (r c : Fin 3) {x : ℝ}
    (hx : ∀ j, x-endpoint p j ≠ 0) :
    ((x-endpoint p i)/2)*adaptedF n p a x r c = numerator n p a x r c/(2*other p i x) := by
  rw [adaptedF_fraction n p a hx, Matrix.smul_apply, smul_eq_mul]
  cases i <;> dsimp only [other, den] <;> field_simp [hx .LH, hx .HD, hx .DE, hx .ER]
/-- The numerator of the residue of a single transition in x. At s=0 the
cleared inverse has only its final column, so this product has rank at most one. -/
def poleFactor (n : ℝ) (p : Data) (i : Corner) (rev : Bool) : Mat :=
  let source := if rev then upper i else lower i
  let target := if rev then lower i else upper i
  let f := if rev then rightPotential n p i else leftPotential p i
  let g := if rev then leftPotential p i else rightPotential n p i
  let col : Mat := !![0,0,f.1; 0,0,f.2; 0,0,1]
  basis n p source * col * basisInv n p source * block n p target g 0

theorem poleFactor_eq (n : ℝ) (p : Data) (i : Corner) (rev : Bool) :
    poleFactor n p i rev = cleared n p i (endpoint p i) rev := by
  cases rev <;> simp [poleFactor, cleared, adj, FourRod.adjBlock, FourRod.adjCore, basis, basisInv]

def endpointFactor (n : ℝ) (p : Data) (pole i : Corner) (rev : Bool) : Mat :=
  if i = pole then poleFactor n p i rev else transfer n p i (endpoint p pole) rev

theorem endpoint_distinct (p : Data) (hh : 0 < p.h) (hd : 0 < p.lamD) (he : 0 < p.e)
    (i j : Corner) (hne : i ≠ j) : endpoint p i - endpoint p j ≠ 0 := by
  cases i <;> cases j <;> simp_all [endpoint] <;> linarith

private theorem homogeneous (n : ℝ) (p : Data) (a : Rod) (f g : Corner → Mat) (c : Corner → ℝ) :
    adapt n p a (product (fun i => c i • f i) (fun i => c i • g i) a) =
    (c .LH * c .HD * c .DE * c .ER) • adapt n p a (product f g a) := by
  cases a <;> simp only [adapt, product, Matrix.smul_mul, Matrix.mul_smul, Matrix.transpose_smul,
    smul_smul, ← smul_neg] <;> congr 1 <;> ring

/-- At each of the four endpoints this computes both incident residues from
the pole factor and three ordinary common-endpoint transfers. -/
theorem endpoint_contraction (n : ℝ) (p : Data) (a : Rod) (i : Corner) (r c : Fin 3)
    (hh : 0 < p.h) (hd : 0 < p.lamD) (he : 0 < p.e) :
    entry n p a i r c = (adapt n p a (product (fun j => endpointFactor n p i j false)
      (fun j => endpointFactor n p i j true) a)) r c / 2 := by
  let w : Corner → ℝ := fun j => if j = i then 1 else (endpoint p i - endpoint p j)⁻¹
  have hw (j : Corner) (rev : Bool) :
      endpointFactor n p i j rev = w j • cleared n p j (endpoint p i) rev := by
    by_cases hji : j = i
    · subst j; simp [endpointFactor, poleFactor_eq, w]
    · simp [endpointFactor, w, hji, transfer_eq _ _ _ (endpoint_distinct p hh hd he i j (Ne.symm hji))]
  have hprod : w .LH * w .HD * w .DE * w .ER = (other p i (endpoint p i))⁻¹ := by
    cases i <;> simp [w, other] <;> ring
  simp only [hw, homogeneous, hprod, Matrix.smul_apply, smul_eq_mul, entry, numerator]
  ring

def gaugeEntry (n : ℝ) (p : Data) (i : Corner) (c : Fin 3) : ℝ :=
  2 * entry n p (upper i) i 2 c

def lowerValue (n : ℝ) (p : Data) (i : Corner) (c : Fin 3) : ℝ :=
  entry n p (upper i) i 2 c / residue n p (upper i) i

theorem lower_gauge_equations (n : ℝ) (p : Data) (i : Corner)
    (hp : residue n p (upper i) i ≠ 0) :
    (lowerValue n p i 0 = 0 ∧ lowerValue n p i 1 = 0) ↔
    (gaugeEntry n p i 0 = 0 ∧ gaugeEntry n p i 1 = 0) := by
  simp [lowerValue, gaugeEntry, hp]

#print axioms endpoint_contraction
#print axioms lower_gauge_equations
#print axioms regularized

end
end VacuumBlackHoles.FiveRod
