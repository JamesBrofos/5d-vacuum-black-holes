import BlackLens.FiveRodOriginalCubics
import BlackLens.FiveRodExtremalSmooth

/-! A strictly positive homogeneous cubic certificate for each adapted
diagonal on its whole open rod, including the two exterior half-lines. -/
namespace BlackLens.FiveRod.OpenRods
noncomputable section
open Matrix Extremal
open scoped Matrix Topology
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def derivative (f : Fin 4→ℝ) (x : ℝ) := (3*f 3*x+2*f 2)*x+f 1

def bounded (σ l u : ℝ) (f : Fin 4→ℝ) : Fin 4→ℝ :=
  ![σ*cubic f l,σ*(3*cubic f l+(u-l)*derivative f l),
    σ*(3*cubic f u-(u-l)*derivative f u),σ*cubic f u]

/-- On bounded rods these are the coefficients in the homogeneous coordinates
(u−y,y−l). On each exterior they are the ordinary coefficients in the
nonnegative distance from the finite endpoint. -/
def weight (n : ℝ) (p : Data) (r : Rod) : Fin 4→ℝ :=
  let f := coefficients n p r
  let l := p.h+p.lamD
  let u := l+p.e
  match r with
  | .L => ![f 0,-f 1,f 2,-f 3]
  | .H => bounded 1 0 p.h f
  | .D => bounded 1 p.h l f
  | .E => bounded (-1) l u f
  | .R => ![cubic f u,derivative f u,f 2+3*f 3*u,f 3]

def certificate (n : ℝ) (p : Data) : Prop := ∀ r i, 0<weight n p r i

def interior (p : Data) (r : Rod) (y : ℝ) : Prop :=
  match r with
  | .L => y<0
  | .H => 0<y ∧ y<p.h
  | .D => p.h<y ∧ y<p.h+p.lamD
  | .E => p.h+p.lamD<y ∧ y<p.h+p.lamD+p.e
  | .R => p.h+p.lamD+p.e<y

/-- The sign of the adapted diagonal encodes the axis and horizon determinant
signs in (17)–(18). The quantifier ranges over the full original spectral rods. -/
def OpenSignature (n : ℝ) (p : Data) : Prop :=
  ∀ r y, interior p r y →
    if r=Rod.H then adaptedF n p r y 2 2<0 else 0<adaptedF n p r y 2 2

private theorem bounded_positive (σ l y u : ℝ) (f : Fin 4→ℝ) (hl : l<y) (hu : y<u)
    (h : ∀ i, 0<bounded σ l u f i) : 0<σ*cubic f y := by
  have eq : (u-l)^3*(σ*cubic f y) =
      (u-y)^3*bounded σ l u f 0+(u-y)^2*(y-l)*bounded σ l u f 1+
      (u-y)*(y-l)^2*bounded σ l u f 2+(y-l)^3*bounded σ l u f 3 := by
    simp [bounded,cubic,derivative]
    ring
  have pos : 0<u-y := sub_pos.mpr hu
  have neg : 0<y-l := sub_pos.mpr hl
  have v0 := h 0
  have v1 := h 1
  have v2 := h 2
  have v3 := h 3
  apply (mul_pos_iff_of_pos_left (pow_pos (sub_pos.mpr (lt_trans hl hu)) 3)).mp
  rw [eq]
  positivity

private theorem left_positive (n : ℝ) (p : Data) (y : ℝ) (hy : y<0)
    (h : ∀ i, 0<weight n p .L i) : 0<cubic (coefficients n p .L) y := by
  let f := coefficients n p .L
  have eq : cubic f y=weight n p .L 0+(-y)*weight n p .L 1+(-y)^2*weight n p .L 2+
      (-y)^3*weight n p .L 3 := by simp [weight,cubic,f]; ring
  rw [eq]
  have sg : 0< -y := neg_pos.mpr hy
  have a := h 0
  have b := h 1
  have c := h 2
  have d := h 3
  positivity

private theorem right_positive (n : ℝ) (p : Data) (y : ℝ) (hy : p.h+p.lamD+p.e<y)
    (h : ∀ i, 0<weight n p .R i) : 0<cubic (coefficients n p .R) y := by
  let u := p.h+p.lamD+p.e
  let f := coefficients n p .R
  have eq : cubic f y=weight n p .R 0+(y-u)*weight n p .R 1+(y-u)^2*weight n p .R 2+
      (y-u)^3*weight n p .R 3 := by simp [weight,cubic,derivative,f,u]; ring
  rw [eq]
  have sg : 0<y-u := sub_pos.mpr hy
  have a := h 0
  have b := h 1
  have c := h 2
  have d := h 3
  positivity

theorem certificate.open_signature {n : ℝ} {p : Data} (h : certificate n p)
    (hh : 0<p.h) (hd : 0<p.lamD) (he : 0<p.e) : OpenSignature n p := by
  intro r y hy
  have distinct (i : Corner) : y-endpoint p i≠0 := by
    cases r <;> cases i <;> simp only [interior,endpoint] at hy ⊢ <;> grind
  have fraction : adaptedF n p r y 2 2=cubic (coefficients n p r) y/den p y := by
    rw [adaptedF_fraction n p r distinct,Matrix.smul_apply,smul_eq_mul,diagonal,div_eq_mul_inv]
    exact mul_comm _ _
  rw [fraction]
  have denom : den p y=y*(y-p.h)*(y-(p.h+p.lamD))*(y-(p.h+p.lamD+p.e)) := by
    simp [den,endpoint]
  cases r
  case L =>
    change y<0 at hy
    change 0<_/_
    apply div_pos (left_positive n p y hy (h .L))
    rw [denom]
    exact mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg (mul_pos_of_neg_of_neg hy (by linarith))
      (by linarith)) (by linarith)
  case H =>
    obtain ⟨a,b⟩ := hy
    change _/_<0
    have positive := bounded_positive 1 0 y p.h _ a b (h .H)
    apply div_neg_of_pos_of_neg (by simpa only [one_mul] using positive)
    rw [denom]
    exact mul_neg_of_pos_of_neg (mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg a (by linarith))
      (by linarith)) (by linarith)
  case D =>
    obtain ⟨a,b⟩ := hy
    change 0<_/_
    have positive := bounded_positive 1 p.h y (p.h+p.lamD) _ a b (h .D)
    apply div_pos (by simpa only [one_mul] using positive)
    rw [denom]
    exact mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg (mul_pos (by linarith) (by linarith))
      (by linarith)) (by linarith)
  case E =>
    obtain ⟨a,b⟩ := hy
    change 0<_/_
    have negative := bounded_positive (-1) (p.h+p.lamD) y (p.h+p.lamD+p.e) _ a b (h .E)
    apply div_pos_of_neg_of_neg (by simpa using negative)
    rw [denom]
    exact mul_neg_of_pos_of_neg (mul_pos (mul_pos (by linarith) (by linarith)) (by linarith))
      (by linarith)
  case R =>
    change p.h+p.lamD+p.e<y at hy
    change 0<_/_
    apply div_pos (right_positive n p y hy (h .R))
    rw [denom]
    exact mul_pos (mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)) (by linarith)

#print axioms certificate.open_signature
end
end BlackLens.FiveRod.OpenRods
