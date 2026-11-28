import VacuumBlackHoles.FiveRodReductionFactors
import Mathlib.Tactic.Module

/-! The first inverse-distance coefficients on L and R in the five-rod system. -/
namespace VacuumBlackHoles.FiveRod
noncomputable section
open Matrix Filter
open scoped Matrix Topology

/-- S and T in the expansion of the ordered finite transfer matrix at infinity. -/
def firstCoefficient (n : ℝ) (p : Data) : Mat := jump n p .H + jump n p .D + jump n p .E

def secondCoefficient (n : ℝ) (p : Data) : Mat :=
  let H := jump n p .H
  let D := jump n p .D
  let E := jump n p .E
  endpoint p .HD • H + endpoint p .DE • D + endpoint p .ER • E + H*D + H*E + D*E

/-- The signed angular momentum determined by each of the two time Ernst quotients. -/
def predictedMomentum (n : ℝ) (p : Data) (rev : Bool) : ℝ :=
  let S := firstCoefficient n p
  let T := secondCoefficient n p
  if rev then (S*S-T) 0 1 - S 0 1 * S 1 1 + endpoint p .ER * S 0 1
  else T 0 2 - S 0 2 * S 2 2

private structure OrderedFactors where
  u : ℝ
  v : ℝ
  w : ℝ
  A : Mat
  B : Mat
  C : Mat

private def factors (n : ℝ) (p : Data) (rev : Bool) : OrderedFactors :=
  if rev then ⟨endpoint p .DE, endpoint p .HD, endpoint p .LH,
    -jump n p .E, -jump n p .D, -jump n p .H⟩
  else ⟨endpoint p .HD, endpoint p .DE, endpoint p .ER, jump n p .H, jump n p .D, jump n p .E⟩

private def OrderedFactors.S (g : OrderedFactors) : Mat := g.A + g.B + g.C
private def OrderedFactors.T (g : OrderedFactors) : Mat :=
  g.u • g.A + g.v • g.B + g.w • g.C + g.A*g.B + g.A*g.C + g.B*g.C

private theorem coefficients_forward (n : ℝ) (p : Data) :
    (factors n p false).S = firstCoefficient n p ∧ (factors n p false).T = secondCoefficient n p :=
  ⟨rfl, rfl⟩

private theorem coefficients_reverse (n : ℝ) (p : Data) :
    (factors n p true).S = -firstCoefficient n p ∧
    (factors n p true).T = firstCoefficient n p * firstCoefficient n p - secondCoefficient n p := by
  constructor
  · simp only [factors, ↓reduceIte, OrderedFactors.S, firstCoefficient]
    abel
  · simp only [factors, ↓reduceIte, OrderedFactors.T, firstCoefficient, secondCoefficient,
      add_mul, mul_add, jump_sq, neg_mul, mul_neg, neg_neg, smul_neg, endpoint, FiniteRod.length]
    module

theorem jump_formula (n : ℝ) (p : Data) (a : FiniteRod) :
    jump n p a =
      basis n p a.rod * !![0,0,-(leftPotential p a.hi).1; 0,0,-(leftPotential p a.hi).2;
        0,0,a.length p] * basisInv n p a.rod := rfl

private theorem exterior_time_from_sum (n : ℝ) (p : Data) (rev : Bool) :
    exteriorTime n p rev = (factors n p rev).S 0 (chargeIndex rev) := by
  cases rev <;>
    simp [exteriorTime, leftPotential, rightPotential, factors, OrderedFactors.S, chargeIndex,
      jump_formula, FiniteRod.rod, FiniteRod.hi, FiniteRod.length, basis, basisInv, frame, winding,
      FourRod.basis, FourRod.basisInv, Data.h, lamH] <;> ring

private def OrderedFactors.sigma (g : OrderedFactors) : ℝ := g.u+g.v+g.w
private def OrderedFactors.M₁ (g : OrderedFactors) : Mat := g.S - g.sigma • 1
private def OrderedFactors.M₂ (g : OrderedFactors) : Mat :=
  g.T - g.sigma • g.S + (g.u*g.v+g.u*g.w+g.v*g.w) • 1
private def OrderedFactors.M₃ (g : OrderedFactors) : Mat :=
  (g.A-g.u • 1)*(g.B-g.v • 1)*(g.C-g.w • 1)

private def OrderedFactors.poly (g : OrderedFactors) (x : ℝ) : Mat :=
  ((x-g.u) • 1 + g.A) * ((x-g.v) • 1 + g.B) * ((x-g.w) • 1 + g.C)

private theorem expansion (g : OrderedFactors) (x : ℝ) :
    g.poly x = x^3 • 1 + x^2 • g.M₁ + x • g.M₂ + g.M₃ := by
  simp only [OrderedFactors.poly, OrderedFactors.M₁, OrderedFactors.M₂, OrderedFactors.M₃,
    OrderedFactors.S, OrderedFactors.T, OrderedFactors.sigma, add_mul, mul_add, sub_mul, mul_sub,
    Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one]
  module

private theorem grouped_poly (n : ℝ) (p : Data) (rev : Bool) (x : ℝ) :
    groupedProduct n p rev x = (factors n p rev).poly x := by cases rev <;> rfl

private theorem cubic_entries (g : OrderedFactors) (i : Fin 3) (hi : 0 ≠ i) (x : ℝ) :
    g.poly x 0 i = g.S 0 i * x^2 + (g.T 0 i - g.sigma * g.S 0 i)*x + g.M₃ 0 i ∧
    g.poly x i i = x^3 + (g.S i i - g.sigma)*x^2 + g.M₂ i i * x + g.M₃ i i := by
  rw [expansion]
  constructor <;>
    simp [OrderedFactors.M₁, OrderedFactors.M₂, hi] <;> ring

private theorem cubic_ratio_limit {l : Filter ℝ}
    (hi : Tendsto (fun z : ℝ => (2*z)⁻¹) l (𝓝 0)) (hz : ∀ᶠ z : ℝ in l, z ≠ 0)
    (a b c d e f s : ℝ) :
    Tendsto (fun z : ℝ =>
      let x := 2*z
      let top := a*x^2 + b*x + c
      let bot := x^3 + d*x^2 + e*x + f
      z * ((a*bot - (x-s)*top)/bot)) l (𝓝 ((a*d-b+s*a)/2)) := by
  let N := fun t : ℝ => a*d-b+s*a + (a*e-c+s*b)*t + (a*f+s*c)*t^2
  let D := fun t : ℝ => 1 + d*t + e*t^2 + f*t^3
  have hc : ContinuousAt (fun t => N t / (2*D t)) 0 := by
    apply ContinuousAt.div <;> dsimp [N,D] <;> first | fun_prop | norm_num
  have lim := hc.tendsto.comp hi
  have hv : N 0 / (2*D 0) = (a*d-b+s*a)/2 := by simp [N,D]
  rw [← hv]
  apply lim.congr'
  filter_upwards [hz] with z h
  let x := 2*z
  have hx : x ≠ 0 := mul_ne_zero (by norm_num) h
  change N x⁻¹ / (2*D x⁻¹) =
    z * ((a*(x^3+d*x^2+e*x+f) - (x-s)*(a*x^2+b*x+c))/(x^3+d*x^2+e*x+f))
  have dn : D x⁻¹ = x⁻¹^3 * (x^3+d*x^2+e*x+f) := by dsimp [D]; field_simp
  have nn : N x⁻¹ = x⁻¹^2 * (a*(x^3+d*x^2+e*x+f) - (x-s)*(a*x^2+b*x+c)) := by
    dsimp [N]; field_simp; ring
  rw [nn, dn]
  generalize a*(x^3+d*x^2+e*x+f) - (x-s)*(a*x^2+b*x+c) = t
  generalize x^3+d*x^2+e*x+f = u
  simp [div_eq_mul_inv, _root_.mul_inv_rev, pow_succ, mul_assoc, mul_comm, mul_left_comm, x, h]

def physicalInfinity (rev : Bool) : Filter ℝ := if rev then atTop else atBot
def HasTimeCharge (n : ℝ) (p : Data) (rev : Bool) (c : ℝ) : Prop :=
  Tendsto (fun z => z * timePotential n p rev (2*z)) (physicalInfinity rev) (𝓝 c)

private theorem eventually_off_poles (p : Data) (rev : Bool) :
    ∀ᶠ z : ℝ in physicalInfinity rev, ∀ i, 2*z - endpoint p i ≠ 0 := by
  have h (i : Corner) : ∀ᶠ z : ℝ in physicalInfinity rev, 2*z - endpoint p i ≠ 0 := by
    cases rev with
    | false => exact (eventually_lt_atBot (endpoint p i / 2)).mono (fun _ h => by linarith)
    | true => exact (eventually_gt_atTop (endpoint p i / 2)).mono (fun _ h => by linarith)
  filter_upwards [h .LH, h .HD, h .DE, h .ER] with z h1 h2 h3 h4 i
  cases i <;> assumption

/-- The actual row and column quotients have the indicated inverse-distance
coefficients at their respective physical infinities without imposing symmetry. -/
theorem time_charge_limit (n : ℝ) (p : Data) (rev : Bool) :
    HasTimeCharge n p rev (-predictedMomentum n p rev / 2) := by
  let g := factors n p rev
  let i := chargeIndex rev
  have h0 : 0 ≠ i := by cases rev <;> decide
  have hi : Tendsto (fun z : ℝ => z⁻¹) (physicalInfinity rev) (𝓝 0) := by
    cases rev
    · exact tendsto_inv_atBot_zero
    · exact tendsto_inv_atTop_zero
  have hi' : Tendsto (fun z : ℝ => (2*z)⁻¹) (physicalInfinity rev) (𝓝 0) := by
    simpa only [_root_.mul_inv_rev, zero_mul] using hi.mul (tendsto_const_nhds (x := (2:ℝ)⁻¹))
  have hz : ∀ᶠ z : ℝ in physicalInfinity rev, z ≠ 0 := by
    cases rev
    · exact (eventually_lt_atBot 0).mono (fun _ h => ne_of_lt h)
    · exact (eventually_gt_atTop 0).mono (fun _ h => ne_of_gt h)
  have h := cubic_ratio_limit hi' hz (g.S 0 i) (g.T 0 i-g.sigma*g.S 0 i) (g.M₃ 0 i)
    (g.S i i-g.sigma) (g.M₂ i i) (g.M₃ i i) (chargeShift p rev)
  have hv : (g.S 0 i*(g.S i i-g.sigma) - (g.T 0 i-g.sigma*g.S 0 i) +
      chargeShift p rev*g.S 0 i)/2 = -predictedMomentum n p rev/2 := by
    obtain ⟨hf, tf⟩ := coefficients_forward n p
    obtain ⟨hr, tr⟩ := coefficients_reverse n p
    cases rev <;> simp only [g, i, hf, tf, hr, tr, chargeIndex, chargeShift,
      predictedMomentum, Bool.false_eq_true, ↓reduceIte, Matrix.neg_apply] <;> ring
  unfold HasTimeCharge
  rw [← hv]
  apply h.congr'
  filter_upwards [eventually_off_poles p rev] with z hx
  rw [timePotential_eq n p rev (2*z) hx, grouped_poly,
    exterior_time_from_sum, (cubic_entries g i h0 (2*z)).1, (cubic_entries g i h0 (2*z)).2]

def ChargeEquations (n : ℝ) (p : Data) : Prop :=
  predictedMomentum n p false = p.j2 ∧ predictedMomentum n p true = p.j1

theorem charge_limits_iff (n : ℝ) (p : Data) :
    (HasTimeCharge n p false (-p.j2/2) ∧ HasTimeCharge n p true (-p.j1/2)) ↔
      ChargeEquations n p := by
  have hl := time_charge_limit n p false
  have hr := time_charge_limit n p true
  constructor
  · rintro ⟨l,r⟩
    let _ : (physicalInfinity false).NeBot := (inferInstance : (atBot : Filter ℝ).NeBot)
    let _ : (physicalInfinity true).NeBot := (inferInstance : (atTop : Filter ℝ).NeBot)
    have el := tendsto_nhds_unique hl l
    have er := tendsto_nhds_unique hr r
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨el,er⟩
    exact ⟨el ▸ hl, er ▸ hr⟩

/-- On symmetric exterior data the original and alternate solutions give the
same charge even if the other row/column convention is used. -/
theorem symmetric_time_charge_limit (n : ℝ) (p : Data) (rev : Bool)
    (hs : ∀ᶠ z in physicalInfinity rev,
      let m := adaptedF n p (if rev then .R else .L) (2*z)
      mᵀ = m) :
    Tendsto (fun z => let m := adaptedF n p (if rev then .R else .L) (2*z)
      z * ((if rev then m 2 0 else m 0 2)/m 2 2))
      (physicalInfinity rev) (𝓝 (-predictedMomentum n p rev/2)) := by
  apply (time_charge_limit n p rev).congr'
  filter_upwards [hs] with z h
  cases rev <;> simp only [timePotential, Bool.false_eq_true, ↓reduceIte] at h ⊢
  · rw [show adaptedF n p .L (2*z) 2 0 = adaptedF n p .L (2*z) 0 2 from
      congrFun (congrFun h 0) 2]
  · rw [show adaptedF n p .R (2*z) 0 2 = adaptedF n p .R (2*z) 2 0 from
      congrFun (congrFun h 2) 0]

#print axioms time_charge_limit
#print axioms charge_limits_iff
#print axioms symmetric_time_charge_limit
end
end VacuumBlackHoles.FiveRod
