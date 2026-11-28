import VacuumBlackHoles.RodMatrices
import Mathlib.Analysis.SpecificLimits.Basic

/-! The four-rod matrix residues, the lower finite gauge, and the first
asymptotic Ernst coefficients. Here x = 2k. -/

namespace VacuumBlackHoles.FourRod
noncomputable section

open Matrix
open scoped Matrix

/-- The lower-end finite Ernst value in the alternate (transposed) solution.
The denominator is required to be nonzero when interpreting this as a gauge. -/
def finiteErnst (n : ℝ) (p : Params) (i : Fin 3) : ℝ :=
  numerator n p .finite (lamH p) 2 i / numerator n p .finite (lamH p) 2 2

inductive EndAxis | left | right

def EndAxis.rod : EndAxis → Rod | .left => .left | .right => .right

def EndAxis.sign : EndAxis → ℝ | .left => -1 | .right => 1

def axisTop (n : ℝ) (p : Params) (a : EndAxis) (x : ℝ) : ℝ :=
  match a with
  | .left => numerator n p .left x 2 0
  | .right => numerator n p .right x 0 2

def axisBot (n : ℝ) (p : Params) (a : EndAxis) (x : ℝ) : ℝ :=
  numerator n p a.rod x 2 2

/-- An affine numerator and a quadratic denominator in x give c/z at infinity.
The leading quadratic coefficient (−1 on L, +1 on R) fixes the normalization. -/
def AxisExpansion (n : ℝ) (p : Params) (a : EndAxis) (c : ℝ) : Prop :=
  ∃ t b d : ℝ, ∀ x : ℝ,
    axisTop n p a x = t + a.sign * (2 * c) * x ∧
    axisBot n p a x = b + d * x + a.sign * x ^ 2

private def chargePrediction (n : ℝ) (p : Params) : EndAxis → ℝ
  | .right => -(p.w1 - p.w1 * p.j2 * (p.w2 - p.f0) +
      (p.lamD + n * p.f1) * (p.w1 - n * p.f0)) / 2
  | .left => -(-p.f0 + (1 - p.w1 * p.j1) * (p.w2 - p.f0) -
      p.f1 * (p.w1 - n * p.f0)) / 2

/-- Expand an individual entry after replacing each transfer by its proved
sparse polynomial matrix. No moduli equation is used. -/
macro "expand_rod" : tactic =>
  `(tactic| simp [numerator, adapt, product, forwardNum_eq, backwardNum_eq,
    forwardFormula, backwardFormula, basisInv, infinityMatrix, endpoint,
    Matrix.transpose_apply, Matrix.mul_apply, Matrix.vecMul_apply_eq_sum, Fin.sum_univ_three])

set_option maxHeartbeats 4000000 in
theorem six_residues (n : ℝ) (p : Params) (hh : 0 < lamH p) (hd : 0 < p.lamD) :
    residue n p .left .first = rLPlus n p ∧
    residue n p .horizon .first = rHMinus n p ∧
    residue n p .horizon .second = rHPlus n p ∧
    residue n p .finite .second = rDMinus n p ∧
    residue n p .finite .third = rDPlus n p ∧
    residue n p .right .third = rRMinus n p := by
  have h1 : 2 * otherFactors p .first (endpoint p .first) =
      2 * lamH p * (lamH p + p.lamD) := by dsimp [otherFactors, endpoint]; ring
  have h2 : 2 * otherFactors p .second (endpoint p .second) =
      -(2 * lamH p * p.lamD) := by dsimp [otherFactors, endpoint]; ring
  have h3 : 2 * otherFactors p .third (endpoint p .third) =
      2 * p.lamD * (lamH p + p.lamD) := by dsimp [otherFactors, endpoint]; ring
  unfold residue rLPlus rHMinus rHPlus rDMinus rDPlus rRMinus
  rw [h1, h2, h3]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    field_simp [ne_of_gt hh, ne_of_gt hd, ne_of_gt (add_pos hh hd)] <;>
    expand_rod <;>
    simp only [horizonNumerator, finiteAxisNumerator, rightAxisNumerator, lamH] <;> ring

theorem denominator_from_matrix (n : ℝ) (p : Params) (hh : 0 < lamH p) (hd : 0 < p.lamD) :
    denominator n p = 2 * lamH p * p.lamD * residue n p .finite .second := by
  rw [(six_residues n p hh hd).2.2.2.1]
  exact denominator_eq_residue n p hh hd

theorem balance_from_matrices (n : ℝ) (p : Params) (hh : 0 < lamH p) (hd : 0 < p.lamD) :
    balance n p = -2 * p.lamD * (lamH p + p.lamD) *
      (residue n p .finite .third + residue n p .right .third) := by
  obtain ⟨_, _, _, _, d, r⟩ := six_residues n p hh hd
  rw [d, r, balance_eq_residues n p hh hd]

/-- The common cubic cancels in every ratio from the 2020 rod solution. -/
theorem adapted_ratio (n : ℝ) (p : Params) (a : Rod) (i j : Fin 3) {x : ℝ}
    (hx : ∀ k, x - endpoint p k ≠ 0) :
    adaptedF n p a x i j / adaptedF n p a x 2 2 =
      numerator n p a x i j / numerator n p a x 2 2 := by
  have hq : commonDen p x ≠ 0 :=
    mul_ne_zero (mul_ne_zero (hx .first) (hx .second)) (hx .third)
  rw [adaptedF_fraction n p a hx]
  simp only [Matrix.smul_apply, smul_eq_mul]
  exact mul_div_mul_left _ _ (inv_ne_zero hq)

set_option maxHeartbeats 4000000 in
theorem gauge_numerators (n : ℝ) (p : Params) :
    numerator n p .finite (lamH p) 2 0 =
      -(p.f0 * denominator n p -
        p.lamD * (p.j2 + n * p.j1 - rodFactor n p * (p.w1 - n * p.f0))) ∧
    numerator n p .finite (lamH p) 2 1 =
      -(p.f1 * denominator n p + p.lamD ^ 2 * rodFactor n p) ∧
    numerator n p .finite (lamH p) 2 2 = -denominator n p := by
  refine ⟨?_, ?_, ?_⟩ <;> expand_rod <;> unfold denominator rodFactor lamH <;> ring

/-- Consistency at z₂ of the two reconstructed Ernst potentials is precisely (27). -/
theorem finite_gauge_iff (n : ℝ) (p : Params) (hD : denominator n p ≠ 0) :
    (finiteErnst n p 0 = 0 ∧ finiteErnst n p 1 = 0) ↔ ErnstPotentialEquations n p := by
  obtain ⟨h0, h1, h2⟩ := gauge_numerators n p
  simp only [finiteErnst, h0, h1, h2, neg_div_neg_eq, div_eq_zero_iff, hD, or_false,
    sub_eq_zero, ErnstPotentialEquations, add_eq_zero_iff_eq_neg]
  constructor <;> rintro ⟨a,b⟩ <;> exact ⟨a, by linarith⟩

set_option maxHeartbeats 6000000 in
theorem axis_expansion (n : ℝ) (p : Params) (a : EndAxis) :
    AxisExpansion n p a (chargePrediction n p a) := by
  refine ⟨axisTop n p a 0, axisBot n p a 0,
    axisBot n p a 1 - axisBot n p a 0 - a.sign, ?_⟩
  intro x
  cases a <;> constructor <;> simp only [axisTop, axisBot, EndAxis.rod, EndAxis.sign,
    chargePrediction] <;> expand_rod <;> unfold lamH <;> ring

theorem axis_expansion_unique {n : ℝ} {p : Params} {a : EndAxis} {c d : ℝ}
    (hc : AxisExpansion n p a c) (hd : AxisExpansion n p a d) : c = d := by
  obtain ⟨u, v, w, hc⟩ := hc
  obtain ⟨u', v', w', hd⟩ := hd
  have h0 := (hc 0).1.symm.trans (hd 0).1
  have h1 := (hc 1).1.symm.trans (hd 1).1
  cases a <;> simp [EndAxis.sign] at h0 h1 <;> linarith

/-- The first coefficients imposed on b⁰ᴸ and b⁰ᴿ by (21) and (22) give (26). -/
theorem asymptotic_iff (n : ℝ) (p : Params) :
    (AxisExpansion n p .left (-p.j2 / 2) ∧ AxisExpansion n p .right (-p.j1 / 2)) ↔
      AngularMomentumEquations n p := by
  have hl := axis_expansion n p .left
  have hr := axis_expansion n p .right
  constructor
  · rintro ⟨al, ar⟩
    have el := axis_expansion_unique al hl
    have er := axis_expansion_unique ar hr
    simp only [chargePrediction] at el er
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨er, el⟩
    have eql : chargePrediction n p .left = -p.j2 / 2 := by
      dsimp only [chargePrediction]
      rw [← el]
    have eqr : chargePrediction n p .right = -p.j1 / 2 := by
      dsimp only [chargePrediction]
      rw [← er]
    exact ⟨eql ▸ hl, eqr ▸ hr⟩

open Filter Topology

def EndAxis.infinity : EndAxis → Filter ℝ | .left => atBot | .right => atTop

/-- The leading coefficient of the actual quotient at physical infinity, x = 2z.
The common transfer denominator cancels by `adapted_ratio`. -/
def HasCharge (n : ℝ) (p : Params) (a : EndAxis) (c : ℝ) : Prop :=
  Tendsto (fun z => z * (axisTop n p a (2*z) / axisBot n p a (2*z))) a.infinity (𝓝 c)

private theorem charge_of_expansion {n : ℝ} {p : Params} {a : EndAxis} {c : ℝ}
    (he : AxisExpansion n p a c) : HasCharge n p a c := by
  obtain ⟨t, b, d, h⟩ := he
  have hi : Tendsto (fun z : ℝ => z⁻¹) a.infinity (𝓝 0) := by
    cases a
    · exact tendsto_inv_atBot_zero
    · exact tendsto_inv_atTop_zero
  have hn : ∀ᶠ z : ℝ in a.infinity, z ≠ 0 := by
    cases a
    · exact (eventually_lt_atBot 0).mono (fun _ h => ne_of_lt h)
    · exact (eventually_gt_atTop 0).mono (fun _ h => ne_of_gt h)
  let s := a.sign
  have hs : s ≠ 0 := by cases a <;> norm_num [s, EndAxis.sign]
  have cont : ContinuousAt (fun u : ℝ =>
      (t * u + 4 * s * c) / (b * u^2 + 2 * d * u + 4 * s)) 0 := by
    apply ContinuousAt.div
    · fun_prop
    · fun_prop
    · simpa using hs
  have lim := cont.tendsto.comp hi
  have hval : (t * 0 + 4 * s * c) / (b * 0^2 + 2 * d * 0 + 4 * s) = c := by
    simp [hs]
  unfold HasCharge
  rw [← hval]
  apply lim.congr'
  filter_upwards [hn] with z hz
  dsimp only [Function.comp_apply]
  rw [(h (2*z)).1, (h (2*z)).2]
  rw [show t*z⁻¹ + 4*s*c = z⁻¹ * (t + s*(2*c)*(2*z)) by field_simp; ring,
    show b*z⁻¹^2 + 2*d*z⁻¹ + 4*s = z⁻¹^2 * (b+d*(2*z)+s*(2*z)^2) by field_simp; ring]
  simp [div_eq_mul_inv, _root_.mul_inv_rev, pow_two, hz, s, mul_assoc, mul_comm,
    mul_left_comm]

/-- The literal two limits at z→−∞ and z→+∞ are equivalent to (26). -/
theorem charge_limits_iff (n : ℝ) (p : Params) :
    (HasCharge n p .left (-p.j2 / 2) ∧ HasCharge n p .right (-p.j1 / 2)) ↔
      AngularMomentumEquations n p := by
  rw [← asymptotic_iff]
  constructor
  · rintro ⟨hl, hr⟩
    let _ : EndAxis.left.infinity.NeBot := (inferInstance : (atBot : Filter ℝ).NeBot)
    let _ : EndAxis.right.infinity.NeBot := (inferInstance : (atTop : Filter ℝ).NeBot)
    have l := axis_expansion n p .left
    have r := axis_expansion n p .right
    have el : -p.j2 / 2 = chargePrediction n p .left := tendsto_nhds_unique hl (charge_of_expansion l)
    have er : -p.j1 / 2 = chargePrediction n p .right := tendsto_nhds_unique hr (charge_of_expansion r)
    exact ⟨el.symm ▸ l, er.symm ▸ r⟩
  · rintro ⟨hl, hr⟩
    exact ⟨charge_of_expansion hl, charge_of_expansion hr⟩

/-- The input zero of the finite spectral block alone does not impose (27). -/
theorem inconsistent_gauge_control :
    let p : Params := ⟨1, 0, 0, 0, 0, 0, 0⟩
    finiteErnst 1 p 1 = 1/3 ∧ ¬ ErnstPotentialEquations 1 p := by
  dsimp only
  constructor
  · unfold finiteErnst
    expand_rod
    norm_num [lamH]
  · norm_num [ErnstPotentialEquations, denominator, rodFactor]

/-- The prescribed right charge excludes data with incorrect angular momentum. -/
theorem inconsistent_charge_control :
    let p : Params := ⟨1, 0, 0, 1, 0, 0, 0⟩
    ¬ (HasCharge 0 p .left (-p.j2 / 2) ∧ HasCharge 0 p .right (-p.j1 / 2)) := by
  dsimp only
  rw [charge_limits_iff]
  norm_num [AngularMomentumEquations]

#print axioms denominator_from_matrix
#print axioms balance_from_matrices
#print axioms inconsistent_gauge_control
#print axioms inconsistent_charge_control
#print axioms charge_limits_iff
#print axioms six_residues
#print axioms finite_gauge_iff
#print axioms asymptotic_iff

end
end VacuumBlackHoles.FourRod
