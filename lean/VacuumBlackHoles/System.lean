import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Basic.Real.Basic

/-!
# The algebraic system for the L(n,1) black lens

These definitions transcribe the equations of Lucietti and Tomlinson, *On the nonexistence
of a vacuum black lens*, arXiv:2012.00381v2. Equation numbers refer to its PDF; see
`notes/problem.md`. The Python version in `scripts/lens_system.py` defines the same
system, and `scripts/check_special_cases.py` checks it against the paper's solved cases.

The residue sign conditions (19) and (20) are defined in `VacuumBlackHoles.Residues`.
They enter the nonexistence conjecture in `VacuumBlackHoles.Statement`.
-/

namespace VacuumBlackHoles

/-- The seven dimensionless parameters of equation (24): the finite rod length `lamD`,
the Ernst potentials `f0` and `f1` of the finite axis rod at its upper endpoint, the
angular momenta `j1`, `j2` and the angular velocities `w1`, `w2`. -/
structure Params where
  lamD : ℝ
  f0 : ℝ
  f1 : ℝ
  j1 : ℝ
  j2 : ℝ
  w1 : ℝ
  w2 : ℝ

/-- The horizon rod length λ_H = 1 − ω_i j_i, from (25). -/
def lamH (p : Params) : ℝ := 1 - p.w1 * p.j1 - p.w2 * p.j2

/-- The factor n + j₂(ω₁ − n ω₂) that appears in (27), (28) and (37). -/
def rodFactor (n : ℝ) (p : Params) : ℝ := n + p.j2 * (p.w1 - n * p.w2)

/-- The quantity D of (28). On the moduli space D = 2 λ_H λ_D r_D⁻ ≠ 0. -/
def denominator (n : ℝ) (p : Params) : ℝ :=
  (1 - p.w1 * p.j1) * (1 - p.j1 * (p.w1 - n * p.w2)) - (p.j2 + n * p.j1) * p.f0 +
    (2 * n * p.lamD - p.w1 * p.j2 + (n ^ 2 - 1) * p.f1) * rodFactor n p

/-- The two conditions (26) on the angular momenta. -/
def AngularMomentumEquations (n : ℝ) (p : Params) : Prop :=
  p.j1 = p.w1 - p.w1 * p.j2 * (p.w2 - p.f0) + (p.lamD + n * p.f1) * (p.w1 - n * p.f0) ∧
    p.j2 = -p.f0 + (1 - p.w1 * p.j1) * (p.w2 - p.f0) - p.f1 * (p.w1 - n * p.f0)

/-- The consistency conditions (27) for the Ernst potentials, with D multiplied out. -/
def ErnstPotentialEquations (n : ℝ) (p : Params) : Prop :=
  p.f0 * denominator n p =
      p.lamD * (p.j2 + n * p.j1 - rodFactor n p * (p.w1 - n * p.f0)) ∧
    p.f1 * denominator n p = -p.lamD ^ 2 * rodFactor n p

/-- The four equations (26) and (27) that define the unbalanced moduli space. -/
def ModuliEquations (n : ℝ) (p : Params) : Prop :=
  AngularMomentumEquations n p ∧ ErnstPotentialEquations n p

/-- The quantity C of (37), defined in the paper as −2 λ_D (λ_H + λ_D)(r_D⁺ + r_R⁻).
A regular black lens needs C = 0. -/
def balance (n : ℝ) (p : Params) : ℝ :=
  (1 - p.w1 * p.j1) * (1 - p.j1 * (p.w1 - n * p.w2) + 2 * p.lamD) -
      (p.j2 + n * p.j1) * p.f0 +
    ((n ^ 2 - 2) * p.f1 - p.w1 * p.j2) * rodFactor n p +
    (n * (n ^ 2 - 2) * p.f1 + n ^ 2 * (1 - p.w2 * p.j2 + p.lamD) - 1) * p.lamD

/-- The static solution of section 3.1, with parameter t, where t² ≠ n². -/
noncomputable def staticSolution (n t : ℝ) : Params where
  lamD := (t + n ^ 2) / (t ^ 2 - n ^ 2)
  f0 := 0
  f1 := -n / (t ^ 2 - n ^ 2)
  j1 := 0
  j2 := 0
  w1 := 0
  w2 := 0

/-- A check of the transcription: the paper's static solution satisfies (26) and (27),
and C takes the value printed in (47). -/
theorem staticSolution_spec (n t : ℝ) (h : t ^ 2 - n ^ 2 ≠ 0) :
    ModuliEquations n (staticSolution n t) ∧
      balance n (staticSolution n t) =
        t * (1 + t) * (t ^ 2 + n ^ 2 * (1 + t)) / (t ^ 2 - n ^ 2) ^ 2 := by
  refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ?_⟩ <;>
    simp only [staticSolution, denominator, rodFactor, balance] <;>
    field_simp <;>
    ring

end VacuumBlackHoles
