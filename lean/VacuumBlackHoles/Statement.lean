import VacuumBlackHoles.Residues
import Mathlib.Tactic.NormNum

/-! Algebraic conjectures for the four-rod diagram with a nondegenerate horizon.
The geometric necessity of these hypotheses is explained in `notes/statement.md`.
-/

namespace VacuumBlackHoles

/-- Equations (26)–(27), both rod lengths in (30), and the six signs (19)–(20).
The balance condition is imposed separately. -/
def Admissible (n : ℤ) (p : Params) : Prop :=
  ModuliEquations n p ∧ 0 < lamH p ∧ 0 < p.lamD ∧ ResidueSigns n p

/-- The nonexistence conjecture for the simplest L(n,1) rod structure. -/
def NoRegularBlackLens : Prop :=
  ∀ n : ℤ, n ≠ 0 → ¬ ∃ p : Params, Admissible n p ∧ balance n p = 0

/-- The stronger sign conjecture in the discussion of the 2021 paper. -/
def PositiveBalance : Prop :=
  ∀ n : ℤ, n ≠ 0 → ∀ p : Params, Admissible n p → 0 < balance n p

theorem noRegularBlackLens_of_positiveBalance (h : PositiveBalance) : NoRegularBlackLens := by
  rintro n hn ⟨p, hp, hzero⟩
  exact (ne_of_gt (h n hn p hp)) hzero

/-- The balanced black ring after (64) with v² = 4/7 and t = 1/7. -/
noncomputable def balancedRing : Params where
  lamD := 9 / 7
  f0 := 0
  f1 := 0
  j1 := 8 / 7
  j2 := 0
  w1 := 1 / 2
  w2 := 0

/-- At n = 0 the same equations, all six strict signs, and balance hold simultaneously. -/
theorem balancedRing_spec : Admissible 0 balancedRing ∧ balance 0 balancedRing = 0 := by
  norm_num [Admissible, ResidueSigns, ModuliEquations, AngularMomentumEquations,
    ErnstPotentialEquations, balance, denominator, rodFactor, rLPlus, rHMinus, rHPlus,
    rDMinus, rDPlus, rRMinus, finiteAxisNumerator, rightAxisNumerator, horizonNumerator,
    lamH, balancedRing]

/-- The static point n = 1, t = 2 witnesses admissibility at a nonzero rod parameter. -/
theorem staticSolution_one_two_spec :
    Admissible 1 (staticSolution 1 2) ∧ balance 1 (staticSolution 1 2) = 14 / 3 := by
  obtain ⟨heqs, hbal⟩ := staticSolution_spec 1 2 (by norm_num)
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · simpa only [Int.cast_one] using heqs
  · norm_num [staticSolution, lamH, ResidueSigns, rLPlus, rHMinus, rHPlus,
      rDMinus, rDPlus, rRMinus, finiteAxisNumerator, rightAxisNumerator, horizonNumerator]
  · norm_num at hbal
    exact hbal

#print axioms staticSolution_one_two_spec
#print axioms noRegularBlackLens_of_positiveBalance
#print axioms balancedRing_spec

end VacuumBlackHoles
