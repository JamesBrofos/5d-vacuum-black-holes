import VacuumBlackHoles.DoublySpinningOne
import Mathlib.Tactic.LinearCombination

/-! The symmetry (92) transfers the bound for n = 1 to n = −1.
See `https://github.com/JamesBrofos/5d-vacuum-black-holes/blob/research-record/notes/n-reflection.md` for its action on the four equations and six residues. -/

namespace VacuumBlackHoles

/-- The action of g₂ in (92) on the seven parameters, accompanied by n ↦ −n. -/
noncomputable def reflectParams (p : Params) : Params where
  lamD := p.lamD
  f0 := -p.f0
  f1 := -p.f1
  j1 := p.j1
  j2 := -p.j2
  w1 := p.w1
  w2 := -p.w2

theorem reflectParams_involution (p : Params) : reflectParams (reflectParams p) = p := by
  simp [reflectParams]

theorem lamH_reflect (p : Params) : lamH (reflectParams p) = lamH p := by
  simp [lamH, reflectParams]

theorem lamD_reflect (p : Params) : (reflectParams p).lamD = p.lamD := rfl

theorem rodFactor_reflect (n : ℝ) (p : Params) :
    rodFactor (-n) (reflectParams p) = -rodFactor n p := by
  unfold rodFactor
  dsimp [reflectParams]
  ring

theorem denominator_reflect (n : ℝ) (p : Params) :
    denominator (-n) (reflectParams p) = denominator n p := by
  simp only [denominator, rodFactor_reflect]
  dsimp [reflectParams]
  ring

theorem balance_reflect (n : ℝ) (p : Params) :
    balance (-n) (reflectParams p) = balance n p := by
  simp only [balance, rodFactor_reflect]
  dsimp [reflectParams]
  ring

private theorem reflect_moduliEquations (n : ℝ) (p : Params) (hp : ModuliEquations n p) :
    ModuliEquations (-n) (reflectParams p) := by
  obtain ⟨⟨hj₁, hj₂⟩, hf₀, hf₁⟩ := hp
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  all_goals try rw [denominator_reflect, rodFactor_reflect]
  all_goals dsimp [reflectParams]
  · linear_combination hj₁
  · linear_combination -hj₂
  · linear_combination -hf₀
  · linear_combination -hf₁

theorem moduliEquations_reflect_iff (n : ℝ) (p : Params) :
    ModuliEquations (-n) (reflectParams p) ↔ ModuliEquations n p := by
  refine ⟨fun h => ?_, reflect_moduliEquations n p⟩
  simpa only [neg_neg, reflectParams_involution] using
    (reflect_moduliEquations (-n) (reflectParams p) h)

private theorem finiteAxisNumerator_reflect (n : ℝ) (p : Params) (x : ℝ) :
    finiteAxisNumerator (-n) (reflectParams p) x = finiteAxisNumerator n p x := by
  simp only [finiteAxisNumerator, lamH_reflect]
  dsimp [reflectParams]
  ring

private theorem rightAxisNumerator_reflect (n : ℝ) (p : Params) :
    rightAxisNumerator (-n) (reflectParams p) = rightAxisNumerator n p := by
  simp only [rightAxisNumerator, reflectParams]
  ring

private theorem horizonNumerator_reflect (n : ℝ) (p : Params) (q : ℝ) :
    horizonNumerator (-n) (reflectParams p) q = horizonNumerator n p q := by
  simp only [horizonNumerator, lamH_reflect]
  dsimp [reflectParams]
  ring

/-- The six residues (19)–(20) agree individually at the two points. -/
theorem endpoint_residues_reflect (n : ℝ) (p : Params) :
    rLPlus (-n) (reflectParams p) = rLPlus n p ∧
    rHMinus (-n) (reflectParams p) = rHMinus n p ∧
    rHPlus (-n) (reflectParams p) = rHPlus n p ∧
    rDMinus (-n) (reflectParams p) = rDMinus n p ∧
    rDPlus (-n) (reflectParams p) = rDPlus n p ∧
    rRMinus (-n) (reflectParams p) = rRMinus n p := by
  simp [rLPlus, rHMinus, rHPlus, rDMinus, rDPlus, rRMinus, lamH_reflect, lamD_reflect,
    horizonNumerator_reflect, finiteAxisNumerator_reflect, rightAxisNumerator_reflect]
  dsimp [reflectParams]
  ring

theorem admissible_reflect_iff (n : ℤ) (p : Params) :
    Admissible (-n) (reflectParams p) ↔ Admissible n p := by
  obtain ⟨hl, hhm, hhp, hdm, hdp, hr⟩ := endpoint_residues_reflect (n : ℝ) p
  simp only [Admissible, Int.cast_neg, moduliEquations_reflect_iff, lamH_reflect,
    ResidueSigns, hl, hhm, hhp, hdm, hdp, hr, lamD_reflect]

/-- Every admissible n = −1 point satisfies the same strict bound as at n = 1. -/
theorem length_product_lt_balance_neg_one (p : Params) (hp : Admissible (-1) p) :
    p.lamD * (lamH p + p.lamD) < balance (-1) p := by
  have hp' : Admissible 1 (reflectParams p) := by
    simpa only [neg_neg] using (admissible_reflect_iff (-1) p).2 hp
  have h := length_product_lt_balance_one (reflectParams p) hp'
  have hc := balance_reflect (-1) p
  rw [neg_neg] at hc
  simpa only [hc, lamH_reflect, lamD_reflect] using h

theorem balance_pos_neg_one (p : Params) (hp : Admissible (-1) p) : 0 < balance (-1) p :=
  (mul_pos hp.2.2.1 (add_pos hp.2.1 hp.2.2.1)).trans (length_product_lt_balance_neg_one p hp)

theorem noRegularBlackLens_neg_one :
    ¬ ∃ p : Params, Admissible (-1) p ∧ balance (-1) p = 0 := by
  rintro ⟨p, hp, hzero⟩
  exact (balance_pos_neg_one p hp).ne' hzero

/-- Reflection fixes the balanced n = 0 witness of `balancedRing_spec`. -/
theorem reflect_balancedRing : reflectParams balancedRing = balancedRing := by
  simp [reflectParams, balancedRing]

#print axioms endpoint_residues_reflect
#print axioms admissible_reflect_iff
#print axioms length_product_lt_balance_neg_one
#print axioms balance_pos_neg_one
#print axioms noRegularBlackLens_neg_one
#print axioms reflect_balancedRing

end VacuumBlackHoles
