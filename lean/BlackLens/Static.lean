import BlackLens.Statement
import Mathlib.Algebra.Order.Group.Unbundled.Int
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-! The static family of §3.1 of Lucietti and Tomlinson. See `notes/static.md`. -/

namespace BlackLens

/-- The parameter t in (40), recovered from the rod length and (28). -/
noncomputable def staticParameter (n : ℝ) (p : Params) : ℝ :=
  denominator n p / p.lamD - n ^ 2

/-- Equations (26) and (27) force the static family (42)–(44) when both angular
momenta vanish and the finite axis rod has positive length. -/
theorem static_classification (n : ℝ) (p : Params) (hm : ModuliEquations n p)
    (hd : 0 < p.lamD) (hj₁ : p.j1 = 0) (hj₂ : p.j2 = 0) :
    (staticParameter n p) ^ 2 - n ^ 2 ≠ 0 ∧ p = staticSolution n (staticParameter n p) := by
  obtain ⟨⟨hJ₁, hJ₂⟩, ⟨hF₀, hF₁⟩⟩ := hm
  simp only [rodFactor, hj₁, hj₂, mul_zero, zero_mul, sub_zero, add_zero,
    one_mul] at hJ₁ hJ₂ hF₀ hF₁
  have hD : denominator n p = 1 + 2 * n ^ 2 * p.lamD + n * (n ^ 2 - 1) * p.f1 := by
    unfold denominator rodFactor
    rw [hj₁, hj₂]
    ring
  have hD_ne : denominator n p ≠ 0 := by
    intro hz
    rw [hz, mul_zero] at hF₁
    have hnL : n * p.lamD ^ 2 = 0 := by linear_combination hF₁
    have hn := (mul_eq_zero.mp hnL).resolve_right (pow_ne_zero _ hd.ne')
    rw [hz, hn] at hD
    norm_num at hD
  -- Eliminate D from (38) before using the angular momentum equations.
  have hlink : p.f1 * (p.w1 - n * p.f0) = p.lamD * p.f0 := by
    apply mul_right_cancel₀ hD_ne
    linear_combination (p.w1 - n * p.f0) * hF₁ - p.lamD * hF₀
  have hlen : 1 + p.lamD ≠ 0 := (by linarith : 0 < 1 + p.lamD).ne'
  have hw₁ : p.w1 = 0 := by
    exact (mul_eq_zero.mp (show (1 + p.lamD) * p.w1 = 0 by
      linear_combination -hJ₁ - n * hlink)).resolve_left hlen
  have hw₂f : p.w2 = (2 + p.lamD) * p.f0 := by linear_combination -hJ₂ + hlink
  rw [hw₁] at hlink hF₀
  have hf₀ : p.f0 = 0 := by
    exact (mul_eq_zero.mp (show (1 + p.lamD) * p.f0 = 0 by
      linear_combination hF₀ + (n ^ 2 - 1) * hlink - p.f0 * hD)).resolve_left hlen
  have hw₂ : p.w2 = 0 := by rw [hw₂f, hf₀, mul_zero]
  let t := staticParameter n p
  have htD : p.lamD * (t + n ^ 2) = denominator n p := by
    dsimp only [t, staticParameter]
    rw [sub_add_cancel]
    field_simp
  have ht_ne : t + n ^ 2 ≠ 0 := by
    intro hz
    exact hD_ne (by rw [← htD, hz, mul_zero])
  have hf₁t : p.f1 * (t + n ^ 2) = -n * p.lamD := by
    apply mul_right_cancel₀ hd.ne'
    linear_combination hF₁ + p.f1 * htD
  -- Multiply (39) by t + n² to eliminate the last Ernst potential.
  have hrod : p.lamD * (t ^ 2 - n ^ 2) = t + n ^ 2 := by
    linear_combination (t + n ^ 2) * htD + (t + n ^ 2) * hD + n * (n ^ 2 - 1) * hf₁t
  have hdisc : t ^ 2 - n ^ 2 ≠ 0 := by
    intro hz
    exact ht_ne (by rw [← hrod, hz, mul_zero])
  have hLam : p.lamD = (t + n ^ 2) / (t ^ 2 - n ^ 2) := (eq_div_iff hdisc).mpr hrod
  have hf₁ : p.f1 = -n / (t ^ 2 - n ^ 2) := by
    apply (eq_div_iff hdisc).mpr
    apply mul_right_cancel₀ hd.ne'
    linear_combination hf₁t + p.f1 * hrod
  refine ⟨hdisc, ?_⟩
  change Params.mk p.lamD p.f0 p.f1 p.j1 p.j2 p.w1 p.w2 =
    Params.mk ((t + n ^ 2) / (t ^ 2 - n ^ 2)) 0 (-n / (t ^ 2 - n ^ 2)) 0 0 0 0
  rw [hLam, hf₀, hf₁, hj₁, hj₂, hw₁, hw₂]

/-- The finite axis rod's upper residue in (46). -/
theorem static_rDPlus (n : ℝ) (p : Params) (hd : 0 < p.lamD)
    (hj₁ : p.j1 = 0) (hj₂ : p.j2 = 0) :
    rDPlus n p = -(1 + staticParameter n p) / 2 := by
  have hsum : 1 + p.lamD ≠ 0 := (by linarith : 0 < 1 + p.lamD).ne'
  unfold rDPlus finiteAxisNumerator staticParameter denominator rodFactor lamH
  simp only [hj₁, hj₂, mul_zero, zero_mul, zero_add, add_zero, sub_zero, one_mul]
  field_simp [hd.ne', hsum]
  ring

/-- The upper residue and positive rod length select t > |n|, branch 1 of (45). -/
theorem static_admissible_branch (n : ℤ) (p : Params) (h : Admissible n p)
    (hj₁ : p.j1 = 0) (hj₂ : p.j2 = 0) : |(n : ℝ)| < staticParameter n p := by
  obtain ⟨hm, _, hd, hs⟩ := h
  let t := staticParameter n p
  obtain ⟨hdisc, hstatic⟩ := static_classification n p hm hd hj₁ hj₂
  have hLam : p.lamD = (t + (n : ℝ) ^ 2) / (t ^ 2 - (n : ℝ) ^ 2) :=
    congrArg Params.lamD hstatic
  have hrod := (eq_div_iff hdisc).mp hLam
  change p.lamD * (t ^ 2 - (n : ℝ) ^ 2) = t + (n : ℝ) ^ 2 at hrod
  change t ^ 2 - (n : ℝ) ^ 2 ≠ 0 at hdisc
  change |(n : ℝ)| < t
  by_cases hn : n = 0
  · simp only [hn, Int.cast_zero, zero_pow (by decide : 2 ≠ 0), abs_zero, sub_zero,
      add_zero] at hrod hdisc ⊢
    rw [← hrod]
    exact mul_pos hd (lt_of_le_of_ne (sq_nonneg _) hdisc.symm)
  · have hnabs : 1 ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn
    have hn₂ := (one_le_sq_iff_one_le_abs (n : ℝ)).mpr hnabs
    have hr := hs.2.2.2.2.1
    rw [static_rDPlus n p hd hj₁ hj₂] at hr
    have ht : -1 < t := by dsimp [t]; linarith only [hr]
    have htplus : 0 < t + (n : ℝ) ^ 2 := by linarith only [ht, hn₂]
    have hsq : (n : ℝ) ^ 2 < t ^ 2 :=
      sub_pos.mp (pos_of_mul_pos_right (hrod.trans_gt htplus) hd.le)
    rcases lt_abs.mp (sq_lt_sq.mp hsq) with hpos | hneg
    · exact hpos
    · linarith only [ht, hnabs, hneg]

/-- Equation (47) is positive at every admissible point with zero angular momenta. -/
theorem static_balance_pos (n : ℤ) (p : Params) (h : Admissible n p)
    (hj₁ : p.j1 = 0) (hj₂ : p.j2 = 0) : 0 < balance n p := by
  let t := staticParameter n p
  have hbranch := static_admissible_branch n p h hj₁ hj₂
  have ht : 0 < t := lt_of_le_of_lt (abs_nonneg _) hbranch
  obtain ⟨hdisc, hstatic⟩ := static_classification n p h.1 h.2.2.1 hj₁ hj₂
  have hC := (staticSolution_spec (n : ℝ) t hdisc).2
  calc
    0 < t * (1 + t) * (t ^ 2 + (n : ℝ) ^ 2 * (1 + t)) / (t ^ 2 - (n : ℝ) ^ 2) ^ 2 := by
      apply div_pos _ (sq_pos_of_ne_zero hdisc)
      positivity
    _ = balance n (staticSolution n t) := hC.symm
    _ = balance n p := congrArg (balance n) hstatic.symm

/-- There is no balanced admissible static point, including in the zero-spin ring sector. -/
theorem noRegularStaticBlackLens (n : ℤ) :
    ¬ ∃ p : Params, Admissible n p ∧ p.j1 = 0 ∧ p.j2 = 0 ∧ balance n p = 0 := by
  rintro ⟨p, h, hj₁, hj₂, hC⟩
  exact (static_balance_pos n p h hj₁ hj₂).ne' hC

#print axioms static_classification
#print axioms static_rDPlus
#print axioms static_admissible_branch
#print axioms static_balance_pos
#print axioms noRegularStaticBlackLens

end BlackLens
