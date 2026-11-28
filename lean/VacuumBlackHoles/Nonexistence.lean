import VacuumBlackHoles.Reflection
import VacuumBlackHoles.LensNormalization
import VacuumBlackHoles.LensCertificate

/-! The sign and nonexistence conjectures for the specified nondegenerate four-rod
vacuum system. The geometric reduction to the necessary conditions is taken from
Lucietti and Tomlinson, as described in notes/statement.md. -/

namespace VacuumBlackHoles

/-- Equations (26)–(27), positive lengths, and three axis signs from (19)
force strict positivity of (37) for every nonzero rod integer. -/
theorem balance_pos_of_three_residues (n : ℤ) (hn : n ≠ 0) (p : Params)
    (heqs : ModuliEquations n p) (hh : 0 < lamH p) (hd : 0 < p.lamD)
    (hleft : rLPlus n p < 0) (hfinite : 0 < rDMinus n p) (hright : 0 < rRMinus n p) :
    0 < balance n p := by
  obtain ⟨c, hc, _, hb⟩ := scaledCoordinates_of_three_residues n hn p heqs hh hd hleft hfinite hright
  have hs : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by
    have hsInt : 1 ≤ n ^ 2 := by
      have hpos : 0 < n ^ 2 := sq_pos_of_ne_zero hn
      omega
    exact_mod_cast hsInt
  have hscaled := mul_pos hd (scaledC_pos_of_one_le c _ hs hc)
  rw [← hb] at hscaled
  exact pos_of_mul_pos_right hscaled hc.x_pos.le

/-- The four-rod system cannot balance under these three axis-residue signs. -/
theorem no_balance_of_three_residues (n : ℤ) (hn : n ≠ 0) :
    ¬ ∃ p : Params, ModuliEquations n p ∧ 0 < lamH p ∧ 0 < p.lamD ∧
      rLPlus n p < 0 ∧ 0 < rDMinus n p ∧ 0 < rRMinus n p ∧ balance n p = 0 := by
  rintro ⟨p, heqs, hh, hd, hleft, hfinite, hright, hzero⟩
  exact (balance_pos_of_three_residues n hn p heqs hh hd hleft hfinite hright).ne' hzero

/-- The original six-sign conjecture follows by projecting the three axis signs. -/
theorem positiveBalance_all : PositiveBalance := by
  rintro n hn p ⟨heqs, hh, hd, hleft, _, _, hfinite, _, hright⟩
  exact balance_pos_of_three_residues n hn p heqs hh hd hleft hfinite hright

/-- Balance fails for the four-rod vacuum system of the genuine lens space L(2,1). -/
theorem balance_pos_two (p : Params) (hp : Admissible 2 p) : 0 < balance 2 p := by
  simpa only [Int.cast_ofNat] using positiveBalance_all 2 (by decide) p hp

/-- No regular vacuum black lens satisfies the approved four-rod algebraic conditions. -/
theorem noRegularBlackLens : NoRegularBlackLens :=
  noRegularBlackLens_of_positiveBalance positiveBalance_all

#print axioms balance_pos_of_three_residues
#print axioms no_balance_of_three_residues
#print axioms balance_pos_two
#print axioms positiveBalance_all
#print axioms noRegularBlackLens

end VacuumBlackHoles
