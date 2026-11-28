import VacuumBlackHoles.NOneGeneric
import VacuumBlackHoles.NOneExceptional

/-! Balance on the four-rod unbalanced moduli space at n = 1, with both spins free.
See `https://github.com/JamesBrofos/5d-vacuum-black-holes/blob/research-record/notes/n1-positivity.md` for the multiplier and `https://github.com/JamesBrofos/5d-vacuum-black-holes/blob/research-record/notes/n1-parametrization.md`
for the inverse parametrization. -/

namespace VacuumBlackHoles

/-- Every admissible n = 1 point satisfies C > λ_D (λ_H + λ_D). -/
theorem length_product_lt_balance_one (p : Params) (hp : Admissible 1 p) :
    p.lamD * (lamH p + p.lamD) < balance 1 p := by
  by_cases hL : 1 - p.w1 * (p.w1 - p.f0) = 0
  · exact length_product_lt_balance_of_one_minus_w1_a_eq_zero p hp hL
  · obtain ⟨c, hc, hcL, hlength, hbalance⟩ := nOneCoordinates_of_admissible p hp
    have hc_ne : c.L ≠ 0 := by rwa [hcL]
    have hgeneric := nOne_generic_length_bound c hc hc_ne
    have hscaled := mul_lt_mul_of_pos_left hgeneric (div_pos hp.2.2.1 hc.x_pos)
    rw [hlength, ← hbalance] at hscaled
    calc
      p.lamD * (lamH p + p.lamD) = (p.lamD / c.x) * (c.x * (lamH p + p.lamD)) := by
        rw [← mul_assoc, div_mul_cancel₀ _ hc.x_pos.ne']
      _ < balance 1 p := hscaled

/-- The strong sign conjecture at n = 1. -/
theorem balance_pos_one (p : Params) (hp : Admissible 1 p) : 0 < balance 1 p :=
  (mul_pos hp.2.2.1 (add_pos hp.2.1 hp.2.2.1)).trans (length_product_lt_balance_one p hp)

/-- The n = 1 instance of the approved nonexistence conjecture. -/
theorem noRegularBlackLens_one :
    ¬ ∃ p : Params, Admissible 1 p ∧ balance 1 p = 0 := by
  rintro ⟨p, hp, hzero⟩
  exact (balance_pos_one p hp).ne' hzero

#print axioms length_product_lt_balance_one
#print axioms balance_pos_one
#print axioms noRegularBlackLens_one

end VacuumBlackHoles
