import VacuumBlackHoles.GeneralHorizonForm
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Exterior principal-minor bounds and the scalar horizon inequality in the
same orientation on the two sides. Products include all ordinary corners. -/
namespace VacuumBlackHoles.General
noncomputable section
open scoped BigOperators

structure AxisCorner where
  outerSide : ℝ
  horizonSide : ℝ
  outer_pos : 0 < outerSide
  inner_pos : 0 < horizonSide

namespace AxisCorner

def ratio (c : AxisCorner) := c.outerSide / c.horizonSide
def gap (c : AxisCorner) := (c.outerSide-c.horizonSide)/(c.outerSide+c.horizonSide)

theorem ratio_pos (c : AxisCorner) : 0 < c.ratio := div_pos c.outer_pos c.inner_pos

theorem inverse_ratio_le (c : AxisCorner) {g : ℝ} (hg : |c.gap| ≤ g) (lt : g < 1) :
    1/c.ratio ≤ (1+g)/(1-g) := by
  have lo := (abs_le.mp hg).1
  have sum := add_pos c.outer_pos c.inner_pos
  rw [gap,le_div_iff₀ sum] at lo
  rw [ratio,one_div_div,div_le_div_iff₀ c.outer_pos (sub_pos.mpr lt)]
  linarith

end AxisCorner

def sideRatio {k : ℕ} (c : Fin k → AxisCorner) := ∏ i, (c i).ratio

theorem sideRatio_pos {k : ℕ} (c : Fin k → AxisCorner) : 0<sideRatio c :=
  Finset.prod_pos (fun i _ => (c i).ratio_pos)

theorem sideRatio_of_balance {k : ℕ} (c : Fin k → AxisCorner)
    (h : ∀ i, (c i).outerSide=(c i).horizonSide) : sideRatio c=1 := by
  unfold sideRatio AxisCorner.ratio
  simp [h,fun i => (c i).inner_pos.ne']

/-- Each oriented product is taken from the exterior toward the horizon.
Their two physical upper/lower orientations are opposite. -/
theorem corner_product_bound {k l : ℕ} (left : Fin k → AxisCorner) (right : Fin l → AxisCorner)
    (v w : Vec) (Dplus Hminus Hplus Rminus : ℝ)
    (positive : 0<Dplus ∧ 0<Hminus ∧ 0<Hplus ∧ 0<Rminus)
    (leftGram : Dplus*Hplus*sideRatio left ≤ 1)
    (rightGram : Rminus*Hminus*sideRatio right ≤ 1)
    (horizon : (wedge v w)^2 ≤ (Dplus*Hminus)*(Rminus*Hplus)) :
    (wedge v w)^2 ≤ 1/(sideRatio left*sideRatio right) := by
  have lp := sideRatio_pos left
  have rp := sideRatio_pos right
  apply (le_div_iff₀ (mul_pos lp rp)).2
  calc
    _ ≤ (Dplus*Hminus)*(Rminus*Hplus)*(sideRatio left*sideRatio right) :=
      mul_le_mul_of_nonneg_right horizon (mul_nonneg lp.le rp.le)
    _ = (Dplus*Hplus*sideRatio left)*(Rminus*Hminus*sideRatio right) := by ring
    _ ≤ 1*1 := mul_le_mul leftGram rightGram (mul_nonneg (mul_nonneg positive.2.2.2.le positive.2.1.le) rp.le) (by norm_num)
    _ = 1 := one_mul _

theorem balanced_index {k l : ℕ} (left : Fin k → AxisCorner) (right : Fin l → AxisCorner)
    (v w : Vec) (idx : (wedge v w)^2 ≤ 1/(sideRatio left*sideRatio right))
    (hl : ∀ i, (left i).outerSide=(left i).horizonSide)
    (hr : ∀ i, (right i).outerSide=(right i).horizonSide) : |wedge v w| ≤ 1 := by
  rw [sideRatio_of_balance left hl,sideRatio_of_balance right hr] at idx
  apply abs_le.mpr
  constructor <;> nlinarith [sq_nonneg (wedge v w+1),sq_nonneg (wedge v w-1)]

private theorem side_inverse_bound {k : ℕ} (c : Fin k → AxisCorner) (g : ℝ) (lt : g<1)
    (gap : ∀ i, |(c i).gap| ≤ g) : 1/sideRatio c ≤ ((1+g)/(1-g))^k := by
  calc
    _ = ∏ i, 1/(c i).ratio := by simp [sideRatio,one_div]
    _ ≤ ∏ _ : Fin k, (1+g)/(1-g) := by
      apply Finset.prod_le_prod₀
      · intro i _; exact (one_div_pos.mpr (c i).ratio_pos).le
      · intro i _; exact (c i).inverse_ratio_le (gap i) lt
    _ = _ := by simp [div_pow]

/-- An exact integer-power statement of the uniform lower bound on the
largest absolute matching defect at any fixed number of finite axes. -/
theorem relative_gap_power {k l : ℕ} (left : Fin k → AxisCorner) (right : Fin l → AxisCorner)
    (v w : Vec) (idx : (wedge v w)^2 ≤ 1/(sideRatio left*sideRatio right))
    (g : ℝ) (hg : 0≤g) (lt : g<1) (hl : ∀ i, |(left i).gap| ≤ g)
    (hr : ∀ i, |(right i).gap| ≤ g) :
    (wedge v w)^2 ≤ ((1+g)/(1-g))^(k+l) := by
  calc
    _ ≤ 1/(sideRatio left*sideRatio right) := idx
    _ = (1/sideRatio left)*(1/sideRatio right) := by ring
    _ ≤ ((1+g)/(1-g))^k * ((1+g)/(1-g))^l := by
      apply mul_le_mul (side_inverse_bound left g lt hl) (side_inverse_bound right g lt hr)
      · exact (one_div_pos.mpr (sideRatio_pos _)).le
      · positivity
    _ = _ := (pow_add _ _ _).symm


/-- Take the positive (k+l)-th root to obtain the explicit lower bound
on the largest relative defect in the ordinary corner residues. -/
theorem relative_gap_lower {k l : ℕ} (left : Fin k → AxisCorner) (right : Fin l → AxisCorner)
    (v w : Vec) (idx : (wedge v w)^2 ≤ 1/(sideRatio left*sideRatio right))
    (g : ℝ) (hg : 0≤g) (lt : g<1) (hl : ∀ i, |(left i).gap| ≤ g)
    (hr : ∀ i, |(right i).gap| ≤ g) (n : k+l ≠ 0) :
    let q := ((wedge v w)^2)^((k+l : ℕ) : ℝ)⁻¹
    (q-1)/(q+1) ≤ g := by
  let q := ((wedge v w)^2)^((k+l : ℕ) : ℝ)⁻¹
  change (q-1)/(q+1) ≤ g
  have q0 : 0 ≤ q := Real.rpow_nonneg (sq_nonneg _) _
  have ratio : 0 ≤ (1+g)/(1-g) := by positivity
  have bound := Real.rpow_le_rpow (sq_nonneg _)
    (relative_gap_power left right v w idx g hg lt hl hr) (inv_nonneg.mpr (Nat.cast_nonneg (k+l)))
  rw [Real.pow_rpow_inv_natCast ratio n] at bound
  change q ≤ (1+g)/(1-g) at bound
  rw [le_div_iff₀ (sub_pos.mpr lt)] at bound
  apply (div_le_iff₀ (by linarith only [q0] : 0 < q+1)).2
  linarith

#print axioms relative_gap_lower

#print axioms corner_product_bound
#print axioms balanced_index
#print axioms relative_gap_power
end
end VacuumBlackHoles.General
