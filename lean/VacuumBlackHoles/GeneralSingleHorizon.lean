import VacuumBlackHoles.GeneralGramOriginal
import VacuumBlackHoles.GeneralHorizonNative
import VacuumBlackHoles.GeneralRodIndex
import VacuumBlackHoles.GeneralCommonNorm

/-! The general single-horizon rod theorem. The only moduli hypotheses are the
original signed normalized matrix system and balance at every ordinary corner.
The lists, both angular momenta, and the position of the horizon are unrestricted. -/
namespace VacuumBlackHoles.GeneralTransfer
noncomputable section
open General GeneralGram.Indexed

/-- The unbalanced quantitative inequality. Both finite products appearing in
the denominator are oriented from their own exterior toward the horizon. -/
theorem index_product_bound (d : Data) (h : Signed d) :
    d.index^2 ≤ 1/(leftRatios d*rightRatios d) :=
  native_index_from_estimates d h (original_poleMoment d h) (GeneralHorizonNative.native_index_sq_le d h)

/-- A single nondegenerate horizon with all ordinary corners balanced has
index at most one. This is a necessary condition on a regular vacuum spacetime. -/
theorem balanced_horizon_index (d : Data) (h : Signed d) (balance : d.Balanced) : d.index ≤ 1 :=
  native_balance_from_estimates d h balance (index_product_bound d h)

/-- Integral version using the coordinates of the two native primitive
generators in the fixed asymptotic angular lattice. -/
theorem balanced_lattice_index (d : Data) (h : Signed d) (balance : d.Balanced)
    (m n p q : ℤ) (hl : direction d.leftNeighbor = ![(m:ℝ),(n:ℝ)])
    (hr : direction d.rightNeighbor = ![(p:ℝ),(q:ℝ)]) : |m*q-n*p|≤1 := by
  have b := balanced_horizon_index d h balance
  rw [index_eq_int d m n p q hl hr] at b
  exact_mod_cast b

/-- At every fixed positive finite-rod count, strict positive index greater
than one enforces a strictly positive relative matching defect somewhere. -/
theorem native_relative_gap (d : Data) (h : Signed d) (g : ℝ) (hg : 0≤g) (g1 : g<1)
    (hl : ∀ i, |(leftCorners d h i).gap|≤g) (hr : ∀ i, |(rightCorners d h i).gap|≤g)
    (n : d.leftAxes.length+d.rightAxes.length ≠ 0) :
    let q := (d.index^2)^((d.leftAxes.length+d.rightAxes.length : ℕ) : ℝ)⁻¹
    (q-1)/(q+1)≤g := by
  have est := index_product_bound d h
  change d.index^2 ≤ 1/(sideRatio (leftCorners d h)*sideRatio (rightCorners d h)) at est
  simp only [Data.index,sq_abs] at est ⊢
  exact relative_gap_lower (leftCorners d h) (rightCorners d h) _ _ est g hg g1 hl hr n

theorem endpoint_product_le (d : Data) (h : Signed d) :
    (d.Dplus*d.Hminus)*(d.Rminus*d.Hplus) ≤ 1/(leftRatios d*rightRatios d) := by
  have ⟨l,r⟩ := principal_bounds d h
  have lp : 0<leftRatios d := sideRatio_pos (leftCorners d h)
  have rp : 0<rightRatios d := sideRatio_pos (rightCorners d h)
  have Rpos := (adjacent_positive d h).2
  rw [le_div_iff₀ (mul_pos lp rp)]
  calc
    _ = (d.Dplus*d.Hplus*leftRatios d)*(d.Rminus*d.Hminus*rightRatios d) := by ring
    _ ≤ 1*1 := mul_le_mul l r (mul_nonneg (mul_nonneg Rpos.le h.lowerH.le) rp.le) (by norm_num)
    _ = 1 := one_mul _

/-- One and the same positive, determinant-one angular matrix controls both
directions, including dependent directions such as those of the balanced ring. -/
theorem common_norm_bound (d : Data) (h : Signed d) :
    NormBound (direction d.leftNeighbor) (direction d.rightNeighbor)
      (Real.sqrt (1/(leftRatios d*rightRatios d))) := by
  obtain ⟨E,_,_,_,_,ends⟩ := GeneralHorizonNative.native_expansion d h
  exact (simultaneous_norm_bound ends).mono (Real.sqrt_le_sqrt (endpoint_product_le d h))

theorem balanced_common_form (d : Data) (h : Signed d) (balance : d.Balanced) :
    NormBound (direction d.leftNeighbor) (direction d.rightNeighbor) 1 := by
  have ⟨l,r⟩ := ordinary_balance d h balance
  have L : leftRatios d=1 := sideRatio_of_balance _ l
  have R : rightRatios d=1 := sideRatio_of_balance _ r
  simpa [L,R] using common_norm_bound d h

#print axioms index_product_bound
#print axioms balanced_horizon_index
#print axioms balanced_lattice_index
#print axioms native_relative_gap
#print axioms common_norm_bound
#print axioms balanced_common_form
end
end VacuumBlackHoles.GeneralTransfer
