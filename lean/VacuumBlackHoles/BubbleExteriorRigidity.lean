import VacuumBlackHoles.GeneralExteriorEquality
import VacuumBlackHoles.GeneralSingleHorizon

/-! A nonzero omitted angular column makes the normalized exterior estimate strict. -/

namespace VacuumBlackHoles.GeneralGram
noncomputable section
open Matrix
open scoped Matrix BigOperators

private theorem det_lt_add_unit_square {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.PosDef) {w : ι → ℝ} (hw : w ≠ 0) :
    A.det < (A + square 1 w).det := by
  have unit : IsUnit A.det := isUnit_iff_ne_zero.mpr hA.det_pos.ne'
  have pos : 0 < w ⬝ᵥ (A⁻¹ *ᵥ w) := by simpa using hA.inv.dotProduct_mulVec_pos hw
  rw [square, one_smul, vecMulVec_eq Unit, det_add_replicateCol_mul_replicateRow unit,
    Matrix.mul_assoc, ← replicateCol_mulVec, det_unique (n := Unit)]
  simpa only [Matrix.add_apply, Matrix.one_apply_eq, replicateRow_mul_replicateCol_apply] using
    (lt_mul_of_one_lt_right hA.det_pos (show 1 < 1 + w ⬝ᵥ (A⁻¹ *ᵥ w) by linarith))

private theorem side_ratio_strict {k r : ℕ} (p : Side k) (hn : Native p)
    (q : Fin (r+1) → ℝ) (u : Fin (r+1) → Row k) (hq : ∀ i, 0 ≤ q i)
    (moment : Moment p q u) (one : q 0 = 1) (nonzero : u 0 ≠ 0) :
    (p.nearerWeight (Fin.last k) * p.H) *
      (∏ i : Fin k, p.nearerWeight i.castSucc / p.fartherWeight i) < 1 := by
  have pos : p.nearerGram.PosDef := by
    apply gram_posDef
    · rw [nearer_det p hn]
      norm_num
    · exact Fin.cases zero_lt_one hn.nearer_pos
  have eq : p.fartherGram = (p.nearerGram + square 1 (u 0)) +
      ∑ j : Fin r, square (q j.succ) (u j.succ) := by
    rw [nearer_squares, farther_squares]
    unfold Moment at moment
    rw [Fin.sum_univ_succ (f := fun j => square (q j) (u j)), one] at moment
    simpa only [add_assoc] using moment
  have more := det_le_sum_squares Finset.univ (fun j : Fin r => q j.succ)
    (fun j => u j.succ) (fun j _ => hq j.succ) (pos.add_posSemidef (square_nonneg 1 zero_le_one (u 0)))
  have strict := (det_lt_add_unit_square pos nonzero).trans_le more
  rw [← eq, nearer_det_gram p hn] at strict
  have hprod := (mul_lt_mul_of_pos_right strict hn.horizon_pos).trans_eq (farther_det_gram p hn)
  rw [Fin.prod_univ_castSucc] at hprod
  rw [Finset.prod_div_distrib, ← mul_div_assoc, div_lt_one (Finset.prod_pos fun i _ => hn.farther_pos i)]
  simpa only [mul_assoc, mul_comm, mul_left_comm] using hprod

namespace Indexed
open GeneralTransfer

/-- A nonzero transverse angular coordinate on either exterior list makes both normalized
estimates strict. The equality of the two normalized expressions also covers one-sided lists. -/
theorem strict_principal_bounds (d : Data) (h : Signed d)
    (rod : (rodSources d).leftOther ≠ 0 ∨ (rodSources d).rightOther ≠ 0) :
    d.Dplus * d.Hplus * leftRatios d < 1 ∧ d.Rminus * d.Hminus * rightRatios d < 1 := by
  have mom := original_poleMoment d h
  obtain ⟨lb, rb⟩ := exterior_time_bounds d h mom
  obtain ⟨lp, rp⟩ := horizon_time_pivots d h lb rb
  have left : Native (leftSide d) := by
    apply native_left d h
    rw [left_horizon_col]
    change (d.Hplus * d.leftPivot)^2 = 1
    rw [lp]
    norm_num
  have right : Native (rightSide d) := by
    apply native_right d h
    rw [right_horizon_col]
    change (d.Hminus * d.rightPivot)^2 = 1
    rw [rp]
    norm_num
  have eq := principal_equality d h
  rcases rod with hw | hw
  · have strict := side_ratio_strict (leftSide d) left _ _
      (fun i => Fin.cases zero_le_one (fun j => (right.farther_pos j).le) i)
      ((rodSources d).left_moment mom) rfl hw
    change upperWeight d (leftSite d (Fin.last _)) * d.Hplus * leftRatios d < 1 at strict
    rw [leftSite_last, (weights_horizon_lower d).1] at strict
    exact ⟨strict, eq ▸ strict⟩
  · have strict := side_ratio_strict (rightSide d) right _ _
      (fun i => Fin.cases zero_le_one (fun j => (left.farther_pos j).le) i)
      ((rodSources d).right_moment mom) rfl hw
    change lowerWeight d (rightSite d (Fin.last _)) * d.Hminus * rightRatios d < 1 at strict
    rw [rightSite_last, (weights_horizon_upper d).2] at strict
    exact ⟨eq.symm ▸ strict, strict⟩

end Indexed
end
end VacuumBlackHoles.GeneralGram

namespace VacuumBlackHoles.GeneralTransfer
noncomputable section
open General GeneralGram.Indexed

theorem index_product_strict (d : Data) (h : Signed d)
    (rod : (rodSources d).leftOther ≠ 0 ∨ (rodSources d).rightOther ≠ 0) :
    d.index^2 < 1 / (leftRatios d * rightRatios d) := by
  obtain ⟨left, right⟩ := strict_principal_bounds d h rod
  have lp : 0 < leftRatios d := sideRatio_pos (leftCorners d h)
  have rp : 0 < rightRatios d := sideRatio_pos (rightCorners d h)
  have positive := (adjacent_positive d h).2
  rw [Data.index, sq_abs]
  apply (GeneralHorizonNative.native_index_sq_le d h).trans_lt
  rw [lt_div_iff₀ (mul_pos lp rp)]
  calc
    _ = (d.Dplus * d.Hplus * leftRatios d) * (d.Rminus * d.Hminus * rightRatios d) := by ring
    _ < 1 * 1 := mul_lt_mul_of_pos_right left (mul_pos (mul_pos positive h.lowerH) rp) |>.trans
      (mul_lt_mul_of_pos_left right zero_lt_one)
    _ = 1 := one_mul _

/-- Full balance forces a strict real index bound whenever an angular remainder is nonzero. -/
theorem balanced_horizon_index_strict (d : Data) (h : Signed d) (balance : d.Balanced)
    (rod : (rodSources d).leftOther ≠ 0 ∨ (rodSources d).rightOther ≠ 0) : d.index < 1 := by
  obtain ⟨l,r⟩ := ordinary_balance d h balance
  have L : leftRatios d = 1 := sideRatio_of_balance _ l
  have R : rightRatios d = 1 := sideRatio_of_balance _ r
  have bound := index_product_strict d h rod
  rw [L,R,one_mul,div_one] at bound
  nlinarith [sq_nonneg (d.index - 1)]

#print axioms GeneralGram.Indexed.strict_principal_bounds
#print axioms index_product_strict
#print axioms balanced_horizon_index_strict
end
end VacuumBlackHoles.GeneralTransfer
