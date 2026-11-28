import VacuumBlackHoles.FiveRodDiscriminant

/-! The left time skew fixes the sign of the spin correction in both corner products. -/

namespace VacuumBlackHoles.FiveRod
noncomputable section
open Matrix CornerSpatial
open scoped Matrix

private theorem first_time_entries (n : ℝ) (p : Data) :
    spectralNumerator n p 0 0 2 =
        -leftTime p * numerator n p .L 0 2 2 ∧
    spectralNumerator n p 0 2 0 = -((p.h+p.lamD)*(p.h+p.lamD+p.e))*p.j2 := by
  constructor
  · unfold spectralNumerator numerator adapt product
    simp only [Matrix.mul_assoc]
    generalize cleared n p .HD 0 false *
      (cleared n p .DE 0 false * cleared n p .ER 0 false) = V
    simp [cleared, basisInv, FourRod.basisInv, adj, block, lower, upper, leftPotential,
      rightPotential, endpoint, frame, FourRod.basis, FourRod.adjBlock,
      FourRod.adjCore, FourRod.block, FourRod.core, FourRod.infinityMatrix, leftTime,
      Matrix.vecMul_apply_eq_sum, Matrix.mul_apply, Fin.sum_univ_three]
  · simp [spectralNumerator, cleared, leftPotential, rightPotential, endpoint, lower, upper,
      adj, block, frame, winding, FourRod.basis, FourRod.basisInv, FourRod.adjBlock,
      FourRod.adjCore, FourRod.block, FourRod.core, FourRod.infinityMatrix,
      Matrix.mul_apply, Fin.sum_univ_three, Data.h, lamH]
    ring

/-- The skew uses residues in y = 2k and the axis residue uses k. -/
theorem first_time_skew (n : ℝ) (p : Data) (hh : 0 < p.h) (hd : 0 < p.lamD)
    (he : 0 < p.e) :
    p.h * skew n p .LH 0 2 =
      -p.j2 - 2*p.h*residue n p .L .LH * leftTime p := by
  obtain ⟨a,b⟩ := first_time_entries n p
  unfold skew residue entry
  simp only [endpoint, other, zero_sub, a,b]
  field_simp [hh.ne', (add_pos hh hd).ne', (add_pos (add_pos hh hd) he).ne']
  ring

theorem left_time_relation (n : ℝ) (p : Data) (hh : 0 < p.h) (hd : 0 < p.lamD)
    (he : 0 < p.e) (sym : SymmetricData n p) :
    2*p.h*residue n p .L .LH * leftTime p = -p.j2 := by
  have eq := first_time_skew n p hh hd he
  rw [skew_of_spectral_symmetry n p hh hd he sym .LH 0 2] at eq
  linarith

theorem signed_time_correction (n : ℝ) (p : Data) (hh : 0 < p.h) (hd : 0 < p.lamD)
    (he : 0 < p.e) (sym : SymmetricData n p) (hl : residue n p .L .LH < 0) :
    p.j2*leftTime p = p.j2^2 / (-2*p.h*residue n p .L .LH) := by
  have eq := left_time_relation n p hh hd he sym
  rw [eq_div_iff (mul_ne_zero (mul_ne_zero (by norm_num) hh.ne') hl.ne)]
  linear_combination -p.j2 * eq

theorem signed_corner_pressure_ge (n : ℝ) (p : Data) (hh : 0 < p.h) (hd : 0 < p.lamD)
    (he : 0 < p.e) (sym : SymmetricData n p) (hl : residue n p .L .LH < 0)
    (s : ℝ) (hs : 0 < s) : 1+1/s ≤ cornerPressure p s := by
  unfold cornerPressure
  rw [signed_time_correction n p hh hd he sym hl]
  have hpos : 0 < -2*p.h*residue n p .L .LH := by
    nlinarith [mul_neg_of_pos_of_neg hh hl]
  apply le_add_of_nonneg_right
  positivity

theorem time_pressure_static_witness :
    SignedCorners 2 reductionWitness ∧ residue 2 reductionWitness .L .LH < 0 ∧
    cornerPressure reductionWitness (S reductionWitness) = 3/2 := by
  obtain ⟨h,_,_,_,_,_,_,_⟩ := reduction_witness_residues
  refine ⟨corner_static_signed, ?_, ?_⟩
  · rw [h]
    norm_num
  · norm_num [cornerPressure, S, reductionWitness]

#print axioms first_time_skew
#print axioms left_time_relation
#print axioms signed_time_correction
#print axioms signed_corner_pressure_ge
#print axioms time_pressure_static_witness
end
end VacuumBlackHoles.FiveRod
