import VacuumBlackHoles.GeneralGramOriginal

/-! Taking the determinant of the two full mixed Gram factorizations
identifies the left and right normalized exterior estimates before balance. -/

namespace VacuumBlackHoles.GeneralGram
noncomputable section
open Matrix
open scoped Matrix BigOperators

variable {l r : ℕ}

private def upperColumns (s : Sources l r) : Slot l r → Slot l r → ℝ :=
  Sum.elim
    (Fin.cases (Sum.elim (timeSlot l) 0) (fun i => Sum.elim (s.left.toward i) 0))
    (Fin.cases (Sum.elim 0 s.right.horizonCol) (Fin.cases
      (Sum.elim s.leftOther s.right.axisCoord) (fun i => Sum.elim (s.rightAcross i) (s.right.away i))))

private def lowerColumns (s : Sources l r) : Slot l r → Slot l r → ℝ :=
  Sum.elim
    (Fin.cases (Sum.elim s.left.horizonCol 0) (Fin.cases
      (Sum.elim s.left.axisCoord s.rightOther) (fun i => Sum.elim (s.left.away i) (s.leftAcross i))))
    (Fin.cases (Sum.elim 0 (timeSlot r)) (fun i => Sum.elim 0 (s.right.toward i)))

private def upperFactor (s : Sources l r) : Matrix (Slot l r) (Slot l r) ℝ :=
  fun i j => upperColumns s j i

private def lowerFactor (s : Sources l r) : Matrix (Slot l r) (Slot l r) ℝ :=
  fun i j => lowerColumns s j i

private def upperWeights (s : Sources l r) : Slot l r → ℝ :=
  Sum.elim s.left.nearerWeights s.right.fartherWeights

private def lowerWeights (s : Sources l r) : Slot l r → ℝ :=
  Sum.elim s.left.fartherWeights s.right.nearerWeights

private theorem full_gram_eq (s : Sources l r) (h : s.poleMoment) :
    gram (upperFactor s) (upperWeights s) = gram (lowerFactor s) (lowerWeights s) := by
  rw [gram_eq_squares, gram_eq_squares, Fintype.sum_sum_type, Fintype.sum_sum_type]
  change (∑ i, square (s.left.nearerWeights i) (upperColumns s (.inl i))) +
      (∑ i, square (s.right.fartherWeights i) (upperColumns s (.inr i))) =
    (∑ i, square (s.left.fartherWeights i) (lowerColumns s (.inl i))) +
      (∑ i, square (s.right.nearerWeights i) (lowerColumns s (.inr i)))
  -- Separate the time slot on each side, then the angular coordinate in the farther factors.
  rw [Fin.sum_univ_succ (f := fun i => square (s.left.nearerWeights i) _),
    Fin.sum_univ_succ (f := fun i => square (s.right.fartherWeights i) _),
    Fin.sum_univ_succ (f := fun i => square (s.left.fartherWeights i) _),
    Fin.sum_univ_succ (f := fun i => square (s.right.nearerWeights i) _)]
  simp only [Side.nearerWeights, Side.fartherWeights, upperColumns, lowerColumns,
    Sum.elim_inl, Sum.elim_inr, Fin.cases_zero, Fin.cases_succ]
  rw [Fin.sum_univ_succ (f := fun i => square (Fin.cases 1 s.right.fartherWeight i) _),
    Fin.sum_univ_succ (f := fun i => square (Fin.cases 1 s.left.fartherWeight i) _),
    Fin.sum_univ_castSucc (f := fun i => square (s.left.nearerWeight i) _),
    Fin.sum_univ_castSucc (f := fun i => square (s.right.nearerWeight i) _)]
  simp only [Fin.cases_zero, Fin.cases_succ]
  unfold Sources.poleMoment Sources.leftNode Sources.rightNode Sources.horizonLower
    Sources.horizonUpper Sources.infinity at h
  simp only [Finset.sum_sub_distrib] at h
  apply sub_eq_zero.mp
  have zero := neg_eq_zero.mpr (sub_eq_zero.mpr h)
  convert zero using 1
  abel

private def acrossBlock {a b : ℕ} (coordinate : Row a) (across : Fin b → Row a) :
    Matrix (Fin (a+2)) (Fin (b+2)) ℝ :=
  fun i j => Fin.cases 0 (Fin.cases (coordinate i) (fun k => across k i)) j

private theorem upper_block (s : Sources l r) :
    upperFactor s = fromBlocks s.left.nearerMatrix (acrossBlock s.leftOther s.rightAcross)
      0 s.right.fartherMatrix := by
  ext i j
  cases i <;> cases j with
  | inl j => refine Fin.cases ?_ (fun k => ?_) j <;> rfl
  | inr j => refine Fin.cases ?_ (fun k => Fin.cases ?_ (fun t => ?_) k) j <;> rfl

private theorem lower_block (s : Sources l r) :
    lowerFactor s = fromBlocks s.left.fartherMatrix 0
      (acrossBlock s.rightOther s.leftAcross) s.right.nearerMatrix := by
  ext i j
  cases i <;> cases j with
  | inl j => refine Fin.cases ?_ (fun k => Fin.cases ?_ (fun t => ?_) k) j <;> rfl
  | inr j => refine Fin.cases ?_ (fun k => ?_) j <;> rfl

private theorem full_gram_products (s : Sources l r) (hl : Native s.left)
    (hr : Native s.right) (h : s.poleMoment) :
    ((∏ i, s.left.nearerWeight i) * (∏ i, s.right.fartherWeight i)) * s.left.H =
      ((∏ i, s.left.fartherWeight i) * (∏ i, s.right.nearerWeight i)) * s.right.H := by
  have eq := congrArg Matrix.det (full_gram_eq s h)
  rw [gram_det, gram_det, upper_block, lower_block, det_fromBlocks_zero₂₁,
    det_fromBlocks_zero₁₂, nearer_det _ hl, nearer_det _ hr, farther_det _ hr,
    farther_det _ hl, one_mul, mul_one, Fintype.prod_sum_type, Fintype.prod_sum_type] at eq
  simp only [upperWeights, lowerWeights, Sum.elim_inl, Sum.elim_inr,
    Side.nearerWeights, Side.fartherWeights, Fin.prod_univ_succ, Fin.cases_zero, Fin.cases_succ,
    one_mul] at eq
  rw [← Fin.prod_univ_succ s.left.nearerWeight, ← Fin.prod_univ_succ s.right.nearerWeight] at eq
  linear_combination (norm := ring_nf)
    s.left.H * s.right.H * eq -
    (∏ i, s.left.nearerWeight i) * (∏ i, s.right.fartherWeight i) * s.left.H * hr.horizon_time +
    (∏ i, s.left.fartherWeight i) * (∏ i, s.right.nearerWeight i) * s.right.H * hl.horizon_time

private theorem full_gram_ratio (s : Sources l r) (hl : Native s.left)
    (hr : Native s.right) (h : s.poleMoment) :
    (s.left.nearerWeight (Fin.last l)*s.left.H) *
      (∏ i : Fin l, s.left.nearerWeight i.castSucc / s.left.fartherWeight i) =
    (s.right.nearerWeight (Fin.last r)*s.right.H) *
      (∏ i : Fin r, s.right.nearerWeight i.castSucc / s.right.fartherWeight i) := by
  have eq := full_gram_products s hl hr h
  rw [Fin.prod_univ_castSucc (f := s.left.nearerWeight),
    Fin.prod_univ_castSucc (f := s.right.nearerWeight)] at eq
  rw [Finset.prod_div_distrib, Finset.prod_div_distrib, ← mul_div_assoc, ← mul_div_assoc,
    div_eq_div_iff (Finset.prod_pos fun i _ => hl.farther_pos i).ne'
      (Finset.prod_pos fun i _ => hr.farther_pos i).ne']
  linear_combination eq

namespace Indexed
open GeneralTransfer

/-- The two normalized exterior principal-minor estimates have exactly
the same left-hand side on every signed rod datum. The right product in
Lean is oriented from the right exterior toward the horizon. -/
theorem principal_equality (d : Data) (h : Signed d) :
    d.Dplus*d.Hplus*leftRatios d = d.Rminus*d.Hminus*rightRatios d := by
  have mom := original_poleMoment d h
  obtain ⟨lb,rb⟩ := exterior_time_bounds d h mom
  obtain ⟨lp,rp⟩ := horizon_time_pivots d h lb rb
  have left : Native (leftSide d) := by
    apply native_left d h
    rw [left_horizon_col]
    change (d.Hplus*d.leftPivot)^2=1
    rw [lp]
    norm_num
  have right : Native (rightSide d) := by
    apply native_right d h
    rw [right_horizon_col]
    change (d.Hminus*d.rightPivot)^2=1
    rw [rp]
    norm_num
  have eq := full_gram_ratio (rodSources d) left right mom
  change upperWeight d (leftSite d (Fin.last _))*d.Hplus*leftRatios d =
    lowerWeight d (rightSite d (Fin.last _))*d.Hminus*rightRatios d at eq
  rwa [leftSite_last, rightSite_last, (weights_horizon_lower d).1, (weights_horizon_upper d).2] at eq

#print axioms principal_equality
end Indexed
end
end VacuumBlackHoles.GeneralGram
