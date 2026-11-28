import VacuumBlackHoles.GeneralGramPrincipal

/-! Summing the signed poles on the complete row list produces both
principal moment identities. Rods on opposite sides of a given node have
no mixed residue there. Each of the two exterior time rows is included. -/

namespace VacuumBlackHoles.GeneralGram
noncomputable section
open Matrix
open scoped Matrix BigOperators

/-- Rows on either side are ordered from the corresponding exterior to H. -/
abbrev Slot (l r : ℕ) := Fin (l+2) ⊕ Fin (r+2)

structure Sources (l r : ℕ) where
  left : Side l
  right : Side r
  /-- R-component of left axes, padded by zero in the time slot. -/
  leftOther : Row l
  /-- L-component of right axes, padded by zero in the time slot. -/
  rightOther : Row r
  /-- Left lower axial columns transported also to the right rows. -/
  leftAcross : Fin l → Row r
  /-- Right upper axial columns transported also to the left rows. -/
  rightAcross : Fin r → Row l

variable {l r : ℕ}

def Sources.leftNode (s : Sources l r) (i : Fin l) : Matrix (Slot l r) (Slot l r) ℝ :=
  square (s.left.fartherWeight i) (Sum.elim (s.left.away i) (s.leftAcross i)) -
    square (s.left.nearerWeight i.castSucc) (Sum.elim (s.left.toward i.castSucc) 0)

def Sources.rightNode (s : Sources l r) (i : Fin r) : Matrix (Slot l r) (Slot l r) ℝ :=
  square (s.right.nearerWeight i.castSucc) (Sum.elim 0 (s.right.toward i.castSucc)) -
    square (s.right.fartherWeight i) (Sum.elim (s.rightAcross i) (s.right.away i))

def Sources.horizonLower (s : Sources l r) : Matrix (Slot l r) (Slot l r) ℝ :=
  -square (s.left.nearerWeight (Fin.last l)) (Sum.elim (s.left.toward (Fin.last l)) 0) -
    square s.right.H (Sum.elim 0 s.right.horizonCol)

def Sources.horizonUpper (s : Sources l r) : Matrix (Slot l r) (Slot l r) ℝ :=
  square s.left.H (Sum.elim s.left.horizonCol 0) +
    square (s.right.nearerWeight (Fin.last r)) (Sum.elim 0 (s.right.toward (Fin.last r)))

def Sources.infinity (s : Sources l r) : Matrix (Slot l r) (Slot l r) ℝ :=
  square 1 (Sum.elim s.leftOther s.right.axisCoord) -
    square 1 (Sum.elim s.left.axisCoord s.rightOther) +
    square 1 (Sum.elim (timeSlot l) 0) - square 1 (Sum.elim 0 (timeSlot r))

/-- Equality between the first inverse-power coefficient of the physical
pairing and the sum of its individual residues in the doubled coordinate. -/
def Sources.poleMoment (s : Sources l r) : Prop :=
  (∑ i, s.leftNode i) + s.horizonLower + s.horizonUpper + (∑ i, s.rightNode i) = s.infinity

def Sources.leftRemainderWeight (s : Sources l r) : Fin (r+1) → ℝ :=
  Fin.cases 1 s.right.fartherWeight

def Sources.leftRemainderCol (s : Sources l r) : Fin (r+1) → Row l :=
  Fin.cases s.leftOther s.rightAcross

def Sources.rightRemainderWeight (s : Sources l r) : Fin (l+1) → ℝ :=
  Fin.cases 1 s.left.fartherWeight

def Sources.rightRemainderCol (s : Sources l r) : Fin (l+1) → Row r :=
  Fin.cases s.rightOther s.leftAcross

theorem Sources.left_moment (s : Sources l r) (hs : s.poleMoment) :
    Moment s.left s.leftRemainderWeight s.leftRemainderCol := by
  unfold Sources.poleMoment at hs
  unfold Moment
  ext i j
  have h := congrArg (fun A : Matrix (Slot l r) (Slot l r) ℝ => A (.inl i) (.inl j)) hs
  simp only [Sources.leftNode,Sources.rightNode,Sources.horizonLower,Sources.horizonUpper,
    Sources.infinity, Matrix.add_apply, Matrix.sub_apply, Matrix.sum_apply, Matrix.neg_apply,
    square_entry, Sum.elim_inl, Pi.zero_apply, mul_zero, sub_zero, add_zero,
    one_mul, Finset.sum_sub_distrib, Finset.sum_const_zero] at h
  simp only [Matrix.sum_apply, Matrix.add_apply, square_entry, one_mul]
  rw [Fin.sum_univ_castSucc (f := fun a : Fin (l+1) =>
    s.left.nearerWeight a * (s.left.toward a i * s.left.toward a j)),
    Fin.sum_univ_succ (f := fun a : Fin (r+1) =>
      s.leftRemainderWeight a * (s.leftRemainderCol a i * s.leftRemainderCol a j))]
  simp only [leftRemainderWeight,leftRemainderCol,Fin.cases_zero,Fin.cases_succ,one_mul]
  linarith only [h]

theorem Sources.right_moment (s : Sources l r) (hs : s.poleMoment) :
    Moment s.right s.rightRemainderWeight s.rightRemainderCol := by
  unfold Sources.poleMoment at hs
  unfold Moment
  ext i j
  have h := congrArg (fun A : Matrix (Slot l r) (Slot l r) ℝ => A (.inr i) (.inr j)) hs
  simp only [Sources.leftNode,Sources.rightNode,Sources.horizonLower,Sources.horizonUpper,
    Sources.infinity, Matrix.add_apply, Matrix.sub_apply, Matrix.sum_apply, Matrix.neg_apply,
    square_entry, Sum.elim_inr, Pi.zero_apply, mul_zero, add_zero, zero_add,
    one_mul, zero_sub, neg_zero, Finset.sum_sub_distrib, Finset.sum_const_zero] at h
  simp only [Matrix.sum_apply, Matrix.add_apply, square_entry, one_mul]
  rw [Fin.sum_univ_castSucc (f := fun a : Fin (r+1) =>
    s.right.nearerWeight a * (s.right.toward a i * s.right.toward a j)),
    Fin.sum_univ_succ (f := fun a : Fin (l+1) =>
      s.rightRemainderWeight a * (s.rightRemainderCol a i * s.rightRemainderCol a j))]
  simp only [rightRemainderWeight,rightRemainderCol,Fin.cases_zero,Fin.cases_succ,one_mul]
  linarith only [h]

/-- The two arbitrary-length inequalities from the signed native residues
and their infinity moment. Each ratio is read in the direction toward H. -/
theorem Sources.principal_bounds (s : Sources l r) (hl : Native s.left) (hr : Native s.right)
    (hs : s.poleMoment) :
    (s.left.nearerWeight (Fin.last l)*s.left.H) *
      (∏ j : Fin l, s.left.nearerWeight j.castSucc / s.left.fartherWeight j) ≤ 1 ∧
    (s.right.nearerWeight (Fin.last r)*s.right.H) *
      (∏ j : Fin r, s.right.nearerWeight j.castSucc / s.right.fartherWeight j) ≤ 1 := by
  refine ⟨side_ratio_le_one _ hl _ _ ?_ (s.left_moment hs),
    side_ratio_le_one _ hr _ _ ?_ (s.right_moment hs)⟩
  · intro i
    exact Fin.cases zero_le_one (fun j => (hr.farther_pos j).le) i
  · intro i
    exact Fin.cases zero_le_one (fun j => (hl.farther_pos j).le) i

#print axioms Sources.principal_bounds

end
end VacuumBlackHoles.GeneralGram
