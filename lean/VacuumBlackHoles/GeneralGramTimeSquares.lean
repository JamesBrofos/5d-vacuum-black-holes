import VacuumBlackHoles.GeneralGramBoundary

/-! The first exterior time coefficient is one. Its only positive time
contribution (using the oriented side) is the horizon term. This proves the
nonvanishing needed when reading that same column from the full product. -/

namespace VacuumBlackHoles.GeneralGram
noncomputable section
open Matrix SameSide GeneralTransfer
open scoped Matrix BigOperators

theorem horizon_square_ge_one {k : ℕ} {κ : Type*} [Fintype κ] (p : Side k)
    (q : κ → ℝ) (u : κ → Row k) (hnear : ∀ i,0≤p.nearerWeight i)
    (hq : ∀ i,0≤q i) (haxis : p.axisCoord 0=0) (haway : ∀ i,p.away i 0=0)
    (h : Moment p q u) : 1 ≤ p.H*(p.horizonCol 0)^2 := by
  unfold Moment at h
  have val := congrArg (fun A : Matrix (Fin (k+2)) (Fin (k+2)) ℝ => A 0 0) h
  simp only [Matrix.add_apply,Matrix.sum_apply,square_entry,haxis,haway,mul_zero,
    Finset.sum_const_zero,add_zero,timeSlot,ite_true,mul_one] at val
  have a : 0≤∑ i,p.nearerWeight i*(p.toward i 0*p.toward i 0) :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hnear i) (mul_self_nonneg _)
  have b : 0≤∑ i,q i*(u i 0*u i 0) :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hq i) (mul_self_nonneg _)
  rw [pow_two]
  linarith only [val,a,b]

namespace Indexed

theorem exterior_time_bounds (d : GeneralTransfer.Data) (h : Signed d) (mom : (rodSources d).poleMoment) :
    1 ≤ d.Hplus*((toEarlier d.L d.H (d.firstPart++[d.horizonLower]) d.B *ᵥ
      nativeColumn d.H.upper) 0)^2 ∧
    1 ≤ d.Hminus*((toLater d.right d.H d.afterH d.A *ᵥ nativeColumn d.H.lower) 0)^2 := by
  rw [←left_horizon_col,←right_horizon_col]
  constructor
  · apply horizon_square_ge_one (leftSide d) _ _ (fun i => (left_upper_pos d h i).le) _ rfl _
      ((rodSources d).left_moment mom)
    · intro i
      exact Fin.cases zero_le_one (fun j => (right_upper_pos d h j).le) i
    · intro i
      exact lower_outside d (leftSite d i.castSucc) 0 0 (Nat.zero_le _)
  · apply horizon_square_ge_one (rightSide d) _ _ (fun i => (right_lower_pos d h i).le) _ rfl _
      ((rodSources d).right_moment mom)
    · intro i
      exact Fin.cases zero_le_one (fun j => (left_lower_pos d h j).le) i
    · intro i
      exact upper_outside d _ _ _ (rightSite_lt d i.castSucc |>.trans_eq (corner_count d))

#print axioms exterior_time_bounds
end Indexed
end
end VacuumBlackHoles.GeneralGram
