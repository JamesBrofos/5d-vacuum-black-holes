import VacuumBlackHoles.GeneralTransferRegular

/-! The inverse of the mixed pairing stays regular across every skipped
junction. It transports the far-side incident native residue into the
inverse of the matrix on the horizon side. -/
namespace VacuumBlackHoles.GeneralTransfer
noncomputable section
open SameSide Matrix Filter
open scoped Matrix Topology

def mixedInverse (l r : List K) (a b : R) (y : ℝ) : M :=
  paired (backward r y*b.basis)ᵀ (forward l y*a.basis)ᵀ central

theorem central_square : central*central=1 := by
  ext i j;fin_cases i <;> fin_cases j <;> norm_num [central,infinityForm,Matrix.mul_apply,Fin.sum_univ_three]

private theorem cancel_tail {A B : M} (h : A*B=1) (T : M) : A*(B*T)=T := by
  rw [←Matrix.mul_assoc,h,Matrix.one_mul]

private theorem transpose_cancel {A B : M} (h : A*B=1) : Bᵀ*Aᵀ=1 := by
  rw [←Matrix.transpose_mul,h,Matrix.transpose_one]

theorem normalized_inverse (l r : List K) (a b : R) (y : ℝ) (va : a.toFrame.Valid) (vb : b.toFrame.Valid)
    (vl : ∀ k∈l,validCorner k) (vr : ∀ k∈r,validCorner k) (nl : poleFactors l y≠0) (nr : poleFactors r y≠0) :
    mixed l r a b y*mixedInverse l r a b y=1 ∧ mixedInverse l r a b y*mixed l r a b y=1 := by
  have lInv := (inverses l y vl nl).2
  have rInv := (inverses r y vr nr).2
  have one : mixed l r a b y*mixedInverse l r a b y=1 := by
    simp only [mixed,mixedInverse,paired,Matrix.transpose_mul,Matrix.transpose_transpose,Matrix.mul_assoc,
      cancel_tail (transpose_cancel vb.1),cancel_tail (transpose_cancel rInv),cancel_tail central_square,
      cancel_tail lInv,va.2]
  exact ⟨one,mul_eq_one_comm.mp one⟩

theorem mixed_inverse_value (l r : List K) (a b : R) (y : ℝ) (va : a.toFrame.Valid) (vb : b.toFrame.Valid)
    (vl : ∀ k∈l,validCorner k) (vr : ∀ k∈r,validCorner k) (nl : poleFactors l y≠0) (nr : poleFactors r y≠0) :
    (mixed l r a b y)⁻¹=mixedInverse l r a b y :=
  Matrix.inv_eq_right_inv (normalized_inverse l r a b y va vb vl vr nl nr).1

theorem mixed_inverse_cont (l r : List K) (a b : R) (z : ℝ) (nl : poleFactors l z≠0) (nr : poleFactors r z≠0) :
    ContinuousAt (mixedInverse l r a b) z := by
  have tr : Continuous (fun A : M => Aᵀ) := continuous_id.matrix_transpose
  exact paired_cont (tr.continuousAt.comp ((local_cont r z nr).2.mul continuousAt_const))
    (tr.continuousAt.comp ((local_cont l z nl).1.mul continuousAt_const)) _

theorem earlier_self (l path r : List K) (a b : R) (y : ℝ) (vb : b.toFrame.Valid) :
    mixed l (path++r) a a y=mixed l r a b y*(toEarlier a b path y)ᵀ := by
  simp only [mixed,paired,toEarlier,forward_join,Matrix.transpose_mul,Matrix.mul_assoc,
    cancel_tail (transpose_cancel vb.1)]

theorem later_self (l path r : List K) (a b : R) (y : ℝ) (va : a.toFrame.Valid) :
    mixed (l++path) r b b y=toLater b a path y*mixed l r a b y := by
  simp only [mixed,paired,toLater,backward_join,Matrix.mul_assoc,cancel_tail va.1]

theorem path_inverse (path : List K) (a b : R) (y : ℝ) (va : a.toFrame.Valid)
    (vb : b.toFrame.Valid) (valid : ∀ k∈path,validCorner k) (nz : poleFactors path y≠0) :
    toLater b a path y*toEarlier a b path y=1 := by
  simp only [toEarlier,toLater,Matrix.mul_assoc,cancel_tail va.1,cancel_tail (inverses path y valid nz).2,vb.2]

theorem inverse_from_left (l path r : List K) (a b : R) (y : ℝ) (va : a.toFrame.Valid) (vb : b.toFrame.Valid)
    (vl : ∀ k∈l,validCorner k) (vp : ∀ k∈path,validCorner k) (vr : ∀ k∈r,validCorner k)
    (nl : poleFactors l y≠0) (np : poleFactors path y≠0) (nr : poleFactors r y≠0) :
    let J := mixedInverse l r a b y
    (mixed (l++path) r b b y)⁻¹=paired J J (mixed l (path++r) a a y)ᵀ := by
  have e := normalized_inverse l r a b y va vb vl vr nl nr
  have t := path_inverse path a b y va vb vp np
  dsimp only
  rw [earlier_self l path r a b y vb,later_self l path r a b y va]
  apply Matrix.inv_eq_right_inv
  simp only [paired,Matrix.transpose_mul,Matrix.transpose_transpose,Matrix.mul_assoc,
    transpose_cancel e.2,Matrix.mul_one,cancel_tail e.1,t]

theorem inverse_from_right (l path r : List K) (a b : R) (y : ℝ) (va : a.toFrame.Valid) (vb : b.toFrame.Valid)
    (vl : ∀ k∈l,validCorner k) (vp : ∀ k∈path,validCorner k) (vr : ∀ k∈r,validCorner k)
    (nl : poleFactors l y≠0) (np : poleFactors path y≠0) (nr : poleFactors r y≠0) :
    let J := (mixedInverse l r a b y)ᵀ
    (mixed l (path++r) a a y)⁻¹=paired J J (mixed (l++path) r b b y)ᵀ := by
  have e := normalized_inverse l r a b y va vb vl vr nl nr
  have t := path_inverse path a b y va vb vp np
  dsimp only
  rw [earlier_self l path r a b y vb,later_self l path r a b y va]
  apply Matrix.inv_eq_right_inv
  simp only [paired,Matrix.transpose_mul,Matrix.transpose_transpose,Matrix.mul_assoc,
    cancel_tail (transpose_cancel e.1),cancel_tail (transpose_cancel t),e.1]

#print axioms mixed_inverse_value
#print axioms inverse_from_left
#print axioms inverse_from_right
end
end VacuumBlackHoles.GeneralTransfer
