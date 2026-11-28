import VacuumBlackHoles.GeneralHorizonForm

/-! A determinant-one spatial form also exists when the two horizon vectors
are linearly dependent, including the balanced ring. -/
namespace VacuumBlackHoles.General
noncomputable section

def NormBound (v w : Vec) (s : ℝ) : Prop :=
  ∃ N : Form, N.IsSymm ∧ N.det=1 ∧ (∀ z : Vec, z ≠ 0 → 0 < quad N z) ∧
    quad N v ≤ s ∧ quad N w ≤ s

theorem NormBound.mono {v w : Vec} {s t : ℝ} (h : NormBound v w s) (le : s≤t) : NormBound v w t := by
  obtain ⟨N,sy,d,p,a,b⟩ := h
  exact ⟨N,sy,d,p,a.trans le,b.trans le⟩

private def inner (u z : Vec) := u 0*z 0+u 1*z 1

private theorem norm_sq_pos (v : Vec) (nv : v≠0) : 0 < inner v v := by
  by_contra! le
  unfold inner at le
  have a : v 0=0 := by nlinarith [sq_nonneg (v 1),sq_nonneg (v 0)]
  have b : v 1=0 := by nlinarith [sq_nonneg (v 1),sq_nonneg (v 0)]
  apply nv
  funext i; fin_cases i <;> assumption

private theorem dependent_scaled (u v w : Vec) (nz : u≠0) (hv : wedge u v=0)
    (hw : wedge u w=0) (s : ℝ) (hs : 0<s) : NormBound v w s := by
  let f := inner u v
  let g := inner u w
  let a := s/(1+f^2+g^2)
  have ua := norm_sq_pos u nz
  have ha : 0<a := by dsimp [a]; positivity
  let b := 1/(a*(inner u u)^2)
  have hb : 0<b := by dsimp [b]; positivity
  let N := a • outer u + b • outer (perp u)
  have sym (z : Vec) : (outer z).IsSymm := by
    ext i j; simp [outer,Matrix.vecMulVec,mul_comm]
  have eval (z : Vec) : quad N z=a*(inner u z)^2+b*(wedge u z)^2 := by
    unfold N
    rw [quad_add,quad_smul,quad_smul,quad_perp,quad_outer]
    rfl
  have det : (a • outer u).det=0 := by
    simpa [Matrix.det_fin_two] using det_add_outer (0 : Form) a u
  have ab : b*(a*(inner u u)^2)=1 := by
    dsimp [b]; field_simp
  refine ⟨N,((sym _).smul _).add ((sym _).smul _),?_,?_,?_,?_⟩
  · rw [show N=a • outer u+b • outer (perp u) from rfl,det_add_perp,det,quad_smul,quad_outer,zero_add]
    exact ab
  · intro z zn
    have nzpair : inner u z≠0 ∨ wedge u z≠0 := by
      by_contra! flat
      apply zn
      have e0 : inner u u*z 0=0 := by
        simp only [inner,wedge] at flat ⊢
        linear_combination (u 0)*flat.1-(u 1)*flat.2
      have e1 : inner u u*z 1=0 := by
        simp only [inner,wedge] at flat ⊢
        linear_combination (u 1)*flat.1+(u 0)*flat.2
      funext i;fin_cases i
      · exact (mul_eq_zero.mp e0).resolve_left ua.ne'
      · exact (mul_eq_zero.mp e1).resolve_left ua.ne'
    rw [eval]
    rcases nzpair with e|e
    · exact add_pos_of_pos_of_nonneg (mul_pos ha (sq_pos_of_ne_zero e)) (mul_nonneg hb.le (sq_nonneg _))
    · exact add_pos_of_nonneg_of_pos (mul_nonneg ha.le (sq_nonneg _)) (mul_pos hb (sq_pos_of_ne_zero e))
  · rw [eval,hv]; simp only [zero_pow (by decide : 2≠0),mul_zero,add_zero]
    change s/(1+f^2+g^2)*f^2≤s
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    nlinarith only [hs,mul_nonneg hs.le (sq_nonneg g)]
  · rw [eval,hw]; simp only [zero_pow (by decide : 2≠0),mul_zero,add_zero]
    change s/(1+f^2+g^2)*g^2≤s
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    nlinarith only [hs,mul_nonneg hs.le (sq_nonneg f)]

theorem dependent_norm_bound (v w : Vec) (zero : wedge v w=0) (s : ℝ) (hs : 0<s) :
    NormBound v w s := by
  by_cases v0 : v=0
  · subst v
    by_cases w0 : w=0
    · subst w
      apply dependent_scaled ![1,0] _ _ _ _ _ _ hs
      · intro e; have z := congrFun e 0; norm_num at z
      · simp [wedge]
      · simp [wedge]
    · exact dependent_scaled w _ _ w0 (by simp [wedge]) (by unfold wedge;ring) s hs
  · exact dependent_scaled v v w v0 (by unfold wedge;ring) zero s hs

theorem simultaneous_norm_bound {E : HorizonExpansion} {v w : Vec} {a b : ℝ}
    (h : E.Endpoints v w a b) : NormBound v w (Real.sqrt (a*b)) := by
  by_cases zero : wedge v w=0
  · exact dependent_norm_bound v w zero _ (Real.sqrt_pos.mpr (mul_pos h.left_pos h.right_pos))
  · exact h.common_form zero

#print axioms dependent_norm_bound
#print axioms simultaneous_norm_bound
end
end VacuumBlackHoles.General
