import VacuumBlackHoles.RingTimeJumpRows

/-! Removing an arbitrary native prefix by evaluating the cleared
time/angular equation at each upper axis node. -/
namespace VacuumBlackHoles.SameSide.Chain.TimeJump
noncomputable section
open Matrix
open scoped Matrix

abbrev Independent (v w : R) : Prop := axisCross v.toFrame w.toFrame≠0

theorem remove_factor (p : Data) (z w₁ w₂ : ℝ) (a : R) (xs : List R)
    (normal : ∀ b∈a::xs,NormalAxis b) (smooth : (a::xs++[p.right]).IsChain Independent)
    (eqn : TimeEquation p z (a::xs) w₁ w₂) :
    row p (z+a.length) w₁ w₂ ⬝ᵥ column a=0 ∧
    TimeEquation p (z+a.length) xs (w₁-a.upper.1*a.inv 2 1) (w₂-a.upper.1*a.inv 2 2) := by
  let x := z+a.length
  have n := normal a (.head _)
  have lt : z<x := lt_add_of_pos_right _ n.positive
  have atX := eqn x lt
  rw [tail,←vecMul_vecMul,factor_row,scale] at atX
  dsimp only [x] at atX
  simp only [sub_self,zero_smul,zero_add,zero_mul,smul_vecMul] at atX
  have survives := generator_survives p a x xs (fun b hb => normal b (.tail _ hb)) smooth
  have node : row p x w₁ w₂ ⬝ᵥ column a=0 := (smul_eq_zero.mp atX).resolve_right survives
  refine ⟨node,?_⟩
  intro y hy
  have dy : row p y w₁ w₂ ⬝ᵥ column a= -(y-x)*a.upper.1 := by
    simp only [row,dotProduct,Fin.sum_univ_three,Matrix.cons_val_zero,Matrix.cons_val_one,
      Matrix.cons_val_two,time_column a n] at node ⊢
    linear_combination node
  have update : row p y w₁ w₂ ᵥ* factor a z y=
      (y-x) • row p y (w₁-a.upper.1*a.inv 2 1) (w₂-a.upper.1*a.inv 2 2) := by
    rw [factor_row,dy]
    funext i
    fin_cases i <;> simp [row,generator,n.frame.inv_lower.2,x] <;> ring
  have eq := eqn y (lt.trans hy)
  rw [tail,←vecMul_vecMul,update,smul_vecMul,scale,mul_smul] at eq
  funext i
  exact mul_left_cancel₀ (sub_ne_zero.mpr hy.ne') (congrFun eq i)

theorem terminal_equation (p : Data) {z w₁ w₂ : ℝ} (eqn : TimeEquation p z [] w₁ w₂) :
    w₁=p.alpha ∧ w₂=0 ∧ (1+z-p.h)*p.alpha=p.j1 := by
  have eq (y : ℝ) (hy : z<y) := eqn y hy
  have rt (y : ℝ) (hy : z<y) :=
    And.intro (congrFun (eq y hy) 1) (congrFun (eq y hy) 2)
  have e := rt (z+1) (by linarith)
  have f := (rt (z+2) (by linarith)).1
  simp [row,target,tail,scale,right_block,Matrix.vecMul,dotProduct,Fin.sum_univ_three] at e f
  obtain ⟨e,zero⟩ := e
  have final : w₁=p.alpha := by nlinarith only [e,f]
  exact ⟨final,zero,by rw [zero,final] at e;linarith only [e]⟩

/-- After removing every earlier axis, the last jump is determined by the
native column and the exterior potential; both equations are orientation-covariant. -/
theorem last_after_prefix (p : Data) (z w₁ w₂ : ℝ) (xs : List R)
    (normal : ∀ a∈xs++[p.last],NormalAxis a)
    (smooth : ((xs++[p.last])++[p.right]).IsChain Independent)
    (eqn : TimeEquation p z (xs++[p.last]) w₁ w₂) :
    (1+lastY z xs-p.h)*p.last.upper.1=p.alpha*column p.last 1 ∧
    (1+(lastY z xs+p.last.length)-p.h)*p.alpha=p.j1 := by
  induction xs generalizing z w₁ w₂ with
  | cons a xs ih =>
    obtain ⟨_,cut⟩ := remove_factor p z w₁ w₂ a (xs++[p.last]) normal smooth eqn
    exact ih _ _ _ (fun b hb => normal b (.tail _ hb)) smooth.tail cut
  | nil =>
    have n := normal p.last (by simp)
    obtain ⟨node,cut⟩ := remove_factor p z w₁ w₂ p.last [] normal smooth eqn
    obtain ⟨first,second,final⟩ := terminal_equation p cut
    refine ⟨?_,final⟩
    have dim := axial_pairing p.last n
    simp [row,dotProduct,Fin.sum_univ_three,time_column p.last n] at node
    simp [generator,dotProduct,Fin.sum_univ_three,n.frame.inv_lower.2] at dim
    change (1+z-p.h)*p.last.upper.1=p.alpha*column p.last 1
    linear_combination -node + first*column p.last 1 + second*column p.last 2 +
      p.last.upper.1*dim

theorem last_time_jump (p : Data) (h : Signed p) (spin : p.j2=0)
    (smooth : (p.axes++[p.right]).IsChain Independent) :
    (1+p.Y-p.h)*p.last.upper.1=p.alpha*column p.last 1 ∧ (1+p.S)*p.alpha=p.j1 := by
  have eq := last_after_prefix p p.h p.w1 p.w2 p.inner h.axes smooth (initial_equation p h spin)
  have Y : lastY p.h p.inner=p.Y := by simp [Data.Y,Data.preRods,lastY,Data.H,Data.h,SameSide.Data.horizon]
  rw [Y,←(upper_positions p).1,(upper_positions p).2] at eq
  simpa only [show 1+(p.h+p.S)-p.h=1+p.S by ring] using eq

#print axioms remove_factor
#print axioms last_time_jump
end
end VacuumBlackHoles.SameSide.Chain.TimeJump
