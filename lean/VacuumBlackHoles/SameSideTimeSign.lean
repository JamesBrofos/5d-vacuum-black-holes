import VacuumBlackHoles.SameSideGlobalCorners

/-! The first time skew and the sign of the spin correction, using the
original raw matrix for an arbitrary list of later axial transitions. -/
namespace VacuumBlackHoles.SameSide
noncomputable section
open Matrix
open scoped Matrix

def timeColumn (M : Mat ℝ) (x : ℝ) : Prop := M 0 0=x ∧ lowerTimeZero M

theorem timeColumn_mul {A B : Mat ℝ} {a b : ℝ} (ha : timeColumn A a) (hb : timeColumn B b) :
    timeColumn (A*B) (a*b) := by
  refine ⟨?_,lowerTimeZero_mul ha.2 hb.2⟩
  simp [Matrix.mul_apply,Fin.sum_univ_three,ha.1,hb.1,hb.2.1,hb.2.2]

private theorem frame_time {a : Frame ℝ} (h : Axial a) : a.basis 0 0*a.inv 0 0=1 := by
  have e := congrArg (fun M : Mat ℝ => M 0 0) h.basis_inv
  simpa [Matrix.mul_apply,Fin.sum_univ_three,h.inv_lower.1,h.inv_lower.2] using e

theorem axial_block_column {a : Frame ℝ} (h : Axial a) (b : ℝ × ℝ) (y : ℝ) :
    timeColumn (a.block b y) (-1) := by
  have hc : timeColumn (core b y) (-1) := ⟨rfl,rfl,rfl⟩
  have eq := timeColumn_mul (timeColumn_mul (show timeColumn a.basis _ from ⟨rfl,h.basis_lower⟩) hc)
    (show timeColumn a.inv _ from ⟨rfl,h.inv_lower⟩)
  simpa only [Frame.block,mul_neg,mul_one,neg_mul,frame_time h] using eq

theorem axial_adj_column {a : Frame ℝ} (h : Axial a) (b : ℝ × ℝ) (y : ℝ) :
    timeColumn (a.adj b y) (-y) := by
  have hc : timeColumn (adjCore b y) (-y) := ⟨rfl,rfl,rfl⟩
  have eq := timeColumn_mul (timeColumn_mul (show timeColumn a.basis _ from ⟨rfl,h.basis_lower⟩) hc)
    (show timeColumn a.inv _ from ⟨rfl,h.inv_lower⟩)
  rw [mul_right_comm,frame_time h,one_mul] at eq
  exact eq

theorem forward_time_column (cs : List (Corner ℝ)) (y : ℝ) (hs : ∀ c∈cs,axialCorner c) :
    timeColumn (forwardProduct cs y) (poleFactors cs y) := by
  induction cs with
  | nil => simp [timeColumn,lowerTimeZero]
  | cons c cs ih =>
    have hc := hs c (.head _)
    have f := timeColumn_mul (axial_adj_column hc.1 c.left.upper (y-c.atY))
      (axial_block_column hc.2 c.right.lower (y-c.atY))
    have e : timeColumn (c.forward y) (y-c.atY) := by simpa only [Corner.forward,neg_mul_neg,mul_one] using f
    exact timeColumn_mul e (ih (fun k hk => hs k (.tail _ hk)))

private theorem first_column (p : Data ℝ) (b : ℝ × ℝ) (first : Rod ℝ) (hf : Axial first.toFrame) :
    forwardProduct (firstSteps p b first) 0 2 0=p.j2 := by
  let H := p.horizon.block p.horizon.lower 0*p.horizon.adj p.horizon.upper (-p.h)
  have hh : H 2 0= -p.j2 := by
    simp [H,Frame.block,Frame.adj,Data.horizon,Data.h,core,adjCore]
  have hL (M : Mat ℝ) : ((leftRod b).adj b 0*M) 2 0=M 2 0 := by
    simp [leftRod,Frame.adj,adjCore,Matrix.mul_apply,Fin.sum_univ_three]
  have col := axial_block_column hf first.lower (-p.h)
  have full : forwardProduct (firstSteps p b first) 0 =
      ((leftRod b).adj b 0*H)*first.block first.lower (-p.h) := by
    simp [firstSteps,Corner.forward,H,leftRod,Matrix.mul_assoc]
  rw [full]
  rw [Matrix.mul_apply,Fin.sum_univ_three]
  simp only [col.1,col.2.1,col.2.2,mul_zero,add_zero]
  rw [hL,hh]
  ring

/-- The lower exterior time skew fixes j₂ f₀ᴸ on any same-side diagram. -/
theorem first_time_relation (p : Data ℝ) (b : ℝ × ℝ) (first : Rod ℝ)
    (tail : List (Corner ℝ)) (hf : Axial first.toFrame) (hs : ∀ c∈tail,axialCorner c)
    (hh : p.h≠0) (nz : poleFactors tail 0≠0)
    (sym : (infinityForm*forwardProduct (firstSteps p b first++tail) 0).IsSymm) :
    let LH : Corner ℝ := ⟨0,leftRod b,p.horizon⟩
    let HD : Corner ℝ := ⟨p.h,p.horizon,first⟩
    2*p.h*leftResidue [] LH (HD::tail)*b.1 = -p.j2 := by
  let l := firstSteps p b first++tail
  let Q := forwardProduct l 0
  have ct := forward_time_column tail 0 hs
  have q20 : Q 2 0=p.j2*poleFactors tail 0 := by
    simp only [Q,l,forward_append,Matrix.mul_apply,Fin.sum_univ_three,ct.1,ct.2.1,ct.2.2,
      mul_zero,add_zero,first_column p b first hf]
  have relation (T : Mat ℝ) : ((leftRod b).adj b 0*T) 0 2=b.1*(((leftRod b).adj b 0*T) 2 2) := by
    simp [leftRod,Frame.adj,adjCore,Matrix.mul_apply,Fin.sum_univ_three]
  have q02 : Q 0 2=b.1*Q 2 2 := by
    simp only [Q,l,firstSteps,List.cons_append,List.nil_append,forward_cons,Corner.forward,
      sub_self,Matrix.mul_assoc]
    exact relation _
  have sk := congrFun (congrFun sym.eq 0) 2
  change ((infinityForm : Mat ℝ)*Q) 2 0=((infinityForm : Mat ℝ)*Q) 0 2 at sk
  simp [infinityForm,Matrix.mul_apply,Fin.sum_univ_three,q20,q02] at sk
  have diag : numerator [] l (leftRod b) 0 2 2=Q 2 2 := by
    simp [numerator,Q,leftRod,infinityForm,Matrix.vecMul_apply_eq_sum,Fin.sum_univ_three]
  dsimp only
  change 2*p.h*(numerator [] l (leftRod b) 0 2 2/(2*poleFactors (_::tail) 0))*b.1= -p.j2
  rw [diag,poleFactors_cons]
  change 2*p.h*(Q 2 2/(2*((0-p.h)*poleFactors tail 0)))*b.1= -p.j2
  field_simp [hh,nz]
  linear_combination -p.h*sk

#print axioms first_time_relation
end
end VacuumBlackHoles.SameSide
