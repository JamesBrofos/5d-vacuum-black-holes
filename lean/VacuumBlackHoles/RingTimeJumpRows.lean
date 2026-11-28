import VacuumBlackHoles.RingTimeJumpFactor

/-! The time/angular equations of the original cleared spectral product
on a one-sided chart with vanishing second angular momentum. -/
namespace VacuumBlackHoles.SameSide.Chain.TimeJump
noncomputable section
open Matrix GeneralTransfer
open scoped Matrix

theorem beta_zero (p : Data) (h : Signed p) (spin : p.j2=0) : p.Beta=0 := by
  obtain ⟨a,rs,eq⟩ := axes_nonempty p
  let mid := junctions (p.h+a.length) a rs
  let tail := mid++[p.terminal]
  have hf := (h.axes a (eq ▸ List.Mem.head _)).frame
  have hm : ∀ s∈mid,axialCorner s := junctions_axial _ _ _ hf
    (fun r hr => (h.axes _ (eq ▸ List.Mem.tail a hr)).frame)
  have ht : axialCorner p.terminal := ⟨(signed_last p h).frame,right_axial p⟩
  have hs (s : K) (hh : s∈tail) : axialCorner s := by
    rcases List.mem_append.mp hh with q|q
    · exact hm s q
    · have e : s=p.terminal := by simpa using q
      exact e ▸ ht
  have source : p.corners=firstSteps p.charges (p.Beta,p.leftX) a++tail := by
    rw [Data.corners,before_as_steps p a rs eq,List.append_assoc]
  have neq : 0∉tail.map Corner.atY := by
    have nd := nodes_nodup p h
    rw [source,List.map_append] at nd
    exact fun hz => (List.nodup_append.mp nd).2.2 0 (by simp [firstSteps]) 0 hz rfl
  have rel := first_time_relation p.charges (p.Beta,p.leftX) a tail hf hs h.horizon.ne'
    (poleFactors_ne neq) (by simpa only [←source,Data.spectral] using h.symmetry 0)
  have neg := h.left
  rw [after_as_step p a rs eq] at neg
  change 2*p.h*leftResidue [] p.LH (⟨p.h,p.H,a⟩::tail)*p.Beta= -p.j2 at rel
  rw [spin,neg_zero] at rel
  exact (mul_eq_zero.mp rel).resolve_left
    (mul_ne_zero (mul_ne_zero (by norm_num) h.horizon.ne') neg.ne)

theorem first_column (p : Data) (z : ℝ) (xs : List R) (y : ℝ)
    (normal : ∀ a∈xs,NormalAxis a) (i : Fin 3) :
    tail p z xs y i 0=if i=0 then -(scale z xs y) else 0 := by
  induction xs generalizing z i with
  | nil => rw [tail,right_block];fin_cases i <;> simp [scale]
  | cons a xs ih =>
    have n := normal a (.head _)
    have col := ih (z+a.length) (fun b hb => normal b (.tail _ hb))
    simp only [tail,Matrix.mul_apply,Fin.sum_univ_three,col]
    fin_cases i <;> simp [scale,factor,jump_rank,Matrix.vecMulVec,generator,n.frame.inv_lower.2]

def row (p : Data) (y w₁ w₂ : ℝ) : Row := ![y+1-p.h,w₁,w₂]
def target (p : Data) (y : ℝ) : Row := ![-(y+1-p.h),-p.j1,0]

def TimeEquation (p : Data) (z : ℝ) (xs : List R) (w₁ w₂ : ℝ) : Prop :=
  ∀ y,z<y → row p y w₁ w₂ ᵥ* tail p z xs y=scale z xs y • target p y

private theorem horizon_jump (p : Data) (spin : p.j2=0) :
    forwardJump p.H=!![1,p.w1,p.w2;-p.j1,-p.j1*p.w1,-p.j1*p.w2;0,0,0] := by
  ext i j;fin_cases i <;> fin_cases j <;>
    simp [forwardJump,jump,jumpCore,Data.H,SameSide.Data.horizon,Data.charges,SameSide.Data.h,spin] <;> ring

theorem initial_equation (p : Data) (h : Signed p) (spin : p.j2=0) :
    TimeEquation p p.h p.axes p.w1 p.w2 := by
  intro y gt
  have yp : 0<y := h.horizon.trans gt
  have beta := beta_zero p h spin
  let T := tail p p.h p.axes y
  let n := scale p.h p.axes y
  have col : T 0 0= -n ∧ T 1 0=0 ∧ T 2 0=0 := by
    simpa using And.intro (first_column p p.h p.axes y h.axes 0)
      (And.intro (first_column p p.h p.axes y h.axes 1) (first_column p p.h p.axes y h.axes 2))
  have spec := h.symmetry y
  rw [Data.spectral,source_corners,FrameChange.grouped_forward] at spec
  simp only [Data.finite,FrameChange.forwardGroup,lastY,Matrix.mul_assoc] at spec
  have len : p.H.length=p.h := rfl
  rw [←Matrix.mul_assoc (p.H.block _ _) (p.H.adj _ _),FrameChange.forward_one 0 y p.H (horizon_valid _) rfl,len,zero_add,
    grouped_tail p p.h p.axes y h.axes,horizon_jump p spin] at spec
  change (infinityForm*(p.L.adj p.L.upper (y-0)*
    (((y-p.h) • (1:M)+!![1,p.w1,p.w2;-p.j1,-p.j1*p.w1,-p.j1*p.w2;0,0,0])*T))).IsSymm at spec
  have e1 := spec.apply 1 0
  have e2 := spec.apply 2 0
  have A : p.L.adj p.L.upper (y-0)=!![-y,0,0;0,-y,p.leftX;0,0,1] := by
    simp [Data.L,leftRod,Frame.adj,adjCore,beta]
  rw [A] at e1 e2
  simp [Matrix.mul_apply,Matrix.vecMul_apply_eq_sum,Fin.sum_univ_three,infinityForm,col.1,col.2.1,col.2.2] at e1 e2
  change row p y p.w1 p.w2 ᵥ* T=n • target p y
  ext i
  fin_cases i <;> simp [row,target,Matrix.vecMul,dotProduct,Fin.sum_univ_three,col.1,col.2.1,col.2.2]
  · ring
  · apply mul_left_cancel₀ yp.ne'
    linear_combination e1
  · linear_combination (e2.resolve_left yp.ne')

#print axioms initial_equation
end
end VacuumBlackHoles.SameSide.Chain.TimeJump
