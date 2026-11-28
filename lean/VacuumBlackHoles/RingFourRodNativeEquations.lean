import VacuumBlackHoles.RingFourRodNativeMatrices
import VacuumBlackHoles.RingTimeJumpFactor

/-! The general signed four-rod system implies the normalized black-ring
equations in any complementary finite-axis frame and either orientation of
its primitive vanishing generator. -/
namespace VacuumBlackHoles.GeneralTransfer.FourRod
noncomputable section
open SameSide Matrix
open scoped Matrix

/-- Effective finite-axis upper potentials are the two transverse entries
of minus its physical forward jump. The four charges stay in the measured
asymptotic marking. -/
def parameters (d : GeneralTransfer.Data) (a : R) : Params :=
  ⟨a.length,-forwardJump a 0 2,-forwardJump a 1 2,d.j1,d.j2,d.w1,d.w2⟩

private theorem equivalent (d : GeneralTransfer.Data) (a : R)
    (normal : Chain.NormalAxis a) (zero : a.inv 2 1=0) :
    FrameChange.Equivalent a (axis (parameters d a)) := by
  let p := parameters d a
  have col (i j : Fin 3) : forwardJump a i j=Chain.TimeJump.column a i*a.inv 2 j := by
    rw [Chain.TimeJump.jump_rank]
    rfl
  have c0 (i : Fin 3) : forwardJump a i 0=0 := by rw [col,normal.frame.inv_lower.2,mul_zero]
  have c1 (i : Fin 3) : forwardJump a i 1=0 := by rw [col,zero,mul_zero]
  have trace : (forwardJump a).trace=a.length := by
    rw [forwardJump,Matrix.trace_neg,Chain.jump,Matrix.trace_mul_cycle,normal.frame.valid.2,Matrix.one_mul]
    simp [Matrix.trace,Chain.jumpCore,Fin.sum_univ_three]
  have last : forwardJump a 2 2=a.length := by
    simpa only [Matrix.trace,Matrix.diag,Fin.sum_univ_three,c0,c1,zero_add] using trace
  refine ⟨⟨normal.frame.valid,normal.gauge⟩,⟨axis_valid _,rfl⟩,rfl,?_⟩
  rw [axis_jump]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [axisJump,parameters,c0,c1,last]

private theorem exteriors (d : GeneralTransfer.Data) (a : R) (left : d.leftAxes=[])
    (right : d.rightAxes=[a]) (link : FrameChange.Equivalent a (axis (parameters d a))) :
    let p := parameters d a
    d.L=leftRodOf p ∧ d.right=rightRodOf p := by
  let p := parameters d a
  dsimp only
  have hor : d.H=horizon p := rfl
  have total : d.totalJump=horizonJump p+axisJump p := by
    simp only [Data.totalJump,Data.finite,left,right,List.nil_append,List.map_cons,List.map_nil,
      List.sum_cons,List.sum_nil,add_zero,hor,horizon_jump,link.jump,axis_jump]
    rfl
  constructor
  · change leftRod (d.totalJump 0 2,d.totalJump 1 2)=leftRodOf p
    rw [total]
    simp [leftRodOf,horizonJump,axisJump,sub_eq_add_neg]
  · change d.right=rightRodOf p
    simp [Data.right,total,rightRodOf,horizonJump,axisJump,mul_comm]

private theorem transfer (d : GeneralTransfer.Data) (a : R) (s : Signed d)
    (left : d.leftAxes=[]) (right : d.rightAxes=[a]) (zero : a.inv 2 1=0)
    (unit : (a.inv 2 2)^2=1) :
    let p := parameters d a
    d.corners=whole p a ∧ (∀ y,(spectrum p y).IsSymm) ∧
    (∀ y,finiteNum p a y 2 2=finiteNum p (axis p) y 2 2) ∧
    ∀ y,exteriorNum p a y 2 2=exteriorNum p (axis p) y 2 2 := by
  let p := parameters d a
  have normal := s.axes a (by simp [Data.axes,left,right])
  have link := equivalent d a normal zero
  have hor : FrameChange.Equivalent (horizon p) (horizon p) :=
    FrameChange.Equivalent.refl _ (horizon_valid _) rfl
  have list : List.Forall₂ FrameChange.Equivalent [horizon p,a] [horizon p,axis p] :=
    .cons hor (.cons link .nil)
  obtain ⟨l,r⟩ := exteriors d a left right link
  have finite : d.finite=[horizon p,a] := by simp only [Data.finite,left,right,List.nil_append]; rfl
  have all : d.corners=whole p a := by rw [Data.corners,finite,l,r,whole_eq p a rfl]
  have products (y : ℝ) : forwardProduct (whole p a) y=forwardProduct (whole p (axis p)) y ∧
      backwardProduct (whole p a) y=backwardProduct (whole p (axis p)) y := by
    rw [whole_eq p a rfl,whole_eq p (axis p) rfl]
    exact FrameChange.equal_products list 0 _ _ y
  have row (j : Fin 3) : a.inv 2 j=a.inv 2 2*(axis p).inv 2 j := by
    fin_cases j <;> simp [axis,normal.frame.inv_lower.2,zero]
  refine ⟨all,?_,?_,?_⟩
  · intro y
    simpa only [Data.spectral,all,(products y).1,spectrum] using s.symmetry y
  · intro y
    exact FrameChange.equal_diagonal (xs:=[horizon p]) (ys:=[horizon p]) (.cons hor .nil)
      (us:=[]) (vs:=[]) .nil 0 (endpoint p) (leftRodOf p) a (axis p) (rightRodOf p)
      y (a.inv 2 2) unit link.source.1 link.target.1 row
  · intro y
    change exteriorNum p a y 2 2=exteriorNum p (axis p) y 2 2
    simp only [exteriorNum,numerator,(products y).2]

/-- Necessary four-rod LT (251)–(252), strictly positive finite-axis Ernst
denominator and vanishing ordinary balance, derived in the native data. -/
theorem native_equations (d : GeneralTransfer.Data) (s : Signed d) (b : d.Balanced) (a : R)
    (left : d.leftAxes=[]) (right : d.rightAxes=[a]) (zero : a.inv 2 1=0)
    (unit : (a.inv 2 2)^2=1) :
    ModuliEquations 0 (parameters d a) ∧ 0<denominator 0 (parameters d a) ∧
      balance 0 (parameters d a)=0 := by
  let p := parameters d a
  obtain ⟨layout,sym,finite,exterior⟩ := transfer d a s left right zero unit
  change d.corners=whole p a at layout
  change ∀ y,finiteNum p a y 2 2=finiteNum p (axis p) y 2 2 at finite
  change ∀ y,exteriorNum p a y 2 2=exteriorNum p (axis p) y 2 2 at exterior
  let lo : K := ⟨0,leftRodOf p,horizon p⟩
  let hi : K := ⟨lamH p,horizon p,a⟩
  let top : K := ⟨endpoint p,a,rightRodOf p⟩
  have pre : before p a=[lo,hi] := by simp [before,lo,hi,junctions];rfl
  have post : after p a=[top] := rfl
  have nodes : d.corners=[lo,hi,top] := by rw [layout,whole,pre,post];rfl
  have A : d.A=0 := by simp [Data.A,left,Chain.lastY]
  have B : d.B=lamH p := by rw [Data.B,A,zero_add];rfl
  have hp : 0<lamH p := s.horizon
  have ap : 0<p.lamD := (s.axes a (by simp [Data.axes,left,right])).positive
  have zp : 0<endpoint p := add_pos hp ap
  have first : poleFactors ([lo]++[top]) (lamH p)= -(lamH p*p.lamD) := by
    simp [poleFactors,lo,top,endpoint]
  have last : poleFactors [lo,hi] (endpoint p)= endpoint p*p.lamD := by
    simp [poleFactors,lo,hi,endpoint]
  have lower := s.lowerAxis [lo] hi [top] nodes (by change lamH p≠d.A;rw [A];exact hp.ne')
  have ord := b [lo,hi] top [] nodes (by change endpoint p≠d.A;rw [A];exact zp.ne')
    (by change endpoint p≠d.B;rw [B];exact (lt_add_of_pos_right _ ap).ne')
  have diag (y) : finiteNum p a y 2 2=numerator [lo,hi] [top] a y 2 2 := by rw [finiteNum,pre,post]
  have endDiag (y) : exteriorNum p a y 2 2=numerator [lo,hi,top] [] (rightRodOf p) y 2 2 := by
    rw [exteriorNum,whole,pre,post];rfl
  change 0<numerator [lo,hi] [top] a (lamH p) 2 2/(2*poleFactors ([lo]++[top]) (lamH p)) at lower
  rw [←diag,first] at lower
  have denNeg : 2* -(lamH p*p.lamD)<0 := mul_neg_of_pos_of_neg (by norm_num) (neg_neg_of_pos (mul_pos hp ap))
  have below : finiteNum p a (lamH p) 2 2<0 := ((div_pos_iff.mp lower).resolve_left fun t => lt_asymm t.2 denNeg).1
  change numerator [lo,hi] [top] a (endpoint p) 2 2/(2*poleFactors ([lo,hi]++[]) (endpoint p))+
    numerator [lo,hi,top] [] (rightRodOf p) (endpoint p) 2 2/(2*poleFactors ([lo,hi]++[]) (endpoint p))=0 at ord
  rw [List.append_nil,last,←diag,←endDiag,←add_div] at ord
  have denPos : 0<2*(endpoint p*p.lamD) := mul_pos (by norm_num) (mul_pos zp ap)
  exact canonical_equations p sym (finite _ ▸ below)
    (by rw [←finite,←exterior];exact (div_eq_zero_iff.mp ord).resolve_right denPos.ne')

#print axioms native_equations
end
end VacuumBlackHoles.GeneralTransfer.FourRod
