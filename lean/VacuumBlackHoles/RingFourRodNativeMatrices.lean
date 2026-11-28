import VacuumBlackHoles.GeneralTransferFrameChange
import VacuumBlackHoles.Residues

/-! The symmetry and two diagonal endpoint readings of a canonical four-rod
chain give LT (251)–(252), together with the balance polynomial and positive
Ernst denominator. The entries use the doubled spectral coordinate. -/
namespace VacuumBlackHoles.GeneralTransfer.FourRod
noncomputable section
open SameSide Matrix
open scoped Matrix

def charges (p : Params) : SameSide.Data ℝ := ⟨p.j1,p.j2,p.w1,p.w2,[]⟩
def horizon (p : Params) : R := (charges p).horizon
def leftRodOf (p : Params) := leftRod (p.w2-p.f0,-p.j1*p.w2-p.f1)
def rightRodOf (p : Params) : R :=
  let swap : M := !![1,0,0;0,0,1;0,1,0]
  ⟨⟨swap,swap⟩,0,(-p.w1,p.w1*p.j2),(0,0)⟩
def axis (p : Params) : R := ⟨⟨1,1⟩,p.lamD,(0,0),(p.f0,p.f1)⟩
def endpoint (p : Params) := lamH p+p.lamD

def before (p : Params) (a : R) := junctions 0 (leftRodOf p) [horizon p,a]
def after (p : Params) (a : R) := junctions (endpoint p) a [rightRodOf p]
def whole (p : Params) (a : R) := before p a ++ after p a
def spectrum (p : Params) (y : ℝ) := infinityForm * forwardProduct (whole p (axis p)) y
def finiteNum (p : Params) (a : R) (y : ℝ) := numerator (before p a) (after p a) a y
def exteriorNum (p : Params) (a : R) (y : ℝ) := numerator (whole p a) [] (rightRodOf p) y

theorem whole_eq (p : Params) (a : R) (len : a.length=p.lamD) :
    whole p a = junctions 0 (leftRodOf p) ([horizon p,a]++[rightRodOf p]) := by
  simp [whole,before,after,junctions,endpoint,horizon,charges,SameSide.Data.horizon,
    SameSide.Data.h,lamH,len]

theorem axis_valid (p : Params) : (axis p).toFrame.Valid := by
  change (1 : M)*1=1 ∧ (1 : M)*1=1
  simp

def horizonJump (p : Params) : M :=
  !![1,p.w1,p.w2; -p.j1,-p.j1*p.w1,-p.j1*p.w2; -p.j2,-p.j2*p.w1,-p.j2*p.w2]
def axisJump (p : Params) : M := !![0,0,-p.f0;0,0,-p.f1;0,0,p.lamD]

theorem horizon_jump (p : Params) : forwardJump (horizon p)=horizonJump p := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [horizonJump,forwardJump,horizon,charges,
    SameSide.Data.horizon,SameSide.Data.h,Chain.jump,Chain.jumpCore] <;> ring

theorem axis_jump (p : Params) : forwardJump (axis p)=axisJump p := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [axisJump,forwardJump,axis,Chain.jump,Chain.jumpCore]

private def leftAdj (p : Params) (y : ℝ) : M :=
  !![-y,0,p.w2-p.f0;0,-y,-p.j1*p.w2-p.f1;0,0,1]
private def rightBlock (p : Params) (y : ℝ) : M :=
  !![-1,-p.w1,0;0,y-endpoint p,0;0,p.w1*p.j2,-1]
private def leftBlock (p : Params) (y : ℝ) : M :=
  !![-1,0,p.w2-p.f0;0,-1,-p.j1*p.w2-p.f1;0,0,y]
private def lowerAdj (p : Params) (y : ℝ) : M :=
  !![-(y-lamH p),0,0;0,-(y-lamH p),0;0,0,1]
private def upperAdj (p : Params) (y : ℝ) : M :=
  !![-(y-endpoint p),0,p.f0;0,-(y-endpoint p),p.f1;0,0,1]

private theorem left_adj (p : Params) (y : ℝ) :
    (leftRodOf p).adj (leftRodOf p).upper y=leftAdj p y := by
  simp [leftRodOf,leftRod,Frame.adj,adjCore,leftAdj]
private theorem left_block (p : Params) (y : ℝ) :
    (leftRodOf p).block (leftRodOf p).upper y=leftBlock p y := by
  simp [leftRodOf,leftRod,Frame.block,core,leftBlock]
private theorem right_block (p : Params) (y : ℝ) :
    (rightRodOf p).block (rightRodOf p).lower (y-endpoint p)=rightBlock p y := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rightRodOf,Frame.block,core,rightBlock]

private theorem jump_back (a : R) : Chain.jump a= -forwardJump a := by simp [forwardJump]

private theorem grouped_spectrum (p : Params) (y : ℝ) :
    spectrum p y=infinityForm * ((leftAdj p y *
      (((y-lamH p) • (1:M)+horizonJump p) * ((y-endpoint p) • (1:M)+axisJump p))) *
      rightBlock p y) := by
  have hlen : (horizon p).length=lamH p := rfl
  have alen : (axis p).length=p.lamD := rfl
  rw [spectrum,whole_eq p _ alen,FrameChange.grouped_forward]
  simp only [FrameChange.forwardGroup,Matrix.mul_one]
  rw [FrameChange.forward_one 0 y (horizon p) (horizon_valid _) rfl,
    FrameChange.forward_one (0+(horizon p).length) y (axis p) (axis_valid p) rfl,
    horizon_jump,axis_jump]
  have total : lamH p+p.lamD=endpoint p := rfl
  simp only [Chain.lastY,hlen,alen,zero_add,sub_zero,total,left_adj,right_block]

private theorem grouped_finite (p : Params) (y : ℝ) :
    finiteNum p (axis p) y= -(lowerAdj p y*(y • (1:M)-horizonJump p)*
      leftBlock p y*infinityForm*(upperAdj p y*rightBlock p y)ᵀ) := by
  have hlen : (horizon p).length=lamH p := rfl
  have bv : backwardProduct (before p (axis p)) y =
      lowerAdj p y*(y • (1:M)-horizonJump p)*leftBlock p y := by
    change backwardProduct (junctions 0 _ ([horizon p]++[axis p])) y=_
    rw [Chain.backward_grouped]
    simp only [Chain.grouped,Matrix.one_mul]
    rw [Chain.collected_one (horizon p) (horizon_valid _) rfl,jump_back,horizon_jump]
    simp only [Chain.lastY,hlen,zero_add,left_block,sub_eq_add_neg,neg_zero,add_zero]
    congr 2
    simp [axis,Frame.adj,adjCore,lowerAdj,sub_eq_add_neg]
  have fw : forwardProduct (after p (axis p)) y=upperAdj p y*rightBlock p y := by
    simp only [after,junctions,forward_cons,forward_nil,Matrix.mul_one,Corner.forward,right_block]
    simp [axis,Frame.adj,adjCore,upperAdj]
  rw [finiteNum,numerator,bv,fw]
  simp [axis]

private theorem right_diagonal (p : Params) :
    exteriorNum p (axis p) (endpoint p) 2 2 =
      p.lamD*(1-p.w2*p.j2+p.lamD)+p.f1*p.w1*p.j2 := by
  have hlen : (horizon p).length=lamH p := rfl
  have alen : (axis p).length=p.lamD := rfl
  rw [exteriorNum,numerator,whole_eq p _ alen,Chain.backward_grouped]
  simp only [Chain.grouped,Matrix.one_mul]
  rw [Chain.collected_one (axis p) (axis_valid p) rfl,Chain.collected_one (horizon p) (horizon_valid _) rfl,
    jump_back (axis p),jump_back (horizon p),axis_jump,horizon_jump]
  have total : lamH p+p.lamD=endpoint p := rfl
  simp only [Chain.lastY,hlen,alen,zero_add,sub_zero,total,sub_self,left_block,
    forward_nil,Matrix.transpose_one,Matrix.mul_one]
  simp [rightRodOf,Frame.adj,adjCore,axisJump,horizonJump,leftBlock,infinityForm,
    Matrix.mul_apply,Matrix.vecMul_apply_eq_sum,Fin.sum_univ_three,endpoint,lamH]
  ring

private def skew (A : M) (i j : Fin 3) := A i j-A j i

private def firstCharge (p : Params) := p.j1-p.w1*(1+p.lamD+p.j2*(p.f0-p.w2))
private def secondCharge (p : Params) := p.j2-p.w2+p.w1*(p.j1*p.w2+p.f1)-p.f0*(p.w1*p.j1-2)

local macro "expand_four" : tactic => `(tactic|
  simp [skew,grouped_spectrum,grouped_finite,leftAdj,rightBlock,lowerAdj,upperAdj,leftBlock,
    horizonJump,axisJump,firstCharge,secondCharge,Matrix.mul_apply,Matrix.vecMul_apply_eq_sum,Fin.sum_univ_three,
    infinityForm,endpoint,lamH,denominator,rodFactor,balance] <;> ring)

set_option maxHeartbeats 1800000 in
private theorem charge_coefficients (p : Params) :
    skew (spectrum p 1) 0 1+skew (spectrum p (-1)) 0 1-2*skew (spectrum p 0) 0 1=2*firstCharge p ∧
    skew (spectrum p 1) 0 2-skew (spectrum p 0) 0 2=secondCharge p := by
  constructor <;> expand_four

set_option maxHeartbeats 1800000 in
private theorem ernst_coefficients (p : Params) :
    skew (finiteNum p (axis p) (endpoint p)) 0 2 =
      p.f0*denominator 0 p-p.lamD*p.j2*(1-p.w1^2)+p.lamD*secondCharge p ∧
    skew (finiteNum p (axis p) (endpoint p)) 1 2 =
      p.f1*denominator 0 p+p.lamD^2*p.j2*p.w1-
      p.lamD*(skew (spectrum p 1) 1 2-skew (spectrum p 0) 1 2) := by
  constructor <;> expand_four

private theorem finite_diagonals (p : Params) :
    finiteNum p (axis p) (lamH p) 2 2= -denominator 0 p ∧
    finiteNum p (axis p) (endpoint p) 2 2+
      exteriorNum p (axis p) (endpoint p) 2 2= -balance 0 p := by
  rw [right_diagonal]
  constructor <;> expand_four

/-- Canonical cleared symmetry, the finite lower sign and the ordinary
corner equality suffice for the four equations, positive D and balance. -/
theorem canonical_equations (p : Params) (sym : ∀ y,(spectrum p y).IsSymm)
    (lower : finiteNum p (axis p) (lamH p) 2 2<0)
    (ordinary : finiteNum p (axis p) (endpoint p) 2 2 +
      exteriorNum p (axis p) (endpoint p) 2 2=0) :
    ModuliEquations 0 p ∧ 0<denominator 0 p ∧ balance 0 p=0 := by
  have valid (k : K) (mem : k∈before p (axis p)) : validCorner k := by
    simp only [before,junctions,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl
    · exact ⟨left_valid _,horizon_valid _⟩
    · exact ⟨horizon_valid _,axis_valid p⟩
  have ns := numerator_symmetric _ _ (axis p) (endpoint p) valid sym
  have sy (y i j) : skew (spectrum p y) i j=0 :=
    sub_eq_zero.mpr (congrFun (congrFun (sym y).eq j) i)
  have ny (i j) : skew (finiteNum p (axis p) (endpoint p)) i j=0 :=
    sub_eq_zero.mpr (congrFun (congrFun ns.eq j) i)
  obtain ⟨c1,c2⟩ := charge_coefficients p
  simp only [sy,zero_add,mul_zero,sub_zero] at c1 c2
  have c1' : firstCharge p=0 := by linarith only [c1]
  obtain ⟨e1,e2⟩ := ernst_coefficients p
  simp only [ny,sy,←c2,mul_zero,add_zero,sub_zero] at e1 e2
  obtain ⟨d,b⟩ := finite_diagonals p
  refine ⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,by linarith only [d,lower],by linarith only [b,ordinary]⟩
  · unfold firstCharge at c1'
    linear_combination c1'
  · unfold secondCharge at c2
    linear_combination -c2
  · unfold rodFactor
    linear_combination -e1
  · unfold rodFactor
    linear_combination -e2

#print axioms canonical_equations
end
end VacuumBlackHoles.GeneralTransfer.FourRod
