import VacuumBlackHoles.SplitRingOrder
import VacuumBlackHoles.GeneralTransferFrameChange

/-! The finite jumps and exterior potentials in the canonical split chart
are extracted from the raw matrices. The free transverse rows are arbitrary. -/
namespace VacuumBlackHoles.Split
noncomputable section
open SameSide Matrix GeneralTransfer
open scoped Matrix

def normalize (d : GeneralTransfer.Data) (D E : GeneralTransfer.R) (a b : ℝ) : Data :=
  ⟨a,b,D.length,E.length,d.j1,d.j2,d.w1,d.w2,
    -forwardJump D 0 1,-forwardJump D 2 1,-forwardJump E 0 2,-forwardJump E 1 2⟩

private def jumpColumn (a : GeneralTransfer.R) (i : Fin 3) :=
  -(a.basis i 0*a.upper.1+a.basis i 1*a.upper.2-a.basis i 2*a.length)

private theorem entry (a : GeneralTransfer.R) (i j : Fin 3) :
    forwardJump a i j=jumpColumn a i*a.inv 2 j := by
  simp [forwardJump,Chain.jump,Chain.jumpCore,jumpColumn,Matrix.mul_apply,Fin.sum_univ_three]
  ring

private theorem trace_jump (a : GeneralTransfer.R) (valid : a.toFrame.Valid) :
    (forwardJump a).trace=a.length := by
  rw [forwardJump,Matrix.trace_neg,Chain.jump,Matrix.trace_mul_cycle,valid.2,Matrix.one_mul]
  simp [Matrix.trace,Chain.jumpCore,Fin.sum_univ_three]

theorem canonical_jumps (p : Data) :
    forwardJump (p.asRod .D)=
      !![0,-p.f,-p.a*p.f;0,p.d+p.a*p.x,p.a*(p.d+p.a*p.x);0,-p.x,-p.a*p.x] ∧
    forwardJump (p.asRod .E)=
      !![0,-p.b*p.g,-p.g;0,-p.b*p.t,-p.t;0,p.b*(p.e+p.b*p.t),p.e+p.b*p.t] ∧
    forwardJump (p.asRod .H)=
      !![1,p.w1,p.w2;-p.j1,-p.j1*p.w1,-p.j1*p.w2;-p.j2,-p.j2*p.w1,-p.j2*p.w2] := by
  refine ⟨?_,?_,?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [entry,jumpColumn,Data.asRod,Data.frame,Data.upper,Data.h] <;> ring

theorem normalized_jumps (d : GeneralTransfer.Data) (D E : GeneralTransfer.R) (a b σ τ : ℝ)
    (hd : Chain.NormalAxis D) (he : Chain.NormalAxis E)
    (d1 : D.inv 2 1=σ) (d2 : D.inv 2 2=σ*a) (e1 : E.inv 2 1=τ*b) (e2 : E.inv 2 2=τ) :
    let p := normalize d D E a b
    FrameChange.Equivalent D (p.asRod .D) ∧ FrameChange.Equivalent E (p.asRod .E) := by
  let p := normalize d D E a b
  have colD (i : Fin 3) : forwardJump D i 2=a*forwardJump D i 1 := by rw [entry,entry,d1,d2]; ring
  have colE (i : Fin 3) : forwardJump E i 1=b*forwardJump E i 2 := by rw [entry,entry,e1,e2]; ring
  have zeroD (i : Fin 3) : forwardJump D i 0=0 := by rw [entry,hd.frame.inv_lower.2,mul_zero]
  have zeroE (i : Fin 3) : forwardJump E i 0=0 := by rw [entry,he.frame.inv_lower.2,mul_zero]
  have tD := trace_jump D hd.frame.valid
  have tE := trace_jump E he.frame.valid
  simp only [Matrix.trace,Matrix.diag,Fin.sum_univ_three,zeroD,zeroE,zero_add] at tD tE
  rw [colD] at tD
  rw [colE] at tE
  have middleD : forwardJump D 1 1=D.length-a*forwardJump D 2 1 := by linarith
  have middleE : forwardJump E 2 2=E.length-b*forwardJump E 1 2 := by linarith
  have jD : forwardJump D=forwardJump (p.asRod .D) := by
    rw [(canonical_jumps p).1]
    ext i j; fin_cases i <;> fin_cases j <;> simp [p,normalize,zeroD,colD,middleD] <;> first | (left; ring) | ring
  have jE : forwardJump E=forwardJump (p.asRod .E) := by
    rw [(canonical_jumps p).2.1]
    ext i j; fin_cases i <;> fin_cases j <;> simp [p,normalize,zeroE,colE,middleE] <;> first | (left; ring) | ring
  exact ⟨⟨⟨hd.frame.valid,hd.gauge⟩,⟨frame_cancel p .D,rfl⟩,rfl,jD⟩,
    ⟨⟨he.frame.valid,he.gauge⟩,⟨frame_cancel p .E,rfl⟩,rfl,jE⟩⟩

theorem normalized_rows (d : GeneralTransfer.Data) (D E : GeneralTransfer.R) (a b σ τ : ℝ)
    (hd : Chain.NormalAxis D) (he : Chain.NormalAxis E)
    (d1 : D.inv 2 1=σ) (d2 : D.inv 2 2=σ*a) (e1 : E.inv 2 1=τ*b) (e2 : E.inv 2 2=τ) :
    let p := normalize d D E a b
    (∀ j,D.inv 2 j=σ*(p.asRod .D).inv 2 j) ∧ (∀ j,E.inv 2 j=τ*(p.asRod .E).inv 2 j) := by
  constructor <;> intro j <;> fin_cases j <;>
    simp [Data.asRod,Data.frame,normalize,hd.frame.inv_lower.2,he.frame.inv_lower.2,d1,d2,e1,e2]

theorem normalized_exteriors (d : GeneralTransfer.Data) (D E : GeneralTransfer.R) (a b : ℝ)
    (left : d.leftAxes=[D]) (right : d.rightAxes=[E]) :
    let p := normalize d D E a b
    forwardJump D=forwardJump (p.asRod .D) → forwardJump E=forwardJump (p.asRod .E) →
    d.L=p.asRod .L ∧ d.H=p.asRod .H ∧ d.right=p.asRod .R := by
  let p := normalize d D E a b
  dsimp only
  intro jumpD jumpE
  change forwardJump D=forwardJump (p.asRod .D) at jumpD
  change forwardJump E=forwardJump (p.asRod .E) at jumpE
  have hor : d.H=p.asRod .H := rfl
  obtain ⟨jD,jE,jH⟩ := canonical_jumps p
  have total : d.totalJump=forwardJump (p.asRod .D)+(forwardJump (p.asRod .H)+forwardJump (p.asRod .E)) := by
    simp only [GeneralTransfer.Data.totalJump,GeneralTransfer.Data.finite,left,right,List.singleton_append,
      List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,jumpD,jumpE,hor]
  rw [jD,jE,jH] at total
  refine ⟨?_,hor,?_⟩
  · change leftRod (d.totalJump 0 2,d.totalJump 1 2)=p.asRod .L
    simp [total,Data.asRod,Data.frame,Data.upper,Data.lower,Data.beta,Data.leftX,leftRod]
    constructor <;> ring
  · change d.right=p.asRod .R
    simp [GeneralTransfer.Data.right,total,Data.asRod,Data.frame,Data.upper,Data.lower,
      Data.rightT,Data.rightX]
    constructor <;> ring

#print axioms normalized_jumps
#print axioms normalized_exteriors
end
end VacuumBlackHoles.Split
