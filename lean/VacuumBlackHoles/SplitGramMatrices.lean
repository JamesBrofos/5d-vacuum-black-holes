import VacuumBlackHoles.SplitMatrices

/-! The three left exterior rows as polynomial entries of the original split matrix. -/
namespace VacuumBlackHoles.Split
noncomputable section
open Matrix
open scoped Matrix

def FiniteRod.rod : FiniteRod → Rod | .D => .D | .H => .H | .E => .E
def FiniteRod.lo : FiniteRod → Corner | .D => .LD | .H => .DH | .E => .HE
def FiniteRod.hi : FiniteRod → Corner | .D => .DH | .H => .HE | .E => .ER

def Data.jump (p : Data) : FiniteRod → Mat
  | .D => fun i j => ![-p.f,p.d+p.a*p.x,-p.x] i * ![0,1,p.a] j
  | .H => fun i j => ![1,-p.j1,-p.j2] i * ![1,p.w1,p.w2] j
  | .E => fun i j => ![-p.g,-p.t,p.e+p.b*p.t] i * ![0,p.b,1] j

def Data.finite (p : Data) (m : FiniteRod) (y : ℝ) : Mat :=
  fun i j => (y-p.atY m.hi)*(1:Mat) i j+p.jump m i j

def Data.lastTwo (p : Data) (y : ℝ) := p.finite .H y*p.finite .E y
def Data.full (p : Data) (y : ℝ) := p.finite .D y*p.lastTwo y
def Data.leftAdj (p : Data) (y : ℝ) := (p.frame .L).adj (p.upper .L) y
def Data.rightBlock (p : Data) (y : ℝ) := (p.frame .R).block (p.lower .R) (y-p.Z)
def Data.fwd (p : Data) (y : ℝ) :=
  p.step .LD y false*p.step .DH y false*p.step .HE y false*p.step .ER y false

theorem pair_forward (p : Data) (m : FiniteRod) (y : ℝ) :
    (p.frame m.rod).block (p.lower m.rod) (y-p.atY m.lo) *
      (p.frame m.rod).adj (p.upper m.rod) (y-p.atY m.hi)=p.finite m y := by
  cases m <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [FiniteRod.rod,FiniteRod.lo,FiniteRod.hi,Data.frame,Data.lower,Data.upper,
      SameSide.Frame.block,SameSide.Frame.adj,SameSide.core,SameSide.adjCore,Data.finite,
      Data.jump,Data.atY,Data.Z,Data.Y,Data.h] <;> ring

theorem forward_group (p : Data) (y : ℝ) :
    p.fwd y = p.leftAdj y*p.full y*p.rightBlock y := by
  simp only [Data.fwd,Data.step,Data.full,Data.lastTwo,←pair_forward,Data.leftAdj,
    Data.rightBlock,Corner.lo,Corner.hi,FiniteRod.rod,FiniteRod.lo,FiniteRod.hi,Data.atY,
    sub_zero,Bool.false_eq_true,↓reduceIte,Matrix.mul_assoc]

def Data.leftMat (p : Data) (y : ℝ) (V : Mat) := -(p.leftAdj y*V*p.rightBlock y*C)

theorem left_group (p : Data) (hs : SymmetricData p) (y : ℝ) :
    p.num .L y=p.leftMat y (p.full y) := by
  have H := (left_sym p hs y).eq
  have hC : Cᵀ=C := by ext i j;fin_cases i <;> fin_cases j <;> rfl
  change p.num .L y=_
  rw [← H]
  change ((p.frame .L).inv * (-(C*(p.fwd y)ᵀ)) * (p.frame .L).invᵀ)ᵀ=_
  simp only [Data.frame,Matrix.one_mul,Matrix.transpose_one,Matrix.mul_one,
    Matrix.transpose_neg,Matrix.transpose_mul,Matrix.transpose_transpose,hC,forward_group,Data.leftMat]

def Data.onD (p : Data) (T : Mat) (j : Fin 3) := T 1 j+p.a*T 2 j

def Data.dDiagonal (p : Data) (y : ℝ) (T : Mat) :=
  p.rightT*p.onD T 0+(y-p.Z)*p.onD T 1+(p.rightX-p.leftX-p.a*y)*p.onD T 2

def Data.dMat (p : Data) (y : ℝ) (T : Mat) : Mat :=
  let k := p.frame .D
  Neg.neg (k.inv*k.adj (p.lower .D) y*(p.frame .L).block (p.upper .L) y*C*
    (p.rightBlock y)ᵀ*Tᵀ*(k.adj (p.upper .D) (y-p.d))ᵀ*k.invᵀ)

private theorem d_group (p : Data) (y : ℝ) : p.num .D y=p.dMat y (p.lastTwo y) := by
  simp only [Data.num,product,Data.step,Data.lastTwo,←pair_forward,Data.dMat,
    Corner.hi,Corner.lo,FiniteRod.hi,FiniteRod.lo,FiniteRod.rod,Data.atY,
    Data.rightBlock,sub_zero,Bool.false_eq_true,↓reduceIte,Matrix.transpose_mul,
    Matrix.mul_neg,Matrix.neg_mul,Matrix.mul_assoc]

def Data.rows (p : Data) (y : ℝ) : Mat :=
  !![1,0,-p.beta;0,0,1;0,-1/y,p.a+p.leftX/y]

def Data.gram (p : Data) (y : ℝ) : Mat :=
  let V := p.full y
  let T := p.lastTwo y
  let g := y*(-p.onD T 0+p.beta*p.onD T 2)
  !![y*(V 0 0-p.beta*V 0 2),y*V 0 2,g;
     y*V 0 2,-V 2 2,-y*p.onD T 2;
     g,-y*p.onD T 2,p.dDiagonal y T]

local macro "frame_entries" : tactic =>
  `(tactic| simp [Data.dMat,Data.leftMat,Data.leftAdj,Data.rightBlock,Data.frame,
    Data.upper,Data.lower,Data.rows,SameSide.Frame.block,SameSide.Frame.adj,
    SameSide.core,SameSide.adjCore,SameSide.infinityForm,Data.dDiagonal,
    Data.onD,Matrix.mul_apply,Matrix.vecMul_apply_eq_sum,Fin.sum_univ_three])

theorem physical_gram_diagonals (p : Data) (hs : SymmetricData p) (y : ℝ) :
    p.num .L y 2 2= -(p.full y 2 2) ∧ p.num .D y 2 2=p.dDiagonal y (p.lastTwo y) := by
  rw [left_group p hs,d_group]
  generalize p.full y=V
  generalize p.lastTwo y=T
  constructor <;> frame_entries
  all_goals ring

theorem gram_zero (p : Data) (hs : SymmetricData p) : p.gram 0 =
    diagonal ![0,p.num .L 0 2 2,p.num .D 0 2 2] := by
  obtain ⟨a,b⟩ := physical_gram_diagonals p hs 0
  rw [a,b]
  ext i j;fin_cases i <;> fin_cases j <;> simp [Data.gram,diagonal]

private theorem d_factor (p : Data) (y : ℝ) (T : Mat) (j : Fin 3) :
    p.onD (p.finite .D y*T) j=y*p.onD T j := by
  simp [Data.onD,Data.finite,Data.jump,FiniteRod.hi,Data.atY,Matrix.mul_apply,
    Fin.sum_univ_three];ring

private theorem projected (p : Data) (y : ℝ) (hy : y≠0) (V : Mat) :
    let M := p.rows y*p.leftMat y V*(p.rows y)ᵀ
    M 0 0 = y*(V 0 0-p.beta*V 0 2) ∧ M 0 1=y*V 0 2 ∧
    M 2 0= -p.onD V 0+p.beta*p.onD V 2 ∧ M 1 1= -V 2 2 ∧
    M 2 1= -p.onD V 2 ∧ y*M 2 2=p.dDiagonal y V := by
  dsimp only
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> frame_entries <;> field_simp [hy] <;> ring

theorem gram_congruence (p : Data) (hs : SymmetricData p) (y : ℝ) (hy : y≠0) :
    p.gram y=p.rows y*p.num .L y*(p.rows y)ᵀ := by
  let M := p.rows y*p.num .L y*(p.rows y)ᵀ
  have sym : Mᵀ=M := by simp only [M,Matrix.transpose_mul,Matrix.transpose_transpose,
    (left_sym p hs y).eq,Matrix.mul_assoc]
  have H := projected p y hy (p.full y)
  rw [←left_group p hs] at H
  change M 0 0=_ ∧ M 0 1=_ ∧ M 2 0=_ ∧ M 1 1=_ ∧ M 2 1=_ ∧ y*M 2 2=_ at H
  obtain ⟨h00,h01,h20,h11,h21,h22⟩ := H
  have each (j : Fin 3) : p.onD (p.full y) j=y*p.onD (p.lastTwo y) j := d_factor p y _ j
  have diag : p.dDiagonal y (p.full y)=y*p.dDiagonal y (p.lastTwo y) := by
    simp only [Data.dDiagonal,each];ring
  rw [diag,mul_right_inj' hy] at h22
  simp only [each] at h20 h21
  change p.gram y=M
  have swap (i j : Fin 3) : M j i=M i j := congrFun (congrFun sym i) j
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Data.gram,←swap 1 0,←swap 0 2,←swap 1 2,h00,h01,h20,h11,h21,h22] <;> ring

#print axioms gram_congruence
end
end VacuumBlackHoles.Split
