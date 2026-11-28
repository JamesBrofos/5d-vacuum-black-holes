import VacuumBlackHoles.SameSidePairFactors

/-! The time row and the two physical axial rows evaluated on the original
right matrix. The cleared Gram entries are regular polynomials in y. -/
namespace VacuumBlackHoles.SameSide.Pair
noncomputable section
open Matrix
open scoped Matrix

def Data.delta (p : Data) (y : ℝ) := y-p.Z
def Data.rows (p : Data) (y : ℝ) : Mat :=
  !![1,0,p.alpha;0,0,1;0,-1/p.delta y,p.m+p.rightX/p.delta y]

def Data.outerDiagonal (p : Data) (y : ℝ) (T : Mat) :=
  p.m*p.delta y*p.project T 1-p.Beta*p.project T 0-
    (p.leftX-p.rightX)*p.project T 1-y*p.project T 2

def Data.regularGram (p : Data) (y : ℝ) : Mat :=
  let V := p.full y
  let v := p.project (p.short y)
  let a := p.alpha
  let t := a*v 1-v 0
  let z := p.delta y
  !![V 0 0-a*V 0 1,-V 0 1,t;
    -z*V 0 1,V 1 1,z*v 1;
    z*t,z*v 1,p.outerDiagonal y (p.short y)]

def Data.gram (p : Data) (y : ℝ) : Mat := diagonal ![p.delta y,1,1]*p.regularGram y
def Data.gramPole (p : Data) (i : Junction) : Mat := (p.other i)⁻¹ • p.gram (p.atY i)

local macro "expand_outer" : tactic =>
  `(tactic| simp [Data.rightRaw, Data.outerRaw,Data.rod,swapFrame,leftRod,finiteRod,
    Frame.block,Frame.adj,core,adjCore,infinityForm,Data.delta,Data.rows,Data.outerDiagonal,
    Data.project,Matrix.mul_apply,Matrix.vecMul_apply_eq_sum,Fin.sum_univ_three])

theorem diagonals (p : Data) (h : Signed p) (y : ℝ) :
    p.num .R y 2 2=p.full y 1 1 ∧ p.num .E y 2 2=p.outerDiagonal y (p.short y) := by
  rw [right_grouped p h,outer_grouped p h]
  generalize p.full y=V
  generalize p.short y=T
  constructor <;> expand_outer
  ring

private theorem contract (p : Data) (y : ℝ) (V : Mat) (hy : p.delta y≠0) :
    let G := p.rows y*p.rightRaw y V*(p.rows y)ᵀ
    let a := p.alpha
    let z := p.delta y
    let v := p.project V
    G 0 0=z*(V 0 0-a*V 0 1) ∧ G 0 1= -z*V 0 1 ∧ G 2 0=a*v 1-v 0 ∧
    G 1 1=V 1 1 ∧ G 2 1=v 1 ∧ z*G 2 2=p.outerDiagonal y V := by
  have nz : y-p.Z≠0 := hy
  dsimp only
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> expand_outer <;> field_simp [nz] <;> ring

theorem gram_congruence (p : Data) (h : Signed p) (y : ℝ) (hy : p.delta y≠0) :
    p.gram y=p.rows y*p.num .R y*(p.rows y)ᵀ := by
  let M := p.num .R y
  let W := p.rows y
  let G := W*M*Wᵀ
  have sym : Gᵀ=G := by simp only [G,Matrix.transpose_mul,Matrix.transpose_transpose,
    show Mᵀ=M from (num_symmetric p h .R y).eq,Matrix.mul_assoc]
  have eq := contract p y (p.full y) hy
  rw [←right_grouped p h] at eq
  change G 0 0=p.delta y*(p.full y 0 0-p.alpha*p.full y 0 1) ∧
    G 0 1= -p.delta y*p.full y 0 1 ∧ G 2 0=p.alpha*p.project (p.full y) 1-p.project (p.full y) 0 ∧
    G 1 1=p.full y 1 1 ∧ G 2 1=p.project (p.full y) 1 ∧
    p.delta y*G 2 2=p.outerDiagonal y (p.full y) at eq
  obtain ⟨a,b,c,d,e,f⟩ := eq
  have v (i : Fin 3) : p.project (p.full y) i=p.delta y*p.project (p.short y) i :=
    project_outer p (p.short y) y i
  simp only [v] at c e
  have dd : p.outerDiagonal y (p.full y)=p.delta y*p.outerDiagonal y (p.short y) := by
    simp only [Data.outerDiagonal,v];ring
  rw [dd,mul_right_inj' hy] at f
  have s (i j : Fin 3) : G j i=G i j := congrFun (congrFun sym i) j
  change p.gram y=G
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Data.gram,Data.regularGram,Matrix.diagonal_mul,a,b,c,d,e,f,←s 1 0,←s 0 2,←s 1 2] <;> ring

theorem terminal_gram (p : Data) (h : Signed p) :
    p.gram p.Z=diagonal ![0,p.num .R p.Z 2 2,p.num .E p.Z 2 2] := by
  obtain ⟨r,e⟩ := diagonals p h p.Z
  rw [r,e]
  ext i j;fin_cases i <;> fin_cases j <;>
    simp only [Data.gram,Matrix.diagonal_mul] <;> simp [Data.regularGram,Data.delta,Matrix.diagonal]

#print axioms gram_congruence
#print axioms terminal_gram
end
end VacuumBlackHoles.SameSide.Pair
