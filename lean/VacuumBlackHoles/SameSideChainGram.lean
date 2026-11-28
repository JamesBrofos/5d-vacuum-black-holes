import VacuumBlackHoles.SameSideChainFactors
import VacuumBlackHoles.SameSideChainNodes
import VacuumBlackHoles.FiveRodOuterPoles

/-! The finite and exterior physical axial rows and the normalized time row.
The final angular vector (m,t) is arbitrary. -/
namespace VacuumBlackHoles.SameSide.Chain
noncomputable section
open Matrix
open scoped Matrix

def Data.rows (p : Data) (y : ℝ) : M :=
  !![1,0,p.alpha;0,0,1;0,-p.t/p.delta y,p.m+p.t*p.rightX/p.delta y]

def Data.lastDiagonal (p : Data) (y : ℝ) (T : M) :=
  p.m*p.delta y*p.project T 1-p.t*p.Beta*p.project T 0-
    p.t*(p.leftX-p.rightX)*p.project T 1-p.t*y*p.project T 2

def Data.timeNum (p : Data) (y : ℝ) := p.full y 0 0-p.alpha*p.full y 0 1

def Data.regularGram (p : Data) (y : ℝ) : M :=
  let V := p.full y
  let v := p.project (p.short y)
  let a := p.alpha
  let b := a*v 1-v 0
  let z := p.delta y
  !![p.timeNum y,-V 0 1,b;
    -z*V 0 1,V 1 1,z*v 1;
    z*b,z*v 1,p.lastDiagonal y (p.short y)]

def Data.gram (p : Data) (y : ℝ) : M := diagonal ![p.delta y,1,1]*p.regularGram y
def Data.gramPole (p : Data) (y : ℝ) : M := (p.den y)⁻¹ • p.gram y

local macro "expand_chain" : tactic =>
  `(tactic| simp [Data.rightRaw, Data.lastRaw, Data.right,Data.L,leftRod,Frame.block,Frame.adj,
    core,adjCore,infinityForm,Data.delta,Data.rows,Data.lastDiagonal,Data.project,Matrix.mul_apply,
    Matrix.vecMul_apply_eq_sum,Fin.sum_univ_three])

theorem diagonals (p : Data) (h : Signed p) (y : ℝ) :
    p.rightNum y 2 2=p.full y 1 1 ∧ p.lastNum y 2 2=p.lastDiagonal y (p.short y) := by
  rw [right_grouped,last_grouped p h]
  generalize p.full y=V
  generalize p.short y=T
  constructor
  · expand_chain
  · expand_chain
    simp only [(signed_last p h).frame.inv_lower.2,Data.m,Data.t]
    ring

private theorem contract (p : Data) (y : ℝ) (V : M) (hy : p.delta y≠0) :
    let G := p.rows y*p.rightRaw y V*(p.rows y)ᵀ
    let a := p.alpha
    let z := p.delta y
    let v := p.project V
    G 0 0=z*(V 0 0-a*V 0 1) ∧ G 0 1= -z*V 0 1 ∧ G 2 0=a*v 1-v 0 ∧
    G 1 1=V 1 1 ∧ G 2 1=v 1 ∧ z*G 2 2=p.lastDiagonal y V := by
  have nz : y-p.Z≠0 := hy
  dsimp only
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> expand_chain <;> field_simp [nz] <;> ring

theorem gram_congruence (p : Data) (h : Signed p) (y : ℝ) (hy : p.delta y≠0) :
    p.gram y=p.rows y*p.rightNum y*(p.rows y)ᵀ := by
  let M := p.rightNum y
  let W := p.rows y
  let G := W*M*Wᵀ
  have sym : Gᵀ=G := by simp only [G,Matrix.transpose_mul,Matrix.transpose_transpose,
    show Mᵀ=M from (right_symmetric p h y).eq,Matrix.mul_assoc]
  have eq := contract p y (p.full y) hy
  rw [←right_grouped p] at eq
  change G 0 0=p.delta y*(p.full y 0 0-p.alpha*p.full y 0 1) ∧
    G 0 1= -p.delta y*p.full y 0 1 ∧ G 2 0=p.alpha*p.project (p.full y) 1-p.project (p.full y) 0 ∧
    G 1 1=p.full y 1 1 ∧ G 2 1=p.project (p.full y) 1 ∧
    p.delta y*G 2 2=p.lastDiagonal y (p.full y) at eq
  obtain ⟨a,b,c,d,e,f⟩ := eq
  have v := project_full p h y
  simp only [v] at c e
  have dd : p.lastDiagonal y (p.full y)=p.delta y*p.lastDiagonal y (p.short y) := by
    simp only [Data.lastDiagonal,v];ring
  rw [dd,mul_right_inj' hy] at f
  have s (i j : Fin 3) : G j i=G i j := congrFun (congrFun sym i) j
  change p.gram y=G
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Data.gram,Data.regularGram,Data.timeNum,Matrix.diagonal_mul,a,b,c,d,e,f,←s 1 0,←s 0 2,←s 1 2] <;>ring

theorem terminal_gram (p : Data) (h : Signed p) :
    p.gram p.Z=diagonal ![0,p.rightNum p.Z 2 2,p.lastNum p.Z 2 2] := by
  obtain ⟨r,e⟩ := diagonals p h p.Z
  rw [r,e]
  ext i j;fin_cases i <;> fin_cases j <;>
    simp only [Data.gram,Matrix.diagonal_mul] <;> simp [Data.regularGram,Data.delta,Matrix.diagonal]

theorem terminal_physical (p : Data) :
    p.u=2*(p.rightNum p.Z 2 2/(2*poleFactors p.before p.Z)) ∧
      p.q= -2*(p.lastNum p.Z 2 2/(2*poleFactors p.before p.Z)) := by
  constructor <;> simp only [Data.u,Data.q,rightResidue,leftResidue,List.append_nil,Data.terminal,Data.rightNum,
    Data.lastNum,Data.corners]

theorem terminal_gram_pole (p : Data) (h : Signed p) :
    p.gramPole p.Z=diagonal ![0,p.u,-p.q] := by
  obtain ⟨r,e⟩ := terminal_physical p
  rw [Data.gramPole,terminal_gram p h,(terminal_den p h).1,r,e]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.diagonal,div_eq_mul_inv] <;>ring

theorem gram_lower_square (p : Data) (h : Signed p) (l : List K) (c : K) (r : List K)
    (eq : p.before=l++c::r) :
    ∃ v : Fin 3 → ℝ, p.gramPole c.atY=(2*rightResidue l c (r++[p.terminal])) • poleSquare v := by
  obtain ⟨v,hv⟩ := exterior_lower_square p h l c r eq
  have member : c.atY∈p.earlier := by simp [Data.earlier,eq]
  have nz : p.delta c.atY≠0 := sub_ne_zero.mpr (before_lt_terminal p h member).ne
  refine ⟨p.rows c.atY *ᵥ v,?_⟩
  rw [Data.gramPole,gram_congruence p h _ nz,←Matrix.smul_mul,←Matrix.mul_smul]
  change p.rows c.atY*p.exteriorPole c.atY*(p.rows c.atY)ᵀ=_
  rw [hv,Matrix.mul_smul,Matrix.smul_mul]
  exact congrArg (fun X : M => (2*rightResidue l c (r++[p.terminal])) • X)
    (FiveRod.OuterGram.square_congruence (p.rows c.atY) v)

#print axioms gram_congruence
#print axioms terminal_gram_pole
#print axioms gram_lower_square
end
end VacuumBlackHoles.SameSide.Chain
