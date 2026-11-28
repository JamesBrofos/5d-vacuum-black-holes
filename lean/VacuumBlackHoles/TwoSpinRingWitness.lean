import VacuumBlackHoles.GeneralRodWitness

/-! The rational two-spin Pomeransky–Sen’kov control obtained at
ω₁ = 2/3, t = 17/9 in Lucietti–Tomlinson §5.6, (262), (266)–(270). -/
namespace VacuumBlackHoles.GeneralTransfer.TwoSpinRing
noncomputable section
open SameSide Matrix
open scoped Matrix

def finiteAxis : R := ⟨⟨1,1⟩,15/28,(0,0),(5/12,-15/56)⟩
def data : GeneralTransfer.Data := ⟨13/14,1/7,2/3,17/12,[],[finiteAxis]⟩
private def last : K := ⟨5/7,finiteAxis,data.right⟩

private theorem normal : Chain.NormalAxis finiteAxis := by
  refine ⟨?_,rfl,rfl,by norm_num [finiteAxis]⟩
  constructor <;> simp [finiteAxis,upperTimeZero,lowerTimeZero,spatialDet]

private theorem nodes : data.corners = [data.horizonLower,data.horizonUpper,last] := by
  norm_num [Data.corners,Data.finite,data,Data.horizonLower,Data.horizonUpper,
    Data.rightNeighbor,Data.leftNeighbor,Chain.lastRod,Data.B,Data.A,Chain.lastY,
    Data.H,SameSide.Data.horizon,Data.charges,Data.h,SameSide.Data.h,junctions,finiteAxis,last]

set_option maxRecDepth 12000
set_option maxHeartbeats 2500000
local macro "compute_ring" : tactic => `(tactic|
  norm_num [data,finiteAxis,last,Data.spectral,Data.corners,Data.finite,Data.h,
    Data.H,Data.leftNeighbor,Data.rightNeighbor,Data.horizonLower,Data.horizonUpper,Data.firstPart,
    Data.afterH,Data.lastPart,Data.Hminus,Data.Hplus,Data.Dplus,Data.Rminus,Data.A,Data.B,
    Data.charges,Data.L,Data.right,Data.totalJump,forwardJump,Chain.lastRod,Chain.lastY,
    Chain.jump,Chain.jumpCore,SameSide.Data.h,SameSide.Data.horizon,leftRod,junctions,leftResidue,
    rightResidue,poleFactors,forwardProduct,backwardProduct,numerator,Corner.forward,
    Corner.backward,Frame.block,Frame.adj,adjCore,core,infinityForm,Matrix.mul_apply,
    Matrix.transpose_apply,Matrix.vecMul_apply_eq_sum,Fin.sum_univ_three] <;> ring)

private theorem symmetry (y : ℝ) : (data.spectral y).IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> first | rfl | compute_ring

private theorem ordinary :
    leftResidue [data.horizonLower,data.horizonUpper] last [] = -9/10 ∧
    rightResidue [data.horizonLower,data.horizonUpper] last [] = 9/10 := by
  constructor <;> compute_ring

private theorem cases_of_cut (l : List K) (k : K) (r : List K) (cut : data.corners = l ++ k :: r) :
    (l=[] ∧ k=data.horizonLower ∧ r=[data.horizonUpper,last]) ∨
    (l=[data.horizonLower] ∧ k=data.horizonUpper ∧ r=[last]) ∨
    (l=[data.horizonLower,data.horizonUpper] ∧ k=last ∧ r=[]) := by
  rw [nodes] at cut
  cases l with
  | nil => simp_all
  | cons x l =>
    obtain ⟨rfl,h1⟩ := List.cons.inj cut
    cases l with
    | nil => simp_all
    | cons y l =>
      obtain ⟨rfl,h2⟩ := List.cons.inj h1
      cases l with
      | nil => simp_all
      | cons z zs => simp at h2

theorem signed : Signed data := by
  refine ⟨by compute_ring, by simpa [data,Data.axes] using normal, symmetry,
    by compute_ring, by compute_ring, ?_, ?_⟩ <;> intro l k r cut exc
  · rcases cases_of_cut l k r cut with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
    · compute_ring
    · exact (exc rfl).elim
    · rw [ordinary.1]; norm_num
  · rcases cases_of_cut l k r cut with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
    · exact (exc rfl).elim
    · compute_ring
    · rw [ordinary.2]; norm_num

theorem control : Signed data ∧ data.Balanced ∧ data.index = 0 ∧ data.j1 ≠ 0 ∧ data.j2 ≠ 0 ∧
    data.axes.length = 1 ∧ data.h = 5/28 := by
  refine ⟨signed,?_,?_,by norm_num [data],by norm_num [data],rfl,by compute_ring⟩
  · intro l k r cut ha hb
    rcases cases_of_cut l k r cut with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
    · exact (ha rfl).elim
    · exact (hb rfl).elim
    · rw [ordinary.1,ordinary.2]; ring
  · norm_num [Data.index,General.wedge,direction,Data.leftNeighbor,Data.rightNeighbor,Data.L,
      leftRod,data,finiteAxis,Chain.lastRod]

#print axioms control
end
end VacuumBlackHoles.GeneralTransfer.TwoSpinRing
