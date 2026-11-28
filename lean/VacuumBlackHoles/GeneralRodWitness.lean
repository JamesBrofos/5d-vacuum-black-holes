import VacuumBlackHoles.GeneralRodStatement

/-! Two native original-matrix controls for the index statement, the
zero-index balanced ring and the unit-index nonrotating Myers–Perry data. -/
namespace VacuumBlackHoles.GeneralTransfer.Witness
noncomputable section
open SameSide Matrix
open scoped Matrix

def spherical : GeneralTransfer.Data := ⟨0,0,0,0,[],[]⟩
def ringAxis : R := ⟨⟨1,1⟩,9/7,(0,0),(0,0)⟩
def ringData : GeneralTransfer.Data := ⟨8/7,0,1/2,0,[],[ringAxis]⟩

private theorem axis_normal : Chain.NormalAxis ringAxis := by
  refine ⟨?_,rfl,rfl,by norm_num [ringAxis]⟩
  constructor <;> simp [ringAxis,upperTimeZero,lowerTimeZero,spatialDet]

private theorem split_two {α : Type*} (a b : α) (l : List α) (c : α) (r : List α)
    (cut : [a,b]=l++c::r) :
    (l=[] ∧ c=a ∧ r=[b]) ∨ (l=[a] ∧ c=b ∧ r=[]) := by
  cases l with
  | nil => simp_all
  | cons x xs =>
    cases xs with
    | nil => simp_all
    | cons y ys => simp at cut

private theorem split_three {α : Type*} (a b e : α) (l : List α) (c : α) (r : List α)
    (cut : [a,b,e]=l++c::r) :
    (l=[] ∧ c=a ∧ r=[b,e]) ∨ (l=[a] ∧ c=b ∧ r=[e]) ∨ (l=[a,b] ∧ c=e ∧ r=[]) := by
  cases l with
  | nil => simp_all
  | cons x xs =>
    rcases List.cons.inj cut with ⟨rfl,next⟩
    rcases split_two _ _ _ _ _ next with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;> simp

private def lastRing : K := ⟨12/7,ringAxis,ringData.right⟩


private theorem sphere_nodes : spherical.corners=[spherical.horizonLower,spherical.horizonUpper] := by
  rfl

private theorem ring_nodes : ringData.corners=[ringData.horizonLower,ringData.horizonUpper,lastRing] := by
  simp [Data.corners,Data.finite,ringData,Data.horizonLower,Data.horizonUpper,
    Data.rightNeighbor,Data.leftNeighbor,Chain.lastRod,Data.B,Data.A,Chain.lastY,Data.H,
    SameSide.Data.horizon,Data.charges,Data.h,SameSide.Data.h,junctions,ringAxis,lastRing]
  norm_num

set_option maxRecDepth 12000
set_option maxHeartbeats 2500000
local macro "evaluate_rods" : tactic => `(tactic|
  norm_num [spherical,ringData,ringAxis,lastRing,Data.spectral,Data.corners,Data.finite,Data.h,
    Data.H,Data.leftNeighbor,Data.rightNeighbor,Data.horizonLower,Data.horizonUpper,Data.firstPart,
    Data.afterH,Data.lastPart,Data.Hminus,Data.Hplus,Data.Dplus,Data.Rminus,Data.A,Data.B,
    Data.charges,Data.L,Data.right,Data.totalJump,forwardJump,Chain.lastRod,Chain.lastY,
    Chain.jump,Chain.jumpCore,SameSide.Data.h,SameSide.Data.horizon,leftRod,junctions,leftResidue,
    rightResidue,poleFactors,forwardProduct,backwardProduct,numerator,Corner.forward,
    Corner.backward,Frame.block,Frame.adj,adjCore,core,infinityForm,Matrix.mul_apply,
    Matrix.transpose_apply,Matrix.vecMul_apply_eq_sum,Fin.sum_univ_three] <;> ring)

private theorem sphere_symmetry (y : ℝ) : (spherical.spectral y).IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> first | rfl | evaluate_rods

private theorem ring_symmetry (y : ℝ) : (ringData.spectral y).IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> first | rfl | evaluate_rods

private theorem ring_corner :
    leftResidue [ringData.horizonLower,ringData.horizonUpper] lastRing [] = -2/3 ∧
    rightResidue [ringData.horizonLower,ringData.horizonUpper] lastRing [] = 2/3 := by
  evaluate_rods

theorem sphere_signed : Signed spherical := by
  refine ⟨by evaluate_rods,by simp [Data.axes,spherical],sphere_symmetry,by evaluate_rods,
    by evaluate_rods,?_,?_⟩ <;> intro pre c post cut hn
  · rw [sphere_nodes] at cut
    rcases split_two _ _ _ _ _ cut with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
    · evaluate_rods
    · exact (hn rfl).elim
  · rw [sphere_nodes] at cut
    rcases split_two _ _ _ _ _ cut with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
    · exact (hn rfl).elim
    · evaluate_rods

theorem ring_signed : Signed ringData := by
  refine ⟨by evaluate_rods,by simpa [Data.axes,ringData] using axis_normal,ring_symmetry,
    by evaluate_rods,by evaluate_rods,?_,?_⟩ <;> intro pre c post cut hn
  · rw [ring_nodes] at cut
    rcases split_three _ _ _ _ _ _ cut with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
    · evaluate_rods
    · exact (hn rfl).elim
    · rw [ring_corner.1]; norm_num
  · rw [ring_nodes] at cut
    rcases split_three _ _ _ _ _ _ cut with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
    · exact (hn rfl).elim
    · evaluate_rods
    · rw [ring_corner.2]; norm_num

theorem spherical_witness : Signed spherical ∧ spherical.Balanced ∧ spherical.index=1 := by
  refine ⟨sphere_signed,?_,by norm_num [Data.index,General.wedge,direction,Data.leftNeighbor,
    Data.rightNeighbor,Data.L,leftRod,Data.right,spherical,Chain.lastRod]⟩
  intro pre c post cut a b
  rw [sphere_nodes] at cut
  rcases split_two _ _ _ _ _ cut with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
  · exact (a rfl).elim
  · exact (b rfl).elim

theorem ring_witness : Signed ringData ∧ ringData.Balanced ∧ ringData.index=0 := by
  refine ⟨ring_signed,?_,by norm_num [Data.index,General.wedge,direction,Data.leftNeighbor,
    Data.rightNeighbor,Data.L,leftRod,ringData,ringAxis,Chain.lastRod]⟩
  intro pre c post cut a b
  rw [ring_nodes] at cut
  rcases split_three _ _ _ _ _ _ cut with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
  · exact (a rfl).elim
  · exact (b rfl).elim
  · rw [ring_corner.1,ring_corner.2]; ring

#print axioms spherical_witness
#print axioms ring_witness

end
end VacuumBlackHoles.GeneralTransfer.Witness
