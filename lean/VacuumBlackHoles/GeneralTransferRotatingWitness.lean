import VacuumBlackHoles.GeneralRodStatement

/-! An exact two-spin Myers–Perry datum, normalized as in the original
transfer system. Both horizon and exterior determinant bounds are attained. -/
namespace VacuumBlackHoles.GeneralTransfer.RotatingWitness
noncomputable section
open SameSide Matrix
open scoped Matrix

def point : GeneralTransfer.Data := ⟨9/35,-16/35,1/3,-1/2,[],[]⟩

private theorem nodes : point.corners=[point.horizonLower,point.horizonUpper] := rfl

private theorem cut_cases (l : List K) (c : K) (r : List K) (cut : point.corners=l++c::r) :
    (l=[] ∧ c=point.horizonLower ∧ r=[point.horizonUpper]) ∨
    (l=[point.horizonLower] ∧ c=point.horizonUpper ∧ r=[]) := by
  rw [nodes] at cut
  cases l with
  | nil => simp_all
  | cons x xs =>
    cases xs with
    | nil => simp_all
    | cons z zs => simp at cut

set_option maxRecDepth 12000
set_option maxHeartbeats 2500000
local macro "evaluate_point" : tactic => `(tactic|
  norm_num [point,Data.spectral,Data.corners,Data.finite,Data.h,Data.H,Data.leftNeighbor,
    Data.rightNeighbor,Data.horizonLower,Data.horizonUpper,Data.firstPart,Data.afterH,
    Data.lastPart,Data.Hminus,Data.Hplus,Data.Dplus,Data.Rminus,Data.A,Data.B,Data.charges,
    Data.L,Data.right,Data.totalJump,forwardJump,Chain.lastRod,Chain.lastY,Chain.jump,
    Chain.jumpCore,SameSide.Data.h,SameSide.Data.horizon,leftRod,junctions,leftResidue,
    rightResidue,poleFactors,forwardProduct,backwardProduct,numerator,Corner.forward,
    Corner.backward,Frame.block,Frame.adj,adjCore,core,infinityForm,Matrix.mul_apply,
    Matrix.transpose_apply,Matrix.vecMul_apply_eq_sum,Fin.sum_univ_three] <;> ring)

theorem symmetry (y : ℝ) : (point.spectral y).IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> first | rfl | evaluate_point

theorem weights :
    point.h=24/35 ∧ point.Dplus=4/3 ∧ point.Hminus=8/9 ∧
    point.Hplus=3/4 ∧ point.Rminus=9/8 := by
  evaluate_point

theorem signed : Signed point := by
  obtain ⟨hh,hd,hm,hp,hr⟩ := weights
  refine ⟨by linarith,by simp [Data.axes,point],symmetry,by linarith,by linarith,?_,?_⟩
  · intro l c r cut exc
    rcases cut_cases l c r cut with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
    · change -2*leftResidue [] point.horizonLower [point.horizonUpper]=4/3 at hd
      linarith
    · exact (exc rfl).elim
  · intro l c r cut exc
    rcases cut_cases l c r cut with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
    · exact (exc rfl).elim
    · change 2*rightResidue [point.horizonLower] point.horizonUpper []=9/8 at hr
      linarith

theorem equality :
    point.j1≠0 ∧ point.j2≠0 ∧ Signed point ∧ point.Balanced ∧ point.index=1 ∧
    point.Dplus*point.Hplus=1 ∧ point.Rminus*point.Hminus=1 ∧
    point.index^2=point.Dplus*point.Hminus*point.Rminus*point.Hplus := by
  obtain ⟨_,hd,hm,hp,hr⟩ := weights
  have hi : point.index=1 := by
    norm_num [Data.index,General.wedge,direction,Data.leftNeighbor,Data.rightNeighbor,Data.L,
      leftRod,Data.right,point,Chain.lastRod]
  refine ⟨by norm_num [point],by norm_num [point],signed,?_,hi,?_,?_,?_⟩
  · intro l c r cut a b
    rcases cut_cases l c r cut with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
    · exact (a rfl).elim
    · exact (b rfl).elim
  all_goals norm_num [hi,hd,hm,hp,hr]

#print axioms equality
end
end VacuumBlackHoles.GeneralTransfer.RotatingWitness
