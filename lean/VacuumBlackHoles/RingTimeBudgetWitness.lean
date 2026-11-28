import VacuumBlackHoles.RingNativeTimeBudget
import VacuumBlackHoles.TwoSpinRingWitness
import VacuumBlackHoles.SplitRingNativeWitness

/-! Exact controls for both exterior time moments on a balanced rotating
black ring and a positive-length signed split diagram. -/
namespace VacuumBlackHoles.GeneralTransfer.TwoSpinRing
noncomputable section
open SameSide Matrix Finset
open scoped Matrix

private theorem left_support : leftTimeNodes data={0} := by
  have nodes : data.corners.map Corner.atY=[0,5/28,5/7] := by
    norm_num [GeneralTransfer.Data.corners,Data.finite,data,Data.B,Data.A,Chain.lastY,Data.h,
      Data.charges,SameSide.Data.h,Data.H,SameSide.Data.horizon,junctions,finiteAxis]
  have bound : data.B=5/28 := by norm_num [Data.B,Data.A,Chain.lastY,data,Data.h,Data.charges,SameSide.Data.h]
  ext x
  rw [leftTimeNodes,Finset.mem_filter,Data.nodes,List.mem_toFinset,nodes,bound]
  simp only [List.mem_cons,List.not_mem_nil,or_false,Finset.mem_singleton]
  constructor
  · rintro ⟨a|a|a,b⟩ <;> linarith only [a,b]
  · rintro rfl; exact ⟨Or.inl rfl,by norm_num⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2500000 in
private theorem horizon_weight : data.Hplus=5/9 := by
  norm_num [Data.Hplus,Data.firstPart,Data.afterH,Data.lastPart,Data.horizonLower,Data.horizonUpper,
    Data.leftNeighbor,Data.rightNeighbor,Data.toUpper,Data.finite,data,Data.B,Data.A,Chain.lastY,
    Data.h,Data.charges,SameSide.Data.h,Data.H,SameSide.Data.horizon,junctions,finiteAxis,Data.L,
    Data.right,Data.totalJump,forwardJump,Chain.jump,Chain.jumpCore,leftRod,Chain.lastRod,
    leftResidue,rightResidue,poleFactors,forwardProduct,backwardProduct,numerator,Corner.forward,
    Corner.backward,Frame.block,Frame.adj,adjCore,core,infinityForm,Matrix.mul_apply,
    Matrix.transpose_apply,Matrix.vecMul_apply_eq_sum,Fin.sum_univ_three]

theorem time_budgets : leftBudget data=1/7 ∧ rightBudget data=19/28 := by
  have reading := (normalized_time_measures data signed).1
  rw [left_support,horizon_weight] at reading
  have horizon := control.2.2.2.2.2.2
  have zero : data.A=0 := rfl
  have left : leftBudget data=1/7 := by
    rw [leftBudget,left_support,Finset.sum_singleton,Data.B,zero,horizon]
    simp at reading
    linarith only [reading]
  exact ⟨left,by linarith only [left,total_time_budget data signed,horizon]⟩

#print axioms time_budgets
end
end VacuumBlackHoles.GeneralTransfer.TwoSpinRing

namespace VacuumBlackHoles.Split.NativeRingWitness
open GeneralTransfer
theorem static_time_budgets : leftBudget data=0 ∧ rightBudget data=0 := by
  have hh : data.h=1 := by norm_num [data,GeneralTransfer.Data.h,GeneralTransfer.Data.charges,SameSide.Data.h]
  obtain ⟨lp,rp⟩ := budgets_nonneg data signed
  have sum := total_time_budget data signed
  rw [hh] at sum
  constructor <;> linarith

#print axioms static_time_budgets
end VacuumBlackHoles.Split.NativeRingWitness
