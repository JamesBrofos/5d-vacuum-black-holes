import VacuumBlackHoles.SplitRingExclusion

/-! A signed index-zero split diagram with two strictly unbalanced ordinary corners. -/
namespace VacuumBlackHoles.Split
noncomputable section
open Matrix
open scoped Matrix

def staticSplitRing : Data := ⟨1,1,1,1,0,0,0,0,0,-1/5,0,-1/5⟩

set_option maxHeartbeats 5000000 in
private theorem staticSplitRing_spectral : SymmetricData staticSplitRing := by
  intro y
  change (C*staticSplitRing.fwd y).IsSymm
  rw [forward_group]
  ext i j
  simp only [Matrix.transpose_apply]
  fin_cases i <;> fin_cases j <;> first | rfl | (
    norm_num [staticSplitRing,Data.full,Data.lastTwo,Data.finite,Data.jump,
      Data.atY,FiniteRod.hi,Data.leftAdj,Data.rightBlock,Data.frame,Data.upper,Data.lower,Data.Z,
      Data.Y,Data.h,Data.beta,Data.leftX,Data.rightT,Data.rightX,SameSide.Frame.block,
      SameSide.Frame.adj,SameSide.core,SameSide.adjCore,SameSide.infinityForm,Matrix.mul_apply,
      Matrix.vecMul_apply_eq_sum,Fin.sum_univ_three]
    all_goals ring)

local macro "split_ring_entries" : tactic =>
  `(tactic| norm_num [Data.ordered,Data.r,Data.pole,Data.num,product,Data.step,Data.other,
    Data.atY,Corner.hi,Corner.lo,Data.frame,Data.upper,Data.lower,Data.Z,Data.Y,Data.h,Data.beta,
    Data.leftX,Data.rightT,Data.rightX,SameSide.Frame.block,SameSide.Frame.adj,SameSide.core,
    SameSide.adjCore,SameSide.infinityForm,staticSplitRing,Matrix.mul_apply,
    Matrix.vecMul_apply_eq_sum,Fin.sum_univ_three])

set_option maxHeartbeats 5000000 in
theorem staticSplitRing_entries :
    staticSplitRing.ordered = ![-3/10,5/3,-5/4,-1/2,1/2,5/4,-5/3,3/10] := by
  ext i;fin_cases i <;> split_ring_entries

set_option maxHeartbeats 5000000 in
theorem staticSplitRing_lower_gauges : LowerGauges staticSplitRing := by
  unfold LowerGauges
  split_ring_entries

theorem staticSplitRing_signed : Signed staticSplitRing := by
  have vals := staticSplitRing_entries
  let p := staticSplitRing
  have signs : p.ordered 0<0 ∧ 0<p.ordered 1 ∧ p.ordered 2<0 ∧ p.ordered 3<0 ∧
      0<p.ordered 4 ∧ 0<p.ordered 5 ∧ p.ordered 6<0 ∧ 0<p.ordered 7 := by
    dsimp [p]; rw [vals]; norm_num
  exact ⟨by norm_num [staticSplitRing],by norm_num [staticSplitRing,Data.h],by norm_num [staticSplitRing],
    staticSplitRing_spectral,signs.1,signs.2.1,signs.2.2.1,signs.2.2.2.1,signs.2.2.2.2.1,
    signs.2.2.2.2.2.1,signs.2.2.2.2.2.2.1,signs.2.2.2.2.2.2.2⟩

theorem staticSplitRing_balance_sums :
    1-staticSplitRing.a*staticSplitRing.b=0 ∧
    staticSplitRing.r .L .LD+staticSplitRing.r .D .LD=41/30 ∧
    staticSplitRing.r .E .ER+staticSplitRing.r .R .ER= -41/30 := by
  refine ⟨by norm_num [staticSplitRing],?_⟩
  change staticSplitRing.ordered 0+staticSplitRing.ordered 1=_ ∧
    staticSplitRing.ordered 6+staticSplitRing.ordered 7=_
  rw [staticSplitRing_entries]
  norm_num

#print axioms staticSplitRing_signed
#print axioms staticSplitRing_lower_gauges
#print axioms staticSplitRing_balance_sums
end
end VacuumBlackHoles.Split
