import VacuumBlackHoles.GeneralRodWitness

/-! A signed balanced rational-frame example. The real normal-axis predicates
alone allow generator rescalings incompatible with the primitive angular lattice. -/
namespace VacuumBlackHoles.GeneralTransfer.RealFrameWitness
noncomputable section
open SameSide Matrix
open scoped Matrix

private def leftFrame : Frame ℝ := ⟨!![1,0,0;0,22/91,0;0,0,91/22],
  !![1,0,0;0,91/22,0;0,0,22/91]⟩
private def rightFrame : Frame ℝ := ⟨!![1,0,0;0,0,91/22;0,22/91,0],
  !![1,0,0;0,0,91/22;0,22/91,0]⟩

private def axis (frame : Frame ℝ) (length : ℝ) : R := ⟨frame,length,(0,0),(0,0)⟩
private def a := axis leftFrame (4/165)
private def b := axis rightFrame (64/6435)
private def c := axis leftFrame (32/585)
def point : GeneralTransfer.Data := ⟨0,0,0,0,[],[a,b,c]⟩

set_option maxRecDepth 12000
set_option maxHeartbeats 2500000

private theorem normalFrame (f : Frame ℝ) (hf : f = leftFrame ∨ f = rightFrame)
    (l : ℝ) (hl : 0 < l) : Chain.NormalAxis (axis f l) := by
  rcases hf with rfl | rfl <;> refine ⟨?_,rfl,rfl,hl⟩ <;> constructor
  all_goals first
    | (ext i j; fin_cases i <;> fin_cases j <;>
       norm_num [axis,leftFrame,rightFrame,Matrix.mul_apply,Fin.sum_univ_three])
    | norm_num [axis,leftFrame,rightFrame,upperTimeZero,lowerTimeZero,spatialDet]

private theorem axes_normal (r : R) (hr : r ∈ point.axes) : Chain.NormalAxis r := by
  simp [Data.axes,point] at hr
  rcases hr with rfl | rfl | rfl
  · exact normalFrame _ (Or.inl rfl) _ (by norm_num)
  · exact normalFrame _ (Or.inr rfl) _ (by norm_num)
  · exact normalFrame _ (Or.inl rfl) _ (by norm_num)

private def c₀ : K := ⟨0,point.L,point.H⟩
private def c₁ : K := ⟨1,point.H,a⟩
private def c₂ : K := ⟨169/165,a,b⟩
private def c₃ : K := ⟨169/165+64/6435,b,c⟩
private def c₄ : K := ⟨169/165+64/6435+32/585,c,point.right⟩

private theorem nodes : point.corners = [c₀,c₁,c₂,c₃,c₄] := by
  norm_num [Data.corners,junctions,Data.finite,point,a,b,c,axis,c₀,c₁,c₂,c₃,c₄,
    Data.H,Data.charges,SameSide.Data.horizon,SameSide.Data.h]

local macro "expand_rods" : tactic => `(tactic|
  norm_num [point,a,b,c,axis,leftFrame,rightFrame,c₀,c₁,c₂,c₃,c₄,
    Data.H,Data.h,Data.charges,Data.L,Data.right,Data.totalJump,Data.finite,
    forwardJump,Chain.jump,Chain.jumpCore,SameSide.Data.h,SameSide.Data.horizon,leftRod,
    leftResidue,rightResidue,poleFactors,forwardProduct,backwardProduct,numerator,
    Corner.forward,Corner.backward,Frame.block,Frame.adj,adjCore,core,infinityForm,
    Matrix.mul_apply,Matrix.transpose_apply,Matrix.vecMul_apply_eq_sum,Fin.sum_univ_three] <;> ring)

private theorem symm (y : ℝ) : (point.spectral y).IsSymm := by
  unfold Data.spectral
  rw [nodes]
  ext i j; fin_cases i <;> fin_cases j <;> first | rfl | expand_rods

private def Readings (l : List K) (k : K) (r : List K) : Prop :=
  (k.atY ≠ point.B → leftResidue l k r < 0) ∧
  (k.atY ≠ point.A → 0 < rightResidue l k r) ∧
  (k.atY ≠ point.A → k.atY ≠ point.B → leftResidue l k r + rightResidue l k r = 0)

private theorem endpoint0 :
    leftResidue [] c₀ [c₁,c₂,c₃,c₄] = -99825/215306 ∧
    rightResidue [] c₀ [c₁,c₂,c₃,c₄] = -1/2 := by constructor <;> expand_rods
private theorem endpoint1 :
    leftResidue [c₀] c₁ [c₂,c₃,c₄] = 1/2 ∧
    rightResidue [c₀] c₁ [c₂,c₃,c₄] = 99825/215306 := by constructor <;> expand_rods
private theorem endpoint2 :
    leftResidue [c₀,c₁] c₂ [c₃,c₄] = -121/637 ∧
    rightResidue [c₀,c₁] c₂ [c₃,c₄] = 121/637 := by constructor <;> expand_rods
private theorem endpoint3 :
    leftResidue [c₀,c₁,c₂] c₃ [c₄] = -1331/8281 ∧
    rightResidue [c₀,c₁,c₂] c₃ [c₄] = 1331/8281 := by constructor <;> expand_rods
private theorem endpoint4 :
    leftResidue [c₀,c₁,c₂,c₃] c₄ [] = -11/26 ∧
    rightResidue [c₀,c₁,c₂,c₃] c₄ [] = 11/26 := by constructor <;> expand_rods

private theorem limits : point.A = 0 ∧ point.B = 1 := by
  norm_num [point,Data.A,Data.B,Data.h,Data.charges,SameSide.Data.h,Chain.lastY]

private theorem readings (l : List K) (k : K) (r : List K)
    (h : point.corners = l ++ k :: r) : Readings l k r := by
  rw [nodes] at h
  cases l with
  | nil =>
    obtain ⟨rfl,rfl⟩ := List.cons.inj h
    unfold Readings
    rw [endpoint0.1,endpoint0.2]
    norm_num [c₀,limits.1,limits.2]
  | cons x l =>
    obtain ⟨rfl,cut1⟩ := List.cons.inj h
    cases l with
    | nil =>
      obtain ⟨rfl,rfl⟩ := List.cons.inj cut1
      unfold Readings
      rw [endpoint1.1,endpoint1.2]
      norm_num [c₁,limits.1,limits.2]
    | cons x l =>
      obtain ⟨rfl,cut2⟩ := List.cons.inj cut1
      cases l with
      | nil =>
        obtain ⟨rfl,rfl⟩ := List.cons.inj cut2
        unfold Readings
        rw [endpoint2.1,endpoint2.2]
        norm_num
      | cons x l =>
        obtain ⟨rfl,cut3⟩ := List.cons.inj cut2
        cases l with
        | nil =>
          obtain ⟨rfl,rfl⟩ := List.cons.inj cut3
          unfold Readings
          rw [endpoint3.1,endpoint3.2]
          norm_num
        | cons x l =>
          obtain ⟨rfl,cut4⟩ := List.cons.inj cut3
          cases l with
          | nil =>
            obtain ⟨rfl,rfl⟩ := List.cons.inj cut4
            unfold Readings
            rw [endpoint4.1,endpoint4.2]
            norm_num
          | cons x l =>
            obtain ⟨_,bad⟩ := List.cons.inj cut4
            cases l <;> simp at bad

/-- The signed, balanced raw predicates allow three finite axes with index zero. -/
theorem counterexample : Signed point ∧ point.Balanced ∧ point.index = 0 ∧
    point.axes.length = 3 := by
  have low : point.horizonLower = c₀ := rfl
  have high : point.horizonUpper = c₁ := by
    unfold Data.horizonUpper c₁
    rw [limits.2]
    rfl
  have afterH : point.afterH = [c₁,c₂,c₃,c₄] := by
    unfold Data.afterH
    rw [limits.2]
    norm_num [junctions,point,a,b,c,axis,c₁,c₂,c₃,c₄]
  have hm : 0 < point.Hminus := by
    change 0 < -2 * rightResidue [] point.horizonLower point.afterH
    rw [low,afterH,endpoint0.2]; norm_num
  have hp : 0 < point.Hplus := by
    change 0 < 2 * leftResidue [point.horizonLower] point.horizonUpper point.afterH.tail
    rw [low,high,afterH]; norm_num [endpoint1.1]
  refine ⟨⟨by norm_num [Data.h,Data.charges,SameSide.Data.h,point],axes_normal,symm,hp,hm,
    fun l k r h => (readings l k r h).1, fun l k r h => (readings l k r h).2.1⟩,
    fun l k r h => (readings l k r h).2.2, ?_, rfl⟩
  norm_num [Data.index,General.wedge,direction,Data.leftNeighbor,Data.rightNeighbor,Data.L,
    leftRod,point,a,axis,leftFrame,Chain.lastRod]

#print axioms counterexample
end
end VacuumBlackHoles.GeneralTransfer.RealFrameWitness
