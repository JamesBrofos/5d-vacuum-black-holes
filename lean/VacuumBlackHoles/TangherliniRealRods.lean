import VacuumBlackHoles.RealTransportInputs
import VacuumBlackHoles.PublishedExampleWitnesses
import VacuumBlackHoles.TangherliniRealAdapt
import VacuumBlackHoles.TangherliniRealProfiles

/-! Calibrate both normalized bulk frames against the two actual corner factors
and construct the four incident endpoint records on the measured sphere orbit. -/
namespace VacuumBlackHoles.PublishedExamples.Tangherlini.RealBulk
noncomputable section
open Matrix SameSide GeneralTransfer RealBZConservation RealRodPairing Filter
open PublishedGeometry PublishedGeometry.RealTransport GeneralGram.Indexed
open scoped Matrix Topology Matrix.Norms.Operator NNReal

private def left : R := leftRod (0,0)
private def middle : R := ⟨⟨!![0,0,1;1,0,0;0,1,0],!![0,1,0;0,0,1;1,0,0]⟩,1,(0,0),(0,0)⟩
private def right : R :=
  let swap : M := !![1,0,0;0,0,1;0,1,0]
  ⟨⟨swap,swap⟩,0,(0,0),(0,0)⟩
private def c₀ : K := ⟨0,left,middle⟩
private def c₁ : K := ⟨1,middle,right⟩

private theorem rod_labels : datum.L=left ∧ datum.H=middle ∧ datum.right=right := by
  norm_num [left,middle,right,datum,Witness.spherical,GeneralTransfer.Data.right,GeneralTransfer.Data.L,
    GeneralTransfer.Data.totalJump,GeneralTransfer.Data.finite,GeneralTransfer.Data.H,forwardJump,Chain.jump,Chain.jumpCore,
    GeneralTransfer.Data.charges,SameSide.Data.horizon,SameSide.Data.h,Matrix.mul_apply,Fin.sum_univ_three]

private theorem nodes : datum.corners=[c₀,c₁] := by
  change [(⟨0,datum.L,datum.H⟩ : K),⟨0+datum.h,datum.H,datum.right⟩]=_
  rw [rod_labels.1,rod_labels.2.1,rod_labels.2.2]
  norm_num [c₀,c₁,datum,GeneralTransfer.Data.h,GeneralTransfer.Data.charges,SameSide.Data.h,Witness.spherical]

private theorem splits (l : List K) (c : K) (r : List K) (cut : datum.corners=l++c::r) :
    (l=[] ∧ c=c₀ ∧ r=[c₁]) ∨ (l=[c₀] ∧ c=c₁ ∧ r=[]) := by
  rw [nodes] at cut
  cases l with
  | nil => simp_all
  | cons a l =>
    cases l with
    | nil => simp_all
    | cons b r => simp at cut

abbrev potential (_ : ℕ) (_ : ℝ) : Column := 0
private abbrev block := boundaryBlocks sphereOrbit.chart gram datum
private def blockDiag (a b : ℝ) : Block := !![a,0;0,b]

private theorem physical_block (i : ℕ) (a : R) (hi : rodAt datum i=a) (y : ℝ) :
    block i y = fun μ ν => (a.inv*gram (0,y)*a.invᵀ) μ.castSucc ν.castSucc := by
  simp [block,boundaryBlocks,hi]
  rfl

private theorem boundary_gram (y x z : ℝ)
    (hx : (|y-1|+1-y)/2=x) (hz : (|y|+y)/2=z) :
    gram (0,y) = diagonal ((x+z)⁻¹-1) x z := by
  simp only [gram,NNReal.coe_zero,zero_pow (by decide : 2≠0),zero_add,Real.sqrt_sq_eq_abs,hx,hz]
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

set_option maxRecDepth 8000
set_option maxHeartbeats 1000000

local macro "entries" : tactic => `(tactic|
  (ext i j; fin_cases i <;> fin_cases j <;> norm_num
    [diagonal,diagVec,blockDiag,gramLimit,sheet,weights,leftOrder,midOrder,rightOrder,
     RealRodPairing.scale,left,middle,right,leftRod,Matrix.mul_apply,Matrix.transpose_apply,
     Matrix.det_fin_two,Matrix.vecMul_apply_eq_sum,Fin.sum_univ_three]))

private theorem left_block {y : ℝ} (hy : y<0) : block 0 y=blockDiag (y/(1-y)) (1-y) := by
  rw [physical_block 0 left rod_labels.1, boundary_gram y (1-y) 0
    (by rw [abs_of_neg (by linarith : y-1<0)]; ring) (by rw [abs_of_neg hy]; ring)]
  entries
  field_simp [show 1-y≠0 by linarith]
  ring

private theorem middle_block {y : ℝ} (h0 : 0<y) (h1 : y<1) : block 1 y=blockDiag (1-y) y := by
  rw [physical_block 1 middle rod_labels.2.1,boundary_gram y (1-y) y
    (by rw [abs_of_neg (by linarith : y-1<0)]; ring) (by rw [abs_of_pos h0]; ring)]
  entries

private theorem right_block {y : ℝ} (hy : 1<y) : block 2 y=blockDiag ((1-y)/y) y := by
  rw [physical_block 2 right rod_labels.2.2,boundary_gram y 0 y
    (by rw [abs_of_pos (by linarith : 0<y-1)]; ring) (by rw [abs_of_pos (by linarith : 0<y)]; ring)]
  entries
  field_simp [show y≠0 by linarith]

/-- Single-corner factors are evaluated separately on the two sheets. -/
private theorem corner_factors (y : ℝ) (h0 : y≠0) (h1 : y-1≠0) :
    forward [c₀] y = diagonal (-y) 1 (-1/y) ∧
    backward [c₀] y = diagonal (-1/y) 1 (-y) ∧
    forward [c₁] y = diagonal (1/(1-y)) (1-y) 1 ∧
    backward [c₁] y = diagonal (1-y) (1/(1-y)) 1 := by
  have h1r : 1-y≠0 := sub_ne_zero.mpr (sub_ne_zero.mp h1).symm
  refine ⟨?_,?_,?_,?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [GeneralTransfer.forward,GeneralTransfer.backward,diagonal,c₀,c₁,left,middle,right,
      leftRod,poleFactors,forwardProduct,backwardProduct,Corner.forward,Corner.backward,
      Frame.block,Frame.adj,core,adjCore,Matrix.mul_apply,Matrix.transpose_apply,
      Fin.sum_univ_three] <;> field_simp <;> ring

private theorem gram_scaling (E D S G : M) (e : S*E=E*D) (d : Dᵀ=D) (s : Sᵀ=S) :
    S*conjugate E G*S = conjugate E (D*G*D) := by
  have tr : Eᵀ*S=D*Eᵀ := by simpa only [Matrix.transpose_mul,d,s] using congrArg Matrix.transpose e
  unfold conjugate
  calc
    _ = (S*E)*G*(Eᵀ*S) := by noncomm_ring
    _ = _ := by rw [e,tr]; noncomm_ring

private theorem transport_of_leading (i : ℕ) (a : R) (rod : rodAt datum i=a) (y : ℝ)
    (l r : List K) (k : Orders) (G L N : Fin 3 → ℝ) (h : Leading y k G L N)
    (orth : a.inv*a.invᵀ=1) (commute : ∀ s : ℝ, scale s⁻¹*a.inv=a.inv*weights k s)
    (metric : conjugate a.inv (diagVec G)=gramLimit (block i y))
    (pos : a.inv * diagVec L=sheet 1 0*(a.inv*backward l y))
    (neg : a.inv * diagVec N=sheet (-1) 0*(a.inv*forward r y)) :
    PointTransport sphereOrbit doubledRadius datum potential i l r y := by
  have ho : (rodAt datum i).inv*(rodAt datum i).invᵀ=1 := by rwa [rod]
  refine ⟨_,_,_,_,rod_equations i y ho,rod_infinity i y ho,?_,?_,?_⟩
  · rw [← metric]
    apply ((tendsto_const_nhds.mul h.limits.1).mul tendsto_const_nhds).congr'
    filter_upwards [self_mem_nhdsWithin (s := Set.Ioi (0:ℝ))] with s hs
    change conjugate a.inv _ = scaledGram s (rodGram i y s s)
    rw [rodGram_eq i y hs hs]
    change conjugate a.inv _ = scale s⁻¹ * conjugate (rodAt datum i).inv _ * scale s⁻¹
    rw [rod,gram_scaling _ _ _ _ (commute s) (Matrix.diagonal_transpose _) (Matrix.diagonal_transpose _)]
  · simp only [potential,rod,← pos]
    apply (tendsto_const_nhds.mul h.limits.2.1).congr'
    filter_upwards with s
    change a.inv*(weights k s*_) = scale s⁻¹*(a.inv*_)
    rw [← Matrix.mul_assoc,← commute,Matrix.mul_assoc]
  · simp only [potential,rod,← neg]
    apply (tendsto_const_nhds.mul h.limits.2.2).congr'
    filter_upwards with s
    change a.inv*(weights k s*_) = scale s⁻¹*(a.inv*_)
    rw [← Matrix.mul_assoc,← commute,Matrix.mul_assoc]

private theorem left_transport {y : ℝ} (hy : y<0) :
    PointTransport sphereOrbit doubledRadius datum potential 0 [] [c₀,c₁] y := by
  have h1 : y-1≠0 := by linarith
  have cf := corner_factors y hy.ne h1
  apply transport_of_leading 0 left rod_labels.1 y [] [c₀,c₁] _ _ _ _ (left_leading hy)
  · entries
  · intro s
    entries
  · rw [left_block hy]
    unfold conjugate
    entries
    field_simp [hy.ne,show 1-y≠0 by linarith]
  · simp only [backward,poleFactors,backwardProduct,List.map_nil,List.prod_nil,inv_one,one_smul]
    entries
  · rw [show [c₀,c₁]=[c₀]++[c₁] from rfl,forward_join,cf.1,cf.2.2.1,diagonal_mul]
    entries <;> field_simp [hy.ne,show 1-y≠0 by linarith]

private theorem middle_transport {y : ℝ} (h0 : 0<y) (h1 : y<1) :
    PointTransport sphereOrbit doubledRadius datum potential 1 [c₀] [c₁] y := by
  have hn : y-1≠0 := by linarith
  have hp : 1-y≠0 := by linarith
  have cf := corner_factors y h0.ne' hn
  apply transport_of_leading 1 middle rod_labels.2.1 y [c₀] [c₁] _ _ _ _ (middle_leading h0 h1)
  · entries
  · intro s
    entries
  · rw [middle_block h0 h1]
    unfold conjugate
    entries
    field_simp [h0.ne',hp]
  · rw [cf.2.1]
    entries
  · rw [cf.2.2.1]
    entries
    field_simp [hn,hp]
    ring

private theorem right_transport {y : ℝ} (hy : 1<y) :
    PointTransport sphereOrbit doubledRadius datum potential 2 [c₀,c₁] [] y := by
  have h0 : y≠0 := by linarith
  have h1 : y-1≠0 := by linarith
  have cf := corner_factors y h0 h1
  apply transport_of_leading 2 right rod_labels.2.2 y [c₀,c₁] [] _ _ _ _ (right_leading hy)
  · entries
  · intro s
    entries
  · rw [right_block hy]
    unfold conjugate
    entries
    field_simp [h0,h1,show 1-y≠0 by linarith]
    ring
  · rw [show [c₀,c₁]=[c₀]++[c₁] from rfl,backward_join,cf.2.2.2,cf.2.1,diagonal_mul]
    entries
    all_goals field_simp
  · simp only [forward,poleFactors,forwardProduct,List.map_nil,List.prod_nil,inv_one,one_smul]
    entries

/-- The identical physical section, orbit chart and Gram of the published sphere
example now have two independent bulk frames and all four actual cut records. -/
def inputs : Inputs sphereOrbit doubledRadius where
  data := datum
  potential := potential
  leftVectors := sphereMatrixForm.leftVectors
  rightVectors := sphereMatrixForm.rightVectors
  leftLengths := sphereMatrixForm.leftLengths
  rightLengths := sphereMatrixForm.rightLengths
  horizonLength := sphereMatrixForm.horizonLength
  normalAxes := sphereMatrixForm.normalAxes
  ends l c r cut := by
    have ⟨a,b⟩ := sphereMatrixForm.openRod l c r cut
    refine ⟨⟨a.zero,a.continuous,a.axis,a.horizon,?_⟩,⟨b.zero,b.continuous,b.axis,b.horizon,?_⟩⟩
    · intro y hy
      rcases splits l c r cut with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
      · exact left_transport hy.1
      · exact middle_transport (hy.2 c₀ (by simp)) hy.1
    · intro y hy
      rcases splits l c r cut with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
      · exact middle_transport hy.1 (hy.2 c₁ (by simp))
      · exact right_transport hy.1

/-- The complete real-transport geometric input on the measured spherical section. -/
def geometricInputs : PublishedGeometry.RealTransportInputs sphereProject Tangherlini.gram :=
  ⟨sphereOrbit,doubledRadius,inputs,Tangherlini.corners,PublishedExamples.tangherliniInputs.horizonTopology⟩

#print axioms geometricInputs
#print axioms inputs
#print axioms left_transport
#print axioms middle_transport
#print axioms right_transport

end
end VacuumBlackHoles.PublishedExamples.Tangherlini.RealBulk
