import Mathlib.LinearAlgebra.Matrix.IsDiag
import VacuumBlackHoles.RingReversalLattice
import VacuumBlackHoles.RingFiveRodClassification

/-! The six-rod split datum of the exact balanced-corner controls. One ordinary corner on the two-axis side balances, while the outer gaps on both sides are nonzero. -/
namespace VacuumBlackHoles.GeneralTransfer.SixRodSplitWitness
noncomputable section
open SameSide Matrix PublishedGeometry
open scoped Matrix

private def leftFrame : Frame ℝ := ⟨1,1⟩
private def rightFrame : Frame ℝ := ⟨!![1,0,0;0,0,1;0,1,0],!![1,0,0;0,0,1;0,1,0]⟩
private def axis (frame : Frame ℝ) (length : ℝ) : R := ⟨frame,length,(0,0),(0,0)⟩
private def a := axis rightFrame (2/3)
private def b := axis rightFrame (1/3)
private def c := axis leftFrame 1
def point : GeneralTransfer.Data := ⟨0,0,0,0,[a],[b,c]⟩

set_option maxRecDepth 20000
set_option maxHeartbeats 5000000

private theorem normals (f : Frame ℝ) (v : ℝ) (pos : 0<v) (standard : f=leftFrame ∨ f=rightFrame) :
    Chain.NormalAxis (axis f v) := by
  rcases standard with rfl | rfl <;> refine ⟨?_,rfl,rfl,pos⟩ <;> constructor
  all_goals first
    | (ext i j; fin_cases i <;> fin_cases j <;>
       norm_num [axis,leftFrame,rightFrame,Matrix.mul_apply,Fin.sum_univ_three])
    | norm_num [axis,leftFrame,rightFrame,upperTimeZero,lowerTimeZero,spatialDet]

private theorem axes_normal (r : R) (hr : r ∈ point.axes) : Chain.NormalAxis r := by
  simp [Data.axes,point] at hr
  rcases hr with rfl|rfl|rfl <;>
    apply normals _ _ (by norm_num) <;> first | exact Or.inl rfl | exact Or.inr rfl

private def cut0 : K := ⟨0,point.L,a⟩
private def cut1 : K := ⟨2/3,a,point.H⟩
private def cut2 : K := ⟨5/3,point.H,b⟩
private def cut3 : K := ⟨2,b,c⟩
private def cut4 : K := ⟨3,c,point.right⟩

private theorem nodes : point.corners=[cut0,cut1,cut2,cut3,cut4] := by
  norm_num [Data.corners,junctions,Data.finite,point,a,b,c,axis,cut0,cut1,cut2,cut3,cut4,
    Data.H,Data.charges,SameSide.Data.horizon,SameSide.Data.h]

local macro "expand_rods" : tactic => `(tactic|
  norm_num [point,a,b,c,axis,leftFrame,rightFrame,cut0,cut1,cut2,cut3,cut4,
    Data.H,Data.h,Data.charges,Data.L,Data.right,Data.totalJump,Data.finite,
    forwardJump,Chain.jump,Chain.jumpCore,SameSide.Data.h,SameSide.Data.horizon,leftRod,
    leftResidue,rightResidue,poleFactors,forwardProduct,backwardProduct,numerator,
    Corner.forward,Corner.backward,Frame.block,Frame.adj,adjCore,core,infinityForm,
    Matrix.mul_apply,Matrix.transpose_apply,Matrix.vecMul_apply_eq_sum,Fin.sum_univ_three] <;> ring)

private theorem diag_mul {F G : M} (f : F.IsDiag) (g : G.IsDiag) : (F*G).IsDiag := by
  rw [← f.diagonal_diag, ← g.diagonal_diag, diagonal_mul_diagonal]
  exact isDiag_diagonal _

private theorem diag_product (l : List M) (h : ∀ F ∈ l, F.IsDiag) : l.prod.IsDiag := by
  induction l with
  | nil => exact isDiag_one
  | cons x xs ih =>
    exact diag_mul (h x (.head _)) (ih (fun x hx => h x (.tail _ hx)))

private theorem symmetric (y : ℝ) : (point.spectral y).IsSymm := by
  apply Matrix.IsDiag.isSymm
  apply diag_mul
  · intro i j hij
    fin_cases i <;> fin_cases j <;> first | contradiction | rfl
  · apply diag_product
    intro F hF
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hF
    rw [nodes] at hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl <;> intro i j ne <;>
      fin_cases i <;> fin_cases j <;> first | contradiction | expand_rods

private theorem atCut0 : leftResidue [] cut0 [cut1,cut2,cut3,cut4] = -1/3 ∧
    rightResidue [] cut0 [cut1,cut2,cut3,cut4] = 15/8 := by constructor <;> expand_rods
private theorem atCut1 : leftResidue [cut0] cut1 [cut2,cut3,cut4] = -21/16 ∧
    rightResidue [cut0] cut1 [cut2,cut3,cut4] = -1/2 := by constructor <;> expand_rods
private theorem atCut2 : leftResidue [cut0,cut1] cut2 [cut3,cut4] = 1/2 ∧
    rightResidue [cut0,cut1] cut2 [cut3,cut4] = 6/5 := by constructor <;> expand_rods
private theorem atCut3 : leftResidue [cut0,cut1,cut2] cut3 [cut4] = -1 ∧
    rightResidue [cut0,cut1,cut2] cut3 [cut4] = 1 := by constructor <;> expand_rods
private theorem atCut4 : leftResidue [cut0,cut1,cut2,cut3] cut4 [] = -3/2 ∧
    rightResidue [cut0,cut1,cut2,cut3] cut4 [] = 7/24 := by constructor <;> expand_rods

private theorem ends : point.A=2/3 ∧ point.B=5/3 := by
  norm_num [point,Data.A,Data.B,Data.h,Data.charges,SameSide.Data.h,Chain.lastY,a,axis]

private def readings (l : List K) (c : K) (r : List K) : Prop :=
  (c.atY ≠ point.B → leftResidue l c r<0) ∧ (c.atY ≠ point.A → 0<rightResidue l c r)

private def allCuts (l : List K) : List K → Prop
  | [] => True
  | c::r => readings l c r ∧ allCuts (l++[c]) r

private theorem at_cut (pre l : List K) (c : K) (r : List K) :
    allCuts pre (l++c::r) → readings (pre++l) c r := by
  induction l generalizing pre with
  | nil =>
    intro h
    simpa only [List.append_nil] using h.1
  | cons k l ih =>
    intro h
    simpa using ih (pre++[k]) h.2

private theorem all_readings : allCuts [] point.corners := by
  rw [nodes]
  simp only [allCuts,List.cons_append,List.nil_append,readings,
    atCut0.1,atCut0.2,atCut1.1,atCut1.2,atCut2.1,atCut2.2,atCut3.1,atCut3.2,atCut4.1,atCut4.2,ends.1,ends.2]
  norm_num [cut0,cut1,cut2,cut3,cut4]

private theorem signed : Signed point := by
  have fp : point.firstPart=[cut0] := by
    norm_num [Data.firstPart,point,junctions,a,axis,cut0]
  have low : point.horizonLower=cut1 := by unfold Data.horizonLower;rw [ends.1];rfl
  have high : point.horizonUpper=cut2 := by unfold Data.horizonUpper;rw [ends.2];rfl
  have afterH : point.afterH=[cut2,cut3,cut4] := by
    unfold Data.afterH
    rw [ends.2]
    norm_num [point,junctions,cut2,cut3,cut4,b,c,axis]
  have hp : 0<point.Hplus := by
    rw [Data.Hplus,fp,low,high,Data.lastPart,afterH]
    norm_num [atCut2.1]
  have hm : 0<point.Hminus := by
    rw [Data.Hminus,fp,low,afterH,atCut1.2]
    norm_num
  have read (l : List K) (c : K) (r : List K) (eq : point.corners=l++c::r) : readings l c r := by
    simpa using at_cut [] l c r (eq ▸ all_readings)
  exact ⟨by norm_num [Data.h,Data.charges,point,SameSide.Data.h],axes_normal,symmetric,hp,hm,
    fun l c r eq => (read _ _ _ eq).1, fun l c r eq => (read _ _ _ eq).2⟩

private theorem lattice : AdmissibleLattice point := by
  let l : PrimitiveAxis := ⟨0,1,by decide⟩
  let r : PrimitiveAxis := ⟨1,0,by decide⟩
  refine ⟨[r],[r,l],?_,?_,by decide,by decide⟩ <;>
    simp [point,a,b,c,l,r,axis,leftFrame,rightFrame,direction,PrimitiveAxis.vector]

/-- The datum realizes the signed, primitive, index-zero split with three
finite axes. At the interior right corner both positive doubled residues
are exactly two. The exterior left corner has unequal measured residues. -/
theorem control : Signed point ∧ AdmissibleLattice point ∧ point.index=0 ∧
    point.leftAxes.length=1 ∧ point.rightAxes.length=2 ∧
    (∃ l c r, point.corners=l++c::r ∧ c.atY=2 ∧ leftResidue l c r= -1 ∧ rightResidue l c r=1) ∧
    ¬point.Balanced := by
  refine ⟨signed,lattice,?_,rfl,rfl,⟨[cut0,cut1,cut2],cut3,[cut4],nodes,rfl,atCut3⟩,?_⟩
  · norm_num [Data.index,General.wedge,direction,Data.leftNeighbor,Data.rightNeighbor,point,Chain.lastRod,
      a,b,axis,rightFrame]
  · intro full
    have gap := full [] cut0 [cut1,cut2,cut3,cut4] nodes (by norm_num [cut0,ends.1]) (by norm_num [cut0,ends.2])
    rw [atCut0.1,atCut0.2] at gap
    norm_num at gap

#print axioms control
end
end VacuumBlackHoles.GeneralTransfer.SixRodSplitWitness
