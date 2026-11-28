import Mathlib.LinearAlgebra.Matrix.IsDiag
import VacuumBlackHoles.RingReversalLattice
import VacuumBlackHoles.RingFiveRodClassification

/-! The static primitive four-plus-one datum used in the reviewed spatial period computation. -/
namespace VacuumBlackHoles.GeneralTransfer.LongSplitRingWitness
noncomputable section
open SameSide Matrix PublishedGeometry
open scoped Matrix

private def leftFrame : Frame ℝ := ⟨1,1⟩
private def rightFrame : Frame ℝ := ⟨!![1,0,0;0,0,1;0,1,0],!![1,0,0;0,0,1;0,1,0]⟩
private def axis (frame : Frame ℝ) (length : ℝ) : R := ⟨frame,length,(0,0),(0,0)⟩
private def a := axis rightFrame (1/6)
private def b := axis leftFrame (2/7)
private def c := axis rightFrame (3/8)
private def d := axis leftFrame (4/9)
private def e := axis leftFrame (5/11)
def point : GeneralTransfer.Data := ⟨0,0,0,0,[a,b,c,d],[e]⟩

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
  rcases hr with rfl|rfl|rfl|rfl|rfl <;>
    apply normals _ _ (by norm_num) <;> first | exact Or.inl rfl | exact Or.inr rfl

private def cut0 : K := ⟨0,point.L,a⟩
private def cut1 : K := ⟨1/6,a,b⟩
private def cut2 : K := ⟨19/42,b,c⟩
private def cut3 : K := ⟨139/168,c,d⟩
private def cut4 : K := ⟨641/504,d,point.H⟩
private def cut5 : K := ⟨1145/504,point.H,e⟩
private def cut6 : K := ⟨15115/5544,e,point.right⟩

private theorem nodes : point.corners=[cut0,cut1,cut2,cut3,cut4,cut5,cut6] := by
  norm_num [Data.corners,junctions,Data.finite,point,a,b,c,d,e,axis,cut0,cut1,cut2,cut3,cut4,cut5,cut6,
    Data.H,Data.charges,SameSide.Data.horizon,SameSide.Data.h]

local macro "expand_rods" : tactic => `(tactic|
  norm_num [point,a,b,c,d,e,axis,leftFrame,rightFrame,cut0,cut1,cut2,cut3,cut4,cut5,cut6,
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
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> intro i j ne <;>
      fin_cases i <;> fin_cases j <;> first | contradiction | expand_rods

private theorem atCut0 : leftResidue [] cut0 [cut1,cut2,cut3,cut4,cut5,cut6] = -7352961/73634234 ∧
    rightResidue [] cut0 [cut1,cut2,cut3,cut4,cut5,cut6] = 287185/64218 := by constructor <;> expand_rods
private theorem atCut1 : leftResidue [cut0] cut1 [cut2,cut3,cut4,cut5,cut6] = -28382/8547 ∧
    rightResidue [cut0] cut1 [cut2,cut3,cut4,cut5,cut6] = 9068367/63235096 := by constructor <;> expand_rods
private theorem atCut2 : leftResidue [cut0,cut1] cut2 [cut3,cut4,cut5,cut6] = -246411/850072 ∧
    rightResidue [cut0,cut1] cut2 [cut3,cut4,cut5,cut6] = 3602/1881 := by constructor <;> expand_rods
private theorem atCut3 : leftResidue [cut0,cut1,cut2] cut3 [cut4,cut5,cut6] = -27824/13761 ∧
    rightResidue [cut0,cut1,cut2] cut3 [cut4,cut5,cut6] = 178893/445184 := by constructor <;> expand_rods
private theorem atCut4 : leftResidue [cut0,cut1,cut2,cut3] cut4 [cut5,cut6] = -416009/570368 ∧
    rightResidue [cut0,cut1,cut2,cut3] cut4 [cut5,cut6] = -1/2 := by constructor <;> expand_rods
private theorem atCut5 : leftResidue [cut0,cut1,cut2,cut3,cut4] cut5 [cut6] = 1/2 ∧
    rightResidue [cut0,cut1,cut2,cut3,cut4] cut5 [cut6] = 329989/220688 := by constructor <;> expand_rods
private theorem atCut6 : leftResidue [cut0,cut1,cut2,cut3,cut4,cut5] cut6 [] = -5444423/2667908 ∧
    rightResidue [cut0,cut1,cut2,cut3,cut4,cut5] cut6 [] = 10671632/27222115 := by constructor <;> expand_rods

private theorem ends : point.A=641/504 ∧ point.B=1145/504 := by
  norm_num [point,Data.A,Data.B,Data.h,Data.charges,SameSide.Data.h,Chain.lastY,a,b,c,d,axis]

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
    atCut0.1,atCut0.2,atCut1.1,atCut1.2,atCut2.1,atCut2.2,atCut3.1,atCut3.2,atCut4.1,atCut4.2,atCut5.1,atCut5.2,atCut6.1,atCut6.2,ends.1,ends.2]
  norm_num [cut0,cut1,cut2,cut3,cut4,cut5,cut6]

private theorem signed : Signed point := by
  have fp : point.firstPart=[cut0,cut1,cut2,cut3] := by
    norm_num [Data.firstPart,point,junctions,a,b,c,d,axis,cut0,cut1,cut2,cut3,cut4,cut5,cut6]
  have low : point.horizonLower=cut4 := by
    unfold Data.horizonLower
    rw [ends.1]
    rfl
  have high : point.horizonUpper=cut5 := by
    unfold Data.horizonUpper
    rw [ends.2]
    rfl
  have afterH : point.afterH=[cut5,cut6] := by
    unfold Data.afterH
    rw [ends.2]
    norm_num [point,junctions,cut5,cut6,e,axis]
  have hp : 0<point.Hplus := by
    rw [Data.Hplus, fp, low, high, Data.lastPart, afterH]
    norm_num [atCut5.1]
  have hm : 0<point.Hminus := by
    rw [Data.Hminus, fp, low, afterH, atCut4.2]
    norm_num
  have read (l : List K) (c : K) (r : List K) (eq : point.corners=l++c::r) : readings l c r := by
    simpa using at_cut [] l c r (eq ▸ all_readings)
  exact ⟨by norm_num [Data.h,Data.charges,point,SameSide.Data.h],axes_normal,symmetric,hp,hm,
    fun l c r eq => (read _ _ _ eq).1, fun l c r eq => (read _ _ _ eq).2⟩

private theorem lattice : AdmissibleLattice point := by
  let l : PrimitiveAxis := ⟨0,1,by decide⟩
  let r : PrimitiveAxis := ⟨1,0,by decide⟩
  refine ⟨[r,l,r,l],[l],?_,?_,by decide,by decide⟩ <;>
    simp [point,a,b,c,d,e,l,r,axis,leftFrame,rightFrame,direction,PrimitiveAxis.vector]

/-- A primitive signed split with two ordinary nodes strictly between the first finite
axis and the horizon. Its first finite generator is the opposite exterior. -/
theorem control : Signed point ∧ AdmissibleLattice point ∧ point.index=0 ∧
    point.leftAxes.map direction = [![1,0],![0,1],![1,0],![0,1]] ∧
    point.rightAxes.map direction = [![0,1]] ∧ ¬ point.Balanced := by
  refine ⟨signed,lattice,?_,?_,?_,?_⟩
  · norm_num [Data.index,General.wedge,direction,Data.leftNeighbor,Data.rightNeighbor,
      point,Chain.lastRod,d,e,axis,leftFrame]
  · simp [point,a,b,c,d,axis,leftFrame,rightFrame,direction]
  · simp [point,e,axis,leftFrame,direction]
  · intro balance
    have bad := balance [] cut0 [cut1,cut2,cut3,cut4,cut5,cut6] nodes (by norm_num [cut0,ends.1]) (by norm_num [cut0,ends.2])
    rw [atCut0.1,atCut0.2] at bad
    norm_num at bad

#print axioms control
end
end VacuumBlackHoles.GeneralTransfer.LongSplitRingWitness
