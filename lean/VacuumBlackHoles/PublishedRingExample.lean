import VacuumBlackHoles.PublishedGeometricInputs
import VacuumBlackHoles.GeneralRodWitness
import VacuumBlackHoles.PublishedExampleSections

/-! The shared Killing Gram on the four rods of the balanced singly spinning
ring. The chosen extension to the half-plane records its boundary trace. -/

namespace VacuumBlackHoles.PublishedRingExample
noncomputable section
open PublishedGeometry GeneralTransfer GeneralTransfer.Witness SameSide Matrix Filter
open scoped Matrix Topology NNReal
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

private abbrev B : ℝ := 3/7
private abbrev Z : ℝ := 12/7

private def tuple (a b d e : ℝ) : M := !![a,b,0; b,d,0; 0,0,e]
private def branch (i : Fin 4) (y : ℝ) : M :=
  let p := 7*y-3
  let t := 7*y-12
  let u := 7*y+4
  let v := 7*y+9
  let w := 7*y^2-19*y+16
  ![tuple (-u/p) (8/p) (-w/p) 0,
    tuple (-t/v) (2*t/v) (-4*t/v) (y*p/t),
    tuple (-(4*y-3)/(4*y)) (t/(14*y)) (-t*u/(49*y)) 0,
    tuple (-p/u) 0 0 (y*t/p)] i

def gram (q : HalfPlane) : M :=
  let y := q.2
  if y ≤ 0 then branch 0 y else if y ≤ B then branch 1 y else
    if y ≤ Z then branch 2 y else branch 3 y

private def closed (i : Fin 4) (y : ℝ) : Prop :=
  ![y ≤ 0, 0 ≤ y ∧ y ≤ B, B ≤ y ∧ y ≤ Z, Z ≤ y] i
private def interior (i : Fin 4) (y : ℝ) : Prop :=
  ![y < 0, 0 < y ∧ y < B, B < y ∧ y < Z, Z < y] i

private theorem gram_closed (i : Fin 4) (y : ℝ) (h : closed i y) : gram (0,y) = branch i y := by
  have gA : branch 0 0 = branch 1 0 := by norm_num [branch,tuple]
  have gB : branch 1 B = branch 2 B := by norm_num [branch,tuple,B]
  have gZ : branch 2 Z = branch 3 Z := by norm_num [branch,tuple,Z]
  change (if y ≤ 0 then branch 0 y else if y ≤ B then branch 1 y else
    if y ≤ Z then branch 2 y else branch 3 y) = _
  fin_cases i <;> simp [closed] at h ⊢ <;> split_ifs <;>
    first | rfl | dsimp [B,Z] at *; grind

private theorem closed_of_interior (i : Fin 4) (y : ℝ) (h : interior i y) : closed i y := by
  fin_cases i <;> simp [closed,interior] at * <;> grind

def rods : RodDiagram := ⟨[], [⟨leftExterior,9/7,by norm_num⟩], B, by norm_num [B]⟩

theorem rod_index : rods.index = 0 := by decide

private def cA : K := ⟨0,ringData.L,ringData.H⟩
private def cB : K := ⟨B,ringData.H,ringAxis⟩
private def cZ : K := ⟨Z,ringAxis,ringData.right⟩
private def cs : List K := [cA,cB,cZ]
private theorem nodes : ringData.corners = cs := by
  simp [cs,cA,cB,cZ,GeneralTransfer.Data.corners,GeneralTransfer.Data.finite,
    ringData,junctions,GeneralTransfer.Data.H,GeneralTransfer.Data.charges,SameSide.Data.horizon,
    SameSide.Data.h,ringAxis,B,Z]
  norm_num

private abbrev rod (i : Fin 4) : R := GeneralGram.Indexed.rodAt ringData i.val
private abbrev block (i : Fin 4) (y : ℝ) := boundaryBlocks (.refl HalfPlane) gram ringData i.val y
private def native (i : Fin 4) (y : ℝ) : M := mixed (cs.take i.val) (cs.drop i.val) (rod i) (rod i) y
private def detFormula (i : Fin 4) (y : ℝ) : ℝ :=
  let p := 7*y-3
  let t := 7*y-12
  ![y*t/p, -4*y*p/(7*y+9), t*p/(49*y), -y*t/(7*y+4)] i

private def blockFormula (i : Fin 4) (y : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  let g := branch i y
  ![!![g 0 0,g 0 1;g 1 0,g 1 1], !![g 1 1,0;0,g 2 2],
    !![g 0 0,g 0 1;g 1 0,g 1 1], !![g 0 0,0;0,g 2 2]] i

private theorem block_closed (i : Fin 4) (y : ℝ) (h : closed i y) :
    block i y = blockFormula i y := by
  change (fun μ ν : Fin 2 =>
    ((rod i).inv * gram (0,y) * (rod i).invᵀ) μ.castSucc ν.castSucc) = _
  rw [gram_closed i y h]
  ext μ ν
  fin_cases i <;> fin_cases μ <;> fin_cases ν <;>
    simp [blockFormula,branch,tuple,rod,GeneralGram.Indexed.rodAt,GeneralGram.Indexed.rods,
      GeneralTransfer.Data.finite,ringData,GeneralTransfer.Data.L,leftRod,GeneralTransfer.Data.H,
      GeneralTransfer.Data.charges,SameSide.Data.horizon,GeneralTransfer.Data.right,ringAxis,
      Matrix.mul_apply,Matrix.transpose_apply,Fin.sum_univ_three]

local macro "rational_identity" : tactic => `(tactic|
  (field_simp (disch := first | assumption | positivity | linarith) <;> ring))

private theorem det_closed (i : Fin 4) (y : ℝ) (h : closed i y) :
    (block i y).det = detFormula i y := by
  rw [block_closed i y h]
  fin_cases i <;> simp [closed,B,Z] at h <;>
    simp [blockFormula,branch,tuple,detFormula,Matrix.det_fin_two] <;> rational_identity

private def spectralFormula (i : Fin 4) (y : ℝ) : M :=
  let p := 7*y-3
  let t := 7*y-12
  let u := 7*y+4
  let v := 7*y+9
  let w := 7*y^2-19*y+16
  ![!![u/p,-8/p,0;-8/p,w/p,0;0,0,-p/(y*t)],
    !![w/p,0,-(7*y-19)/(2*p);0,-y*p/t,0;-(7*y-19)/(2*p),0,v/(4*y*p)],
    !![(4*y-3)/(4*y),-t/(14*y),0;-t/(14*y),t*u/(49*y),0;0,0,-49*y/(t*p)],
    !![w/(y*t),0,-8/(y*t);0,-y*t/p,0;-8/(y*t),0,u/(y*t)]] i

private theorem left_upper : ringData.L.upper = (0,0) := by
  norm_num [GeneralTransfer.Data.L,leftRod,GeneralTransfer.Data.totalJump,GeneralTransfer.Data.finite,
    ringData,forwardJump,Chain.jump,Chain.jumpCore,GeneralTransfer.Data.H,
    GeneralTransfer.Data.charges,SameSide.Data.horizon,SameSide.Data.h,ringAxis,
    Matrix.mul_apply,Fin.sum_univ_three]

private theorem right_lower : ringData.right.lower = (-(1/2),0) := by
  norm_num [GeneralTransfer.Data.right,GeneralTransfer.Data.totalJump,GeneralTransfer.Data.finite,
    ringData,forwardJump,Chain.jump,Chain.jumpCore,GeneralTransfer.Data.H,
    GeneralTransfer.Data.charges,SameSide.Data.horizon,SameSide.Data.h,ringAxis,
    Matrix.mul_apply,Fin.sum_univ_three]

local macro "step_eval" : tactic => `(tactic|
  (ext i j; fin_cases i <;> fin_cases j <;>
    simp only [cA,cB,cZ,Corner.forward,Corner.backward,left_upper,right_lower]
    <;> norm_num [Frame.adj,Frame.block,adjCore,core,
    GeneralTransfer.Data.L,leftRod,GeneralTransfer.Data.H,
    GeneralTransfer.Data.charges,SameSide.Data.horizon,ringData,ringAxis,GeneralTransfer.Data.right,
    B,Z,Matrix.mul_apply,Matrix.transpose_apply,Fin.sum_univ_three] <;> ring))

private theorem fA (y : ℝ) : cA.forward y =
    !![-y^2,-y*(y+1)/2,0;0,y,0;0,0,-1] := by step_eval
private theorem bA (y : ℝ) : cA.backward y =
    !![-1,-(y+1)/2,0;0,y,0;0,0,-y^2] := by step_eval
private theorem fB (y : ℝ) : cB.forward y =
    !![-3/7,-y/2,0;-8/7,y-1,0;0,0,-(7*y-3)^2/49] := by step_eval
private theorem bB (y : ℝ) : cB.backward y =
    !![-(y-1)*(7*y-3)/7,-y*(7*y-3)/14,0;-8*(7*y-3)/49,3*(7*y-3)/49,0;0,0,-1] := by step_eval
private theorem fZ (y : ℝ) : cZ.forward y =
    !![(7*y-12)/7,(7*y-12)/14,0;0,-(7*y-12)^2/49,0;0,0,-1] := by step_eval
private theorem bZ (y : ℝ) : cZ.backward y =
    !![(7*y-12)/7,1/2,0;0,-1,0;0,0,-(7*y-12)^2/49] := by step_eval

private theorem spectral_open (i : Fin 4) (y : ℝ) (h : interior i y) :
    native i y = spectralFormula i y := by
  unfold native
  rw [mixed_diagonal,List.take_append_drop]
  fin_cases i <;> simp [interior,B,Z] at h
  all_goals
    ext μ ν
    fin_cases μ <;> fin_cases ν <;>
      simp [cs,poleFactors,numerator,forwardProduct,backwardProduct,fA,fB,fZ,bA,bB,bZ,
        rod,GeneralGram.Indexed.rodAt,GeneralGram.Indexed.rods,GeneralTransfer.Data.finite,
        ringData,GeneralTransfer.Data.L,leftRod,GeneralTransfer.Data.H,
        GeneralTransfer.Data.charges,SameSide.Data.horizon,GeneralTransfer.Data.right,ringAxis,
        infinityForm,Matrix.mul_apply,Matrix.transpose_apply,Fin.sum_univ_three,
        spectralFormula,show cA.atY = 0 from rfl,show cB.atY = 3/7 from rfl,
        show cZ.atY = 12/7 from rfl,Matrix.vecMul_apply_eq_sum] <;> rational_identity


private theorem sameAxis (a b d : ℝ) (hb : b ≠ 0) : AxisKernel (tuple a b d 0) leftExterior := by
  intro w
  constructor
  · intro hw
    have h0 := congrFun hw 0
    simp [tuple,Matrix.mulVec, dotProduct,Fin.sum_univ_three] at h0
    have hz := h0.resolve_left hb
    exact ⟨w 1, by ext j; fin_cases j <;> simp [PrimitiveAxis.vector,leftExterior,hz]⟩
  · rintro ⟨v,rfl⟩
    ext j
    fin_cases j <;> simp [tuple,PrimitiveAxis.vector,leftExterior,Matrix.mulVec,dotProduct,Fin.sum_univ_three]

private theorem otherAxis (a e : ℝ) (he : e ≠ 0) : AxisKernel (tuple a 0 0 e) rightExterior := by
  intro w
  constructor
  · intro hw
    have h2 := congrFun hw 2
    simp [tuple,Matrix.mulVec,dotProduct,Fin.sum_univ_three] at h2
    have hz := h2.resolve_left he
    exact ⟨w 0, by ext j; fin_cases j <;> simp [PrimitiveAxis.vector,rightExterior,hz]⟩
  · rintro ⟨v,rfl⟩
    ext j
    fin_cases j <;> simp [tuple,PrimitiveAxis.vector,rightExterior,Matrix.mulVec,dotProduct,Fin.sum_univ_three]

private theorem kernels : rods.axisKernels (fun y => gram (0,y)) := by
  refine ⟨?_,trivial,⟨?_,trivial⟩,?_⟩
  · intro y h
    change AxisKernel (gram (0,y)) leftExterior
    rw [gram_closed 0 y h.le]
    apply sameAxis
    exact div_ne_zero (by norm_num) (by linarith)
  · intro y hy
    have h : interior 2 y := by
      norm_num [rods,RodDiagram.upper,RodDiagram.lower,Set.mem_Ioo,B] at hy
      exact hy
    change AxisKernel (gram (0,y)) leftExterior
    rw [gram_closed 2 y (closed_of_interior 2 y h)]
    apply sameAxis
    simp [interior,B,Z] at h
    exact div_ne_zero (by linarith) (by linarith)
  · intro y hy
    have h : interior 3 y := by
      norm_num [rods,RodDiagram.lastNode,RodDiagram.upper,RodDiagram.lower,B] at hy
      exact hy
    change AxisKernel (gram (0,y)) rightExterior
    rw [gram_closed 3 y (closed_of_interior 3 y h)]
    apply otherAxis
    simp [interior,Z] at h
    exact div_ne_zero (mul_ne_zero (by linarith) (by linarith)) (by linarith)

def orbitRods : OrbitRods PublishedExamples.ringProject gram where
  chart := Homeomorph.refl _
  rods := rods
  horizonImage := by
    simpa [rods,RodDiagram.lower,RodDiagram.upper] using PublishedExamples.ringProject_range
  kernels := kernels
  ordinaryLeft := by simp [rods,RodDiagram.leftLabels]
  ordinaryRight := by decide

private theorem components (i : Fin 4) (y : ℝ) (h : interior i y) (μ ν : Fin 2) :
    block i y μ ν = -native i y μ.castSucc ν.castSucc +
      native i y μ.castSucc 2 * native i y 2 ν.castSucc / native i y 2 2 := by
  rw [spectral_open i y h,block_closed i y (closed_of_interior i y h)]
  fin_cases i <;> fin_cases μ <;> fin_cases ν <;> simp [interior,B,Z] at h <;>
    simp [blockFormula,branch,tuple,spectralFormula] <;> rational_identity

private theorem reciprocal (i : Fin 4) (y : ℝ) (h : interior i y) :
    (block i y).det = -1 / native i y 2 2 := by
  rw [spectral_open i y h,det_closed i y (closed_of_interior i y h)]
  fin_cases i <;> simp [interior,B,Z] at h <;>
    simp [detFormula,spectralFormula] <;> rational_identity

private theorem signature (i : Fin 4) (y : ℝ) (h : interior i y) :
    (i ≠ 1 → (block i y).det < 0) ∧ (i = 1 → 0 < (block i y).det) := by
  rw [det_closed i y (closed_of_interior i y h)]
  fin_cases i <;> simp [interior,B,Z] at h <;> simp [detFormula]
  · apply div_neg_of_pos_of_neg (mul_pos_of_neg_of_neg h (by linarith)) (by linarith)
  · apply div_pos _ (by linarith)
    have neg : y * (7*y-3) < 0 := mul_neg_of_pos_of_neg h.1 (by linarith [h.2])
    linarith
  · apply div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by linarith) (by linarith)) (by linarith)
  · exact div_neg_of_neg_of_pos (neg_neg_of_pos (mul_pos (by linarith) (by linarith))) (by linarith)


private theorem det_cont (i : Fin 4) (x : ℝ) (h : closed i x) : ContinuousAt (detFormula i) x := by
  fin_cases i <;> simp [closed,B,Z] at h <;> unfold detFormula <;>
    dsimp <;> fun_prop (disch := linarith)

private theorem makeEnd (i : Fin 4) (x : ℝ) (U : Set ℝ) (s : Set ℝ) (hor : Prop)
    (inc : ∀ y ∈ U, interior i y) (near : ∀ᶠ y in 𝓝[s] x, interior i y)
    (hx : closed i x) (z : detFormula i x = 0) (hh : hor ↔ i = 1) :
    RodEnd (block i) (native i) x U (𝓝[s] x) hor := by
  have zero := (det_closed i x hx).trans z
  refine ⟨fun y hy => components i y (inc y hy),zero,?_,
    fun y hy => reciprocal i y (inc y hy),fun ha y hy => (signature i y (inc y hy)).1 (ha ∘ hh.mpr),
    fun h y hy => (signature i y (inc y hy)).2 (hh.mp h)⟩
  rw [det_closed i x hx]
  exact (det_cont i x hx).continuousWithinAt.tendsto.congr'
    (near.mono fun y hy => (det_closed i y (closed_of_interior i y hy)).symm)

private theorem nearUpper (a b : ℝ) (h : a < b) : ∀ᶠ y in 𝓝[<] b, a < y ∧ y < b :=
  ((eventually_gt_nhds h).filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin (s := Set.Iio b))

private theorem nearLower (a b : ℝ) (h : a < b) : ∀ᶠ y in 𝓝[>] a, a < y ∧ y < b :=
  Filter.Eventually.and (self_mem_nhdsWithin (s := Set.Ioi a))
    ((eventually_lt_nhds h).filter_mono nhdsWithin_le_nhds)

private theorem splits (l : List K) (c : K) (r : List K) (h : ringData.corners = l ++ c :: r) :
    (l = [] ∧ c = cA ∧ r = [cB,cZ]) ∨
    (l = [cA] ∧ c = cB ∧ r = [cZ]) ∨ (l = [cA,cB] ∧ c = cZ ∧ r = []) := by
  rw [nodes] at h
  cases l with
  | nil => simp_all [cs]
  | cons a l =>
    cases l with
    | nil => simp_all [cs]
    | cons b l => cases l <;> simp_all [cs]

local macro "check_end" i:term : tactic => `(tactic|
  (apply makeEnd $i
   · norm_num [upperInterior,lowerInterior,interior,cA,cB,cZ,B,Z]
     <;> intros <;> grind
   · first
     | exact self_mem_nhdsWithin (s := Set.Iio 0)
     | exact self_mem_nhdsWithin (s := Set.Ioi Z)
     | exact nearUpper 0 B (by norm_num [B])
     | exact nearLower 0 B (by norm_num [B])
     | exact nearUpper B Z (by norm_num [B,Z])
     | exact nearLower B Z (by norm_num [B,Z])
   · norm_num [closed,cA,cB,cZ,B,Z]
   · norm_num [detFormula,cA,cB,cZ,B,Z]
   · norm_num [cA,cB,cZ,B,Z,GeneralTransfer.Data.A,GeneralTransfer.Data.B,
       GeneralTransfer.Data.h,GeneralTransfer.Data.charges,SameSide.Data.h,ringData,Chain.lastY]))

theorem openRods : OpenRodMetric ringData (boundaryBlocks (.refl HalfPlane) gram ringData) := by
  intro l c r cut
  rcases splits l c r cut with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
  · constructor
    · check_end 0
    · check_end 1
  · constructor
    · check_end 1
    · check_end 2
  · constructor
    · check_end 2
    · check_end 3

def matrixForm : NecessaryMatrixForm orbitRods where
  data := ringData
  leftVectors := rfl
  rightVectors := by
    simp [orbitRods,rods,RodDiagram.rightLabels,direction,ringData,ringAxis,
      PrimitiveAxis.vector,leftExterior]
  leftLengths := rfl
  rightLengths := rfl
  horizonLength := by norm_num [orbitRods,rods,B,GeneralTransfer.Data.h,
    GeneralTransfer.Data.charges,SameSide.Data.h,ringData]
  normalAxes := ring_signed.axes
  symmetry := (cleared_symmetry_iff_regular _).mp ring_signed.symmetry
  openRod := openRods

theorem smoothCorners : SmoothCornerSlopes ringData (boundaryBlocks (.refl HalfPlane) gram ringData) := by
  intro l c r cut ha hb
  rcases splits l c r cut with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
  · exact (ha rfl).elim
  · exact (hb (by norm_num [cB,B,GeneralTransfer.Data.B,GeneralTransfer.Data.A,Chain.lastY,
      GeneralTransfer.Data.h,GeneralTransfer.Data.charges,SameSide.Data.h,ringData])).elim
  have gD : block 2 Z 0 0 = -9/16 := by
    rw [block_closed 2 Z (by norm_num [closed,B,Z])]
    norm_num [blockFormula,branch,tuple,Z]
  have gR : block 3 Z 0 0 = -9/16 := by
    rw [block_closed 3 Z (by norm_num [closed,Z])]
    norm_num [blockFormula,branch,tuple,Z]
  refine ⟨gD.trans gR.symm,⟨3/2,?_,by change (3/2 : ℝ)^2 = -4 * block 2 Z 0 0; rw [gD]; norm_num⟩,
    ⟨-3/2,?_,by change (-3/2 : ℝ)^2 = -4 * block 3 Z 0 0; rw [gR]; norm_num⟩⟩
  · change Tendsto (fun y => (block 2 y).det / ((y-Z)/2)) (𝓝[<] Z) (𝓝 (3/2))
    have lim : ContinuousAt (fun y : ℝ => 2*(7*y-3)/(7*y)) Z := by fun_prop (disch := norm_num [Z])
    have value : 2*(7*Z-3)/(7*Z) = 3/2 := by norm_num [Z]
    rw [← value]
    apply lim.continuousWithinAt.tendsto.congr'
    filter_upwards [nearUpper B Z (by norm_num [B,Z])] with y hy
    rw [det_closed 2 y (show closed 2 y from ⟨hy.1.le,hy.2.le⟩)]
    simp [detFormula,Z]
    dsimp [B,Z] at hy
    rational_identity
  · change Tendsto (fun y => (block 3 y).det / ((y-Z)/2)) (𝓝[>] Z) (𝓝 (-3/2))
    have lim : ContinuousAt (fun y : ℝ => -14*y/(7*y+4)) Z := by fun_prop (disch := norm_num [Z])
    have value : -14*Z/(7*Z+4) = -3/2 := by norm_num [Z]
    rw [← value]
    apply lim.continuousWithinAt.tendsto.congr'
    filter_upwards [self_mem_nhdsWithin (s := Set.Ioi Z)] with y hy
    have h : Z < y := hy
    rw [det_closed 3 y (show closed 3 y from h.le)]
    simp [detFormula,Z]
    dsimp [Z] at h
    rational_identity

/-- The ring boundary data with the independent topological identification of its section. -/
def inputs (topology : LensIndexIdentification HorizonSection.RingSpace rods) :
    PublishedGeometricInputs PublishedExamples.ringProject gram :=
  ⟨orbitRods,matrixForm,smoothCorners,topology⟩

#print axioms orbitRods
#print axioms matrixForm
#print axioms smoothCorners
#print axioms inputs

end
end VacuumBlackHoles.PublishedRingExample
