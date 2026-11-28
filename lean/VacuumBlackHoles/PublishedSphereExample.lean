import VacuumBlackHoles.PublishedExampleSections
import VacuumBlackHoles.GeneralRodWitness

/-! Static Tangherlini in doubled mass-normalized Weyl coordinates. -/
namespace VacuumBlackHoles.PublishedExamples.Tangherlini
noncomputable section
open Matrix GeneralTransfer PublishedGeometry SameSide Filter
open scoped Topology Matrix NNReal

private abbrev d := Witness.spherical
private def diag3 (a b c : ℝ) : M := !![a,0,0; 0,b,0; 0,0,c]
private def diag2 (a b : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![a,0; 0,b]

/-- Stationary and two primitive axial Killing fields of Tangherlini, in mass units. -/
def gram (q : HalfPlane) : M :=
  let σ : ℝ := q.1
  let y := q.2
  let X := (Real.sqrt (σ^2 + (y-1)^2) + 1-y)/2
  let Y := (Real.sqrt (σ^2 + y^2) + y)/2
  diag3 ((X+Y)⁻¹-1) X Y

/-- With R the squared radius in mass units and c = cos(2θ), the Weyl Gram
recovers the usual stationary and angular Tangherlini components. -/
theorem gram_in_spherical_coordinates (σ : ℝ≥0) (R c : ℝ) (hR : 1 ≤ R)
    (hc : -1 ≤ c ∧ c ≤ 1) (hσ : (σ : ℝ)^2 = R*(R-1)*(1-c^2)) :
    gram (σ, 1/2+(R-1/2)*c) = !![R⁻¹-1, 0, 0; 0, R*(1-c)/2, 0; 0, 0, R*(1+c)/2] := by
  let y := (1:ℝ)/2+(R-1/2)*c
  have near0 : Real.sqrt ((σ:ℝ)^2 + y^2) = R-1/2+c/2 := by
    have sq : (σ:ℝ)^2 + y^2 = (R-1/2+c/2)^2 := by rw [hσ]; dsimp [y]; ring
    rw [sq, Real.sqrt_sq (by linarith [hc.1] : 0 ≤ R-1/2+c/2)]
  have near1 : Real.sqrt ((σ:ℝ)^2 + (y-1)^2) = R-1/2-c/2 := by
    have sq : (σ:ℝ)^2 + (y-1)^2 = (R-1/2-c/2)^2 := by rw [hσ]; dsimp [y]; ring
    rw [sq, Real.sqrt_sq (by linarith [hc.2] : 0 ≤ R-1/2-c/2)]
  change diag3 _ _ _ = diag3 _ _ _
  simp only [← show y = 1/2+(R-1/2)*c from rfl, near0, near1]
  rw [show (R-1/2-c/2+1-y)/2 = R*(1-c)/2 by dsimp [y]; ring,
    show (R-1/2+c/2+y)/2 = R*(1+c)/2 by dsimp [y]; ring,
    show R*(1-c)/2+R*(1+c)/2 = R by ring]

def rods : RodDiagram := ⟨[], [], 1, by norm_num⟩

private theorem gram_left {y : ℝ} (hy : y ≤ 0) :
    gram (0, y) = diag3 (y/(1-y)) (1-y) 0 := by
  simp only [gram, NNReal.coe_zero, zero_pow (by decide : 2 ≠ 0), zero_add,
    Real.sqrt_sq_eq_abs, abs_of_nonpos hy, abs_of_nonpos (show y-1 ≤ 0 by linarith)]
  rw [show (-(y-1)+1-y)/2 = 1-y by ring, show (-y+y)/2 = 0 by ring, add_zero]
  congr 1
  field_simp [show 1-y ≠ 0 by linarith]
  ring

private theorem gram_horizon {y : ℝ} (h0 : 0 ≤ y) (h1 : y ≤ 1) :
    gram (0, y) = diag3 0 (1-y) y := by
  simp only [gram, NNReal.coe_zero, zero_pow (by decide : 2 ≠ 0), zero_add,
    Real.sqrt_sq_eq_abs, abs_of_nonneg h0, abs_of_nonpos (show y-1 ≤ 0 by linarith)]
  rw [show (-(y-1)+1-y)/2 = 1-y by ring, show (y+y)/2 = y by ring]
  simp

private theorem gram_right {y : ℝ} (hy : 1 ≤ y) :
    gram (0, y) = diag3 ((1-y)/y) 0 y := by
  simp only [gram, NNReal.coe_zero, zero_pow (by decide : 2 ≠ 0), zero_add,
    Real.sqrt_sq_eq_abs, abs_of_nonneg (show 0 ≤ y by linarith),
    abs_of_nonneg (show 0 ≤ y-1 by linarith)]
  rw [show ((y-1)+1-y)/2 = 0 by ring, show (y+y)/2 = y by ring, zero_add]
  congr 1
  field_simp [show y ≠ 0 by linarith]

private theorem left_kernel {y : ℝ} (hy : y < 0) : AxisKernel (gram (0,y)) leftExterior := by
  rw [gram_left hy.le]
  intro w
  have ne : 1-y ≠ 0 := by linarith
  constructor
  · intro h
    have hw := congrFun h 1
    simp [diag3, Matrix.mulVec, dotProduct, Fin.sum_univ_three, ne] at hw
    exact ⟨w 1, by ext i; fin_cases i <;> simp [leftExterior, PrimitiveAxis.vector, hw]⟩
  · rintro ⟨t,rfl⟩
    ext i
    fin_cases i <;> simp [diag3, leftExterior, PrimitiveAxis.vector, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three]

private theorem right_kernel {y : ℝ} (hy : 1 < y) : AxisKernel (gram (0,y)) rightExterior := by
  rw [gram_right hy.le]
  intro w
  have ne : y ≠ 0 := by linarith
  constructor
  · intro h
    have hw := congrFun h 2
    simp [diag3, Matrix.mulVec, dotProduct, Fin.sum_univ_three, ne] at hw
    exact ⟨w 0, by ext i; fin_cases i <;> simp [rightExterior, PrimitiveAxis.vector, hw]⟩
  · rintro ⟨t,rfl⟩
    ext i
    fin_cases i <;> simp [diag3, rightExterior, PrimitiveAxis.vector, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three]

variable {S : Type*} (project : S → HalfPlane)
  (image : Set.range project = (fun y : ℝ => ((0 : ℝ≥0), y)) '' Set.Icc 0 1)

def orbit : OrbitRods project gram where
  chart := Homeomorph.refl _
  rods := rods
  horizonImage := by
    simpa [rods, RodDiagram.lower, RodDiagram.upper, Function.comp_def] using image
  kernels := ⟨fun _ => left_kernel, trivial, trivial, fun _ h => right_kernel (by
    simpa [rods, RodDiagram.lastNode, RodDiagram.upper, RodDiagram.lower] using h)⟩
  ordinaryLeft := by simp [rods, RodDiagram.leftLabels]
  ordinaryRight := by simp [rods, RodDiagram.rightLabels]

private def L : R := leftRod (0,0)
private def H : R := ⟨⟨!![0,0,1;1,0,0;0,1,0], !![0,1,0;0,0,1;1,0,0]⟩,1,(0,0),(0,0)⟩
private def R' : R :=
  let s : M := !![1,0,0;0,0,1;0,1,0]
  ⟨⟨s,s⟩,0,(0,0),(0,0)⟩
private def c₀ : K := ⟨0,L,H⟩
private def c₁ : K := ⟨1,H,R'⟩

private theorem rods_eq : d.L = L ∧ d.H = H ∧ d.right = R' := by
  norm_num [L, H, R', Witness.spherical, GeneralTransfer.Data.right, GeneralTransfer.Data.L,
    GeneralTransfer.Data.totalJump, GeneralTransfer.Data.finite, GeneralTransfer.Data.H,
    forwardJump, Chain.jump, Chain.jumpCore, GeneralTransfer.Data.charges, SameSide.Data.horizon,
    SameSide.Data.h, Matrix.mul_apply, Fin.sum_univ_three]

private theorem nodes : d.corners = [c₀,c₁] := by
  change [(⟨0,d.L,d.H⟩ : K), ⟨0+d.h,d.H,d.right⟩] = _
  rw [rods_eq.1, rods_eq.2.1, rods_eq.2.2]
  norm_num [c₀,c₁,GeneralTransfer.Data.h,GeneralTransfer.Data.charges,SameSide.Data.h,
    Witness.spherical]

private theorem split_nodes (l : List K) (c : K) (r : List K) (cut : d.corners = l++c::r) :
    (l=[] ∧ c=c₀ ∧ r=[c₁]) ∨ (l=[c₀] ∧ c=c₁ ∧ r=[]) := by
  rw [nodes] at cut
  cases l with
  | nil => simp_all
  | cons a l =>
    cases l with
    | nil => simp_all
    | cons b rest => simp at cut

private abbrev blocks := boundaryBlocks (Homeomorph.refl HalfPlane) gram d

private theorem adapted (i : ℕ) (a : R) (hi : GeneralGram.Indexed.rodAt d i = a) (y : ℝ) :
    blocks i y = fun μ ν => (a.inv * gram (0,y) * a.invᵀ) μ.castSucc ν.castSucc := by
  simp [blocks, boundaryBlocks, hi]
  rfl

private theorem left_block {y : ℝ} (hy : y ≤ 0) :
    blocks 0 y = diag2 (y/(1-y)) (1-y) := by
  rw [adapted 0 L rods_eq.1, gram_left hy]
  ext i j; fin_cases i <;> fin_cases j <;> simp [L, leftRod, diag2, diag3]

private theorem horizon_block {y : ℝ} (h0 : 0 ≤ y) (h1 : y ≤ 1) :
    blocks 1 y = diag2 (1-y) y := by
  rw [adapted 1 H rods_eq.2.1, gram_horizon h0 h1]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [H, diag2, diag3, Matrix.mul_apply, Fin.sum_univ_three]

private theorem right_block {y : ℝ} (hy : 1 ≤ y) :
    blocks 2 y = diag2 ((1-y)/y) y := by
  rw [adapted 2 R' rods_eq.2.2, gram_right hy]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [R', diag2, diag3, Matrix.mul_apply, Fin.sum_univ_three]

set_option maxRecDepth 8000
set_option maxHeartbeats 900000
local macro "native_entries" : tactic => `(tactic|
  (rw [GeneralTransfer.mixed_diagonal]; ext i j; fin_cases i <;> fin_cases j <;>
   norm_num [c₀, c₁, L, H, R', leftRod, diag3, poleFactors, numerator, backwardProduct,
     forwardProduct, Corner.forward, Corner.backward, Frame.block, Frame.adj, core, adjCore,
     infinityForm, Matrix.mul_apply, Matrix.transpose_apply, Matrix.vecMul_apply_eq_sum,
     Fin.sum_univ_three] <;>
   field_simp <;> ring))

private theorem left_native {y : ℝ} (h0 : y ≠ 0) (h1 : y-1 ≠ 0) :
    GeneralTransfer.mixed [] [c₀,c₁] L L y =
      diag3 (y/(y-1)) (y-1) (-1/y) := by native_entries

private theorem horizon_native {y : ℝ} (h0 : y ≠ 0) (h1 : y-1 ≠ 0) :
    GeneralTransfer.mixed [c₀] [c₁] H H y =
      diag3 (y-1) (-y) (1/(y*(y-1))) := by native_entries

private theorem right_native {y : ℝ} (h0 : y ≠ 0) (h1 : y-1 ≠ 0) :
    GeneralTransfer.mixed [c₀,c₁] [] R' R' y =
      diag3 ((y-1)/y) (-y) (1/(y-1)) := by native_entries

private theorem det_diagonal (a b : ℝ) : (diag2 a b).det = a*b := by
  simp [diag2, Matrix.det_fin_two]

private theorem schur (a b t : ℝ) (μ ν : Fin 2) :
    diag2 a b μ ν = -diag3 (-a) (-b) t μ.castSucc ν.castSucc +
      diag3 (-a) (-b) t μ.castSucc 2 * diag3 (-a) (-b) t 2 ν.castSucc /
        diag3 (-a) (-b) t 2 2 := by
  fin_cases μ <;> fin_cases ν <;> simp [diag2, diag3]

private theorem diagonal_end {G : ℝ → Matrix (Fin 2) (Fin 2) ℝ} {K' : ℝ → M}
    {U : Set ℝ} {x : ℝ} {F : Filter ℝ} {hor : Prop}
    {a b t q : ℝ → ℝ}
    (block : ∀ y ∈ U, G y = diag2 (a y) (b y))
    (native : ∀ y ∈ U, K' y = diag3 (-(a y)) (-(b y)) (t y))
    (product : ∀ y ∈ U, a y*b y = q y)
    (recip : ∀ y ∈ U, q y = -1/t y)
    (endpoint : (G x).det = 0) (vanish : Tendsto q F (𝓝 0))
    (near : ∀ᶠ y in F, y ∈ U)
    (axis : ¬hor → ∀ y ∈ U, q y < 0) (horizon : hor → ∀ y ∈ U, 0 < q y) :
    RodEnd G K' x U F hor := by
  have det (y : ℝ) (hy : y ∈ U) : (G y).det = q y := by
    rw [block y hy, det_diagonal, product y hy]
  refine ⟨?_, endpoint, ?_, ?_, ?_, ?_⟩
  · intro y hy μ ν
    rw [block y hy, native y hy]
    exact schur _ _ _ _ _
  · rw [endpoint]
    exact vanish.congr' (near.mono fun y hy => (det y hy).symm)
  · intro y hy
    rw [det y hy, recip y hy, native y hy]
    rfl
  · intro h y hy
    rw [det y hy]; exact axis h y hy
  · intro h y hy
    rw [det y hy]; exact horizon h y hy

private theorem left_end : RodEnd (blocks 0) (GeneralTransfer.mixed [] [c₀,c₁] L L)
    0 (Set.Iio 0) (𝓝[<] 0) False := by
  apply diagonal_end (a := fun y => y/(1-y)) (b := fun y => 1-y)
    (t := fun y => -1/y) (q := id)
  · intro y hy; exact left_block hy.le
  · intro y hy
    have h0 : y < 0 := hy
    rw [left_native (ne_of_lt h0) (show y-1 ≠ 0 by linarith)]
    congr 1 <;> field_simp (disch := linarith) <;> ring
  · intro y hy; have : 1-y ≠ 0 := by have : y < 0 := hy; linarith
    simp [this]
  · intro y _; simp
  · rw [left_block (le_refl _), det_diagonal]; norm_num
  · exact continuousAt_id.continuousWithinAt.tendsto
  · exact self_mem_nhdsWithin
  · exact fun _ _ h => h
  · simp

private theorem right_end : RodEnd (blocks 2) (GeneralTransfer.mixed [c₀,c₁] [] R' R')
    1 (Set.Ioi 1) (𝓝[>] 1) False := by
  apply diagonal_end (a := fun y => (1-y)/y) (b := id)
    (t := fun y => 1/(y-1)) (q := fun y => 1-y)
  · intro y hy; exact right_block hy.le
  · intro y hy
    have h1 : 1 < y := hy
    rw [right_native (show y ≠ 0 by linarith) (show y-1 ≠ 0 by linarith)]
    congr 1
    ring
  · intro y hy; have : y ≠ 0 := by have : 1 < y := hy; linarith
    simp [this]
  · intro y _; simp
  · rw [right_block (le_refl _), det_diagonal]; norm_num
  · have h : Tendsto (fun y : ℝ => 1-y) (𝓝[>] 1) (𝓝 (1-1)) :=
      (continuous_const.sub continuous_id).continuousAt.continuousWithinAt.tendsto
    simpa using h
  · exact self_mem_nhdsWithin
  · intro _ y hy; have : 1 < y := hy; linarith
  · simp

private theorem horizon_end {x : ℝ} {F : Filter ℝ} (hx : x = 0 ∨ x = 1)
    (near : ∀ᶠ y in F, y ∈ Set.Ioo (0 : ℝ) 1) (approach : Tendsto id F (𝓝 x)) :
    RodEnd (blocks 1) (GeneralTransfer.mixed [c₀] [c₁] H H)
      x (Set.Ioo 0 1) F True := by
  apply diagonal_end (a := fun y => 1-y) (b := id) (t := fun y => 1/(y*(y-1)))
    (q := fun y => y*(1-y))
  · intro y hy; exact horizon_block hy.1.le hy.2.le
  · intro y hy
    rw [horizon_native hy.1.ne' (sub_ne_zero.mpr hy.2.ne)]
    congr 1
    ring
  · intro y _; exact mul_comm _ _
  · intro y _; simp only [one_div, neg_div, inv_inv]; ring
  · rcases hx with rfl | rfl <;> rw [horizon_block (by norm_num) (by norm_num), det_diagonal] <;> norm_num
  · have lim := approach.mul (tendsto_const_nhds (x := (1 : ℝ)) |>.sub approach)
    rcases hx with rfl | rfl <;> simpa using lim
  · exact near
  · simp
  · intro _ y hy; exact mul_pos hy.1 (sub_pos.mpr hy.2)

private theorem open_rods : OpenRodMetric d blocks := by
  have hA : d.A = 0 := rfl
  have hB : d.B = 1 := by
    change d.A + d.h = 1
    rw [hA]
    norm_num [GeneralTransfer.Data.h, GeneralTransfer.Data.charges, SameSide.Data.h, Witness.spherical]
  have nearZero : ∀ᶠ y in 𝓝[>] (0:ℝ), y ∈ Set.Ioo 0 1 := by
    filter_upwards [self_mem_nhdsWithin (s := Set.Ioi (0:ℝ)),
      (eventually_lt_nhds (show (0:ℝ) < 1 by norm_num)).filter_mono nhdsWithin_le_nhds]
      with y lo hi using ⟨lo,hi⟩
  have nearOne : ∀ᶠ y in 𝓝[<] (1:ℝ), y ∈ Set.Ioo 0 1 := by
    filter_upwards [(eventually_gt_nhds (show (0:ℝ) < 1 by norm_num)).filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin (s := Set.Iio (1:ℝ))] with y lo hi using ⟨lo,hi⟩
  have atZero := horizon_end (Or.inl rfl) nearZero nhdsWithin_le_nhds
  have atOne := horizon_end (Or.inr rfl) nearOne nhdsWithin_le_nhds
  intro l c r cut
  rcases split_nodes l c r cut with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · simpa [upperInterior, lowerInterior, c₀, c₁, Set.Ioo, Set.Iio, hA, hB] using
      And.intro left_end atZero
  · simpa [upperInterior, lowerInterior, c₀, c₁, Set.Ioo, Set.Ioi, hA, hB, and_comm] using
      And.intro atOne right_end

def matrixForm : NecessaryMatrixForm (orbit project image) where
  data := d
  leftVectors := rfl
  rightVectors := rfl
  leftLengths := rfl
  rightLengths := rfl
  horizonLength := by norm_num [orbit, rods, GeneralTransfer.Data.h, GeneralTransfer.Data.charges,
    SameSide.Data.h, Witness.spherical]
  normalAxes := Witness.sphere_signed.axes
  symmetry := (cleared_symmetry_iff_regular _).mp Witness.sphere_signed.symmetry
  openRod := open_rods

theorem corners : SmoothCornerSlopes d blocks := by
  intro l c r cut ha hb
  rcases split_nodes l c r cut with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact (ha rfl).elim
  · exfalso
    apply hb
    norm_num [c₁,GeneralTransfer.Data.B, GeneralTransfer.Data.A, Chain.lastY,
      GeneralTransfer.Data.h, GeneralTransfer.Data.charges, SameSide.Data.h,Witness.spherical]

theorem rod_index : rods.index = 1 := by decide

/-- The unit sphere projects onto the closed Tangherlini horizon rod. -/
def sphereOrbit := orbit sphereProject sphereProject_range
/-- The necessary matrix form for this orbit projection and the common Killing Gram. -/
def sphereMatrixForm : NecessaryMatrixForm sphereOrbit := matrixForm sphereProject sphereProject_range

#print axioms gram_in_spherical_coordinates
#print axioms matrixForm
#print axioms corners
end
end VacuumBlackHoles.PublishedExamples.Tangherlini
