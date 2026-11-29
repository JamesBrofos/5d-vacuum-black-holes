import VacuumBlackHoles.RealBZConservation
import VacuumBlackHoles.GeneralTransferPolynomial
import VacuumBlackHoles.RingFullClassification

/-! Construct the published native matrix interface on the measured orbit space
from two real BZ transports. The analytic assumptions concern the actual bulk
Gram in its adapted rod frame, the pairing normalization at infinity, and the
three scaled positive-diagonal limits. Polynomial continuation supplies global
spectral symmetry from the left exterior rod. See
`notes/real-transport-matrix-form.md` and LT (113)–(120), (124)–(131). -/
namespace VacuumBlackHoles.PublishedGeometry.RealTransport
noncomputable section
open SameSide (infinityForm leftRod junctions forwardProduct Rod Corner)
open GeneralTransfer GeneralGram.Indexed Matrix Filter Polynomial
open GeneralTransfer.RealRodPairing GeneralTransfer.RealBZConservation
open scoped Matrix Topology NNReal Polynomial

/-- Ratio of the chart's radial coordinate to the mass-normalized Weyl radius.
Choose 1 for a chart with first coordinate ρ̂, or 2 for the σ = 2ρ̂ chart used in
the explicit Tangherlini Gram. The second coordinate is always y = 2ẑ. -/
abbrev RadialScale := {s : ℝ≥0 // 0 < s}

def massRadius : RadialScale := ⟨1, by norm_num⟩
def doubledRadius : RadialScale := ⟨2, by norm_num⟩

/-- At spectral ordinate k̂ = y/2 the characteristics have ρ̂² = uv and
2ẑ = y+v-u. At u=v=0 this is the boundary point used by `boundaryBlocks`. -/
def characteristicPoint (scale : RadialScale) (y u v : ℝ) : HalfPlane :=
  (⟨(scale.val : ℝ) * Real.sqrt (u*v), mul_nonneg scale.val.property (Real.sqrt_nonneg _)⟩, y+v-u)

@[simp] theorem characteristic_boundary (scale : RadialScale) (y : ℝ) :
    characteristicPoint scale y 0 0 = (0,y) := by
  apply Prod.ext
  · apply Subtype.ext
    change (scale.val : ℝ) * Real.sqrt (0*0) = 0
    simp
  · simp [characteristicPoint]

theorem radial_conventions (y u v : ℝ) :
    ((characteristicPoint massRadius y u v).1 : ℝ) = Real.sqrt (u*v) ∧
    ((characteristicPoint doubledRadius y u v).1 : ℝ) = 2 * Real.sqrt (u*v) := by
  change (1 : ℝ) * Real.sqrt (u*v) = _ ∧ (2 : ℝ) * Real.sqrt (u*v) = _
  simp

variable {Q S : Type*} [TopologicalSpace Q] {project : S → Q} {gram : Q → M}

/-- Both real frames use the given physical Gram, pulled back through this orbit
chart and conjugated by the actual rod inverse at index i. -/
def bulkGram (o : OrbitRods project gram) (scale : RadialScale) (d : Data) (i : ℕ)
    (y : ℝ) : RealBZConservation.Field := fun u v =>
  let a := rodAt d i
  a.inv * gram (o.chart.symm (characteristicPoint scale y u v)) * a.invᵀ

theorem boundary_identification (o : OrbitRods project gram) (scale : RadialScale) (d : Data)
    (i : ℕ) (y : ℝ) (μ ν : Fin 2) :
    bulkGram o scale d i y 0 0 μ.castSucc ν.castSucc = boundaryBlocks o.chart gram d i y μ ν := by
  simp only [bulkGram,characteristic_boundary,boundaryBlocks]

/-- Writings from the two ends of a single rod use the same potential b(i,y),
in the adapted gauge of the supplied native corner factors. The very same U,V
satisfy the equations, give the pairing at infinity and have the scaled limits. -/
def PointTransport (o : OrbitRods project gram) (scale : RadialScale) (d : Data)
    (b : ℕ → ℝ → Column) (i : ℕ) (l r : List K) (y : ℝ) : Prop :=
  let g := bulkGram o scale d i y
  ∃ U V T Z : RealBZConservation.Field,
    QuadrantEquations g U V T Z ∧
    Tendsto (fun s => pairing (g s s) (U s s) (V s s)) atTop (𝓝 infinityForm) ∧
    ScaledLimits (fun ε => g ε ε) (fun ε => U ε ε) (fun ε => V ε ε)
      (boundaryBlocks o.chart gram d i y) (b i y) l r (rodAt d i) y

/-- Geometric endpoint behavior and real transport on the open rod up to this
endpoint. The upper and lower cuts below use their respective interior and filter. -/
structure EndInputs (o : OrbitRods project gram) (scale : RadialScale) (d : Data)
    (b : ℕ → ℝ → Column) (i : ℕ) (l r : List K) (x : ℝ)
    (interior : Set ℝ) (F : Filter ℝ) (isHorizon : Prop) : Prop where
  zero : (boundaryBlocks o.chart gram d i x).det = 0
  continuous : Tendsto (fun y => (boundaryBlocks o.chart gram d i y).det) F
    (𝓝 (boundaryBlocks o.chart gram d i x).det)
  axis : ¬isHorizon → ∀ y ∈ interior, (boundaryBlocks o.chart gram d i y).det < 0
  horizon : isHorizon → ∀ y ∈ interior, 0 < (boundaryBlocks o.chart gram d i y).det
  transport : ∀ y ∈ interior, PointTransport o scale d b i l r y

private theorem symmetric_block_limit {g U V T Z : RealBZConservation.Field}
    {H : Block} {b : Column} {l r : List K} {a : R} {y : ℝ}
    (eqs : QuadrantEquations g U V T Z)
    (limits : ScaledLimits (fun ε => g ε ε) (fun ε => U ε ε) (fun ε => V ε ε) H b l r a y) :
    H.IsSymm := by
  have symmetric : ∀ᶠ ε in 𝓝[>] (0:ℝ), (scaledGram ε (g ε ε))ᵀ = scaledGram ε (g ε ε) := by
    filter_upwards [self_mem_nhdsWithin (s := Set.Ioi (0:ℝ))] with ε positive
    have eq := (eqs ε ε positive positive).metricSymmetric.eq
    simp [scaledGram,RealRodPairing.scale,Matrix.transpose_mul,eq,Matrix.mul_assoc]
  have transpose_cont : Continuous (fun A : M => Aᵀ) := continuous_id.matrix_transpose
  have sym : (gramLimit H).IsSymm := tendsto_nhds_unique_of_eventuallyEq
    (transpose_cont.continuousAt.tendsto.comp limits.metric) limits.metric symmetric
  have block := sym.submatrix (Fin.castSucc : Fin 2 → Fin 3)
  have subs : (gramLimit H).submatrix Fin.castSucc Fin.castSucc = H := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  rwa [subs] at block

private theorem native_symmetric (H : Block) (hs : H.IsSymm) (b : Column) :
    (nativeLimit H b).IsSymm := by
  ext i j
  induction i using Fin.lastCases <;> induction j using Fin.lastCases
  · rfl
  · exact (native_column H b _).1.trans (native_column H b _).2.symm
  · exact (native_column H b _).2.trans (native_column H b _).1.symm
  · rename_i μ ν
    change nativeLimit H b ν.castSucc μ.castSucc = nativeLimit H b μ.castSucc ν.castSucc
    rw [native_block,native_block,show H ν μ = H μ ν from congrFun (congrFun hs.eq μ) ν,mul_comm (b ν) (b μ)]

private theorem EndInputs.nonzero {o : OrbitRods project gram} {scale d b i l r x interior F horizon}
    (e : EndInputs o scale d b i l r x interior F horizon) {y : ℝ} (hy : y ∈ interior) :
    (boundaryBlocks o.chart gram d i y).det ≠ 0 := by
  by_cases h : horizon
  · exact (e.horizon h y hy).ne'
  · exact (e.axis h y hy).ne

private theorem EndInputs.mixed_symmetric {o : OrbitRods project gram} {scale d b i l r x interior F horizon}
    (e : EndInputs o scale d b i l r x interior F horizon) {y : ℝ} (hy : y ∈ interior) :
    (mixed l r (rodAt d i) (rodAt d i) y).IsSymm := by
  obtain ⟨_,_,_,_,eqs,far,limits⟩ := e.transport y hy
  rw [mixed_of_equations eqs far (e.nonzero hy) limits]
  exact native_symmetric _ (symmetric_block_limit eqs limits) _

private theorem EndInputs.rodEnd {o : OrbitRods project gram} {scale d b i l r x interior F horizon}
    (e : EndInputs o scale d b i l r x interior F horizon) :
    RodEnd (boundaryBlocks o.chart gram d i) (mixed l r (rodAt d i) (rodAt d i)) x interior F horizon := by
  apply rodEnd_of_scaled_limits _ _ _ _ _ _ _ _ e.zero e.continuous e.axis e.horizon
  intro y hy
  obtain ⟨U,V,T,Z,eqs,far,limits⟩ := e.transport y hy
  exact ⟨_,_,_,_,limits,rod_pairing eqs far⟩

/-- Primitive and interval identifications are external geometric data. The local
physical hypotheses are indexed by every actual native cut of this datum. -/
structure Inputs (o : OrbitRods project gram) (scale : RadialScale) where
  data : Data
  potential : ℕ → ℝ → Column
  leftVectors : data.leftAxes.map direction = o.rods.leftLabels.map PrimitiveAxis.vector
  rightVectors : data.rightAxes.map direction = o.rods.rightLabels.map PrimitiveAxis.vector
  leftLengths : data.leftAxes.map Rod.length = o.rods.leftAxes.map FiniteAxis.length
  rightLengths : data.rightAxes.map Rod.length = o.rods.rightAxes.map FiniteAxis.length
  horizonLength : data.h = o.rods.horizonLength
  normalAxes : ∀ a ∈ data.axes, SameSide.Chain.NormalAxis a
  ends : ∀ l c r, data.corners = l ++ c :: r →
    EndInputs o scale data potential l.length l (c::r) c.atY (upperInterior l c.atY) (𝓝[<] c.atY) (c.atY=data.B) ∧
    EndInputs o scale data potential (l.length+1) (l++[c]) r c.atY (lowerInterior r c.atY) (𝓝[>] c.atY) (c.atY=data.A)

private theorem cut_rods (d : Data) (l : List K) (c : K) (r : List K) (cut : d.corners=l++c::r) :
    rodAt d l.length = c.left ∧ rodAt d (l.length+1) = c.right := by
  have h : l.length < d.corners.length := by simp [cut]
  have atCut : nodeAt d l.length = c := by
    simp [nodeAt,cut]
  exact ⟨(left_node_part d _ h).symm.trans (congrArg Corner.left atCut),
    (right_node_part d _ h).symm.trans (congrArg Corner.right atCut)⟩

theorem Inputs.openRod {o : OrbitRods project gram} {scale : RadialScale} (w : Inputs o scale) :
    OpenRodMetric w.data (boundaryBlocks o.chart gram w.data) := by
  intro l c r cut
  have ⟨a,b⟩ := w.ends l c r cut
  have ⟨left,right⟩ := cut_rods _ _ _ _ cut
  exact ⟨by simpa only [left] using a.rodEnd, by simpa only [right] using b.rodEnd⟩

private theorem left_frame_symmetry (Q : M) (h : (-(infinityForm : M) * Qᵀ).IsSymm) :
    ((infinityForm : M) * Q).IsSymm := by
  have ct : (infinityForm : M)ᵀ = infinityForm := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  have cc : (infinityForm : M) * infinityForm = 1 := by simpa only [central,neg_mul_neg] using central_square
  have move : Q * infinityForm = infinityForm * Qᵀ := by
    simpa only [neg_mul,Matrix.transpose_neg,Matrix.transpose_mul,Matrix.transpose_transpose,ct,neg_inj] using h.eq
  change (infinityForm * Q)ᵀ = infinityForm * Q
  rw [Matrix.transpose_mul,ct]
  calc
    _ = (infinityForm * infinityForm) * (Qᵀ * infinityForm) := by rw [cc,Matrix.one_mul]
    _ = infinityForm * (infinityForm * Qᵀ) * infinityForm := by noncomm_ring
    _ = infinityForm * (Q * infinityForm) * infinityForm := by rw [move]
    _ = infinityForm * Q := by rw [Matrix.mul_assoc,Matrix.mul_assoc,cc,Matrix.mul_one]

private theorem first_corner (d : Data) : ∃ c r, d.corners = c::r ∧ c.atY = 0 := by
  cases ls : d.leftAxes <;> simp [Data.corners,Data.finite,ls,junctions]

private theorem Inputs.left_tail {o : OrbitRods project gram} {scale : RadialScale} (w : Inputs o scale)
    {y : ℝ} (hy : y < 0) : (infinityForm * forward w.data.corners y).IsSymm := by
  obtain ⟨c,r,cut,atZero⟩ := first_corner w.data
  have left := (w.ends [] c r cut).1
  have member : y ∈ upperInterior [] c.atY := by simp [upperInterior,atZero,hy]
  have m := left.mixed_symmetric member
  apply left_frame_symmetry
  simpa [mixed,paired,central,backward,rodAt_left,Data.L,leftRod,cut] using m

/-- The finite pole set may meet the proposed tail. Removing it still leaves
infinitely many polynomial evaluation points. At a pole Lean totalizes division
by zero. Only the nonnode conclusion is used in the geometric interface. -/
theorem polynomial_symmetry (xs : List K) (k : ℝ)
    (tail : ∀ y < k, (infinityForm * forward xs y).IsSymm) :
    ∀ y, (infinityForm * forward xs y).IsSymm := by
  let P : SameSide.Mat (ℝ[X]) := Polynomial.C.mapMatrix (infinityForm : M) * forwardProduct (xs.map polyCorner) X
  have eval (y : ℝ) (i j : Fin 3) : (P i j).eval y = ((infinityForm : M) * forwardProduct xs y) i j := by
    have mat : (evalRingHom y).mapMatrix P = infinityForm * forwardProduct xs y := by
      rw [show P = Polynomial.C.mapMatrix (infinityForm : M) * forwardProduct (xs.map polyCorner) X from rfl,
        map_mul,(product_eval xs y).1]
      congr 1
      ext a b
      simp
    exact congrArg (fun A : M => A i j) mat
  let poles := (xs.map Corner.atY).toFinset
  have many : (Set.Iio k \ (poles : Set ℝ)).Infinite := (Set.Iio_infinite k).sdiff poles.finite_toSet
  have coefficients (i j : Fin 3) : P j i = P i j := by
    apply Polynomial.eq_of_infinite_eval_eq
    apply many.mono
    intro y hy
    have nz : SameSide.poleFactors xs y ≠ 0 := SameSide.Chain.poleFactors_ne (by simpa [poles] using hy.2)
    change (P j i).eval y = (P i j).eval y
    rw [eval,eval]
    have e := congrFun (congrFun (tail y hy.1).eq i) j
    simpa only [forward,Matrix.mul_smul,Matrix.transpose_smul,Matrix.smul_apply,smul_eq_mul,
      mul_right_inj' (inv_ne_zero nz),Matrix.transpose_apply] using e
  intro y
  have num : (infinityForm * forwardProduct xs y).IsSymm := by
    ext i j
    exact (eval y j i).symm.trans ((congrArg (Polynomial.eval y) (coefficients i j)).trans (eval y i j))
  rw [forward,Matrix.mul_smul]
  exact num.smul _

theorem Inputs.spectralSymmetry {o : OrbitRods project gram} {scale : RadialScale} (w : Inputs o scale)
    (y : ℝ) : (infinityForm * forward w.data.corners y).IsSymm :=
  polynomial_symmetry _ 0 (fun _ hy => w.left_tail hy) y

/-- The global polynomial symmetry and the whole-rod laws are consequences of
the real geometry and transport for this orbit chart. -/
def Inputs.matrixForm {o : OrbitRods project gram} {scale : RadialScale} (w : Inputs o scale) :
    NecessaryMatrixForm o where
  data := w.data
  leftVectors := w.leftVectors
  rightVectors := w.rightVectors
  leftLengths := w.leftLengths
  rightLengths := w.rightLengths
  horizonLength := w.horizonLength
  normalAxes := w.normalAxes
  symmetry y _ := w.spectralSymmetry y
  openRod := w.openRod

/-- Add the existing ordinary-corner and topology hypotheses to the real transport
inputs to obtain the original geometric interface on this very section and Gram. -/
def Inputs.published [TopologicalSpace S] {o : OrbitRods project gram} {scale : RadialScale} (w : Inputs o scale)
    (corners : SmoothCornerSlopes w.data (boundaryBlocks o.chart gram w.data))
    (topology : LensIndexIdentification S o.rods) : PublishedGeometricInputs project gram :=
  ⟨o,w.matrixForm,corners,topology⟩

theorem Inputs.rod_classification [TopologicalSpace S] {o : OrbitRods project gram} {scale : RadialScale}
    (w : Inputs o scale) (corners : SmoothCornerSlopes w.data (boundaryBlocks o.chart gram w.data))
    (topology : LensIndexIdentification S o.rods) :
    (o.rods.leftAxes = [] ∧ o.rods.rightAxes = []) ∨ o.rods.FourRodRing :=
  published_admissible_rod_diagram (w.published corners topology)

/-- In the mass-normalized Tangherlini example the first chart entry σ equals
twice the Weyl radius obtained from the determinant of its physical Gram. -/
theorem tangherlini_doubled_radius (σ : ℝ≥0) (r c : ℝ) (hr : 1 ≤ r)
    (hc : -1 ≤ c ∧ c ≤ 1) (hs : (σ : ℝ)^2 = r*(r-1)*(1-c^2)) :
    (PublishedExamples.Tangherlini.gram (σ,1/2+(r-1/2)*c)).det = -(σ:ℝ)^2/4 := by
  rw [PublishedExamples.Tangherlini.gram_in_spherical_coordinates σ r c hr hc hs,hs]
  have nz : r ≠ 0 := by linarith
  simp [Matrix.det_fin_three]
  field_simp [nz]
  ring

/-- The flat angular corner at zero, in the fixed left and right exterior frames. -/
def flatCorner : K :=
  let swap : M := !![1,0,0;0,0,1;0,1,0]
  ⟨0,leftRod (0,0),⟨⟨swap,swap⟩,0,(0,0),(0,0)⟩⟩

theorem flat_product (y : ℝ) (nonzero : y ≠ 0) :
    forward [flatCorner] y = !![1,0,0;0,-y,0;0,0,-1/y] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [forward,flatCorner,leftRod,Corner.forward,SameSide.Frame.adj,SameSide.Frame.block,
      SameSide.core,SameSide.adjCore,nonzero]
  ring

/-- The negative interval of the actual flat product suffices to propagate the
symmetry through the one-node polynomial continuation. -/
theorem flat_symmetry (y : ℝ) : (infinityForm * forward [flatCorner] y).IsSymm := by
  apply polynomial_symmetry [flatCorner] 0 _ y
  intro z hz
  rw [flat_product z hz.ne]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [infinityForm]

/-- At any finite choice of ordinates there is a nonzero polynomial perturbation
whose sampled values all vanish. -/
theorem finite_sample_control (s : Finset ℝ) :
    ∃ p : ℝ[X], p ≠ 0 ∧ ∀ x ∈ s, p.eval x = 0 :=
  ⟨Lagrange.nodal s id,Lagrange.nodal_ne_zero,fun _ h => Lagrange.eval_nodal_at_node (v := id) h⟩

/-- A continuous matrix perturbation can vanish on the whole left exterior
and break symmetry on the right in the absence of polynomial continuation. -/
def oneSidedPerturbation (y : ℝ) : M := !![0,max y 0,0;0,0,0;0,0,0]

theorem nonpolynomial_control :
    Continuous oneSidedPerturbation ∧ (∀ y < 0, (oneSidedPerturbation y).IsSymm) ∧
      ¬(oneSidedPerturbation 1).IsSymm := by
  refine ⟨?_,?_,?_⟩
  · apply continuous_matrix
    intro i j
    fin_cases i <;> fin_cases j <;> first | exact continuous_const | exact continuous_id.max continuous_const
  · intro y hy
    ext i j
    fin_cases i <;> fin_cases j <;> simp [oneSidedPerturbation,max_eq_right hy.le]
  · intro h
    have entry := congrFun (congrFun h.eq 0) 1
    norm_num [oneSidedPerturbation] at entry

#print axioms flat_product
#print axioms nonpolynomial_control
#print axioms polynomial_symmetry
#print axioms Inputs.matrixForm
#print axioms Inputs.rod_classification

end
end VacuumBlackHoles.PublishedGeometry.RealTransport
