import VacuumBlackHoles.GeometricDataIndex
import VacuumBlackHoles.SpacetimeHorizonSection
import Mathlib.Data.List.Chain

/-! The four published inputs for a regular, positive-mass, five-dimensional,
asymptotically flat stationary biaxial vacuum spacetime with a single connected
nondegenerate horizon, under Hollands–Yazadjiev §2(a)–(d) and Lucietti–Tomlinson
§2.1. The arguments are its completed orbit space, section, orbit projection on
that section and Gram matrix. The physical realization of the inputs is external.
See `notes/trust-boundary.md` for the geometric hypotheses and normalization. -/

namespace VacuumBlackHoles
noncomputable section
open GeneralTransfer SameSide Matrix Filter
open scoped Matrix NNReal Topology

namespace PublishedGeometry

/-- Coordinates in the primitive angular lattice at the asymptotically flat end. -/
structure PrimitiveAxis where
  first : ℤ
  second : ℤ
  primitive : first.natAbs.Coprime second.natAbs

def PrimitiveAxis.vector (v : PrimitiveAxis) : General.Vec := ![(v.first : ℝ), (v.second : ℝ)]

def PrimitiveAxis.determinant (v w : PrimitiveAxis) : ℤ := v.first * w.second - v.second * w.first

def leftExterior : PrimitiveAxis := ⟨0, 1, by decide⟩
def rightExterior : PrimitiveAxis := ⟨1, 0, by decide⟩

structure FiniteAxis where
  generator : PrimitiveAxis
  length : ℝ
  positive : 0 < length

/-- Weyl lengths in doubled mass units, in increasing boundary order. -/
structure RodDiagram where
  leftAxes : List FiniteAxis
  rightAxes : List FiniteAxis
  horizonLength : ℝ
  horizonPositive : 0 < horizonLength

def RodDiagram.lower (r : RodDiagram) := (r.leftAxes.map FiniteAxis.length).sum
def RodDiagram.upper (r : RodDiagram) := r.lower + r.horizonLength
def RodDiagram.lastNode (r : RodDiagram) := r.upper + (r.rightAxes.map FiniteAxis.length).sum
def RodDiagram.leftLabels (r : RodDiagram) := r.leftAxes.map FiniteAxis.generator
def RodDiagram.rightLabels (r : RodDiagram) := r.rightAxes.map FiniteAxis.generator
def RodDiagram.leftNeighbor (r : RodDiagram) := r.leftLabels.getLastD leftExterior
def RodDiagram.rightNeighbor (r : RodDiagram) := r.rightLabels.headD rightExterior
def RodDiagram.index (r : RodDiagram) : ℕ := (r.leftNeighbor.determinant r.rightNeighbor).natAbs

abbrev HalfPlane := ℝ≥0 × ℝ

/-- In the open axis, the angular part of the kernel of the Killing Gram matrix
is exactly the real span of the primitive rod vector. -/
def AxisKernel (g : GeneralTransfer.M) (v : PrimitiveAxis) : Prop :=
  ∀ w : General.Vec, g.mulVec ![0, w 0, w 1] = 0 ↔ ∃ t : ℝ, w = t • v.vector

def FiniteAxisKernels (g : ℝ → GeneralTransfer.M) (start : ℝ) : List FiniteAxis → Prop
  | [] => True
  | a :: rest =>
    (∀ y ∈ Set.Ioo start (start + a.length), AxisKernel (g y) a.generator) ∧
    FiniteAxisKernels g (start + a.length) rest

def RodDiagram.axisKernels (r : RodDiagram) (g : ℝ → GeneralTransfer.M) : Prop :=
  (∀ y < 0, AxisKernel (g y) leftExterior) ∧ FiniteAxisKernels g 0 r.leftAxes ∧
  FiniteAxisKernels g r.upper r.rightAxes ∧
  (∀ y > r.lastNode, AxisKernel (g y) rightExterior)

/-- Hollands–Yazadjiev (0812.3036), Theorem 4, §4 and Lemma 7, and
Lucietti–Tomlinson (2008.12761), §2.1 (7)–(10). The two lists of ordinary
corners terminate at opposite ends of the horizon. -/
structure OrbitRods {Q S : Type*} [TopologicalSpace Q] (project : S → Q)
    (gram : Q → GeneralTransfer.M) where
  chart : Q ≃ₜ HalfPlane
  rods : RodDiagram
  horizonImage : Set.range (chart ∘ project) =
    (fun y : ℝ => ((0 : ℝ≥0), y)) '' Set.Icc rods.lower rods.upper
  kernels : rods.axisKernels (fun y => gram (chart.symm (0, y)))
  ordinaryLeft : (leftExterior :: rods.leftLabels).IsChain (fun v w => (v.determinant w).natAbs = 1)
  ordinaryRight : (rods.rightLabels ++ [rightExterior]).IsChain (fun v w => (v.determinant w).natAbs = 1)

/-- The adapted Killing block along the same orbit boundary. Rows of each
inverse frame express the adapted fields in the fixed exterior basis. -/
def boundaryBlocks {Q : Type*} [TopologicalSpace Q] (chart : Q ≃ₜ HalfPlane)
    (gram : Q → GeneralTransfer.M) (d : GeneralTransfer.Data) : RodMetricBlocks :=
  fun i y =>
    let a := GeneralGram.Indexed.rodAt d i
    let g := a.inv * gram (chart.symm (0, y)) * a.invᵀ
    fun μ ν => g μ.castSucc ν.castSucc

/-- At an upper endpoint all preceding nodes are below the interval, and at
a lower endpoint all following nodes are above it. With no further bounding
node the interval is the whole open exterior half-line. -/
def upperInterior (l : List K) (x : ℝ) : Set ℝ := {y | y < x ∧ ∀ b ∈ l, b.atY < y}
def lowerInterior (r : List K) (x : ℝ) : Set ℝ := {y | x < y ∧ ∀ b ∈ r, y < b.atY}

/-- Whole-rod necessary conditions and continuous vanishing at the chosen end. -/
structure RodEnd (G : ℝ → Matrix (Fin 2) (Fin 2) ℝ) (native : ℝ → GeneralTransfer.M)
    (x : ℝ) (interior : Set ℝ) (F : Filter ℝ) (isHorizon : Prop) : Prop where
  components : ∀ y ∈ interior, ∀ μ ν : Fin 2,
    G y μ ν = -native y μ.castSucc ν.castSucc +
      native y μ.castSucc 2 * native y 2 ν.castSucc / native y 2 2
  zero : (G x).det = 0
  continuous : Tendsto (fun y => (G y).det) F (𝓝 (G x).det)
  reciprocal : ∀ y ∈ interior, (G y).det = -1 / native y 2 2
  axis : ¬ isHorizon → ∀ y ∈ interior, (G y).det < 0
  horizon : isHorizon → ∀ y ∈ interior, 0 < (G y).det

def OpenRodMetric (d : GeneralTransfer.Data) (G : RodMetricBlocks) : Prop :=
  ∀ l c r, d.corners = l ++ c :: r →
    RodEnd (G l.length) (mixed l (c::r) c.left c.left) c.atY
      (upperInterior l c.atY) (𝓝[<] c.atY) (c.atY = d.B) ∧
    RodEnd (G (l.length + 1)) (mixed (l++[c]) r c.right c.right) c.atY
      (lowerInterior r c.atY) (𝓝[>] c.atY) (c.atY = d.A)

private theorem RodEnd.germ {G : ℝ → Matrix (Fin 2) (Fin 2) ℝ} {native : ℝ → GeneralTransfer.M}
    {x : ℝ} {U : Set ℝ} {F : Filter ℝ} {isHorizon : Prop}
    (rod : RodEnd G native x U F isHorizon) (near : ∀ᶠ y in F, y ∈ U) :
    MetricEndpoint (fun y => (G y).det) (fun y => native y 2 2) x F isHorizon :=
  ⟨rod.zero, rod.continuous, near.mono (fun y => rod.reciprocal y),
    fun h => near.mono (fun y => rod.axis h y), fun h => near.mono (fun y => rod.horizon h y)⟩

/-- Necessary part of Lucietti–Tomlinson (2008.12761), Proposition 1,
Theorem 4 and Remark 5, (95)–(96), (106), (119), (124)–(131), (148),
(202) and (207)–(214). Signed native residues follow from the boundary germs. -/
structure NecessaryMatrixForm {Q S : Type*} [TopologicalSpace Q] {project : S → Q}
    {gram : Q → GeneralTransfer.M} (o : OrbitRods project gram) where
  data : GeneralTransfer.Data
  leftVectors : data.leftAxes.map direction = o.rods.leftLabels.map PrimitiveAxis.vector
  rightVectors : data.rightAxes.map direction = o.rods.rightLabels.map PrimitiveAxis.vector
  leftLengths : data.leftAxes.map Rod.length = o.rods.leftAxes.map FiniteAxis.length
  rightLengths : data.rightAxes.map Rod.length = o.rods.rightAxes.map FiniteAxis.length
  horizonLength : data.h = o.rods.horizonLength
  normalAxes : ∀ a ∈ data.axes, Chain.NormalAxis a
  symmetry : ∀ y, y ∉ data.nodes → (infinityForm * forward data.corners y).IsSymm
  openRod : OpenRodMetric data (boundaryBlocks o.chart gram data)

/-- Ordering the nodes places a one-sided neighborhood inside each actual
incident rod. The regular endpoint germs follow from the complete open-rod law. -/
theorem NecessaryMatrixForm.metric {Q S : Type*} [TopologicalSpace Q] {project : S → Q}
    {gram : Q → GeneralTransfer.M} {o : OrbitRods project gram} (m : NecessaryMatrixForm o) :
    NativeMetricBoundary m.data (boundaryBlocks o.chart gram m.data) := by
  have ordered : (m.data.corners.map Corner.atY).Pairwise (· < ·) := by
    rw [nodes_eq]
    apply Chain.increasing_nodes
    intro a ha
    rcases List.mem_append.mp ha with ha | ha
    · exact (m.normalAxes a (List.mem_append_left _ ha)).positive
    · rcases List.mem_cons.mp ha with rfl | ha
      · change 0 < m.data.h
        exact m.horizonLength ▸ o.rods.horizonPositive
      · exact (m.normalAxes a (List.mem_append_right _ ha)).positive
  intro l c r cut
  rw [cut, List.map_append, List.map_cons] at ordered
  obtain ⟨_, after, cross⟩ := List.pairwise_append.mp ordered
  have lower : ∀ᶠ y in 𝓝 c.atY, ∀ b ∈ l, b.atY < y :=
    l.finite_toSet.eventually_all.mpr fun b hb =>
      eventually_gt_nhds (cross b.atY (List.mem_map_of_mem hb) c.atY (.head _))
  have upper : ∀ᶠ y in 𝓝 c.atY, ∀ b ∈ r, y < b.atY :=
    r.finite_toSet.eventually_all.mpr fun b hb =>
      eventually_lt_nhds ((List.pairwise_cons.mp after).1 b.atY (List.mem_map_of_mem hb))
  obtain ⟨a, b⟩ := m.openRod l c r cut
  exact ⟨a.germ (Filter.Eventually.and (self_mem_nhdsWithin (s := Set.Iio c.atY))
      (lower.filter_mono nhdsWithin_le_nhds)),
    b.germ (Filter.Eventually.and (self_mem_nhdsWithin (s := Set.Ioi c.atY))
      (upper.filter_mono nhdsWithin_le_nhds))⟩

/-- Hollands–Yazadjiev (0707.2775), Proposition 2, Remarks 1–2 and (35).
A lens presentation of the section has finite fundamental group of order p. -/
def LensIndexIdentification (S : Type*) [TopologicalSpace S] (r : RodDiagram) : Prop :=
  ∀ (p : ℕ) [NeZero p] (q : ℤ), p.Coprime q.natAbs →
    Nonempty (S ≃ₜ HorizonLens.Space p q) → p = r.index

private theorem last_direction (a : GeneralTransfer.R) (xs : List GeneralTransfer.R) :
    direction (Chain.lastRod a xs) = (xs.map direction).getLastD (direction a) := by
  induction xs generalizing a with
  | nil => rfl
  | cons b xs ih => simpa only [Chain.lastRod, List.map_cons, List.getLastD_cons] using ih b

/-- The native real index reads the integral determinant in the same lattice. -/
theorem NecessaryMatrixForm.index_eq {Q S : Type*} [TopologicalSpace Q] {project : S → Q}
    {gram : Q → GeneralTransfer.M} {o : OrbitRods project gram} (m : NecessaryMatrixForm o) :
    m.data.index = (o.rods.index : ℝ) := by
  have left : direction m.data.leftNeighbor = o.rods.leftNeighbor.vector := by
    change direction (Chain.lastRod m.data.L m.data.leftAxes) = _
    rw [last_direction, m.leftVectors]
    have exterior : direction m.data.L = leftExterior.vector := by
      simp [direction, GeneralTransfer.Data.L, leftRod, leftExterior, PrimitiveAxis.vector]
    rw [exterior]
    exact List.getLastD_map
  have right : direction m.data.rightNeighbor = o.rods.rightNeighbor.vector := by
    have atHead : direction m.data.rightNeighbor =
        (m.data.rightAxes.map direction).headD (direction m.data.right) := by
      unfold GeneralTransfer.Data.rightNeighbor
      cases m.data.rightAxes <;> rfl
    rw [atHead, m.rightVectors]
    have exterior : direction m.data.right = rightExterior.vector := by
      simp [direction, GeneralTransfer.Data.right, rightExterior, PrimitiveAxis.vector]
    rw [exterior]
    exact List.headD_map
  have h := index_eq_int m.data _ _ _ _ left right
  simpa only [RodDiagram.index, PrimitiveAxis.determinant, Nat.cast_natAbs] using h

end PublishedGeometry
open PublishedGeometry

/-- Four external geometric inputs for *one* section and orbit-space metric.
The normalized Gram matrix uses g/α, √α times the stationary field and the
unchanged primitive angular fields, with α = 8M/(3π) > 0. -/
structure PublishedGeometricInputs {Q S : Type*} [TopologicalSpace Q] [TopologicalSpace S]
    (project : S → Q) (gram : Q → GeneralTransfer.M) where
  /-- Hollands–Yazadjiev (0812.3036), §2 (a)–(d), Theorem 4 and (32), (56)–(59):
  complete stationary flow, ordinary flat end, effective biaxial action, globally hyperbolic
  exterior and the asymptotically flat acausal slice with compact connected nondegenerate
  horizon boundary yield the Weyl half-plane and primitive interval structure at D=5. -/
  orbitRods : OrbitRods project gram
  /-- Lucietti–Tomlinson (2008.12761), §2.1, Proposition 1, Theorem 4 and Remark 5,
  (124)–(131), (202), (207)–(214): the stationary biaxial vacuum equations, normalized
  exterior end, regular open axes and horizon give spectral symmetry, the metric block
  as the negative Schur complement, its signed reciprocal determinant and continuous endpoint vanishing for these rods, in positive-mass units. -/
  matrixForm : NecessaryMatrixForm orbitRods
  /-- Lucietti–Tomlinson (2008.12761), §2.2.1 (27)–(30), App. B.1 (286)–(287):
  the two smooth incident primitive axes have unit conical parameters and the same stationary
  norm, giving both squared Weyl slopes at their ordinary corner. -/
  smoothCorners : SmoothCornerSlopes matrixForm.data (boundaryBlocks orbitRods.chart gram matrixForm.data)
  /-- Hollands–Yazadjiev (0707.2775), Proposition 2, Remarks 1–2 and (35):
  on the connected horizon section the primitive endpoint circles determine the lens order.
  Exceptional finite isotropy is excluded by Theorem 4 of 0812.3036 under the orbit hypotheses. -/
  horizonTopology : LensIndexIdentification S orbitRods.rods

variable {Q S : Type*} [TopologicalSpace Q] [TopologicalSpace S] {project : S → Q}
  {gram : Q → GeneralTransfer.M}

theorem published_horizon_index (inputs : PublishedGeometricInputs project gram) :
    inputs.orbitRods.rods.index ≤ 1 := by
  let m := inputs.matrixForm
  have h := geometric_horizon_index m.data _ (m.horizonLength ▸ inputs.orbitRods.rods.horizonPositive)
    m.normalAxes m.symmetry m.metric inputs.smoothCorners
  rw [m.index_eq] at h
  exact_mod_cast h

/-- With no finite axes, the two exterior generators meet the horizon. This
geometric case uses the orbit and topology inputs alone. -/
theorem noLens_no_finite_axes (o : OrbitRods project gram) (topology : LensIndexIdentification S o.rods)
    (left : o.rods.leftAxes = []) (right : o.rods.rightAxes = []) : Spacetime.NoLensTopology S := by
  have indexOne : o.rods.index = 1 := by
    norm_num [RodDiagram.index, RodDiagram.leftNeighbor, RodDiagram.rightNeighbor,
      RodDiagram.leftLabels, RodDiagram.rightLabels, left, right, leftExterior, rightExterior,
      PrimitiveAxis.determinant]
  intro p hp two q coprime homeo
  have eqIndex := topology p q coprime homeo
  omega

/-- No homeomorphism of the given section to any coprime lens of index at least two. -/
theorem noLens_of_published_inputs (inputs : PublishedGeometricInputs project gram) :
    Spacetime.NoLensTopology S := by
  intro p hp two q coprime homeo
  have eqIndex := inputs.horizonTopology p q coprime homeo
  have bound := published_horizon_index inputs
  omega

#print axioms PublishedGeometry.NecessaryMatrixForm.metric
#print axioms PublishedGeometry.NecessaryMatrixForm.index_eq
#print axioms published_horizon_index
#print axioms noLens_no_finite_axes
#print axioms noLens_of_published_inputs

end
end VacuumBlackHoles
