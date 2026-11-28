import VacuumBlackHoles.GeometricEndpoint
import VacuumBlackHoles.GeneralRegularSymmetry
import VacuumBlackHoles.GeneralSingleHorizon
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Inv

/-! The original native matrix and the endpoint determinants of the adapted Killing
blocks. The index theorem uses only the one-sided germs of the boundary solution. -/
namespace VacuumBlackHoles.GeneralTransfer
noncomputable section
open SameSide Matrix Filter
open scoped Topology Matrix

abbrev RodMetricBlocks := ℕ → ℝ → Matrix (Fin 2) (Fin 2) ℝ

def rodDet (G : RodMetricBlocks) (i : ℕ) (y : ℝ) : ℝ := (G i y).det

/-- Last diagonal entry of the matrix adapted to this rod, with its actual
prefix of inverse transitions and suffix of forward transitions. -/
def nativeEntry (l r : List K) (a : R) (y : ℝ) : ℝ := mixed l r a a y 2 2

/-- Determinant of the boundary block at one finite endpoint and its germ
inside the rod. The two signature implications distinguish axis and horizon. -/
structure MetricEndpoint (q entry : ℝ → ℝ) (x : ℝ) (F : Filter ℝ)
    (isHorizon : Prop) : Prop where
  zero : q x = 0
  continuous : Tendsto q F (𝓝 (q x))
  reciprocal : ∀ᶠ y in F, q y = -1 / entry y
  axis : ¬ isHorizon → ∀ᶠ y in F, q y < 0
  horizon : isHorizon → ∀ᶠ y in F, 0 < q y

/-- The same indexed 2×2 block is used at both ends of each finite rod. -/
def NativeMetricBoundary (d : Data) (G : RodMetricBlocks) : Prop :=
  ∀ l c r, d.corners = l ++ c :: r →
    MetricEndpoint (rodDet G l.length) (nativeEntry l (c::r) c.left)
      c.atY (𝓝[<] c.atY) (c.atY = d.B) ∧
    MetricEndpoint (rodDet G (l.length + 1)) (nativeEntry (l++[c]) r c.right)
      c.atY (𝓝[>] c.atY) (c.atY = d.A)

/-- The physical Weyl slope on one primitive regular axis, in mass units
with doubled spectral coordinate y. -/
def UnitAxisSlope (G : RodMetricBlocks) (i : ℕ) (x : ℝ) (F : Filter ℝ) : Prop :=
  ∃ s : ℝ, Tendsto (fun y => rodDet G i y / ((y-x)/2)) F (𝓝 s) ∧
    s^2 = -4 * G i x 0 0

def SmoothCornerSlopes (d : Data) (G : RodMetricBlocks) : Prop :=
  ∀ l c r, d.corners = l ++ c :: r → c.atY ≠ d.A → c.atY ≠ d.B →
    G l.length c.atY 0 0 = G (l.length + 1) c.atY 0 0 ∧
    UnitAxisSlope G l.length c.atY (𝓝[<] c.atY) ∧
    UnitAxisSlope G (l.length + 1) c.atY (𝓝[>] c.atY)

private theorem poleFactors_diff (xs : List K) (x : ℝ) :
    DifferentiableAt ℝ (poleFactors xs) x := by
  induction xs with
  | nil => exact differentiableAt_const _
  | cons c xs ih => exact (differentiableAt_id.sub (differentiableAt_const _)).mul ih

/-- Distinctness follows from the rod lengths before any residue signs
have been established. -/
theorem otherFactors_ne (d : Data) (h : 0 < d.h)
    (axes : ∀ a∈d.axes, Chain.NormalAxis a) (l : List K) (c : K) (r : List K)
    (cut : d.corners = l ++ c :: r) : poleFactors (l++r) c.atY ≠ 0 := by
  have positive : ∀ a∈d.finite, 0 < a.length := by
    intro a ha
    rcases List.mem_append.mp ha with ha | ha
    · exact (axes a (List.mem_append_left _ ha)).positive
    · rcases List.mem_cons.mp ha with rfl | ha
      · exact h
      · exact (axes a (List.mem_append_right _ ha)).positive
  have ordered : (d.corners.map Corner.atY).Pairwise (· < ·) := by
    rw [nodes_eq]
    exact Chain.increasing_nodes _ _ positive
  have nd := ordered.imp (fun lt => ne_of_lt lt)
  rw [cut, List.map_append, List.map_cons] at nd
  obtain ⟨_,right,cross⟩ := List.nodup_append.mp nd
  apply Chain.poleFactors_ne
  rw [List.map_append, List.mem_append, not_or]
  exact ⟨fun hx => cross _ hx _ (.head _) rfl, (List.nodup_cons.mp right).1⟩

/-- Exact scalar factorization of the native matrix. The numerator of the
possible simple pole is differentiable across the chosen node, even when
its value there vanishes. -/
theorem native_entry_factor (l r other : List K) (a : R) (x : ℝ)
    (nz : poleFactors other x ≠ 0)
    (factor : ∀ y, poleFactors (l++r) y = (y-x)*poleFactors other y) :
    ∃ f : ℝ → ℝ, DifferentiableAt ℝ f x ∧
      f x = 2 * (numerator l r a x 2 2 / (2 * poleFactors other x)) ∧
      ∀ y, nativeEntry l r a y = f y / (y-x) := by
  let P := polyMixed l r a a 2 2
  let f := fun y => P.eval y / poleFactors other y
  refine ⟨f, P.differentiableAt.div (poleFactors_diff other x) nz, ?_, ?_⟩
  · change (polyMixed l r a a 2 2).eval x / _ = _
    rw [polyMixed_eval]
    change numerator l r a x 2 2 / _ = _
    field_simp [nz]
  · intro y
    rw [nativeEntry, mixed_diagonal, factor]
    change _ = (polyMixed l r a a 2 2).eval y / _ / _
    rw [polyMixed_eval]
    change ((y-x)*poleFactors other y)⁻¹ * numerator l r a y 2 2 =
      numerator l r a y 2 2 / poleFactors other y / (y-x)
    simp [div_eq_mul_inv, mul_comm, mul_left_comm]

/-- The residues in the raw datum are the coefficients of the actual
incident native entries in physical Weyl units, without a sign assumption. -/
theorem incident_native_poles (l : List K) (c : K) (r : List K)
    (nz : poleFactors (l++r) c.atY ≠ 0) :
    GeometricEndpoint.SimplePole (nativeEntry l (c::r) c.left) c.atY (leftResidue l c r) ∧
    GeometricEndpoint.SimplePole (nativeEntry (l++[c]) r c.right) c.atY (rightResidue l c r) := by
  have full (y : ℝ) : poleFactors (l++c::r) y = (y-c.atY)*poleFactors (l++r) y := by
    simp [poleFactors_append, mul_left_comm]
  obtain ⟨_,diffL,coeffL,eqL⟩ := native_entry_factor l (c::r) (l++r) c.left c.atY nz full
  obtain ⟨_,diffR,coeffR,eqR⟩ := native_entry_factor (l++[c]) r (l++r) c.right c.atY nz
    (by intro y; simpa only [List.append_assoc, List.singleton_append] using full y)
  exact ⟨GeometricEndpoint.simplePole_of_differentiable diffL coeffL (Eventually.of_forall eqL),
    GeometricEndpoint.simplePole_of_differentiable diffR coeffR (Eventually.of_forall eqR)⟩

private theorem MetricEndpoint.vanish {q entry : ℝ → ℝ} {x : ℝ} {F : Filter ℝ} {hor : Prop}
    (m : MetricEndpoint q entry x F hor) : Tendsto q F (𝓝 0) := m.zero ▸ m.continuous

/-- Signs of all physical rod endpoints, from the one-sided determinants
in the published boundary solution and off-node spectral symmetry. -/
theorem signed_of_native_metric (d : Data) (G : RodMetricBlocks) (h : 0 < d.h)
    (axes : ∀ a∈d.axes, Chain.NormalAxis a)
    (symmetry : ∀ y, y ∉ d.nodes → (infinityForm * forward d.corners y).IsSymm)
    (metric : NativeMetricBoundary d G) : Signed d := by
  have poles (l : List K) (c : K) (r : List K) (cut : d.corners = l ++ c :: r) :=
    incident_native_poles l c r (otherFactors_ne d h axes l c r cut)
  have cutA := corners_horizon d
  have cutB : d.corners = (d.firstPart++[d.horizonLower]) ++ d.horizonUpper :: d.lastPart := by
    rw [corners_horizon, afterH_start, List.append_assoc]
    rfl
  have upper := (metric _ _ _ cutB).1
  have lower := (metric _ _ _ cutA).2
  have hu := (GeometricEndpoint.upperHorizon (poles _ _ _ cutB).1 upper.vanish
    upper.reciprocal (upper.horizon rfl)).1
  have hl := (GeometricEndpoint.lowerHorizon (poles _ _ _ cutA).2 lower.vanish
    lower.reciprocal (lower.horizon rfl)).1
  refine ⟨h, axes, (cleared_symmetry_iff_regular d).mpr symmetry, mul_pos (by norm_num) hu,
    mul_pos_of_neg_of_neg (by norm_num) hl, ?_, ?_⟩
  · intro l c r cut hb
    have m := (metric l c r cut).1
    exact (GeometricEndpoint.upperAxis (poles _ _ _ cut).1 m.vanish m.reciprocal (m.axis hb)).1
  · intro l c r cut ha
    have m := (metric l c r cut).2
    exact (GeometricEndpoint.lowerAxis (poles _ _ _ cut).2 m.vanish m.reciprocal (m.axis ha)).1

/-- Unit regularity on both incident primitives gives the balance equality
at every ordinary axis corner, including the two exterior rods. -/
theorem balanced_of_native_metric (d : Data) (G : RodMetricBlocks) (h : 0 < d.h)
    (axes : ∀ a∈d.axes, Chain.NormalAxis a) (metric : NativeMetricBoundary d G)
    (smooth : SmoothCornerSlopes d G) : d.Balanced := by
  intro l c r cut ha hb
  obtain ⟨mL,mR⟩ := metric l c r cut
  obtain ⟨pL,pR⟩ := incident_native_poles l c r (otherFactors_ne d h axes l c r cut)
  obtain ⟨hL,limL⟩ := GeometricEndpoint.upperAxis pL mL.vanish mL.reciprocal (mL.axis hb)
  obtain ⟨hR,limR⟩ := GeometricEndpoint.lowerAxis pR mR.vanish mR.reciprocal (mR.axis ha)
  obtain ⟨stationary,⟨sL,slopeL,sqL⟩,⟨sR,slopeR,sqR⟩⟩ := smooth l c r cut ha hb
  exact GeometricEndpoint.axisCorner_matching hL hR limL limR slopeL slopeR
    (g := G l.length c.atY 0 0) (cI := 1) (cJ := 1)
    (by simpa using sqL) (by simpa [stationary] using sqR) rfl rfl

/-- The absolute wedge of the two horizon neighbors is at most one for the
original rod data of a boundary solution with regular unit axis corners. -/
theorem geometric_horizon_index (d : Data) (G : RodMetricBlocks) (h : 0 < d.h)
    (axes : ∀ a∈d.axes, Chain.NormalAxis a)
    (symmetry : ∀ y, y ∉ d.nodes → (infinityForm * forward d.corners y).IsSymm)
    (metric : NativeMetricBoundary d G) (smooth : SmoothCornerSlopes d G) : d.index ≤ 1 :=
  balanced_horizon_index d (signed_of_native_metric d G h axes symmetry metric)
    (balanced_of_native_metric d G h axes metric smooth)

#print axioms native_entry_factor
#print axioms incident_native_poles
#print axioms signed_of_native_metric
#print axioms balanced_of_native_metric
#print axioms geometric_horizon_index
end
end VacuumBlackHoles.GeneralTransfer
