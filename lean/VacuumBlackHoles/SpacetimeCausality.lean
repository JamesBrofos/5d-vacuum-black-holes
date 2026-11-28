import VacuumBlackHoles.SpacetimeVacuum

/-! Causal sets of a selected asymptotic region in the ambient smooth spacetime.
Reachability uses finite concatenations of regular future-directed C¹ segments.
Every segment in a relative causal diamond stays in the specified region. -/
namespace VacuumBlackHoles.Spacetime
open Set Filter
open scoped Manifold ContDiff Topology
noncomputable section

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Model M] [IsManifold I ∞ M]

/-- A continuous timelike field selecting the future cones. This field is
independent of the stationary Killing field. -/
structure TimeOrientation (g : LorentzMetric M) where
  field : Field M
  continuous : Continuous (fun x ↦ (⟨x, field x⟩ : TangentBundle I M))
  timelike (x : M) : g.form x (field x) (field x) < 0

inductive CurveKind
  | timelike
  | causal

def FutureTangent (g : LorentzMetric M) (T : TimeOrientation g) (kind : CurveKind)
    (x : M) (v : TangentSpace I x) : Prop :=
  g.form x (T.field x) v < 0 ∧ match kind with
  | .timelike => g.form x v v < 0
  | .causal => g.form x v v ≤ 0

/-- At the endpoints the derivative is taken within the parameter interval.
The parametrizing map is unrestricted outside the interval. -/
def FutureSegment (g : LorentzMetric M) (T : TimeOrientation g) (kind : CurveKind)
    (U : Set M) (a b : M) : Prop :=
  ∃ γ : ℝ → M, γ 0 = a ∧ γ 1 = b ∧ MapsTo γ (Icc 0 1) U ∧
    ContMDiffOn 𝓘(ℝ, ℝ) I 1 γ (Icc 0 1) ∧
    ∀ t ∈ Icc (0 : ℝ) 1, FutureTangent g T kind (γ t)
      (mfderivWithin 𝓘(ℝ, ℝ) I γ (Icc 0 1) t (1 : ℝ))

def Chronological (g : LorentzMetric M) (T : TimeOrientation g) (U : Set M) (a b : M) :=
  Relation.TransGen (FutureSegment g T .timelike U) a b

/-- The zero-length chain is allowed only for points in U. -/
def Causal (g : LorentzMetric M) (T : TimeOrientation g) (U : Set M) (a b : M) : Prop :=
  a ∈ U ∧ b ∈ U ∧ Relation.ReflTransGen (FutureSegment g T .causal U) a b

private theorem segment_endpoints {g : LorentzMetric M} {T : TimeOrientation g}
    {kind : CurveKind} {U : Set M} {a b : M} (h : FutureSegment g T kind U a b) :
    a ∈ U ∧ b ∈ U := by
  obtain ⟨γ, rfl, rfl, maps, _⟩ := h
  exact ⟨maps (by constructor <;> norm_num), maps (by constructor <;> norm_num)⟩

private theorem causal_segment {g : LorentzMetric M} {T : TimeOrientation g}
    {U : Set M} {a b : M} (h : FutureSegment g T .timelike U a b) :
    FutureSegment g T .causal U a b := by
  obtain ⟨γ, ha, hb, maps, smooth, future⟩ := h
  exact ⟨γ, ha, hb, maps, smooth, fun t ht ↦ ⟨(future t ht).1, (future t ht).2.le⟩⟩

theorem causal_of_chronological {g : LorentzMetric M} {T : TimeOrientation g}
    {U : Set M} {a b : M} (h : Chronological g T U a b) : Causal g T U a b := by
  induction h with
  | single hab => exact ⟨(segment_endpoints hab).1, (segment_endpoints hab).2,
      .single (causal_segment hab)⟩
  | tail _ hbc ih => exact ⟨ih.1, (segment_endpoints hbc).2, ih.2.2.tail (causal_segment hbc)⟩

variable (g : LorentzMetric M) (T : TimeOrientation g)

def chronologicalFuture (endRegion : Set M) : Set M :=
  {x | ∃ a ∈ endRegion, Chronological g T univ a x}

def chronologicalPast (endRegion : Set M) : Set M :=
  {x | ∃ b ∈ endRegion, Chronological g T univ x b}

def causalPast (endRegion : Set M) : Set M :=
  {x | ∃ b ∈ endRegion, Causal g T univ x b}

def outerCommunication (endRegion : Set M) : Set M :=
  chronologicalFuture g T endRegion ∩ chronologicalPast g T endRegion

def futureEventHorizon (endRegion : Set M) : Set M := frontier ((causalPast g T endRegion)ᶜ)

/-- The regular future portion used to locate a horizon cross-section in
the I⁺-regularity hypotheses, distinct from the full ambient frontier. -/
def futureExteriorBoundary (endRegion : Set M) : Set M :=
  frontier (outerCommunication g T endRegion) ∩ chronologicalFuture g T endRegion

theorem outerCommunication_subset_causalPast (endRegion : Set M) :
    outerCommunication g T endRegion ⊆ causalPast g T endRegion := by
  rintro x ⟨_, b, hb, reach⟩
  exact ⟨b, hb, causal_of_chronological reach⟩

theorem isClosed_futureEventHorizon (endRegion : Set M) :
    IsClosed (futureEventHorizon g T endRegion) := isClosed_frontier

/-- Strong causality and compact causal diamonds, both relative to U. -/
def GloballyHyperbolicIn (U : Set M) : Prop :=
  (∀ x ∈ U, ∀ W : Set M, IsOpen W → x ∈ W →
    ∃ V : Set M, x ∈ V ∧ V ⊆ U ∩ W ∧ IsOpen ((Subtype.val : U → M) ⁻¹' V) ∧
      ∀ a ∈ V, ∀ b ∈ V, ∀ y, Causal g T U a y → Causal g T U y b → y ∈ V) ∧
  ∀ a ∈ U, ∀ b ∈ U, IsCompact {y | Causal g T U a y ∧ Causal g T U y b}

def AcausalIn (U S : Set M) : Prop :=
  S ⊆ U ∧ ∀ a ∈ S, ∀ b ∈ S, Causal g T U a b → a = b

#print axioms causal_of_chronological
#print axioms outerCommunication_subset_causalPast
end
end VacuumBlackHoles.Spacetime
