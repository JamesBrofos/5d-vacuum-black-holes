import VacuumBlackHoles.SpacetimeCausality
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! An ordinary five-dimensional asymptotically flat end and the stationary
biaxial action in an asymptotic frame. All chart conditions apply at the end. -/
namespace VacuumBlackHoles.Spacetime
open Set Filter
open scoped Manifold ContDiff Topology
noncomputable section
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Model M] [IsManifold I ∞ M]

def spatialRadius (y : Model) : ℝ := Real.sqrt (∑ j : Fin 4, (y j.succ) ^ 2)

def endBasis (e : OpenPartialHomeomorph M Model) (y : Model) (j : Fin 5) :
    TangentSpace I (e.symm y) :=
  (mfderiv I I e.symm y) (Pi.single j (1 : ℝ) : Model)

def endComponent (g : LorentzMetric M) (e : OpenPartialHomeomorph M Model)
    (i j : Fin 5) (y : Model) := g.form (e.symm y) (endBasis e y i) (endBasis e y j)

def flatComponent (i j : Fin 5) : ℝ := if i = j then (if i = 0 then -1 else 1) else 0

/-- The falloff in HY §2 (1), including derivatives of every order. The
asymptotic spatial chart covers the complement of a ball in ℝ⁴. -/
structure FlatEnd (g : LorentzMetric M) where
  chart : OpenPartialHomeomorph M Model
  innerRadius : ℝ
  positive_radius : 0 < innerRadius
  target_eq : chart.target = {y | innerRadius < spatialRadius y}
  smooth : ContMDiffOn I I ∞ chart chart.source
  smooth_inv : ContMDiffOn I I ∞ chart.symm chart.target
  exponent : ℝ
  positive_exponent : 0 < exponent
  decay (n : ℕ) (i j : Fin 5) : ∃ C R : ℝ, 0 ≤ C ∧ innerRadius ≤ R ∧
    ∀ y, R < spatialRadius y →
      ‖iteratedFDeriv ℝ n (fun z ↦ endComponent g chart i j z - flatComponent i j) y‖ ≤
        C * (spatialRadius y) ^ (-exponent - n)

theorem FlatEnd.eventually_timelike {g : LorentzMetric M} (E : FlatEnd g) :
    ∃ R : ℝ, E.innerRadius ≤ R ∧
      ∀ y, R < spatialRadius y → endComponent g E.chart 0 0 y < 0 := by
  obtain ⟨C, r, _, hr, bound⟩ := E.decay 0 0 0
  have tends : Tendsto (fun x : ℝ ↦ C * x ^ (-E.exponent)) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := C)).mul (tendsto_rpow_neg_atTop E.positive_exponent)
  obtain ⟨s, hs⟩ := eventually_atTop.mp (tends.eventually_lt_const (by norm_num : (0 : ℝ) < 1))
  refine ⟨max r s, hr.trans (le_max_left ..), ?_⟩
  intro y hy
  have estimate := bound y ((le_max_left ..).trans_lt hy)
  simp [flatComponent, Real.norm_eq_abs] at estimate
  have small := hs (spatialRadius y) ((le_max_right ..).trans hy.le)
  linarith [le_abs_self (endComponent g E.chart 0 0 y + 1)]

/-- Real parameters for the complete time flow and the universal cover
of the angular torus. Angles are in radians. -/
abbrev SymmetryParameters := Fin 3 → ℝ

def standardEndAction (u : SymmetryParameters) (y : Model) : Model :=
  ![y 0 + u 0,
    Real.cos (u 1) * y 1 - Real.sin (u 1) * y 2,
    Real.sin (u 1) * y 1 + Real.cos (u 1) * y 2,
    Real.cos (u 2) * y 3 - Real.sin (u 2) * y 4,
    Real.sin (u 2) * y 3 + Real.cos (u 2) * y 4]

structure StationaryBiaxialEnd (g : LorentzMetric M) (T : TimeOrientation g) (E : FlatEnd g) where
  act : SymmetryParameters → M → M
  zero_act (x : M) : act 0 x = x
  add_act (u v : SymmetryParameters) (x : M) : act (u + v) x = act u (act v x)
  smooth : ContMDiff ((𝓘(ℝ, SymmetryParameters)).prod I) I ∞
    (fun z : SymmetryParameters × M ↦ act z.1 z.2)
  isometry (u : SymmetryParameters) (x : M) (v w : TangentSpace I x) :
    g.form (act u x) (mfderiv I I (act u) x v) (mfderiv I I (act u) x w) = g.form x v w
  kernel_iff (u : SymmetryParameters) : (∀ x, act u x = x) ↔
    u 0 = 0 ∧ ∃ m n : ℤ, u 1 = m * (2 * Real.pi) ∧ u 2 = n * (2 * Real.pi)
  preserves_end (u : SymmetryParameters) : MapsTo (act u) E.chart.source E.chart.source
  at_infinity (u : SymmetryParameters) (x : M) (hx : x ∈ E.chart.source) :
    E.chart (act u x) = standardEndAction u (E.chart x)
  future_at_infinity : ∃ R : ℝ, E.innerRadius ≤ R ∧ ∀ y, R < spatialRadius y →
    g.form (E.chart.symm y) (T.field (E.chart.symm y)) (endBasis E.chart y 0) < 0

/-- No point in the end is fixed by the simultaneous half-turn in both
rotation planes. This still allows the individual circle stabilizers. -/
theorem StationaryBiaxialEnd.half_turn_moves {g : LorentzMetric M} {T : TimeOrientation g}
    {E : FlatEnd g} (A : StationaryBiaxialEnd g T E) (x : M) (hx : x ∈ E.chart.source) :
    A.act ![0, Real.pi, Real.pi] x ≠ x := by
  intro fixed
  have eq := A.at_infinity ![0, Real.pi, Real.pi] x hx
  rw [fixed] at eq
  have spatial (i : Fin 4) : E.chart x i.succ = 0 := by
    have negates : standardEndAction ![0, Real.pi, Real.pi] (E.chart x) i.succ =
        -(E.chart x i.succ) := by
      fin_cases i <;> simp [standardEndAction]
    have hi := congrFun eq i.succ
    rw [negates] at hi
    linarith
  have h := E.chart.map_source hx
  rw [E.target_eq] at h
  change E.innerRadius < spatialRadius (E.chart x) at h
  simp [spatialRadius, spatial] at h
  exact (not_lt_of_ge E.positive_radius.le) h

#print axioms FlatEnd.eventually_timelike
#print axioms StationaryBiaxialEnd.half_turn_moves
end
end VacuumBlackHoles.Spacetime
