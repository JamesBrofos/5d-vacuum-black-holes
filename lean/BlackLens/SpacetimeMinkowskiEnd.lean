import BlackLens.SpacetimeAsymptoticEnd
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-! # The Cartesian stationary biaxial end of Minkowski five-space -/

noncomputable section
namespace BlackLens.Spacetime

open Set
open scoped Manifold ContDiff

private def cartesianExterior : OpenPartialHomeomorph Model Model :=
  OpenPartialHomeomorph.ofSet {y | 1 < spatialRadius y}
    (isOpen_lt continuous_const (by unfold spatialRadius; fun_prop))

private theorem cartesianBasis (y : Model) (i : Fin 5) :
    endBasis cartesianExterior y i = (Pi.single i (1 : ℝ) : Model) := by
  change (mfderiv I I id y) _ = _
  rw [mfderiv_id]
  rfl

private theorem cartesianComponent (i j : Fin 5) (y : Model) :
    endComponent minkowskiMetric cartesianExterior i j y = flatComponent i j := by
  unfold endComponent
  rw [cartesianBasis, cartesianBasis]
  change minkowski (Pi.single i 1) (Pi.single j 1) = _
  by_cases h : i = j
  · subst j
    simp [minkowski, flatComponent, Pi.single_apply, mul_ite]
  · simp [minkowski, flatComponent, Pi.single_apply, mul_ite, h, Ne.symm h]

/-- The identity chart on the cylindrical exterior of the spatial unit ball. -/
def minkowskiEnd : FlatEnd minkowskiMetric where
  chart := cartesianExterior
  innerRadius := 1
  positive_radius := one_pos
  target_eq := rfl
  smooth := contMDiffOn_id
  smooth_inv := contMDiffOn_id
  exponent := 1
  positive_exponent := one_pos
  decay n i j := ⟨0, 1, le_rfl, le_rfl, fun y _ ↦ by simp [cartesianComponent]⟩

/-- The Cartesian time orientation. -/
def minkowskiTimeOrientation : TimeOrientation minkowskiMetric where
  field _ := Pi.single 0 (1 : ℝ)
  continuous := by
    let X : Field Model := fun _ ↦ Pi.single 0 (1 : ℝ)
    have h : ContMDiff I (I.prod I) 1 (fun p ↦ (⟨p, X p⟩ : TangentBundle I Model)) :=
      contMDiff_vectorSpace_iff_contDiff.mpr contDiff_const
    exact h.continuous
  timelike x := by
    change minkowski (Pi.single 0 1) (Pi.single 0 1) < 0
    norm_num [minkowski, Pi.single_apply, mul_ite]

private def spatialRotation (u : SymmetryParameters) : Model →L[ℝ] Model :=
  LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := Model) (F' := Model)
    { toFun := fun v ↦ ![v 0,
        Real.cos (u 1) * v 1 - Real.sin (u 1) * v 2,
        Real.sin (u 1) * v 1 + Real.cos (u 1) * v 2,
        Real.cos (u 2) * v 3 - Real.sin (u 2) * v 4,
        Real.sin (u 2) * v 3 + Real.cos (u 2) * v 4]
      map_add' := by intro x y; ext i; fin_cases i <;> simp <;> ring
      map_smul' := by intro c x; ext i; fin_cases i <;> simp <;> ring }

private theorem action_derivative (u : SymmetryParameters) (x : Model) :
    mfderiv I I (standardEndAction u) x = spatialRotation u := by
  have h : standardEndAction u = fun y ↦ Pi.single 0 (u 0) + spatialRotation u y := by
    funext y i
    fin_cases i <;> simp [standardEndAction, spatialRotation, add_comm]
  rw [mfderiv_eq_fderiv, h, fderiv_const_add, ContinuousLinearMap.fderiv]

private theorem plane_pairing (a x y z w : ℝ) :
    (Real.cos a * x - Real.sin a * y) * (Real.cos a * z - Real.sin a * w) +
    (Real.sin a * x + Real.cos a * y) * (Real.sin a * z + Real.cos a * w) = x * z + y * w := by
  linear_combination (x * z + y * w) * Real.sin_sq_add_cos_sq a

private theorem rotation_pairing (u : SymmetryParameters) (v w : Model) :
    minkowski (spatialRotation u v) (spatialRotation u w) = minkowski v w := by
  simp [minkowski, spatialRotation, Fin.sum_univ_succ]
  linarith only [plane_pairing (u 1) (v 1) (v 2) (w 1) (w 2),
    plane_pairing (u 2) (v 3) (v 4) (w 3) (w 4)]

private theorem action_radius (u : SymmetryParameters) (y : Model) :
    spatialRadius (standardEndAction u y) = spatialRadius y := by
  unfold spatialRadius
  congr 1
  simp [standardEndAction, Fin.sum_univ_succ, pow_two]
  linarith only [plane_pairing (u 1) (y 1) (y 2) (y 1) (y 2),
    plane_pairing (u 2) (y 3) (y 4) (y 3) (y 4)]

private theorem endAction_kernel (u : SymmetryParameters) :
    (∀ x, standardEndAction u x = x) ↔ u 0 = 0 ∧
      ∃ m n : ℤ, u 1 = m * (2 * Real.pi) ∧ u 2 = n * (2 * Real.pi) := by
  constructor
  · intro h
    have ht := congrFun (h 0) 0
    have h1 := congrFun (h (Pi.single 1 1)) 1
    have h2 := congrFun (h (Pi.single 3 1)) 3
    simp [standardEndAction] at ht h1 h2
    obtain ⟨m, hm⟩ := (Real.cos_eq_one_iff _).mp h1
    obtain ⟨n, hn⟩ := (Real.cos_eq_one_iff _).mp h2
    exact ⟨ht, m, n, hm.symm, hn.symm⟩
  · rintro ⟨ht, m, n, hm, hn⟩ x
    have period (k : ℤ) : Real.sin (k * (2 * Real.pi)) = 0 := by
      simpa using Real.sin_int_mul_two_pi_sub 0 k
    ext i
    fin_cases i <;> simp [standardEndAction, ht, hm, hn, period]

/-- Time translations and the two independent spatial rotations realize the full
stationary biaxial end structure, including the kernel on the entire spacetime. -/
def minkowskiStationaryBiaxialEnd :
    StationaryBiaxialEnd minkowskiMetric minkowskiTimeOrientation minkowskiEnd where
  act := standardEndAction
  zero_act x := by ext i; fin_cases i <;> simp [standardEndAction]
  add_act u v x := by
    ext i
    fin_cases i <;> simp [standardEndAction, Real.sin_add, Real.cos_add] <;> ring
  smooth := by
    have h : ContDiff ℝ ∞ (fun z : SymmetryParameters × Model ↦ standardEndAction z.1 z.2) := by
      apply contDiff_pi.mpr
      intro i
      fin_cases i <;> simp [standardEndAction] <;> fun_prop
    exact h.contMDiff.comp (contMDiff_fst.prodMk_space contMDiff_snd)
  isometry u x v w := by
    rw [action_derivative]
    exact rotation_pairing u v w
  kernel_iff := endAction_kernel
  preserves_end u x hx := by
    change 1 < spatialRadius (standardEndAction u x)
    rw [action_radius]
    exact hx
  at_infinity _ _ _ := rfl
  future_at_infinity := ⟨1, le_rfl, fun y _ ↦ by
    change minkowski (Pi.single 0 1) (endBasis cartesianExterior y 0) < 0
    rw [cartesianBasis]
    norm_num [minkowski, Pi.single_apply, mul_ite]⟩

#print axioms minkowskiEnd
#print axioms minkowskiTimeOrientation
#print axioms minkowskiStationaryBiaxialEnd
end BlackLens.Spacetime
