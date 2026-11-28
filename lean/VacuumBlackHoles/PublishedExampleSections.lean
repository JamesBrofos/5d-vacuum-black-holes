import VacuumBlackHoles.PublishedGeometricInputs

/-! Projections of the spherical and ring horizon sections in the two normalized Weyl diagrams. -/

namespace VacuumBlackHoles.PublishedExamples
open PublishedGeometry HorizonLens HorizonSection Set
open scoped NNReal
noncomputable section

def sphereProject (z : Sphere) : HalfPlane := (0, ‖z.val 1‖ ^ 2)

private theorem sphere_norm_sq (z : Sphere) : ‖z.val 0‖ ^ 2 + ‖z.val 1‖ ^ 2 = 1 := by
  have h := mem_sphere_zero_iff_norm.mp z.property
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.sqrt_eq_one] at h
  exact h

theorem sphereProject_range : range sphereProject =
    (fun y : ℝ => ((0 : ℝ≥0), y)) '' Icc 0 1 := by
  ext q
  constructor
  · rintro ⟨z, rfl⟩
    exact ⟨_, ⟨sq_nonneg _, by linarith [sphere_norm_sq z, sq_nonneg ‖z.val 0‖]⟩, rfl⟩
  · rintro ⟨t, ⟨ht, h1⟩, rfl⟩
    let x : Ambient := WithLp.toLp 2 ![(Real.sqrt (1-t) : ℂ), (Real.sqrt t : ℂ)]
    have nx : x ∈ Metric.sphere (0 : Ambient) 1 := by
      rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.sqrt_eq_one]
      simp [x, Complex.norm_real, Real.norm_eq_abs,
        Real.sq_sqrt ht, Real.sq_sqrt (sub_nonneg.mpr h1)]
    refine ⟨⟨x, nx⟩, ?_⟩
    simp [sphereProject, x, Complex.norm_real, Real.norm_eq_abs, Real.sq_sqrt ht]

def ringProject (s : RingSpace) : HalfPlane := (0, 3/14 * (1 + s.2.val 2))

private theorem polar_bounds (v : TwoSphere) : -1 ≤ v.val 2 ∧ v.val 2 ≤ 1 := by
  have h := mem_sphere_zero_iff_norm.mp v.property
  have b := PiLp.norm_apply_le v.val (2 : Fin 3)
  rw [h, Real.norm_eq_abs] at b
  exact abs_le.mp b

theorem ringProject_range : range ringProject =
    (fun y : ℝ => ((0 : ℝ≥0), y)) '' Icc 0 (3/7) := by
  ext q
  constructor
  · rintro ⟨s, rfl⟩
    obtain ⟨lo, hi⟩ := polar_bounds s.2
    exact ⟨_, ⟨by linarith, by linarith⟩, rfl⟩
  · rintro ⟨t, ⟨ht, hi⟩, rfl⟩
    let z := 14*t/3-1
    have lo : -1 ≤ z := by dsimp [z]; linarith
    have up : z ≤ 1 := by dsimp [z]; linarith
    have pos : 0 ≤ 1-z^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr up) (show 0 ≤ z+1 by linarith)]
    let v : Model := WithLp.toLp 2 ![Real.sqrt (1-z^2), 0, z]
    have nv : v ∈ Metric.sphere (0 : Model) 1 := by
      rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Fin.sum_univ_three, Real.sqrt_eq_one]
      simp [v, Real.norm_eq_abs, Real.sq_sqrt pos]
    refine ⟨(1, ⟨v, nv⟩), ?_⟩
    refine Prod.ext ?_ ?_
    · rfl
    change (3:ℝ)/14 * (1+z) = t
    dsimp [z]
    ring

theorem continuous_sphereProject : Continuous sphereProject := by unfold sphereProject; fun_prop
theorem continuous_ringProject : Continuous ringProject := by unfold ringProject; fun_prop

#print axioms sphereProject_range
#print axioms ringProject_range
end
end VacuumBlackHoles.PublishedExamples
