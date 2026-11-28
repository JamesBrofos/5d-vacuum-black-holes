import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic

/-! The derivative of the determinant on a regular polar axis chart.
The argument starts with the induced radial metric of LT (27) and limits
of the Cartesian metric components along a ray to the fixed point. -/
namespace BlackLens
namespace RegularAxisChart
open Filter
open scoped Topology

/-- Physical inward distance on a rod, in the doubled coordinate y.
The side sign is -1 on the left and +1 on the right. -/
noncomputable def distance (side x y : ℝ) : ℝ := side * ((y - x) / 2)

/-- The Cartesian components on one ray and their limits at an ordinary
corner. Here q is the determinant of the stationary/axial block and a is
its stationary entry. In polar coordinates u² is the physical inward
distance, and the axial generator on the positive X-ray is u ∂Y. -/
structure Chart (q a : ℝ → ℝ) (x c side : ℝ) (F : Filter ℝ) where
  timeY : ℝ → ℝ
  yy : ℝ → ℝ
  xx : ℝ → ℝ
  centralSpace : ℝ
  time_limit : Tendsto a F (𝓝 (a x))
  timeY_limit : Tendsto timeY F (𝓝 0)
  yy_limit : Tendsto yy F (𝓝 centralSpace)
  xx_limit : Tendsto xx F (𝓝 centralSpace)
  determinant : ∀ᶠ y in F, q y = distance side x y * (a y * yy y - timeY y ^ 2)
  radial : ∀ᶠ y in F, xx y * q y = -4 * c ^ 2 * distance side x y

/-- LT (29)–(30). The derivative uses the original Weyl coordinate z=y/2.
The factor four occurs in the radial coefficient because z−z_c=±u². -/
theorem physical_slope {q a : ℝ → ℝ} {x c side : ℝ} {F : Filter ℝ} [NeBot F]
    (chart : Chart q a x c side F) (orientation : side ^ 2 = 1)
    (off : ∀ᶠ y in F, y ≠ x) :
    ∃ slope : ℝ, Tendsto (fun y => q y / ((y - x) / 2)) F (𝓝 slope) ∧
      slope ^ 2 = -4 * c ^ 2 * a x := by
  have component := (chart.time_limit.mul chart.yy_limit).sub (chart.timeY_limit.pow 2)
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero] at component
  have unit : side ≠ 0 := by intro hz; simp [hz] at orientation
  have product : ∀ᶠ y in F,
      chart.xx y * (a y * chart.yy y - chart.timeY y ^ 2) = -4 * c ^ 2 := by
    filter_upwards [chart.radial, chart.determinant, off] with y hy hq hne
    have hd : distance side x y ≠ 0 :=
      mul_ne_zero unit (div_ne_zero (sub_ne_zero.mpr hne) (by norm_num))
    rw [hq] at hy
    exact mul_right_cancel₀ hd (by simpa only [mul_left_comm, mul_comm, mul_assoc] using hy)
  have radial_limit := tendsto_nhds_unique (chart.xx_limit.mul component)
    ((tendsto_const_nhds (x := -4 * c ^ 2)).congr' (product.mono fun _ h => h.symm))
  refine ⟨side * (a x * chart.centralSpace), ?_, ?_⟩
  · apply (tendsto_const_nhds.mul component).congr'
    filter_upwards [chart.determinant, off] with y hy hne
    rw [hy, distance]
    field_simp [sub_ne_zero.mpr hne]
  · change chart.centralSpace * (a x * chart.centralSpace) = -4 * c ^ 2 at radial_limit
    calc
      (side * (a x * chart.centralSpace)) ^ 2 =
        side ^ 2 * a x * (chart.centralSpace * (a x * chart.centralSpace)) := by ring
      _ = -4 * c ^ 2 * a x := by rw [orientation, radial_limit]; ring

#print axioms physical_slope
end RegularAxisChart
end BlackLens
