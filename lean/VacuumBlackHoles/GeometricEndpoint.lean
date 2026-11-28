import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! Finite endpoint residues in doubled spectral coordinate `y = 2z`.
The determinant sign, its vanishing limit and its reciprocal on the rod
are the geometric inputs to the scalar argument. -/
namespace VacuumBlackHoles.GeometricEndpoint

open Filter
open scoped Topology

/-- At most a simple pole, with Weyl-coordinate residue `r` possibly zero. -/
def SimplePole (K : ℝ → ℝ) (Z r : ℝ) : Prop :=
  ∃ G : ℝ → ℝ, ContinuousAt G Z ∧
    ∀ᶠ y in 𝓝[≠] Z, K y = (2 * r) / (y - Z) + G y

theorem simplePole_of_differentiable {K f : ℝ → ℝ} {Z r : ℝ}
    (diff : DifferentiableAt ℝ f Z) (coeff : f Z = 2 * r)
    (fact : ∀ᶠ y in 𝓝[≠] Z, K y = f y / (y - Z)) : SimplePole K Z r := by
  refine ⟨dslope f Z, continuousAt_dslope_same.mpr diff, ?_⟩
  filter_upwards [fact, dslope_eventuallyEq_slope_nhdsNE (a := Z) f] with y hy hs
  rw [hy, hs, slope_def_field, ← coeff, ← add_div]
  simp

/-- The quotient uses the actual Weyl displacement `z - z_c = (y - Z)/2`.
The continuously extended determinant has endpoint value zero. -/
def WeylSlope (q : ℝ → ℝ) (Z : ℝ) (side : Filter ℝ) (s : ℝ) : Prop :=
  Tendsto (fun y => q y / ((y - Z) / 2)) side (𝓝 s)

theorem nonzero_and_slope {K q : ℝ → ℝ} {Z r : ℝ} {side : Filter ℝ}
    [side.NeBot] (punct : side ≤ 𝓝[≠] Z) (pole : SimplePole K Z r)
    (vanish : Tendsto q side (𝓝 0))
    (recip : ∀ᶠ y in side, q y = -1 / K y)
    (sign : ∀ᶠ y in side, q y ≠ 0) :
    r ≠ 0 ∧ WeylSlope q Z side (-1 / r) := by
  obtain ⟨G, cont, expansion⟩ := pole
  have expSide := expansion.filter_mono punct
  have near : side ≤ 𝓝 Z := punct.trans nhdsWithin_le_nhds
  have gLim := cont.tendsto.mono_left near
  have nonzeroK : ∀ᶠ y in side, K y ≠ 0 := by
    filter_upwards [recip, sign] with y hy hq hz
    exact hq (by simp [hy, hz])
  have prod : ∀ᶠ y in side, q y * K y = -1 := by
    filter_upwards [recip, nonzeroK] with y hy hK
    rw [hy, div_mul_cancel₀ _ hK]
  have hr : r ≠ 0 := by
    rintro rfl
    have kLim : Tendsto K side (𝓝 (G Z)) :=
      gLim.congr' (expSide.mono fun y hy => by simpa using hy.symm)
    have h := tendsto_nhds_unique_of_eventuallyEq (vanish.mul kLim)
      (tendsto_const_nhds (x := (-1 : ℝ))) prod
    norm_num at h
  have dy : Tendsto (fun y => y - Z) side (𝓝 0) := by
    simpa using (tendsto_id.mono_left near).sub (tendsto_const_nhds (x := Z))
  have den : Tendsto (fun y => 2 * r + (y - Z) * G y) side (𝓝 (2 * r)) := by
    simpa using (tendsto_const_nhds (x := 2 * r)).add (dy.mul gLim)
  have quotient := (tendsto_const_nhds (x := (-2 : ℝ))).div den (mul_ne_zero (by norm_num) hr)
  have diff : ∀ᶠ y in side, y ≠ Z :=
    punct (self_mem_nhdsWithin : {Z}ᶜ ∈ 𝓝[≠] Z)
  refine ⟨hr, ?_⟩
  unfold WeylSlope
  convert quotient.congr' ?_ using 2
  · ring
  · filter_upwards [diff, expSide, nonzeroK, prod] with y hy hk hK hp
    have hdy := sub_ne_zero.mpr hy
    have cleared : K y * (y - Z) = 2 * r + (y - Z) * G y := by
      rw [hk, add_mul, div_mul_cancel₀ _ hdy, mul_comm (G y)]
    change -2 / (2 * r + (y - Z) * G y) = q y / ((y - Z) / 2)
    rw [← cleared]
    field_simp [hK, hdy]
    linarith

private theorem residue_neg {r : ℝ} (hr : r ≠ 0) (hs : 0 ≤ -1 / r) : r < 0 := by
  by_contra! h
  exact (not_lt_of_ge hs) (div_neg_of_neg_of_pos (by norm_num) (lt_of_le_of_ne h hr.symm))

private theorem residue_pos {r : ℝ} (hr : r ≠ 0) (hs : -1 / r ≤ 0) : 0 < r := by
  by_contra! h
  exact (not_lt_of_ge hs) (div_pos_of_neg_of_neg (by norm_num) (lt_of_le_of_ne h hr))

theorem upperAxis {K q : ℝ → ℝ} {Z r : ℝ} (pole : SimplePole K Z r)
    (vanish : Tendsto q (𝓝[<] Z) (𝓝 0))
    (recip : ∀ᶠ y in 𝓝[<] Z, q y = -1 / K y)
    (sign : ∀ᶠ y in 𝓝[<] Z, q y < 0) : r < 0 ∧ WeylSlope q Z (𝓝[<] Z) (-1 / r) := by
  obtain ⟨hr, slope⟩ := nonzero_and_slope (nhdsLT_le_nhdsNE Z) pole vanish recip
    (sign.mono fun _ h => h.ne)
  refine ⟨residue_neg hr (ge_of_tendsto slope ?_), slope⟩
  filter_upwards [sign, self_mem_nhdsWithin (s := Set.Iio Z)] with y hq hy
  exact (div_pos_of_neg_of_neg hq (div_neg_of_neg_of_pos (sub_neg.mpr hy) (by norm_num))).le

theorem lowerAxis {K q : ℝ → ℝ} {Z r : ℝ} (pole : SimplePole K Z r)
    (vanish : Tendsto q (𝓝[>] Z) (𝓝 0))
    (recip : ∀ᶠ y in 𝓝[>] Z, q y = -1 / K y)
    (sign : ∀ᶠ y in 𝓝[>] Z, q y < 0) : 0 < r ∧ WeylSlope q Z (𝓝[>] Z) (-1 / r) := by
  obtain ⟨hr, slope⟩ := nonzero_and_slope (nhdsGT_le_nhdsNE Z) pole vanish recip
    (sign.mono fun _ h => h.ne)
  refine ⟨residue_pos hr (le_of_tendsto slope ?_), slope⟩
  filter_upwards [sign, self_mem_nhdsWithin (s := Set.Ioi Z)] with y hq hy
  exact (div_neg_of_neg_of_pos hq (div_pos (sub_pos.mpr hy) (by norm_num))).le

theorem upperHorizon {K q : ℝ → ℝ} {Z r : ℝ} (pole : SimplePole K Z r)
    (vanish : Tendsto q (𝓝[<] Z) (𝓝 0))
    (recip : ∀ᶠ y in 𝓝[<] Z, q y = -1 / K y)
    (sign : ∀ᶠ y in 𝓝[<] Z, 0 < q y) : 0 < r ∧ WeylSlope q Z (𝓝[<] Z) (-1 / r) := by
  obtain ⟨hr, slope⟩ := nonzero_and_slope (nhdsLT_le_nhdsNE Z) pole vanish recip
    (sign.mono fun _ h => h.ne')
  refine ⟨residue_pos hr (le_of_tendsto slope ?_), slope⟩
  filter_upwards [sign, self_mem_nhdsWithin (s := Set.Iio Z)] with y hq hy
  exact (div_neg_of_pos_of_neg hq (div_neg_of_neg_of_pos (sub_neg.mpr hy) (by norm_num))).le

theorem lowerHorizon {K q : ℝ → ℝ} {Z r : ℝ} (pole : SimplePole K Z r)
    (vanish : Tendsto q (𝓝[>] Z) (𝓝 0))
    (recip : ∀ᶠ y in 𝓝[>] Z, q y = -1 / K y)
    (sign : ∀ᶠ y in 𝓝[>] Z, 0 < q y) : r < 0 ∧ WeylSlope q Z (𝓝[>] Z) (-1 / r) := by
  obtain ⟨hr, slope⟩ := nonzero_and_slope (nhdsGT_le_nhdsNE Z) pole vanish recip
    (sign.mono fun _ h => h.ne')
  refine ⟨residue_neg hr (ge_of_tendsto slope ?_), slope⟩
  filter_upwards [sign, self_mem_nhdsWithin (s := Set.Ioi Z)] with y hq hy
  exact (div_pos hq (div_pos (sub_pos.mpr hy) (by norm_num))).le

/-- Two unit conical factors and the two smooth axis endpoint equations
give the ordinary-corner residue matching. Limits identify the two geometric
slopes with the derivatives calculated from the incident native poles. -/
theorem axisCorner_matching {qI qJ : ℝ → ℝ} {Z rI rJ sI sJ g cI cJ : ℝ}
    (hI : rI < 0) (hJ : 0 < rJ)
    (resI : WeylSlope qI Z (𝓝[<] Z) (-1 / rI))
    (resJ : WeylSlope qJ Z (𝓝[>] Z) (-1 / rJ))
    (geomI : WeylSlope qI Z (𝓝[<] Z) sI) (geomJ : WeylSlope qJ Z (𝓝[>] Z) sJ)
    (eqI : sI ^ 2 = -4 * g * cI ^ 2) (eqJ : sJ ^ 2 = -4 * g * cJ ^ 2)
    (unitI : cI = 1) (unitJ : cJ = 1) : rI + rJ = 0 := by
  obtain rfl := tendsto_nhds_unique resI geomI
  obtain rfl := tendsto_nhds_unique resJ geomJ
  rw [unitI] at eqI
  rw [unitJ] at eqJ
  have squares := eqI.trans eqJ.symm
  have opposite : -1 / rI = -(-1 / rJ) := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp squares with he | he
    · have pos := div_pos_of_neg_of_neg (show (-1 : ℝ) < 0 by norm_num) hI
      have neg := div_neg_of_neg_of_pos (show (-1 : ℝ) < 0 by norm_num) hJ
      linarith
    · exact he
  field_simp [hI.ne, hJ.ne'] at opposite
  linarith

#print axioms simplePole_of_differentiable
#print axioms nonzero_and_slope
#print axioms upperAxis
#print axioms lowerAxis
#print axioms upperHorizon
#print axioms lowerHorizon
#print axioms axisCorner_matching

end VacuumBlackHoles.GeometricEndpoint
