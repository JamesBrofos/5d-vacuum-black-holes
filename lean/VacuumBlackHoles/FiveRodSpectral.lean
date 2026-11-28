import VacuumBlackHoles.FiveRodSliceBridge
import VacuumBlackHoles.FiveRodReductionEndpoints

/-! The twelve skew entries used by the slice theorem follow from symmetry of
the original spectral matrix at all nonpole spectral parameters. -/

namespace VacuumBlackHoles.FiveRod
noncomputable section
open Filter Matrix
open scoped Topology Matrix

def spectral (n : ℝ) (p : Data) (x : ℝ) : Mat :=
  FourRod.infinityMatrix * (transfer n p .LH x false * transfer n p .HD x false *
    transfer n p .DE x false * transfer n p .ER x false)

def SymmetricData (n : ℝ) (p : Data) : Prop :=
  ∀ x : ℝ, (∀ i, x-endpoint p i ≠ 0) → (spectral n p x).IsSymm

theorem spectral_fraction (n : ℝ) (p : Data) {x : ℝ} (hx : ∀ i, x-endpoint p i ≠ 0) :
    spectral n p x = (den p x)⁻¹ • spectralNumerator n p x := by
  simp only [spectral, spectralNumerator, transfer_eq _ _ _ (hx _), Matrix.smul_mul,
    Matrix.mul_smul, smul_smul, den, _root_.mul_inv_rev]

private theorem spectralNumerator_left (n : ℝ) (p : Data) (x : ℝ) (a b : Fin 3) :
    spectralNumerator n p x a b = -(FourRod.infinityMatrix a a * FourRod.infinityMatrix b b) *
      numerator n p .L x b a := by
  let Q := cleared n p .LH x false * cleared n p .HD x false *
    cleared n p .DE x false * cleared n p .ER x false
  change (FourRod.infinityMatrix * Q) a b = _ * (basisInv n p .L *
    (-FourRod.infinityMatrix * Qᵀ) * (basisInv n p .L)ᵀ) b a
  fin_cases a <;> fin_cases b <;> simp [basisInv, FourRod.basisInv, frame,
    FourRod.infinityMatrix, Matrix.mul_apply, Matrix.vecMul_apply_eq_sum, Fin.sum_univ_three]

theorem skew_of_spectral_symmetry (n : ℝ) (p : Data) (hh : 0 < p.h) (hd : 0 < p.lamD)
    (he : 0 < p.e) (hs : SymmetricData n p) (i : Corner) (a b : Fin 3) :
    skew n p i a b = 0 := by
  have away (j : Corner) : ∀ᶠ x in 𝓝[≠] (endpoint p i), x-endpoint p j ≠ 0 := by
    by_cases ij : i = j
    · subst j
      have hn : ∀ᶠ x in 𝓝[≠] (endpoint p i), x ≠ endpoint p i := self_mem_nhdsWithin
      exact hn.mono fun _ h => sub_ne_zero.mpr h
    · simpa only [sub_ne_zero] using
        (eventually_ne_nhdsWithin (sub_ne_zero.mp (endpoint_distinct p hh hd he i j ij)) :
          ∀ᶠ x in 𝓝[≠] (endpoint p i), x ≠ endpoint p j)
  have eqnear : ∀ᶠ x in 𝓝[≠] (endpoint p i),
      spectralNumerator n p x a b = spectralNumerator n p x b a := by
    filter_upwards [away .LH, away .HD, away .DE, away .ER] with x h1 h2 h3 h4
    have hx (j : Corner) : x - endpoint p j ≠ 0 := by cases j <;> assumption
    have hd0 : den p x ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero h1 h2) h3) h4
    have hab := congrFun (congrFun (hs x hx) b) a
    simpa only [Matrix.transpose_apply, spectral_fraction n p hx, Matrix.smul_apply, smul_eq_mul,
       mul_right_inj' (inv_ne_zero hd0)] using hab
  have cont (r c : Fin 3) : Continuous (fun x => spectralNumerator n p x r c) := by
    simp only [spectralNumerator_left]
    have hn := (continuous_numerator n p .L).matrix_elem c r
    fun_prop
  have H : spectralNumerator n p (endpoint p i) a b = spectralNumerator n p (endpoint p i) b a :=
    tendsto_nhds_unique ((cont a b).continuousAt.continuousWithinAt.tendsto)
      (((cont b a).continuousAt.continuousWithinAt.tendsto).congr' (eqnear.mono fun _ h => h.symm))
  simp [skew,H]

#print axioms skew_of_spectral_symmetry
end
end VacuumBlackHoles.FiveRod
