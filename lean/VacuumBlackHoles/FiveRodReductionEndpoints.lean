import VacuumBlackHoles.FiveRodMatrices
import Mathlib.Topology.Instances.Matrix

/-! Limits of the actual five-rod matrix entries on a punctured endpoint neighborhood. -/

namespace VacuumBlackHoles.FiveRod
noncomputable section
open Filter Matrix
open scoped Topology Matrix

private theorem continuous_cores (b : ℝ × ℝ) :
    Continuous (FourRod.core b) ∧ Continuous (FourRod.adjCore b) := by
  constructor <;> apply continuous_matrix <;> intro i j <;>
    fin_cases i <;> fin_cases j <;>
    simp [FourRod.core, FourRod.adjCore] <;> fun_prop

private theorem continuous_cleared (n : ℝ) (p : Data) (i : Corner) (rev : Bool) :
    Continuous (fun x => cleared n p i x rev) := by
  have hb (a : Rod) (b : ℝ × ℝ) :
      Continuous (fun x => block n p a b (x-endpoint p i)) := by
    exact (continuous_const.mul ((continuous_cores b).1.comp
      (continuous_id.sub continuous_const))).mul continuous_const
  have ha (a : Rod) (b : ℝ × ℝ) :
      Continuous (fun x => adj n p a b (x-endpoint p i)) := by
    exact (continuous_const.mul ((continuous_cores b).2.comp
      (continuous_id.sub continuous_const))).mul continuous_const
  cases rev <;> exact (ha _ _).mul (hb _ _)

theorem continuous_numerator (n : ℝ) (p : Data) (a : Rod) :
    Continuous (numerator n p a) := by
  have hf := fun i => continuous_cleared n p i false
  have hr := fun i => continuous_cleared n p i true
  have inside : Continuous (fun x => product (fun i => cleared n p i x false)
      (fun i => cleared n p i x true) a) := by
    cases a with
    | L =>
      exact continuous_const.mul ((((hf .LH).mul (hf .HD)).mul (hf .DE)).mul
          (hf .ER)).matrix_transpose
    | H =>
      exact ((hr .LH).mul continuous_const).neg.mul
          (((hf .HD).mul (hf .DE)).mul (hf .ER)).matrix_transpose
    | D =>
      exact (((hr .HD).mul (hr .LH)).mul continuous_const).neg.mul
          ((hf .DE).mul (hf .ER)).matrix_transpose
    | E =>
      exact ((((hr .DE).mul (hr .HD)).mul (hr .LH)).mul continuous_const).neg.mul
          (hf .ER).matrix_transpose
    | R =>
      exact (((((hr .ER).mul (hr .DE)).mul (hr .HD)).mul (hr .LH)).mul
          continuous_const).neg
  exact (continuous_const.mul inside).mul continuous_const

private theorem eventually_away (p : Data) (hh : 0 < p.h) (hd : 0 < p.lamD)
    (he : 0 < p.e) (i : Corner) :
    ∀ᶠ x in 𝓝[≠] (endpoint p i), ∀ j, x - endpoint p j ≠ 0 := by
  have hj (j : Corner) : ∀ᶠ x in 𝓝[≠] (endpoint p i), x ≠ endpoint p j := by
    by_cases hji : i = j
    · subst j
      exact self_mem_nhdsWithin
    · exact eventually_ne_nhdsWithin (sub_ne_zero.mp (endpoint_distinct p hh hd he i j hji))
  filter_upwards [hj .LH, hj .HD, hj .DE, hj .ER] with x h1 h2 h3 h4 j
  apply sub_ne_zero.mpr
  cases j <;> assumption

/-- The two incident residues at each of the four junctions are literal
limits after multiplication by k−zᵢ, with x=2k. This includes a zero residue. -/
theorem endpoint_entry_limit (n : ℝ) (p : Data) (hh : 0 < p.h) (hd : 0 < p.lamD)
    (he : 0 < p.e) (a : Rod) (i : Corner) (r c : Fin 3) :
    Tendsto (fun x => (x-endpoint p i)/2 * adaptedF n p a x r c)
      (𝓝[≠] (endpoint p i)) (𝓝 (entry n p a i r c)) := by
  have ho : Continuous (other p i) := by cases i <;> unfold other <;> fun_prop
  have hc : ContinuousAt (fun x => numerator n p a x r c / (2*other p i x))
      (endpoint p i) :=
    ((continuous_numerator n p a).matrix_elem r c).continuousAt.div
      (continuousAt_const.mul ho.continuousAt) (mul_ne_zero (by norm_num) (other_ne p hh hd he i))
  apply (hc.tendsto.mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [eventually_away p hh hd he i] with x hx
  exact (regularized n p a i r c hx).symm

/-- The quotient uses the ordinary spectral matrices off the endpoint.
The last row supplies the finite twist and Ernst potentials in the alternate solution. -/
theorem lower_potential_limit (n : ℝ) (p : Data) (hh : 0 < p.h) (hd : 0 < p.lamD)
    (he : 0 < p.e) (i : Corner) (c : Fin 3) (hp : residue n p (upper i) i ≠ 0) :
    Tendsto (fun x => adaptedF n p (upper i) x 2 c / adaptedF n p (upper i) x 2 2)
      (𝓝[≠] (endpoint p i)) (𝓝 (lowerValue n p i c)) := by
  have lim := (endpoint_entry_limit n p hh hd he (upper i) i 2 c).div
    (endpoint_entry_limit n p hh hd he (upper i) i 2 2) hp
  apply lim.congr'
  filter_upwards [eventually_away p hh hd he i] with x hx
  exact mul_div_mul_left _ _ (div_ne_zero (hx i) (by norm_num))

/-- Vanishing of the two limits on a finite rod is equivalent to the two
off-diagonal rank-one contractions at its lower endpoint. -/
theorem lower_limits_iff (n : ℝ) (p : Data) (hh : 0 < p.h) (hd : 0 < p.lamD)
    (he : 0 < p.e) (i : Corner) (hp : residue n p (upper i) i ≠ 0) :
    (Tendsto (fun x => adaptedF n p (upper i) x 2 0 / adaptedF n p (upper i) x 2 2)
        (𝓝[≠] (endpoint p i)) (𝓝 0) ∧
     Tendsto (fun x => adaptedF n p (upper i) x 2 1 / adaptedF n p (upper i) x 2 2)
        (𝓝[≠] (endpoint p i)) (𝓝 0)) ↔
      gaugeEntry n p i 0 = 0 ∧ gaugeEntry n p i 1 = 0 := by
  rw [← lower_gauge_equations _ _ _ hp]
  have h := fun c => lower_potential_limit n p hh hd he i c hp
  constructor
  · rintro ⟨h0, h1⟩
    exact ⟨tendsto_nhds_unique (h 0) h0, tendsto_nhds_unique (h 1) h1⟩
  · rintro ⟨h0, h1⟩
    exact ⟨h0 ▸ h 0, h1 ▸ h 1⟩

#print axioms endpoint_entry_limit
#print axioms lower_potential_limit
#print axioms lower_limits_iff

end
end VacuumBlackHoles.FiveRod
