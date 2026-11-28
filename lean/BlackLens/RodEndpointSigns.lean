import BlackLens.RodData
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Pow

/-! Strict endpoint signs from open-rod signature and vanishing determinants. -/

namespace BlackLens.FourRod
noncomputable section
open Filter Set Matrix Topology

/-- An endpoint counted separately for each of its two incident rods. -/
inductive Incidence | fromLeft (i : Junction) | fromRight (i : Junction)

def Incidence.junction : Incidence → Junction | .fromLeft i | .fromRight i => i
def Incidence.rod : Incidence → Rod | .fromLeft i => lower i | .fromRight i => upper i

def Incidence.inward (p : Params) : Incidence → Filter ℝ
  | .fromLeft i => 𝓝[<] (endpoint p i)
  | .fromRight i => 𝓝[>] (endpoint p i)

instance (p : Params) (t : Incidence) : (t.inward p).NeBot := by
  cases t <;> unfold Incidence.inward <;> infer_instance

/-- Axis entries are positive and the adapted horizon-generator entry is negative. -/
def OpenSignature (n : ℝ) (p : Params) : Prop :=
  ∀ a x, OnRod p a x → if a = .horizon then adaptedF n p a x 2 2 < 0
    else 0 < adaptedF n p a x 2 2

/-- The determinant expression in 2020 Theorem 4. It is used only on the open rod. -/
def rodDet (n : ℝ) (p : Params) (a : Rod) (x : ℝ) : ℝ :=
  -1 / adaptedF n p a x 2 2

def EndsDegenerate (n : ℝ) (p : Params) : Prop :=
  ∀ t : Incidence, Tendsto (rodDet n p t.rod) (t.inward p) (𝓝 0)

def GenuinePoles (n : ℝ) (p : Params) : Prop :=
  ∀ t : Incidence, numerator n p t.rod (endpoint p t.junction) 2 2 ≠ 0

private theorem inward_le_punctured (p : Params) (t : Incidence) :
    t.inward p ≤ 𝓝[≠] (endpoint p t.junction) := by
  cases t with
  | fromLeft i => exact nhdsLT_le_nhdsNE _
  | fromRight i => exact nhdsGT_le_nhdsNE _

private theorem inward_le_nhds (p : Params) (t : Incidence) :
    t.inward p ≤ 𝓝 (endpoint p t.junction) :=
  (inward_le_punctured p t).trans nhdsWithin_le_nhds

private theorem eventually_on_rod (p : Params) (hh : 0 < lamH p) (hd : 0 < p.lamD) (t : Incidence) :
    ∀ᶠ x in t.inward p, OnRod p t.rod x := by
  have he : lamH p < lamH p + p.lamD := by linarith
  cases t with
  | fromLeft i =>
    cases i with
    | first => exact self_mem_nhdsWithin
    | second => exact Filter.Eventually.and (mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hh)) self_mem_nhdsWithin
    | third => exact Filter.Eventually.and (mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds he)) self_mem_nhdsWithin
  | fromRight i =>
    cases i with
    | first => exact Filter.Eventually.and self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hh))
    | second => exact Filter.Eventually.and self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds he))
    | third => exact self_mem_nhdsWithin

private theorem off_endpoints {p : Params} (hh : 0 < lamH p) (hd : 0 < p.lamD)
    {a : Rod} {x : ℝ} (hx : OnRod p a x) (i : Junction) : x - endpoint p i ≠ 0 := by
  cases a <;> simp only [OnRod] at hx <;> cases i <;> simp only [endpoint] <;> grind

private theorem commonDen_split (p : Params) (i : Junction) (x : ℝ) :
    commonDen p x = (x - endpoint p i) * otherFactors p i x := by
  cases i <;> dsimp only [commonDen, otherFactors] <;> ring

private theorem diagonal_differentiable (n : ℝ) (p : Params) (a : Rod) :
    Differentiable ℝ (fun x => numerator n p a x 2 2) := by
  cases a <;> expand_rod <;> fun_prop

private theorem other_continuous (p : Params) (i : Junction) : Continuous (otherFactors p i) := by
  cases i <;> unfold otherFactors <;> fun_prop

/-- Degeneration cannot occur at a removable pole. The quotient of a
differentiable numerator vanishing at e by x−e has a finite one-sided limit. -/
theorem poles_of_degeneration {n : ℝ} {p : Params} (hh : 0 < lamH p) (hd : 0 < p.lamD)
    (hs : OpenSignature n p) (hg : EndsDegenerate n p) : GenuinePoles n p := by
  intro t hzero
  let e := endpoint p t.junction
  let N := fun x => numerator n p t.rod x 2 2
  let q := otherFactors p t.junction
  let f := fun x => adaptedF n p t.rod x 2 2
  have hn : DifferentiableAt ℝ N e := diagonal_differentiable n p t.rod e
  have hq : q e ≠ 0 := otherFactors_ne_zero p hh hd t.junction
  have hsl := hn.hasDerivAt.tendsto_slope.mono_left (inward_le_punctured p t)
  have hqc := (other_continuous p t.junction).continuousAt.tendsto.mono_left (inward_le_nhds p t)
  have hF : Tendsto f (t.inward p) (𝓝 (deriv N e / q e)) := by
    apply (hsl.div hqc hq).congr'
    filter_upwards [eventually_on_rod p hh hd t] with x hx
    have hNx : N e = 0 := hzero
    change slope N e x / q x = adaptedF n p t.rod x 2 2
    rw [slope_def_field, hNx, sub_zero, adaptedF_fraction _ _ _ (off_endpoints hh hd hx),
      Matrix.smul_apply, smul_eq_mul, commonDen_split p t.junction]
    simp [N, e, q, div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm]
  have hprod := (hg t).mul hF
  have heq : (fun x => rodDet n p t.rod x * f x) =ᶠ[t.inward p] fun _ => (-1 : ℝ) := by
    filter_upwards [eventually_on_rod p hh hd t] with x hx
    have hsg := hs t.rod x hx
    have hne : f x ≠ 0 := by
      split at hsg
      · exact ne_of_lt hsg
      · exact ne_of_gt hsg
    change -1 / f x * f x = -1
    exact div_mul_cancel₀ _ hne
  have hfalse : (0 : ℝ) * (deriv N e / q e) = -1 :=
    tendsto_nhds_unique (hprod.congr' heq) tendsto_const_nhds
  norm_num at hfalse

/-- Genuine poles conversely give vanishing of the determinant from 2020 Theorem 4. -/
theorem degeneration_of_poles {n : ℝ} {p : Params} (hh : 0 < lamH p) (hd : 0 < p.lamD)
    (h : GenuinePoles n p) : EndsDegenerate n p := by
  intro t
  let e := endpoint p t.junction
  let N := fun x => numerator n p t.rod x 2 2
  have hc : ContinuousAt (fun x => -((x-e)*otherFactors p t.junction x) / N x) e := by
    apply ContinuousAt.div
    · exact ((continuousAt_id.sub continuousAt_const).mul
        (other_continuous p t.junction).continuousAt).neg
    · exact (diagonal_differentiable n p t.rod e).continuousAt
    · exact h t
  have hlim := hc.tendsto.mono_left (inward_le_nhds p t)
  simp only [sub_self, zero_mul, neg_zero, zero_div] at hlim
  apply hlim.congr'
  filter_upwards [eventually_on_rod p hh hd t] with x hx
  simp [rodDet, adaptedF_fraction _ _ _ (off_endpoints hh hd hx), commonDen_split p t.junction,
    N, e, div_eq_mul_inv, mul_comm]

private def Incidence.positive : Incidence → Bool
  | .fromLeft .second | .fromRight .second | .fromRight .third => true
  | _ => false

private theorem residue_limit {n : ℝ} {p : Params} (hh : 0 < lamH p) (hd : 0 < p.lamD)
    (t : Incidence) :
    Tendsto (fun x => ((x - endpoint p t.junction)/2) * adaptedF n p t.rod x 2 2)
      (t.inward p) (𝓝 (residue n p t.rod t.junction)) := by
  have hc : ContinuousAt (fun x => numerator n p t.rod x 2 2 /
      (2 * otherFactors p t.junction x)) (endpoint p t.junction) := by
    apply ContinuousAt.div
    · exact (diagonal_differentiable n p t.rod _).continuousAt
    · exact continuousAt_const.mul (other_continuous p _).continuousAt
    · exact mul_ne_zero (by norm_num) (otherFactors_ne_zero p hh hd t.junction)
  apply (hc.tendsto.mono_left (inward_le_nhds p t)).congr'
  filter_upwards [eventually_on_rod p hh hd t] with x hx
  exact (regularized_fraction n p t.rod t.junction 2 2 (off_endpoints hh hd hx)).symm

private theorem sign_on_incidence {n : ℝ} {p : Params} (hs : OpenSignature n p)
    (t : Incidence) {x : ℝ} (hx : OnRod p t.rod x) :
    let y := ((x - endpoint p t.junction) / 2) * adaptedF n p t.rod x 2 2
    if t.positive then 0 < y else y < 0 := by
  have hf := hs t.rod x hx
  cases t with
  | fromLeft i | fromRight i =>
    cases i <;> simp [Incidence.rod, lower, upper, Incidence.junction,
      OnRod, Incidence.positive, endpoint] at hx hf ⊢ <;>
      first | exact mul_neg_of_neg_of_pos (by grind) hf
            | exact mul_neg_of_pos_of_neg (by grind) hf
            | exact mul_pos_of_neg_of_neg (by grind) hf
            | exact mul_pos (by grind) hf

/-- The six strict signs (19)–(20) follow from open signature and unsigned genuine poles. -/
theorem residueSigns_of_open_poles {n : ℝ} {p : Params} (hh : 0 < lamH p) (hd : 0 < p.lamD)
    (hs : OpenSignature n p) (hp : GenuinePoles n p) : ResidueSigns n p := by
  have h (t : Incidence) : if t.positive then 0 < residue n p t.rod t.junction
      else residue n p t.rod t.junction < 0 := by
    have hne : residue n p t.rod t.junction ≠ 0 := div_ne_zero (hp t)
      (mul_ne_zero (by norm_num) (otherFactors_ne_zero p hh hd t.junction))
    have lim := residue_limit (n := n) hh hd t
    split <;> rename_i ht
    · apply lt_of_le_of_ne (ge_of_tendsto lim ?_) hne.symm
      filter_upwards [eventually_on_rod p hh hd t] with x hx
      exact le_of_lt (by simpa [ht] using sign_on_incidence hs t hx)
    · apply lt_of_le_of_ne (le_of_tendsto lim ?_) hne
      filter_upwards [eventually_on_rod p hh hd t] with x hx
      exact le_of_lt (by simpa [ht] using sign_on_incidence hs t hx)
  obtain ⟨l, hm, hp', dm, dp, r⟩ := six_residues n p hh hd
  unfold ResidueSigns
  rw [← l, ← hm, ← hp', ← dm, ← dp, ← r]
  exact ⟨h (.fromLeft .first), h (.fromRight .first), h (.fromLeft .second),
    h (.fromRight .second), h (.fromLeft .third), h (.fromRight .third)⟩

theorem residueSigns_of_open_degeneration {n : ℝ} {p : Params} (hh : 0 < lamH p) (hd : 0 < p.lamD)
    (hs : OpenSignature n p) (hg : EndsDegenerate n p) : ResidueSigns n p :=
  residueSigns_of_open_poles hh hd hs (poles_of_degeneration hh hd hs hg)

/-- Transport physical Gram-determinant degeneration to the explicit spectral quotient.
The coordinate in the Gram field is z, with x = 2z. -/
theorem degeneration_of_gram_limits {n : ℝ} {p : Params} (hh : 0 < lamH p) (hd : 0 < p.lamD)
    (g : Rod → ℝ → Gram)
    (hm : ∀ a x, OnRod p a x → (g a (x/2)).det = rodDet n p a x)
    (hg : ∀ t : Incidence, Tendsto (fun x => (g t.rod (x/2)).det) (t.inward p) (𝓝 0)) :
    EndsDegenerate n p := by
  intro t
  apply (hg t).congr'
  filter_upwards [eventually_on_rod p hh hd t] with x hx
  exact hm t.rod x hx

/-- The charge and finite-gauge conditions suffice with the 2020 open signatures
and degenerating rod determinants. Every endpoint sign in this result is derived. -/
theorem balance_pos_of_open_degeneration (n : ℤ) (hn : n ≠ 0) (p : Params)
    (hh : 0 < lamH p) (hd : 0 < p.lamD) (hs : OpenSignature n p) (hg : EndsDegenerate n p)
    (hl : HasCharge n p .left (-p.j2/2)) (hr : HasCharge n p .right (-p.j1/2))
    (gf : finiteErnst n p 0 = 0 ∧ finiteErnst n p 1 = 0) : 0 < balance n p := by
  obtain ⟨rl, _, _, rd, _, rr⟩ := residueSigns_of_open_degeneration hh hd hs hg
  have hD : 0 < denominator n p := by
    rw [denominator_eq_residue n p hh hd]
    positivity
  exact balance_pos_of_three_residues n hn p
    ⟨(charge_limits_iff n p).1 ⟨hl, hr⟩, (finite_gauge_iff n p hD.ne').1 gf⟩ hh hd rl rd rr

private theorem static_poles : GenuinePoles 1 (staticSolution 1 2) := by
  intro t
  cases t with
  | fromLeft i | fromRight i =>
    cases i <;> simp only [Incidence.rod, Incidence.junction, lower, upper] <;>
      expand_rod <;> norm_num [staticSolution, lamH]

private theorem ring_poles : GenuinePoles 0 balancedRing := by
  intro t
  cases t with
  | fromLeft i | fromRight i =>
    cases i <;> simp only [Incidence.rod, Incidence.junction, lower, upper] <;>
      expand_rod <;> norm_num [balancedRing, lamH]

theorem static_open_witness : OpenSignature 1 (staticSolution 1 2) ∧
    EndsDegenerate 1 (staticSolution 1 2) ∧ balance 1 (staticSolution 1 2) = 14/3 := by
  have hs := staticData.signature
  have ha := staticSolution_one_two_spec.1
  exact ⟨by simpa only [OpenSignature, Int.cast_one] using hs,
    degeneration_of_poles ha.2.1 ha.2.2.1 static_poles, staticSolution_one_two_spec.2⟩

theorem ring_open_control : OpenSignature 0 balancedRing ∧
    EndsDegenerate 0 balancedRing ∧ balance 0 balancedRing = 0 := by
  have hs := balancedRingData.signature
  have ha := balancedRing_spec.1
  exact ⟨by simpa only [OpenSignature, Int.cast_zero] using hs,
    degeneration_of_poles ha.2.1 ha.2.2.1 ring_poles, balancedRing_spec.2⟩

/-- A strictly positive function with a removable pole, zero residue and
nondegenerating determinant. -/
theorem removable_control :
    (∀ x : ℝ, 0 < x → 0 < x / x) ∧
    Tendsto (fun x : ℝ => x / 2 * (x / x)) (𝓝[>] 0) (𝓝 0) ∧
    ¬ Tendsto (fun x : ℝ => -1 / (x / x)) (𝓝[>] 0) (𝓝 0) := by
  have hpos : ∀ᶠ x : ℝ in 𝓝[>] 0, 0 < x := self_mem_nhdsWithin
  refine ⟨fun x hx => div_pos hx hx, ?_, ?_⟩
  · have lim : Tendsto (fun x : ℝ => x/2) (𝓝[>] 0) (𝓝 0) := by
      have hi : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
      simpa using hi.div_const (2 : ℝ)
    apply lim.congr'
    filter_upwards [hpos] with x hx using by simp [hx.ne']
  · intro lim
    have e : (fun x : ℝ => -1 / (x/x)) =ᶠ[𝓝[>] 0] fun _ => (-1 : ℝ) := by
      filter_upwards [hpos] with x hx using by simp [hx.ne']
    have hf : (0 : ℝ) = -1 := tendsto_nhds_unique (lim.congr' e) tendsto_const_nhds
    norm_num at hf

#print axioms poles_of_degeneration
#print axioms degeneration_of_poles
#print axioms residueSigns_of_open_degeneration
#print axioms degeneration_of_gram_limits
#print axioms balance_pos_of_open_degeneration
#print axioms static_open_witness
#print axioms ring_open_control
#print axioms removable_control

end
end BlackLens.FourRod
