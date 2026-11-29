import VacuumBlackHoles.RealRodShortSegments

/-! The metric limit on an open rod from its divided polar coefficients.
The determinant of the physical Gram fixes the final diagonal entry. -/
namespace VacuumBlackHoles.GeneralTransfer.RealRodPairing

open Matrix Filter
open scoped Matrix Topology

/-- Symmetric cross column in the rod basis, with explicit multipliers for
the cross entries and the collapsing diagonal entry. -/
def polarGram (H : Block) (q : Column) (d x y : ℝ) : M :=
  !![H 0 0, H 0 1, x * q 0;
     H 1 0, H 1 1, x * q 1;
     x * q 0, x * q 1, y * d]

private theorem scale_polarGram (H : Block) (q : Column) (d s : ℝ) (hs : s ≠ 0) :
    scaledGram s (polarGram H q d (s^2) (s^2)) = polarGram H q d s 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [scaledGram,scale,polarGram,Matrix.diagonal_mul,Matrix.mul_diagonal] <;>
    field_simp [hs]

/-- The coefficients H, q and d extend separately to the rod. The one-sided
determinant law det g = −s² implies the signed reciprocal without assuming it
as an additional boundary identity. The limit concerns the same physical g. -/
theorem scaledGram_of_polar {g : ℝ → M} {H : ℝ → Block} {q : ℝ → Column} {d : ℝ → ℝ}
    {H₀ : Block} {q₀ : Column} {d₀ : ℝ}
    (hH : ∀ i j, Tendsto (fun s => H s i j) (𝓝[>] (0 : ℝ)) (𝓝 (H₀ i j)))
    (hq : ∀ i, Tendsto (fun s => q s i) (𝓝[>] (0 : ℝ)) (𝓝 (q₀ i)))
    (hd : Tendsto d (𝓝[>] (0 : ℝ)) (𝓝 d₀))
    (form : ∀ᶠ s in 𝓝[>] (0 : ℝ), g s = polarGram (H s) (q s) (d s) (s^2) (s^2))
    (weyl : ∀ᶠ s in 𝓝[>] (0 : ℝ), (g s).det = -(s^2)) :
    H₀.det ≠ 0 ∧ d₀ = -1 / H₀.det ∧
      Tendsto (fun s => scaledGram s (g s)) (𝓝[>] (0 : ℝ)) (𝓝 (gramLimit H₀)) := by
  let A := polarGram H₀ q₀ d₀ 0 1
  have hs : Tendsto id (𝓝[>] (0 : ℝ)) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hcross (i : Fin 2) : Tendsto (fun s => s * q s i) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa using hs.mul (hq i)
  have base : Tendsto (fun s => polarGram (H s) (q s) (d s) s 1) (𝓝[>] (0 : ℝ)) (𝓝 A) := by
    apply tendsto_pi_nhds.mpr
    intro i
    apply tendsto_pi_nhds.mpr
    intro j
    fin_cases i <;> fin_cases j <;> simp [A,polarGram] <;> first | apply hH | apply hcross | exact hd
  have lim : Tendsto (fun s => scaledGram s (g s)) (𝓝[>] (0 : ℝ)) (𝓝 A) := by
    apply base.congr'
    filter_upwards [form,self_mem_nhdsWithin (s := Set.Ioi (0 : ℝ))] with s hf hpos
    rw [hf,scale_polarGram _ _ _ _ (ne_of_gt hpos)]
  have detLim : Tendsto (fun s => (scaledGram s (g s)).det) (𝓝[>] (0 : ℝ)) (𝓝 A.det) :=
    (show Continuous (Matrix.det : M → ℝ) by fun_prop).continuousAt.tendsto.comp lim
  have detA : A.det = -1 := by
    apply tendsto_nhds_unique_of_eventuallyEq detLim tendsto_const_nhds
    filter_upwards [weyl,self_mem_nhdsWithin (s := Set.Ioi (0 : ℝ))] with s hw hpos
    change 0 < s at hpos
    simp [scaledGram,Matrix.det_mul,scale,Matrix.det_diagonal,Fin.prod_univ_three,hw]
    field_simp [hpos.ne']
  have prod : H₀.det * d₀ = -1 := by
    simpa [A,polarGram,Matrix.det_fin_three,Matrix.det_fin_two,sub_mul] using detA
  have hne : H₀.det ≠ 0 := by
    intro h
    rw [h,zero_mul] at prod
    norm_num at prod
  have val : d₀ = -1/H₀.det := (eq_div_iff hne).mpr ((mul_comm _ _).trans prod)
  have eqA : A = gramLimit H₀ := by
    simp [A,polarGram,gramLimit,val]
  exact ⟨hne,val,eqA ▸ lim⟩

#print axioms scaledGram_of_polar

end VacuumBlackHoles.GeneralTransfer.RealRodPairing
