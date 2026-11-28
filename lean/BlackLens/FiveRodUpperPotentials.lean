import BlackLens.FiveRodReductionControls

/-! Upper endpoint potentials on L,H,D,E and the lower potential on R.
The first pole factor in the adapted frame determines the residue ratios. -/
namespace BlackLens.FiveRod
noncomputable section
open Filter Matrix
open scoped Topology Matrix

def potentialComponent (b : ℝ × ℝ) (j : Fin 2) : ℝ := ![b.1,b.2] j
private def poleColumn (b : ℝ × ℝ) : Mat := !![0,0,b.1; 0,0,b.2; 0,0,1]

private theorem column_proportional (b : ℝ × ℝ) (M : Mat) (r : Fin 3) (j : Fin 2) :
    (M*(poleColumn b)ᵀ) r j.castSucc = potentialComponent b j * (M*(poleColumn b)ᵀ) r 2 := by
  fin_cases j <;> simp [poleColumn, potentialComponent, Matrix.mul_apply, Fin.sum_univ_three] <;> ring

private theorem row_proportional (b : ℝ × ℝ) (M : Mat) (c : Fin 3) (j : Fin 2) :
    (poleColumn b*M) j.castSucc c = potentialComponent b j * (poleColumn b*M) 2 c := by
  fin_cases j <;> simp [poleColumn, potentialComponent, Matrix.mul_apply, Fin.sum_univ_three]

private def beforePole (g : Corner → Mat) : Corner → Mat
  | .LH => -FourRod.infinityMatrix
  | .HD => -(g .LH * FourRod.infinityMatrix)
  | .DE => -(g .HD * g .LH * FourRod.infinityMatrix)
  | .ER => -(g .DE * g .HD * g .LH * FourRod.infinityMatrix)

private def afterPole (f : Corner → Mat) : Corner → Mat
  | .LH => f .HD * f .DE * f .ER
  | .HD => f .DE * f .ER
  | .DE => f .ER
  | .ER => 1

private theorem split_product (f g : Corner → Mat) (i : Corner) :
    product f g (lower i) = beforePole g i * (f i * afterPole f i)ᵀ := by
  cases i <;> simp only [beforePole, afterPole, product, lower, Matrix.mul_assoc, Matrix.mul_one]

private theorem upper_factorization (n : ℝ) (p : Data) (i : Corner) :
    ∃ M : Mat, numerator n p (lower i) (endpoint p i) = M * (poleColumn (leftPotential p i))ᵀ := by
  let f j := cleared n p j (endpoint p i) false
  let g j := cleared n p j (endpoint p i) true
  let K := basisInv n p (lower i)
  let L := basis n p (lower i)
  let N := K * block n p (upper i) (rightPotential n p i) 0
  let b := leftPotential p i
  have hp : f i = L * poleColumn b * N := by
    rw [show f i = poleFactor n p i false from (poleFactor_eq _ _ _ _).symm]
    simp only [poleFactor, Bool.false_eq_true, ↓reduceIte, L, K, N, b, poleColumn, Matrix.mul_assoc]
  have hc : K * L = 1 := (FourRod.basis_cancel _ _ _).1
  have ht : Lᵀ*Kᵀ = 1 := by rw [← Matrix.transpose_mul, hc, Matrix.transpose_one]
  refine ⟨K * beforePole g i * (N*afterPole f i)ᵀ, ?_⟩
  change K * product f g (lower i) * Kᵀ = _
  rw [split_product, hp]
  simp only [Matrix.transpose_mul, Matrix.mul_assoc, ht, Matrix.mul_one, b]

private theorem right_factorization (n : ℝ) (p : Data) :
    ∃ M : Mat, numerator n p .R (endpoint p .ER) = poleColumn (rightPotential n p .ER) * M := by
  let g j := cleared n p j (endpoint p .ER) true
  let K := basisInv n p .R
  let L := basis n p .R
  let N := K * block n p .E (leftPotential p .ER) 0
  let b := rightPotential n p .ER
  have hp : g .ER = L * poleColumn b * N := by
    rw [show g .ER = poleFactor n p .ER true from (poleFactor_eq _ _ _ _).symm]
    simp only [poleFactor, upper, lower, ↓reduceIte, L, K, N, b, poleColumn, Matrix.mul_assoc]
  have hc : K*L = 1 := (FourRod.basis_cancel _ _ _).1
  refine ⟨-(N*g .DE*g .HD*g .LH*FourRod.infinityMatrix*Kᵀ), ?_⟩
  change K * (-(g .ER*g .DE*g .HD*g .LH*FourRod.infinityMatrix)) * Kᵀ = _
  rw [hp]
  simp only [mul_neg, neg_mul, Matrix.mul_assoc, ← Matrix.mul_assoc K L, hc, Matrix.one_mul, b]

/-- At an upper endpoint of L,H,D,E each of the first two residue columns
is the corresponding prescribed potential times the last column. -/
theorem upper_endpoint_entry (n : ℝ) (p : Data) (i : Corner) (r : Fin 3) (j : Fin 2) :
    entry n p (lower i) i r j.castSucc =
      potentialComponent (leftPotential p i) j * entry n p (lower i) i r 2 := by
  obtain ⟨M,h⟩ := upper_factorization n p i
  unfold entry
  rw [h, column_proportional]
  ring

/-- For the untransposed exterior solution on R the two rows are multiples
of the last row of the residue matrix. -/
theorem right_endpoint_entry (n : ℝ) (p : Data) (c : Fin 3) (j : Fin 2) :
    entry n p .R .ER j.castSucc c =
      potentialComponent (rightPotential n p .ER) j * entry n p .R .ER 2 c := by
  obtain ⟨M,h⟩ := right_factorization n p
  unfold entry
  rw [h, row_proportional]
  ring

private theorem ratio_limit (n : ℝ) (p : Data) (hh : 0 < p.h) (hd : 0 < p.lamD)
    (he : 0 < p.e) (a : Rod) (i : Corner) (r c : Fin 3) (hp : residue n p a i ≠ 0) :
    Tendsto (fun x => adaptedF n p a x r c / adaptedF n p a x 2 2)
      (𝓝[≠] (endpoint p i)) (𝓝 (entry n p a i r c / residue n p a i)) := by
  have lim := (endpoint_entry_limit n p hh hd he a i r c).div
    (endpoint_entry_limit n p hh hd he a i 2 2) hp
  apply lim.congr'
  have hn : ∀ᶠ x in 𝓝[≠] (endpoint p i), x ≠ endpoint p i := self_mem_nhdsWithin
  filter_upwards [hn] with x hx
  exact mul_div_mul_left _ _ (div_ne_zero (sub_ne_zero.mpr hx) (by norm_num))

theorem upper_potential_limit (n : ℝ) (p : Data) (hh : 0 < p.h) (hd : 0 < p.lamD)
    (he : 0 < p.e) (i : Corner) (j : Fin 2) (hp : residue n p (lower i) i ≠ 0) :
    Tendsto (fun x => adaptedF n p (lower i) x 2 j.castSucc / adaptedF n p (lower i) x 2 2)
      (𝓝[≠] (endpoint p i)) (𝓝 (potentialComponent (leftPotential p i) j)) := by
  have h := ratio_limit n p hh hd he (lower i) i 2 j.castSucc hp
  rwa [upper_endpoint_entry, ← residue, mul_div_cancel_right₀ _ hp] at h

theorem right_lower_potential_limit (n : ℝ) (p : Data) (hh : 0 < p.h) (hd : 0 < p.lamD)
    (he : 0 < p.e) (j : Fin 2) (hp : residue n p .R .ER ≠ 0) :
    Tendsto (fun x => adaptedF n p .R x j.castSucc 2 / adaptedF n p .R x 2 2)
      (𝓝[≠] (endpoint p .ER)) (𝓝 (potentialComponent (rightPotential n p .ER) j)) := by
  have h := ratio_limit n p hh hd he .R .ER j.castSucc 2 hp
  rwa [right_endpoint_entry, ← residue, mul_div_cancel_right₀ _ hp] at h

/-- The static rational witness has a nonzero spatial potential in each
convention. -/
theorem upper_potential_witness :
    Tendsto (fun x => adaptedF 2 reductionWitness .D x 2 1 / adaptedF 2 reductionWitness .D x 2 2)
      (𝓝[≠] (endpoint reductionWitness .DE)) (𝓝 (-1/2)) ∧
    Tendsto (fun x => adaptedF 2 reductionWitness .R x 1 2 / adaptedF 2 reductionWitness .R x 2 2)
      (𝓝[≠] (endpoint reductionWitness .ER)) (𝓝 (-1)) := by
  obtain ⟨_, _, _, _, d, _, _, r⟩ := reduction_witness_residues
  have hh : 0 < reductionWitness.h := by norm_num [Data.h, lamH, reductionWitness]
  have hd : 0 < reductionWitness.lamD := by norm_num [reductionWitness]
  have he : 0 < reductionWitness.e := by norm_num [reductionWitness]
  have hd' : residue 2 reductionWitness (lower .DE) .DE ≠ 0 := by rw [show lower .DE = .D from rfl, d]; norm_num
  have hr' : residue 2 reductionWitness .R .ER ≠ 0 := by rw [r]; norm_num
  have vd : potentialComponent (leftPotential reductionWitness .DE) 1 = -1/2 := by
    norm_num [leftPotential, potentialComponent, reductionWitness]
  have vr : potentialComponent (rightPotential 2 reductionWitness .ER) 1 = -1 := by
    norm_num [rightPotential, potentialComponent, reductionWitness]
  exact ⟨vd ▸ upper_potential_limit 2 reductionWitness hh hd he .DE 1 hd',
    vr ▸ right_lower_potential_limit 2 reductionWitness hh hd he 1 hr'⟩

private def zeroResidueData : Data := ⟨⟨1,0,0,1,0,1/2,0⟩,1,0,1⟩

private theorem zero_residue_numerators (x : ℝ) :
    numerator 0 zeroResidueData .R x 0 2 = -(2*x-5)*(2*x-1)/4 ∧
    numerator 0 zeroResidueData .R x 2 2 = (2*x-5)*(2*x-1)*(2*x+1)/8 := by
  norm_num [numerator, adapt, product, cleared, adj, block, FourRod.adjBlock, FourRod.block,
    FourRod.adjCore, FourRod.core, basis, basisInv, FourRod.basis, FourRod.basisInv,
    FourRod.infinityMatrix, lower, upper, leftPotential, rightPotential, frame, winding, endpoint,
    Data.h, lamH, zeroResidueData]
  norm_num [Matrix.vecMul_apply_eq_sum, Matrix.transpose_apply, Matrix.mul_apply, Fin.sum_univ_three]
  constructor <;> ring

/-- At a removable pole, the right lower-end potential can differ from the
value prescribed by the right spectral block. -/
theorem zero_residue_potential_control :
    let p : Data := ⟨⟨1,0,0,1,0,1/2,0⟩,1,0,1⟩
    0 < p.h ∧ 0 < p.lamD ∧ 0 < p.e ∧ residue 0 p .R .ER = 0 ∧
    (rightPotential 0 p .ER).1 = -1/2 ∧
    Tendsto (fun x => adaptedF 0 p .R x 0 2 / adaptedF 0 p .R x 2 2)
      (𝓝[≠] (endpoint p .ER)) (𝓝 (-1/3)) := by
  let p := zeroResidueData
  have h1 : endpoint p .ER = 5/2 := by norm_num [p, zeroResidueData, endpoint, Data.h, lamH]
  refine ⟨by norm_num [Data.h, lamH], by norm_num, by norm_num, ?_, by norm_num [rightPotential], ?_⟩
  · change residue 0 p .R .ER = 0
    unfold residue entry
    rw [(zero_residue_numerators _).2, h1]
    norm_num
  · change Tendsto (fun x => adaptedF 0 p .R x 0 2 / adaptedF 0 p .R x 2 2)
        (𝓝[≠] (endpoint p .ER)) (𝓝 (-1/3))
    rw [h1]
    have hc : ContinuousAt (fun x : ℝ => -2/(2*x+1)) (5/2) := by
      apply ContinuousAt.div <;> first | fun_prop | norm_num
    have hval : -2/(2*(5/2:ℝ)+1) = -1/3 := by norm_num
    rw [← hval]
    apply (hc.tendsto.mono_left nhdsWithin_le_nhds).congr'
    have hgt : ∀ᶠ x : ℝ in 𝓝[≠] (5/2:ℝ), 2 < x :=
      mem_nhdsWithin_of_mem_nhds (lt_mem_nhds (by norm_num))
    have hne : ∀ᶠ x : ℝ in 𝓝[≠] (5/2:ℝ), x ≠ 5/2 := self_mem_nhdsWithin
    filter_upwards [hgt, hne] with x hgt hne
    have hx (i : Corner) : x - endpoint p i ≠ 0 := by
      cases i <;> norm_num [endpoint, p, zeroResidueData, Data.h, lamH] <;>
        first | exact sub_ne_zero.mpr hne | linarith
    have d : (den p x)⁻¹ ≠ 0 := inv_ne_zero (mul_ne_zero
      (mul_ne_zero (mul_ne_zero (hx .LH) (hx .HD)) (hx .DE)) (hx .ER))
    rw [adaptedF_fraction 0 p .R hx, Matrix.smul_apply, Matrix.smul_apply,
      smul_eq_mul, smul_eq_mul, mul_div_mul_left _ _ d,
      (zero_residue_numerators x).1, (zero_residue_numerators x).2]
    have ha : 2*x-5 ≠ 0 := by grind
    have hb : 2*x-1 ≠ 0 := by linarith
    have hc' : 2*x+1 ≠ 0 := by linarith
    field_simp
    ring

#print axioms upper_endpoint_entry
#print axioms right_endpoint_entry
#print axioms upper_potential_limit
#print axioms right_lower_potential_limit
#print axioms upper_potential_witness
#print axioms zero_residue_potential_control
end
end BlackLens.FiveRod
