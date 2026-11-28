import VacuumBlackHoles.GeneralGramMinor

/-! A determinant ratio controls every Rayleigh quotient after adding positive
squares. Applied to the native exterior moment, this retains the ordinary
poles beyond the opposite end of a ring horizon. -/

namespace VacuumBlackHoles.GeneralGram.RingExterior
noncomputable section
open Matrix
open scoped Matrix BigOperators

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι]

def reading (A : Matrix ι ι ℝ) (w : ι → ℝ) : ℝ := w ⬝ᵥ (A *ᵥ w)

omit [DecidableEq ι] in
theorem reading_add (A B : Matrix ι ι ℝ) (w : ι → ℝ) :
    reading (A+B) w = reading A w + reading B w := by
  simp [reading, add_mulVec, dotProduct_add]

omit [DecidableEq ι] in
theorem reading_square (q : ℝ) (u w : ι → ℝ) :
    reading (square q u) w = q*(w ⬝ᵥ u)^2 := by
  simp [reading, square, smul_mulVec, vecMulVec_mulVec, dotProduct_smul, dotProduct_comm u w,
    smul_eq_mul, pow_two]

theorem det_add_square_eq {A : Matrix ι ι ℝ} (hA : A.PosDef) (q : ℝ) (u : ι → ℝ) :
    (A + square q u).det = A.det*(1+q*(u ⬝ᵥ (A⁻¹ *ᵥ u))) := by
  have hu : IsUnit A.det := isUnit_iff_ne_zero.mpr hA.det_pos.ne'
  have eq : square q u = vecMulVec (q • u) u := by
    ext i j
    change q*(u i*u j) = (q*u i)*u j
    ring
  rw [eq, vecMulVec_eq Unit, det_add_replicateCol_mul_replicateRow hu,
    Matrix.mul_assoc, ← replicateCol_mulVec, det_unique (n := Unit)]
  simp [Matrix.add_apply, replicateRow_mul_replicateCol_apply, mulVec_smul, smul_eq_mul]

omit [DecidableEq ι] in
theorem reading_pos {A : Matrix ι ι ℝ} (hA : A.PosDef) {w : ι → ℝ} (hw : w ≠ 0) :
    0 < reading A w := by simpa [reading] using hA.dotProduct_mulVec_pos hw

private theorem rayleigh_add {A : Matrix ι ι ℝ} (hA : A.PosDef) (q : ℝ) (hq : 0 ≤ q)
    (u w : ι → ℝ) :
    A.det * reading (A + square q u) w ≤ (A + square q u).det * reading A w := by
  have hu : IsUnit A.det := isUnit_iff_ne_zero.mpr hA.det_pos.ne'
  have cancel : A *ᵥ (A⁻¹ *ᵥ u) = u := by
    rw [mulVec_mulVec, mul_nonsing_inv _ hu, one_mulVec]
  have cs := hA.star_dotProduct_mulVec_mul_le w (A⁻¹ *ᵥ u)
  have cauchy : (w ⬝ᵥ u)^2 ≤ reading A w * (u ⬝ᵥ (A⁻¹ *ᵥ u)) := by
    simpa [cancel, reading, pow_two, dotProduct_comm (A⁻¹ *ᵥ u) u] using cs
  rw [reading_add, reading_square, det_add_square_eq hA]
  apply le_of_sub_nonneg
  convert! mul_nonneg (mul_nonneg hA.det_pos.le hq) (sub_nonneg.mpr cauchy) using 1
  ring

/-- Telescope the rank-one determinant lemma and positive-definite
Cauchy–Schwarz along the omitted columns. -/
theorem determinant_rayleigh (s : Finset κ) (q : κ → ℝ) (u : κ → ι → ℝ)
    (hq : ∀ i ∈ s, 0 ≤ q i) {A : Matrix ι ι ℝ} (hA : A.PosDef)
    {w : ι → ℝ} (hw : w ≠ 0) :
    A.det * reading (A+∑ i ∈ s, square (q i) (u i)) w ≤
    (A+∑ i ∈ s, square (q i) (u i)).det * reading A w := by
  classical
  induction s using Finset.induction_on generalizing A with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, ← add_assoc]
    let B := A + square (q i) (u i)
    have hqi := hq i (Finset.mem_insert_self _ _)
    have hB : B.PosDef := hA.add_posSemidef (square_nonneg _ hqi _)
    have one := rayleigh_add hA _ hqi (u i) w
    have rest := ih (fun j hj => hq j (Finset.mem_insert_of_mem hj)) hB
    change A.det * reading B w ≤ B.det * reading A w at one
    change B.det * reading (B+_) w ≤ (B+_).det * reading B w at rest
    have first : A.det / reading A w ≤ B.det / reading B w :=
      (div_le_div_iff₀ (reading_pos hA hw) (reading_pos hB hw)).mpr one
    have allpos : (B + ∑ j ∈ s, square (q j) (u j)).PosDef := by
      apply hB.add_posSemidef
      apply posSemidef_sum
      exact fun j hj => square_nonneg _ (hq _ (Finset.mem_insert_of_mem hj)) _
    exact (div_le_div_iff₀ (reading_pos hA hw) (reading_pos allpos hw)).mp
      (first.trans ((div_le_div_iff₀ (reading_pos hB hw) (reading_pos allpos hw)).mpr rest))

#print axioms determinant_rayleigh
end
end VacuumBlackHoles.GeneralGram.RingExterior
