import VacuumBlackHoles.FiveRodCornerSymmetry
import VacuumBlackHoles.FiveRodCornerMatrices

/-! Signed rank-one residues transported from each finite lower end to the right rod. -/
namespace VacuumBlackHoles.FiveRod.OuterGram
noncomputable section
open Matrix
open scoped Matrix

def axialProjector : Mat := !![0,0,0; 0,0,0; 0,0,1]

def outerSquare (v : Fin 3 → ℝ) : Mat := fun i j => v i * v j

theorem square_congruence (B : Mat) (v : Fin 3 → ℝ) :
    B * outerSquare v * Bᵀ = outerSquare (B *ᵥ v) := by
  ext i j
  simp [outerSquare, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  ring

def doubledResidue (n : ℝ) (p : Data) (a : Rod) (i : Corner) : Mat :=
  fun j k => 2 * entry n p a i j k

private theorem block_cancel (n : ℝ) (p : Data) (a : Rod) (b : ℝ × ℝ) {t : ℝ} (ht : t ≠ 0) :
    (block n p a b t)⁻¹ * block n p a b t = 1 := by
  change (FourRod.block _ _ _ _ _)⁻¹ * FourRod.block _ _ _ _ _ = 1
  rw [FourRod.block_inverse _ _ _ _ ht, Matrix.smul_mul, FourRod.block_adj_mul,
    smul_smul, inv_mul_cancel₀ ht, one_smul]

theorem transfer_cancel (n : ℝ) (p : Data) (i : Corner) (y : ℝ)
    (hy : y - endpoint p i ≠ 0) :
    transfer n p i y true * transfer n p i y false = 1 := by
  simp only [transfer, Bool.false_eq_true, ↓reduceIte]
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc (block _ _ _ _ _) _ _,
    mul_eq_one_comm.2 (block_cancel _ _ _ _ hy), Matrix.one_mul, block_cancel _ _ _ _ hy]

private def before (g : Corner → Mat) : FiniteRod → Mat
  | .H => -FourRod.infinityMatrix
  | .D => -(g .LH * FourRod.infinityMatrix)
  | .E => -(g .HD * g .LH * FourRod.infinityMatrix)

private def after (f : Corner → Mat) : FiniteRod → Mat
  | .H => f .HD * f .DE * f .ER
  | .D => f .DE * f .ER
  | .E => f .ER

private def undo (g : Corner → Mat) : FiniteRod → Mat
  | .H => g .ER * g .DE * g .HD
  | .D => g .ER * g .DE
  | .E => g .ER

private theorem split (f g : Corner → Mat) (a : FiniteRod) :
    product f g a.rod = g a.lo * before g a * (after f a)ᵀ ∧
    product f g .R = undo g a * (g a.lo * before g a) := by
  cases a <;> constructor <;> simp [before, after, undo, product, FiniteRod.rod, FiniteRod.lo,
    Matrix.mul_assoc]

private def poleMat (n : ℝ) (p : Data) (a : Rod) (i : Corner) : Mat :=
  adapt n p a (product (fun j => endpointFactor n p i j false)
    (fun j => endpointFactor n p i j true) a)

private theorem poleMat_eq (n : ℝ) (p : Data) (a : Rod) (i : Corner)
    (hh : 0 < p.h) (hd : 0 < p.lamD) (he : 0 < p.e) :
    poleMat n p a i = doubledResidue n p a i := by
  ext j k
  rw [doubledResidue, endpoint_contraction n p a i j k hh hd he]
  unfold poleMat
  ring

private theorem finitePole_projected (n : ℝ) (p : Data) (a : FiniteRod) :
    axialProjector * poleMat n p a.rod a.lo = poleMat n p a.rod a.lo := by
  let f := fun j => endpointFactor n p a.lo j false
  let g := fun j => endpointFactor n p a.lo j true
  let K := basisInv n p a.rod
  have hg : K * g a.lo = axialProjector * (K * block n p (lower a.lo) (leftPotential p a.lo) 0) := by
    have hrod : upper a.lo = a.rod := by cases a <;> rfl
    have hz : rightPotential n p a.lo = (0,0) := by cases a <;> rfl
    simp only [g, endpointFactor, ↓reduceIte, poleFactor, hz, hrod, K, ← Matrix.mul_assoc,
      (show basisInv n p a.rod * basis n p a.rod = 1 from (FourRod.basis_cancel _ _ _).1),
      Matrix.one_mul]
    rfl
  have hj : axialProjector * axialProjector = axialProjector := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [axialProjector]
  have hs : axialProjector * (K*g a.lo) = K*g a.lo := by
    rw [hg, ← Matrix.mul_assoc, hj]
  change axialProjector * (K * product f g a.rod * Kᵀ) = K * product f g a.rod * Kᵀ
  rw [(split f g a).1]
  simp only [← Matrix.mul_assoc] at hs ⊢
  rw [hs]

private theorem finitePole (n : ℝ) (p : Data) (a : FiniteRod)
    (hh : 0 < p.h) (hd : 0 < p.lamD) (he : 0 < p.e) (hs : SymmetricData n p) :
    poleMat n p a.rod a.lo = (2*residue n p a.rod a.lo) • axialProjector := by
  let M := poleMat n p a.rod a.lo
  have hS : Mᵀ = M := by
    have sym := (cornerNumerator_symmetric n p a.rod a.lo hh hd he hs).eq
    ext i j
    simp only [M, poleMat_eq _ _ _ _ hh hd he, Matrix.transpose_apply, doubledResidue, entry]
    rw [show numerator n p a.rod (endpoint p a.lo) j i = _ from congrFun (congrFun sym i) j]
  have left : axialProjector * M = M := finitePole_projected n p a
  have hp : axialProjectorᵀ = axialProjector := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  have right : M * axialProjector = M := by
    have h := congrArg Matrix.transpose left
    simpa only [Matrix.transpose_mul, hp, hS] using h
  have eq : axialProjector*M*axialProjector = M := by rw [left,right]
  have mid : axialProjector*M*axialProjector = M 2 2 • axialProjector := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [axialProjector, Matrix.mul_apply, Matrix.vecMul_apply_eq_sum, Fin.sum_univ_three]
  change M = _
  rw [← eq, mid]
  rw [show M 2 2 = _ from congrFun (congrFun (poleMat_eq n p a.rod a.lo hh hd he) 2) 2]
  rfl

/-- The complete matrix residue at a finite lower end in its own adapted basis. -/
theorem finite_lower_projector (n : ℝ) (p : Data) (a : FiniteRod)
    (hh : 0 < p.h) (hd : 0 < p.lamD) (he : 0 < p.e) (hs : SymmetricData n p) :
    doubledResidue n p a.rod a.lo = (2*residue n p a.rod a.lo) • axialProjector :=
  (poleMat_eq _ _ _ _ hh hd he).symm.trans (finitePole _ _ _ hh hd he hs)

private theorem undo_after (n : ℝ) (p : Data) (a : FiniteRod)
    (hh : 0 < p.h) (hd : 0 < p.lamD) (he : 0 < p.e) :
    undo (fun j => endpointFactor n p a.lo j true) a *
    after (fun j => endpointFactor n p a.lo j false) a = 1 := by
  have cancel (i j : Corner) (hij : i ≠ j) :
      endpointFactor n p i j true * endpointFactor n p i j false = 1 := by
    simp only [endpointFactor, Ne.symm hij, ↓reduceIte]
    exact transfer_cancel _ _ _ _ (endpoint_distinct p hh hd he i j hij)
  have step (i j : Corner) (hij : i ≠ j) (T : Mat) :
      endpointFactor n p i j true * (endpointFactor n p i j false * T) = T := by
    rw [← Matrix.mul_assoc, cancel i j hij, Matrix.one_mul]
  cases a <;> simp only [undo, after, FiniteRod.lo, Matrix.mul_assoc, step .LH .HD (by decide), step .LH .DE (by decide),
    step .HD .DE (by decide), cancel .LH .ER (by decide), cancel .HD .ER (by decide),
    cancel .DE .ER (by decide)]

/-- The lower H,D,E residues propagated through all later junctions, including
their signs, follow directly from the original adapted numerator matrices. -/
theorem right_pole_square (n : ℝ) (p : Data) (a : FiniteRod)
    (hh : 0 < p.h) (hd : 0 < p.lamD) (he : 0 < p.e) (hs : SymmetricData n p) :
    ∃ v : Fin 3 → ℝ, doubledResidue n p .R a.lo =
      (2*residue n p a.rod a.lo) • outerSquare v := by
  let f := fun j => endpointFactor n p a.lo j false
  let g := fun j => endpointFactor n p a.lo j true
  let B := basisInv n p .R * undo g a * basis n p a.rod
  have hc : basis n p a.rod * basisInv n p a.rod = 1 := (FourRod.basis_cancel _ _ _).2
  have ht : (basisInv n p a.rod)ᵀ * (basis n p a.rod)ᵀ = 1 := by
    rw [← Matrix.transpose_mul, hc, Matrix.transpose_one]
  have hu : (after f a)ᵀ * (undo g a)ᵀ = 1 := by
    rw [← Matrix.transpose_mul, show undo g a * after f a = 1 from undo_after n p a hh hd he,
      Matrix.transpose_one]
  have rel : poleMat n p .R a.lo = B * poleMat n p a.rod a.lo * Bᵀ := by
    change basisInv n p .R * product f g .R * (basisInv n p .R)ᵀ =
      B * (basisInv n p a.rod * product f g a.rod * (basisInv n p a.rod)ᵀ) * Bᵀ
    rw [(split f g a).1, (split f g a).2]
    simp only [B, Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (basis n p a.rod)
      (basisInv n p a.rod), hc, ← Matrix.mul_assoc (basisInv n p a.rod)ᵀ (basis n p a.rod)ᵀ,
      ht, ← Matrix.mul_assoc (after f a)ᵀ (undo g a)ᵀ, hu, Matrix.one_mul]
  refine ⟨fun j => B j 2, ?_⟩
  rw [← poleMat_eq n p .R a.lo hh hd he, rel, finitePole n p a hh hd he hs,
    Matrix.mul_smul, Matrix.smul_mul]
  congr 1
  ext i j
  simp [axialProjector, outerSquare, Matrix.mul_apply, Fin.sum_univ_three]

/-- Nonpole symmetry of the right adapted numerator directly from the original spectral matrix. -/
theorem right_numerator_symmetric (n : ℝ) (p : Data) (y : ℝ)
    (hy : ∀ i, y - endpoint p i ≠ 0) (hs : SymmetricData n p) : (numerator n p .R y).IsSymm := by
  let f := fun i => transfer n p i y false
  let g := fun i => transfer n p i y true
  let Q := f .LH*f .HD*f .DE*f .ER
  let U := g .ER*g .DE*g .HD*g .LH
  let C := FourRod.infinityMatrix
  have step (i : Corner) (M : Mat) : g i * (f i * M) = M := by
    rw [← Matrix.mul_assoc, show g i * f i = 1 from transfer_cancel _ _ _ _ (hy i), Matrix.one_mul]
  have inv : U * Q = 1 := by
    simp only [U, Q, Matrix.mul_assoc, step]
    exact transfer_cancel _ _ _ _ (hy .ER)
  have invT : Qᵀ * Uᵀ = 1 := by rw [← Matrix.transpose_mul, inv, Matrix.transpose_one]
  have cc : C * C = 1 ∧ Cᵀ = C := by
    constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;> norm_num [C, FourRod.infinityMatrix]
  have hq : Qᵀ * C = C * Q := by
    have h := (hs y hy).eq
    change (C*Q)ᵀ = C*Q at h
    rwa [Matrix.transpose_mul,cc.2] at h
  have hq' : C*Qᵀ = Q*C := by
    calc
      _ = C*(Qᵀ*C)*C := by simp only [Matrix.mul_assoc, cc.1, Matrix.mul_one]
      _ = _ := by rw [hq, ← Matrix.mul_assoc C C, cc.1, Matrix.one_mul]
  have hu : U*C = C*Uᵀ := by
    calc
      _ = U*(C*Qᵀ)*Uᵀ := by simp only [Matrix.mul_assoc, invT, Matrix.mul_one]
      _ = _ := by rw [hq']; simp only [← Matrix.mul_assoc, inv, Matrix.one_mul]
  have sR : (adaptedF n p .R y).IsSymm := by
    change (basisInv n p .R * (-(U*C)) * (basisInv n p .R)ᵀ)ᵀ =
      basisInv n p .R * (-(U*C)) * (basisInv n p .R)ᵀ
    simp only [Matrix.transpose_mul, Matrix.transpose_neg, Matrix.transpose_transpose, cc.2, ← hu,
      Matrix.mul_assoc]
  rw [adaptedF_fraction _ _ _ hy] at sR
  have hden : den p y ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (hy .LH) (hy .HD)) (hy .DE)) (hy .ER)
  ext i j
  have H := congrFun (congrFun sR.eq i) j
  simpa only [Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul, mul_right_inj' (inv_ne_zero hden)] using H

#print axioms right_pole_square
end
end VacuumBlackHoles.FiveRod.OuterGram
