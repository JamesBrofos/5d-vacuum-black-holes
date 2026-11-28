import VacuumBlackHoles.FiveRodSpectral

/-! Symmetry of the original spectral equation on each adapted rod, including
the numerator at a pole. -/

namespace VacuumBlackHoles.FiveRod
noncomputable section
open Matrix Filter
open scoped Matrix Topology

private theorem block_cancel (n : ℝ) (p : Data) (a : Rod) (b : ℝ × ℝ) {y : ℝ}
    (hy : y ≠ 0) :
    (block n p a b y)⁻¹ * block n p a b y = 1 := by
  change (FourRod.block _ _ _ _ _)⁻¹ * FourRod.block _ _ _ _ _ = 1
  rw [FourRod.block_inverse _ _ _ _ hy, Matrix.smul_mul, FourRod.block_adj_mul,
    smul_smul, inv_mul_cancel₀ hy, one_smul]

private theorem junction_cancel (n : ℝ) (p : Data) (i : Corner) (y : ℝ)
    (hy : y - endpoint p i ≠ 0) :
    transfer n p i y true * transfer n p i y false = 1 := by
  simp only [transfer, Bool.false_eq_true, ↓reduceIte]
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc (block _ _ _ _ _) _ _,
    mul_eq_one_comm.2 (block_cancel _ _ _ _ hy), Matrix.one_mul,
    block_cancel _ _ _ _ hy]

private def before (f : Corner → Mat) : Rod → Mat
  | .L => 1 | .H => f .LH | .D => f .LH * f .HD
  | .E => f .LH * f .HD * f .DE | .R => f .LH * f .HD * f .DE * f .ER

private def undo (g : Corner → Mat) : Rod → Mat
  | .L => 1 | .H => g .LH | .D => g .HD * g .LH
  | .E => g .DE * g .HD * g .LH | .R => g .ER * g .DE * g .HD * g .LH

private def afterRod (f : Corner → Mat) : Rod → Mat
  | .L => f .LH * f .HD * f .DE * f .ER | .H => f .HD * f .DE * f .ER
  | .D => f .DE * f .ER | .E => f .ER | .R => 1

private theorem undo_before (f g : Corner → Mat) (inv : ∀ i, g i * f i = 1) (a : Rod) :
    undo g a * before f a = 1 := by
  have step (i : Corner) (T : Mat) : g i * (f i * T) = T := by
    rw [← Matrix.mul_assoc, inv, Matrix.one_mul]
  cases a <;> simp only [undo, before, Matrix.mul_assoc, Matrix.one_mul, step, inv]

private theorem symm_contraction (C A P T : Mat) (c : Cᵀ = C) (c2 : C*C = 1)
    (undoes : A*P = 1) (h : (C*(P*T)).IsSymm) : (-(A*C)*Tᵀ).IsSymm := by
  change (C*(P*T))ᵀ = C*(P*T) at h
  rw [Matrix.transpose_mul, c] at h
  have rel : C*(P*T)ᵀ = (P*T)*C := by
    calc
      _ = C*((P*T)ᵀ*C)*C := by
        simp only [Matrix.mul_assoc, c2, Matrix.mul_one]
      _ = C*(C*(P*T))*C := by rw [h]
      _ = _ := by rw [← Matrix.mul_assoc C C _, c2, Matrix.one_mul]
  have at' : Pᵀ*Aᵀ = 1 := by rw [← Matrix.transpose_mul, undoes, Matrix.transpose_one]
  have eq : A*C*Tᵀ = T*C*Aᵀ := by
    calc
      _ = A*(C*(P*T)ᵀ)*Aᵀ := by simp only [Matrix.transpose_mul, Matrix.mul_assoc, at', Matrix.mul_one]
      _ = A*((P*T)*C)*Aᵀ := by rw [rel]
      _ = _ := by simp only [← Matrix.mul_assoc, undoes, Matrix.one_mul]
  change (-(A*C)*Tᵀ)ᵀ = -(A*C)*Tᵀ
  simpa only [Matrix.transpose_mul, Matrix.transpose_neg, Matrix.transpose_transpose, c,
    Matrix.neg_mul, Matrix.mul_neg, neg_inj, Matrix.mul_assoc] using eq.symm

/-- The full data condition is imposed on the original, unadapted product at
each nonpole spectral parameter. It gives symmetry of every adapted numerator. -/
theorem cornerNumerator_symmetric (n : ℝ) (p : Data) (a : Rod) (i : Corner)
    (hh : 0 < p.h) (hd : 0 < p.lamD) (he : 0 < p.e) (hs : SymmetricData n p) :
    (numerator n p a (endpoint p i)).IsSymm := by
  have cc : FourRod.infinityMatrixᵀ = FourRod.infinityMatrix ∧
      FourRod.infinityMatrix * FourRod.infinityMatrix = 1 := by
    constructor <;> ext u v <;> fin_cases u <;> fin_cases v <;>
      simp [FourRod.infinityMatrix, Matrix.mul_apply, Fin.sum_univ_three]
  have away (j : Corner) : ∀ᶠ x in 𝓝[≠] (endpoint p i), x-endpoint p j ≠ 0 := by
    by_cases ij : i=j
    · subst j
      have hmem : ∀ᶠ x in 𝓝[≠] (endpoint p i), x ≠ endpoint p i := self_mem_nhdsWithin
      exact hmem.mono (fun _ hx => sub_ne_zero.mpr hx)
    · simpa only [sub_ne_zero] using
        (eventually_ne_nhdsWithin (sub_ne_zero.mp (endpoint_distinct p hh hd he i j ij)) :
          ∀ᶠ x in 𝓝[≠] (endpoint p i), x ≠ endpoint p j)
  have near : ∀ᶠ x in 𝓝[≠] (endpoint p i), (numerator n p a x).IsSymm := by
    filter_upwards [away .LH, away .HD, away .DE, away .ER] with x hl hh' hd' he'
    have hx (j : Corner) : x-endpoint p j ≠ 0 := by cases j <;> assumption
    let f := fun j => transfer n p j x false
    let g := fun j => transfer n p j x true
    have hs' : (FourRod.infinityMatrix*(before f a*afterRod f a)).IsSymm := by
      have := hs x hx
      cases a <;> simpa only [spectral, before, afterRod, f, Matrix.one_mul, Matrix.mul_one,
        Matrix.mul_assoc] using this
    have hprod : (product f g a).IsSymm := by
      have hu := undo_before f g (fun j => junction_cancel n p j x (hx j)) a
      have H := symm_contraction FourRod.infinityMatrix _ _ _ cc.1 cc.2 hu hs'
      cases a <;> simpa only [product, before, undo, afterRod, Matrix.one_mul, Matrix.mul_one,
        Matrix.transpose_one] using H
    have ha : (adaptedF n p a x).IsSymm := by
      change (basisInv n p a*(product f g a)*(basisInv n p a)ᵀ)ᵀ =
        basisInv n p a*(product f g a)*(basisInv n p a)ᵀ
      rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
        hprod.eq, Matrix.mul_assoc]
    rw [adaptedF_fraction _ _ _ hx] at ha
    have hden : den p x ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero hl hh') hd') he'
    ext u v
    have H := congrFun (congrFun ha.eq u) v
    simpa only [Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul, mul_right_inj' (inv_ne_zero hden)] using H
  ext u v
  have c (a' b' : Fin 3) := (continuous_numerator n p a).matrix_elem a' b'
  exact tendsto_nhds_unique ((c v u).continuousAt.continuousWithinAt.tendsto)
    (((c u v).continuousAt.continuousWithinAt.tendsto).congr' (near.mono fun _ H =>
      (congrFun (congrFun H.eq u) v).symm))

#print axioms cornerNumerator_symmetric
end
end VacuumBlackHoles.FiveRod
