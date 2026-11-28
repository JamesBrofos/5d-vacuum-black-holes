import BlackLens.FiveRodSliceWitness
import BlackLens.FiveRodOuterObstruction

/-! A positive-length rational rotating witness for the original spectral
symmetry and the signed hypotheses of the winding-one axial argument. -/

namespace BlackLens.FiveRod
noncomputable section
open Matrix
open scoped Matrix
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem rotatingWitness_full_symmetry : SymmetricData 1 rationalRotatingWitness := by
  intro y hy
  rw [spectral_fraction _ _ hy]
  apply Matrix.IsSymm.smul
  ext i j
  simp only [Matrix.transpose_apply]
  fin_cases i <;> fin_cases j <;> first | rfl | (
    simp only [spectralNumerator, forward_eq rationalRotatingWitness (by rfl)]
    norm_num [forward, endpoint, FourRod.infinityMatrix, Data.h, lamH, rationalRotatingWitness,
      Matrix.mul_apply, Fin.sum_univ_three, leftPotential, rightPotential]
    ring)

theorem rotatingWitness_signed_symmetric :
    SignedCorners 1 rationalRotatingWitness ∧
    residue 1 rationalRotatingWitness .L .LH < 0 ∧
    residue 1 rationalRotatingWitness .H .LH < 0 ∧
    0 < residue 1 rationalRotatingWitness .D .HD := by
  obtain ⟨l,k,_,d,p,r,q,u⟩ := rotatingWitness_endpoint_signs
  obtain ⟨hd,he,hh,_,_⟩ := rotatingWitness_lengths_spin
  exact ⟨⟨by rw [hh];norm_num,hd,he,rotatingWitness_full_symmetry,p,r,q,u⟩,l,k,d⟩

#print axioms rotatingWitness_full_symmetry
#print axioms rotatingWitness_signed_symmetric
end
end BlackLens.FiveRod
