import VacuumBlackHoles.FiveRodCornerLimit

/-! A positive-length witness for the original spectral hypothesis, and the
physical balanced ring as the reduced control at zero winding. -/

namespace VacuumBlackHoles.FiveRod
noncomputable section
open Matrix CornerSpatial

theorem corner_static_signed : SignedCorners 2 reductionWitness := by
  obtain ⟨_,_,_,_,d,e,f,g⟩ := reduction_witness_residues
  refine ⟨by norm_num [reductionWitness,Data.h,lamH], by norm_num [reductionWitness],
    by norm_num [reductionWitness], ?_, by rw [d]; norm_num,
    by rw [e]; norm_num, by rw [f]; norm_num, by rw [g]; norm_num⟩
  intro y hy
  rw [spectral_fraction _ _ hy]
  ext i j
  simp only [Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul]
  congr 1
  fin_cases i <;> fin_cases j <;> first | rfl | (
    norm_num [spectralNumerator, cleared, adj, block, FourRod.adjBlock, FourRod.block,
      FourRod.adjCore, FourRod.core, FourRod.basis, FourRod.basisInv, FourRod.infinityMatrix,
      lower, upper, leftPotential, rightPotential, frame, winding, endpoint,
      Data.h, lamH, reductionWitness] <;> ring)

theorem corner_static_products :
    (-2*residue 2 reductionWitness .D .DE)*(2*residue 2 reductionWitness .E .DE) = 2 ∧
    (-2*residue 2 reductionWitness .E .ER)*(2*residue 2 reductionWitness .R .ER) = 3/2 := by
  have h := corner_static_signed
  have v := corner_products_of_spectral_symmetry 2 reductionWitness h.horizon h.inner h.outer h.symmetry
  have a : cornerPressure reductionWitness reductionWitness.lamD = 2 := by
    norm_num [cornerPressure, reductionWitness]
  have b : cornerPressure reductionWitness (S reductionWitness) = 3/2 := by
    norm_num [cornerPressure, reductionWitness, S]
  rwa [a,b] at v

theorem corner_reduced_ring :
    let z : Data := ⟨balancedRing,0,0,0⟩
    z.e = 0 ∧ cornerPressure z z.lamD = 16/9 ∧
    FourRod.residue 0 balancedRing .finite .third = -2/3 ∧
    FourRod.residue 0 balancedRing .right .third = 2/3 ∧ balance 0 balancedRing = 0 := by
  obtain ⟨_,_,_,_,d,r⟩ := FourRod.six_residues 0 balancedRing
    (by norm_num [lamH,balancedRing]) (by norm_num [balancedRing])
  rw [d,r,balancedRing_spec.2]
  norm_num [cornerPressure, leftTime, balancedRing, Data.h, lamH,
    rDPlus, rRMinus, finiteAxisNumerator, rightAxisNumerator]

#print axioms corner_static_signed
#print axioms corner_static_products
#print axioms corner_reduced_ring
end
end VacuumBlackHoles.FiveRod
