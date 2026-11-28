import BlackLens.FiveRodWindingSlice

namespace BlackLens.FiveRod
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000

/-- Zero-winding static data at positive lengths with all retained matrix hypotheses. -/
theorem windingZero_witness : ∃ p : Data, p.j2=0 ∧ 0<p.lamD ∧ 0<p.e ∧ 0<p.h ∧
    0<residue 0 p .E .DE ∧ 0<residue 0 p .R .ER ∧
    gaugeEntry 0 p .HD 1=0 ∧ gaugeEntry 0 p .DE 1=0 ∧
    skew 0 p .ER 0 2=0 ∧ skew 0 p .ER 1 2=0 := by
  let p : Data := ⟨⟨1/6,0,-1/12,0,0,0,0⟩,1/2,0,1/6⟩
  refine ⟨p,rfl,by norm_num [p],by norm_num [p],by norm_num [p,Data.h,lamH],?_⟩
  norm_num [p,residue,gaugeEntry,skew,entry,numerator,spectralNumerator,adapt,product,
    cleared,adj,block,FourRod.adjBlock,FourRod.block,FourRod.adjCore,FourRod.core,basis,
    basisInv,FourRod.basis,FourRod.basisInv,FourRod.infinityMatrix,lower,upper,leftPotential,
    rightPotential,frame,winding,other,endpoint,Data.h,lamH, Matrix.transpose_apply,
    Matrix.mul_apply, Matrix.vecMul_apply_eq_sum, Fin.sum_univ_three]

/-- Negative-winding static data at positive lengths with all retained matrix hypotheses. -/
theorem negativeWinding_witness : ∃ p : Data, p.j2=0 ∧ 0<p.lamD ∧ 0<p.e ∧ 0<p.h ∧
    0<residue (-1) p .E .DE ∧ 0<residue (-1) p .R .ER ∧
    gaugeEntry (-1) p .HD 1=0 ∧ gaugeEntry (-1) p .DE 1=0 ∧
    skew (-1) p .ER 0 2=0 ∧ skew (-1) p .ER 1 2=0 := by
  let p : Data := ⟨⟨1/25,0,-1/75,0,0,0,0⟩,2/5,0,1/10⟩
  refine ⟨p,rfl,by norm_num [p],by norm_num [p],by norm_num [p,Data.h,lamH],?_⟩
  norm_num [p,residue,gaugeEntry,skew,entry,numerator,spectralNumerator,adapt,product,
    cleared,adj,block,FourRod.adjBlock,FourRod.block,FourRod.adjCore,FourRod.core,basis,
    basisInv,FourRod.basis,FourRod.basisInv,FourRod.infinityMatrix,lower,upper,leftPotential,
    rightPotential,frame,winding,other,endpoint,Data.h,lamH, Matrix.transpose_apply,
    Matrix.mul_apply, Matrix.vecMul_apply_eq_sum, Fin.sum_univ_three]

#print axioms windingZero_witness
#print axioms negativeWinding_witness
end
end BlackLens.FiveRod
