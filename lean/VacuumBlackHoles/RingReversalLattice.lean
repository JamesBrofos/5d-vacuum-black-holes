import VacuumBlackHoles.RingReversalFrames

/-! Reversal preserves the time normalization and primitive lattice in the
original angular basis up to the coordinate transposition. -/
namespace VacuumBlackHoles.GeneralTransfer.Reversal
noncomputable section
open SameSide PublishedGeometry Matrix
open scoped Matrix

theorem normal (a : R) (ha : Chain.NormalAxis a) : Chain.NormalAxis (axis a) := by
  have q := ha.frame
  have low : lowerTimeZero swap := ⟨rfl,rfl⟩
  have upp : upperTimeZero swap := ⟨rfl,rfl⟩
  have upper (A B : M) (l : upperTimeZero A) (r : upperTimeZero B) : upperTimeZero (A*B) := by
    simp [upperTimeZero,Matrix.mul_apply,Fin.sum_univ_three,l.1,l.2,r.1,r.2]
  refine ⟨⟨lowerTimeZero_mul low q.basis_lower,upper _ _ upp q.basis_upper,
    lowerTimeZero_mul q.inv_lower low,upper _ _ q.inv_upper upp,?_,?_,?_⟩,?_,ha.gauge,ha.positive⟩
  · change swap*a.basis*(a.inv*swap)=1
    rw [Matrix.mul_assoc,cancel _ _ q.basis_inv,swap_sq]
  · change a.inv*swap*(swap*a.basis)=1
    rw [Matrix.mul_assoc,cancel _ _ swap_sq,q.inv_basis]
  · change (spatialDet (swap*a.basis))^2=1
    rw [spatialDet_mul_left _ _ low,show spatialDet swap= -1 by norm_num [swap,spatialDet],mul_pow,q.determinant]
    norm_num
  · simpa [axis,swap,Matrix.mul_apply,Matrix.vecMul,dotProduct,Fin.sum_univ_three] using ha.time

theorem mirror_axes (d : Data) (h : Signed d) : ∀a∈(mirror d).axes,Chain.NormalAxis a := by
  intro a ha
  simp only [mirror,Data.axes,List.mem_append,List.mem_map,List.mem_reverse] at ha
  rcases ha with ⟨x,hx,rfl⟩|⟨x,hx,rfl⟩
  · exact normal _ (h.axes x (List.mem_append_right _ hx))
  · exact normal _ (h.axes x (List.mem_append_left _ hx))

def swapPeriod (v : PrimitiveAxis) : PrimitiveAxis := ⟨v.second,v.first,v.primitive.symm⟩
def swapVector (v : General.Vec) : General.Vec := ![v 1,v 0]
theorem axis_direction (a : R) : direction (axis a)=swapVector (direction a) := by
  funext i
  fin_cases i <;> simp [direction,axis,swapVector,swap,Matrix.mul_apply,Fin.sum_univ_three]
theorem period_vector (v : PrimitiveAxis) : (swapPeriod v).vector=swapVector v.vector := rfl

theorem lattice (d : Data) (h : AdmissibleLattice d) : AdmissibleLattice (mirror d) := by
  obtain ⟨l,r,le,ri,lc,rc⟩ := h
  refine ⟨r.reverse.map swapPeriod,l.reverse.map swapPeriod,?_,?_,?_,?_⟩
  · simp only [mirror,List.map_map,Function.comp_def,axis_direction,period_vector,List.map_reverse]
    exact congrArg List.reverse (by simpa [List.map_map,Function.comp_def] using congrArg (List.map swapVector) ri)
  · simp only [mirror,List.map_map,Function.comp_def,axis_direction,period_vector,List.map_reverse]
    exact congrArg List.reverse (by simpa [List.map_map,Function.comp_def] using congrArg (List.map swapVector) le)
  · have e : (leftExterior::r.reverse.map swapPeriod)=((r++[rightExterior]).reverse.map swapPeriod) := by
      simp [swapPeriod,leftExterior,rightExterior]
    rw [e,List.isChain_map,List.isChain_reverse]
    apply rc.imp
    intro a b hab
    simpa [swapPeriod,PrimitiveAxis.determinant,mul_comm] using hab
  · have e : (l.reverse.map swapPeriod++[rightExterior])=((leftExterior::l).reverse.map swapPeriod) := by
      simp [swapPeriod,leftExterior,rightExterior]
    rw [e,List.isChain_map,List.isChain_reverse]
    apply lc.imp
    intro a b hab
    simpa [swapPeriod,PrimitiveAxis.determinant,mul_comm] using hab

end
end VacuumBlackHoles.GeneralTransfer.Reversal
