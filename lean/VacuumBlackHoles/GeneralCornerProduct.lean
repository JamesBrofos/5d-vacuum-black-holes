import VacuumBlackHoles.GeneralTransferDet
import VacuumBlackHoles.GeneralTransferSources
import VacuumBlackHoles.GeneralTimePivotNative

/-! The determinant-square product at any ordinary corner of an arbitrary
single-horizon diagram. The dual mixed entry gives the exterior pressure. -/
namespace VacuumBlackHoles.GeneralTransfer
noncomputable section
open SameSide Matrix
open scoped Matrix

private theorem axis_frame_time (a : R) (ax : Axial a.toFrame) (t : a.basis 0 0=1) :
    a.inv 0 0=1 := by
  have e := congrArg (fun T : M => T 0 0) ax.basis_inv
  simpa [Matrix.mul_apply,Fin.sum_univ_three,t,ax.inv_lower.1,ax.inv_lower.2] using e

private theorem axis_frame_det (a : R) (ax : Axial a.toFrame) (t : a.basis 0 0=1) :
    a.inv.det=spatialDet a.inv := by
  have ti := axis_frame_time a ax t
  simp [Matrix.det_fin_three,spatialDet,ti,ax.inv_lower.1,ax.inv_lower.2]

private theorem relative_det (c : K) (ax : axialCorner c)
    (ta : c.left.basis 0 0=1) (tb : c.right.basis 0 0=1) :
    spatialDet (relativeFrame c.left.toFrame c.right.toFrame) = c.left.inv.det*c.right.inv.det := by
  rw [relativeFrame,spatialDet_mul_left _ _ ax.1.inv_lower,
    axis_frame_det _ ax.1 ta,axis_frame_det _ ax.2 tb,ax.2.inv_det]

theorem corner_dual_product (d : Data) (h : Signed d) (l : List K) (c : K) (r : List K)
    (cut : d.corners=l++c::r) (ax : axialCorner c) (ta : c.left.basis 0 0=1) (tb : c.right.basis 0 0=1) :
    (-2*leftResidue l c r)*(2*rightResidue l c r) =
      (axisCross c.left.toFrame c.right.toFrame)^2*(mixedInverse l r c.left c.right c.atY) 0 0 := by
  let x := c.atY
  let W := SameSide.mixed l c r x
  let A := numerator l (c::r) c.left x
  let B := numerator (l++[c]) r c.right x
  let X := relativeFrame c.left.toFrame c.right.toFrame
  let Y := relativeFrame c.right.toFrame c.left.toFrame
  let D := poleFactors (l++r) x
  let U := mixedInverse l r c.left c.right x
  have cut' : d.corners=(l++[c])++r := by simpa only [List.append_assoc,List.singleton_append] using cut
  have vl (k : K) (hk : k∈l) := all_valid d h k (cut ▸ List.mem_append_left _ hk)
  have vr (k : K) (hk : k∈r) := all_valid d h k (cut' ▸ List.mem_append_right _ hk)
  obtain ⟨nl,nr⟩ := cut_denominators d h l c r cut
  have den : D≠0 := by unfold D; rw [poleFactors_append]; exact mul_ne_zero nl nr
  have sy : B.IsSymm := numerator_symmetric _ _ _ _ (fun k hk => all_valid d h k (cut' ▸ List.mem_append_left _ hk))
    (by rw [←cut']; exact h.symmetry)
  have raw : (-A 2 2)*B 2 2 = X 2 1*Y 2 1*spatialDet W := by
    have e := endpoint_skew_identity l c r ax
    change (-A 2 2)*B 2 2 = X 2 1*Y 2 1*spatialDet W+X 2 1*W 2 2*(B 2 1-B 1 2) at e
    simpa [sy.apply 1 2] using e
  have scaled : spatialDet (mixed l r c.left c.right x) = D⁻¹^2*spatialDet W := by
    rw [normalized_mixed]
    change spatialDet (D⁻¹ • W)=_
    simp [spatialDet]; ring
  have dual := spatialDet_eq_dual _ _ (normalized_inverse l r c.left c.right x
    ax.1.valid ax.2.valid vl vr nl nr).1
  rw [scaled,mixed_det _ _ _ _ _ vl vr nl nr,← relative_det c ax ta tb] at dual
  change D⁻¹^2 * spatialDet W = -(spatialDet X)*U 0 0 at dual
  have det : spatialDet W = -(spatialDet X)*D^2*U 0 0 := by
    field_simp [den] at dual
    linear_combination dual
  have co : spatialDet X*Y 2 1 = -X 2 1 := relative_cofactor _ _ ax.1 ax.2
  rw [←axisCross_sq _ _ ax.1 ax.2]
  change (-2*(A 2 2/(2*D)))*(2*(B 2 2/(2*D))) = (X 2 1)^2*U 0 0
  rw [det] at raw
  field_simp [den]
  linear_combination raw - (X 2 1*D^2*U 0 0)*co

private theorem axis_basis_time (a : R) (h : Axial a.toFrame) (t : a.basis 0 0=1) :
    a.basis *ᵥ timeUnit=timeUnit := by
  funext i; fin_cases i <;> simp [timeUnit,Matrix.mulVec,dotProduct,Fin.sum_univ_three,
    t,h.basis_lower.1,h.basis_lower.2]

/-- Time component of a dual pairing testing the normalized time directions
of the two incident axes. -/
private theorem dual_time (l r : List K) (a b : R) (y : ℝ)
    (ha : Axial a.toFrame) (hb : Axial b.toFrame) (ta : a.basis 0 0=1) (tb : b.basis 0 0=1) :
    (mixedInverse l r a b y) 0 0 =
      (backward r y *ᵥ timeUnit) ⬝ᵥ (central *ᵥ (forward l y *ᵥ timeUnit)) := by
  have read (Z : M) : Zᵀ 0 = Z *ᵥ timeUnit := by
    funext i; simp [Matrix.transpose_apply,timeUnit,Matrix.mulVec,dotProduct,Fin.sum_univ_three]
  change ((backward r y*b.basis)ᵀ * central * (forward l y*a.basis)) 0 0 = _
  let P := backward r y * b.basis
  let Q := forward l y * a.basis
  have id : (Pᵀ * central * Q) 0 0 = (P *ᵥ timeUnit) ⬝ᵥ (central *ᵥ (Q *ᵥ timeUnit)) := by
    rw [←read,←read]
    simp [Matrix.mul_apply,Matrix.mulVec,dotProduct,Fin.sum_univ_three]
    ring
  rw [id]
  simp [P,Q,←Matrix.mulVec_mulVec,axis_basis_time a ha ta,axis_basis_time b hb tb]



private theorem time_unit_dot (z : V) : timeUnit ⬝ᵥ (central *ᵥ z) = z 0 := by
  simp [timeUnit,central,infinityForm,Matrix.mulVec,dotProduct,Fin.sum_univ_three]

private theorem dot_time_unit (z : V) : z ⬝ᵥ (central *ᵥ timeUnit) = z 0 := by
  simp [timeUnit,central,infinityForm,Matrix.mulVec,dotProduct,Fin.sum_univ_three]

/-- At every axis corner to the right of H the suffix consists entirely of
ordinary axial transitions, giving the time value of the forward prefix. -/
theorem corner_product_right (d : Data) (h : Signed d) (l : List K) (c : K) (r : List K)
    (cut : d.corners=l++c::r) (ax : axialCorner c) (ta : c.left.basis 0 0=1) (tb : c.right.basis 0 0=1)
    (suffix : ∀ s∈r, axialCorner s) :
    (-2*leftResidue l c r)*(2*rightResidue l c r) =
      (axisCross c.left.toFrame c.right.toFrame)^2*(forward l c.atY) 0 0 := by
  rw [corner_dual_product d h l c r cut ax ta tb,dual_time l r _ _ _ ax.1 ax.2 ta tb,
    (axis_transfers_fix_time r _ suffix (cut_denominators d h l c r cut).2).2,time_unit_dot]
  simp [timeUnit,Matrix.mulVec,dotProduct,Fin.sum_univ_three]

/-- Reflection reads the inverse suffix at each axis corner to the left of H. -/
theorem corner_product_left (d : Data) (h : Signed d) (l : List K) (c : K) (r : List K)
    (cut : d.corners=l++c::r) (ax : axialCorner c) (ta : c.left.basis 0 0=1) (tb : c.right.basis 0 0=1)
    (leftAxes : ∀ s∈l, axialCorner s) :
    (-2*leftResidue l c r)*(2*rightResidue l c r) =
      (axisCross c.left.toFrame c.right.toFrame)^2*(backward r c.atY) 0 0 := by
  rw [corner_dual_product d h l c r cut ax ta tb,dual_time l r _ _ _ ax.1 ax.2 ta tb,
    (axis_transfers_fix_time l _ leftAxes (cut_denominators d h l c r cut).1).1,dot_time_unit]
  simp [timeUnit,Matrix.mulVec,dotProduct,Fin.sum_univ_three]

#print axioms corner_product_right
#print axioms corner_product_left

#print axioms corner_dual_product
end
end VacuumBlackHoles.GeneralTransfer
