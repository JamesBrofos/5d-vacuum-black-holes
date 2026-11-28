import VacuumBlackHoles.GeneralTransferDual
import VacuumBlackHoles.SameSideDeterminants

/-! Determinants of normalized mixed frames and the spatial minor dual
to the time entry of the inverse matrix. -/
namespace VacuumBlackHoles.GeneralTransfer
noncomputable section
open SameSide Matrix
open scoped Matrix

theorem normalized_dets (xs : List K) (y : ℝ) (valid : ∀ c∈xs,validCorner c)
    (nz : poleFactors xs y≠0) : (forward xs y).det=1 ∧ (backward xs y).det=1 := by
  have b : (backward xs y).det=1 := by
    rw [backward,Matrix.det_smul,backward_det xs y valid]
    simp [nz]
  refine ⟨?_,b⟩
  have prod := congrArg Matrix.det (inverses xs y valid nz).1
  simpa [Matrix.det_mul,b] using prod

theorem mixed_det (l r : List K) (a b : R) (y : ℝ)
    (vl : ∀ c∈l,validCorner c) (vr : ∀ c∈r,validCorner c)
    (nl : poleFactors l y≠0) (nr : poleFactors r y≠0) :
    (mixed l r a b y).det= -(a.inv.det*b.inv.det) := by
  have left := (normalized_dets l y vl nl).2
  have right := (normalized_dets r y vr nr).1
  have mid : central.det = -1 := by norm_num [central,infinityForm,Matrix.det_fin_three]
  simp [mixed,paired,Matrix.det_mul,left,right,mid]

theorem same_rod_det (l r : List K) (a : R) (y : ℝ) (unit : a.inv.det^2=1)
    (vl : ∀ c∈l,validCorner c) (vr : ∀ c∈r,validCorner c)
    (nl : poleFactors l y≠0) (nr : poleFactors r y≠0) : (mixed l r a a y).det= -1 := by
  rw [mixed_det _ _ _ _ _ vl vr nl nr,← sq,unit]

theorem spatialDet_eq_dual (A B : M) (inv : A*B=1) : spatialDet A=A.det*B 0 0 := by
  have eq : A.adjugate=A.det • B := by
    calc A.adjugate = A.adjugate*(A*B) := by rw [inv,Matrix.mul_one]
         _ = A.det • B := by rw [←Matrix.mul_assoc,Matrix.adjugate_mul,Matrix.smul_mul,Matrix.one_mul]
  have entry := congrArg (fun T : M => T 0 0) eq
  simpa [spatialDet,Matrix.adjugate_fin_three] using entry

#print axioms normalized_dets
#print axioms mixed_det
#print axioms spatialDet_eq_dual
end
end VacuumBlackHoles.GeneralTransfer
