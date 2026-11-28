import VacuumBlackHoles.SameSideTransport
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! Full determinants of the original upper and lower common-endpoint
factors. The result holds before imposing spectral symmetry. -/
namespace VacuumBlackHoles.SameSide
noncomputable section
open Matrix
open scoped Matrix

theorem original_determinants (a : Frame ℝ) (ha : a.Valid) (b : ℝ × ℝ) (y : ℝ) :
    (a.block b y).det=y ∧ (a.adj b y).det=y^2 := by
  have h := congrArg Matrix.det ha.1
  simp only [Matrix.det_mul,Matrix.det_one] at h
  have coreD : (core b y).det=y := by simp [core,Matrix.det_fin_three]
  have adjD : (adjCore b y).det=y^2 := by simp [adjCore,Matrix.det_fin_three];ring
  constructor <;> simp only [Frame.block,Frame.adj,Matrix.det_mul,coreD,adjD] <;>
    first | linear_combination y*h | linear_combination y^2*h

theorem backward_det (cs : List (Corner ℝ)) (y : ℝ) (valid : ∀ c∈cs,validCorner c) :
    (backwardProduct cs y).det=(poleFactors cs y)^3 := by
  induction cs with
  | nil => simp
  | cons c cs ih =>
    have hc := valid c (.head _)
    rw [backward_cons,poleFactors_cons,Matrix.det_mul,ih (fun k hk => valid k (.tail _ hk)),
      Corner.backward,Matrix.det_mul,(original_determinants _ hc.2 _ _).2,
      (original_determinants _ hc.1 _ _).1]
    ring

theorem whole_right_det (cs : List (Corner ℝ)) (R : Rod ℝ) (y : ℝ)
    (valid : ∀ c∈cs,validCorner c) (unimodular : (R.inv.det)^2=1) :
    (numerator cs [] R y).det= -(poleFactors cs y)^3 := by
  have c : (infinityForm : Mat ℝ).det=1 := by norm_num [infinityForm,Matrix.det_fin_three]
  simp only [numerator,forward_nil,Matrix.transpose_one,Matrix.det_neg,
    Fintype.card_fin,Matrix.det_mul,Matrix.det_transpose,c,backward_det cs y valid,mul_one]
  linear_combination -(poleFactors cs y)^3*unimodular

#print axioms whole_right_det
end
end VacuumBlackHoles.SameSide
