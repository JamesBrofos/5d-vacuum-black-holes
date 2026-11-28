import VacuumBlackHoles.SameSideMatrices
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! Spatial principal determinants of the original axis transfer factors,
in arbitrary unimodular axial frames and for arbitrary list lengths. -/
namespace VacuumBlackHoles.SameSide
open Matrix
open scoped Matrix
variable {R : Type*} [CommRing R]

def spatialDet (A : Mat R) : R := A 1 1*A 2 2-A 1 2*A 2 1
def lowerTimeZero (A : Mat R) : Prop := A 1 0=0 ∧ A 2 0=0
def upperTimeZero (A : Mat R) : Prop := A 0 1=0 ∧ A 0 2=0

structure Axial (a : Frame R) : Prop where
  basis_lower : lowerTimeZero a.basis
  basis_upper : upperTimeZero a.basis
  inv_lower : lowerTimeZero a.inv
  inv_upper : upperTimeZero a.inv
  basis_inv : a.basis*a.inv=1
  inv_basis : a.inv*a.basis=1
  determinant : (spatialDet a.basis)^2=1

theorem lowerTimeZero_mul {A B : Mat R} (ha : lowerTimeZero A) (hb : lowerTimeZero B) :
    lowerTimeZero (A*B) := by
  simp [lowerTimeZero,Matrix.mul_apply,Fin.sum_univ_three,ha.1,ha.2,hb.1,hb.2]

theorem lowerTimeZero_transpose {A : Mat R} (ha : lowerTimeZero A) : upperTimeZero Aᵀ := ha

theorem spatialDet_mul_left (A B : Mat R) (ha : lowerTimeZero A) :
    spatialDet (A*B) = spatialDet A*spatialDet B := by
  simp only [spatialDet,Matrix.mul_apply,Fin.sum_univ_three,ha.1,ha.2,zero_mul,zero_add]
  ring

theorem spatialDet_mul_right (A B : Mat R) (hb : upperTimeZero B) :
    spatialDet (A*B) = spatialDet A*spatialDet B := by
  simp only [spatialDet,Matrix.mul_apply,Fin.sum_univ_three,hb.1,hb.2,mul_zero,zero_add]
  ring

@[simp] theorem spatialDet_one : spatialDet (1 : Mat R) = 1 := by
  simp [spatialDet]
@[simp] theorem spatialDet_transpose (M : Mat R) : spatialDet Mᵀ=spatialDet M := by
  simp [spatialDet,mul_comm]
@[simp] theorem spatialDet_neg (M : Mat R) : spatialDet (-M)=spatialDet M := by
  simp [spatialDet]

theorem Axial.det_pair {a : Frame R} (ha : Axial a) :
    spatialDet a.basis*spatialDet a.inv = 1 := by
  rw [←spatialDet_mul_left _ _ ha.basis_lower,ha.basis_inv,spatialDet_one]

theorem Axial.inv_det {a : Frame R} (ha : Axial a) : spatialDet a.inv = spatialDet a.basis := by
  calc
    _ = (spatialDet a.basis)^2*spatialDet a.inv := by rw [ha.determinant,one_mul]
    _ = spatialDet a.basis*(spatialDet a.basis*spatialDet a.inv) := by ring
    _ = _ := by rw [ha.det_pair,mul_one]

private theorem core_lower (b : R × R) (x : R) : lowerTimeZero (core b x) := ⟨rfl,rfl⟩
private theorem adjCore_lower (b : R × R) (x : R) : lowerTimeZero (adjCore b x) := ⟨rfl,rfl⟩

theorem Axial.block_lower {a : Frame R} (ha : Axial a) (b : R × R) (x : R) :
    lowerTimeZero (a.block b x) :=
  lowerTimeZero_mul (lowerTimeZero_mul ha.basis_lower (core_lower b x)) ha.inv_lower

theorem Axial.adj_lower {a : Frame R} (ha : Axial a) (b : R × R) (x : R) :
    lowerTimeZero (a.adj b x) :=
  lowerTimeZero_mul (lowerTimeZero_mul ha.basis_lower (adjCore_lower b x)) ha.inv_lower

theorem Axial.block_det {a : Frame R} (ha : Axial a) (b : R × R) (x : R) :
    spatialDet (a.block b x) = -x := by
  rw [Frame.block,spatialDet_mul_left _ _ (lowerTimeZero_mul ha.basis_lower (core_lower b x)),
    spatialDet_mul_left _ _ ha.basis_lower]
  have e : spatialDet (core b x) = -x := by simp [spatialDet,core]
  rw [e,mul_right_comm,ha.det_pair,one_mul]

theorem Axial.adj_det {a : Frame R} (ha : Axial a) (b : R × R) (x : R) :
    spatialDet (a.adj b x) = -x := by
  rw [Frame.adj,spatialDet_mul_left _ _ (lowerTimeZero_mul ha.basis_lower (adjCore_lower b x)),
    spatialDet_mul_left _ _ ha.basis_lower]
  have e : spatialDet (adjCore b x) = -x := by simp [spatialDet,adjCore]
  rw [e,mul_right_comm,ha.det_pair,one_mul]

def axialCorner (c : Corner R) : Prop := Axial c.left.toFrame ∧ Axial c.right.toFrame

theorem axial_forward (c : Corner R) (hc : axialCorner c) (y : R) :
    lowerTimeZero (c.forward y) ∧ spatialDet (c.forward y)=(y-c.atY)^2 := by
  refine ⟨lowerTimeZero_mul (hc.1.adj_lower _ _) (hc.2.block_lower _ _),?_⟩
  rw [Corner.forward,spatialDet_mul_left _ _ (hc.1.adj_lower _ _),hc.1.adj_det,hc.2.block_det]
  ring

theorem axial_backward (c : Corner R) (hc : axialCorner c) (y : R) :
    lowerTimeZero (c.backward y) ∧ spatialDet (c.backward y)=(y-c.atY)^2 := by
  refine ⟨lowerTimeZero_mul (hc.2.adj_lower _ _) (hc.1.block_lower _ _),?_⟩
  rw [Corner.backward,spatialDet_mul_left _ _ (hc.2.adj_lower _ _),hc.2.adj_det,hc.1.block_det]
  ring

def poleFactors (cs : List (Corner R)) (y : R) := (cs.map (fun c => y-c.atY)).prod

@[simp] theorem forward_nil (y : R) : forwardProduct [] y=1 := rfl
@[simp] theorem backward_nil (y : R) : backwardProduct [] y=1 := rfl
@[simp] theorem forward_cons (c : Corner R) (cs : List (Corner R)) (y : R) :
    forwardProduct (c::cs) y = c.forward y * forwardProduct cs y := rfl
@[simp] theorem backward_cons (c : Corner R) (cs : List (Corner R)) (y : R) :
    backwardProduct (c::cs) y = backwardProduct cs y * c.backward y := by
  simp [backwardProduct]
@[simp] theorem poleFactors_nil (y : R) : poleFactors [] y=1 := rfl
@[simp] theorem poleFactors_cons (c : Corner R) (cs : List (Corner R)) (y : R) :
    poleFactors (c::cs) y = (y-c.atY)*poleFactors cs y := rfl

theorem forward_spatial (cs : List (Corner R)) (y : R) (h : ∀ c ∈ cs, axialCorner c) :
    lowerTimeZero (forwardProduct cs y) ∧ spatialDet (forwardProduct cs y)=(poleFactors cs y)^2 := by
  induction cs with
  | nil => simp [lowerTimeZero]
  | cons c cs ih =>
    obtain ⟨z,d⟩ := axial_forward c (h c (.head _)) y
    obtain ⟨zs,ds⟩ := ih (fun k hk => h k (.tail _ hk))
    rw [forward_cons,poleFactors_cons,spatialDet_mul_left _ _ z,d,ds,mul_pow]
    exact ⟨lowerTimeZero_mul z zs,rfl⟩

theorem backward_spatial (cs : List (Corner R)) (y : R) (h : ∀ c ∈ cs, axialCorner c) :
    lowerTimeZero (backwardProduct cs y) ∧ spatialDet (backwardProduct cs y)=(poleFactors cs y)^2 := by
  induction cs with
  | nil => simp [lowerTimeZero]
  | cons c cs ih =>
    obtain ⟨z,d⟩ := axial_backward c (h c (.head _)) y
    obtain ⟨zs,ds⟩ := ih (fun k hk => h k (.tail _ hk))
    rw [backward_cons,poleFactors_cons,spatialDet_mul_left _ _ zs,d,ds,mul_pow,mul_comm]
    exact ⟨lowerTimeZero_mul zs z,rfl⟩

theorem finite_axial (a : Axis R) : Axial (finiteRod a).toFrame := by
  constructor <;> first | exact ⟨rfl,rfl⟩ | (
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [finiteRod,Matrix.mul_apply,Fin.sum_univ_three]) | (
    simp [finiteRod,spatialDet])

theorem right_axial (p : Data R) : Axial p.right.toFrame := by
  constructor <;> first | exact ⟨rfl,rfl⟩ | (
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Data.right,Matrix.mul_apply,Fin.sum_univ_three]) | (
    simp [Data.right,spatialDet])

#print axioms forward_spatial
#print axioms backward_spatial
end VacuumBlackHoles.SameSide
