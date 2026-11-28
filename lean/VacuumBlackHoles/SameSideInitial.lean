import VacuumBlackHoles.SameSideAxial
import Mathlib.Tactic.Ring

/-! The two initial backward matrices of a horizon-first chain, before any
axis-axis corner. The only surviving exterior potential is the time component. -/
namespace VacuumBlackHoles.SameSide
open Matrix
open scoped Matrix
variable {R : Type*} [CommRing R]

def leftRod (b : R × R) : Rod R := ⟨⟨1,1⟩,0,(0,0),b⟩

def firstSteps (p : Data R) (b : R × R) (A : Rod R) : List (Corner R) :=
  [⟨0,leftRod b,p.horizon⟩,⟨p.h,p.horizon,A⟩]

def pressureNumerator (p : Data R) (b y : R) := y^2+(1-p.h)*y+p.j2*b

def horizonCollected (p : Data R) (y : R) : Mat R :=
  !![y-1,-p.w1,-p.w2; p.j1,y+p.j1*p.w1,p.j1*p.w2;
    p.j2,p.j2*p.w1,y+p.j2*p.w2]

theorem horizon_collected (p : Data R) (y : R) :
    p.horizon.block p.horizon.upper (y-p.h) * p.horizon.adj p.horizon.lower y =
      horizonCollected p y := by
  have basis : p.horizon.inv*p.horizon.basis=1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Data.horizon]
  simp only [Frame.block,Frame.adj,Matrix.mul_assoc]
  rw [←Matrix.mul_assoc p.horizon.inv p.horizon.basis,basis,Matrix.one_mul]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [horizonCollected,Data.horizon,Data.h,core,adjCore,Matrix.mul_apply,
      Fin.sum_univ_three] <;> ring

theorem horizon_left_spatial (p : Data R) (b : R × R) (y : R) :
    spatialDet (horizonCollected p y*(leftRod b).block b y) = -y*pressureNumerator p b.1 y := by
  simp [spatialDet,horizonCollected,leftRod,Frame.block,core,pressureNumerator,Data.h,
    Matrix.mul_apply,Fin.sum_univ_three]
  ring

theorem initial_spatial (p : Data R) (b : R × R) (A : Rod R) (ha : Axial A.toFrame) (y : R) :
    spatialDet (backwardProduct (firstSteps p b A) y) = y*(y-p.h)*pressureNumerator p b.1 y := by
  have grouped : backwardProduct (firstSteps p b A) y =
      A.adj A.lower (y-p.h) *
        ((p.horizon.block p.horizon.upper (y-p.h)*p.horizon.adj p.horizon.lower y) *
        (leftRod b).block b y) := by
    simp [firstSteps,Corner.backward,Matrix.mul_assoc,leftRod]
  rw [grouped,spatialDet_mul_left _ _ (ha.adj_lower _ _),ha.adj_det,horizon_collected,horizon_left_spatial]
  ring

#print axioms initial_spatial
end VacuumBlackHoles.SameSide
