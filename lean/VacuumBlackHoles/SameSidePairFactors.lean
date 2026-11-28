import VacuumBlackHoles.SameSidePairMatrices
import Mathlib.Tactic.Module

/-! The collected reverse factors, with an arbitrary inner primitive frame.
Only the two exterior time coefficients enter the leading moments. -/
namespace VacuumBlackHoles.SameSide.Pair
noncomputable section
open Matrix
open scoped Matrix

def coreJump (b : ℝ × ℝ) (length : ℝ) : Mat := !![0,0,b.1;0,0,b.2;0,0,-length]

def Data.jump (p : Data) (a : Index) : Mat :=
  (p.rod a).basis*coreJump (p.rod a).upper (p.rod a).length*(p.rod a).inv

def Data.innerFactor (p : Data) (y : ℝ) := (y-p.h) • (1:Mat)+p.jump .D
def Data.outerFactor (p : Data) (y : ℝ) := (y-p.Y) • (1:Mat)+p.jump .E
def Data.short (p : Data) (y : ℝ) := p.innerFactor y*horizonCollected p.charges y
def Data.full (p : Data) (y : ℝ) := p.outerFactor y*p.short y

private theorem collected (a : Frame ℝ) (ha : a.Valid) (b : ℝ × ℝ) (z d y : ℝ) :
    a.block b (y-(z+d))*a.adj (0,0) (y-z) =
      (y-z) • (1:Mat)+a.basis*coreJump b d*a.inv := by
  have e : core b (y-(z+d))*adjCore (0,0) (y-z)=(y-z) • (1:Mat)+coreJump b d := by
    ext i j;fin_cases i <;> fin_cases j <;> simp [core,adjCore,coreJump]
    ring
  simp only [Frame.block,Frame.adj,Matrix.mul_assoc]
  rw [←Matrix.mul_assoc a.inv a.basis,ha.2,Matrix.one_mul,←Matrix.mul_assoc (core b _) (adjCore _ _),e]
  simp only [add_mul,mul_add,Matrix.smul_mul,Matrix.one_mul,Matrix.mul_smul,ha.1]

theorem inner_collected (p : Data) (h : Signed p) (y : ℝ) :
    (p.rod .D).block (p.rod .D).upper (y-p.Y)*(p.rod .D).adj (0,0) (y-p.h)=p.innerFactor y :=
  collected _ h.frame.valid _ _ _ _

theorem outer_collected (p : Data) (y : ℝ) :
    (p.rod .E).block (p.rod .E).upper (y-p.Z)*(p.rod .E).adj (0,0) (y-p.Y)=p.outerFactor y :=
  collected _ (finite_axial _).valid _ _ _ _

theorem time_coefficients (p : Data) (h : Signed p) :
    p.jump .D 0 0=0 ∧ p.jump .D 0 1=p.f0*p.innerFrame.inv 2 1 ∧
    p.jump .E 0 0=0 ∧ p.jump .E 0 1=p.g0*p.m := by
  simp [Data.jump,Data.rod,coreJump,finiteRod,Matrix.mul_apply,Fin.sum_univ_three,
    h.frame.basis_upper.1,h.frame.basis_upper.2,h.frame.inv_lower.2,h.timeBasis]

theorem full_expansions (p : Data) (h : Signed p) : ∃ A B C R T : Mat,
    (∀ y, p.full y=y^3 • (1:Mat)+y^2 • A+y • B+C) ∧
    (∀ y, p.short y=y^2 • (1:Mat)+y • R+T) ∧
    A 0 0= -1-p.h-p.Y ∧ A 0 1= -p.alpha := by
  let H := horizonCollected p.charges 0
  let D := p.jump .D-p.h • (1:Mat)
  let E := p.jump .E-p.Y • (1:Mat)
  have fh (y : ℝ) : horizonCollected p.charges y=y • (1:Mat)+H := by
    ext i j;fin_cases i <;> fin_cases j <;> simp [H,horizonCollected,sub_eq_add_neg]
  have fd (y : ℝ) : p.innerFactor y=y • (1:Mat)+D := by unfold Data.innerFactor D;module
  have fe (y : ℝ) : p.outerFactor y=y • (1:Mat)+E := by unfold Data.outerFactor E;module
  obtain ⟨dt,dx,et,ex⟩ := time_coefficients p h
  refine ⟨E+D+H,D*H+E*(D+H),E*(D*H),D+H,D*H,?_,?_,?_,?_⟩
  · intro y
    simp only [Data.full,Data.short,fh,fd,fe,mul_add,add_mul,Matrix.smul_mul,Matrix.mul_smul,
      one_mul,mul_one]
    module
  · intro y
    simp only [Data.short,fh,fd,mul_add,add_mul,Matrix.smul_mul,Matrix.mul_smul,one_mul,mul_one]
    module
  · simp [E,D,H,dt,et,horizonCollected];ring
  · simp [E,D,H,dx,ex,horizonCollected,Data.alpha,Data.charges];ring

def Data.project (p : Data) (M : Mat) (i : Fin 3) := p.m*M 1 i+M 2 i

theorem project_outer (p : Data) (T : Mat) (y : ℝ) (i : Fin 3) :
    p.project (p.outerFactor y*T) i=(y-p.Z)*p.project T i := by
  simp [Data.project,Data.outerFactor,Data.jump,Data.rod,finiteRod,coreJump,Data.Z,
    FiveRod.CornerSpatial.Z,Matrix.mul_apply,Fin.sum_univ_three]
  ring

def Data.rightRaw (p : Data) (y : ℝ) (V : Mat) : Mat :=
  -((p.rod .R).inv*(p.rod .R).adj (p.rod .R).lower (y-p.Z)*V*
    (p.rod .L).block (p.rod .L).upper y*infinityForm*(p.rod .R).invᵀ)

def Data.outerRaw (p : Data) (y : ℝ) (T : Mat) : Mat :=
  -((p.rod .E).inv*(p.rod .E).adj (0,0) (y-p.Y)*T*
    (p.rod .L).block (p.rod .L).upper y*infinityForm*
    ((p.rod .R).block (p.rod .R).lower (y-p.Z))ᵀ*
    ((p.rod .E).adj (p.rod .E).upper (y-p.Z))ᵀ*(p.rod .E).invᵀ)

theorem right_grouped (p : Data) (h : Signed p) (y : ℝ) : p.num .R y=p.rightRaw y (p.full y) := by
  have hc : (p.rod .H).block (p.rod .H).upper (y-p.h)*(p.rod .H).adj (p.rod .H).lower y=
      horizonCollected p.charges y := horizon_collected _ _
  have hz : (p.rod .D).lower=(0,0) := rfl
  have eh : (p.rod .E).lower=(0,0) := rfl
  simp only [Data.full,Data.short,←inner_collected p h,←outer_collected p,←hc,Data.num,Data.prefix,
    Data.suffix,numerator,forward_nil,backward_cons,backward_nil,Matrix.one_mul,Matrix.transpose_one,
    Matrix.mul_one,Corner.backward,Data.corner,FiveRod.lower,FiveRod.upper,hz,eh,Data.rightRaw,
    Matrix.mul_assoc,Data.atY,FiveRod.endpoint,sub_zero]
  rfl

theorem outer_grouped (p : Data) (h : Signed p) (y : ℝ) : p.num .E y=p.outerRaw y (p.short y) := by
  have hc : (p.rod .H).block (p.rod .H).upper (y-p.h)*(p.rod .H).adj (p.rod .H).lower y=
      horizonCollected p.charges y := horizon_collected _ _
  have hz : (p.rod .D).lower=(0,0) := rfl
  have eh : (p.rod .E).lower=(0,0) := rfl
  simp only [Data.short,←inner_collected p h,←hc,Data.num,Data.prefix,Data.suffix,numerator,
    forward_cons,forward_nil,backward_cons,backward_nil,Matrix.one_mul,Matrix.mul_one,
    Corner.forward,Corner.backward,Data.corner,FiveRod.lower,FiveRod.upper,hz,eh,Data.outerRaw,
    Matrix.transpose_mul,Matrix.mul_assoc,Data.atY,FiveRod.endpoint,sub_zero]
  rfl

#print axioms full_expansions
#print axioms right_grouped
#print axioms outer_grouped
end
end VacuumBlackHoles.SameSide.Pair
