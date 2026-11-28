import VacuumBlackHoles.SplitGramMatrices

/-! Two exact rational controls for the opposite-side original matrix system. -/
namespace VacuumBlackHoles.Split
noncomputable section
open Matrix
open scoped Matrix

def staticLens : Data := ⟨1,-1,5/7,5/7,0,0,0,0,0,-1/7,0,1/7⟩
def rotatingSphere : Data := ⟨0,0,9/25,1,1,0,4/5,0,1/5,0,0,0⟩

def Data.ordered (p : Data) : Fin 8 → ℝ :=
  ![p.r .L .LD,p.r .D .LD,p.r .D .DH,p.r .H .DH,p.r .H .HE,p.r .E .HE,p.r .E .ER,p.r .R .ER]

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 20000 in
private theorem signed_spectral (p : Data) (which : p=staticLens ∨ p=rotatingSphere) :
    SymmetricData p := by
  intro y
  change (C*p.fwd y).IsSymm
  rw [forward_group]
  ext i j
  simp only [Matrix.transpose_apply]
  rcases which with rfl|rfl <;> fin_cases i <;> fin_cases j <;> first | rfl | (
    norm_num [staticLens,rotatingSphere,Data.full,Data.lastTwo,Data.finite,Data.jump,
      Data.atY,FiniteRod.hi,Data.leftAdj,Data.rightBlock,Data.frame,Data.upper,Data.lower,Data.Z,
      Data.Y,Data.h,Data.beta,Data.leftX,Data.rightT,Data.rightX,SameSide.Frame.block,
      SameSide.Frame.adj,SameSide.core,SameSide.adjCore,SameSide.infinityForm,Matrix.mul_apply,
      Matrix.vecMul_apply_eq_sum,Fin.sum_univ_three]
    all_goals ring
    all_goals simp)

local macro "residues_at" : tactic =>
  `(tactic| norm_num [Data.ordered,Data.r,Data.pole,Data.num,product,Data.step,Data.other,
    Data.atY,Corner.hi,Corner.lo,Data.frame,Data.upper,Data.lower,Data.Z,Data.Y,Data.h,Data.beta,
    Data.leftX,Data.rightT,Data.rightX,SameSide.Frame.block,SameSide.Frame.adj,SameSide.core,
    SameSide.adjCore,SameSide.infinityForm,staticLens,rotatingSphere,Matrix.mul_apply,
    Matrix.vecMul_apply_eq_sum,Fin.sum_univ_three])

set_option maxHeartbeats 5000000 in
theorem static_entries : staticLens.ordered= ![-3/10,2,-15/8,-1/2,1/2,15/8,-2,3/10] := by
  ext i;fin_cases i <;> residues_at

set_option maxHeartbeats 5000000 in
theorem rotating_entries : rotatingSphere.ordered= ![-7/39,27/4,-25/2,-1/3,1/4,7/25,-39/50,25/36] := by
  ext i;fin_cases i <;> residues_at

private theorem signed_of_entries (p : Data) (hd : 0<p.d) (hh : 0<p.h) (he : 0<p.e)
    (hs : SymmetricData p) (V : Fin 8 → ℝ) (hv : p.ordered=V)
    (s : V 0<0 ∧ 0<V 1 ∧ V 2<0 ∧ V 3<0 ∧ 0<V 4 ∧ 0<V 5 ∧ V 6<0 ∧ 0<V 7) : Signed p := by
  rw [←hv] at s
  exact ⟨hd,hh,he,hs,s.1,s.2.1,s.2.2.1,s.2.2.2.1,s.2.2.2.2.1,s.2.2.2.2.2.1,
    s.2.2.2.2.2.2.1,s.2.2.2.2.2.2.2⟩

theorem signed_static_lens : Signed staticLens := by
  apply signed_of_entries _ (by norm_num [staticLens]) (by norm_num [Data.h,staticLens])
    (by norm_num [staticLens]) (signed_spectral _ (Or.inl rfl)) _ static_entries
  norm_num

theorem signed_rotating_sphere : Signed rotatingSphere ∧ rotatingSphere.j1=1 ∧ rotatingSphere.j2=0 := by
  refine ⟨?_,rfl,rfl⟩
  apply signed_of_entries _ (by norm_num [rotatingSphere]) (by norm_num [Data.h,rotatingSphere])
    (by norm_num [rotatingSphere]) (signed_spectral _ (Or.inr rfl)) _ rotating_entries
  norm_num

def LowerGauges (p : Data) :=
  p.pole .D .LD 2 0=0 ∧ p.pole .D .LD 2 1=0 ∧ p.pole .H .DH 2 0=0 ∧
  p.pole .H .DH 2 1=0 ∧ p.pole .E .HE 2 0=0 ∧ p.pole .E .HE 2 1=0

set_option maxHeartbeats 5000000 in
theorem witness_lower_gauges : LowerGauges staticLens ∧ LowerGauges rotatingSphere := by
  constructor <;> unfold LowerGauges <;> residues_at

#print axioms signed_static_lens
#print axioms signed_rotating_sphere
end
end VacuumBlackHoles.Split
