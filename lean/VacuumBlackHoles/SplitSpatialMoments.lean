import VacuumBlackHoles.SplitEnergyColumns
import VacuumBlackHoles.FiveRodOneOuterMinor

/-! Removal of the two exterior poles leaves the two opposite-signed middle squares. -/
namespace VacuumBlackHoles.Split
noncomputable section
open Matrix
open scoped Matrix

def Data.unshift (p : Data) : Mat := !![1,p.beta,0;0,1,0;0,0,1]
def Data.axisT (p : Data) := p.s+p.a^2-1-(p.a+p.z)^2/p.q

def Data.middleMatrix (p : Data) : Mat :=
  !![-1-p.ell*p.beta^2,-p.ell*p.beta,0;
    -p.ell*p.beta,1-p.ell-1/p.q,p.a-(p.a+p.z)/p.q;
    0,p.a-(p.a+p.z)/p.q,p.axisT]

private theorem end_vector (p : Data) (h : Signed p) :
    p.unshift *ᵥ (p.rows p.Z *ᵥ p.leftVector .ER)=
      (p.q)⁻¹ • ![0,1,p.a+p.z] := by
  have pos : p.q≠0 := by dsimp [Data.q];linarith [h.ep]
  have zz : p.Z≠0 := by dsimp [Data.Z,Data.Y];linarith [h.horizon,h.d,h.e]
  have tc (i : Fin 3) : p.leftVector .ER i= ![0,p.rightX,1] i / p.q := by
    apply (eq_div_iff pos).2
    simpa [mul_comm] using terminal_column p h i
  ext i;fin_cases i <;>
    simp [Data.unshift,Data.rows,Matrix.mulVec,dotProduct,Fin.sum_univ_three,tc,Data.z]
  all_goals (field_simp [zz,pos];ring)

private theorem square_shift (p : Data) (q : ℝ) (v : Vec) :
    p.unshift*(q • square v)*p.unshiftᵀ=q • square (p.unshift *ᵥ v) := by
  rw [Matrix.mul_smul,Matrix.smul_mul,FiveRod.OuterGram.square_congruence]

theorem middle_squares (p : Data) (h : Signed p) :
    ∃ H D : Vec,p.middleMatrix=(-p.upperH) • square H+p.upperD • square D := by
  let H := p.rows (p.atY .HE)*ᵥ p.leftVector .HE
  let D := p.rows (p.atY .DH)*ᵥ p.leftVector .DH
  let E := p.rows p.Z*ᵥ p.leftVector .ER
  have mom := sumGram_eq p h
  rw [Data.sumGram,gram_first p h,gram_upper p h .DH (by decide),gram_upper p h .HE (by decide),
    gram_upper p h .ER (by decide)] at mom
  change diagonal ![0,2*p.r .L .LD,2*p.r .D .LD]+(2*p.r .D .DH) • square D+
    (2*p.r .H .HE) • square H+(2*p.r .E .ER) • square E=atInfinity p at mom
  let U := p.unshift
  have shifted := congrArg (fun M : Mat => U*M*Uᵀ) mom
  simp only [mul_add,add_mul,show ∀ z v,U*(z • square v)*Uᵀ=z • square (U *ᵥ v) from square_shift p] at shifted
  have endE : U*ᵥ E=p.q⁻¹ • ![0,1,p.a+p.z] := end_vector p h
  rw [endE] at shifted
  refine ⟨U*ᵥ H,U*ᵥ D,?_⟩
  have neg : (-p.upperH) • square (U*ᵥ H)+p.upperD • square (U*ᵥ D) =
      U*diagonal ![0,2*p.r .L .LD,2*p.r .D .LD]*Uᵀ+
        (2*p.r .E .ER) • square (p.q⁻¹ • ![0,1,p.a+p.z])-U*atInfinity p*Uᵀ := by
    rw [←shifted];unfold Data.upperH Data.upperD;module
  rw [neg]
  have q0 : p.q≠0 := by dsimp [Data.q];linarith [h.ep]
  have eq : 2*p.r .E .ER= -p.q := by unfold Data.q;ring
  rw [eq]
  ext i j;fin_cases i <;> fin_cases j <;>
    simp [Data.middleMatrix,Data.axisT,U,Data.unshift,atInfinity,Data.ell,Data.s,square,
      FiveRod.OuterGram.outerSquare,Matrix.diagonal_mul,Matrix.transpose_apply,Matrix.vecMul_apply_eq_sum,Fin.sum_univ_three] <;>
    field_simp [q0] <;> ring

theorem middle_det_and_minor (p : Data) (h : Signed p) :
    p.middleMatrix.det=0 ∧ 0≤p.axisT := by
  obtain ⟨H,D,eq⟩ := middle_squares p h
  have n : -p.upperH<0 := by dsimp [Data.upperH];linarith [h.hp]
  have d : 0<p.upperD := by dsimp [Data.upperD];linarith [h.dp]
  constructor
  · rw [eq];simp [Matrix.det_fin_three,square,FiveRod.OuterGram.outerSquare];ring
  have m := FiveRod.OneAxes.two_signed_minor (-p.upperH) p.upperD H D n d 0 2
  rw [←eq] at m
  simp [FiveRod.OneAxes.principalMinor,Data.middleMatrix] at m
  have el : 0<p.ell := by dsimp [Data.ell];linarith [h.l]
  have pos : 0<1+p.ell*p.beta^2 := by positivity
  by_contra! bad
  nlinarith [mul_neg_of_pos_of_neg pos bad]

theorem spatial_identity (p : Data) (h : Signed p) :
    (p.a-(p.a+p.z)/p.q)^2=p.axisT*(1-p.ell/(1+p.ell*p.beta^2)-1/p.q) := by
  have el : 0<p.ell := by dsimp [Data.ell];linarith [h.l]
  have tm : 0<1+p.ell*p.beta^2 := by positivity
  have q0 : p.q≠0 := by dsimp [Data.q];linarith [h.ep]
  have m := (middle_det_and_minor p h).1
  simp [Data.middleMatrix,Matrix.det_fin_three] at m
  field_simp [tm.ne',q0] at m ⊢
  linear_combination m

theorem balanced_spatial_identity (p : Data) (h : Signed p) (left : p.ell=p.s) :
    0≤p.axisT ∧ (1+p.ell*p.beta^2)*((p.ell-1)*(p.q-1)-p.z^2)=p.ell*p.q*p.axisT := by
  obtain ⟨m,t⟩ := middle_det_and_minor p h
  have q0 : p.q≠0 := by dsimp [Data.q];linarith [h.ep]
  refine ⟨t,?_⟩
  simp [Data.middleMatrix,Matrix.det_fin_three] at m
  unfold Data.axisT at m ⊢
  rw [←left] at m ⊢
  field_simp [q0] at m ⊢
  apply (mul_left_cancel₀ q0)
  linear_combination -m

#print axioms middle_squares
#print axioms spatial_identity
#print axioms balanced_spatial_identity
end
end VacuumBlackHoles.Split
