import VacuumBlackHoles.FiveRodCornerControls

/-! A necessary condition independent of both finite spatial jumps. -/
namespace VacuumBlackHoles.FiveRod
noncomputable section
open CornerSpatial

private def projection (p : Data) (s : ℝ) (v : Vec) := pr p (p.h+s) v/(p.h+s)
def discL (n : ℝ) (p : Data) := p.lamD * projection p (S p) (D n)
def discM (n : ℝ) (p : Data) := S p * projection p p.lamD (D n)
def discK (n : ℝ) (p : Data) := discL n p * projection p p.lamD (E n) -
  discM n p * projection p (S p) (E n)

def cornerDiscriminant (n : ℝ) (p : Data) (r u : ℝ) :=
  (discL n p*r+discK n p)^2-4*discL n p*discM n p*r*(u-cornerShift n p)

private theorem q_projection (n : ℝ) (p : Data) (s : ℝ) (hs : 0<s) (hh : 0<p.h) :
    cornerQ n p s = X p/s*projection p s (D n)-projection p s (E n) := by
  unfold cornerQ projection pr lambda D E
  dsimp only
  field_simp [hs.ne', (add_pos hh hs).ne']
  ring

private theorem projection_relation (n : ℝ) (p : Data) (h : SignedCorners n p) :
    discM n p * cornerQ n p (S p) = discL n p * cornerQ n p p.lamD+discK n p := by
  have hs : 0 < S p := add_pos h.inner h.outer
  rw [q_projection _ _ _ hs h.horizon, q_projection _ _ _ h.inner h.horizon]
  unfold discK discL discM
  field_simp [hs.ne', h.inner.ne']
  ring

private theorem square_identity (l m k r u a b H : ℝ)
    (rel : m*b = l*a+k) (couple : r*u = r*H+(r-a)*b) :
    (l*r+k)^2-4*l*m*r*(u-H) = (2*l*a-l*r+k)^2 := by
  linear_combination -4*l*(r-a)*rel - 4*l*m*couple

theorem corner_discriminant_square (n : ℝ) (p : Data) (h : SignedCorners n p) :
    let r := 2*residue n p .E .DE
    let u := 2*residue n p .R .ER
    cornerDiscriminant n p r u = (2*discL n p*cornerQ n p p.lamD-discL n p*r+discK n p)^2 :=
  square_identity _ _ _ _ _ _ _ _ (projection_relation n p h)
    (corner_coupling_of_spectral_symmetry n p h.horizon h.inner h.outer h.symmetry)

theorem corner_discriminant_nonneg (n : ℝ) (p : Data) (h : SignedCorners n p) :
    0 ≤ cornerDiscriminant n p (2*residue n p .E .DE) (2*residue n p .R .ER) := by
  rw [corner_discriminant_square n p h]
  exact sq_nonneg _

/-- Joint balance fixes each positive residue to the corresponding square root. -/
theorem joint_discriminant_nonneg (n : ℝ) (p : Data) (h : SignedCorners n p)
    (hin : residue n p .D .DE + residue n p .E .DE = 0)
    (hout : residue n p .E .ER + residue n p .R .ER = 0) :
    0 ≤ cornerDiscriminant n p (Real.sqrt (cornerPressure p p.lamD))
      (Real.sqrt (cornerPressure p (S p))) := by
  obtain ⟨a,b⟩ := corner_products_of_spectral_symmetry n p h.horizon h.inner h.outer h.symmetry
  have a' : cornerPressure p p.lamD = (2*residue n p .E .DE)^2 := by
    linear_combination -a - 4*residue n p .E .DE*hin
  have b' : cornerPressure p (S p) = (2*residue n p .R .ER)^2 := by
    linear_combination -b - 4*residue n p .R .ER*hout
  rw [a', b', Real.sqrt_sq (by linarith [h.eMinus]), Real.sqrt_sq (by linarith [h.rMinus])]
  exact corner_discriminant_nonneg n p h

theorem static_discriminant_control :
    SignedCorners 2 reductionWitness ∧
    cornerDiscriminant 2 reductionWitness (2*residue 2 reductionWitness .E .DE)
      (2*residue 2 reductionWitness .R .ER) = 16 := by
  refine ⟨corner_static_signed, ?_⟩
  obtain ⟨_, _, _, _, _, e, _, r⟩ := reduction_witness_residues
  rw [e,r]
  norm_num [cornerDiscriminant, discL, discM, discK, cornerShift, projection, pr, D, E,
    Y, Z, S, Data.h, lamH, reductionWitness]

#print axioms corner_discriminant_square
#print axioms corner_discriminant_nonneg
#print axioms joint_discriminant_nonneg
#print axioms static_discriminant_control
end
end VacuumBlackHoles.FiveRod
