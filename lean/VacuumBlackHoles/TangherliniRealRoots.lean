import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! Scalar characteristic factors for the two Weyl endpoints of the static
Tangherlini solution. The negative-sheet factor is differentiated independently. -/
namespace VacuumBlackHoles.PublishedExamples.Tangherlini.RealRoots
noncomputable section

def axial (d u v : ℝ) := d+v-u
def radius (d u v : ℝ) := Real.sqrt ((axial d u v)^2+4*u*v)
def n (d u v : ℝ) := (radius d u v+axial d u v)/2
def p (d u v : ℝ) := (radius d u v-axial d u v)/2
def f (d u v : ℝ) := u+n d u v
def q (d u v : ℝ) := v+p d u v

theorem radius_sum (d u v : ℝ) : radius d u v = n d u v+p d u v := by
  unfold n p
  ring

theorem axial_diff (d u v : ℝ) : axial d u v = n d u v-p d u v := by
  unfold n p
  ring

variable {d u v : ℝ}

private theorem radicand_pos (d : ℝ) (hu : 0 < u) (hv : 0 < v) :
    0 < (axial d u v)^2+4*u*v := by positivity

theorem radius_pos (d : ℝ) (hu : 0 < u) (hv : 0 < v) : 0 < radius d u v :=
  Real.sqrt_pos.2 (radicand_pos d hu hv)

theorem roots_pos (d : ℝ) (hu : 0 < u) (hv : 0 < v) : 0 < n d u v ∧ 0 < p d u v := by
  have lt : |axial d u v| < radius d u v := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) (by nlinarith [mul_pos hu hv])
  have bounds := abs_lt.mp lt
  constructor <;> simp only [n,p] <;> linarith [bounds.1,bounds.2]

theorem factors_pos (d : ℝ) (hu : 0 < u) (hv : 0 < v) : 0 < f d u v ∧ 0 < q d u v :=
  ⟨add_pos hu (roots_pos d hu hv).1,add_pos hv (roots_pos d hu hv).2⟩

theorem roots_product (d : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) : n d u v * p d u v = u*v := by
  have sq := Real.sq_sqrt (show 0 ≤ (axial d u v)^2+4*u*v by positivity)
  unfold n p radius
  nlinarith

theorem cross_sheet (d : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) : n d u v*q d u v = v*f d u v := by
  unfold q f
  linear_combination roots_product d hu hv

theorem stationary_entry (y : ℝ) (hu : 0 < u) (hv : 0 < v) :
    (p (y-1) u v+n y u v)⁻¹-1 = -n (y-1) u v/n y u v := by
  have hn := (roots_pos y hu hv).1
  have hp := (roots_pos (y-1) hu hv).2
  have hd : n y u v - p y u v - (n (y-1) u v-p (y-1) u v) = 1 := by
    rw [← axial_diff,← axial_diff]
    unfold axial
    ring
  field_simp [hn.ne',(add_pos hp hn).ne']
  linear_combination -(n y u v)*hd - roots_product y hu.le hv.le + roots_product (y-1) hu.le hv.le

private theorem axial_u (d u v : ℝ) : HasDerivAt (fun s => axial d s v) (-1) u := by
  simpa [axial] using (hasDerivAt_id' u).const_sub (d+v)

private theorem axial_v (d u v : ℝ) : HasDerivAt (axial d u) 1 v := by
  exact ((hasDerivAt_id' v).const_add d).sub_const u

theorem n_u (d : ℝ) (hu : 0 < u) (hv : 0 < v) :
    HasDerivAt (fun s => n d s v) ((v-n d u v)/radius d u v) u := by
  have h := (((axial_u d u v).pow 2).add (((hasDerivAt_id' u).const_mul 4).mul_const v)).sqrt
    (radicand_pos d hu hv).ne'
  apply ((h.add (axial_u d u v)).div_const 2).congr_deriv
  change (_ / (2 * radius d u v) + -1) / 2 = _
  unfold n
  field_simp [(radius_pos d hu hv).ne']
  ring

theorem n_v (d : ℝ) (hu : 0 < u) (hv : 0 < v) :
    HasDerivAt (n d u) (f d u v/radius d u v) v := by
  have h := (((axial_v d u v).pow 2).add ((hasDerivAt_id' v).const_mul (4*u))).sqrt
    (radicand_pos d hu hv).ne'
  apply ((h.add (axial_v d u v)).div_const 2).congr_deriv
  change (_ / (2 * radius d u v) + 1) / 2 = _
  unfold f n
  field_simp [(radius_pos d hu hv).ne']
  ring

theorem p_u (d : ℝ) (hu : 0 < u) (hv : 0 < v) :
    HasDerivAt (fun s => p d s v) (q d u v/radius d u v) u := by
  have h := (n_u d hu hv).sub (axial_u d u v)
  have ident (s : ℝ) : n d s v-axial d s v=p d s v := by rw [axial_diff]; ring
  change HasDerivAt (fun s => n d s v-axial d s v) _ u at h
  simp only [ident] at h
  apply h.congr_deriv
  field_simp [(radius_pos d hu hv).ne']
  rw [radius_sum]
  unfold q
  ring

theorem p_v (d : ℝ) (hu : 0 < u) (hv : 0 < v) :
    HasDerivAt (p d u) ((u-p d u v)/radius d u v) v := by
  have h := (n_v d hu hv).sub (axial_v d u v)
  have ident : (fun s => n d u s-axial d u s) = p d u := by
    funext s
    rw [axial_diff]
    ring
  change HasDerivAt (fun s => n d u s-axial d u s) _ v at h
  rw [ident] at h
  apply h.congr_deriv
  field_simp [(radius_pos d hu hv).ne']
  rw [radius_sum]
  unfold f
  ring

/-- Scalar logarithmic metric derivatives in the physical variables t and z. -/
def timeRate (d u v : ℝ) := 1/(radius d u v*n d u v)
def spaceRate (d u v : ℝ) := 2/radius d u v

theorem f_u (d : ℝ) (hu : 0 < u) (hv : 0 < v) :
    HasDerivAt (fun s => f d s v) (v*timeRate d u v*f d u v) u := by
  apply ((hasDerivAt_id' u).add (n_u d hu hv)).congr_deriv
  unfold timeRate f
  field_simp [(radius_pos d hu hv).ne',(roots_pos d hu hv).1.ne']
  rw [radius_sum]
  nlinarith [roots_product d hu.le hv.le]

theorem f_v (d : ℝ) (hu : 0 < u) (hv : 0 < v) :
    HasDerivAt (f d u) (spaceRate d u v/2*f d u v) v := by
  apply ((n_v d hu hv).const_add u).congr_deriv
  unfold spaceRate
  ring

theorem q_u (d : ℝ) (hu : 0 < u) (hv : 0 < v) :
    HasDerivAt (fun s => q d s v) (q d u v/radius d u v) u :=
  (p_u d hu hv).const_add v

theorem q_v (d : ℝ) (hu : 0 < u) (hv : 0 < v) :
    HasDerivAt (q d u) (u*q d u v/(radius d u v*p d u v)) v := by
  apply ((hasDerivAt_id' v).add (p_v d hu hv)).congr_deriv
  field_simp [(radius_pos d hu hv).ne',(roots_pos d hu hv).2.ne']
  rw [radius_sum]
  unfold q
  nlinarith [roots_product d hu.le hv.le]

end
end VacuumBlackHoles.PublishedExamples.Tangherlini.RealRoots
