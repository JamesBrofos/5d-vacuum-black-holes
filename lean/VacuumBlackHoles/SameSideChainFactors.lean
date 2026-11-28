import VacuumBlackHoles.SameSideChainData
import VacuumBlackHoles.SameSidePolynomialDegree

/-! Collected factors, two leading coefficients, and the last physical
rows of the two original adapted matrices. -/
namespace VacuumBlackHoles.SameSide.Chain
noncomputable section
open Matrix Polynomial
open scoped Matrix

def Data.full (p : Data) (y : ℝ) := grouped 0 p.finite y
def Data.short (p : Data) (y : ℝ) := grouped 0 p.preRods y
def Data.V (p : Data) := polynomialMatrix (offsets 0 p.finite)
def Data.T (p : Data) := polynomialMatrix (offsets 0 p.preRods)
def Data.delta (p : Data) (y : ℝ) := y-p.Z
def Data.project (p : Data) (T : M) (i : Fin 3) := p.m*T 1 i+p.t*T 2 i

theorem full_eval (p : Data) (h : Signed p) (y : ℝ) (i j : Fin 3) :
    (p.V i j).eval y=p.full y i j :=
  congrArg (fun A : M => A i j) (polynomial_grouped 0 p.finite y (valid_finite p h))

theorem short_eval (p : Data) (h : Signed p) (y : ℝ) (i j : Fin 3) :
    (p.T i j).eval y=p.short y i j :=
  congrArg (fun A : M => A i j) (polynomial_grouped 0 p.preRods y
    (fun a ha => valid_finite p h a (finite_append p ▸ List.mem_append_left _ ha)))

theorem frame_coefficients (a : R) (h : NormalAxis a) :
    jump a 0 0=0 ∧ jump a 0 1=a.inv 2 1*a.upper.1 := by
  simp [jump,jumpCore,Matrix.mul_apply,Fin.sum_univ_three,h.frame.basis_upper.1,
    h.frame.basis_upper.2,h.frame.inv_lower.2,h.time,mul_comm]

theorem horizon_coefficients (p : Data) : jump p.H 0 0= -1 ∧ jump p.H 0 1= -p.w1 := by
  constructor <;> simp [jump,jumpCore,Data.H,SameSide.Data.horizon,SameSide.Data.h,Data.charges,
    Matrix.mul_apply,Fin.sum_univ_three] <;> ring

theorem offset_sum (rs : List R) (z : ℝ) (i j : Fin 3) :
    (offsets z rs).sum i j=(rs.map fun a => jump a i j).sum-(starts z rs).sum*(1:M) i j := by
  induction rs generalizing z with
  | nil => simp [offsets,starts]
  | cons a rs ih => simp [offsets,starts,ih];ring

theorem full_coefficients (p : Data) (h : Signed p) :
    (offsets 0 p.finite).sum 0 0= -1-(starts 0 p.finite).sum ∧
    (offsets 0 p.finite).sum 0 1= -p.alpha := by
  have z : (p.axes.map fun a => jump a 0 0)=(p.axes.map fun _ => (0:ℝ)) :=
    List.map_congr_left (fun a ha => (frame_coefficients a (h.axes a ha)).1)
  have e : (p.axes.map fun a => jump a 0 1)=(p.axes.map fun a => a.inv 2 1*a.upper.1) :=
    List.map_congr_left (fun a ha => (frame_coefficients a (h.axes a ha)).2)
  constructor
  · rw [offset_sum]
    simp [Data.finite,(horizon_coefficients p).1,z]
  · rw [offset_sum]
    simp [Data.finite,(horizon_coefficients p).2,e,Data.alpha]
    ring

theorem full_top (p : Data) (i j : Fin 3) : Top (p.V i j) (p.inner.length+2) ((1:M) i j) := by
  simpa [Data.V,offsets_length,Data.finite,Data.axes] using matrix_top (offsets 0 p.finite) i j

theorem short_top (p : Data) (i j : Fin 3) : Top (p.T i j) (p.inner.length+1) ((1:M) i j) := by
  simpa [Data.T,offsets_length,Data.preRods] using matrix_top (offsets 0 p.preRods) i j

theorem full_two (p : Data) (i j : Fin 3) :
    TwoTop (p.V i j) (p.inner.length+1) ((1:M) i j) ((offsets 0 p.finite).sum i j) := by
  have len : (offsets 0 p.finite).length=p.inner.length+2 := by
    simp [offsets_length,Data.finite,Data.axes]
  cases e : offsets 0 p.finite with
  | nil => simp [e] at len
  | cons B xs =>
    have n : xs.length=p.inner.length+1 := by simp only [e,List.length_cons] at len;omega
    simpa only [Data.V,e,n] using matrix_two_top B xs i j

theorem full_last (p : Data) (h : Signed p) (y : ℝ) :
    p.full y=((y-p.Y) • (1:M)+jump p.last)*p.short y := by
  rw [Data.full,finite_append,grouped_append]
  simp only [grouped,Matrix.one_mul]
  rw [collected_one p.last (signed_last p h).frame.valid (signed_last p h).gauge]
  rfl

theorem project_full (p : Data) (h : Signed p) (y : ℝ) (i : Fin 3) :
    p.project (p.full y) i=p.delta y*p.project (p.short y) i := by
  have f := signed_last p h
  let F := (y-p.Y) • (1:M)+jump p.last
  have row (A : M) (j : Fin 3) : (p.last.inv*A) 2 j=p.project A j := by
    simp [Data.project,Data.m,Data.t,Matrix.mul_apply,Fin.sum_univ_three,f.frame.inv_lower.2]
  have core : p.last.inv*F=(y-p.Y) • p.last.inv+jumpCore p.last.upper p.last.length*p.last.inv := by
    simp only [F,jump,Matrix.mul_add,Matrix.mul_smul,Matrix.mul_one,←Matrix.mul_assoc,f.frame.valid.2,
      Matrix.one_mul]
  rw [full_last p h,←row,←row]
  change (p.last.inv*(F*p.short y)) 2 i=p.delta y*(p.last.inv*p.short y) 2 i
  rw [←Matrix.mul_assoc,core,add_mul,Matrix.smul_mul,Matrix.mul_assoc]
  simp [jumpCore,Matrix.mul_apply,Matrix.vecMul_apply_eq_sum,Fin.sum_univ_three,Data.delta,(upper_positions p).1]
  ring

def Data.rightRaw (p : Data) (y : ℝ) (V : M) : M :=
  -(p.right.inv*p.right.adj p.right.lower (p.delta y)*V*p.L.block p.L.upper y*
    infinityForm*p.right.invᵀ)

def Data.lastRaw (p : Data) (y : ℝ) (T : M) : M :=
  -((adjCore p.last.lower (y-p.Y)*p.last.inv)*T*p.L.block p.L.upper y*infinityForm*
    (p.right.block p.right.lower (p.delta y))ᵀ*(adjCore p.last.upper (p.delta y)*p.last.inv)ᵀ)

theorem right_grouped (p : Data) (y : ℝ) : p.rightNum y=p.rightRaw y (p.full y) := by
  simp only [Data.rightNum,numerator,source_corners,backward_grouped,forward_nil,Matrix.transpose_one,
    Matrix.mul_one,sub_zero,Data.Z,Data.full,Data.delta,Data.rightRaw,Matrix.mul_assoc]

theorem last_grouped (p : Data) (h : Signed p) (y : ℝ) : p.lastNum y=p.lastRaw y (p.short y) := by
  have frame (b : ℝ × ℝ) (w : ℝ) : p.last.inv*p.last.adj b w = adjCore b w*p.last.inv := by
    simp only [Frame.adj,←Matrix.mul_assoc,(signed_last p h).frame.valid.2,Matrix.one_mul]
  have term : p.terminal.forward y=p.last.adj p.last.upper (p.delta y)*
      p.right.block p.right.lower (p.delta y) := rfl
  simp only [Data.lastNum,numerator,Data.before,finite_append,backward_grouped,sub_zero,forward_cons,
    forward_nil,Matrix.mul_one,term,Matrix.transpose_mul]
  simp only [Data.lastRaw,Data.short,Data.Y,Matrix.transpose_mul]
  have htr := congrArg Matrix.transpose (frame p.last.upper (p.delta y))
  simp only [Matrix.transpose_mul] at htr
  simp only [Matrix.mul_assoc,htr]
  rw [←Matrix.mul_assoc p.last.inv (p.last.adj _ _) _,frame,Matrix.mul_assoc]

#print axioms full_coefficients
#print axioms project_full
#print axioms last_grouped
end
end VacuumBlackHoles.SameSide.Chain
