import VacuumBlackHoles.SameSideMatrices
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The outer Gram inequality for an arbitrary finite list of positive poles
and an arbitrary primitive terminal direction (p,t). -/
namespace VacuumBlackHoles.SameSide
noncomputable section
open Matrix
open scoped Matrix

def poleSquare (v : Fin 3 → ℝ) : Mat ℝ := fun i j => v i*v j

def outerMoment (a p t u q : ℝ) : Mat ℝ :=
  !![a^2-1,a,a*p; a,1-u,p; a*p,p,p^2-t^2+q]

private def quadratic (M : Mat ℝ) (r x y : ℝ) : ℝ :=
  r*(M 0 0*r+M 0 1*x+M 0 2*y) + x*(M 1 0*r+M 1 1*x+M 1 2*y) +
    y*(M 2 0*r+M 2 1*x+M 2 2*y)

private theorem quadratic_add (M N : Mat ℝ) (r x y : ℝ) :
    quadratic (M+N) r x y = quadratic M r x y + quadratic N r x y := by
  simp only [quadratic,Matrix.add_apply]
  ring

private theorem quadratic_negative (M : Mat ℝ) (r x y : ℝ) :
    quadratic (-M) r x y = -quadratic M r x y := by
  simp only [quadratic,Matrix.neg_apply]
  ring

private theorem quadratic_square (v : Fin 3 → ℝ) (r x y : ℝ) :
    quadratic (poleSquare v) r x y = (v 0*r+v 1*x+v 2*y)^2 := by
  unfold quadratic poleSquare
  ring

private theorem positive_poles (vs : List (Fin 3 → ℝ)) (r x y : ℝ) :
    0 ≤ quadratic ((vs.map poleSquare).sum) r x y := by
  induction vs with
  | nil => simp [quadratic]
  | cons v vs ih =>
    simp only [List.map_cons,List.sum_cons,quadratic_add,quadratic_square]
    exact add_nonneg (sq_nonneg _) ih

private theorem eliminated_quadratic (a p t u q : ℝ)
    (H : Fin 3 → ℝ) (vs : List (Fin 3 → ℝ))
    (hV : 0<1-a^2) (moment : outerMoment a p t u q = -poleSquare H+(vs.map poleSquare).sum) :
    ∀ x y : ℝ, 0 ≤ (1-u*(1-a^2))*x^2+2*p*x*y+
      (p^2+(1-a^2)*(q-t^2))*y^2 := by
  have hform (r x y : ℝ) : quadratic (outerMoment a p t u q) r x y =
      -(H 0*r+H 1*x+H 2*y)^2 + quadratic ((vs.map poleSquare).sum) r x y := by
    rw [moment,quadratic_add,quadratic_negative,quadratic_square]
  have H0 : H 0 ≠ 0 := by
    intro h
    have e := hform 1 0 0
    simp [quadratic,outerMoment,h] at e
    have nonneg := positive_poles vs 1 0 0
    simp [quadratic] at nonneg
    linarith
  intro x y
  let r := -(H 1*x+H 2*y)/(H 0)
  have cancel : H 0*r+H 1*x+H 2*y = 0 := by
    dsimp [r]
    field_simp
    ring
  have good := positive_poles vs r x y
  have v := hform r x y
  rw [cancel] at v
  have qc : 0 ≤ quadratic (outerMoment a p t u q) r x y := by linarith
  have e : (1-u*(1-a^2))*x^2+2*p*x*y+(p^2+(1-a^2)*(q-t^2))*y^2 =
      (1-a^2)*quadratic (outerMoment a p t u q) r x y +
        ((1-a^2)*r-a*(x+p*y))^2 := by
    simp [quadratic,outerMoment]
    ring
  rw [e]
  exact add_nonneg (mul_nonneg hV.le qc) (sq_nonneg _)

/-- One negative pole and any number of positive poles give the same two
outer Gram minor inequalities, including the terminal lattice factor t². -/
theorem arbitrary_outer_gram (a p t u q : ℝ) (H : Fin 3 → ℝ) (vs : List (Fin 3 → ℝ))
    (hV : 0<1-a^2) (hp : p≠0)
    (moment : outerMoment a p t u q = -poleSquare H+(vs.map poleSquare).sum) :
    0 < 1-u*(1-a^2) ∧ u*p^2 ≤ (q-t^2)*(1-u*(1-a^2)) := by
  set F := 1-u*(1-a^2) with hF
  set C := p^2+(1-a^2)*(q-t^2) with hC
  have pos (x y : ℝ) : 0 ≤ F*x^2+2*p*x*y+C*y^2 :=
    eliminated_quadratic a p t u q H vs hV moment x y
  have hf : 0≤F := by simpa using pos 1 0
  have hf' : 0<F := by
    by_contra! bad
    have hz : F=0 := le_antisymm bad hf
    have hneg := pos (-(C+1)/(2*p)) 1
    have eq : 2*p*(-(C+1)/(2*p)) = -(C+1) := by field_simp
    simp only [hz,zero_mul,zero_add,one_pow,mul_one,eq] at hneg
    linarith
  have disc := pos p (-F)
  have hh : 0 ≤ F * ((1-a^2)*((q-t^2)*F-u*p^2)) := by
    calc
      0 ≤ _ := disc
      _ = _ := by rw [hF,hC]; ring
  exact ⟨hf',sub_nonneg.mp (nonneg_of_mul_nonneg_right
    (nonneg_of_mul_nonneg_right hh hf') hV)⟩

/-- The quantitative terminal-slope obstruction from the signed pole moment.
The positive pole columns may absorb arbitrary positive residue weights. -/
theorem arbitrary_outer_ratio (a p t u q : ℝ) (H : Fin 3 → ℝ) (vs : List (Fin 3 → ℝ))
    (hV : 0<1-a^2) (hu : 0<u) (hp : p≠0)
    (moment : outerMoment a p t u q = -poleSquare H+(vs.map poleSquare).sum) :
    (|p| + |t| * Real.sqrt (1-a^2))^2 ≤ q/u := by
  let V := Real.sqrt (1-a^2)
  have hv : V^2=1-a^2 := Real.sq_sqrt hV.le
  obtain ⟨hf,gram⟩ := arbitrary_outer_gram a p t u q H vs hV hp moment
  set F := 1-u*(1-a^2) with hF
  have square : t^2*F+u*p^2-(|p| + |t| * V)^2*u*F =
      (|t| - u*V*(|p| + |t| * V))^2 := by
    rw [hF,←hv,←sq_abs t,←sq_abs p]
    ring
  have h := sq_nonneg (|t| - u*V*(|p| + |t| * V))
  rw [←square] at h
  apply (le_div_iff₀ hu).2
  exact le_of_mul_le_mul_right (show (|p| + |t| * V)^2*u*F ≤ q*F by nlinarith only [h,gram]) hf

#print axioms arbitrary_outer_gram
#print axioms arbitrary_outer_ratio
end
end VacuumBlackHoles.SameSide
