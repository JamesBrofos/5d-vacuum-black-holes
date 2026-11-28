import VacuumBlackHoles.SameSideOuterMoment
import Mathlib.Tactic.NormNum

/-! The horizon index in the two finite-axis orders. Absolute determinants
make both the exterior-coordinate interchange and reversal explicit. -/
namespace VacuumBlackHoles.SameSide
noncomputable section

structure Direction where
  x : ℤ
  y : ℤ
  deriving DecidableEq

def Direction.det (v w : Direction) : ℤ := v.x*w.y-v.y*w.x
def Direction.swap (v : Direction) : Direction := ⟨v.y,v.x⟩
def exteriorL : Direction := ⟨0,1⟩
def exteriorR : Direction := ⟨1,0⟩

theorem reverse_index (v w : Direction) : |w.swap.det v.swap| = |v.det w| := by
  have eq : w.swap.det v.swap=v.det w := by unfold Direction.det Direction.swap; dsimp ; ring
  rw [eq]

/-- In L,H,A,B,R the two smooth corners and a terminal B parallel to L
force the horizon determinant to have absolute value one. -/
theorem last_zero_horizon_index (v w : Direction)
    (inner : |v.det w|=1) (outer : |w.det exteriorR|=1) (last : w.x=0) :
    |exteriorL.det v| = 1 := by
  have hw : |w.y|=1 := by simpa [Direction.det,exteriorR] using outer
  simpa [Direction.det,exteriorL,last,abs_mul,hw] using inner

/-- In L,A,B,H,R, reverse both the endpoint order and the exterior chart.
The old outer finite axis A is the final finite axis in the normalized order. -/
theorem first_zero_horizon_index (v w : Direction)
    (outer : |exteriorL.det v|=1) (inner : |v.det w|=1) (first : v.y=0) :
    |w.det exteriorR| = 1 := by
  have h₁ := (reverse_index v w).trans inner
  have h₂ : |v.swap.det exteriorR|=1 := (reverse_index exteriorL v).trans outer
  exact (reverse_index w exteriorR).symm.trans (last_zero_horizon_index w.swap v.swap h₁ h₂ first)

/-- A normalized primitive terminal row that balances under the outer pole
moment has zero first component. Its second component is a signed unit by
smoothness. The proof uses no time or angular momentum restriction. -/
theorem balanced_terminal_zero (w : Direction) (a u q : ℝ) (H : Fin 3 → ℝ)
    (vs : List (Fin 3 → ℝ)) (smooth : |w.det exteriorR|=1)
    (time : 0 < 1-a^2) (right : 0<u) (balanced : q=u)
    (moment : outerMoment a (w.x:ℝ) (w.y:ℝ) u q = -poleSquare H+(vs.map poleSquare).sum) :
    w.x=0 := by
  by_contra hp
  have hpR : (w.x:ℝ)≠0 := by exact_mod_cast hp
  have hunit : |w.y|=1 := by simpa [Direction.det,exteriorR] using smooth
  have ht : |(w.y:ℝ)|=1 := by exact_mod_cast hunit
  have iv : 1 ≤ |w.x| := by have := abs_pos.mpr hp; omega
  have hbase : (1:ℝ) ≤ |(w.x:ℝ)| := by exact_mod_cast iv
  have g := arbitrary_outer_ratio a (w.x:ℝ) (w.y:ℝ) u q H vs time right hpR moment
  rw [balanced,div_self right.ne',ht,one_mul] at g
  have hv := Real.sqrt_pos.mpr time
  nlinarith [sq_nonneg (|(w.x:ℝ)|+Real.sqrt (1-a^2)-1)]

theorem two_axis_horizon_index (v w : Direction) (a u q : ℝ) (H : Fin 3 → ℝ)
    (vs : List (Fin 3 → ℝ)) (inner : |v.det w|=1) (outer : |w.det exteriorR|=1)
    (time : 0 < 1-a^2) (right : 0<u) (balanced : q=u)
    (moment : outerMoment a (w.x:ℝ) (w.y:ℝ) u q = -poleSquare H+(vs.map poleSquare).sum) :
    |exteriorL.det v|=1 :=
  last_zero_horizon_index v w inner outer (balanced_terminal_zero w a u q H vs outer time right balanced moment)

#print axioms reverse_index
#print axioms first_zero_horizon_index
#print axioms balanced_terminal_zero
#print axioms two_axis_horizon_index
end
end VacuumBlackHoles.SameSide
