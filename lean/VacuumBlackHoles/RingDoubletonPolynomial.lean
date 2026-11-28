import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The exact three- and six-box polynomial inequalities used in the large-time
doubleton proof in `https://github.com/JamesBrofos/5d-vacuum-black-holes/blob/research-record/notes/ring-smaller-doubleton-classification.md`. -/
namespace VacuumBlackHoles.RingDoubleton
noncomputable section
set_option maxRecDepth 20000
set_option maxHeartbeats 0

/-- The polynomial for the ordering in which the inner spin reading is larger. -/
def innerDeficit (r k q : ℝ) : ℝ :=
  let C := (k+r*q)^2
  let D := C-(1-r)^2
  let H := (1+r)*C
  r*H^2-D*H*(1-k^2+r^3*(1-q^2))-D^2*k^2*r^2*(1-q^2)

/-- The polynomial for a small ratio of the inner to the terminal spin. -/
def terminalDeficit (u r : ℝ) : ℝ :=
  u*(1-r-u/4)^2-(1-u*(1+r))*(u*(1+r^3)-r)

private def chart (a b x : ℝ) := (a+b*x)/(1+x)

private theorem coordinate {a b z : ℝ} (lo : a≤z) (hi : z<b) :
    ∃ x : ℝ, 0≤x ∧ z=chart a b x := by
  let x := (z-a)/(b-z)
  have xn : 0≤x := div_nonneg (sub_nonneg.mpr lo) (sub_pos.mpr hi).le
  refine ⟨x,xn,?_⟩
  unfold chart
  apply (eq_div_iff (show 0<1+x by linarith).ne').mpr
  dsimp only [x]
  field_simp [(sub_pos.mpr hi).ne']; ring

private theorem box_three {r k q : ℝ} (a b c d : ℝ)
    (rl : a≤r) (rh : r<b) (kl : c≤k) (kh : k<d) (ql : 0≤q) (qh : q<1)
    (cert : ∀ x y z : ℝ, 0≤x → 0≤y → 0≤z →
      0≤innerDeficit (chart a b x) (chart c d y) (chart 0 1 z)) :
    0≤innerDeficit r k q := by
  obtain ⟨x,xn,rx⟩ := coordinate rl rh
  obtain ⟨y,yn,ky⟩ := coordinate kl kh
  obtain ⟨z,zn,qz⟩ := coordinate ql qh
  rw [rx,ky,qz]; exact cert x y z xn yn zn

private theorem box_two {u r : ℝ} (a b c d : ℝ)
    (ul : a≤u) (uh : u<b) (rl : c≤r) (rh : r<d)
    (cert : ∀ x y : ℝ, 0≤x → 0≤y →
      0≤terminalDeficit (chart a b x) (chart c d y)) :
    0≤terminalDeficit u r := by
  obtain ⟨x,xn,ux⟩ := coordinate ul uh
  obtain ⟨y,yn,ry⟩ := coordinate rl rh
  rw [ux,ry]; exact cert x y xn yn

local macro "inner_box" : tactic => `(tactic|(
  intro x y z hx hy hz
  have dx : 0<1+x := by linarith
  have dy : 0<1+y := by linarith
  have dz : 0<1+z := by linarith
  unfold innerDeficit chart
  dsimp only
  field_simp
  ring_nf
  positivity))

local macro "terminal_box" : tactic => `(tactic|(
  intro x y hx hy
  have dx : 0<1+x := by linarith
  have dy : 0<1+y := by linarith
  unfold terminalDeficit chart
  field_simp
  ring_nf
  positivity))

theorem inner_deficit_nonneg {r k q : ℝ} (rl : 0≤r) (rh : r<1)
    (kl : 0≤k) (kh : k<1) (ql : 0≤q) (qh : q<1) : 0≤innerDeficit r k q := by
  by_cases small : r<1/2
  · by_cases lo : k<1/2
    · apply box_three 0 (1/2) 0 (1/2) <;> first | linarith | inner_box
    · apply box_three 0 (1/2) (1/2) 1 <;> first | linarith | inner_box
  · apply box_three (1/2) 1 0 1 <;> first | linarith | inner_box

theorem terminal_deficit_nonneg {u r : ℝ} (ul : 0≤u) (uh : u<1) (rl : 0≤r) (rh : r<7/10) :
    0≤terminalDeficit u r := by
  by_cases lower : u<1/2
  · apply box_two 0 (1/2) 0 (7/10) <;> first | linarith | terminal_box
  · by_cases small : r<7/20
    · apply box_two (1/2) 1 0 (7/20) <;> first | linarith | terminal_box
    · by_cases middle : u<3/4
      · by_cases central : r<21/40
        · apply box_two (1/2) (3/4) (7/20) (21/40) <;> first | linarith | terminal_box
        · by_cases narrow : u<5/8
          · apply box_two (1/2) (5/8) (21/40) (7/10) <;> first | linarith | terminal_box
          · apply box_two (5/8) (3/4) (21/40) (7/10) <;> first | linarith | terminal_box
      · apply box_two (3/4) 1 (7/20) (7/10) <;> first | linarith | terminal_box

/-- Without a nonnegative spin ratio both polynomial signs can reverse. -/
theorem negative_ratio_controls : innerDeficit (-1) 1 0 = -9 ∧ terminalDeficit 0 (-1) = -1 := by
  constructor <;> norm_num [innerDeficit,terminalDeficit]

/-- Both polynomial certificates have positive values in the interiors of
their respective domains. -/
theorem half_reading_controls : innerDeficit (1/2) (1/2) (1/2) = 33/256 ∧
    terminalDeficit (1/2) (1/2) = 7/128 := by
  constructor <;> norm_num [innerDeficit,terminalDeficit]

#print axioms half_reading_controls
#print axioms negative_ratio_controls
#print axioms inner_deficit_nonneg
#print axioms terminal_deficit_nonneg
end
end VacuumBlackHoles.RingDoubleton
