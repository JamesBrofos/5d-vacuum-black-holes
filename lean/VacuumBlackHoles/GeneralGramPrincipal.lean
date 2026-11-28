import VacuumBlackHoles.GeneralGramMinor
import Mathlib.LinearAlgebra.Matrix.Block

/-! All ordinary corners on either side of a single horizon are indexed from
the relevant exterior toward the horizon. The retained columns are upper
triangular in that order. The opposite expansion is lower triangular. -/

namespace VacuumBlackHoles.GeneralGram
noncomputable section
open Matrix
open scoped Matrix BigOperators

abbrev Row (k : ℕ) := Fin (k+2) → ℝ

/-- Exterior time, the exterior axis, and the successive finite axes on one
side of the horizon. The same convention reads the right chain backwards. -/
structure Side (k : ℕ) where
  nearerWeight : Fin (k+1) → ℝ
  fartherWeight : Fin k → ℝ
  H : ℝ
  toward : Fin (k+1) → Row k
  away : Fin k → Row k
  axisCoord : Row k
  horizonCol : Row k

/-- These are precisely the supports and normalizations of the native axial
residues and the nonzero exterior projection of the native horizon residue. -/
structure Native {k : ℕ} (p : Side k) : Prop where
  nearer_pos : ∀ i, 0 < p.nearerWeight i
  farther_pos : ∀ i, 0 < p.fartherWeight i
  horizon_pos : 0 < p.H
  toward_pivot : ∀ i, p.toward i i.succ = 1
  toward_zero : ∀ i j, i.succ < j → p.toward i j = 0
  away_pivot : ∀ i, p.away i i.succ.succ = 1
  away_zero : ∀ i j, j < i.succ.succ → p.away i j = 0
  axis_time : p.axisCoord 0 = 0
  axis_exterior : p.axisCoord (0 : Fin (k+1)).succ = 1
  horizon_time : (p.H * p.horizonCol 0)^2 = 1

def timeSlot (k : ℕ) : Row k := fun j => if j=0 then 1 else 0

variable {k : ℕ}

def Side.nearerMatrix (p : Side k) : Matrix (Fin (k+2)) (Fin (k+2)) ℝ :=
  fun i j => Fin.cases (timeSlot k i) (fun l => p.toward l i) j

def Side.fartherMatrix (p : Side k) : Matrix (Fin (k+2)) (Fin (k+2)) ℝ :=
  fun i j => Fin.cases (p.horizonCol i) (fun b =>
    Fin.cases (p.axisCoord i) (fun l => p.away l i) b) j

def Side.nearerWeights (p : Side k) : Fin (k+2) → ℝ := Fin.cases 1 p.nearerWeight
def Side.fartherWeights (p : Side k) : Fin (k+2) → ℝ := Fin.cases p.H (Fin.cases 1 p.fartherWeight)

def Side.nearerGram (p : Side k) := gram p.nearerMatrix p.nearerWeights
def Side.fartherGram (p : Side k) := gram p.fartherMatrix p.fartherWeights

theorem nearer_squares (p : Side k) :
    p.nearerGram = square 1 (timeSlot k) + ∑ j, square (p.nearerWeight j) (p.toward j) := by
  rw [Side.nearerGram, gram_eq_squares, Fin.sum_univ_succ]
  rfl

theorem farther_squares (p : Side k) :
    p.fartherGram = square p.H p.horizonCol +
      (square 1 p.axisCoord + ∑ j, square (p.fartherWeight j) (p.away j)) := by
  rw [Side.fartherGram, gram_eq_squares, Fin.sum_univ_succ, Fin.sum_univ_succ]
  rfl

theorem nearer_upper (p : Side k) (hn : Native p) : p.nearerMatrix.IsUpperTriangular := by
  intro i j h
  change j < i at h
  refine Fin.cases ?_ (fun l h => ?_) j h
  · intro hi
    simp [Side.nearerMatrix, timeSlot, hi.ne']
  · exact hn.toward_zero l i h

theorem farther_lower (p : Side k) (hn : Native p) : p.fartherMatrix.IsLowerTriangular := by
  intro i j h
  change i < j at h
  refine Fin.cases (fun h => (Fin.not_lt_zero _ h).elim) (fun b h => ?_) j h
  refine Fin.cases (fun h => ?_) (fun l h => ?_) b h
  · change i.val < 1 at h
    have hi : i=0 := Fin.ext (by change i.val = 0; omega)
    subst i
    exact hn.axis_time
  · exact hn.away_zero l i h

theorem nearer_det (p : Side k) (hn : Native p) : p.nearerMatrix.det=1 := by
  rw [Matrix.det_of_isUpperTriangular (nearer_upper p hn), Fin.prod_univ_succ]
  simp [Side.nearerMatrix, timeSlot, hn.toward_pivot]

theorem farther_det (p : Side k) (hn : Native p) : p.fartherMatrix.det=p.horizonCol 0 := by
  rw [Matrix.det_of_isLowerTriangular _ (farther_lower p hn), Fin.prod_univ_succ,
    Fin.prod_univ_succ]
  simp only [Side.fartherMatrix, Fin.cases_zero, Fin.cases_succ, hn.axis_exterior,
    hn.away_pivot, Finset.prod_const_one, mul_one]

theorem nearer_det_gram (p : Side k) (hn : Native p) :
    p.nearerGram.det=∏ j, p.nearerWeight j := by
  rw [Side.nearerGram, gram_det, nearer_det p hn, Fin.prod_univ_succ]
  simp [Side.nearerWeights]

theorem farther_det_gram (p : Side k) (hn : Native p) :
    p.fartherGram.det*p.H=∏ j, p.fartherWeight j := by
  rw [Side.fartherGram, gram_det, farther_det p hn, Fin.prod_univ_succ, Fin.prod_univ_succ]
  simp only [Side.fartherWeights, Fin.cases_zero, Fin.cases_succ, one_mul]
  calc _ = (p.H*p.horizonCol 0)^2*(∏ j, p.fartherWeight j) := by ring
       _ = _ := by rw [hn.horizon_time, one_mul]

/-- Entrywise equality of the exterior first moments, with the omitted
column squares from the opposite side carried as actual columns. -/
def Moment {κ : Type*} [Fintype κ] (p : Side k) (q : κ → ℝ) (u : κ → Row k) : Prop :=
  square p.H p.horizonCol + (square 1 p.axisCoord + ∑ j, square (p.fartherWeight j) (p.away j)) =
    (square 1 (timeSlot k) + ∑ j, square (p.nearerWeight j) (p.toward j)) +
      ∑ j, square (q j) (u j)

/-- The exterior principal minor compares all nearer endpoints, including
the axis ending at the horizon, with every ordinary farther endpoint. -/
theorem side_product_le {κ : Type*} [Fintype κ] (p : Side k) (hn : Native p)
    (q : κ → ℝ) (u : κ → Row k) (hq : ∀ j, 0 ≤ q j) (moment : Moment p q u) :
    (∏ i, p.nearerWeight i)*p.H ≤ ∏ i, p.fartherWeight i := by
  classical
  have lower : p.nearerGram.PosDef := by
    apply gram_posDef
    · rw [nearer_det p hn]; norm_num
    · intro j
      exact Fin.cases zero_lt_one hn.nearer_pos j
  have eq : p.fartherGram = p.nearerGram + ∑ j, square (q j) (u j) := by
    rw [nearer_squares,farther_squares]
    exact moment
  have hle := det_le_sum_squares Finset.univ q u (fun i _ => hq i) lower
  rw [← eq, nearer_det_gram p hn] at hle
  exact (mul_le_mul_of_nonneg_right hle hn.horizon_pos.le).trans_eq (farther_det_gram p hn)

/-- The left side uses upper-to-lower corner ratios, the right side
lower-to-upper ratios. This bound retains each individual relative gap. -/
theorem side_ratio_le_one {κ : Type*} [Fintype κ] (p : Side k) (hn : Native p)
    (q : κ → ℝ) (u : κ → Row k) (hq : ∀ j, 0 ≤ q j) (moment : Moment p q u) :
    (p.nearerWeight (Fin.last k)*p.H) *
        (∏ j : Fin k, p.nearerWeight j.castSucc / p.fartherWeight j) ≤ 1 := by
  have h := side_product_le p hn q u hq moment
  rw [Fin.prod_univ_castSucc] at h
  rw [Finset.prod_div_distrib, ← mul_div_assoc]
  apply (div_le_one (Finset.prod_pos fun i _ => hn.farther_pos i)).mpr
  simpa only [mul_assoc, mul_comm, mul_left_comm] using h

/-- The balanced statement includes an empty finite list on the chosen side. -/
theorem side_balanced {κ : Type*} [Fintype κ] (p : Side k) (hn : Native p)
    (q : κ → ℝ) (u : κ → Row k) (hq : ∀ j, 0 ≤ q j) (moment : Moment p q u)
    (balance : ∀ j, p.nearerWeight j.castSucc = p.fartherWeight j) :
    p.nearerWeight (Fin.last k)*p.H ≤ 1 := by
  have h := side_ratio_le_one p hn q u hq moment
  simpa [balance, fun j => (hn.farther_pos j).ne'] using h

#print axioms side_product_le
#print axioms side_ratio_le_one
#print axioms side_balanced

end
end VacuumBlackHoles.GeneralGram
