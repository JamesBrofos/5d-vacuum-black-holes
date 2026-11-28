import VacuumBlackHoles.RingExteriorRayleigh
import VacuumBlackHoles.GeneralGramPrincipal

/-! The horizon-annihilating time/axis row in the normalized exterior moment. -/
namespace VacuumBlackHoles.GeneralGram.RingExterior
noncomputable section
open Matrix
open scoped Matrix BigOperators

variable {k : ℕ}

abbrev axisSlot (k : ℕ) : Fin (k+2) := (0 : Fin (k+1)).succ

def probe (p : Side k) : Row k :=
  Pi.single 0 (-(p.horizonCol (axisSlot k) / p.horizonCol 0)) + Pi.single (axisSlot k) 1

private theorem probe_dot (p : Side k) (v : Row k) :
    probe p ⬝ᵥ v = v (axisSlot k) - p.horizonCol (axisSlot k)/p.horizonCol 0 * v 0 := by
  simp [probe, add_dotProduct]
  ring

private theorem probe_ne (p : Side k) : probe p ≠ 0 := by
  intro eq
  have val := congrFun eq (axisSlot k)
  simp [probe, axisSlot] at val

theorem reading_sum {κ : Type*} (s : Finset κ) (M : κ → Matrix (Fin (k+2)) (Fin (k+2)) ℝ)
    (w : Row k) : reading (∑ i ∈ s, M i) w = ∑ i ∈ s, reading (M i) w := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [reading]
  | insert i s hi ih => simp only [Finset.sum_insert hi, reading_add, ih]

theorem probe_farther (p : Side k) (hn : Native p) : reading p.fartherGram (probe p) = 1 := by
  have nz : p.horizonCol 0 ≠ 0 := by
    intro z
    have h := hn.horizon_time
    simp [z] at h
  have horizon : probe p ⬝ᵥ p.horizonCol = 0 := by
    rw [probe_dot, div_mul_cancel₀ _ nz, sub_self]
  have axis : probe p ⬝ᵥ p.axisCoord = 1 := by
    rw [probe_dot, hn.axis_time, hn.axis_exterior, mul_zero, sub_zero]
  have away (i : Fin k) : probe p ⬝ᵥ p.away i = 0 := by
    have before : axisSlot k < i.succ.succ := by change 1 < i.val+1+1; omega
    rw [probe_dot, hn.away_zero i _ before, hn.away_zero i 0 (Fin.succ_pos _)]
    ring
  rw [farther_squares, reading_add, reading_add, reading_sum]
  simp [reading_square, horizon, axis, away]

def sideRatio (p : Side k) :=
  (p.nearerWeight (Fin.last k)*p.H) * ∏ i : Fin k, p.nearerWeight i.castSucc / p.fartherWeight i

private theorem ratio_det (p : Side k) (hn : Native p) :
    sideRatio p = p.nearerGram.det/p.fartherGram.det := by
  have prodPos := Finset.prod_pos (s := Finset.univ) fun (i : Fin k) _ => hn.farther_pos i
  have eq := farther_det_gram p hn
  have detPos : 0 < p.fartherGram.det := pos_of_mul_pos_left (eq.symm ▸ prodPos) hn.horizon_pos.le
  rw [sideRatio, Finset.prod_div_distrib, ← mul_div_assoc, nearer_det_gram p hn,
    Fin.prod_univ_castSucc, div_eq_div_iff prodPos.ne' detPos.ne']
  rw [← eq]
  ring

private theorem nearer_pos (p : Side k) (hn : Native p) : p.nearerGram.PosDef := by
  apply gram_posDef
  · rw [nearer_det p hn]; norm_num
  · exact Fin.cases zero_lt_one hn.nearer_pos

/-- The first omitted square is the transverse angular column; all subsequent
ones are normalized positive pole squares. Only their time support and the
two original factorizations enter. -/
theorem side_far_bound {r : ℕ} (p : Side k) (hn : Native p) (m : Row k)
    (q : Fin r → ℝ) (u : Fin r → Row k) (hq : ∀ i, 0 ≤ q i)
    (time : ∀ i, u i 0 = 0)
    (mom : Moment p (Fin.cases 1 q) (Fin.cases m u)) :
    sideRatio p + ∑ i, q i*(u i (axisSlot k))^2 ≤ 1 ∧
    (m ≠ 0 → sideRatio p + ∑ i, q i*(u i (axisSlot k))^2 < 1) := by
  have eq : p.fartherGram = (p.nearerGram + square 1 m) + ∑ i, square (q i) (u i) := by
    rw [nearer_squares, farther_squares]
    unfold Moment at mom
    simpa [Fin.sum_univ_succ, add_assoc] using mom
  have g0 := nearer_pos p hn
  have g1 := g0.add_posSemidef (square_nonneg 1 zero_le_one m)
  have gpos : p.fartherGram.PosDef := by
    rw [eq]
    exact g1.add_posSemidef (posSemidef_sum _ (fun i _ => square_nonneg _ (hq i) _))
  have ray := determinant_rayleigh Finset.univ q u (fun i _ => hq i) g1 (probe_ne p)
  rw [← eq, probe_farther p hn, mul_one] at ray
  have proj := probe_farther p hn
  rw [eq, reading_add, reading_sum] at proj
  have udot (i : Fin r) : probe p ⬝ᵥ u i = u i (axisSlot k) := by simp [probe_dot, time]
  simp only [reading_square, udot] at proj
  have upper : (p.nearerGram + square 1 m).det/p.fartherGram.det +
      ∑ i, q i*(u i (axisSlot k))^2 ≤ 1 := by
    have last : (p.nearerGram + square 1 m).det / p.fartherGram.det ≤
        reading (p.nearerGram + square 1 m) (probe p) :=
      (div_le_iff₀ gpos.det_pos).mpr (by simpa only [mul_comm] using ray)
    linarith
  rw [ratio_det p hn]
  constructor
  · exact (add_le_add_left (div_le_div_of_nonneg_right
      (det_le_add_square g0 1 zero_le_one m) gpos.det_pos.le) _).trans upper
  · intro nz
    have plus : p.nearerGram.det < (p.nearerGram+square 1 m).det := by
      rw [det_add_square_eq g0]
      have positive : 0 < m ⬝ᵥ (p.nearerGram⁻¹ *ᵥ m) := by simpa using g0.inv.dotProduct_mulVec_pos nz
      nlinarith [mul_pos g0.det_pos positive]
    exact (add_lt_add_left (div_lt_div_of_pos_right plus gpos.det_pos) _).trans_le upper

/-- With no finite axes on this side, every omitted pole has only the
exterior axial entry. Its contribution is read exactly by the determinant. -/
theorem empty_side_far_eq {r : ℕ} (p : Side 0) (hn : Native p)
    (q : Fin r → ℝ) (u : Fin r → Row 0) (time : ∀ i, u i 0 = 0)
    (mom : Moment p (Fin.cases 1 q) (Fin.cases 0 u)) :
    sideRatio p + ∑ i, q i*(u i (axisSlot 0))^2 = 1 := by
  have eq : p.fartherGram = p.nearerGram + ∑ i, square (q i) (u i) := by
    rw [nearer_squares, farther_squares]
    unfold Moment at mom
    simpa [Fin.sum_univ_succ, square, vecMulVec_zero] using mom
  have coeff (i j : Fin 2) := congrArg (fun a : Matrix (Fin 2) (Fin 2) ℝ => a i j) eq
  simp only [Matrix.add_apply, Matrix.sum_apply, square_entry] at coeff
  have timeEntry : p.fartherGram 0 0 = p.fartherGram.det := by
    have h := farther_det_gram p hn
    have ht := hn.horizon_time
    have timeValue : p.fartherGram 0 0 = p.H*(p.horizonCol 0 * p.horizonCol 0) := by
      rw [farther_squares, Matrix.add_apply, Matrix.add_apply, square_entry, square_entry,
        hn.axis_time]
      simp
    rw [timeValue]
    apply mul_right_cancel₀ hn.horizon_pos.ne'
    simp at h
    rw [h, ← ht]
    ring
  have pos := farther_det_gram p hn
  simp at pos
  have gp : p.fartherGram.det ≠ 0 := by intro hz; simp [hz] at pos
  have cc := coeff 1 1
  have c₀ := coeff 0 0
  have c₁ := coeff 0 1
  have c₂ := coeff 1 0
  simp [time] at c₀ c₁ c₂
  have difference : p.fartherGram.det = p.nearerGram.det +
      p.fartherGram 0 0 * ∑ i, q i*(u i (axisSlot 0))^2 := by
    change _ = _ + _ * ∑ i, q i*(u i 1)^2
    rw [Matrix.det_fin_two, Matrix.det_fin_two, c₀, c₁, c₂, cc]
    simp [pow_two]
    ring
  rw [ratio_det p hn, ← eq_sub_iff_add_eq, div_eq_iff gp]
  rw [timeEntry] at difference
  linarith

end
end VacuumBlackHoles.GeneralGram.RingExterior
