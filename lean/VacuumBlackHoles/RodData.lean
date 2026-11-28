import VacuumBlackHoles.Nonexistence
import VacuumBlackHoles.RodReduction

/-! Necessary rod data from the 2020 general solution specialized to the four rods.
The standard physical Gram matrix has a symmetric two-dimensional adapted block.
Asymptotic data (25) are already substituted in the spectral matrices. -/

namespace VacuumBlackHoles.FourRod
noncomputable section

open Matrix
open scoped Matrix

abbrev Gram := Matrix (Fin 2) (Fin 2) ℝ

/-- The open physical rod, with x twice the Weyl coordinate. -/
def OnRod (p : Params) : Rod → ℝ → Prop
  | .left, x => x < 0
  | .horizon, x => 0 < x ∧ x < lamH p
  | .finite, x => lamH p < x ∧ x < lamH p + p.lamD
  | .right, x => lamH p + p.lamD < x

def adaptedGram (g : Gram) : Mat := !![g 0 0, g 0 1, 0; g 1 0, g 1 1, 0; 0, 0, 0]

/-- 2020 Theorem 4, with the alternate presentation used in the 2021 calculation.
Cancelling the denominator extends the potential ratios to each adjacent junction. -/
def potentials (n : ℝ) (p : Params) (a : Rod) (x : ℝ) : ℝ × ℝ :=
  let m := numerator n p a x
  match a with
  | .right => (m 0 2 / m 2 2, m 1 2 / m 2 2)
  | _ => (m 2 0 / m 2 2, m 2 1 / m 2 2)

/-- A projection of the necessary conditions from the rod solution. The
endpoint signs (19)–(20) are explicit inputs alongside the open signatures. -/
structure RodData (n : ℤ) (p : Params) where
  horizon_pos : 0 < lamH p
  finite_pos : 0 < p.lamD
  gram : Rod → ℝ → Gram
  gram_symm : ∀ a z, OnRod p a (2*z) → (gram a z)ᵀ = gram a z
  metric : ∀ a z, OnRod p a (2*z) →
    basis n p a * adaptedGram (gram a z) * (basis n p a)ᵀ =
      X n p a (potentials n p a (2*z)) z z * F n p a (2*z)
  symmetry : ∀ a x, OnRod p a x → (adaptedF n p a x)ᵀ = adaptedF n p a x
  signature : ∀ a x, OnRod p a x → if a = .horizon
    then adaptedF n p a x 2 2 < 0 else 0 < adaptedF n p a x 2 2
  lower_match : ∀ i, potentials n p (lower i) (endpoint p i) = lowerPotential p i
  upper_match : ∀ i, potentials n p (upper i) (endpoint p i) = upperPotential n p i
  charge_left : HasCharge n p .left (-p.j2 / 2)
  charge_right : HasCharge n p .right (-p.j1 / 2)
  endpoint_signs :
    residue n p .left .first < 0 ∧ residue n p .horizon .first < 0 ∧
    0 < residue n p .horizon .second ∧ 0 < residue n p .finite .second ∧
    residue n p .finite .third < 0 ∧ 0 < residue n p .right .third

theorem RodData.admissible {n : ℤ} {p : Params} (h : RodData n p) : Admissible n p := by
  obtain ⟨l, hm, hp, dm, dp, r⟩ := six_residues n p h.horizon_pos h.finite_pos
  have signs := h.endpoint_signs
  rw [l, hm, hp, dm, dp, r] at signs
  have hD : 0 < denominator n p := by
    rw [denominator_eq_residue n p h.horizon_pos h.finite_pos]
    exact mul_pos (mul_pos (mul_pos (by norm_num) h.horizon_pos) h.finite_pos) signs.2.2.2.1
  have gauge := h.upper_match Junction.second
  have g0 : finiteErnst n p 0 = 0 := congrArg Prod.fst gauge
  have g1 : finiteErnst n p 1 = 0 := congrArg Prod.snd gauge
  exact ⟨⟨(charge_limits_iff n p).1 ⟨h.charge_left, h.charge_right⟩,
    (finite_gauge_iff n p hD.ne').1 ⟨g0, g1⟩⟩, h.horizon_pos, h.finite_pos, signs⟩

theorem RodData.balance_pos {n : ℤ} (hn : n ≠ 0) {p : Params} (h : RodData n p) :
    0 < balance n p := by
  obtain ⟨eqs, hh, hd, hl, _, _, hf, _, hr⟩ := h.admissible
  exact balance_pos_of_three_residues n hn p eqs hh hd hl hf hr

private theorem outside_junctions {p : Params} (hh : 0 < lamH p) (hd : 0 < p.lamD)
    {a : Rod} {x : ℝ} (h : OnRod p a x) (i : Junction) : x - endpoint p i ≠ 0 := by
  cases a <;> simp only [OnRod] at h <;> cases i <;> simp only [endpoint] <;> grind

/-- The two-dimensional Schur complement in 2020 Theorem 4 (123), (126). -/
private def schur (m : Mat) : Gram := fun i j =>
  -m i.castSucc j.castSucc + (m i.castSucc 2 / m 2 2) * m 2 j.castSucc

private theorem schur_symm (m : Mat) (hs : mᵀ = m) : (schur m)ᵀ = schur m := by
  have h (i j : Fin 3) : m j i = m i j := congrFun (congrFun hs i) j
  ext i j
  simp only [Matrix.transpose_apply, schur]
  rw [h i.castSucc j.castSucc, h 2 j.castSucc, h i.castSucc 2]
  ring

private theorem schur_metric (m : Mat) (h : m 2 2 ≠ 0) :
    adaptedGram (schur m) = core (m 0 2 / m 2 2, m 1 2 / m 2 2) 0 * m := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [adaptedGram, core, schur, Matrix.mul_apply, Fin.sum_univ_three, h]

private theorem metric_from_factors (n : ℝ) (p : Params) (a : Rod) (z : ℝ)
    (hx : ∀ i, 2*z - endpoint p i ≠ 0)
    (hs : (adaptedF n p a (2*z))ᵀ = adaptedF n p a (2*z))
    (hne : adaptedF n p a (2*z) 2 2 ≠ 0) :
    basis n p a * adaptedGram (schur (adaptedF n p a (2*z))) * (basis n p a)ᵀ =
      X n p a (potentials n p a (2*z)) z z * F n p a (2*z) := by
  let m := adaptedF n p a (2*z)
  have hsym (i j : Fin 3) : adaptedF n p a (2*z) j i = adaptedF n p a (2*z) i j :=
    congrFun (congrFun hs i) j
  have pot : potentials n p a (2*z) = (m 0 2 / m 2 2, m 1 2 / m 2 2) := by
    have he (i j : Fin 3) := adapted_ratio n p a i j hx
    change _ = (adaptedF n p a (2*z) 0 2 / _, adaptedF n p a (2*z) 1 2 / _)
    cases a <;> simp only [potentials] <;> rw [← he, ← he] <;>
      first | rfl | rw [← hsym 2 0, ← hsym 2 1]
  rw [schur_metric _ hne, ← pot]
  simp only [X, sub_self, mul_zero, block, adaptedF, adapt]
  have ht : (basisInv n p a)ᵀ * (basis n p a)ᵀ = 1 := by
    rw [← Matrix.transpose_mul, (basis_cancel n p a).2, Matrix.transpose_one]
  simp only [Matrix.mul_assoc, ht, Matrix.mul_one]


private def fromMatrices {n : ℤ} {p : Params} (hp : Admissible n p)
    (sym : ∀ a x, (numerator n p a x)ᵀ = numerator n p a x)
    (sig : ∀ a x, OnRod p a x → if a = .horizon
      then numerator n p a x 2 2 / commonDen p x < 0 else 0 < numerator n p a x 2 2 / commonDen p x)
    (lo : ∀ i, potentials n p (lower i) (endpoint p i) = lowerPotential p i)
    (up : ∀ i, potentials n p (upper i) (endpoint p i) = upperPotential n p i) :
    RodData n p := by
  obtain ⟨eqs, hh, hd, signs⟩ := hp
  have hsym (a x) (h : OnRod p a x) : (adaptedF n p a x)ᵀ = adaptedF n p a x := by
    rw [adaptedF_fraction n p a (outside_junctions hh hd h), Matrix.transpose_smul, sym]
  have hsig (a x) (h : OnRod p a x) : if a = .horizon
      then adaptedF n p a x 2 2 < 0 else 0 < adaptedF n p a x 2 2 := by
    rw [adaptedF_fraction n p a (outside_junctions hh hd h), Matrix.smul_apply, smul_eq_mul]
    simpa only [div_eq_mul_inv, mul_comm] using sig a x h
  have hs (a x) (h : OnRod p a x) : adaptedF n p a x 2 2 ≠ 0 := by
    have sg := hsig a x h
    split at sg
    · exact ne_of_lt sg
    · exact ne_of_gt sg
  obtain ⟨cl, cr⟩ := (charge_limits_iff n p).2 eqs.1
  refine ⟨hh, hd, fun a z => schur (adaptedF n p a (2*z)),
    fun a z h => schur_symm _ (hsym a (2*z) h),
    fun a z h => metric_from_factors n p a z (outside_junctions hh hd h)
      (hsym a (2*z) h) (hs a (2*z) h), hsym, hsig, lo, up, cl, cr, ?_⟩
  obtain ⟨l, hm, hp, dm, dp, r⟩ := six_residues n p hh hd
  rwa [l, hm, hp, dm, dp, r]

private theorem static_symmetry (a : Rod) (x : ℝ) :
    (numerator 1 (staticSolution 1 2) a x)ᵀ = numerator 1 (staticSolution 1 2) a x := by
  ext i j
  fin_cases i <;> fin_cases j <;> first | rfl | (
    cases a <;> simp only [Matrix.transpose_apply] <;> expand_rod <;>
    norm_num [staticSolution, lamH] <;> ring)

private theorem ring_symmetry (a : Rod) (x : ℝ) :
    (numerator 0 balancedRing a x)ᵀ = numerator 0 balancedRing a x := by
  ext i j
  fin_cases i <;> fin_cases j <;> first | rfl | (
    cases a <;> simp only [Matrix.transpose_apply] <;> expand_rod <;>
    norm_num [balancedRing, lamH] <;> ring)

private def staticDiagonal (a : Rod) (x : ℝ) : ℝ := match a with
  | .left => -(x-1)*(3*x-4)/3
  | .horizon => x-2
  | .finite => -3*x
  | .right => x*(3*x-4)/3

private def ringDiagonal (a : Rod) (x : ℝ) : ℝ := match a with
  | .left => -(7*x-3)^2/49
  | .horizon => (7*x-12)*(7*x+9)/196
  | .finite => -x^2
  | .right => (7*x-3)*(7*x+4)/49

private theorem static_diagonal (a : Rod) (x : ℝ) :
    numerator 1 (staticSolution 1 2) a x 2 2 = staticDiagonal a x := by
  cases a <;> expand_rod <;> norm_num [staticSolution, lamH, staticDiagonal] <;> ring

private theorem ring_diagonal (a : Rod) (x : ℝ) :
    numerator 0 balancedRing a x 2 2 = ringDiagonal a x := by
  cases a <;> expand_rod <;> norm_num [balancedRing, lamH, ringDiagonal] <;> ring

private theorem static_signs (a : Rod) (x : ℝ) (h : OnRod (staticSolution 1 2) a x) :
    if a = .horizon then numerator 1 (staticSolution 1 2) a x 2 2 / commonDen (staticSolution 1 2) x < 0
    else 0 < numerator 1 (staticSolution 1 2) a x 2 2 / commonDen (staticSolution 1 2) x := by
  rw [static_diagonal]
  cases a <;> norm_num [OnRod, staticDiagonal, commonDen, endpoint, staticSolution, lamH] at h ⊢
  · apply div_pos_of_neg_of_neg
    · exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by linarith) (by linarith)) (by norm_num)
    · exact mul_neg_of_pos_of_neg (mul_pos_of_neg_of_neg (by linarith) (by linarith)) (by linarith)
  · apply div_neg_of_neg_of_pos (by linarith [h.2])
    exact mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg h.1 (by linarith [h.2])) (by linarith [h.2])
  · apply div_pos_of_neg_of_neg (by linarith [h.1])
    exact mul_neg_of_pos_of_neg (mul_pos (by linarith [h.1]) (by linarith [h.1])) (by linarith [h.2])
  · apply div_pos
    · exact div_pos (mul_pos (by linarith) (by linarith)) (by norm_num)
    · exact mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)

private theorem ring_signs (a : Rod) (x : ℝ) (h : OnRod balancedRing a x) :
    if a = .horizon then numerator 0 balancedRing a x 2 2 / commonDen balancedRing x < 0
    else 0 < numerator 0 balancedRing a x 2 2 / commonDen balancedRing x := by
  rw [ring_diagonal]
  cases a <;> norm_num [OnRod, ringDiagonal, commonDen, endpoint, balancedRing, lamH] at h ⊢
  · apply div_pos_of_neg_of_neg
    · exact div_neg_of_neg_of_pos (neg_neg_of_pos (sq_pos_of_ne_zero (by linarith))) (by norm_num)
    · exact mul_neg_of_pos_of_neg (mul_pos_of_neg_of_neg (by linarith) (by linarith)) (by linarith)
  · apply div_neg_of_neg_of_pos
    · exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by linarith [h.2]) (by linarith [h.1])) (by norm_num)
    · exact mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg h.1 (by linarith [h.2])) (by linarith [h.2])
  · apply div_pos_of_neg_of_neg (neg_neg_of_pos (sq_pos_of_ne_zero (by linarith [h.1])))
    exact mul_neg_of_pos_of_neg (mul_pos (by linarith [h.1]) (by linarith [h.1])) (by linarith [h.2])
  · apply div_pos
    · exact div_pos (mul_pos (by linarith) (by linarith)) (by norm_num)
    · exact mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)

/-- Exact matrix and Gram data for the static n=1, t=2 witness. -/
def staticData : RodData 1 (staticSolution 1 2) := by
  apply fromMatrices staticSolution_one_two_spec.1
  · simpa only [Int.cast_one] using static_symmetry
  · simpa only [Int.cast_one] using static_signs
  all_goals
    intro i
    cases i <;> simp only [lower, upper, potentials, Int.cast_one, lowerPotential, upperPotential] <;>
      expand_rod <;> norm_num [staticSolution, lamH]

/-- Exact matrix and Gram data for the balanced n=0 ring. -/
def balancedRingData : RodData 0 balancedRing := by
  apply fromMatrices balancedRing_spec.1
  · simpa only [Int.cast_zero] using ring_symmetry
  · simpa only [Int.cast_zero] using ring_signs
  all_goals
    intro i
    cases i <;> simp only [lower, upper, potentials, Int.cast_zero, lowerPotential, upperPotential] <;>
      expand_rod <;> norm_num [balancedRing, lamH]

theorem static_data_positive : Nonempty (RodData 1 (staticSolution 1 2)) ∧
    balance 1 (staticSolution 1 2) = 14/3 := ⟨⟨staticData⟩, staticSolution_one_two_spec.2⟩

theorem ring_data_balanced : Nonempty (RodData 0 balancedRing) ∧ balance 0 balancedRing = 0 :=
  ⟨⟨balancedRingData⟩, balancedRing_spec.2⟩

#print axioms RodData.admissible
#print axioms RodData.balance_pos
#print axioms static_data_positive
#print axioms ring_data_balanced

end
end VacuumBlackHoles.FourRod
