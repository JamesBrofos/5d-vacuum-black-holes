import VacuumBlackHoles.FiveRodOuterGramMatrices

/-! Determinants at the right corner from the original five-rod matrices. -/
namespace VacuumBlackHoles.FiveRod.OuterGram
noncomputable section
open Matrix CornerSpatial Filter
open scoped Matrix Topology

def cubicDen (p : Data) (y : ℝ) := y * (y-p.h) * (y-Y p)
def timeNumerator (n : ℝ) (p : Data) (y : ℝ) :=
  groupedProduct n p true y 0 0-rightTime n p * groupedProduct n p true y 0 1

private theorem block_determinants (n : ℝ) (p : Data) (a : Rod) (b : ℝ × ℝ) (s : ℝ) :
    (block n p a b s).det = s ∧ (adj n p a b s).det = s^2 := by
  have h := congrArg Matrix.det (FourRod.basis_cancel (winding n a) p.toParams (frame a)).2
  simp only [Matrix.det_mul,Matrix.det_one] at h
  have h1 : (FourRod.core b s).det = s := by simp [FourRod.core, Matrix.det_fin_three]
  have h2 : (FourRod.adjCore b s).det = s^2 := by simp [FourRod.adjCore,Matrix.det_fin_three]; ring
  constructor <;> simp only [block, adj, FourRod.block, FourRod.adjBlock, Matrix.det_mul, h1, h2]
  · linear_combination s*h
  · linear_combination s^2*h

private theorem right_numerator_det (n : ℝ) (p : Data) (y : ℝ) :
    (numerator n p .R y).det = -(den p y)^3 := by
  have h (i : Corner) : (cleared n p i y true).det = (y-endpoint p i)^3 := by
    simp only [cleared, ↓reduceIte, Matrix.det_mul, (block_determinants ..).2,
      (block_determinants ..).1]; ring
  have b : (basisInv n p .R).det = -1 := by norm_num [basisInv, frame, FourRod.basisInv, Matrix.det_fin_three]
  have c : FourRod.infinityMatrix.det = 1 := by norm_num [FourRod.infinityMatrix, Matrix.det_fin_three]
  simp only [numerator, adapt, product, Matrix.det_neg, Matrix.det_mul, Matrix.det_transpose,
    Fintype.card_fin, b,c,h,den]
  ring

private theorem regular_det_away (n : ℝ) (p : Data) (y : ℝ) (hy : ∀ i, y-endpoint p i ≠ 0)
    (hs : SymmetricData n p) : (regularGram n p y).det = -(cubicDen p y)^3 := by
  have hn : delta p y ≠ 0 := hy .ER
  have hw : (movingRows n p y).det = 1/delta p y := by simp [movingRows, Matrix.det_fin_three, div_eq_mul_inv]
  have hf : den p y = cubicDen p y * delta p y := by simp [den,cubicDen,delta,Y,endpoint]
  have a := congrArg Matrix.det (gram_congruence n p y hn (right_numerator_symmetric n p y hy hs))
  have d3 : (diagonal ![delta p y, (1:ℝ), 1]).det = delta p y := by
    simp [Matrix.det_diagonal, Fin.prod_univ_three]
  simp only [gramNum, Matrix.det_mul, Matrix.det_transpose, d3, hw, right_numerator_det, hf] at a
  field_simp [hn] at a
  exact a

private theorem continuous_regular (n : ℝ) (p : Data) :
    Continuous (fun y => (regularGram n p y).det) := by
  have cf (b : FiniteRod) : Continuous (fun y => finiteNum n p b true y) := by
    unfold finiteNum
    fun_prop
  have cs : Continuous (shortProduct n p) := (cf .D).mul (cf .H)
  have cg : Continuous (groupedProduct n p true) := ((cf .E).mul (cf .D)).mul (cf .H)
  have ct (i j : Fin 3) := cs.matrix_elem i j
  have cv (i j : Fin 3) := cg.matrix_elem i j
  simp [Matrix.det_fin_three,regularGram,outerDiagonal,onOuterAxis,delta]
  fun_prop

theorem regular_det_outer (n : ℝ) (p : Data)
    (hh : 0 < p.h) (hd : 0 < p.lamD) (he : 0 < p.e) (hs : SymmetricData n p) :
    (regularGram n p (endpoint p .ER)).det = -(cubicDen p (endpoint p .ER))^3 := by
  have away (j : Corner) : ∀ᶠ y in 𝓝[≠] (endpoint p .ER), y-endpoint p j ≠ 0 := by
    by_cases hij : Corner.ER=j
    · subst j
      have hmem : ∀ᶠ y in 𝓝[≠] (endpoint p .ER), y ≠ endpoint p .ER := self_mem_nhdsWithin
      filter_upwards [hmem] with y h using sub_ne_zero.mpr h
    · simpa only [sub_ne_zero] using
        (eventually_ne_nhdsWithin (sub_ne_zero.mp (endpoint_distinct p hh hd he .ER j hij)) :
          ∀ᶠ y in 𝓝[≠] (endpoint p .ER), y ≠ endpoint p j)
  have eq : ∀ᶠ y in 𝓝[≠] (endpoint p .ER), (regularGram n p y).det = -(cubicDen p y)^3 := by
    filter_upwards [away .LH, away .HD, away .DE, away .ER] with y h₀ h₁ h₂ h₃
    apply regular_det_away n p y _ hs
    intro j; cases j <;> assumption
  have cc : Continuous (fun y => -(cubicDen p y)^3) := by unfold cubicDen; fun_prop
  exact tendsto_nhds_unique ((continuous_regular n p).continuousAt.continuousWithinAt.tendsto)
    (cc.continuousAt.continuousWithinAt.tendsto.congr' (by filter_upwards [eq] with y h using h.symm))

theorem cubicDen_outer_pos (p : Data) (hh : 0 < p.h) (hd : 0 < p.lamD) (he : 0 < p.e) :
    0 < cubicDen p (endpoint p .ER) := by
  unfold cubicDen Y endpoint
  exact mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)

theorem time_at_outer (n : ℝ) (p : Data)
    (hh : 0 < p.h) (hd : 0 < p.lamD) (he : 0 < p.e) (hs : SymmetricData n p) :
    timeNumerator n p (endpoint p .ER) * cornerPressure p (S p) = cubicDen p (endpoint p .ER) := by
  let z := endpoint p .ER
  have d : cubicDen p z ≠ 0 := (cubicDen_outer_pos p hh hd he).ne'
  have ho : other p .ER z = cubicDen p z := by simp [other, cubicDen, endpoint, Y]
  obtain ⟨r,e⟩ := original_diagonals n p z
  have hz : delta p z = 0 := by simp [delta,z]
  have val : (regularGram n p z).det = timeNumerator n p z *
      numerator n p .R z 2 2 * numerator n p .E z 2 2 := by
    simp [regularGram, timeNumerator, Matrix.det_fin_three, hz,r,e]
  have eq := regular_det_outer n p hh hd he hs
  change (regularGram n p z).det = _ at eq
  rw [val] at eq
  rw [← (corner_products_of_spectral_symmetry n p hh hd he hs).2]
  change timeNumerator n p z * ((-2* (numerator n p .E z 2 2 / (2*other p .ER z)))*
    (2*(numerator n p .R z 2 2 / (2*other p .ER z)))) = cubicDen p z
  rw [ho]
  field_simp [d]
  linear_combination -eq

#print axioms time_at_outer
end
end VacuumBlackHoles.FiveRod.OuterGram
