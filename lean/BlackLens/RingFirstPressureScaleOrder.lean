import BlackLens.RingTwoCornerBounds

/-! The ordinary pressure decreases with distance, while distance times
its positive square root strictly increases. Both use all opposite atoms. -/
namespace BlackLens.GeneralGram.Indexed.SpatialPeriod
noncomputable section
open GeneralTransfer SameSide Spin ProjectedSpin Finset

private theorem scaled_pressure_sum (S : Finset ℝ) (w δ : ℝ→ℝ)
    (dist : ∀i∈S, 0≤δ i) {s : ℝ} (sp : 0 < s) :
    s^2*pressureSum S w δ s=s^2+s+∑i∈S, (w i*δ i)*(s/(s+δ i)) := by
  rw [pressureSum,mul_add,mul_sum]
  congr 1
  · field_simp
  · apply sum_congr rfl
    intro i hi
    field_simp [sp.ne',(add_pos_of_pos_of_nonneg sp (dist i hi)).ne']

private theorem scaled_pressure_increases (S : Finset ℝ) (w δ : ℝ→ℝ)
    (wn : ∀i∈S, 0≤w i) (dist : ∀i∈S, 0≤δ i) {s t : ℝ} (sp : 0<s) (st : s<t) :
    s^2*pressureSum S w δ s<t^2*pressureSum S w δ t := by
  have tp := sp.trans st
  rw [scaled_pressure_sum S w δ dist sp,scaled_pressure_sum S w δ dist tp]
  apply add_lt_add_of_lt_of_le (add_lt_add ((sq_lt_sq₀ sp.le tp.le).mpr st) st)
  apply sum_le_sum
  intro i hi
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (wn i hi) (dist i hi))
  apply (div_le_div_iff₀ (add_pos_of_pos_of_nonneg sp (dist i hi)) (add_pos_of_pos_of_nonneg tp (dist i hi))).mpr
  linarith only [mul_le_mul_of_nonneg_right st.le (dist i hi)]

/-- If the first two ordinary corners balance then the second left distance
times its measured pivot is strictly smaller than the first such product. -/
theorem first_pressure_scale_order (d : GeneralTransfer.Data) (h : Signed d) (lat : AdmissibleLattice d)
    (bal : d.Balanced) (left : 2≤d.leftAxes.length) (right : 0 < d.rightAxes.length) :
    (d.A-(nodeAt d 1).atY)*upperWeight d 1 < d.A*upperWeight d 0 := by
  let x := (nodeAt d 1).atY
  obtain ⟨xp,early,rs,localBal⟩ := first_interior_pressure d h lat left
  obtain ⟨eq,rg⟩ := localBal bal
  rw [←eq,←sq] at rs
  obtain ⟨lu,ru⟩ := split_lattice_units d lat (by omega) right
  obtain ⟨lb,rb⟩ := extreme_balances d h bal (by omega) right
  obtain ⟨ps,_,pg,_⟩ := split_pressure_squares d h (by omega) right lu ru lb rb
  rw [firstDistance,(outer_positions d).1,sub_zero] at ps
  have sp := sub_pos.mpr early
  have dp := xp.trans early
  have inc := scaled_pressure_increases (rightTimeNodes d) (leftPressureWeight d) (·-d.A)
    (pressure_weights_nonneg d h).2 (weight_distances d).2 sp (sub_lt_self _ xp)
  change (d.A-x)^2*leftPressure d (d.A-x) < d.A^2*leftPressure d d.A at inc
  rw [←rs,←ps,←mul_pow,←mul_pow] at inc
  exact (sq_lt_sq₀ (mul_nonneg sp.le (zero_lt_one.trans rg).le) (mul_nonneg dp.le (zero_lt_one.trans pg).le)).mp inc

#print axioms first_pressure_scale_order
end
end BlackLens.GeneralGram.Indexed.SpatialPeriod
