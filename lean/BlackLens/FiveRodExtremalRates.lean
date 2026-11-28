import BlackLens.FiveRodExtremalSequences

/-! The surviving relative corner gap on either winding-one balance surface
attains the coefficient 5√3/4 when divided by the square root of the horizon length. -/
namespace BlackLens.FiveRod.Extremal.Chart
noncomputable section
open Filter
open scoped Topology
set_option maxHeartbeats 0

def Surface.complementaryRelative : Surface→Data→ℝ
  | .inner,p => cornerRelative (residue 1 p .E .ER) (residue 1 p .R .ER)
  | .outer,p => cornerRelative (residue 1 p .D .DE) (residue 1 p .E .DE)

theorem ExtremalSequence.raw_limit {k : Surface} {s : ℕ→ℝ} {p : ℕ→Data}
    (h : ExtremalSequence k s p) :
    Tendsto (fun i => k.otherGap.original (p i)) atTop (𝓝 (15/4:ℝ)) := by
  simpa [Reading.observable,Reading.exponent,Reading.coefficient] using h.leading .survivingGap

private theorem rate {s z a b : ℕ→ℝ} (pos : ∀ i, 0<s i) (length : ∀ i, z i=3*(s i)^2)
    (g : Tendsto (fun i => -(a i+b i)) atTop (𝓝 (15/4:ℝ)))
    (ha : Tendsto (fun i => a i*s i) atTop (𝓝 (-1/2:ℝ)))
    (hb : Tendsto (fun i => b i*s i) atTop (𝓝 (1/2:ℝ))) :
    Tendsto (fun i => cornerRelative (a i) (b i)/Real.sqrt (z i)) atTop
      (𝓝 (5*Real.sqrt 3/4)) := by
  have hn : Tendsto (fun i => (|a i|+|b i|)*s i) atTop (𝓝 (1:ℝ)) := by
    convert ha.abs.add hb.abs using 1
    · funext i
      simp only [abs_mul,abs_of_pos (pos i),add_mul]
    · norm_num
  have h3 : 0<Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have limit := g.div (hn.mul (tendsto_const_nhds (x:=Real.sqrt 3))) (mul_pos zero_lt_one h3).ne'
  have coeff : (15/4:ℝ)/(1*Real.sqrt 3)=5*Real.sqrt 3/4 := by
    field_simp
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ)≤3)]
  rw [coeff] at limit
  apply limit.congr'
  filter_upwards with i
  rw [length,Real.sqrt_mul (by norm_num : (0:ℝ)≤3),Real.sqrt_sq_eq_abs,abs_of_pos (pos i)]
  simp only [cornerRelative,div_eq_mul_inv,mul_inv_rev,Pi.div_apply]
  ring

theorem ExtremalSequence.relative_rate {k : Surface} {s : ℕ→ℝ} {p : ℕ→Data}
    (h : ExtremalSequence k s p) :
    Tendsto (fun i => k.complementaryRelative (p i)/Real.sqrt (p i).h) atTop
      (𝓝 (5*Real.sqrt 3/4)) := by
  cases k
  case inner =>
    apply rate h.positive (fun i => (h.lengths i).1) h.raw_limit
    · simpa [Reading.observable,Reading.exponent,Reading.coefficient,Observable.original] using h.leading .outerPlus
    · simpa [Reading.observable,Reading.exponent,Reading.coefficient,Observable.original] using h.leading .rightMinus
  case outer =>
    apply rate h.positive (fun i => (h.lengths i).1) h.raw_limit
    · simpa [Reading.observable,Reading.exponent,Reading.coefficient,Observable.original] using h.leading .innerPlus
    · simpa [Reading.observable,Reading.exponent,Reading.coefficient,Observable.original] using h.leading .outerMinus

#print axioms ExtremalSequence.relative_rate
end
end BlackLens.FiveRod.Extremal.Chart
