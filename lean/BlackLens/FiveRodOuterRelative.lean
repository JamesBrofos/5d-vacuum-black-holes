import BlackLens.FiveRodOuterObstruction

/-! A lower bound for the physical cone-angle mismatch at the outer corner. -/

namespace BlackLens.FiveRod.OuterGram
noncomputable section
open CornerSpatial

private theorem horizon_time_bound (n : ℝ) (p : Data) (hsig : SignedCorners n p)
    (hl : residue n p .L .LH < 0) (hdm : 0 < residue n p .D .HD) :
    let s := S p
    p.h ≤ (p.h+s)/(1+s) ∧ (p.h+s)/(1+s) ≤ 1-(rightTime n p)^2 := by
  let s := S p
  let P := cornerPressure p s
  have hs : 0 < s := add_pos hsig.inner hsig.outer
  have hs1 : 0 < 1+s := by linarith
  have hZ : 0 < p.h+s := add_pos hsig.horizon hs
  have hp : 1+1/s ≤ P := signed_corner_pressure_ge n p hsig.horizon hsig.inner
    hsig.outer hsig.symmetry hl s hs
  have hunit : 1+1/s = (1+s)/s := by field_simp [hs.ne'];ring
  rw [hunit] at hp
  have pp : 0 < P := lt_of_lt_of_le (div_pos hs1 hs) hp
  have reciprocal : 1/P ≤ s/(1+s) := by
    apply (div_le_div_iff₀ pp hs1).2
    have b := (div_le_iff₀ hs).1 hp
    nlinarith
  have htime := outer_time_lower n p hsig hl hdm
  change Z p*(1-1/P) ≤ _ at htime
  have zp : Z p = p.h+s := by dsimp [s,Z,Y,S];ring
  rw [zp] at htime
  have bound : (p.h+s)/(1+s) ≤ 1-(rightTime n p)^2 := calc
    (p.h+s)/(1+s) = (p.h+s)*(1-s/(1+s)) := by field_simp [hs1.ne'];ring
    _ ≤ (p.h+s)*(1-1/P) := mul_le_mul_of_nonneg_left (by linarith) hZ.le
    _ ≤ _ := htime
  have hh : p.h ≤ 1 := by
    have ub : (p.h+s)/(1+s) ≤ 1 := by linarith [sq_nonneg (rightTime n p)]
    have b := (div_le_iff₀ hs1).mp ub
    linarith
  refine ⟨(le_div_iff₀ hs1).2 ?_,bound⟩
  nlinarith [mul_nonneg hs.le (sub_nonneg.mpr hh)]

/-- The original residue ratio, including the stronger total finite-length correction. -/
theorem outer_ratio_quantitative (n : ℝ) (hn : n ≠ 1) (p : Data) (hsig : SignedCorners n p)
    (hl : residue n p .L .LH < 0) (hhm : residue n p .H .LH < 0)
    (hdm : 0 < residue n p .D .HD) :
    (|n-1|+Real.sqrt ((p.h+S p)/(1+S p)))^2 ≤
      -(residue n p .E .ER)/(residue n p .R .ER) := by
  let a := rightTime n p
  let u := 2*residue n p .R .ER
  let q := -2*residue n p .E .ER
  let v := Real.sqrt (1-a^2)
  let m := |n-1|
  let F := 1-u*(1-a^2)
  obtain ⟨ha,F0,_,ineq⟩ := outer_gram_bounds n p hsig hl hhm hdm
  change 0 < 1-a^2 at ha
  change 0 ≤ F at F0
  change u*(n-1)^2 ≤ (q-1)*F at ineq
  have hu : 0 < u := by dsimp [u];linarith [hsig.rMinus]
  have hp : 0 < (q-1)*F := lt_of_lt_of_le (mul_pos hu (sq_pos_of_ne_zero (sub_ne_zero.mpr hn))) ineq
  have Fp : 0 < F := lt_of_le_of_ne F0 (by intro eq;rw [←eq,mul_zero] at hp;exact hp.false)
  have hm : m^2 = (n-1)^2 := sq_abs _
  have hv : v^2 = 1-a^2 := Real.sq_sqrt ha.le
  have square : F+u*m^2-u*F*(m+v)^2 = (1-u*v*(v+m))^2 := by
    dsimp [F];rw [←hv];ring
  have ge : 0 ≤ (q-u*(m+v)^2)*F := by
    nlinarith only [ineq,square,sq_nonneg (1-u*v*(v+m)), show u*m^2=u*(n-1)^2 by rw [hm]]
  have ub : (m+v)^2 ≤ q/u := by
    apply (le_div_iff₀ hu).2
    nlinarith only [nonneg_of_mul_nonneg_left ge Fp]
  obtain ⟨_,hc⟩ := horizon_time_bound n p hsig hl hdm
  change _ ≤ 1-a^2 at hc
  have smaller : Real.sqrt ((p.h+S p)/(1+S p)) ≤ v := Real.sqrt_le_sqrt hc
  have pos : 0 ≤ m + Real.sqrt ((p.h+S p)/(1+S p)) :=
    add_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)
  have cmp : (m+Real.sqrt ((p.h+S p)/(1+S p)))^2 ≤ (m+v)^2 :=
    pow_le_pow_left₀ pos (by linarith) 2
  have ratio : q/u = -(residue n p .E .ER)/(residue n p .R .ER) := by
    dsimp [q,u];field_simp [hsig.rMinus.ne']
  exact (cmp.trans ub).trans_eq ratio

/-- At winding zero and winding two the outer relative gap is at least
three fifths of the square root of the horizon length, on the full moduli. -/
theorem outer_relative_sqrt (n : ℝ) (hm : |n-1| = 1) (p : Data) (hsig : SignedCorners n p)
    (hl : residue n p .L .LH < 0) (hhm : residue n p .H .LH < 0)
    (hdm : 0 < residue n p .D .HD) :
    (3/5 : ℝ)*Real.sqrt p.h ≤ cornerRelative (residue n p .E .ER) (residue n p .R .ER) := by
  let x := Real.sqrt p.h
  let q := -residue n p .E .ER
  let u := residue n p .R .ER
  have hu : 0 < u := hsig.rMinus
  have hq : 0 < q := neg_pos.mpr hsig.ePlus
  have hx : 0 ≤ x := Real.sqrt_nonneg _
  obtain ⟨hc,ha⟩ := horizon_time_bound n p hsig hl hdm
  have hx1 : x ≤ 1 := by
    apply (Real.sqrt_le_iff).2
    exact ⟨by norm_num,by linarith [sq_nonneg (rightTime n p)]⟩
  have hn : n ≠ 1 := by intro eq;rw [eq,sub_self,abs_zero] at hm;norm_num at hm
  have bound := outer_ratio_quantitative n hn p hsig hl hhm hdm
  rw [hm] at bound
  have cmp : (1+x)^2 ≤ (1+Real.sqrt ((p.h+S p)/(1+S p)))^2 :=
    pow_le_pow_left₀ (by linarith) (add_le_add_right (Real.sqrt_le_sqrt hc) 1) 2
  have qr : (1+x)^2*u ≤ q := (le_div_iff₀ hu).1 (cmp.trans bound)
  have den : 0 < q+u := add_pos hq hu
  have formula : cornerRelative (residue n p .E .ER) (residue n p .R .ER) = (q-u)/(q+u) := by
    unfold cornerRelative
    rw [abs_of_neg hsig.ePlus,abs_of_pos hsig.rMinus]
    dsimp [q,u];ring
  rw [formula]
  apply (le_div_iff₀ den).2
  change 3/5*x*(q+u) ≤ q-u
  have first : 0 ≤ (5-3*x)*(q-(1+x)^2*u) := mul_nonneg (by linarith) (sub_nonneg.mpr qr)
  have second : 0 ≤ (1-x)*(3*x+4)*x*u := by
    exact mul_nonneg (mul_nonneg (mul_nonneg (sub_nonneg.mpr hx1) (by linarith)) hx) hu.le
  nlinarith only [first,second]

theorem static_relative_witness :
    -(residue 2 reductionWitness .E .ER)/(residue 2 reductionWitness .R .ER) = 6 ∧
    cornerRelative (residue 2 reductionWitness .E .ER) (residue 2 reductionWitness .R .ER) = 5/7 := by
  obtain ⟨_,_,_,_,_,_,e,r⟩ := reduction_witness_residues
  rw [e,r]
  norm_num [cornerRelative]

#print axioms static_relative_witness
#print axioms outer_ratio_quantitative
#print axioms outer_relative_sqrt
end
end BlackLens.FiveRod.OuterGram
