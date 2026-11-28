import VacuumBlackHoles.RingNativeTimeBudget

/-! The scalar part of the split pressure and time budget estimate. -/
namespace VacuumBlackHoles.RingSplitBudget
noncomputable section

/-- With outer magnitudes P=a+1 and Q=b+1, the lower bound on the first time weight. -/
def outer (a b : ℝ) := a+(a+1)/b

private def F (a b : ℝ) :=
  (1+outer b a)*outer a b/(a*(a+2))+outer b a/(b*(b+2))

private def D (b : ℝ) := -b^6+302*b^5-871*b^4-1138*b^3+2843*b^2+4004*b+1196

private theorem discriminant_positive {b : ℝ} (pos : 0<b) (small : b≤46) : 0<D b := by
  by_cases first : b≤3
  · have cert : 729*D b = 1196*(3-b)^6+19188*b*(3-b)^5+103587*b^2*(3-b)^4+
        215662*b^3*(3-b)^3+128853*b^4*(3-b)^2+9690*b^5*(3-b)+10175*b^6 := by unfold D; ring
    have hb : 0≤3-b := by linarith
    have : 0 < 729*D b := by rw [cert]; positivity
    linarith
  by_cases second : b≤6
  · have cert : 729*D b = 10175*(6-b)^6+112410*(b-3)*(6-b)^5+642453*(b-3)^2*(6-b)^4+
        2055562*(b-3)^3*(6-b)^3+3568887*(b-3)^4*(6-b)^2+3108912*(b-3)^5*(6-b)+
        1054640*(b-3)^6 := by unfold D; ring
    have lower : 0<b-3 := by linarith
    have upper : 0≤6-b := by linarith
    have : 0 < 729*D b := by rw [cert]; positivity
    linarith
  have smallTerm : 0≤(46-b)*b^5 := mul_nonneg (by linarith) (by positivity)
  have quad : 0<256*b^2-871*b-1138 := by
    nlinarith [mul_pos (show 0<b-6 by linarith) (show 0<256*b+665 by positivity)]
  unfold D
  nlinarith only [smallTerm,mul_pos (pow_pos pos 3) quad,sq_nonneg b,pos]

private theorem quartic_positive {a b : ℝ} (pa : 0<a) (pb : 0<b) :
    0<(b+1)*(b+2)*a^4+(b^3-45*b^2-41*b+6)*a^3+(53*b^3+109*b^2+208*b+154)*a^2+
        4*(b+1)*(13*b^2+51*b+75)*a+50*(b+1)*(b+2) := by
  let c := (b+1)*(b+2)
  let t := b^3-45*b^2-41*b+6
  let s := 53*b^3+109*b^2+208*b+154
  have pc : 0<c := by dsimp [c]; positivity
  have ps : 0<s := by dsimp [s]; positivity
  have triple : 0 < c*a^2+t*a+s := by
    by_cases large : 46≤b
    · have pt : 0<t := by
        dsimp [t]
        nlinarith [mul_nonneg (sq_nonneg b) (sub_nonneg.mpr large),
          mul_pos pb (show 0<b-41 by linarith)]
      positivity
    · have disc := discriminant_positive pb (le_of_not_ge large)
      have eq : 4*c*(c*a^2+t*a+s)=(2*c*a+t)^2+D b := by dsimp [c,t,s,D]; ring
      exact pos_of_mul_pos_right (by rw [eq]; positivity) (by positivity : 0≤4*c)
  have eq : c*a^4+t*a^3+s*a^2=a^2*(c*a^2+t*a+s) := by ring
  change 0 < c*a^4+t*a^3+s*a^2+_+_
  rw [eq]
  positivity

private theorem scalar_consequences {a b h : ℝ} (pa : 0<a) (pb : 0<b) (ph : 0<h)
    (budget : h*(1+outer a b+outer b a)+F a b<1) : h<1/50 ∧ 6<a := by
  have uv : 0<outer a b := by unfold outer; positivity
  have vu : 0<outer b a := by unfold outer; positivity
  have fsmall : F a b<1 := by linarith [mul_pos ph (show 0<1+outer a b+outer b a by positivity)]
  constructor
  · by_contra! wrong
    have product := mul_le_mul_of_nonneg_right wrong (show 0≤1+outer a b+outer b a by positivity)
    have negative : 1+outer a b+outer b a+50*(F a b-1)<0 := by linarith
    have ident : (1+outer a b+outer b a+50*(F a b-1))*(a^2*b*(a+2)*(b+2)) =
        (b+1)*(b+2)*a^4+(b^3-45*b^2-41*b+6)*a^3+(53*b^3+109*b^2+208*b+154)*a^2+
          4*(b+1)*(13*b^2+51*b+75)*a+50*(b+1)*(b+2) := by
      unfold F outer
      field_simp [pa.ne',pb.ne',show a+2≠0 by positivity,show b+2≠0 by positivity];ring
    have contradiction := mul_neg_of_neg_of_pos negative (show 0<a^2*b*(a+2)*(b+2) by positivity)
    rw [ident] at contradiction
    exact (quartic_positive pa pb).not_gt contradiction
  · by_contra! wrong
    have ratio (x : ℝ) (px : 0<x) :
        outer x b/(x*(x+2))=(1+1/b+1/(x*b))/(x+2) := by
      unfold outer; field_simp; ring
    have smallInv : 1/(6*b)≤1/(a*b) :=
      one_div_le_one_div_of_le (mul_pos pa pb) (mul_le_mul_of_nonneg_right wrong pb.le)
    have uvLower : outer 6 b/(6*(6+2))≤outer a b/(a*(a+2)) := by
      rw [ratio 6 (by norm_num),ratio a pa]
      exact div_le_div₀ (by positivity) (by linarith) (by positivity) (by linarith)
    have vuLower : outer b 6≤outer b a := by
      unfold outer
      exact add_le_add_right (div_le_div_of_nonneg_left (by positivity) pa wrong) _
    have flower : F 6 b ≤ F a b := by
      unfold F
      simp only [mul_div_assoc]
      apply add_le_add
      · exact mul_le_mul (by linarith) uvLower (by unfold outer; positivity) (by positivity)
      · exact div_le_div_of_nonneg_right vuLower (by positivity)
    have id : (F 6 b-1)*(288*b*(b+2))=(b+1)*(42*b^2-155*b+146) := by
      unfold F outer; field_simp [pb.ne',show b+2≠0 by positivity]; ring
    have quadr : 0<42*b^2-155*b+146 := by nlinarith [sq_nonneg (84*b-155)]
    have posRight := mul_pos (show 0<b+1 by positivity) quadr
    have ne := mul_neg_of_neg_of_pos (show F 6 b-1<0 by linarith) (show 0<288*b*(b+2) by positivity)
    rw [id] at ne
    linarith

/-- The larger of P,Q is a+1. Both endpoint pressures retain the opposite
time weight, while their sum is bounded by the native mass normalization. -/
theorem split_bound {d e h a b : ℝ} (pd : 0<d) (pe : 0<e) (ph : 0<h)
    (pa : 0<a) (pb : 0<b) (order : b≤a)
    (pressureD : 1+(h+e)*outer b a/(d+h+e)≤d*(a*(a+2)))
    (pressureE : 1+(h+d)*outer a b/(d+h+e)≤e*(b*(b+2)))
    (mass : (h+d)*outer a b+(h+e)*outer b a≤1-h) : h<1/50 ∧ 6<a := by
  let U := outer a b
  let V := outer b a
  let A := a*(a+2)
  let B := b*(b+2)
  let Z := d+h+e
  have hu : 0<U := by dsimp [U,outer]; positivity
  have hv : 0<V := by dsimp [V,outer]; positivity
  have hA : 0<A := by dsimp [A]; positivity
  have hB : 0<B := by dsimp [B]; positivity
  have hZ : 0<Z := by dsimp [Z]; positivity
  have ok : B≤A := mul_le_mul order (by linarith) (by positivity) pa.le
  have dU : (1+(h+e)*V/Z)*U/A≤d*U := by
    apply (div_le_iff₀ hA).mpr
    calc _ ≤ (d*A)*U := mul_le_mul_of_nonneg_right pressureD hu.le
         _ = _ := by ring
  have eV : (1+(h+d)*U/Z)*V/B≤e*V := by
    apply (div_le_iff₀ hB).mpr
    calc _ ≤ (e*B)*V := mul_le_mul_of_nonneg_right pressureE hv.le
         _ = _ := by ring
  have bound : ((h+d)*U/Z)*V/A≤((h+d)*U/Z)*V/B :=
    div_le_div_of_nonneg_left (by positivity) hB ok
  have strictly : U*V/A < ((h+e)*V/Z)*U/A+((h+d)*U/Z)*V/A := by
    have extra := mul_pos (mul_pos ph hu) hv
    have z : Z*U*V<(h+e)*V*U+(h+d)*U*V := by dsimp [Z];nlinarith only [extra]
    rw [←add_div]
    apply (div_lt_div_iff_of_pos_right hA).mpr
    rw [show (h+e)*V/Z*U+(h+d)*U/Z*V=((h+e)*V*U+(h+d)*U*V)/Z by ring]
    apply (lt_div_iff₀ hZ).mpr
    simpa only [mul_assoc,mul_left_comm,mul_comm] using z
  have eq : F a b=U/A+V/B+U*V/A := by unfold F; dsimp only [U,V,A,B];ring
  apply scalar_consequences pa pb ph
  rw [eq]
  change (h+d)*U+(h+e)*V≤1-h at mass
  change h*(1+U+V)+(U/A+V/B+U*V/A)<1
  linear_combination (norm := ring_nf) mass + dU + eV + bound + strictly
  norm_num

#print axioms split_bound
end
end VacuumBlackHoles.RingSplitBudget
