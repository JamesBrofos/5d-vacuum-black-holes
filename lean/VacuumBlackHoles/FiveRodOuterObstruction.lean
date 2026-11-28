import VacuumBlackHoles.FiveRodOuterMoments
import VacuumBlackHoles.FiveRodOuterGramEndpoints
import VacuumBlackHoles.FiveRodTimePressure

/-! The outer-corner obstruction, from the original five-rod spectral symmetry,
for arbitrary spins and either sign of lens winding. -/
namespace VacuumBlackHoles.FiveRod.OuterGram
noncomputable section
open Matrix CornerSpatial
open scoped Matrix

theorem gram_pole_square (n : ℝ) (p : Data) (h : SignedCorners n p) (a : FiniteRod) :
    ∃ v : Fin 3 → ℝ, gramPole n p a.lo = (2*residue n p a.rod a.lo) • outerSquare v := by
  obtain ⟨v,hv⟩ := right_pole_square n p a h.horizon h.inner h.outer h.symmetry
  let y := endpoint p a.lo
  let W := movingRows n p y
  have hy : delta p y ≠ 0 := endpoint_distinct p h.horizon h.inner h.outer a.lo .ER
    (by cases a <;> decide)
  have gn := gram_congruence n p y hy (cornerNumerator_symmetric n p .R a.lo
    h.horizon h.inner h.outer h.symmetry)
  have eq : (other p a.lo y)⁻¹ • numerator n p .R y = doubledResidue n p .R a.lo := by
    ext i j; simp [doubledResidue,entry,y,div_eq_mul_inv];ring
  refine ⟨W *ᵥ v, ?_⟩
  change (other p a.lo y)⁻¹ • gramNum n p y = _
  rw [gn]
  change _ • (W*_ *Wᵀ) = _
  rw [← Matrix.smul_mul, ← Matrix.mul_smul,eq,hv,Matrix.mul_smul,Matrix.smul_mul,square_congruence]

theorem pole_at_right (n : ℝ) (p : Data) :
    gramPole n p .ER = diagonal ![0, 2*residue n p .R .ER, 2*residue n p .E .ER] := by
  rw [gramPole,gram_outer]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.diagonal,residue,entry,div_eq_mul_inv] <;> ring

def finiteGram (a m u q : ℝ) : Mat :=
  !![a^2-1,a,a*m; a,1-u,m; a*m,m,m^2-1+q]

theorem finite_gram (n : ℝ) (p : Data) (h : SignedCorners n p) :
    gramPole n p .LH + gramPole n p .HD + gramPole n p .DE =
    finiteGram (rightTime n p) (n-1) (2*residue n p .R .ER) (-2*residue n p .E .ER) := by
  have a := eq_sub_of_add_eq (total_gram n p h.horizon h.inner h.outer)
  change gramPole n p .LH + gramPole n p .HD + gramPole n p .DE = _ at a
  rw [a,pole_at_right]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [infinityGram,finiteGram,Matrix.diagonal]
  all_goals ring

private theorem pole_time_entries (n : ℝ) (p : Data) (h : SignedCorners n p) :
    gramPole n p .LH 0 0 = timeNumerator n p 0 / (p.h*Y p) ∧
    gramPole n p .HD 0 0 = -timeNumerator n p p.h / (p.h*p.lamD) ∧
    gramPole n p .DE 0 0 = timeNumerator n p (Y p) / (Y p*p.lamD) := by
  have raw (i : Corner) : gramPole n p i 0 0 =
      delta p (endpoint p i)*timeNumerator n p (endpoint p i)/other p i (endpoint p i) := by
    simp [gramPole,gramNum,regularGram,timeNumerator,Matrix.diagonal_mul,div_eq_mul_inv];ring
  have Yp : 0 < Y p := add_pos h.horizon h.inner
  refine ⟨?_,?_,?_⟩ <;> rw [raw] <;>
    field_simp [other_ne p h.horizon h.inner h.outer, h.horizon.ne',h.inner.ne',Yp.ne'] <;>
    simp only [delta,other,endpoint,Y] <;> ring

private theorem three_poles (h d e A B C : ℝ) (h₀ : 0<h) (hd : 0<d) (he : 0<e) :
    let Y := h+d
    let s := d+e
    let Z := h+d+e
    let t := fun y : ℝ => y^3+A*y^2+B*y+C
    Z*(t Z/(Z*s*e)-1) =
      t 0/(h*Y) + Z/s*(-t h/(h*d)) + Z/e*(t Y/(Y*d)) := by
  dsimp only
  field_simp [h₀.ne',hd.ne',he.ne',(add_pos h₀ hd).ne',(add_pos hd he).ne',
    (add_pos (add_pos h₀ hd) he).ne']
  ring

theorem time_partial (n : ℝ) (p : Data) (h : SignedCorners n p) :
    Z p*(timeNumerator n p (Z p)/cubicDen p (Z p)-1) =
      gramPole n p .LH 0 0 + Z p/S p*gramPole n p .HD 0 0 + Z p/p.e*gramPole n p .DE 0 0 := by
  obtain ⟨A,B,C,_,_,full,_,_,_⟩ := finite_expansions n p
  let a := rightTime n p
  have t (y : ℝ) : timeNumerator n p y = y^3+(A 0 0-a*A 0 1)*y^2+
      (B 0 0-a*B 0 1)*y+(C 0 0-a*C 0 1) := by
    simp [timeNumerator,full,a];ring
  have cd : cubicDen p (Z p) = Z p*S p*p.e := by unfold cubicDen Z Y S;ring
  obtain ⟨g0,gh,gy⟩ := pole_time_entries n p h
  rw [g0,gh,gy,cd,t,t,t,t]
  exact three_poles p.h p.lamD p.e _ _ _ h.horizon h.inner h.outer

/-- The original time row gives a positive contribution at each interior axis
pole and a length-explicit lower bound on 1-(f₀ᴿ)². -/
theorem outer_time_lower (n : ℝ) (p : Data) (h : SignedCorners n p)
    (hl : residue n p .L .LH < 0) (hdm : 0 < residue n p .D .HD) :
    Z p*(1-1/cornerPressure p (S p)) ≤ 1-(rightTime n p)^2 := by
  have s : 0 < S p := add_pos h.inner h.outer
  have Yp : 0 < Y p := add_pos h.horizon h.inner
  have pp : 0 < cornerPressure p (S p) :=
    lt_of_lt_of_le (by positivity) (signed_corner_pressure_ge n p h.horizon h.inner h.outer
      h.symmetry hl (S p) s)
  have co := time_at_outer n p h.horizon h.inner h.outer h.symmetry
  have denpos := cubicDen_outer_pos p h.horizon h.inner h.outer
  have ratio : timeNumerator n p (Z p)/cubicDen p (Z p) = 1/cornerPressure p (S p) := by
    apply (div_eq_div_iff denpos.ne' pp.ne').2
    simpa only [one_mul, Z, Y, endpoint] using co
  have part := time_partial n p h
  rw [ratio] at part
  have sums : gramPole n p .LH 0 0 + gramPole n p .HD 0 0 + gramPole n p .DE 0 0 =
      (rightTime n p)^2-1 := congrFun (congrFun (finite_gram n p h) 0) 0
  have d : 0 ≤ gramPole n p .HD 0 0 := by
    obtain ⟨v,hv⟩ := gram_pole_square n p h .D
    change gramPole n p FiniteRod.D.lo 0 0 ≥ 0
    rw [hv];change 0 ≤ (2*residue n p .D .HD)*(v 0*v 0)
    exact mul_nonneg (by linarith [hdm]) (mul_self_nonneg _)
  have e : 0 ≤ gramPole n p .DE 0 0 := by
    obtain ⟨v,hv⟩ := gram_pole_square n p h .E
    change gramPole n p FiniteRod.E.lo 0 0 ≥ 0
    rw [hv];change 0 ≤ (2*residue n p .E .DE)*(v 0*v 0)
    exact mul_nonneg (by linarith [h.eMinus]) (mul_self_nonneg _)
  have ds : Z p/S p=1+p.h/S p := by field_simp [s.ne'];unfold Z Y S;ring
  have de : Z p/p.e=1+Y p/p.e := by field_simp [h.outer.ne'];unfold Z;ring
  rw [ds,de] at part
  have id : 1-(rightTime n p)^2 = Z p*(1-1/cornerPressure p (S p)) +
      p.h/S p*gramPole n p .HD 0 0 + Y p/p.e*gramPole n p .DE 0 0 := by
    linear_combination part+sums
  rw [id]
  linarith [mul_nonneg (div_pos h.horizon s).le d, mul_nonneg (div_pos Yp h.outer).le e]

private theorem scalar_bounds (a m u q c d e : ℝ) (H D E : Fin 3 → ℝ)
    (hu : 0<u) (ha : 0<1-a^2) (hc : c<0) (hd : 0<d) (he : 0<e)
    (eq : c • outerSquare H + d • outerSquare D + e • outerSquare E = finiteGram a m u q) :
    0 ≤ 1-u*(1-a^2) ∧ 1-u*(1-a^2)<1 ∧ u*m^2 ≤ (q-1)*(1-u*(1-a^2)) := by
  let L : Mat := fun i => ![H i,D i,E i]
  have prod : L*diagonal ![c,d,e]*Lᵀ = finiteGram a m u q := by
    rw [←eq]
    ext i j
    rw [Matrix.mul_apply,Fin.sum_univ_three]
    simp only [Matrix.mul_diagonal, Matrix.transpose_apply]
    simp [L,outerSquare]
    ring
  have dd : (finiteGram a m u q).det = c*d*e*L.det^2 := by
    rw [←prod,Matrix.det_mul,Matrix.det_mul,Matrix.det_diagonal,Matrix.det_transpose]
    simp [Fin.prod_univ_three];ring
  have sign : (finiteGram a m u q).det ≤ 0 := by
    rw [dd]
    exact mul_nonpos_of_nonpos_of_nonneg (mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hc hd) he).le
      (sq_nonneg _)
  have df : (finiteGram a m u q).det = u*m^2-(q-1)*(1-u*(1-a^2)) := by
    simp [finiteGram,Matrix.det_fin_three];ring
  have q00 : c*(H 0*H 0)+d*(D 0*D 0)+e*(E 0*E 0)=a^2-1 := congrFun (congrFun eq 0) 0
  have q01 : c*(H 0*H 1)+d*(D 0*D 1)+e*(E 0*E 1)=a := congrFun (congrFun eq 0) 1
  have q11 : c*(H 1*H 1)+d*(D 1*D 1)+e*(E 1*E 1)=1-u := congrFun (congrFun eq 1) 1
  have hn : H 0 ≠ 0 := by
    intro z;rw [z] at q00
    nlinarith [mul_nonneg hd.le (sq_nonneg (D 0)),mul_nonneg he.le (sq_nonneg (E 0))]
  let Q := d*(H 1*D 0-H 0*D 1)^2+e*(H 1*E 0-H 0*E 1)^2
  have hQ : 0 ≤ Q := by dsimp [Q];positivity
  have Qeq : (a^2-1)*(H 1)^2-2*a*H 0*H 1+(1-u)*(H 0)^2=Q := by
    unfold Q
    linear_combination -(H 1)^2*q00 + 2*H 0*H 1*q01 - (H 0)^2*q11
  have sq : (a^2-1)*Q = ((a^2-1)*H 1-a*H 0)^2-(1-u*(1-a^2))*(H 0)^2 := by
    rw [←Qeq];ring
  refine ⟨?_,by nlinarith [mul_pos hu ha],by linarith [df]⟩
  by_contra! neg
  have lhs := mul_nonpos_of_nonpos_of_nonneg (show a^2-1 ≤ 0 by linarith) hQ
  have rhs := mul_neg_of_neg_of_pos neg (sq_pos_of_ne_zero hn)
  nlinarith [sq_nonneg ((a^2-1)*H 1-a*H 0)]

/-- The all-spin residue inequality from the original matrix equations. -/
theorem outer_gram_bounds (n : ℝ) (p : Data) (h : SignedCorners n p)
    (hl : residue n p .L .LH < 0) (hhm : residue n p .H .LH < 0)
    (hdm : 0 < residue n p .D .HD) :
    let a := rightTime n p
    let u := 2*residue n p .R .ER
    let q := -2*residue n p .E .ER
    let F := 1-u*(1-a^2)
    0<1-a^2 ∧ 0≤F ∧ F<1 ∧ u*(n-1)^2≤(q-1)*F := by
  let s := S p
  have hs : 0<s := add_pos h.inner h.outer
  have Zp : 0 < Z p := add_pos (add_pos h.horizon h.inner) h.outer
  have pp : 1 < cornerPressure p s :=
    lt_of_lt_of_le (by linarith [one_div_pos.mpr hs]) (signed_corner_pressure_ge n p
      h.horizon h.inner h.outer h.symmetry hl s hs)
  have gap : 0<1-1/cornerPressure p s := sub_pos.mpr ((div_lt_one (by linarith)).2 pp)
  have ha := lt_of_lt_of_le (mul_pos Zp gap) (outer_time_lower n p h hl hdm)
  obtain ⟨v₀,h0⟩ := gram_pole_square n p h .H
  obtain ⟨v₁,h1⟩ := gram_pole_square n p h .D
  obtain ⟨v₂,h2⟩ := gram_pole_square n p h .E
  have ex := finite_gram n p h
  change gramPole n p FiniteRod.H.lo + gramPole n p FiniteRod.D.lo + gramPole n p FiniteRod.E.lo = _ at ex
  rw [h0,h1,h2] at ex
  exact ⟨ha, scalar_bounds _ _ _ _ _ _ _ v₀ v₁ v₂ (by linarith [h.rMinus])
    ha (show 2*residue n p .H .LH<0 by linarith) (show 0<2*residue n p .D .HD by linarith)
    (show 0<2*residue n p .E .DE by linarith [h.eMinus]) ex⟩

theorem lens_outer_unbalanced (n : ℝ) (p : Data) (h : SignedCorners n p)
    (hl : residue n p .L .LH < 0) (hhm : residue n p .H .LH < 0)
    (hdm : 0 < residue n p .D .HD) (hm : 1 ≤ (n-1)^2) :
    residue n p .E .ER + residue n p .R .ER < 0 := by
  obtain ⟨_,F0,F1,ineq⟩ := outer_gram_bounds n p h hl hhm hdm
  let u := 2*residue n p .R .ER
  let q := -2*residue n p .E .ER
  let F := 1-u*(1-(rightTime n p)^2)
  change 0 ≤ F at F0
  change F < 1 at F1
  change u*(n-1)^2 ≤ (q-1)*F at ineq
  have hu : 0 < u := by dsimp [u];linarith [h.rMinus]
  have g : u ≤ u*(n-1)^2 := by nlinarith [mul_nonneg hu.le (sub_nonneg.mpr hm)]
  have pos : 0 < q-1 := pos_of_mul_pos_left (lt_of_lt_of_le (lt_of_lt_of_le hu g) ineq) F0
  have lt : (q-1)*F < q-1 := by nlinarith [mul_pos pos (sub_pos.mpr F1)]
  dsimp [q,u] at *
  linarith

theorem integer_outer_unbalanced (n : ℤ) (hne : n ≠ 1) (p : Data) (h : SignedCorners (n:ℝ) p)
    (hl : residue n p .L .LH < 0) (hhm : residue n p .H .LH < 0)
    (hdm : 0 < residue n p .D .HD) :
    residue n p .E .ER + residue n p .R .ER < 0 := by
  apply lens_outer_unbalanced n p h hl hhm hdm
  rcases (show n≤0 ∨ 2≤n by omega) with h₀|h₂
  · have c : (n:ℝ)≤0 := by exact_mod_cast h₀
    nlinarith [sq_nonneg (n:ℝ)]
  · have c : (2:ℝ)≤n := by exact_mod_cast h₂
    nlinarith [mul_nonneg (sub_nonneg.mpr c) (show (0:ℝ)≤n by linarith)]

theorem winding_two_outer_witness :
    SignedCorners 2 reductionWitness ∧ residue 2 reductionWitness .L .LH < 0 ∧
    residue 2 reductionWitness .H .LH < 0 ∧ 0 < residue 2 reductionWitness .D .HD ∧
    residue 2 reductionWitness .E .ER + residue 2 reductionWitness .R .ER = -(5/4:ℝ) := by
  obtain ⟨l,k,_,d,_,_,e,r⟩ := reduction_witness_residues
  exact ⟨corner_static_signed,by rw [l];norm_num,by rw [k];norm_num,by rw [d];norm_num,
    by rw [e,r];norm_num⟩

/-- At zero winding, deletion of E leaves the regular four-rod ring and its
remaining axis corner is exactly balanced. -/
theorem deleted_ring_outer_control :
    let z : Data := ⟨balancedRing,0,0,0⟩
    z.e = 0 ∧ FourRod.residue 0 balancedRing .finite .third +
      FourRod.residue 0 balancedRing .right .third = 0 := by
  obtain ⟨hz,_,l,r,_⟩ := corner_reduced_ring
  exact ⟨hz,by rw [l,r];norm_num⟩

#print axioms deleted_ring_outer_control
#print axioms lens_outer_unbalanced
#print axioms outer_time_lower
#print axioms outer_gram_bounds
#print axioms integer_outer_unbalanced
#print axioms winding_two_outer_witness
end
end VacuumBlackHoles.FiveRod.OuterGram
