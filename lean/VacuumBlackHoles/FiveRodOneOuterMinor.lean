import VacuumBlackHoles.FiveRodOuterObstruction

/-! Removing the explicit lower E pole gives a strict conditional outer bound at winding one. -/
namespace VacuumBlackHoles.FiveRod.OneAxes
noncomputable section
open Matrix CornerSpatial OuterGram
open scoped Matrix

def zJump (p : Data) := p.g1/p.e

/-- The two lower E entries, with the original frame on each side of the last junction. -/
theorem e_mixed_entries (n : ℝ) (p : Data) (y : ℝ) :
    let V := shortProduct n p y
    let v := onOuterAxis n V
    let b := outerDiagonal n p y V
    numerator n p .E y 2 0 = p.g0*b + delta p y*(rightTime n p*v 1-v 0) ∧
    numerator n p .E y 2 1 = p.g1*b - (delta p y)^2*v 1 := by
  rw [grouped_E]
  generalize shortProduct n p y = M
  constructor <;> simp [outerE,outerDiagonal,onOuterAxis,delta,leftBlock,rightBlock,
    basisInv,adj,block,frame,winding,FourRod.basis,FourRod.basisInv,
    FourRod.block,FourRod.adjBlock,FourRod.core,FourRod.adjCore,FourRod.infinityMatrix,
    Matrix.mul_apply,Matrix.vecMul_apply_eq_sum,Fin.sum_univ_three,leftPotential,rightTime,endpoint] <;> ring

theorem lower_E_gram (n : ℝ) (p : Data) (h : SignedCorners n p) :
    gramPole n p .DE = (2*residue n p .E .DE) • outerSquare ![-p.g0,-zJump p,1] := by
  let Y := endpoint p .DE
  let C := gramPole n p .DE
  let r := 2*residue n p .E .DE
  have rp : 0<r := by dsimp [r];linarith [h.eMinus]
  have dz : delta p Y = -p.e := by simp [delta,Y,endpoint]
  have hproject := finite_lower_projector n p .E h.horizon h.inner h.outer h.symmetry
  have hn : numerator n p .E Y 2 0=0 ∧ numerator n p .E Y 2 1=0 := by
    constructor
    · have a := congrFun (congrFun hproject 2) 0
      simp [axialProjector] at a
      change 2*(numerator n p .E Y 2 0/(2*other p .DE Y)) = 0 at a
      exact (div_eq_zero_iff.mp ((mul_eq_zero.mp a).resolve_left (by norm_num))).resolve_right
        (mul_ne_zero (by norm_num) (other_ne p h.horizon h.inner h.outer .DE))
    · have a := congrFun (congrFun hproject 2) 1
      simp [axialProjector] at a
      change 2*(numerator n p .E Y 2 1/(2*other p .DE Y)) = 0 at a
      exact (div_eq_zero_iff.mp ((mul_eq_zero.mp a).resolve_left (by norm_num))).resolve_right
        (mul_ne_zero (by norm_num) (other_ne p h.horizon h.inner h.outer .DE))
  obtain ⟨_,ea⟩ := original_diagonals n p Y
  obtain ⟨c0,c1⟩ := e_mixed_entries n p Y
  rw [hn.1] at c0
  rw [hn.2] at c1
  have val : C 2 2 = r := by
    change _ = 2*(numerator n p .E Y 2 2/(2*other p .DE Y))
    rw [ea]
    simp [C,gramPole,gramNum,regularGram,Matrix.diagonal_mul,Y,div_eq_mul_inv];ring
  have time : C 2 0 = -p.g0*r := by
    rw [←val]
    change ((other p .DE Y)⁻¹ • gramNum n p Y) 2 0 =
      -p.g0*((other p .DE Y)⁻¹ • gramNum n p Y) 2 2
    simp [gramNum,regularGram,Matrix.diagonal_mul]
    linear_combination -(other p .DE Y)⁻¹*c0
  have space : C 2 1 = -zJump p*r := by
    rw [←val]
    change ((other p .DE Y)⁻¹ • gramNum n p Y) 2 1 =
      -zJump p*((other p .DE Y)⁻¹ • gramNum n p Y) 2 2
    simp [gramNum,regularGram,Matrix.diagonal_mul,dz,zJump]
    rw [dz] at c1
    field_simp [h.outer.ne',other_ne p h.horizon h.inner h.outer .DE]
    linear_combination (other p .DE Y)⁻¹*c1
  obtain ⟨v,hv⟩ := gram_pole_square n p h .E
  change C = r • outerSquare v at hv
  let w : Fin 3 → ℝ := ![-p.g0,-zJump p,1]
  have vv : v 2 * v 2 = 1 := by
    rw [hv] at val
    change r*(v 2*v 2)=r at val
    exact (mul_right_inj' rp.ne').mp (val.trans (mul_one r).symm)
  have slots (i : Fin 3) : v 2 * v i = w i := by
    fin_cases i
    · rw [hv] at time
      change r*(v 2*v 0) = _ at time
      apply (mul_right_inj' rp.ne').mp
      change r*(v 2*v 0)=r*(-p.g0)
      linarith only [time, mul_comm (-p.g0) r]
    · rw [hv] at space
      change r*(v 2*v 1) = _ at space
      apply (mul_right_inj' rp.ne').mp
      change r*(v 2*v 1)=r*(-zJump p)
      linarith only [space,mul_comm (-zJump p) r]
    · exact vv
  change C = r • outerSquare w
  rw [hv]
  congr 1
  ext i j
  change v i*v j = w i*w j
  rw [←slots i,←slots j]
  linear_combination -(v i*v j)*(vv)

def principalMinor (M : Mat) (i j : Fin 3) := M i i*M j j-M i j*M j i

theorem two_signed_minor (c d : ℝ) (H D : Fin 3 → ℝ) (hc : c < 0) (hd : 0<d) (i j : Fin 3) :
    principalMinor (c • outerSquare H+d • outerSquare D) i j ≤ 0 := by
  have eq : principalMinor (c • outerSquare H+d • outerSquare D) i j =
      c*d*(H i*D j-H j*D i)^2 := by simp [principalMinor,outerSquare];ring
  rw [eq]
  exact mul_nonpos_of_nonpos_of_nonneg (mul_neg_of_neg_of_pos hc hd).le (sq_nonneg _)

theorem weighted_time_identity (n : ℝ) (p : Data) (h : SignedCorners n p)
    (hl : residue n p .L .LH < 0) :
    1-(rightTime n p)^2 = Z p*(1-1/cornerPressure p (S p)) +
      p.h/S p*gramPole n p .HD 0 0 + Y p/p.e*gramPole n p .DE 0 0 := by
  have s : 0<S p := add_pos h.inner h.outer
  have pp : 0<cornerPressure p (S p) :=
    lt_of_lt_of_le (by positivity) (signed_corner_pressure_ge n p h.horizon h.inner h.outer
      h.symmetry hl (S p) s)
  have ratio : timeNumerator n p (Z p)/cubicDen p (Z p)=1/cornerPressure p (S p) := by
    apply (div_eq_div_iff (cubicDen_outer_pos p h.horizon h.inner h.outer).ne' pp.ne').2
    simpa only [one_mul,Z,Y,endpoint] using time_at_outer n p h.horizon h.inner h.outer h.symmetry
  have part := time_partial n p h
  rw [ratio,show Z p/S p = 1+p.h/S p by field_simp [s.ne'];unfold Z Y S;ring,
    show Z p/p.e = 1+Y p/p.e by field_simp [h.outer.ne'];unfold Z;ring] at part
  have sums : gramPole n p .LH 0 0 + gramPole n p .HD 0 0 + gramPole n p .DE 0 0 =
      (rightTime n p)^2-1 := congrFun (congrFun (finite_gram n p h) 0) 0
  linear_combination part+sums

theorem complementary_outer_bound (p : Data) (h : SignedCorners 1 p)
    (hl : residue 1 p .L .LH < 0) (hhm : residue 1 p .H .LH < 0)
    (hdm : 0 < residue 1 p .D .HD) :
    Y p*(2*residue 1 p .E .DE) < Z p*((-2*residue 1 p .E .ER)-1) := by
  let a := rightTime 1 p
  let v := 1-a^2
  let r := 2*residue 1 p .E .DE
  let q := -2*residue 1 p .E .ER
  obtain ⟨_,h₀⟩ := gram_pole_square 1 p h .H
  obtain ⟨_,h₁⟩ := gram_pole_square 1 p h .D
  have he := lower_E_gram 1 p h
  have fin := finite_gram 1 p h
  have eq : gramPole 1 p .LH + gramPole 1 p .HD =
      finiteGram a 0 (2*residue 1 p .R .ER) q - r • outerSquare ![-p.g0,-zJump p,1] := by
    rw [←he];simpa [a,q] using eq_sub_of_add_eq fin
  have minor : v*(r-q+1) - r*(q-1)*p.g0^2 ≤ 0 := by
    have M : principalMinor (gramPole 1 p .LH+gramPole 1 p .HD) 0 2 ≤ 0 := by
      change principalMinor (gramPole 1 p FiniteRod.H.lo+gramPole 1 p FiniteRod.D.lo) 0 2 ≤ 0
      rw [h₀,h₁]
      exact two_signed_minor _ _ _ _ (by change 2*residue 1 p .H .LH<0;linarith)
        (by change 0<2*residue 1 p .D .HD;linarith) _ _
    rw [eq] at M
    simp [principalMinor,finiteGram,outerSquare] at M
    dsimp [v];nlinarith only [M]
  have vp : 0<v := (outer_gram_bounds 1 p h hl hhm hdm).1
  have rp : 0<r := by dsimp [r];linarith [h.eMinus]
  have Yp : 0 < Y p := add_pos h.horizon h.inner
  have Zp : 0 < Z p := add_pos Yp h.outer
  have sp : 0 < S p := add_pos h.inner h.outer
  have pp : 1 < cornerPressure p (S p) :=
    lt_of_lt_of_le (by linarith [one_div_pos.mpr sp]) (signed_corner_pressure_ge _ _ h.horizon
      h.inner h.outer h.symmetry hl _ sp)
  have time := weighted_time_identity 1 p h hl
  rw [he] at time
  change v = _ + _ + Y p/p.e * (r*((-p.g0)*(-p.g0))) at time
  have hD : 0 ≤ gramPole 1 p .HD 0 0 := by
    change 0 ≤ gramPole 1 p FiniteRod.D.lo 0 0
    rw [h₁]
    exact mul_nonneg (show 0≤2*residue 1 p .D .HD by linarith) (mul_self_nonneg _)
  have pos0 : 0 < Z p*(1-1/cornerPressure p (S p)) :=
    mul_pos Zp (sub_pos.mpr ((div_lt_one (by linarith)).2 pp))
  have J : Y p/p.e*(r*p.g0^2)<v := by
    nlinarith [mul_nonneg (div_pos h.horizon sp).le hD]
  have q1 : 0<q-1 := by
    by_contra! b
    have nonpos := mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos rp.le b)
      (sq_nonneg p.g0)
    have pos := mul_pos vp (show 0<r-q+1 by linarith)
    linarith
  have J' : Y p*(r*p.g0^2) < p.e*v := by
    have eq : Y p*(r*p.g0^2)/p.e = Y p/p.e*(r*p.g0^2) := by ring
    exact ((div_lt_iff₀ h.outer).1 (eq.trans_lt J)).trans_eq (mul_comm _ _)
  have g := mul_le_mul_of_nonneg_left minor Yp.le
  have k := mul_lt_mul_of_pos_left J' q1
  change Y p*r < Z p*(q-1)
  apply lt_of_mul_lt_mul_left (a := v) _ vp.le
  unfold Z
  nlinarith only [g,k]

#print axioms lower_E_gram
#print axioms complementary_outer_bound
end
end VacuumBlackHoles.FiveRod.OneAxes
