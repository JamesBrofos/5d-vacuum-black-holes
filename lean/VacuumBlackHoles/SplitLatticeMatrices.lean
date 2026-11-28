import VacuumBlackHoles.SplitLattice
import VacuumBlackHoles.SplitSpatialMoments
import VacuumBlackHoles.SplitTimeAtCorner

/-! Matrix hypotheses for the split horizon index, with both angular momenta unrestricted. -/
namespace VacuumBlackHoles.Split
noncomputable section
open Matrix
open scoped Matrix

theorem nonzero_balanced_residue (p : Data) (h : Signed p) (bal : p.ell=p.s) (ha : p.a≠0) :
    1<p.ell := by
  have E := left_corner_determinant p h
  change p.ell*p.a^2≤(p.s-1)*(1-p.ell*(1-p.beta^2)) at E
  rw [←bal] at E
  have el : 0<p.ell := by unfold Data.ell;linarith [h.l]
  by_contra! no
  have n : 0≤1-p.ell*(1-p.beta^2) := by nlinarith [mul_nonneg el.le (sq_nonneg p.beta)]
  nlinarith [mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr no) n,mul_pos el (sq_pos_of_ne_zero ha)]

theorem balanced_shift_lower (p : Data) (h : Signed p) (bal : p.ell=p.s) (ha : p.a≠0) :
    p.a^2+2*|p.a|≤p.ell*p.beta^2 := by
  have P := nonzero_balanced_residue p h bal ha
  have m := left_corner_determinant p h
  change p.ell*p.a^2≤(p.s-1)*(1-p.ell*(1-p.beta^2)) at m
  rw [←bal] at m
  by_contra! bad
  have gap := mul_neg_of_pos_of_neg (sub_pos.mpr P) (sub_neg.mpr bad)
  nlinarith [sq_nonneg ((p.ell-1)-|p.a|),sq_abs p.a]

theorem split_horizon_energy_bound (p : Data) (h : Signed p) (left : p.ell=p.s)
    (right : p.q=p.u) (ha : p.a≠0) (hb : p.b≠0) :
    p.h+p.Y*(p.a^2+2*|p.a|)+p.W*(p.b^2+2*|p.b|)≤1 := by
  have L := balanced_shift_lower p h left ha
  obtain ⟨_,_,beta,_,ell,s,_,_,_,_⟩ := reflect_data p
  have R := balanced_shift_lower p.reflect (reflected_signed p h)
    (by rw [ell,s,right]) (show p.reflect.a≠0 from hb)
  rw [ell,beta] at R
  change p.b^2+2*|p.b|≤p.u*p.alpha^2 at R
  have yp : 0≤p.Y := by dsimp [Data.Y];linarith [h.d,h.horizon]
  have wp : 0≤p.W := by dsimp [Data.W];linarith [h.e,h.horizon]
  have dp : 0<p.upperD := by dsimp [Data.upperD];linarith [h.dp]
  have ep : 0<p.lowerE := by dsimp [Data.lowerE];linarith [h.em]
  nlinarith [split_energy p h,mul_le_mul_of_nonneg_left L yp,mul_le_mul_of_nonneg_left R wp,
    div_nonneg (sq_nonneg p.J) (mul_pos h.horizon dp).le,div_nonneg (sq_nonneg p.K) (mul_pos h.horizon ep).le]

private theorem finite_time_poles (p : Data) (h : Signed p) :
    p.gramPole .DH 0 0= -(p.upperD*p.f^2) ∧ p.gramPole .ER 0 0= -(p.beta^2/p.q) := by
  have q0 : p.q≠0 := by dsimp [Data.q];linarith [h.ep]
  have v (i : Fin 3) : p.leftVector .ER i= ![0,p.rightX,1] i/p.q := by
    apply (eq_div_iff q0).2;simpa [mul_comm] using terminal_column p h i
  constructor
  · rw [gram_upper p h .DH (by decide)]
    simp [Data.rows,dotProduct,Fin.sum_univ_three,square,FiveRod.OuterGram.outerSquare,
      d_time p h,(left_columns p h).1,Data.upperD,Corner.lo,h.dp.ne];ring
  rw [gram_upper p h .ER (by decide)]
  have oq : 2*p.r .E .ER= -p.q := by unfold Data.q;ring
  simp [Data.rows,dotProduct,Fin.sum_univ_three,square,FiveRod.OuterGram.outerSquare,
    v,oq,Corner.lo]
  field_simp [q0]

theorem shifted_time_identity (p : Data) (h : Signed p) :
    1-(1-p.e/(p.Z*p.q))*p.beta^2=p.Y*(1-1/(p.ell*p.s))+p.h*p.upperD*p.f^2/p.d := by
  have a := time_interpolation p h
  have b := congrFun (congrFun (sumGram_eq p h) 0) 0
  have eq0 := time_value_zero p h
  change p.timeRow 0/p.other .LD=1/(p.ell*p.s) at eq0
  obtain ⟨D,R⟩ := finite_time_poles p h
  rw [eq0,D,R] at a
  change p.gramPole .LD 0 0+p.gramPole .DH 0 0+p.gramPole .HE 0 0+p.gramPole .ER 0 0 =
    1-p.beta^2 at b
  rw [gram_first p h,D,R] at b
  simp only [Matrix.diagonal_apply_eq,Matrix.cons_val_zero,zero_add] at b
  have zz : p.Z≠0 := by dsimp [Data.Z,Data.Y];linarith [h.d,h.horizon,h.e]
  have yy : p.Y≠0 := by dsimp [Data.Y];linarith [h.d,h.horizon]
  have q0 : p.q≠0 := by dsimp [Data.q];linarith [h.ep]
  have dd : p.d≠0 := h.d.ne'
  have m : p.Y*(1-1/(p.ell*p.s))= -(p.upperD*p.f^2)*(p.Y/p.d)+p.gramPole .HE 0 0-
    (p.beta^2/p.q)*(p.Y/p.Z) := by
    linear_combination (norm := (field_simp [yy,dd,zz,q0];ring)) -p.Y*a
  have dh : p.Y=p.d+p.h := rfl
  have ez : p.Z=p.Y+p.e := rfl
  rw [m]
  linear_combination (norm := (field_simp [dd,zz,q0];rw [ez,dh];ring)) -b

theorem shifted_time_bound (p : Data) (h : Signed p) (bal : p.ell=p.s) (P : 1<p.ell)
    (Q : 1<p.q) : p.beta^2<1+1/(p.q-1) := by
  have id := shifted_time_identity p h
  rw [←bal] at id
  have el2 : 1<p.ell*p.ell := by
    nlinarith [mul_pos (sub_pos.mpr P) (show 0<p.ell by linarith)]
  have ip : 0<1-1/(p.ell*p.ell) := by
    apply sub_pos.mpr
    apply (div_lt_one (by linarith : 0<p.ell*p.ell)).2
    exact el2
  have yp : 0<p.Y := by dsimp [Data.Y];linarith [h.d,h.horizon]
  have zp : 0<p.Z := by dsimp [Data.Z];linarith [h.e]
  have dp : 0<p.upperD := by dsimp [Data.upperD];linarith [h.dp]
  have v : 0<1-(1-p.e/(p.Z*p.q))*p.beta^2 := by
    rw [id];exact add_pos_of_pos_of_nonneg (mul_pos yp ip)
      (div_nonneg (mul_nonneg (mul_pos h.horizon dp).le (sq_nonneg _)) h.d.le)
  have eq : p.e/(p.Z*p.q)<1/p.q := by
    rw [←div_div]
    exact div_lt_div_of_pos_right ((div_lt_one zp).2 (by dsimp [Data.Z];linarith)) (by linarith)
  have pos : 0<1-(1-1/p.q)*p.beta^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr eq.le) (sq_nonneg p.beta)]
  have qp : 0<p.q := by linarith
  have strong := mul_pos qp pos
  have clear : p.q*(1-(1-1/p.q)*p.beta^2)=p.q-(p.q-1)*p.beta^2 := by
    field_simp [qp.ne']
  rw [clear] at strong
  calc _ < p.q/(p.q-1) := (lt_div_iff₀ (sub_pos.mpr Q)).2 (by nlinarith)
       _ = 1+1/(p.q-1) := by field_simp [(sub_pos.mpr Q).ne'];ring

/-- Both strictly positive offsets, the two strict temporal bounds and the two
nonnegative spatial forms, directly on the original signed split data. -/
theorem lattice_constraints (p : Data) (h : Signed p) (left : p.ell=p.s) (right : p.q=p.u)
    (ha : p.a≠0) (hb : p.b≠0) :
    1<p.ell ∧ 1<p.q ∧ p.beta^2<1+1/(p.q-1) ∧ p.alpha^2<1+1/(p.ell-1) ∧
    0≤p.axisT ∧ (1+p.ell*p.beta^2)*((p.ell-1)*(p.q-1)-p.z^2)=p.ell*p.q*p.axisT ∧
    0≤p.q+p.b^2-1-(p.b+p.z)^2/p.ell ∧
    (1+p.q*p.alpha^2)*((p.ell-1)*(p.q-1)-p.z^2)=
      p.q*p.ell*(p.q+p.b^2-1-(p.b+p.z)^2/p.ell) := by
  obtain ⟨_,_,bet,_,ell,s,_,q,_,z⟩ := reflect_data p
  have rr : p.reflect.ell=p.reflect.s := by rw [ell,s,right]
  have hr := reflected_signed p h
  have lp := nonzero_balanced_residue p h left ha
  have rp := nonzero_balanced_residue p.reflect hr rr (show p.reflect.a≠0 from hb)
  rw [ell,←right] at rp
  have qb : 1<p.reflect.q := by rw [q,←left];exact lp
  have ep : 1<p.reflect.ell := by rw [ell,←right];exact rp
  have ar := shifted_time_bound p.reflect hr rr ep qb
  rw [bet,q,←left] at ar
  obtain ⟨t,eq⟩ := balanced_spatial_identity p h left
  obtain ⟨t',eq'⟩ := balanced_spatial_identity p.reflect hr rr
  unfold Data.axisT at t' eq'
  rw [s,q,←left,z] at t' eq'
  change 0≤p.q+p.b^2-1-(p.b+p.z)^2/p.ell at t'
  rw [ell,←right,bet,mul_comm (p.q-1) (p.ell-1)] at eq'
  exact ⟨lp,rp,shifted_time_bound p h left lp rp,ar,t,eq,t',eq'⟩

/-- For integer slopes the original split matrix equations and joint corner
balance exclude a horizon index greater than one, with both spins unrestricted. -/
theorem split_lens_index (p : Data) (h : Signed p) (a b : ℤ) (ha : p.a=(a:ℝ))
    (hb : p.b=(b:ℝ)) (left : p.r .L .LD+p.r .D .LD=0)
    (right : p.r .E .ER+p.r .R .ER=0) : |1-a*b|≤1 := by
  by_cases a0 : a=0
  · simp [a0]
  by_cases b0 : b=0
  · simp [b0]
  have aa : p.a≠0 := by rw [ha];exact_mod_cast a0
  have bb : p.b≠0 := by rw [hb];exact_mod_cast b0
  have l : p.ell=p.s := by dsimp [Data.ell,Data.s];linarith
  have r : p.q=p.u := by dsimp [Data.q,Data.u];linarith
  obtain ⟨P,Q,lB,rB,T,E,_,F⟩ := lattice_constraints p h l r aa bb
  apply lattice_index a b p.ell p.q p.z p.beta p.alpha P Q lB rB
  · simpa [cornerRemainder,Data.axisT,←ha,←l] using T
  · simpa [cornerRemainder,Data.axisT,←ha,←l] using E
  · simpa only [cornerRemainder,←hb,mul_comm (p.q-1) (p.ell-1)] using F

#print axioms split_lens_index
#print axioms shifted_time_identity
#print axioms lattice_constraints
end
end VacuumBlackHoles.Split
