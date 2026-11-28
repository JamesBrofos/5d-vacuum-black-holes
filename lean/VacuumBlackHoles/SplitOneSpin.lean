import VacuumBlackHoles.SplitTimeColumns
import VacuumBlackHoles.SplitGramMoments

/-! Strict imbalance of the original left split corner when the second angular momentum vanishes. -/
namespace VacuumBlackHoles.Split
noncomputable section
open Matrix
open scoped Matrix

def form (M : Mat) (v : Vec) := dotProduct v (M *ᵥ v)

private theorem form_add (A B : Mat) (v : Vec) : form (A+B) v=form A v+form B v := by
  simp [form,Matrix.add_mulVec,dotProduct_add]

private theorem form_square (z : ℝ) (u v : Vec) :
    form (z • square u) v=z*(dotProduct v u)^2 := by
  simp [form,Matrix.mulVec,dotProduct,Fin.sum_univ_three,square,FiveRod.OuterGram.outerSquare,
    Matrix.smul_apply];ring

/-- The affine time and axial moment with arbitrary coefficients. -/
theorem left_moment (p : Data) (h : Signed p) (c l : ℝ) :
    c^2-l^2=2*p.r .L .LD*(l+c*p.beta)^2+
      2*p.r .D .DH*(c*p.leftVector .DH 0+l*p.leftVector .DH 2)^2+
      2*p.r .H .HE*(c*p.T+l*p.V)^2+
      2*p.r .E .ER*(c*p.leftVector .ER 0+l*p.leftVector .ER 2)^2 := by
  let w : Vec := ![c,l+c*p.beta,0]
  have eval (i : Corner) : dotProduct w (p.rows (p.atY i)*ᵥ p.leftVector i)=
      c*p.leftVector i 0+l*p.leftVector i 2 := by
    simp [w,Data.rows,dotProduct,Matrix.mulVec,Fin.sum_univ_three];ring
  have first : form (p.gramPole .LD) w=2*p.r .L .LD*(l+c*p.beta)^2 := by
    rw [gram_first p h]
    simp [form,w,Matrix.mulVec,dotProduct,Fin.sum_univ_three];ring
  have inf : form (atInfinity p) w=c^2-l^2 := by
    simp [form,w,atInfinity,Matrix.mulVec,dotProduct,Fin.sum_univ_three];ring
  have M := congrArg (fun K => form K w) (sumGram_eq p h)
  rw [Data.sumGram,form_add,form_add,form_add,first,inf,gram_upper p h .DH (by decide),
    gram_upper p h .HE (by decide),gram_upper p h .ER (by decide),form_square,form_square,
    form_square,eval,eval,eval,(left_columns p h).2.1,(left_columns p h).2.2] at M
  exact M.symm

theorem time_negative (p : Data) (h : Signed p) : p.T<0 := by
  have m := left_moment p h 1 0
  norm_num at m
  have S := congrFun (congrFun (left_square p h .HE) 0) 0
  change p.pole .L .HE 0 0=2*p.r .H .HE*(p.leftVector .HE 0*p.leftVector .HE 0) at S
  rw [horizon_time p h,(left_columns p h).2.2] at S
  nlinarith [mul_nonpos_of_nonpos_of_nonneg h.l.le (sq_nonneg p.beta),
    mul_nonpos_of_nonpos_of_nonneg h.dp.le (sq_nonneg (p.leftVector .DH 0)),
    mul_nonpos_of_nonpos_of_nonneg h.ep.le (sq_nonneg (p.leftVector .ER 0))]

theorem left_mass_identity (p : Data) (h : Signed p) :
    p.h*p.V=p.d*(-2*p.r .L .LD)*p.beta-p.j2 := by
  have S := first_time_skew p h
  have dy : p.Y≠0 := by dsimp [Data.Y];linarith [h.d,h.horizon]
  field_simp [h.d.ne',dy] at S
  unfold Data.V
  field_simp [h.horizon.ne',dy]
  have yy : p.Y=p.d+p.h := rfl
  rw [yy] at S ⊢
  linear_combination -S

theorem left_upper_strict (p : Data) (h : Signed p) (hj : p.j2=0) :
    -2*p.r .L .LD<1 := by
  let ell := -2*p.r .L .LD
  let c := -p.V/p.T
  have ep : 0<ell := by dsimp [ell];linarith [h.l]
  have tn := time_negative p h
  have kill : c*p.T+p.V=0  := by dsimp [c];field_simp [tn.ne];ring
  have mass : p.h*p.V=p.d*ell*p.beta := by simpa [hj,ell] using left_mass_identity p h
  have vβ : 0≤p.V*p.beta := by
    apply nonneg_of_mul_nonneg_right (a:=p.h) _ h.horizon
    rw [←mul_assoc,mass];nlinarith [mul_nonneg (mul_pos h.d ep).le (sq_nonneg p.beta)]
  have cβ : 0≤c*p.beta := by
    dsimp [c]
    rw [div_mul_eq_mul_div,neg_mul]
    exact div_nonneg_of_nonpos (neg_nonpos.mpr vβ) tn.le
  have eq := left_moment p h c 1
  simp only [one_mul,one_pow,kill,zero_pow (by decide : 2≠0),mul_zero,add_zero] at eq
  let D := c*p.leftVector .DH 0+p.leftVector .DH 2
  let E := c*p.leftVector .ER 0+p.leftVector .ER 2
  have dsg : 0≤(-2*p.r .D .DH)*D^2 :=
    mul_nonneg (by linarith [h.dp]) (sq_nonneg D)
  have esg : 0≤(-2*p.r .E .ER)*E^2 :=
    mul_nonneg (by linarith [h.ep]) (sq_nonneg E)
  have total : c^2+ell*(1+c*p.beta)^2+(-2*p.r .D .DH)*D^2+(-2*p.r .E .ER)*E^2=1 := by
    dsimp [ell,D,E];linarith
  by_contra! bad
  change 1≤ell at bad
  have big : 1≤ell*(1+c*p.beta)^2 := by
    calc _ ≤ ell := bad
         _ = ell*1 := (mul_one _).symm
         _ ≤ _ := mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (c*p.beta)]) ep.le
  have cc : c=0 := by nlinarith [sq_nonneg c]
  have d0 : D=0 := by
    by_contra hn
    have := mul_pos (show 0< -2*p.r .D .DH by linarith [h.dp]) (sq_pos_of_ne_zero hn)
    nlinarith [sq_nonneg c]
  have e0 : E=0 := by
    by_contra hn
    have := mul_pos (show 0< -2*p.r .E .ER by linarith [h.ep]) (sq_pos_of_ne_zero hn)
    nlinarith [sq_nonneg c]
  have dx : p.x=0 := by
    simp [D,cc,(left_columns p h).1,h.d.ne'] at d0
    exact d0
  have ee : p.e+p.b*p.t=0 := by
    have nz : p.Z≠0 := by dsimp [Data.Z,Data.Y];linarith [h.d,h.horizon,h.e]
    simpa [E,cc,last_projection p h hj dx,nz] using e0
  exact h.r.ne' (equality_right_zero p hj dx ee)

private theorem det_sign (x z t : ℝ) (X Z T : Vec) (hx : x<0) (hz : 0<z) (ht : 0<t) :
    (x • square X+z • square Z+t • square T).det≤0 := by
  let L : Mat := fun i j => ![X i,Z i,T i] j
  have eq : x • square X+z • square Z+t • square T=L*diagonal ![x,z,t]*Lᵀ := by
    ext i j
    rw [Matrix.mul_apply,Fin.sum_univ_three]
    simp only [Matrix.mul_diagonal,Matrix.transpose_apply]
    simp [L,square,FiveRod.OuterGram.outerSquare];ring
  rw [eq,Matrix.det_mul,Matrix.det_mul,Matrix.det_diagonal,Matrix.det_transpose]
  simp [Fin.prod_univ_three]
  nlinarith [mul_nonpos_of_nonpos_of_nonneg (mul_neg_of_neg_of_pos
    (mul_neg_of_neg_of_pos hx hz) ht).le (sq_nonneg L.det)]

theorem left_corner_determinant (p : Data) (h : Signed p) :
    (-2*p.r .L .LD)*p.a^2 ≤ (2*p.r .D .LD-1)*
      (1-(-2*p.r .L .LD)*(1-p.beta^2)) := by
  let X := p.rows (p.atY .HE)*ᵥ p.leftVector .HE
  let Z := p.rows (p.atY .DH)*ᵥ p.leftVector .DH
  let T := p.rows (p.atY .ER)*ᵥ p.leftVector .ER
  have sig := det_sign (-2*p.r .H .HE) (-2*p.r .D .DH) (-2*p.r .E .ER) X Z T
    (by linarith [h.hp]) (by linarith [h.dp]) (by linarith [h.ep])
  have mom := sumGram_eq p h
  rw [Data.sumGram,gram_first p h,gram_upper p h .DH (by decide),gram_upper p h .HE (by decide),
    gram_upper p h .ER (by decide)] at mom
  change diagonal ![0,2*p.r .L .LD,2*p.r .D .LD]+(2*p.r .D .DH) • square Z+
    (2*p.r .H .HE) • square X+(2*p.r .E .ER) • square T=atInfinity p at mom
  have m : (-2*p.r .H .HE) • square X+(-2*p.r .D .DH) • square Z+(-2*p.r .E .ER) • square T =
      diagonal ![0,2*p.r .L .LD,2*p.r .D .LD]-atInfinity p := by
    rw [←mom];module
  rw [m] at sig
  let N : Mat := !![p.beta^2-1,-p.beta,-p.a*p.beta;
    -p.beta,1+2*p.r .L .LD,p.a; -p.a*p.beta,p.a,2*p.r .D .LD-1+p.a^2]
  have eqN : diagonal ![0,2*p.r .L .LD,2*p.r .D .LD]-atInfinity p=N := by
    ext i j;fin_cases i <;> fin_cases j <;> simp [N,atInfinity,diagonal] <;> ring
  rw [eqN] at sig
  simp [N,Matrix.det_fin_three] at sig
  nlinarith

/-- The split order L,D,H,E,R with arbitrary slopes, positive lengths and both possible spins. -/
theorem second_spin_zero (p : Data) (h : Signed p) (hj : p.j2=0) :
    -2*p.r .L .LD<1 ∧ 1≤2*p.r .D .LD := by
  have u := left_upper_strict p h hj
  have d := left_corner_determinant p h
  have el : 0< -2*p.r .L .LD := by linarith [h.l]
  have f : 0<1-(-2*p.r .L .LD)*(1-p.beta^2) := by
    nlinarith [mul_nonneg el.le (sq_nonneg p.beta)]
  exact ⟨u,by
    by_contra! no
    nlinarith [mul_neg_of_neg_of_pos (sub_neg.mpr no) f,mul_nonneg el.le (sq_nonneg p.a)]⟩

#print axioms first_time_skew
#print axioms left_moment
#print axioms second_spin_zero
end
end VacuumBlackHoles.Split
