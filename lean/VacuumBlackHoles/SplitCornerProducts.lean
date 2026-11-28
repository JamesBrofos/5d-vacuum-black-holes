import VacuumBlackHoles.SplitSpatialMoments

/-! Both exact corner products exceed one in the split order, for all slopes and both spins. -/
namespace VacuumBlackHoles.Split
noncomputable section
open Matrix
open scoped Matrix

def Data.outerPrefix (p : Data) :=
  (p.other .ER)⁻¹ • (p.leftAdj p.Z*(p.finite .D p.Z*p.finite .H p.Z))

private theorem outer_prefix_vec (p : Data) :
    p.leftVector .ER=p.outerPrefix *ᵥ p.dir .E := by
  rw [(vector_form p).2.2]
  simp [Data.outerPrefix,Data.other,Matrix.smul_mulVec,mul_comm,mul_assoc]

private theorem adj_finite (p : Data) (i : FiniteRod) (y : ℝ) :
    (p.finite i y).adjugate=(y-p.atY i.hi) • p.backwardFinite i y := by
  cases i <;> ext j k <;> fin_cases j <;> fin_cases k <;>
    simp [Matrix.adjugate_fin_three,Data.finite,Data.backwardFinite,Data.jump,FiniteRod.lo,
      FiniteRod.hi,Data.atY,Data.Z,Data.Y,Data.h] <;> ring
  all_goals simp

private theorem wedge (p : Data) (T : Mat) :
    let den := p.other .ER
    let B := den⁻¹ • (p.leftAdj p.Z*T)
    B 2 0*(B *ᵥ p.dir .E) 0-B 0 0*(B *ᵥ p.dir .E) 2 =
      den⁻¹^2*p.Z*(p.t*T.adjugate 2 1+(p.e+p.b*p.t)*T.adjugate 1 1) := by
  dsimp only
  simp [Data.leftAdj,Data.dir,Data.frame,Data.upper,SameSide.Frame.adj,SameSide.adjCore,
    Matrix.adjugate_fin_three,Matrix.mulVec,dotProduct,
    Matrix.vecMul_apply_eq_sum,Fin.sum_univ_three]
  ring

private theorem right_back (p : Data) :
    let G := p.backwardFinite .H p.Z*p.backwardFinite .D p.Z
    p.backMid p.Z 1 1=(p.e+p.b*p.t)*G 1 1+p.t*G 2 1 := by
  dsimp only
  unfold Data.backMid
  rw [Matrix.mul_assoc]
  generalize p.backwardFinite .H p.Z*p.backwardFinite .D p.Z=M
  simp [Data.backwardFinite,Data.jump,FiniteRod.lo,Data.atY,Matrix.mul_apply,Fin.sum_univ_three,
    Data.Z];ring
  all_goals simp

private theorem exterior_cofactor (p : Data) (h : Signed p) :
    p.outerPrefix 2 0*p.leftVector .ER 0-p.outerPrefix 0 0*p.leftVector .ER 2=p.u := by
  let T := p.finite .D p.Z*p.finite .H p.Z
  let G := p.backwardFinite .H p.Z*p.backwardFinite .D p.Z
  have adj : T.adjugate=((p.Z-p.Y)*(p.Z-p.d)) • G := by
    simp only [T,G,Matrix.adjugate_mul_distrib,adj_finite,FiniteRod.hi,Data.atY,
      Matrix.smul_mul,Matrix.mul_smul,smul_smul,mul_comm (p.Z-p.d) (p.Z-p.Y)]
  have w := wedge p T
  change p.outerPrefix 2 0*(p.outerPrefix *ᵥ p.dir .E) 0-
    p.outerPrefix 0 0*(p.outerPrefix *ᵥ p.dir .E) 2=_ at w
  rw [outer_prefix_vec,w,adj]
  have rt := right_back p
  change p.backMid p.Z 1 1=(p.e+p.b*p.t)*G 1 1+p.t*G 2 1 at rt
  have z : p.Z≠0 := by dsimp [Data.Z,Data.Y];linarith [h.horizon,h.d,h.e]
  have zd : p.Z-p.d≠0 := by dsimp [Data.Z,Data.Y];linarith [h.horizon,h.e]
  have ze : p.Z-p.Y≠0 := by dsimp [Data.Z];linarith [h.e]
  simp [Data.u,Data.r,Data.pole,Data.atY,right_axial,rt,Data.other]
  field_simp [z,zd,ze];ring

theorem outer_product_time (p : Data) (h : Signed p) : p.q*p.u= -p.outerPrefix 0 0 := by
  have r := exterior_cofactor p h
  have a := terminal_column p h 0
  have b := terminal_column p h 2
  change p.q*p.leftVector .ER 0=0 at a
  change p.q*p.leftVector .ER 2=1 at b
  linear_combination -p.q*r+p.outerPrefix 2 0*a-p.outerPrefix 0 0*b

private theorem prefix_time (p : Data) (h : Signed p) :
    -p.outerPrefix 0 0=1+(1+p.beta*p.j2/p.Z+p.J*(p.f-p.beta*p.x/p.Z)/p.W)/p.e := by
  have zd : p.Z-p.d=p.W := by dsimp [Data.Z,Data.Y,Data.W];ring
  have zy : p.Z-p.Y=p.e := by dsimp [Data.Z];ring
  have z : p.Z≠0 := by dsimp [Data.Z,Data.Y];linarith [h.horizon,h.d,h.e]
  have w : p.W≠0 := by dsimp [Data.W];linarith [h.horizon,h.e]
  simp [Data.outerPrefix,Data.other,Data.leftAdj,Data.frame,Data.upper,SameSide.Frame.adj,
    SameSide.adjCore,Data.finite,Data.jump,FiniteRod.hi,Data.atY,Matrix.mul_apply,
    Matrix.vecMul_apply_eq_sum,Fin.sum_univ_three,zd,zy,Data.J]
  field_simp [z,w,h.e.ne'];ring

theorem outer_corner_product (p : Data) (h : Signed p) :
    p.q*p.u=1+(1+p.Y*p.ell*p.beta^2/p.Z+p.J^2/(p.h*p.upperD*p.W))/p.e := by
  let v := p.J^2/(p.h*p.upperD)
  have en : p.J*p.f+p.beta*p.j2=p.Y*p.ell*p.beta^2+v := left_time_energy p h
  have sk := first_time_skew p h
  have yy : p.Y≠0 := by dsimp [Data.Y];linarith [h.d,h.horizon]
  change p.ell*p.beta=(p.d*p.j2+p.J*p.x)/(p.d*p.Y) at sk
  field_simp [h.d.ne',yy] at sk
  have zw : p.Z=p.W+p.d := by dsimp [Data.Z,Data.Y,Data.W];ring
  have mix : p.W*p.beta*p.j2+p.Z*p.J*p.f-p.J*p.beta*p.x=p.Y*p.W*p.ell*p.beta^2+p.Z*v := by
    rw [zw]
    linear_combination (p.W+p.d)*en+p.beta*sk
  have zz : p.Z≠0 := by dsimp [Data.Z,Data.Y];linarith [h.d,h.horizon,h.e]
  have ww : p.W≠0 := by dsimp [Data.W];linarith [h.horizon,h.e]
  have eq : p.beta*p.j2/p.Z+p.J*(p.f-p.beta*p.x/p.Z)/p.W = p.Y*p.ell*p.beta^2/p.Z+v/p.W := by
    field_simp [zz,ww];linear_combination mix
  rw [outer_product_time p h,prefix_time p h]
  rw [show 1+p.beta*p.j2/p.Z+p.J*(p.f-p.beta*p.x/p.Z)/p.W =
    1+(p.beta*p.j2/p.Z+p.J*(p.f-p.beta*p.x/p.Z)/p.W) by ring,eq]
  unfold v
  rw [div_div];ring

theorem inner_corner_product (p : Data) (h : Signed p) :
    p.s*p.ell=1+(1+p.W*p.u*p.alpha^2/p.Z+p.K^2/(p.h*p.lowerE*p.Y))/p.d := by
  have q := outer_corner_product p.reflect (reflected_signed p h)
  obtain ⟨hh,Y,beta,J,ell,_,D,Q,u,_⟩ := reflect_data p
  have zz : p.reflect.Z=p.Z := by simp [Data.Z,Data.Y,Data.h,Data.reflect];ring
  have w : p.reflect.W=p.Y := by simp [Data.W,Data.Y,Data.reflect,Data.h];ring
  rw [hh,Y,beta,J,ell,D,Q,u,zz,w] at q
  exact q

theorem split_corner_products_gt_one (p : Data) (h : Signed p) : 1<p.s*p.ell ∧ 1<p.q*p.u := by
  have d : 0<p.upperD := by dsimp [Data.upperD];linarith [h.dp]
  have r : 0<p.lowerE := by dsimp [Data.lowerE];linarith [h.em]
  have l : 0<p.ell := by dsimp [Data.ell];linarith [h.l]
  have u : 0<p.u := by dsimp [Data.u];linarith [h.r]
  have y : 0<p.Y := by dsimp [Data.Y];linarith [h.d,h.horizon]
  have w : 0<p.W := by dsimp [Data.W];linarith [h.e,h.horizon]
  have z : 0<p.Z := by dsimp [Data.Z];linarith [h.e]
  have hd := h.d
  have hh := h.horizon
  have he := h.e
  rw [inner_corner_product p h,outer_corner_product p h]
  constructor <;> apply lt_add_of_pos_right <;> positivity

theorem horizon_reciprocal (p : Data) (h : Signed p) :
    1/p.upperH=1+p.ell*p.beta^2+p.J^2/(p.h^2*p.upperD) := by
  have up : p.upperH≠0 := by dsimp [Data.upperH];linarith [h.hp]
  have dp : p.upperD≠0 := by dsimp [Data.upperD];linarith [h.dp]
  have q : p.q≠0 := by dsimp [Data.q];linarith [h.ep]
  have e0 : p.leftVector .ER 0=0 := by
    have := terminal_column p h 0
    change p.q*p.leftVector .ER 0=0 at this
    exact (mul_eq_zero.mp this).resolve_left q
  have H := congrFun (congrFun (left_square p h .HE) 0) 0
  change p.pole .L .HE 0 0=p.upperH*(p.leftVector .HE 0*p.leftVector .HE 0) at H
  rw [horizon_time p h,(left_columns p h).2.2] at H
  have tim : p.T= -1/p.upperH := by
    apply (eq_div_iff up).2
    apply (mul_right_cancel₀ (time_negative p h).ne)
    linear_combination -H
  have wt := d_weight p h
  rw [←d_time p h] at wt
  have D0 : p.leftVector .DH 0=p.J/(p.h*p.upperD) := by
    apply (eq_div_iff (mul_ne_zero h.horizon.ne' dp)).2
    linear_combination (eq_div_iff h.horizon.ne').1 wt
  have eq := left_moment p h 1 0
  simp [e0] at eq
  have mom : 1= -p.ell*p.beta^2-p.upperD*(p.leftVector .DH 0)^2+p.upperH*p.T^2 := by
    dsimp [Data.ell,Data.upperD,Data.upperH];linarith
  calc 1/p.upperH=p.upperH*p.T^2 := by rw [tim];field_simp [up]
       _=1+p.ell*p.beta^2+p.upperD*(p.leftVector .DH 0)^2 := by linarith
       _=_ := by rw [D0];field_simp [h.horizon.ne',dp]

theorem axial_energy (p : Data) (h : Signed p) :
    p.ell=1-1/p.q-p.upperD*p.x^2/p.d^2+p.upperH*p.V^2 := by
  have q : p.q≠0 := by dsimp [Data.q];linarith [h.ep]
  have e2 : p.leftVector .ER 2=1/p.q := by
    apply (eq_div_iff q).2
    simpa [mul_comm] using terminal_column p h 2
  have m := left_moment p h 0 1
  simp [e2,(left_columns p h).1] at m
  have qe : 2*p.r .E .ER= -p.q := by unfold Data.q;ring
  rw [qe] at m
  unfold Data.ell Data.upperD Data.upperH
  field_simp [h.d.ne',q] at m ⊢
  linear_combination m

theorem middle_spatial_factor (p : Data) (h : Signed p) :
    0≤1-p.ell/(1+p.ell*p.beta^2)-1/p.q := by
  obtain ⟨H,D,eq⟩ := middle_squares p h
  have n : -p.upperH<0 := by dsimp [Data.upperH];linarith [h.hp]
  have d : 0<p.upperD := by dsimp [Data.upperD];linarith [h.dp]
  have el : 0<p.ell := by dsimp [Data.ell];linarith [h.l]
  have tm : 0<1+p.ell*p.beta^2 := by positivity
  have q : 0<p.q := by dsimp [Data.q];linarith [h.ep]
  have m := FiveRod.OneAxes.two_signed_minor (-p.upperH) p.upperD H D n d 0 1
  rw [←eq] at m
  simp [FiveRod.OneAxes.principalMinor,Data.middleMatrix] at m
  field_simp [tm.ne',q.ne'] at m ⊢
  linarith

#print axioms horizon_reciprocal
#print axioms axial_energy
#print axioms outer_corner_product
#print axioms inner_corner_product
#print axioms split_corner_products_gt_one
end
end VacuumBlackHoles.Split
