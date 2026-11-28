import VacuumBlackHoles.GeneralHorizonNativePolynomial
import VacuumBlackHoles.GeneralTransferCollected

/-! The normalized asymptotic mass fixes the determinant of the physical
shifted horizon form's affine coefficient, for arbitrary finite axial lists. -/
namespace VacuumBlackHoles.GeneralHorizonNative
noncomputable section
open Matrix Polynomial Finset Filter General GeneralTransfer SameSide
open scoped Matrix Topology

theorem tendsto_matrix_product {α m n k : Type*} [Fintype n] {l : Filter α}
    {f : α → Matrix m n ℝ} {g : α → Matrix n k ℝ} {a : Matrix m n ℝ} {b : Matrix n k ℝ}
    (hf : Tendsto f l (𝓝 a)) (hg : Tendsto g l (𝓝 b)) :
    Tendsto (fun x => f x*g x) l (𝓝 (a*b)) :=
  (continuous_fst.matrix_mul continuous_snd).continuousAt.tendsto.comp (hf.prodMk_nhds hg)

theorem tendsto_transpose {α m n : Type*} {l : Filter α} {f : α → Matrix m n ℝ}
    {a : Matrix m n ℝ} (hf : Tendsto f l (𝓝 a)) : Tendsto (fun x => (f x)ᵀ) l (𝓝 aᵀ) :=
  continuous_id.matrix_transpose.continuousAt.tendsto.comp hf

theorem before_junctions (d : D) : beforeH d=junctions 0 d.L (d.leftAxes++[d.H]) := by
  rw [Chain.junctions_append];rfl

theorem last_right (d : D) : Chain.lastY d.B d.rightAxes=d.Z := by
  rw [GeneralTransfer.Data.Z,GeneralTransfer.Data.finite,Chain.lastY_append];rfl

private theorem strip (d : D) (P : Rows) (b : ℝ × ℝ) {s : ℝ} (nz : s≠0)
    (eq : P*adjCore b s=s • constantRows (spins d) d.h) :
    P*(d.H.inv*(s⁻¹ • d.H.adj b s))=fixedRows d := by
  rw [Matrix.mul_smul,Matrix.mul_smul,Frame.adj,←Matrix.mul_assoc d.H.inv,
    ←Matrix.mul_assoc d.H.inv,show d.H.inv*d.H.basis=1 from (horizon_valid d.charges).2,Matrix.one_mul,
    ←Matrix.mul_assoc,eq,Matrix.smul_mul,smul_smul,inv_mul_cancel₀ nz,one_smul];rfl

def exteriorCore (d : D) (y : ℝ) : M :=
  d.L.block d.L.upper y*central*(d.right.block d.right.lower (y-d.Z))ᵀ

def exteriorConstant (d : D) : M := !![1,0,-d.L.upper.1;
  d.right.lower.1,-d.Z,-d.L.upper.2+d.right.lower.2;0,0,0]

theorem exterior_affine (d : D) (y : ℝ) : exteriorCore d y=exteriorConstant d+y • spatialLead := by
  ext i j;fin_cases i <;> fin_cases j <;>
    simp [exteriorCore,exteriorConstant,spatialLead,GeneralTransfer.Data.L,GeneralTransfer.Data.right,
      leftRod,Frame.block,central,infinityForm,core,Matrix.vecMul_apply_eq_sum,Fin.sum_univ_three] <;> ring

theorem collected_angular (d : D) (h : Signed d) {y : ℝ} (a : y≠d.A) (b : y≠d.B) :
    projected (native d y) (spins d) (parameter d y) =
    fixedRows d*collectedB 0 d.leftAxes y*exteriorCore d y*(collectedF d.B d.rightAxes y)ᵀ*(fixedRows d)ᵀ := by
  have left := strip d (shifted (spins d) (parameter d y)) (0,0) (sub_ne_zero.mpr a)
    (lower_shift _ h.horizon.ne' _ _)
  have right := strip d (shifted (spins d) (parameter d y)) (d.j1,d.j2) (sub_ne_zero.mpr b)
    (upper_shift (spins d) h.horizon.ne' _ _)
  have U := backward_collected 0 d.L d.leftAxes d.H y
  have V := forward_collected d.B d.H d.rightAxes d.right y
  rw [←before_junctions,sub_zero] at U
  change backward (beforeH d) y=((y-d.A)⁻¹ • d.H.adj (0,0) (y-d.A))*_*_ at U
  rw [last_right] at V
  change forward d.afterH y=((y-d.B)⁻¹ • d.H.adj (d.j1,d.j2) (y-d.B))*_*_ at V
  let P := shifted (spins d) (parameter d y)
  have left' : P*(d.H.inv*backward (beforeH d) y) = fixedRows d*collectedB 0 d.leftAxes y*d.L.block d.L.upper y := by
    rw [U];simpa only [← Matrix.mul_assoc,P] using congrArg
      (fun T : Rows => T*collectedB 0 d.leftAxes y*d.L.block d.L.upper y) left
  have right' : P*(d.H.inv*forward d.afterH y) = fixedRows d*collectedF d.B d.rightAxes y*d.right.block d.right.lower (y-d.Z) := by
    rw [V];simpa only [← Matrix.mul_assoc,P] using congrArg
      (fun T : Rows => T*collectedF d.B d.rightAxes y*d.right.block d.right.lower (y-d.Z)) right
  change P*((d.H.inv*backward (beforeH d) y)*central*(d.H.inv*forward d.afterH y)ᵀ)*Pᵀ=_
  calc
    _ = (P*(d.H.inv*backward (beforeH d) y))*central*(P*(d.H.inv*forward d.afterH y))ᵀ := by
      simp [Matrix.transpose_mul,Matrix.mul_assoc]
    _ = _ := by rw [left',right'];simp [exteriorCore,Matrix.transpose_mul,Matrix.mul_assoc]

theorem leading_limit (d : D) (h : Signed d) :
    Tendsto (fun y : ℝ => y⁻¹ • angularValue d h y) atTop (𝓝 (projectedLead d)) := by
  have cl := (collected_limits 0 d.leftAxes (fun a ha =>
    ⟨(h.axes a (List.mem_append_left _ ha)).frame.valid,(h.axes a (List.mem_append_left _ ha)).gauge⟩)).2
  have cr := (collected_limits d.B d.rightAxes (fun a ha =>
    ⟨(h.axes a (List.mem_append_right _ ha)).frame.valid,(h.axes a (List.mem_append_right _ ha)).gauge⟩)).1
  have core : Tendsto (fun y : ℝ => y⁻¹ • exteriorCore d y) atTop (𝓝 spatialLead) := by
    have c := (tendsto_inv_atTop_zero (𝕜:=ℝ)).smul (tendsto_const_nhds (x:=exteriorConstant d))
    simp only [zero_smul] at c
    have lim := c.add (tendsto_const_nhds (x:=spatialLead))
    simp only [zero_add] at lim
    apply lim.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with y hy
    simp [exterior_affine,smul_add,smul_smul,hy.ne']
  have lim := tendsto_matrix_product (tendsto_matrix_product (tendsto_matrix_product
    (tendsto_matrix_product (tendsto_const_nhds (x:=fixedRows d)) cl) core) (tendsto_transpose cr))
    (tendsto_const_nhds (x:=(fixedRows d)ᵀ))
  simp only [Matrix.mul_one,Matrix.transpose_one] at lim
  apply lim.congr'
  filter_upwards [eventually_outside d.nodes,eventually_gt_atTop d.A,eventually_gt_atTop d.B] with y hy ha hb
  rw [normalized_angular d h hy,collected_angular d h ha.ne' hb.ne']
  simp only [Matrix.smul_mul,Matrix.mul_smul]

theorem affine_top_of_limit (s : Finset ℝ) (f : Poly) (a : ℝ)
    (lim : Tendsto (fun y : ℝ => y⁻¹ * fraction s f y) atTop (𝓝 a)) : Top f (s.card+1) a := by
  let v := X*nodeProduct s
  have degree : v.natDegree=s.card+1 := by simp [v,nodeProduct,natDegree_mul X_ne_zero Lagrange.nodal_ne_zero,Nat.add_comm]
  have nz : v ≠ 0 := mul_ne_zero X_ne_zero Lagrange.nodal_ne_zero
  let g := f-C a*v
  have small : Tendsto (fun y => g.eval y/v.eval y) atTop (𝓝 0) := by
    have e := lim.sub (tendsto_const_nhds (x:=a));rw [sub_self] at e
    apply e.congr'
    filter_upwards [eventually_outside s,eventually_gt_atTop (0:ℝ)] with y hy hp
    dsimp only [g,v,fraction]
    simp only [eval_sub,eval_mul,eval_X,eval_C]
    field_simp [nodal_nonzero s hy,hp.ne']
  have deg := (div_tendsto_atTop_zero_iff_degree_lt _ _ nz).mp small
  have coef : ∀ k, s.card+1≤k → g.coeff k=0 := by
    rw [degree_eq_natDegree nz,degree] at deg
    exact (degree_lt_iff_coeff_zero _ _).mp deg
  have tv : Top (C a*v) (s.card+1) a := by simpa [v] using ((nodal_top s).shift 0).scale a
  have eq : f=g+C a*v := by simp [g]
  refine ⟨fun k hk => ?_,?_⟩
  · rw [eq,coeff_add,coef k hk.le,tv.higher k hk,add_zero]
  · rw [eq,coeff_add,coef _ (le_refl _),tv.coeff,zero_add]

theorem reduced_top (d : D) (h : Signed d) (i j : Fin 2) :
    Top (reduced d h i j) ((exterior d).card+1) (projectedLead d i j) := by
  apply affine_top_of_limit
  have e := ((continuous_apply j).comp (continuous_apply i)).continuousAt.tendsto.comp (leading_limit d h)
  change Tendsto (fun y : ℝ => (y⁻¹ • angularValue d h y) i j) atTop (𝓝 (projectedLead d i j)) at e
  simpa [angularValue,evaluate,fraction,div_eq_mul_inv,mul_comm] using e

#print axioms collected_angular
#print axioms leading_limit
#print axioms reduced_top
end
end VacuumBlackHoles.GeneralHorizonNative
