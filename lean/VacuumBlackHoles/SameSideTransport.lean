import VacuumBlackHoles.SameSideEndpoint
import VacuumBlackHoles.FiveRodCornerSymmetry

/-! Inverse, symmetry, and lower-pole transport for a list of original
common-endpoint transfer matrices. -/
namespace VacuumBlackHoles.SameSide
open Matrix Filter
open scoped Topology Matrix

variable {R : Type*} [CommRing R]

def Frame.Valid (a : Frame R) : Prop := a.basis*a.inv=1 ∧ a.inv*a.basis=1
def validCorner (c : Corner R) := c.left.toFrame.Valid ∧ c.right.toFrame.Valid

theorem Axial.valid {a : Frame R} (ha : Axial a) : a.Valid := ⟨ha.basis_inv,ha.inv_basis⟩

theorem Frame.adj_block {a : Frame R} (ha : a.Valid) (b : R × R) (x : R) :
    a.adj b x * a.block b x=x • (1 : Mat R) := by
  have hcore : adjCore b x*core b x=x • (1 : Mat R) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [adjCore,core,Matrix.mul_apply,Fin.sum_univ_three] <;> ring
  simp only [Frame.block,Frame.adj,Matrix.mul_assoc]
  rw [←Matrix.mul_assoc a.inv a.basis,ha.2,Matrix.one_mul,
    ←Matrix.mul_assoc (adjCore b x) (core b x),hcore,Matrix.smul_mul,Matrix.one_mul,
    Matrix.mul_smul,ha.1]

theorem Frame.block_adj {a : Frame R} (ha : a.Valid) (b : R × R) (x : R) :
    a.block b x * a.adj b x=x • (1 : Mat R) := by
  have hcore : core b x*adjCore b x=x • (1 : Mat R) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [adjCore,core,Matrix.mul_apply,Fin.sum_univ_three]
  simp only [Frame.block,Frame.adj,Matrix.mul_assoc]
  rw [←Matrix.mul_assoc a.inv a.basis,ha.2,Matrix.one_mul,
    ←Matrix.mul_assoc (core b x) (adjCore b x),hcore,Matrix.smul_mul,Matrix.one_mul,
    Matrix.mul_smul,ha.1]

theorem corner_cancel (c : Corner R) (hc : validCorner c) (y : R) :
    c.backward y*c.forward y = (y-c.atY)^2 • (1 : Mat R) := by
  simp only [Corner.backward,Corner.forward,Matrix.mul_assoc]
  rw [←Matrix.mul_assoc (c.left.block _ _) (c.left.adj _ _),Frame.block_adj hc.1,
    Matrix.smul_mul,Matrix.one_mul,Matrix.mul_smul,Frame.adj_block hc.2,smul_smul,pow_two]

theorem cancel_prefix (cs : List (Corner R)) (y : R) (h : ∀ k ∈ cs, validCorner k) :
    backwardProduct cs y*forwardProduct cs y=(poleFactors cs y)^2 • (1 : Mat R) := by
  induction cs with
  | nil => simp
  | cons c cs ih =>
    rw [backward_cons,forward_cons,poleFactors_cons,Matrix.mul_assoc,
      ←Matrix.mul_assoc (c.backward y) (c.forward y),corner_cancel c (h c (.head _)) y,
      Matrix.smul_mul,Matrix.one_mul,Matrix.mul_smul,ih (fun k hk => h k (.tail _ hk)),
      smul_smul,mul_pow]

private theorem const_involution : (infinityForm : Mat R)ᵀ=infinityForm ∧
    (infinityForm : Mat R)*infinityForm=1 := by
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp [infinityForm]

private theorem contraction (P B T : Mat ℝ) (d : ℝ) (hd : d≠0) (cancel : B*P=d • (1 : Mat ℝ))
    (sym : ((infinityForm : Mat ℝ)*(P*T)).IsSymm) :
    (B*infinityForm*Tᵀ).IsSymm := by
  let C := infinityForm (R:=ℝ)
  have ⟨ct,cc⟩ := const_involution (R:=ℝ)
  have q := sym.eq
  rw [Matrix.transpose_mul,ct] at q
  have rel : C*(P*T)ᵀ=(P*T)*C := by
    calc
      _ = C*((P*T)ᵀ*C)*C := by simp only [Matrix.mul_assoc,show C*C=1 from cc,Matrix.mul_one]
      _ = C*(C*(P*T))*C := by rw [show (P*T)ᵀ*C=C*(P*T) from q]
      _ = _ := by rw [←Matrix.mul_assoc C C,cc,Matrix.one_mul]
  have bt : Pᵀ*Bᵀ=d • (1 : Mat ℝ) := by
    rw [←Matrix.transpose_mul,cancel,Matrix.transpose_smul,Matrix.transpose_one]
  have lhs : B*(C*(P*T)ᵀ)*Bᵀ=d • (B*C*Tᵀ) := by
    simp only [Matrix.transpose_mul,Matrix.mul_assoc,bt,Matrix.mul_smul,Matrix.mul_one]
  have rhs : B*((P*T)*C)*Bᵀ=d • (T*C*Bᵀ) := by
    rw [←Matrix.mul_assoc B (P*T),←Matrix.mul_assoc B P,cancel,
      Matrix.smul_mul,Matrix.one_mul,Matrix.smul_mul,Matrix.smul_mul]
  have eq := (lhs.symm.trans (congrArg (fun X : Mat ℝ => B*X*Bᵀ) rel)).trans rhs
  change (B*C*Tᵀ)ᵀ=B*C*Tᵀ
  rw [Matrix.transpose_mul,Matrix.transpose_mul,Matrix.transpose_transpose,show Cᵀ=C from ct]
  ext i j
  have e := congrArg (fun M : Mat ℝ => M i j) eq
  simp only [Matrix.smul_apply,smul_eq_mul,mul_right_inj' hd] at e
  simpa only [Matrix.mul_assoc] using e.symm

theorem numerator_sym_away (l r : List (Corner ℝ)) (a : Rod ℝ) (y : ℝ)
    (hl : ∀ k ∈ l, validCorner k) (nz : poleFactors l y≠0)
    (hs : (infinityForm*forwardProduct (l++r) y).IsSymm) :
    (numerator l r a y).IsSymm := by
  rw [forward_append] at hs
  have sy := (contraction _ _ _ _ (pow_ne_zero 2 nz) (cancel_prefix l y hl) hs).eq
  change (numerator l r a y)ᵀ=_
  simp only [numerator,Matrix.transpose_neg,Matrix.transpose_mul,Matrix.transpose_transpose]
  have co := congrArg (fun X : Mat ℝ => a.inv*X*a.invᵀ) sy
  simpa only [Matrix.transpose_mul,Matrix.transpose_transpose,Matrix.mul_assoc,neg_inj] using co

private theorem continuous_frame_ops (a : Frame ℝ) (b : ℝ × ℝ) (z : ℝ) :
    Continuous (fun y => a.block b (y-z)) ∧ Continuous (fun y => a.adj b (y-z)) := by
  have k : Continuous (fun y : ℝ => core b (y-z)) := by
    apply continuous_matrix; intro i j
    fin_cases i <;> fin_cases j <;> simp [core] <;> fun_prop
  have v : Continuous (fun y : ℝ => adjCore b (y-z)) := by
    apply continuous_matrix; intro i j
    fin_cases i <;> fin_cases j <;> simp [adjCore] <;> fun_prop
  exact ⟨(continuous_const.mul k).mul continuous_const,(continuous_const.mul v).mul continuous_const⟩

private theorem continuous_products (l : List (Corner ℝ)) :
    Continuous (forwardProduct l) ∧ Continuous (backwardProduct l) := by
  induction l with
  | nil => exact ⟨continuous_const,continuous_const⟩
  | cons c cs ih =>
    have ⟨lf,lb⟩ := continuous_frame_ops c.left.toFrame c.left.upper c.atY
    have ⟨rf,rb⟩ := continuous_frame_ops c.right.toFrame c.right.lower c.atY
    exact ⟨(lb.mul rf).mul ih.1,by
      change Continuous (fun y => backwardProduct (c::cs) y)
      simp only [backward_cons]
      exact ih.2.mul (rb.mul lf)⟩

theorem continuous_raw_num (l r : List (Corner ℝ)) (a : Rod ℝ) :
    Continuous (numerator l r a) := by
  unfold numerator
  exact ((((continuous_const.mul (continuous_products l).2).mul continuous_const).mul
    (continuous_products r).1.matrix_transpose).mul continuous_const).neg

private theorem poles_eventually_ne (cs : List (Corner ℝ)) (y : ℝ) :
    ∀ᶠ x in 𝓝[≠] y, poleFactors cs x≠0 := by
  induction cs with
  | nil => simp
  | cons c cs ih =>
    have away : ∀ᶠ x in 𝓝[≠] y, x≠c.atY := by
      by_cases h : y=c.atY
      · rw [←h];exact self_mem_nhdsWithin
      · exact eventually_ne_nhdsWithin h
    filter_upwards [away,ih] with x hx hy using mul_ne_zero (sub_ne_zero.mpr hx) hy

/-- Full cleared spectral symmetry gives symmetry on each adapted rod at
every parameter, including a pole belonging to the prefix. -/
theorem numerator_symmetric (l r : List (Corner ℝ)) (a : Rod ℝ) (y : ℝ)
    (hl : ∀ k ∈ l, validCorner k)
    (hs : ∀ z : ℝ, (infinityForm*forwardProduct (l++r) z).IsSymm) :
    (numerator l r a y).IsSymm := by
  have near := (poles_eventually_ne l y).mono (fun x h => numerator_sym_away l r a x hl h (hs x))
  ext i j
  have cont (u v : Fin 3) := (continuous_raw_num l r a).matrix_elem u v
  exact tendsto_nhds_unique ((cont j i).continuousAt.continuousWithinAt.tendsto)
    (((cont i j).continuousAt.continuousWithinAt.tendsto).congr' (near.mono fun _ h =>
      (congrFun (congrFun h.eq i) j).symm))

#print axioms numerator_symmetric
end VacuumBlackHoles.SameSide
