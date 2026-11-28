import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Signed angular and inverse-matrix poles on the open horizon of a finite
single-horizon rod list. The endpoint vectors are expressed in the same
asymptotic angular basis. All weights and lengths use doubled residues. -/
namespace VacuumBlackHoles.General
noncomputable section

abbrev Vec := Fin 2 → ℝ
abbrev Form := Matrix (Fin 2) (Fin 2) ℝ

def outer (v : Vec) : Form := Matrix.vecMulVec v v
def perp (v : Vec) : Vec := ![-v 1, v 0]
def wedge (v w : Vec) : ℝ := v 0 * w 1 - v 1 * w 0
def quad (F : Form) (v : Vec) : ℝ :=
  v 0 * (F 0 0 * v 0 + F 0 1 * v 1) + v 1 * (F 1 0 * v 0 + F 1 1 * v 1)

@[simp] theorem quad_zero (v : Vec) : quad 0 v = 0 := by simp [quad]
@[simp] theorem quad_add (F G : Form) (v : Vec) :
    quad (F + G) v = quad F v + quad G v := by simp [quad]; ring
@[simp] theorem quad_smul (a : ℝ) (F : Form) (v : Vec) :
    quad (a • F) v = a * quad F v := by simp [quad]; ring

theorem quad_outer (v w : Vec) : quad (outer v) w = (v 0*w 0 + v 1*w 1)^2 := by
  simp [quad,outer,Matrix.vecMulVec]; ring

@[simp] theorem quad_perp (v w : Vec) : quad (outer (perp v)) w = (wedge v w)^2 := by
  rw [quad_outer]; simp [perp,wedge]; ring

theorem det_add_outer (F : Form) (a : ℝ) (v : Vec) :
    (F + a • outer v).det = F.det + a * quad F (perp v) := by
  simp [Matrix.det_fin_two,quad,outer,perp,Matrix.vecMulVec]; ring

theorem det_add_perp (F : Form) (a : ℝ) (v : Vec) :
    (F + a • outer (perp v)).det = F.det + a * quad F v := by
  rw [det_add_outer]
  congr 2
  simp [quad,perp]
  ring

/-- Adding finitely many positive rank-one matrices can only increase the
determinant of a quadratic form that was initially nonnegative. -/
theorem sum_outer_monotone {ι : Type*} (s : Finset ι) (c : ι → ℝ) (u : ι → Vec)
    (hc : ∀ i ∈ s, 0 ≤ c i) (F : Form) (hF : ∀ v, 0 ≤ quad F v) :
    F.det ≤ (F + ∑ i ∈ s, c i • outer (u i)).det ∧
    ∀ v, quad F v ≤ quad (F + ∑ i ∈ s, c i • outer (u i)) v := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have ⟨d,q⟩ := ih (fun j hj => hc j (Finset.mem_insert_of_mem hj))
    have ci := hc i (Finset.mem_insert_self i s)
    rw [Finset.sum_insert hi,add_comm (c i • outer (u i)),← add_assoc]
    constructor
    · rw [det_add_outer]
      exact d.trans (le_add_of_nonneg_right (mul_nonneg ci ((hF _).trans (q _))))
    · intro v
      simp only [quad_add,quad_smul,quad_outer]
      specialize q v
      rw [quad_add] at q
      linarith [mul_nonneg ci (sq_nonneg ((u i) 0*v 0+(u i) 1*v 1))]

structure HorizonExpansion where
  A : ℝ
  B : ℝ
  ordered : A < B
  poles : Finset ℝ
  outside : ∀ x ∈ poles, x < A ∨ B < x
  constant : Form
  linear : Form
  column : ℝ → Vec
  weight : ℝ → ℝ
  dual : ℝ → ℝ
  positiveLeft : ∀ x ∈ poles, x < A → 0 ≤ weight x ∧ dual x ≤ 0
  positiveRight : ∀ x ∈ poles, B < x → weight x ≤ 0 ∧ 0 ≤ dual x

namespace HorizonExpansion
def angular (E : HorizonExpansion) (y : ℝ) : Form :=
  E.constant + y • E.linear + ∑ x ∈ E.poles, (E.weight x/(y-x)) • outer (E.column x)

def parameter (E : HorizonExpansion) (y : ℝ) := (y-E.A)/(E.B-E.A)

def remainder (E : HorizonExpansion) (y x : ℝ) :=
  E.weight x*(y-E.A)*(E.B-y)/((E.A-x)*(y-x)*(E.B-x))

theorem remainder_nonneg (E : HorizonExpansion) {y : ℝ} (hA : E.A < y) (hB : y < E.B)
    (x : ℝ) (hx : x ∈ E.poles) : 0 ≤ E.remainder y x := by
  unfold remainder
  rcases E.outside x hx with h|h
  · have := (E.positiveLeft x hx h).1
    have := lt_trans h hA
    have := lt_trans h E.ordered
    positivity
  · have hden : (E.A-x)*(y-x)*(E.B-x) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos
        (mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (E.ordered.trans h).le)
          (sub_nonpos.mpr (hB.trans h).le)) (sub_nonpos.mpr h.le)
    exact div_nonneg_of_nonpos
      (mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (E.positiveRight x hx h).1 (sub_nonneg.mpr hA.le))
        (sub_nonneg.mpr hB.le)) hden


theorem parameter_bounds (E : HorizonExpansion) {y : ℝ} (hA : E.A < y) (hB : y < E.B) :
    0 < E.parameter y ∧ E.parameter y < 1 := by
  have h := sub_pos.mpr E.ordered
  exact ⟨div_pos (sub_pos.mpr hA) h, (div_lt_one h).2 (by linarith)⟩

private theorem remainder_eq (E : HorizonExpansion) {y : ℝ} (hA : E.A < y) (hB : y < E.B)
    (x : ℝ) (hx : x ∈ E.poles) :
    E.remainder y x = (1-E.parameter y)*(E.weight x/(E.A-x))+
      E.parameter y*(E.weight x/(E.B-x))-E.weight x/(y-x) := by
  have n := sub_ne_zero.mpr E.ordered.ne'
  have nA : E.A ≠ x := (E.outside x hx).elim (fun e => e.ne') (fun e => (E.ordered.trans e).ne)
  have nB : E.B ≠ x := (E.outside x hx).elim (fun e => (e.trans E.ordered).ne') (fun e => e.ne)
  have ny : y ≠ x := (E.outside x hx).elim (fun e => (e.trans hA).ne') (fun e => (hB.trans e).ne)
  unfold remainder parameter
  field_simp [n, sub_ne_zero.mpr nA, sub_ne_zero.mpr nB, sub_ne_zero.mpr ny]
  ring

theorem chord (E : HorizonExpansion) {y : ℝ} (hA : E.A < y) (hB : y < E.B) :
    -E.angular y = (1-E.parameter y) • (-E.angular E.A) + E.parameter y • (-E.angular E.B) +
      ∑ x ∈ E.poles, E.remainder y x • outer (E.column x) := by
  have lerp : (1-E.parameter y)*E.A+E.parameter y*E.B=y := by
    unfold parameter
    field_simp [sub_ne_zero.mpr E.ordered.ne']
    ring
  ext i j
  have sums := Finset.sum_congr (s₁ := E.poles) rfl (fun x hx =>
    congrArg (fun z : ℝ => z * outer (E.column x) i j) (E.remainder_eq hA hB x hx))
  simp only [sub_mul,add_mul,mul_assoc,Finset.sum_add_distrib,Finset.sum_sub_distrib,
    ← Finset.mul_sum] at sums
  simp only [angular,Matrix.add_apply,Matrix.neg_apply,Matrix.smul_apply,smul_eq_mul,Matrix.sum_apply]
  linear_combination -sums + E.linear i j * lerp

/-- The inverse-matrix residues of the divided determinant are each
nonpositive on the open horizon. -/
theorem det_upper (E : HorizonExpansion) {y : ℝ} (hA : E.A < y) (hB : y < E.B)
    (hexp : (E.angular y).det = (y-E.A)*(E.B-y)*
      (1/(E.B-E.A)^2 + ∑ x ∈ E.poles, E.dual x/(y-x))) :
    (E.angular y).det ≤ E.parameter y*(1-E.parameter y) := by
  have neg : ∑ x ∈ E.poles, E.dual x/(y-x) ≤ 0 := by
    apply Finset.sum_nonpos
    intro x hx
    rcases E.outside x hx with h|h
    · exact div_nonpos_of_nonpos_of_nonneg (E.positiveLeft x hx h).2
        (sub_nonneg.mpr (h.trans hA).le)
    · exact div_nonpos_of_nonneg_of_nonpos (E.positiveRight x hx h).2
        (sub_nonpos.mpr (hB.trans h).le)
  calc
    _ ≤ (y-E.A)*(E.B-y)*(1/(E.B-E.A)^2) := by
      rw [hexp]
      exact mul_le_mul_of_nonneg_left (by linarith only [neg])
        (mul_nonneg (sub_nonneg.mpr hA.le) (sub_nonneg.mpr hB.le))
    _ = _ := by unfold parameter; field_simp [sub_ne_zero.mpr E.ordered.ne']; ring


/-- The two native endpoint scales and the divided inverse-matrix expansion.
The scales are products of strictly positive doubled residue magnitudes. -/
structure Endpoints (E : HorizonExpansion) (v w : Vec) (a b : ℝ) : Prop where
  left_pos : 0 < a
  right_pos : 0 < b
  left : -E.angular E.A = (1/a) • outer (perp v)
  right : -E.angular E.B = (1/b) • outer (perp w)
  determinant : ∀ y, E.A < y → y < E.B → (E.angular y).det = (y-E.A)*(E.B-y)*
      (1/(E.B-E.A)^2 + ∑ x ∈ E.poles, E.dual x/(y-x))

variable {E : HorizonExpansion} {v w : Vec} {a b : ℝ}

theorem Endpoints.scaled_chord (h : E.Endpoints v w a b) {y : ℝ}
    (hA : E.A < y) (hB : y < E.B) :
    -E.angular y = ((1-E.parameter y)/a) • outer (perp v) +
      (E.parameter y/b) • outer (perp w) + ∑ x ∈ E.poles, E.remainder y x • outer (E.column x) := by
  rw [E.chord hA hB, h.left, h.right, smul_smul, smul_smul]
  simp [div_eq_mul_inv]

theorem det_two_perps (v w : Vec) (α β : ℝ) :
    (α • outer (perp v) + β • outer (perp w)).det = α*β*(wedge v w)^2 := by
  rw [det_add_perp, quad_smul, quad_perp]
  have zero : (α • outer (perp v)).det = 0 := by
    simpa [Matrix.det_fin_two] using det_add_outer (0 : Form) α (perp v)
  rw [zero]; ring

private theorem det_neg_form (F : Form) : (-F).det = F.det := by simp [Matrix.det_fin_two]

theorem Endpoints.det_lower (h : E.Endpoints v w a b) {y : ℝ} (hA : E.A < y) (hB : y < E.B) :
    (1-E.parameter y)/a * (E.parameter y/b) * (wedge v w)^2 ≤ (E.angular y).det := by
  obtain ⟨tp,tl⟩ := E.parameter_bounds hA hB
  have p := h.left_pos
  have q := h.right_pos
  rw [← det_neg_form, h.scaled_chord hA hB, ← det_two_perps]
  apply (sum_outer_monotone _ _ _ (E.remainder_nonneg hA hB) _ ?_).1
  intro z
  simp only [quad_add,quad_smul,quad_perp]
  positivity

/-- The squared index is at most the product of the two endpoint scales. -/
theorem Endpoints.index_sq_le (h : E.Endpoints v w a b) : (wedge v w)^2 ≤ a*b := by
  let y := (E.A+E.B)/2
  have hA : E.A < y := by dsimp [y]; linarith [E.ordered]
  have hB : y < E.B := by dsimp [y]; linarith [E.ordered]
  have t : E.parameter y=1/2 := by
    dsimp [parameter,y]
    field_simp [sub_ne_zero.mpr E.ordered.ne']; ring
  have le := (h.det_lower hA hB).trans (E.det_upper hA hB (h.determinant y hA hB))
  rw [t] at le
  have pp := h.left_pos
  have qq := h.right_pos
  field_simp at le
  linarith


private theorem scaled_perp_det (b : ℝ) (w : Vec) : (b • outer (perp w)).det=0 := by
  simpa [Matrix.det_fin_two] using det_add_outer (0 : Form) b (perp w)

/-- Each positive endpoint square controls the norm of its own axial
generator through the complementary principal determinant. -/
private theorem scale_norm_le_det {ι : Type*} (s : Finset ι) (c : ι → ℝ) (u : ι → Vec)
    (hc : ∀ i ∈ s, 0 ≤ c i) (v w : Vec) (α β : ℝ) (hβ : 0 ≤ β) (G : Form)
    (hg : G = α • outer (perp v) + β • outer (perp w) + ∑ i ∈ s, c i • outer (u i)) :
    α * quad G v ≤ G.det := by
  let F := β • outer (perp w) + ∑ i ∈ s, c i • outer (u i)
  have d := (sum_outer_monotone s c u hc (β • outer (perp w)) (fun z => by
    rw [quad_smul,quad_perp]; positivity)).1
  rw [scaled_perp_det] at d
  have eq : G = F + α • outer (perp v) := by rw [hg]; dsimp [F]; abel
  rw [eq,det_add_perp,quad_add,quad_smul,quad_perp]
  have self : wedge v v=0 := by unfold wedge; ring
  simp only [self,zero_pow (by decide : 2 ≠ 0),mul_zero,add_zero]
  exact le_add_of_nonneg_left d

/-- A single positive determinant-one form bounds both primitive horizon
directions at the point whose parameter is b/(a+b). -/
theorem Endpoints.common_form (h : E.Endpoints v w a b) (ind : wedge v w ≠ 0) :
    ∃ N : Form, N.IsSymm ∧ N.det=1 ∧ (∀ z : Vec, z ≠ 0 → 0 < quad N z) ∧
      quad N v ≤ Real.sqrt (a*b) ∧ quad N w ≤ Real.sqrt (a*b) := by
  let t := b/(a+b)
  let y := E.A+(E.B-E.A)*t
  have ha := h.left_pos
  have hb := h.right_pos
  have sum : 0<a+b := add_pos ha hb
  have ht : 0<t := div_pos hb sum
  have ht' : t<1 := (div_lt_one sum).2 (by linarith)
  have hyA : E.A<y := by dsimp [y]; linarith only [mul_pos (sub_pos.mpr E.ordered) ht]
  have hyB : y<E.B := by dsimp [y]; nlinarith only [mul_pos (sub_pos.mpr E.ordered) (sub_pos.mpr ht')]
  have ty : E.parameter y=t := by
    unfold parameter y
    field_simp [sub_ne_zero.mpr E.ordered.ne']
    ring
  have α : (1-t)/a=1/(a+b) := by dsimp [t]; field_simp; ring
  have β : t/b=1/(a+b) := by dsimp [t]; field_simp
  let G := -E.angular y
  have eq := h.scaled_chord hyA hyB
  rw [ty,α,β] at eq
  change G=_ at eq
  have coeff := E.remainder_nonneg hyA hyB
  have cpos : 0<1/(a+b) := one_div_pos.mpr sum
  have bounds := sum_outer_monotone E.poles (E.remainder y) E.column coeff
    ((1/(a+b)) • outer (perp v)+(1/(a+b)) • outer (perp w)) (fun z => by
      simp only [quad_add,quad_smul,quad_perp]; positivity)
  rw [← eq,det_two_perps] at bounds
  have dp : 0<G.det := lt_of_lt_of_le
    (mul_pos (mul_pos cpos cpos) (sq_pos_of_ne_zero ind)) bounds.1
  have norm_v := scale_norm_le_det E.poles (E.remainder y) E.column coeff v w _ _ cpos.le G eq
  have norm_w := scale_norm_le_det E.poles (E.remainder y) E.column coeff w v _ _ cpos.le G (by
    rw [add_comm ((1/(a+b)) • outer (perp w)) ((1/(a+b)) • outer (perp v))]; exact eq)
  let N := (1/Real.sqrt G.det) • G
  have sqrtpos := Real.sqrt_pos.mpr dp
  have sq := Real.sq_sqrt dp.le
  have dG : G.det=(E.angular y).det := det_neg_form _
  have upper := E.det_upper hyA hyB (h.determinant y hyA hyB)
  rw [← dG,ty] at upper
  have ud : (a+b)^2 * G.det ≤ a*b := by
    calc _ ≤ (a+b)^2*(t*(1-t)) := mul_le_mul_of_nonneg_left upper (sq_nonneg _)
         _ = _ := by dsimp [t]; field_simp; ring
  have size : (a+b)*Real.sqrt G.det ≤ Real.sqrt (a*b) := by
    apply (Real.le_sqrt (by positivity) (mul_nonneg ha.le hb.le)).2
    calc ((a+b)*Real.sqrt G.det)^2 = (a+b)^2*G.det := by rw [mul_pow,sq]
         _ ≤ _ := ud
  have norm (z : Vec) (hz : 1/(a+b)*quad G z ≤ G.det) : quad N z ≤ Real.sqrt (a*b) := by
    change quad ((1 / Real.sqrt G.det) • G) z ≤ _
    rw [quad_smul,one_div_mul_eq_div]
    apply le_trans _ size
    apply (div_le_iff₀ sqrtpos).2
    rw [mul_assoc,Real.mul_self_sqrt dp.le]
    field_simp at hz
    exact hz
  refine ⟨N, ?_, ?_, ?_, norm v norm_v, norm w norm_w⟩
  · have trans : ∀ z : Vec, (outer z).IsSymm := by
      intro z; ext i j; simp [outer, Matrix.vecMulVec, mul_comm]
    have gs : G.IsSymm := by
      rw [eq]
      exact (((trans _).smul _).add ((trans _).smul _)).add
        (by ext i j; simp [Matrix.sum_apply, outer, Matrix.transpose_apply, Matrix.vecMulVec,mul_comm])
    exact gs.smul _
  · dsimp [N]
    rw [Matrix.det_smul]; simp [sq,dp.ne']
  · intro z nz
    have nzpair : wedge v z ≠ 0 ∨ wedge w z ≠ 0 := by
      by_contra! flat
      have d0 : wedge v w * z 0=0 := by
        unfold wedge at flat ⊢
        linear_combination (w 0)*flat.1 - (v 0)*flat.2
      have d1 : wedge v w * z 1=0 := by
        unfold wedge at flat ⊢
        linear_combination (w 1)*flat.1 - (v 1)*flat.2
      apply nz
      funext i; fin_cases i
      · exact (mul_eq_zero.mp d0).resolve_left ind
      · exact (mul_eq_zero.mp d1).resolve_left ind
    have q := bounds.2 z
    simp only [quad_add,quad_smul,quad_perp] at q
    have gt : 0<quad G z := by
      rcases nzpair with hv|hw
      · exact lt_of_lt_of_le (add_pos_of_pos_of_nonneg (mul_pos cpos (sq_pos_of_ne_zero hv))
          (mul_nonneg cpos.le (sq_nonneg _))) q
      · exact lt_of_lt_of_le (add_pos_of_nonneg_of_pos (mul_nonneg cpos.le (sq_nonneg _))
          (mul_pos cpos (sq_pos_of_ne_zero hw))) q
    exact (quad_smul _ _ _).symm ▸ mul_pos (one_div_pos.mpr sqrtpos) gt

#print axioms Endpoints.common_form

#print axioms chord
#print axioms det_upper
#print axioms Endpoints.index_sq_le

end HorizonExpansion
end
end VacuumBlackHoles.General
