import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Tactic

/-! The filled physical cover for a fixed nonreal BZ parameter is an open strip.
This calculation takes place before the singular rod boundary is added. -/
namespace VacuumBlackHoles.BZSpectralCover

noncomputable section
open Set Complex

/-- An ordered pair of roots above a physical interior point. Their product is
negative real and their sum has imaginary part twice that of the parameter. -/
def fiber (v : ℝ) : Set (ℂ × ℂ) :=
  {p | p.1.im + p.2.im = 2*v ∧ (p.1*p.2).im = 0 ∧ (p.1*p.2).re < 0}

def strip : Set (ℝ × ℝ) := Set.univ ×ˢ Set.Ioo 0 1

def roots (v L h : ℝ) : ℂ × ℂ :=
  (⟨h*L, h*(2*v)⟩, ⟨-(1-h)*L, (1-h)*(2*v)⟩)

def coordinates (v : ℝ) (p : ℂ × ℂ) : ℝ × ℝ := (p.1.re-p.2.re, p.1.im/(2*v))

theorem roots_product (v L h : ℝ) :
    (roots v L h).1 * (roots v L h).2 = ⟨-(h*(1-h)*(L^2+4*v^2)),0⟩ := by
  apply Complex.ext <;> simp [roots,Complex.mul_re,Complex.mul_im] <;> ring

theorem roots_sum (v L h : ℝ) :
    (roots v L h).1 + (roots v L h).2 = ⟨(2*h-1)*L,2*v⟩ := by
  apply Complex.ext <;> simp [roots] <;> ring

theorem coordinates_roots (v L h : ℝ) (hv : v ≠ 0) :
    coordinates v (roots v L h) = (L,h) := by
  ext <;> simp [coordinates,roots,hv]
  ring

private theorem roots_coordinates {v : ℝ} (hv : v ≠ 0) {p : ℂ × ℂ}
    (hs : p.1.im + p.2.im = 2*v) (hp : (p.1*p.2).im = 0) :
    roots v (coordinates v p).1 (coordinates v p).2 = p := by
  rcases p with ⟨⟨a,b⟩,⟨c,d⟩⟩
  change b+d=2*v at hs
  change a*d+b*c=0 at hp
  have h1 : b*(a-c)=2*v*a := by rw [← hs]; nlinarith only [hp]
  have h2 : -(2*v-b)*(a-c)=2*v*c := by rw [← hs]; nlinarith only [hp]
  apply Prod.ext <;> apply Complex.ext <;>
    simp only [roots,coordinates] <;> field_simp [hv] <;> nlinarith only [h1,h2,hs]

private theorem roots_mem {v : ℝ} (hv : v ≠ 0) {q : ℝ × ℝ} (hq : q ∈ strip) :
    roots v q.1 q.2 ∈ fiber v := by
  obtain ⟨_,h0,h1⟩ := hq
  refine ⟨by simp [roots]; ring, ?_, ?_⟩
  · rw [roots_product]
  · rw [roots_product]
    change -(q.2*(1-q.2)*(q.1^2+4*v^2)) < 0
    have : 0 < v^2 := sq_pos_of_ne_zero hv
    exact neg_neg_of_pos (mul_pos (mul_pos h0 (sub_pos.mpr h1)) (by positivity))

private theorem coordinates_mem {v : ℝ} (hv : v ≠ 0) {p : ℂ × ℂ} (hp : p ∈ fiber v) :
    coordinates v p ∈ strip := by
  have rep := roots_coordinates hv hp.1 hp.2.1
  let h := (coordinates v p).2
  let L := (coordinates v p).1
  have pos : 0 < h*(1-h)*(L^2+4*v^2) := by
    have neg := hp.2.2
    rw [← rep] at neg
    rw [roots_product] at neg
    simpa [h,L] using neg
  have sq : 0 < L^2+4*v^2 := by
    have : 0 < v^2 := sq_pos_of_ne_zero hv
    positivity
  have fac : 0 < h*(1-h) := (mul_pos_iff_of_pos_right sq).mp pos
  refine ⟨Set.mem_univ _,?_,?_⟩
  · change 0 < h
    nlinarith only [fac,sq_nonneg h]
  · change h < 1
    nlinarith only [fac,sq_nonneg (1-h)]

/-- The intrinsic conditions on the two roots are exactly the quadratic
relations at a physical interior point with real ordinate and positive ρ². -/
theorem physical_fiber (u v : ℝ) (p : ℂ × ℂ) : p ∈ fiber v ↔
    ∃ t z : ℝ, 0 < t ∧ p.1 + p.2 = ⟨2*(u-z),2*v⟩ ∧ p.1*p.2 = ⟨-t,0⟩ := by
  constructor
  · intro hp
    refine ⟨-(p.1*p.2).re, u-(p.1.re+p.2.re)/2, neg_pos.mpr hp.2.2, ?_, ?_⟩
    · apply Complex.ext
      · simp
        ring
      · exact hp.1
    · apply Complex.ext
      · simp
      · exact hp.2.1
  · rintro ⟨t,z,ht,hs,hp⟩
    exact ⟨congrArg Complex.im hs,congrArg Complex.im hp,by rw [hp]; exact neg_neg_of_pos ht⟩

/-- Global parametrization through the physical ramification point, for
either sign of the imaginary part of the spectral parameter. -/
def stripHomeomorph (v : ℝ) (hv : v ≠ 0) : strip ≃ₜ fiber v where
  toFun q := ⟨roots v q.1.1 q.1.2, roots_mem hv q.2⟩
  invFun p := ⟨coordinates v p.1, coordinates_mem hv p.2⟩
  left_inv q := Subtype.ext (coordinates_roots _ _ _ hv)
  right_inv p := Subtype.ext (roots_coordinates hv p.2.1 p.2.2.1)
  continuous_toFun := by
    apply Continuous.subtype_mk
    unfold roots
    have cont {f g : strip → ℝ} (hf : Continuous f) (hg : Continuous g) :
        Continuous (fun t => (⟨f t,g t⟩ : ℂ)) := by
      have eq (t : strip) : (⟨f t,g t⟩ : ℂ) = (f t : ℂ) + (g t : ℂ) * Complex.I :=
        (Complex.re_add_im _).symm
      simp_rw [eq]
      fun_prop
    apply Continuous.prodMk <;> apply cont <;> fun_prop
  continuous_invFun := by
    apply Continuous.subtype_mk
    unfold coordinates
    fun_prop

/-- The entire filled cover is contractible, so no loop about the ramification
point needs an extra monodromy hypothesis. -/
theorem fiber_contractible (v : ℝ) (hv : v ≠ 0) : ContractibleSpace (fiber v) := by
  have cv : Convex ℝ strip := convex_univ.prod (convex_Ioo _ _)
  have ne : strip.Nonempty := ⟨(0,1/2),Set.mem_univ _,by norm_num,by norm_num⟩
  exact (stripHomeomorph v hv).contractibleSpace_iff.mp (cv.contractibleSpace ne)

theorem fiber_simplyConnected (v : ℝ) (hv : v ≠ 0) : SimplyConnectedSpace (fiber v) := by
  let := fiber_contractible v hv
  infer_instance

theorem involution (v L h : ℝ) :
    (roots v L h).swap = roots v (-L) (1-h) := by
  apply Prod.ext <;> apply Complex.ext <;> simp [roots]
  ring

theorem equal_roots_iff (v L h : ℝ) (hv : v ≠ 0) :
    (roots v L h).1 = (roots v L h).2 ↔ L=0 ∧ h=1/2 := by
  constructor
  · intro e
    have a := congrArg Complex.re e
    have b := congrArg Complex.im e
    change h*L = -(1-h)*L at a
    change h*(2*v) = (1-h)*(2*v) at b
    have : (h-(1-h))*(2*v)=0 := by nlinarith only [b]
    have hz := (mul_eq_zero.mp this).resolve_right (mul_ne_zero (by norm_num) hv)
    exact ⟨by linarith only [a],by linarith only [hz]⟩
  · rintro ⟨rfl,rfl⟩
    apply Complex.ext <;> simp [roots]
    ring

/-- At the fixed point the physical squared radius is v² and the shifted
physical ordinate is zero. The boundary v=0 changes the topology. -/
theorem ramification_control (v : ℝ) :
    (roots v 0 (1/2)).1 = ⟨0,v⟩ ∧ (roots v 0 (1/2)).2 = ⟨0,v⟩ := by
  constructor <;> apply Complex.ext <;> simp [roots]
  all_goals ring

theorem real_parameter_control :
    roots 0 0 (1/3) = roots 0 0 (2/3) ∧ roots 0 0 (1/2) ∉ fiber 0 := by
  norm_num [roots,fiber]

#print axioms stripHomeomorph
#print axioms fiber_simplyConnected
#print axioms equal_roots_iff
end
end VacuumBlackHoles.BZSpectralCover
