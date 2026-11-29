import VacuumBlackHoles.TangherliniRealModes
import VacuumBlackHoles.RealTransportMatrixForm

/-! The two explicit diagonal sheet frames solve the complete real BZ system for
the physical Tangherlini Gram. The orbit chart uses σ = 2√(uv). -/
namespace VacuumBlackHoles.PublishedExamples.Tangherlini.RealBulk
noncomputable section
open RealRoots Matrix SameSide GeneralTransfer RealBZConservation RealRodPairing Filter
open PublishedGeometry PublishedGeometry.RealTransport
open scoped Matrix Topology Matrix.Norms.Operator

def diagonal (a b c : ℝ) : M := Matrix.diagonal ![a,b,c]

theorem diagonal_mul (a b c x y z : ℝ) :
    diagonal a b c * diagonal x y z = diagonal (a*x) (b*y) (c*z) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [diagonal]

theorem diagonal_smul (t a b c : ℝ) :
    t • diagonal a b c = diagonal (t*a) (t*b) (t*c) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [diagonal]

theorem diagonal_add (a b c x y z : ℝ) :
    diagonal a b c + diagonal x y z = diagonal (a+x) (b+y) (c+z) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [diagonal]

theorem diagonal_inv {a b c : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    (diagonal a b c)⁻¹ = diagonal a⁻¹ b⁻¹ c⁻¹ := by
  apply Matrix.inv_eq_right_inv
  rw [diagonal_mul]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [diagonal,ha,hb,hc]

theorem diagonal_deriv {a b c : ℝ → ℝ} {s a' b' c' : ℝ}
    (ha : HasDerivAt a a' s) (hb : HasDerivAt b b' s) (hc : HasDerivAt c c' s) :
    HasDerivAt (fun t => diagonal (a t) (b t) (c t)) (diagonal a' b' c') s := by
  apply hasDerivAt_pi.mpr
  intro i
  apply hasDerivAt_pi.mpr
  intro j
  fin_cases i <;> fin_cases j <;> first | exact ha | exact hb | exact hc | exact hasDerivAt_const _ _

def assemble (a b c : Mode) (field : Mode → ScalarField) : Field := fun u v =>
  diagonal (field a u v) (field b u v) (field c u v)

def timeCurrent (a : Mode) : ScalarField := fun u v => a.time u v*a.metric u v
def spaceCurrent (a : Mode) : ScalarField := fun u v => a.space u v*a.metric u v

theorem assemble_equations {a b c : Mode} {u v : ℝ} (ha : a.RegularAt u v) (hb : b.RegularAt u v)
    (hc : c.RegularAt u v) : EquationsAt (assemble a b c Mode.metric)
    (assemble a b c Mode.plus) (assemble a b c Mode.minus)
    (assemble a b c timeCurrent) (assemble a b c spaceCurrent) u v := by
  have h := diagonal_inv ha.metric_ne hb.metric_ne hc.metric_ne
  refine ⟨?_,Matrix.diagonal_transpose _,Matrix.diagonal_transpose _,Matrix.diagonal_transpose _,?_,?_,?_,?_,?_,?_⟩
  · simp [assemble,diagonal,Matrix.det_diagonal,Fin.prod_univ_three,ha.metric_ne,hb.metric_ne,hc.metric_ne]
  · apply (diagonal_deriv ha.metric_u hb.metric_u hc.metric_u).congr_deriv
    simp only [assemble,timeCurrent,spaceCurrent,diagonal_add,diagonal_smul]
    congr 1 <;> ring
  · apply (diagonal_deriv ha.metric_v hb.metric_v hc.metric_v).congr_deriv
    simp only [assemble,timeCurrent,spaceCurrent,diagonal_add,diagonal_smul]
    congr 1 <;> ring
  · apply (diagonal_deriv ha.plus_u hb.plus_u hc.plus_u).congr_deriv
    simp [assemble,timeCurrent,velocity,h,diagonal_mul,diagonal_smul,ha.metric_ne,hb.metric_ne,hc.metric_ne]
  · apply (diagonal_deriv ha.minus_u hb.minus_u hc.minus_u).congr_deriv
    simp [assemble,spaceCurrent,velocity,h,diagonal_mul,diagonal_smul,
      ha.metric_ne,hb.metric_ne,hc.metric_ne]
    congr 1 <;> ring
  · apply (diagonal_deriv ha.plus_v hb.plus_v hc.plus_v).congr_deriv
    simp [assemble,spaceCurrent,velocity,h,diagonal_mul,diagonal_smul,
      ha.metric_ne,hb.metric_ne,hc.metric_ne]
    congr 1 <;> ring
  · apply (diagonal_deriv ha.minus_v hb.minus_v hc.minus_v).congr_deriv
    simp [assemble,timeCurrent,velocity,h,diagonal_mul,diagonal_smul,ha.metric_ne,hb.metric_ne,hc.metric_ne]

abbrev physical (y : ℝ) := assemble (stationary y) (angularOne y) (angularTwo y)
def g (y : ℝ) := physical y Mode.metric
def U (y : ℝ) := physical y Mode.plus
def V (y : ℝ) := physical y Mode.minus
def T (y : ℝ) := physical y timeCurrent
def Z (y : ℝ) := physical y spaceCurrent

theorem equations (y : ℝ) : QuadrantEquations (g y) (U y) (V y) (T y) (Z y) := by
  intro u v hu hv
  have ⟨a,b,c⟩ := physical_modes y hu hv
  exact assemble_equations a b c

theorem metric_entries (y : ℝ) {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    g y u v = diagonal (-n (y-1) u v/n y u v) (p (y-1) u v) (n y u v) := by
  dsimp [g,physical,assemble,stationary,angularOne,angularTwo,endpoint,area,Mode.signs,Mode.quot]
  rw [← roots_product (y-1) hu.le hv.le]
  simp [(roots_pos (y-1) hu hv).1.ne',neg_div]

theorem plus_entries (y u v : ℝ) : U y u v =
    diagonal (-f (y-1) u v/f y u v) (-u/f (y-1) u v) (f y u v) := by
  simp [U,physical,assemble,stationary,angularOne,angularTwo,endpoint,area,Mode.signs,Mode.quot,neg_div]

theorem minus_entries (y : ℝ) {u v : ℝ} (hv : v ≠ 0) : V y u v =
    diagonal (-q y u v/q (y-1) u v) (-q (y-1) u v) (-v/q y u v) := by
  simp [V,physical,assemble,stationary,angularOne,angularTwo,endpoint,area,Mode.signs,Mode.quot,
    div_div_div_comm,hv,neg_div]

theorem gram_eq (y : ℝ) {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    gram (characteristicPoint doubledRadius y u v) = g y u v := by
  rw [metric_entries y hu hv,← stationary_entry y hu hv]
  have rad (d : ℝ) : (2*Real.sqrt (u*v))^2+(axial d u v)^2 = (axial d u v)^2+4*u*v := by
    rw [mul_pow,Real.sq_sqrt (mul_nonneg hu.le hv.le)]
    ring
  have shift : y+v-u-1 = axial (y-1) u v := by unfold axial; ring
  have X : (Real.sqrt ((2*Real.sqrt (u*v))^2+(y+v-u-1)^2)+1-(y+v-u))/2=p (y-1) u v := by
    rw [shift,rad]
    unfold p radius axial
    ring
  have Y : (Real.sqrt ((2*Real.sqrt (u*v))^2+(y+v-u)^2)+(y+v-u))/2=n y u v := by
    change (Real.sqrt ((2*Real.sqrt (u*v))^2+(axial y u v)^2)+axial y u v)/2=_
    rw [rad]
    rfl
  change !![_,0,0;0,_,0;0,0,_] = _
  rw [(radial_conventions y u v).2,show (characteristicPoint doubledRadius y u v).2 = y+v-u from rfl,X,Y]
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- Algebraic calibration from independently differentiated negative-sheet roots. -/
theorem pairing_value (y : ℝ) {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    pairing (g y u v) (U y u v) (V y u v) = infinityForm := by
  have a := roots_pos y hu hv
  have b := roots_pos (y-1) hu hv
  have c := factors_pos y hu hv
  have d := factors_pos (y-1) hu hv
  have first : -n (y-1) u v / n y u v ≠ 0 := div_ne_zero (neg_ne_zero.mpr b.1.ne') a.1.ne'
  have C : (infinityForm : M) = diagonal (-1) 1 (-1) := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  rw [pairing,metric_entries y hu hv,plus_entries,minus_entries y hv.ne',
    diagonal_inv first b.2.ne' a.1.ne',show ∀ x y z, (diagonal x y z)ᵀ=diagonal x y z from
      fun _ _ _ => Matrix.diagonal_transpose _,diagonal_mul,diagonal_mul,C]
  have A := cross_sheet y hu.le hv.le
  have B := cross_sheet (y-1) hu.le hv.le
  congr 1
  · field_simp [a.1.ne',b.1.ne',c.1.ne',d.2.ne']
    linear_combination (f y u v)*B - (f (y-1) u v)*A
  · field_simp [b.2.ne',d.1.ne']
    unfold q f
    nlinarith [roots_product (y-1) hu.le hv.le]
  · field_simp [a.1.ne',c.2.ne']
    linarith

/-- The left nonzero-root edge where 2ẑ = y-u < 0. -/
theorem left_edge (y : ℝ) {u : ℝ} (hu : 0 < u) (edge : y-u < 0) :
    U y u 0 = diagonal (-1) (-1) u := by
  have vanish (d : ℝ) (h : d-u ≤ 0) : f d u 0 = u := by
    simp [f,n,radius,axial,Real.sqrt_sq_eq_abs,abs_of_nonpos h]
  rw [plus_entries,vanish y edge.le,vanish (y-1) (by linarith)]
  simp [hu.ne']

/-- The other nonzero-root edge where 2ẑ = y+v > 1. -/
theorem right_edge (y : ℝ) {v : ℝ} (hv : 0 < v) (edge : 1 < y+v) :
    V y 0 v = diagonal (-1) (-v) (-1) := by
  have vanish (d : ℝ) (h : 0 ≤ d+v) : q d 0 v = v := by
    simp [q,p,radius,axial,Real.sqrt_sq_eq_abs,abs_of_nonneg h]
  rw [minus_entries y hv.ne',vanish y (by linarith),vanish (y-1) (by linarith)]
  simp [hv.ne']

#print axioms equations
#print axioms gram_eq
#print axioms pairing_value
#print axioms right_edge

end
end VacuumBlackHoles.PublishedExamples.Tangherlini.RealBulk
