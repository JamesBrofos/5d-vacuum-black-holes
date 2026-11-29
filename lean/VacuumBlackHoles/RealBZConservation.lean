import VacuumBlackHoles.RealRodPairing
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! At fixed real spectral ordinate, each positive characteristic coordinate slice
carries the two opposite-root BZ transport equations. Their bilinear pairing is
constant on the open quadrant. Its diagonal limit at infinity fixes the constant
that enters the singular rod limit. -/
namespace VacuumBlackHoles.GeneralTransfer.RealBZConservation
noncomputable section
open Matrix SameSide Filter RealRodPairing
open scoped Matrix Topology Matrix.Norms.Operator

abbrev Field := ℝ → ℝ → M

private theorem inverse_derivative {g : ℝ → M} {g' : M} {s : ℝ} (dg : HasDerivAt g g' s)
    (unit : IsUnit (g s).det) : HasDerivAt (fun t => (g t)⁻¹) (-(g s)⁻¹ * g' * (g s)⁻¹) s := by
  obtain ⟨w,hw⟩ := (g s).isUnit_iff_isUnit_det.mpr unit
  have deriv := (hasFDerivAt_ringInverse (𝕜 := ℝ) w).comp_hasDerivAt_of_eq s dg hw
  change HasDerivAt (fun t => Ring.inverse (g t)) (-((↑w⁻¹ : M) * g' * ↑w⁻¹)) s at deriv
  simp only [← Matrix.nonsing_inv_eq_ringInverse,Matrix.coe_units_inv,hw] at deriv
  simp only [neg_mul]
  exact deriv

private theorem transpose_derivative {f : ℝ → M} {m : M} {s : ℝ} (h : HasDerivAt f m s) :
    HasDerivAt (fun t => (f t)ᵀ) mᵀ s := by
  apply hasDerivAt_pi.mpr
  intro i
  apply hasDerivAt_pi.mpr
  intro j
  exact hasDerivAt_pi.mp (hasDerivAt_pi.mp h j) i

/-- Cancellation along a coordinate line. Invertibility is only required at the
point of differentiation. -/
theorem pairing_derivative {g U V : ℝ → M} {L Rv : M} {s : ℝ} (unit : IsUnit (g s).det)
    (dg : HasDerivAt g (L * g s + g s * Rvᵀ) s)
    (positive : HasDerivAt U (L * U s) s) (negative : HasDerivAt V (Rv * V s) s) :
    HasDerivAt (fun t => pairing (g t) (U t) (V t)) 0 s := by
  have deriv := ((transpose_derivative negative).mul (inverse_derivative dg unit)).mul positive
  apply deriv.congr_deriv
  dsimp only [Pi.mul_apply]
  rw [Matrix.transpose_mul]
  calc
    _ = (V s)ᵀ * Rvᵀ * (g s)⁻¹ * U s -
        (V s)ᵀ * (g s)⁻¹ * L * (g s * (g s)⁻¹) * U s -
        (V s)ᵀ * ((g s)⁻¹ * g s) * Rvᵀ * (g s)⁻¹ * U s +
        (V s)ᵀ * (g s)⁻¹ * L * U s := by noncomm_ring
    _ = 0 := by
      rw [Matrix.mul_nonsing_inv (g s) unit,Matrix.nonsing_inv_mul (g s) unit]
      simp only [Matrix.mul_one]
      noncomm_ring

/-- Characteristic velocity for multiplier c and symmetric physical derivative D. -/
def velocity (c : ℝ) (D G : M) : M := c • (D * G⁻¹)

private theorem compatible (G T Z : M) (c d : ℝ) (unit : IsUnit G.det)
    (gs : G.IsSymm) (zs : Z.IsSymm) :
    velocity c T G * G + G * (velocity d Z G)ᵀ = c • T + d • Z := by
  simp only [velocity,Matrix.smul_mul,Matrix.mul_smul,Matrix.transpose_smul,Matrix.transpose_mul,
    Matrix.transpose_nonsing_inv,gs.eq,zs.eq,Matrix.mul_assoc,Matrix.nonsing_inv_mul G unit,Matrix.mul_one]
  rw [← Matrix.mul_assoc,Matrix.mul_nonsing_inv G unit,Matrix.one_mul]

/-- T and Z denote the physical derivatives g_t and g_z expressed in the
two characteristic coordinates t = uv, z = k + (v-u)/2. -/
structure EquationsAt (g U V T Z : Field) (u v : ℝ) : Prop where
  unit : IsUnit (g u v).det
  metricSymmetric : (g u v).IsSymm
  timeSymmetric : (T u v).IsSymm
  spaceSymmetric : (Z u v).IsSymm
  metricU : HasDerivAt (fun s => g s v) (v • T u v + (-1/2 : ℝ) • Z u v) u
  metricV : HasDerivAt (g u) ((1/2 : ℝ) • Z u v + u • T u v) v
  leftU : HasDerivAt (fun s => U s v) (velocity v (T u v) (g u v) * U u v) u
  rightU : HasDerivAt (fun s => V s v) (velocity (-1/2) (Z u v) (g u v) * V u v) u
  leftV : HasDerivAt (U u) (velocity (1/2) (Z u v) (g u v) * U u v) v
  rightV : HasDerivAt (V u) (velocity u (T u v) (g u v) * V u v) v

def QuadrantEquations (g U V T Z : Field) : Prop := ∀ u v, 0 < u → 0 < v → EquationsAt g U V T Z u v

theorem slice_derivatives {g U V T Z : Field} {u v : ℝ} (eqs : EquationsAt g U V T Z u v) :
    HasDerivAt (fun s => pairing (g s v) (U s v) (V s v)) 0 u ∧
    HasDerivAt (fun s => pairing (g u s) (U u s) (V u s)) 0 v := by
  constructor
  · apply pairing_derivative (g := fun s => g s v) (s := u) eqs.unit _ eqs.leftU eqs.rightU
    rw [compatible _ _ _ _ _ eqs.unit eqs.metricSymmetric eqs.spaceSymmetric]
    exact eqs.metricU
  · apply pairing_derivative (g := g u) (s := v) eqs.unit _ eqs.leftV eqs.rightV
    rw [compatible _ _ _ _ _ eqs.unit eqs.metricSymmetric eqs.timeSymmetric]
    exact eqs.metricV

private theorem interval_const {f : ℝ → M} (zero : ∀ s, 0 < s → HasDerivAt f 0 s)
    {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : f x = f y :=
  isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi
    (fun s hs => (zero s hs).differentiableAt.differentiableWithinAt) (fun s hs => (zero s hs).deriv) hx hy

/-- Constancy on the open quadrant follows by joining the two points along
positive horizontal and vertical coordinate intervals. -/
theorem quadrant_constant {g U V T Z : Field} (eqs : QuadrantEquations g U V T Z)
    {u v p q : ℝ} (hu : 0 < u) (hv : 0 < v) (hp : 0 < p) (hq : 0 < q) :
    pairing (g u v) (U u v) (V u v) = pairing (g p q) (U p q) (V p q) :=
  (interval_const (fun s hs => (slice_derivatives (eqs s v hs hv)).1) hu hp).trans
    (interval_const (fun s hs => (slice_derivatives (eqs p s hp hs)).2) hv hq)

/-- A single diagonal limit at spatial infinity identifies the conserved matrix. -/
theorem of_infinity {g U V T Z : Field} {C : M} (eqs : QuadrantEquations g U V T Z)
    (limit : Tendsto (fun s => pairing (g s s) (U s s) (V s s)) atTop (𝓝 C))
    {u v : ℝ} (hu : 0 < u) (hv : 0 < v) : pairing (g u v) (U u v) (V u v) = C := by
  apply tendsto_nhds_unique_of_eventuallyEq tendsto_const_nhds limit
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
  exact quadrant_constant eqs hu hv hs hs

theorem rod_pairing {g U V T Z : Field} (eqs : QuadrantEquations g U V T Z)
    (infinity : Tendsto (fun s => pairing (g s s) (U s s) (V s s)) atTop (𝓝 infinityForm)) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), pairing (g ε ε) (U ε ε) (V ε ε) = infinityForm := by
  filter_upwards [self_mem_nhdsWithin (s := Set.Ioi (0 : ℝ))] with ε pos
  exact of_infinity eqs infinity pos pos

theorem mixed_of_equations {g U V T Z : Field} (eqs : QuadrantEquations g U V T Z)
    (infinity : Tendsto (fun s => pairing (g s s) (U s s) (V s s)) atTop (𝓝 infinityForm))
    {H : Block} {b : Column} {l r : List K} {a : R} {y : ℝ} (nonzero : H.det ≠ 0)
    (limits : ScaledLimits (fun ε => g ε ε) (fun ε => U ε ε) (fun ε => V ε ε) H b l r a y) :
    mixed l r a a y = nativeLimit H b :=
  mixed_limit _ _ _ H b l r a y nonzero limits (rod_pairing eqs infinity)

theorem rod_of_equations {g U V T Z : Field} (eqs : QuadrantEquations g U V T Z)
    (infinity : Tendsto (fun s => pairing (g s s) (U s s) (V s s)) atTop (𝓝 infinityForm))
    {H : Block} {b : Column} {l r : List K} {a : R} {y : ℝ} (nonzero : H.det ≠ 0)
    (limits : ScaledLimits (fun ε => g ε ε) (fun ε => U ε ε) (fun ε => V ε ε) H b l r a y) :
    (∀ μ ν : Fin 2, H μ ν = -mixed l r a a y μ.castSucc ν.castSucc +
      mixed l r a a y μ.castSucc 2 * mixed l r a a y 2 ν.castSucc / mixed l r a a y 2 2) ∧
    H.det = -1 / mixed l r a a y 2 2 :=
  rod_identities _ _ _ H b l r a y nonzero limits (rod_pairing eqs infinity)

/-- Independent constant right gauges preserve all four differential equations. -/
theorem right_gauges {g U V T Z : Field} (eqs : QuadrantEquations g U V T Z) (A B : M) :
    QuadrantEquations g (fun u v => U u v * A) (fun u v => V u v * B) T Z := by
  intro u v hu hv
  have e := eqs u v hu hv
  exact ⟨e.unit,e.metricSymmetric,e.timeSymmetric,e.spaceSymmetric,e.metricU,e.metricV,
    by rw [← Matrix.mul_assoc]; exact e.leftU.mul_const A,
    by rw [← Matrix.mul_assoc]; exact e.rightU.mul_const B,
    by rw [← Matrix.mul_assoc]; exact e.leftV.mul_const A,
    by rw [← Matrix.mul_assoc]; exact e.rightV.mul_const B⟩

theorem pairing_gauge (g U V A B : M) : pairing g (U*A) (V*B) = Bᵀ * pairing g U V * A := by
  simp [pairing,Matrix.transpose_mul,Matrix.mul_assoc]

namespace Flat

private def diag (a b c : ℝ) : M := Matrix.diagonal ![a,b,c]

private theorem diag_deriv {a b c : ℝ → ℝ} {x a' b' c' : ℝ}
    (ha : HasDerivAt a a' x) (hb : HasDerivAt b b' x) (hc : HasDerivAt c c' x) :
    HasDerivAt (fun t => diag (a t) (b t) (c t)) (diag a' b' c') x := by
  apply hasDerivAt_pi.mpr
  intro i
  apply hasDerivAt_pi.mpr
  intro j
  fin_cases i <;> fin_cases j <;> first | exact ha | exact hb | exact hc | exact hasDerivAt_const _ _

private theorem diag_mul (a b c x y z : ℝ) :
    diag a b c * diag x y z = diag (a*x) (b*y) (c*z) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [diag]

private theorem diag_smul (t a b c : ℝ) :
    t • diag a b c = diag (t*a) (t*b) (t*c) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [diag]

private theorem diag_add (a b c x y z : ℝ) :
    diag a b c + diag x y z = diag (a+x) (b+y) (c+z) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [diag]

private theorem diag_congr {a b c x y z : ℝ} (h : a=x) (k : b=y) (l : c=z) :
    diag a b c = diag x y z := by rw [h,k,l]

def gram (u v : ℝ) := diag (-1) u v
def left (u v : ℝ) := diag (-1) (-u/(u+v)) (u+v)
def right (u v : ℝ) := diag (-1) (-(u+v)) (-v/(u+v))
def time (u v : ℝ) := diag 0 (1/(u+v)) (1/(u+v))
def space (u v : ℝ) := diag 0 (-2*u/(u+v)) (2*v/(u+v))

private theorem gram_inv {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    (gram u v)⁻¹ = diag (-1) u⁻¹ v⁻¹ := by
  apply Matrix.inv_eq_right_inv
  rw [gram,diag_mul]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [diag,hu.ne',hv.ne']

/-- Minkowski centered at the spectral ordinate supplies simultaneous solutions
on the entire open quadrant, including the two distinct signs of the z-current. -/
theorem equations : QuadrantEquations gram left right time space := by
  intro u v hu hv
  have nz := (add_pos hu hv).ne'
  have du := hasDerivAt_id' u
  have dv := hasDerivAt_id' v
  have su := du.add_const v
  have sv := dv.const_add u
  have cu (a : ℝ) := hasDerivAt_const u a
  have cv (a : ℝ) := hasDerivAt_const v a
  refine ⟨?_,Matrix.diagonal_transpose _,Matrix.diagonal_transpose _,Matrix.diagonal_transpose _,?_,?_,?_,?_,?_,?_⟩
  · simp [gram,diag,Matrix.det_diagonal,Fin.prod_univ_three,hu.ne',hv.ne']
  · apply (diag_deriv (cu (-1)) du (cu v)).congr_deriv
    simp only [time,space,diag_smul,diag_add]
    apply diag_congr <;> field_simp <;> ring
  · apply (diag_deriv (cv (-1)) (cv u) dv).congr_deriv
    simp only [time,space,diag_smul,diag_add]
    apply diag_congr <;> field_simp <;> ring
  · apply (diag_deriv (cu (-1)) (du.neg.div su nz) su).congr_deriv
    simp only [velocity,gram_inv hu hv,time,left,diag_mul,diag_smul]
    apply diag_congr <;> (try simp only [Pi.neg_apply]) <;> field_simp <;> ring
  · apply (diag_deriv (cu (-1)) su.neg ((cu (-v)).div su nz)).congr_deriv
    simp only [velocity,gram_inv hu hv,space,right,diag_mul,diag_smul]
    apply diag_congr <;> field_simp <;> ring
  · apply (diag_deriv (cv (-1)) ((cv (-u)).div sv nz) sv).congr_deriv
    simp only [velocity,gram_inv hu hv,space,left,diag_mul,diag_smul]
    apply diag_congr <;> field_simp <;> ring
  · apply (diag_deriv (cv (-1)) sv.neg (dv.neg.div sv nz)).congr_deriv
    simp only [velocity,gram_inv hu hv,time,right,diag_mul,diag_smul]
    apply diag_congr <;> (try simp only [Pi.neg_apply]) <;> field_simp <;> ring

theorem pairing_value {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    pairing (gram u v) (left u v) (right u v) = infinityForm := by
  have nz := (add_pos hu hv).ne'
  unfold pairing
  rw [gram_inv hu hv]
  have C : (infinityForm : M) = diag (-1) 1 (-1) := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  simp only [left,right,show ∀ a b c, (diag a b c)ᵀ = diag a b c from fun _ _ _ => Matrix.diagonal_transpose _,diag_mul,C]
  apply diag_congr <;> field_simp

/-- Doubling the positive flat frame doubles the pairing. -/
theorem doubled_pairing {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    pairing (gram u v) (left u v * ((2:ℝ) • (1:M))) (right u v * 1) = (2:ℝ) • infinityForm := by
  rw [pairing_gauge,pairing_value hu hv,Matrix.transpose_one,Matrix.one_mul,Matrix.mul_smul,Matrix.mul_one]

/-- The four equations admit a flat solution with the wrong normalization at infinity. -/
theorem wrong_gauge :
    QuadrantEquations gram (fun u v => left u v * ((2:ℝ) • (1:M)))
      (fun u v => right u v * 1) time space ∧
    ∀ u v, 0 < u → 0 < v →
      pairing (gram u v) (left u v * ((2:ℝ) • (1:M))) (right u v * 1) ≠ infinityForm := by
  refine ⟨right_gauges equations _ _,?_⟩
  intro u v hu hv equal
  rw [doubled_pairing hu hv] at equal
  have component := congrArg (fun A : M => A 0 0) equal
  norm_num [infinityForm] at component

end Flat

/-- Scalar exponential transport, with rate 1 or -1 for the two choices of
right velocity in the differential sign control. -/
def exponential (rate s : ℝ) : M := Real.exp (rate*s) • (1:M)

theorem exponential_derivative (rate s : ℝ) :
    HasDerivAt (exponential rate) (rate • exponential rate s) s := by
  have h := ((Real.hasDerivAt_exp (rate*s)).comp s ((hasDerivAt_id' s).const_mul rate)).smul_const (1:M)
  apply h.congr_deriv
  simp [exponential,smul_smul,mul_comm]

private theorem exponential_mul (a b s : ℝ) :
    exponential a s * exponential b s = exponential (a+b) s := by
  simp [exponential,smul_smul,add_mul,Real.exp_add]
  exact mul_comm _ _

private theorem exponential_pairing (left right s : ℝ) :
    pairing (exponential 2 s) (exponential left s) (exponential right s) =
      exponential (right-2+left) s := by
  have inv : (exponential 2 s)⁻¹ = exponential (-2) s := by
    apply Matrix.inv_eq_right_inv
    rw [exponential_mul]
    norm_num [exponential]
  have tr : (exponential right s)ᵀ = exponential right s := by simp [exponential]
  rw [pairing,tr,inv,exponential_mul,exponential_mul,sub_eq_add_neg]

/-- For a metric with rate 2 the two rate-1 transports have pairing I. Switching
the right velocity to -1 changes the pairing to exp(-2s) I, which varies. -/
theorem differential_sign_control :
    (∀ s, pairing (exponential 2 s) (exponential 1 s) (exponential 1 s) = 1) ∧
    (∀ s, pairing (exponential 2 s) (exponential 1 s) (exponential (-1) s) = exponential (-2) s) ∧
    exponential (-2) 1 ≠ exponential (-2) 0 := by
  refine ⟨fun s => ?_,fun s => ?_,?_⟩
  · rw [exponential_pairing]
    norm_num [exponential]
  · rw [exponential_pairing]
    norm_num
  · intro equal
    have e := congrArg (fun A : M => A 0 0) equal
    have less : Real.exp (-2) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    norm_num [exponential] at e

#print axioms differential_sign_control
#print axioms Flat.equations
#print axioms Flat.wrong_gauge

#print axioms pairing_derivative
#print axioms quadrant_constant
#print axioms rod_of_equations
end
end VacuumBlackHoles.GeneralTransfer.RealBZConservation
