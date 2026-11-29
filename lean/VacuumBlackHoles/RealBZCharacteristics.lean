import VacuumBlackHoles.RealBZConservation

/-! The real characteristic coordinates and their two curvatures in LT's convention
for right currents. P and Z represent the physical currents g_t g⁻¹ and g_z g⁻¹
in the variables t=ρ² and z. The two residuals are the reduced vacuum equation
and the right Maurer–Cartan identity. See `notes/real-flat-transport-construction.md`. -/

namespace VacuumBlackHoles.GeneralTransfer.RealBZConservation

noncomputable section
open Matrix

/-- Vacuum residual in (t,z). In this convention its vanishing expresses
∂t(t P) + (1/4)∂z Z = 0. -/
def vacuumResidual (t : ℝ) (P Pt Zz : M) : M := P + t • Pt + (1/4 : ℝ) • Zz

/-- Right-current Maurer–Cartan residual. The order of the commutator matters
because the spectral frame satisfies an equation by left multiplication. -/
def currentResidual (P Z Pz Zt : M) : M := Pz - Zt + P * Z - Z * P

/-- Pulled-back u/v partial derivatives of an arbitrary matrix-valued coefficient. -/
def pullU (v : ℝ) (ft fz : M) := v • ft - (1/2 : ℝ) • fz
def pullV (u : ℝ) (ft fz : M) := u • ft + (1/2 : ℝ) • fz

/-- LT (64), after writing the physical derivatives in t=ρ² and z.
The physical radius is positive on the open quadrant, so division of its
second row by ρ is valid on both real lifts. -/
def spectralRows (t μ : ℝ) (Ft Fz P Z Y : M) : Prop :=
  (2*t) • Ft - μ • Fz = (2*t) • (P*Y) ∧ (2*μ) • Ft + Fz = Z*Y

theorem positive_characteristics {u v : ℝ} (hu : 0 < u) {Ft Fz P Z Y : M}
    (rows : spectralRows (u*v) u Ft Fz P Z Y) :
    pullU v Ft Fz = v • (P*Y) ∧ pullV u Ft Fz = (1/2 : ℝ) • (Z*Y) := by
  constructor
  · ext i j
    have e := congrFun (congrFun rows.1 i) j
    simp only [Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul] at e
    simp only [pullU,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul]
    apply (mul_left_cancel₀ (show (2:ℝ)*u ≠ 0 by positivity))
    linear_combination e
  · ext i j
    have e := congrFun (congrFun rows.2 i) j
    simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul] at e
    simp only [pullV,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
    linear_combination e / 2

theorem negative_characteristics {u v : ℝ} (hv : 0 < v) {Ft Fz P Z Y : M}
    (rows : spectralRows (u*v) (-v) Ft Fz P Z Y) :
    pullU v Ft Fz = (-1/2 : ℝ) • (Z*Y) ∧ pullV u Ft Fz = u • (P*Y) := by
  constructor
  · ext i j
    have e := congrFun (congrFun rows.2 i) j
    simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul] at e
    simp only [pullU,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul]
    linear_combination -e / 2
  · ext i j
    have e := congrFun (congrFun rows.1 i) j
    simp only [Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul] at e
    simp only [pullV,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
    apply (mul_left_cancel₀ (show (2:ℝ)*v ≠ 0 by positivity))
    linear_combination e

/-- Curvature ∂v A − ∂u B + AB − BA for A=vP, B=Z/2 on the positive root. -/
theorem positive_curvature (u v : ℝ) (P Z Pt Pz Zt Zz : M) :
    (P + v • pullV u Pt Pz) - (1/2 : ℝ) • pullU v Zt Zz +
      (v • P) * ((1/2 : ℝ) • Z) - ((1/2 : ℝ) • Z) * (v • P) =
    vacuumResidual (u*v) P Pt Zz + (v/2) • currentResidual P Z Pz Zt := by
  simp only [vacuumResidual,currentResidual,pullU,pullV,Matrix.smul_mul,Matrix.mul_smul,
    smul_add,smul_sub,smul_smul]
  ext i j
  simp only [Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul]
  ring

/-- The opposite-root connection has A=−Z/2, B=uP. Both curvatures vanish from
the identical pair of reduced equations without a commutativity assumption. -/
theorem negative_curvature (u v : ℝ) (P Z Pt Pz Zt Zz : M) :
    (-1/2 : ℝ) • pullV u Zt Zz - (P + u • pullU v Pt Pz) +
      ((-1/2 : ℝ) • Z) * (u • P) - (u • P) * ((-1/2 : ℝ) • Z) =
    -vacuumResidual (u*v) P Pt Zz + (u/2) • currentResidual P Z Pz Zt := by
  simp only [vacuumResidual,currentResidual,pullU,pullV,Matrix.smul_mul,Matrix.mul_smul,
    smul_add,smul_sub,smul_smul]
  ext i j
  simp only [Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,Matrix.neg_apply,smul_eq_mul]
  ring

/-- The positive and negative characteristic values are the two opposite roots
of µ²−2(k−z)µ−t=0 under t=uv, 2z=2k+v−u. -/
theorem characteristic_roots (u v k : ℝ) :
    let z := k + (v-u)/2
    u^2-2*(k-z)*u-u*v=0 ∧ (-v)^2-2*(k-z)*(-v)-u*v=0 := by
  dsimp
  constructor <;> ring

#print axioms positive_curvature
#print axioms negative_curvature

end
end VacuumBlackHoles.GeneralTransfer.RealBZConservation
