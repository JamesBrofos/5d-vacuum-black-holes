import BlackLens.Statement
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination

/-! Static five-rod slices with finite axis vectors (n,1) and (n−1,1).
The time direction decouples. The spatial transfers and the polynomial
elimination for this slice are derived in notes/five-rod-static.md. -/

namespace BlackLens.FiveRodStatic

noncomputable section

open Matrix
open scoped Matrix

abbrev Spatial := Matrix (Fin 2) (Fin 2) ℝ

/-- Spatial part of X in an adapted axis frame, and its cleared inverse. -/
private def axis (b s : ℝ) : Spatial := !![-1, b; 0, s]
private def inverseAxis (b s : ℝ) : Spatial := !![-s, b; 0, 1]

private def frame (m : ℝ) : Spatial := !![1, 0; -m, 1]
private def swap : Spatial := !![0, 1; 1, 0]
private def signature : Spatial := !![1, 0; 0, -1]

structure Data where
  d : ℝ
  e : ℝ
  f : ℝ
  g : ℝ

/-- The numerators of the two off-diagonal lower gauge entries and the two
adjacent sums of diagonal entries. At distinct endpoints, the common
pole factor is nonzero after its simple pole has been cancelled. -/
def cornerData (n : ℝ) (p : Data) : ℝ × ℝ × ℝ × ℝ :=
  let left := -p.f-p.g
  let right := -n*(p.d+n*p.f)-(n-1)*(p.e+(n-1)*p.g)
  let matrices := fun (x : ℝ) =>
    let a := x-1
    let b := a-p.d
    let c := b-p.e
    -- Inverse transfers for L/H and H/D, then the two directions for D/E and E/R.
    let u1 := (-(x • (1 : Spatial))) * axis left x
    let u2 := (frame n * inverseAxis 0 a * frame (-n)) * (-1 : Spatial)
    let u3 := (frame (n-1) * inverseAxis 0 b * frame (1-n)) * (frame n * axis p.f b * frame (-n))
    let t3 := (frame n * inverseAxis p.f b * frame (-n)) * (frame (n-1) * axis 0 b * frame (1-n))
    let u4 := (swap * inverseAxis right c * swap) * (frame (n-1) * axis p.g c * frame (1-n))
    let t4 := (frame (n-1) * inverseAxis p.g c * frame (1-n)) * (swap * axis right c * swap)
    let leftFactors := u2 * u1 * signature
    let nd := -(frame (-n) * leftFactors * (t3*t4).transpose * (frame (-n)).transpose)
    let ne := -(frame (1-n) * u3 * leftFactors * t4.transpose * (frame (1-n)).transpose)
    let nr := -(swap * u4 * u3 * leftFactors * swap.transpose)
    (nd, ne, nr)
  let atD := matrices 1
  let atE := matrices (1+p.d)
  let atR := matrices (1+p.d+p.e)
  (atD.1 1 0, atE.2.1 1 0, atE.1 1 1 + atE.2.1 1 1,
    atR.2.1 1 1 + atR.2.2 1 1)

private def gaugeD (d y u v : ℝ) : ℝ :=
  d*(6*u^2*v + 6*u^2 + 4*u*v*y + 12*u*v + 2*u*y^2 + 8*u*y + 8*u +
    4*v*y + 6*v + 2*y^2 + 4*y + 2) + u*v + u + v
private def gaugeE (d y u v : ℝ) : ℝ :=
  d*(-6*u^2*v - 4*u*v*y - 8*u*v - 2*u*y^2 - 2*v*y - 2*v - y^2) - u*v
private def balanceDE (d y u v : ℝ) : ℝ :=
  d*(6*u^2 + 6*u*v + 4*u*y + 8*u + 4*v*y + 5*v + 2*y^2 + 2*y + 2) + u + v
private def balanceER (d y u v : ℝ) : ℝ :=
  d*(-6*u^2 + 2*u*v - 2*u*y - 8*u - v*y + v + y^2 + y - 2) - u + y

/-- The static unit-length interior point satisfies both lower gauges. -/
theorem staticGaugeWitness : ∃ p : Data, 0 < p.d ∧ 0 < p.e ∧
    (cornerData 2 p).1 = 0 ∧ (cornerData 2 p).2.1 = 0 := by
  refine ⟨⟨1, 1, -1/2, 0⟩, by norm_num, by norm_num, ?_⟩
  norm_num [cornerData, frame, axis, inverseAxis, swap, signature, Matrix.transpose_apply,
      Matrix.vecMul_apply_eq_sum, Matrix.mul_apply, Fin.sum_univ_two]

/-- When the second rod collapses, all four cleared normalized equations can vanish. -/
private theorem zeroLengthControl :
    gaugeD (2/3) 0 (-1/4) 0 = 0 ∧ gaugeE (2/3) 0 (-1/4) 0 = 0 ∧
    balanceDE (2/3) 0 (-1/4) 0 = 0 ∧ balanceER (2/3) 0 (-1/4) 0 = 0 := by
  norm_num [gaugeD, gaugeE, balanceDE, balanceER]

#print axioms staticGaugeWitness
#print axioms zeroLengthControl


/-- Winding-one witness for the two finite gauge hypotheses. -/
theorem sphericalGaugeWitness : ∃ p : Data, 0 < p.d ∧ 0 < p.e ∧
    (cornerData 1 p).1 = 0 ∧ (cornerData 1 p).2.1 = 0 := by
  refine ⟨⟨1/7, 2/21, 0, -1/21⟩, by norm_num, by norm_num, ?_⟩
  norm_num [cornerData, frame, axis, inverseAxis, swap, signature, Matrix.transpose_apply,
    Matrix.vecMul_apply_eq_sum, Matrix.mul_apply, Fin.sum_univ_two]

/-- At zero second length the four winding-one numerator entries can all vanish. -/
private theorem sphericalZeroLengthControl :
    cornerData 1 ⟨1, 0, -1/3, 0⟩ = (0, 0, 0, 0) := by
  norm_num [cornerData, frame, axis, inverseAxis, swap, signature, Matrix.transpose_apply,
    Matrix.vecMul_apply_eq_sum, Matrix.mul_apply, Fin.sum_univ_two]

#print axioms sphericalGaugeWitness
#print axioms sphericalZeroLengthControl

set_option maxHeartbeats 2400000 in
private theorem cornerData_eq (d y u v : ℝ) :
    cornerData 2 ⟨d, d*y, d*u, d*v⟩ =
      (d^2*gaugeD d y u v, -d^2*(1+d)*gaugeE d y u v,
       d*(1+d)*balanceDE d y u v, -d*(1+d+d*y)*balanceER d y u v) := by
  simp [cornerData, axis, inverseAxis, frame, swap, signature, gaugeD, gaugeE,
    balanceDE, balanceER, Matrix.transpose_apply, Matrix.vecMul_apply_eq_sum,
    Matrix.mul_apply, Fin.sum_univ_two]
  exact ⟨by ring, by ring, by ring, by ring⟩

set_option maxHeartbeats 2400000 in
/-- Cofactors of the four gauge/corner rows, linear in (dv,d,v,1), give a cubic
and a quartic in the normalized first potential u. Three pseudo-divisions
then eliminate u. The final octic has positive coefficients. -/
private theorem elimination (d y u v : ℝ) (hy : 0 < y)
    (h1 : gaugeD d y u v = 0) (h2 : gaugeE d y u v = 0)
    (h3 : balanceDE d y u v = 0) (h4 : balanceER d y u v = 0) : False := by
  unfold gaugeD at h1
  unfold gaugeE at h2
  unfold balanceDE at h3
  unfold balanceER at h4

  let cubic := (2*(10*y + 9)) * u^3 + (5*y^2 + 15*y + 21) * u^2 + (-3*y^2 - 5*y + 6) * u + (-y*(3*y + 4))
  let quartic := (8) * u^4 + (4*(4*y + 15)) * u^3 + (2*(4*y^2 + 16*y + 43)) * u^2 + (-3*y^2 + 16*y + 45) *
      u + (-(y - 2)*(3*y + 4))
  have hdet : -y * cubic = 0 := by
    dsimp only [cubic]
    linear_combination (-12*u^4 - 2*u^3*y - 4*u^3 + 4*u^2*y^2 + 18*u^2*y + 24*u^2 + 5*u*y^2 + 17*u*y +
        20*u - 3*y^3 - 3*y^2 + 2*y + 4) * h1 +
      (-12*u^4 - 2*u^3*y - 16*u^3 + 4*u^2*y^2 + 10*u^2*y + 2*u^2 - 3*u*y^2 + 9*u*y + 8*u - 3*y^2 + y + 2)
          * h2 +
      (-6*u^3*y - 18*u^3 - 12*u^2*y^2 - 26*u^2*y - 36*u^2 + 3*u*y^3 - 5*u*y^2 - 18*u*y - 22*u + 3*y^3 +
          3*y^2 - 2*y - 4) * h3 +
      (-12*u^4 - 20*u^3*y - 22*u^3 - 8*u^2*y^2 - 12*u^2*y - 12*u^2 + 3*u*y^2 + 8*u*y - 2*u + 3*y^2 + 4*y) * h4
  have hc := (mul_eq_zero.mp hdet).resolve_left (neg_ne_zero.mpr hy.ne')
  have hu : u ≠ 0 := by
    intro hz
    dsimp only [cubic] at hc
    rw [hz] at hc
    nlinarith only [hc, hy, sq_nonneg y]
  -- Signed 3 by 3 minors of the first three rows.

  let minor0 := u^2*y*(-4*u + y - 2)
  let minor1 := -u^2*(2*u + 2*y + 1)
  let minor2 := u*y*(24*u^3 + 14*u^2*y + 44*u^2 + 12*u*y + 24*u + 3*y + 4)
  let minor3 := 12*u^4 + 20*u^3*y + 22*u^3 + 8*u^2*y^2 + 12*u^2*y + 12*u^2 - 3*u*y^2 - 8*u*y + 2*u - 3*y^2
      - 4*y
  have hm01 : minor0 - v*minor1 = 0 := by
    dsimp only [minor0, minor1]
    linear_combination (6*u^3 + 4*u^2*y + 8*u^2 - 3*u*v + 2*u*y + 2*u - 2*v*y - 2*v - y^2) * h1 +
      (6*u^3 + 4*u^2*y + 8*u^2 - u*v - 2*u*y + 2*u - v - 2*y) * h2 +
      (-6*u^3 + 2*u^2*v - 8*u^2*y - 8*u^2 + 2*u*v*y + 4*u*v + u*y^2 - 4*u*y - 2*u + 2*v*y + 2*v + y^2) * h3
  have hm23 : minor2 - v*minor3 = 0 := by
    dsimp only [minor2, minor3]
    linear_combination (-(6*u^2 + 4*u*y + 8*u + y + 2)*(6*u^2 + 4*u*y + 8*u + 3*y + 2)) * h1 +
      (-2*(18*u^4 + 24*u^3*y + 42*u^3 + 8*u^2*y^2 + 22*u^2*y + 33*u^2 - 3*u*y^2 - 4*u*y + 10*u - 3*y^2 -
          4*y + 1)) * h2 +
      (2*(3*u + 1)*(6*u^3 + 12*u^2*y + 14*u^2 + 5*u*y^2 + 18*u*y + 10*u + 3*y^2 + 6*y + 2)) * h3
  have hq0 : (u*y)^2 * quartic = 0 := by
    calc
      _ = minor0*minor3 - minor1*minor2 := by
        dsimp only [quartic, minor0, minor1, minor2, minor3]
        ring
      _ = 0 := by linear_combination minor3*hm01 - minor1*hm23
  have hq := (mul_eq_zero.mp hq0).resolve_left (pow_ne_zero 2 (mul_ne_zero hu hy.ne'))

  let quadratic := (2*(225*y^4 + 1000*y^3 + 3788*y^2 + 3705*y + 981)) * u^2 + (-90*y^4 + 2556*y^3 +
      9379*y^2 + 8628*y + 2277) * u + (-(3*y + 4)*(30*y^3 - 362*y^2 - 507*y - 162))
  let linear := (2025*y^8 + 44775*y^7 + 470850*y^6 + 1509840*y^5 + 2073408*y^4 + 1389137*y^3 + 458493*y^2
      + 65952*y + 1728) * u + ((3*y + 4)*(675*y^7 + 9075*y^6 + 72315*y^5 + 152701*y^4 + 131319*y^3 +
      50796*y^2 + 8154*y + 216))
  have rem1 : (4) * quadratic = 0 := by
    dsimp only [quartic, cubic, quadratic] at hq hc ⊢
    linear_combination (2*(10*y + 9))^2 * hq -
      ((8)*(2*(10*y + 9))*u +
       (4*(4*y + 15))*(2*(10*y + 9)) -
       (8)*(5*y^2 + 15*y + 21)) * hc
  have hquadratic := (mul_eq_zero.mp rem1).resolve_left (by positivity)
  have rem2 : (-2*(10*y + 9)^2) * linear = 0 := by
    dsimp only [cubic, quadratic, linear] at hc hquadratic ⊢
    linear_combination (2*(225*y^4 + 1000*y^3 + 3788*y^2 + 3705*y + 981))^2 * hc -
      ((2*(10*y + 9))*(2*(225*y^4 + 1000*y^3 + 3788*y^2 + 3705*y + 981))*u +
       (5*y^2 + 15*y + 21)*(2*(225*y^4 + 1000*y^3 + 3788*y^2 + 3705*y + 981)) -
       (2*(10*y + 9))*(-90*y^4 + 2556*y^3 + 9379*y^2 + 8628*y + 2277)) * hquadratic
  have hlinear := (mul_eq_zero.mp rem2).resolve_left (by positivity)
  have rem3 : 50*y^2*(3*y + 4)^2*(225*y^4 + 1000*y^3 + 3788*y^2 + 3705*y + 981)^2*(81*y^8 + 1413*y^7 +
      12429*y^6 + 25818*y^5 + 23871*y^4 + 11530*y^3 + 2944*y^2 + 348*y + 9) = 0 := by
    dsimp only [quadratic, linear] at hquadratic hlinear ⊢
    linear_combination (2025*y^8 + 44775*y^7 + 470850*y^6 + 1509840*y^5 + 2073408*y^4 + 1389137*y^3 +
        458493*y^2 + 65952*y + 1728)^2 * hquadratic -
      ((2*(225*y^4 + 1000*y^3 + 3788*y^2 + 3705*y + 981))*(2025*y^8 + 44775*y^7 + 470850*y^6 + 1509840*y^5
          + 2073408*y^4 + 1389137*y^3 + 458493*y^2 + 65952*y + 1728)*u +
       (-90*y^4 + 2556*y^3 + 9379*y^2 + 8628*y + 2277)*(2025*y^8 + 44775*y^7 + 470850*y^6 + 1509840*y^5 +
           2073408*y^4 + 1389137*y^3 + 458493*y^2 + 65952*y + 1728) -
       (2*(225*y^4 + 1000*y^3 + 3788*y^2 + 3705*y + 981))*((3*y + 4)*(675*y^7 + 9075*y^6 + 72315*y^5 +
           152701*y^4 + 131319*y^3 + 50796*y^2 + 8154*y + 216))) * hlinear
  exact (ne_of_gt (by positivity)) rem3

/-- On positive finite lengths, static matrix data with both lower gauge
numerators zero cannot satisfy both corner balance conditions at winding two. -/
theorem static_two_no_joint_balance (p : Data) (hd : 0 < p.d) (he : 0 < p.e)
    (hgD : (cornerData 2 p).1 = 0) (hgE : (cornerData 2 p).2.1 = 0) :
    ¬ ((cornerData 2 p).2.2.1 = 0 ∧ (cornerData 2 p).2.2.2 = 0) := by
  rintro ⟨hDE, hER⟩
  let y := p.e / p.d
  let u := p.f / p.d
  let v := p.g / p.d
  have hy : 0 < y := div_pos he hd
  have hp : p = ⟨p.d, p.d*y, p.d*u, p.d*v⟩ := by
    dsimp only [y, u, v]
    field_simp [hd.ne']
  have hs := cornerData_eq p.d y u v
  rw [← hp] at hs
  rw [hs] at hgD hgE hDE hER
  exact elimination p.d y u v hy
    ((mul_eq_zero.mp hgD).resolve_left (by positivity))
    ((mul_eq_zero.mp hgE).resolve_left (mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero 2 hd.ne')) (by positivity)))
    ((mul_eq_zero.mp hDE).resolve_left (by positivity))
    ((mul_eq_zero.mp hER).resolve_left (mul_ne_zero (neg_ne_zero.mpr hd.ne') (by positivity)))

#print axioms static_two_no_joint_balance

-- At n=1 the matrix numerators admit a shorter elimination.
macro "static_entries" : tactic =>
  `(tactic| simp [cornerData, axis, inverseAxis, frame, swap, signature, Matrix.transpose_apply,
    Matrix.vecMul_apply_eq_sum, Matrix.mul_apply, Fin.sum_univ_two])

private theorem spherical_sum (d y u v : ℝ) :
    let a := cornerData 1 ⟨d, d*y, d*u, d*v⟩
    (1+d)*(1+d+d*y)*a.1 - (1+d+d*y)*a.2.1 - d*(1+d)*a.2.2.2 =
      d^2*(1+d)*(1+d+d*y)*(2*d+1)*(v+y) := by
  static_entries
  ring

private theorem spherical_restricted (d y u : ℝ) :
    let a := cornerData 1 ⟨d, d*y, d*u, d*(-y)⟩
    a.2.1 = -d^2*(1+d)*y*((2*d+1)*u+d) ∧
    (1+d+d*y)*a.2.2.1 - (1+d)*a.2.2.2 = -3*d^2*y*(1+d)*(1+d+d*y)*(u+1) := by
  static_entries
  exact ⟨by ring, by ring⟩

/-- The two corner conditions are also incompatible for static winding-one data. -/
theorem static_one_no_joint_balance (p : Data) (hd : 0 < p.d) (he : 0 < p.e)
    (hgD : (cornerData 1 p).1 = 0) (hgE : (cornerData 1 p).2.1 = 0) :
    ¬ ((cornerData 1 p).2.2.1 = 0 ∧ (cornerData 1 p).2.2.2 = 0) := by
  rintro ⟨hDE, hER⟩
  let y := p.e / p.d
  let u := p.f / p.d
  let v := p.g / p.d
  have hy : 0 < y := div_pos he hd
  have hp : p = ⟨p.d, p.d*y, p.d*u, p.d*v⟩ := by
    dsimp only [y, u, v]
    field_simp [hd.ne']
  have h := spherical_sum p.d y u v
  dsimp only at h
  rw [← hp, hgD, hgE, hER] at h
  simp only [mul_zero, sub_zero] at h
  have hv := (mul_eq_zero.mp h.symm).resolve_left (by positivity)
  have hv' : v = -y := by linarith only [hv]
  have ⟨hA, hB⟩ := spherical_restricted p.d y u
  rw [hv'] at hp
  rw [← hp, hgE] at hA
  rw [← hp, hDE, hER] at hB
  simp only [mul_zero, sub_zero] at hB
  have hu := (mul_eq_zero.mp hB.symm).resolve_left (by
    exact ne_of_lt (by nlinarith only [mul_pos (mul_pos (mul_pos
      (sq_pos_of_pos hd) hy) (add_pos one_pos hd)) (add_pos (add_pos one_pos hd) (mul_pos hd hy))]))
  have hAu := (mul_eq_zero.mp hA.symm).resolve_left (by
    exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero 2 hd.ne')) (by positivity)) hy.ne')
  nlinarith only [hd, hAu, hu, congrArg (fun a : ℝ => p.d*a) hu]

#print axioms static_one_no_joint_balance

end
end BlackLens.FiveRodStatic
