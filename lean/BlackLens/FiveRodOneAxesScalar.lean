import BlackLens.FiveRodTimePressure

/-! The determinant and two endpoint contractions of the three spatial
rows exclude simultaneous balance at winding one. -/

namespace BlackLens.FiveRod.OneAxes
noncomputable section

/-- Variables are the two axis lengths, the horizon length, the two positive
balanced residues, the normalized E jump and the positive residue ratio k. -/
theorem one_axes_scalar_contradiction (d e h r u z k : ℝ)
    (hd : 0 < d) (he : 0 < e) (hh : 0 < h) (hr : 0 < r) (hu : 1 < u)
    (ku : u = 1+k*r) (lower : h+d < k*(h+d+e))
    (cross : d*(h+d)*r*(z*(2-z)) +
      (e^2-(d+e)*(h+d+e)*u)*(1-z^2) = 0)
    (upper : d^2*r*(z*(2-z)) + (e^2-(d+e)^2*u)*(1-z^2) ≤ 0)
    (minor : 0 ≤ k+z^2-1)
    (det : k*r^3*((1-z^2)-k*(z*(2-z))) =
      r*(k*r+1)*(1-z^2)*(k+z^2-1)) : False := by
  let S := d+e
  let Y := h+d
  let Z := h+d+e
  let B := 1-z^2
  let T := z*(2-z)
  have hS : 0 < S := add_pos hd he
  have hY : 0 < Y := add_pos hh hd
  have hZ : 0 < Z := add_pos hY he
  change Y < k*Z at lower
  have hk : 0 < k := pos_of_mul_pos_left (lt_trans hY lower) hZ.le
  change d*Y*r*T+(e^2-S*Z*u)*B = 0 at cross
  change d^2*r*T+(e^2-S^2*u)*B ≤ 0 at upper
  change k*r^3*(B-k*T) = r*(k*r+1)*B*(k+z^2-1) at det
  have elim : h*e*(e-S*u)*B ≤ 0 := by
    calc h*e*(e-S*u)*B =
        Y*(d^2*r*T+(e^2-S^2*u)*B) - d*(d*Y*r*T+(e^2-S*Z*u)*B) := by
          dsimp [S,Y,Z]; ring
      _ ≤ 0 := by rw [cross,mul_zero,sub_zero];exact mul_nonpos_of_nonneg_of_nonpos hY.le upper
  have su : e < S*u := by
    have larger : S < S*u := by simpa using mul_lt_mul_of_pos_left hu hS
    dsimp [S] at larger
    linarith
  have B0 : 0 ≤ B := by
    by_contra! neg
    exact (not_lt_of_ge (show 0 ≥ h*e*(e-S*u)*B from elim))
      (mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg (mul_pos hh he) (sub_neg.mpr su)) neg)
  have Bp : 0 < B := by
    apply lt_of_le_of_ne B0
    intro eq
    have bz : B = 0 := eq.symm
    rw [bz,mul_zero,add_zero] at cross
    have tz : T = 0 := (mul_eq_zero.mp cross).resolve_left (mul_pos (mul_pos hd hY) hr).ne'
    dsimp [T] at tz
    dsimp [B] at bz
    rcases mul_eq_zero.mp tz with hz | hz
    · rw [hz] at bz; norm_num at bz
    · have hz' : z = 2 := by linarith
      rw [hz'] at bz; norm_num at bz
  have det0 : 0 ≤ r*(k*r+1)*B*(k+z^2-1) := by
    exact mul_nonneg (mul_nonneg (mul_nonneg hr.le (by positivity)) B0) minor
  rw [← det] at det0
  have tbound : 0 ≤ B-k*T := nonneg_of_mul_nonneg_right det0 (mul_pos hk (pow_pos hr 3))
  have dZ : d*Z < S*Y := by
    dsimp [S,Y,Z];nlinarith [mul_pos hh he]
  have dS : d < k*S := by
    have L := mul_lt_mul_of_pos_left lower hS
    apply lt_of_mul_lt_mul_right (a := Z) _ hZ.le
    calc d*Z < S*Y := dZ
      _ < k*S*Z := by simpa only [mul_left_comm, mul_assoc, mul_comm] using L
  have dY : d*Y < k^2*(S*Z) := by
    calc d*Y < (k*S)*(k*Z) := (mul_lt_mul_of_pos_right dS hY).trans
          (mul_lt_mul_of_pos_left lower (mul_pos hk hS))
      _ = k^2*(S*Z) := by ring
  have eSZ : e^2 < S*Z := by
    dsimp [S,Z];nlinarith [mul_pos hd hd,mul_pos hd he,mul_pos hh hd,mul_pos hh he]
  have contradiction : 0 < k*B*(S*Z-e^2) + r*B*(k^2*(S*Z)-d*Y) + d*Y*r*(B-k*T) := by
    exact add_pos_of_pos_of_nonneg (add_pos (mul_pos (mul_pos hk Bp) (sub_pos.mpr eSZ))
      (mul_pos (mul_pos hr Bp) (sub_pos.mpr dY))) (mul_nonneg (mul_pos (mul_pos hd hY) hr).le tbound)
  have zero : k*B*(S*Z-e^2) + r*B*(k^2*(S*Z)-d*Y) + d*Y*r*(B-k*T) = 0 := by
    rw [ku] at cross
    linear_combination -k*cross
  linarith

#print axioms one_axes_scalar_contradiction
end
end BlackLens.FiveRod.OneAxes
