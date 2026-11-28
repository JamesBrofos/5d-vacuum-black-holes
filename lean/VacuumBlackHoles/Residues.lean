import VacuumBlackHoles.System

/-! Residues at the six finite rod endpoints of (19) and (20), in units 8M/(3π) = 1.
See `https://github.com/JamesBrofos/5d-vacuum-black-holes/blob/research-record/notes/residues.md` for the matrix derivation and the normalization of r_H^±.
The denominators below are nonzero for positive rod lengths.
-/

namespace VacuumBlackHoles

noncomputable section

/-- The polynomial V(x) from the two finite axis rod contractions. -/
def finiteAxisNumerator (n : ℝ) (p : Params) (x : ℝ) : ℝ :=
  let j := p.j2 + n * p.j1
  x * (x + p.w2 * j) + (p.w2 - p.f0) * j +
    ((n ^ 2 - 1) * p.f1 - p.j1 * p.w2 - p.j2 * p.w1 +
      n * (lamH p + 2 * p.lamD - x)) * (p.w1 * j + n * x)

/-- The numerator A from the right axis rod contraction at z₃. -/
def rightAxisNumerator (n : ℝ) (p : Params) : ℝ :=
  (p.lamD + n * p.f1) * (1 - p.w2 * p.j2 + p.lamD) + p.f1 * p.w1 * p.j2

/-- The polynomial G(q) from the horizon contraction, for q = λ_H or 0. -/
def horizonNumerator (n : ℝ) (p : Params) (q : ℝ) : ℝ :=
  let delta := p.w1 - n * p.w2
  let w := p.w1 - n * p.f0
  let b := p.f0 + p.f1 * delta
  let k := p.w2 * (1 - p.w1 * p.j1) - p.f0 - p.w1 * p.f1
  (q + p.lamD) * (1 - p.w1 * (w + (q + p.lamD) * delta)) -
    (b + q * p.w2) * (k + lamH p * p.w2 +
      p.w1 * (2 * n * p.lamD + n ^ 2 * p.f1 - p.w1 * p.j2) + q * (n * p.w1 - p.w2))

/-- r_L⁺ at z₁. -/
def rLPlus (n : ℝ) (p : Params) : ℝ :=
  -(lamH p * (1 - p.w1 * p.j1) + p.j2 * p.f0 + p.f1 * (p.w1 * (p.j2 + n * p.j1) - n)) /
    (2 * lamH p * (lamH p + p.lamD))

/-- r_H⁻ at z₁, in the horizon-generator component. -/
def rHMinus (n : ℝ) (p : Params) : ℝ :=
  -horizonNumerator n p (lamH p) / (2 * lamH p * (lamH p + p.lamD))

/-- r_H⁺ at z₂, in the horizon-generator component. -/
def rHPlus (n : ℝ) (p : Params) : ℝ :=
  horizonNumerator n p 0 / (2 * lamH p * p.lamD)

/-- r_D⁻ at z₂. -/
def rDMinus (n : ℝ) (p : Params) : ℝ :=
  finiteAxisNumerator n p (lamH p) / (2 * lamH p * p.lamD)

/-- r_D⁺ at z₃. -/
def rDPlus (n : ℝ) (p : Params) : ℝ :=
  -finiteAxisNumerator n p (lamH p + p.lamD) / (2 * p.lamD * (lamH p + p.lamD))

/-- r_R⁻ at z₃. -/
def rRMinus (n : ℝ) (p : Params) : ℝ :=
  rightAxisNumerator n p / (2 * p.lamD * (lamH p + p.lamD))

/-- Axis and horizon sign conditions (19) and (20), in order along the rods. -/
def ResidueSigns (n : ℝ) (p : Params) : Prop :=
  rLPlus n p < 0 ∧ rHMinus n p < 0 ∧ 0 < rHPlus n p ∧
    0 < rDMinus n p ∧ rDPlus n p < 0 ∧ 0 < rRMinus n p

/-- The relation following (28) holds wherever the rod lengths are positive. -/
theorem denominator_eq_residue (n : ℝ) (p : Params) (hh : 0 < lamH p) (hd : 0 < p.lamD) :
    denominator n p = 2 * lamH p * p.lamD * rDMinus n p := by
  unfold rDMinus
  field_simp [ne_of_gt hh, ne_of_gt hd]
  unfold finiteAxisNumerator denominator rodFactor lamH
  ring

/-- The polynomial (37) gives the residue sum in (36), with its normalization. -/
theorem balance_eq_residues (n : ℝ) (p : Params) (hh : 0 < lamH p) (hd : 0 < p.lamD) :
    balance n p = -2 * p.lamD * (lamH p + p.lamD) * (rDPlus n p + rRMinus n p) := by
  unfold rDPlus rRMinus
  field_simp [ne_of_gt hd, ne_of_gt (add_pos hh hd)]
  unfold finiteAxisNumerator rightAxisNumerator balance rodFactor lamH
  ring

#print axioms denominator_eq_residue
#print axioms balance_eq_residues

end

end VacuumBlackHoles
