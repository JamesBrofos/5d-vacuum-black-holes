import Mathlib.Tactic

namespace VacuumBlackHoles.FiveRodSlice

/-- The common affine combination in the two inner residue numerators. -/
def cornerTerm (d h t K : ℝ) : ℝ :=
  K - h ^ 2 - 2 * d * (d + h) - d + (d + 1) * t

/-- Cleared consequences of the original matrices on the winding-one, second-spin-zero slice. -/
structure SliceEquations (d e h X t K rDp rEm rEp rRm : ℝ) : Prop where
  gaugeD : (d ^ 2 - X * (d + t)) * (K - h ^ 2) +
    X * (2 * d ^ 2 + 2 * d * e + e ^ 2 - t ^ 2) - d ^ 3 + d ^ 2 * t = 0
  gaugeE : 2 * t * rEm * (d * (d + h)) = X * (d + 1) * e
  residueDp : 2 * d * e * (d + h) * rDp = t * cornerTerm d h t K - (d + 1) * e ^ 2
  residueEm : 2 * d * e * (d + h) * rEm = X * cornerTerm d h t K + d * (d + h) ^ 2
  residueEp : -(2 * e * (d + e) * (d + e + h) * rEp) =
    X * cornerTerm d h t K - X * e * (d + e + 2 * (d + h) - t) +
    (d + e) * (d + e + h) ^ 2
  residueRm : 2 * e * (d + e) * (d + e + h) * rRm = (d + e + 1) * (e ^ 2 + X * (e - t))
  innerProduct : -(4 * rDp * rEm) * d = d + 1
  outerProduct : -(4 * rEp * rRm) * (d + e) = d + e + 1

end VacuumBlackHoles.FiveRodSlice
