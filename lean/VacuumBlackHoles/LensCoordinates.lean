import VacuumBlackHoles.NOneCoordinates

/-! Normalized balance and moduli equations for the rod parameter squared.
The same six coordinates as at n = 1 are used after rescaling the second spin. -/

namespace VacuumBlackHoles.NOneCoordinates

noncomputable section

def scaledC (c : NOneCoordinates) (s : ℝ) : ℝ :=
  c.C + (s - 1) * c.r * (1 - c.w ^ 2 + c.q)

structure ScaledValid (c : NOneCoordinates) (s : ℝ) : Prop where
  r_pos : 0 < c.r
  q_pos : 0 < c.q
  x_pos : 0 < c.x
  H_pos : 0 < c.H
  PL_pos : 0 < c.PL
  rod : c.I - c.x - c.K * (c.a - c.b) = 0
  angular : (c.x - c.w * c.W) * c.b - c.W + c.q * c.a + c.a * c.x - (s - 1) * c.K = 0
  den : (c.x - c.w * c.A) * (c.x - c.A * (c.a - c.b)) -
    c.x * c.W * (c.w - c.a) + (2*s*c.q - s*c.w*c.K - (s-1)*c.q*c.I)*c.I - s*c.q = 0

end

end VacuumBlackHoles.NOneCoordinates
