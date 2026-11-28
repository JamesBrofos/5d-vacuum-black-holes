import VacuumBlackHoles.FiveRodJointBalance
import VacuumBlackHoles.FiveRodCornerMatrices

/-! Single-spin common-endpoint matrices for arbitrary winding. -/
namespace VacuumBlackHoles.FiveRod.Winding
noncomputable section
open Matrix
open scoped Matrix

/-- Cleared forward junctions in the coordinate relative to the common endpoint. -/
def forward (n : ℝ) (p : Data) (i : Corner) (x : ℝ) : Mat :=
  let y := x - endpoint p i
  let m := n-1
  let r := rightPotential n p .ER
  let c := r.2*p.g1 + m*p.g1*y - y^2
  let k := r.2*(m*p.g1-1) + m^2*p.g1*y - m*y*(y+1)
  match i with
  | .LH => !![-y^2, -p.w1*y*(y+1), p.f0+p.g0-p.w2*(y^2+y+1);
               0, y, p.j1*p.w2+p.f1+p.g1; 0, 0, -1]
  | .HD => !![-p.h, (n*p.w2*(y+1)-p.w1)*(p.h+y), p.w2*y*(p.h+y);
               -p.j1, p.j1*(n*p.w2*(y+1)-p.w1)+y, p.j1*p.w2*y;
               0,-n*y*(y+1),-y^2]
  | .DE => !![y,p.f0*(m*y-1),p.f0*y; 0,y+p.f1*(m*y-1),p.f1*y;
               0,-n*m*p.f1*y+n*p.f1-y-1,y*(1-n*p.f1)]
  | .ER => !![y,-r.1*y+r.2*p.g0+p.g0*m*y,-p.g0;
               0,c,-p.g1; 0,-k,m*p.g1-1]

/-- Cleared reverse junctions in the same coordinate. -/
def backward (n : ℝ) (p : Data) (i : Corner) (x : ℝ) : Mat :=
  let y := x-endpoint p i
  let m := n-1
  let r := rightPotential n p .ER
  let c := r.2*p.g1 + m*p.g1*y - y^2
  let k := r.2*(m*p.g1-1) + m^2*p.g1*y - m*y*(y+1)
  let fL := -p.j1*p.w2-p.f1-p.g1
  match i with
  | .LH => !![-1,-p.w1*(y+1),p.w2-p.f0-p.g0+(p.w1*fL+p.w2*y)*(y+1);
               0,y,-y*fL; 0,0,-y^2]
  | .HD => !![-y*(p.h+y-1),-p.w1*y*(p.h+y),-p.w2*y*(p.h+y);
               -p.j1*y,y*(1-p.j1*p.w1),-p.j1*p.w2*y;
               p.j1*n*(y+1),n*(y+1)*(p.j1*p.w1-1),p.j1*n*p.w2*(y+1)-1]
  | .DE => !![y,-p.f0*n*y,-p.f0*y; 0,y*(1-n*p.f1),-p.f1*y;
               0,n*m*p.f1*y-n*p.f1+y+1,y+p.f1*(m*y-1)]
  | .ER => !![y,r.1*(m*p.g1-1)-p.g0*m*y,r.1*p.g1-p.g0*y;
               0,m*p.g1-1,p.g1; 0,k,c]

set_option maxHeartbeats 3000000 in
theorem forward_eq (n : ℝ) (p : Data) (hj : p.j2=0) (i : Corner) (x : ℝ) :
    cleared n p i x false = forward n p i x := by
  cases i <;> ext r c <;> fin_cases r <;> fin_cases c <;>
    simp [forward, cleared, adj, block, lower, upper, frame, winding, FourRod.block,
      FourRod.adjBlock, FourRod.core, FourRod.adjCore, FourRod.basis, FourRod.basisInv,
      leftPotential, rightPotential, Data.h, lamH, hj] <;> ring_nf

set_option maxHeartbeats 3000000 in
theorem backward_eq (n : ℝ) (p : Data) (hj : p.j2=0) (i : Corner) (x : ℝ) :
    cleared n p i x true = backward n p i x := by
  cases i <;> ext r c <;> fin_cases r <;> fin_cases c <;>
    simp [backward, cleared, adj, block, lower, upper, frame, winding, FourRod.block,
      FourRod.adjBlock, FourRod.core, FourRod.adjCore, FourRod.basis, FourRod.basisInv,
      leftPotential, rightPotential, Data.h, lamH, hj] <;> ring_nf <;> simp

end
end VacuumBlackHoles.FiveRod.Winding
