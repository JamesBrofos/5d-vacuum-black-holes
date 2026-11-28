import VacuumBlackHoles.SameSideAxial
import Mathlib.Tactic.LinearCombination

/-! The exact skew defect in the original cleared numerators at a shared
axis endpoint. All matrix identities hold over a commutative ring. -/
namespace VacuumBlackHoles.SameSide
open Matrix
open scoped Matrix
variable {R : Type*} [CommRing R]

theorem forward_append (xs ys : List (Corner R)) (y : R) :
    forwardProduct (xs++ys) y = forwardProduct xs y*forwardProduct ys y := by
  simp [forwardProduct]
theorem backward_append (xs ys : List (Corner R)) (y : R) :
    backwardProduct (xs++ys) y = backwardProduct ys y*backwardProduct xs y := by
  simp [backwardProduct]
theorem poleFactors_append (xs ys : List (Corner R)) (y : R) :
    poleFactors (xs++ys) y = poleFactors xs y*poleFactors ys y := by
  simp [poleFactors]

def mixed (before : List (Corner R)) (c : Corner R) (after : List (Corner R)) (y : R) : Mat R :=
  -(c.left.inv*backwardProduct before y*infinityForm*(forwardProduct after y)ᵀ*c.right.invᵀ)

def clearedCore (M : Mat R) (f g : R × R) (x : R) : Mat R := adjCore f x*M*core g x

private theorem forward_adapted (c : Corner R) (hc : axialCorner c) (y : R) :
    c.left.inv*c.forward y*c.right.basis =
      clearedCore (c.left.inv*c.right.basis) c.left.upper c.right.lower (y-c.atY) := by
  simp only [Corner.forward,Frame.adj,Frame.block,clearedCore,Matrix.mul_assoc]
  rw [←Matrix.mul_assoc c.left.inv c.left.basis,hc.1.inv_basis,Matrix.one_mul]
  rw [hc.2.inv_basis,Matrix.mul_one]

private theorem backward_adapted (c : Corner R) (hc : axialCorner c) (y : R) :
    c.right.inv*c.backward y*c.left.basis =
      clearedCore (c.right.inv*c.left.basis) c.right.lower c.left.upper (y-c.atY) := by
  simp only [Corner.backward,Frame.adj,Frame.block,clearedCore,Matrix.mul_assoc]
  rw [←Matrix.mul_assoc c.right.inv c.right.basis,hc.2.inv_basis,Matrix.one_mul]
  rw [hc.1.inv_basis,Matrix.mul_one]

theorem numerator_left_corner (before : List (Corner R)) (c : Corner R) (after : List (Corner R))
    (hc : axialCorner c) (y : R) :
    numerator before (c::after) c.left y =
      mixed before c after y *
        (clearedCore (c.left.inv*c.right.basis) c.left.upper c.right.lower (y-c.atY))ᵀ := by
  rw [←forward_adapted c hc]
  have ct : c.right.invᵀ*c.right.basisᵀ=1 := by
    rw [←Matrix.transpose_mul,hc.2.basis_inv,Matrix.transpose_one]
  simp only [numerator,mixed,forward_cons,Matrix.transpose_mul,Matrix.neg_mul,Matrix.mul_assoc]
  rw [←Matrix.mul_assoc c.right.invᵀ c.right.basisᵀ,ct,Matrix.one_mul]

theorem numerator_right_corner (before : List (Corner R)) (c : Corner R) (after : List (Corner R))
    (hc : axialCorner c) (y : R) :
    numerator (before++[c]) after c.right y =
      clearedCore (c.right.inv*c.left.basis) c.right.lower c.left.upper (y-c.atY) *
        mixed before c after y := by
  rw [←backward_adapted c hc]
  simp only [numerator,mixed,backward_append,backward_cons,backward_nil,Matrix.one_mul,
    Matrix.mul_neg,Matrix.mul_assoc]
  rw [←Matrix.mul_assoc c.left.basis c.left.inv,hc.1.basis_inv,Matrix.one_mul]

private theorem unit_lower_left {M N : Mat R} (low : lowerTimeZero M) (hi : M*N=1) :
    spatialDet M * N 2 1 = -M 2 1 := by
  have h11 := congrArg (fun B : Mat R => B 1 1) hi
  have h21 := congrArg (fun B : Mat R => B 2 1) hi
  simp [Matrix.mul_apply,Fin.sum_univ_three,low.1,low.2] at h11 h21
  unfold spatialDet
  linear_combination M 1 1*h21 - M 2 1*h11

def relativeFrame (a b : Frame R) := a.inv*b.basis

theorem relative_lower (a b : Frame R) (ha : Axial a) (hb : Axial b) :
    lowerTimeZero (relativeFrame a b) := lowerTimeZero_mul ha.inv_lower hb.basis_lower

theorem relative_inverse (a b : Frame R) (ha : Axial a) (hb : Axial b) :
    relativeFrame a b*relativeFrame b a=1 := by
  simp only [relativeFrame,Matrix.mul_assoc]
  rw [←Matrix.mul_assoc b.basis b.inv,hb.basis_inv,Matrix.one_mul,ha.inv_basis]

theorem relative_cofactor (a b : Frame R) (ha : Axial a) (hb : Axial b) :
    spatialDet (relativeFrame a b)*relativeFrame b a 2 1 = -relativeFrame a b 2 1 :=
  unit_lower_left (relative_lower a b ha hb) (relative_inverse a b ha hb)

/-- This identity retains, exactly, the single right-numerator skew responsible
for the defect in the physical product off the symmetric moduli space. -/
theorem endpoint_skew_identity (before : List (Corner R)) (c : Corner R) (after : List (Corner R))
    (hc : axialCorner c) :
    let y := c.atY
    let A := numerator before (c::after) c.left y
    let B := numerator (before++[c]) after c.right y
    let W := mixed before c after y
    let g := relativeFrame c.left.toFrame c.right.toFrame 2 1
    let t := relativeFrame c.right.toFrame c.left.toFrame 2 1
    (-A 2 2)*(B 2 2) = g*t*spatialDet W+g*W 2 2*(B 2 1-B 1 2) := by
  dsimp only
  rw [numerator_left_corner _ _ _ hc,numerator_right_corner _ _ _ hc,sub_self]
  let X := c.left.inv*c.right.basis
  let Y := c.right.inv*c.left.basis
  let W := mixed before c after c.atY
  have xl : X 2 0=0 := (relative_lower _ _ hc.1 hc.2).2
  have yl : Y 2 0=0 := (relative_lower _ _ hc.2 hc.1).2
  change -(W*(clearedCore X _ _ 0)ᵀ) 2 2 * (clearedCore Y _ _ 0*W) 2 2 =
    X 2 1 * Y 2 1 * spatialDet W + X 2 1 * W 2 2 *
      ((clearedCore Y _ _ 0*W) 2 1 - (clearedCore Y _ _ 0*W) 1 2)
  simp [clearedCore,core,adjCore,spatialDet,Matrix.mul_apply,Matrix.vecMul_apply_eq_sum,Fin.sum_univ_three,xl,yl]
  ring

#print axioms endpoint_skew_identity
end VacuumBlackHoles.SameSide
