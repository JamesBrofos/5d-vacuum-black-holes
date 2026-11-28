import VacuumBlackHoles.SameSideEndpoint
import VacuumBlackHoles.SameSideInitial
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-! Every same-side axis corner has the same pressure function. The only
symmetry entry required is taken directly from the original adapted matrix. -/
namespace VacuumBlackHoles.SameSide
noncomputable section
open Matrix
open scoped Matrix

private theorem mixed_det {R : Type*} [CommRing R] (before : List (Corner R))
    (c : Corner R) (after : List (Corner R)) (y : R)
    (hc : axialCorner c) (hpost : ∀ k ∈ after, axialCorner k) :
    spatialDet (mixed before c after y) =
      -spatialDet (relativeFrame c.left.toFrame c.right.toFrame)*
        spatialDet (backwardProduct before y)*(poleFactors after y)^2 := by
  have ⟨low,det⟩ := forward_spatial after y hpost
  have ci : upperTimeZero (infinityForm : Mat R) := ⟨rfl,rfl⟩
  have cd : spatialDet (infinityForm : Mat R)= -1 := by simp [spatialDet,infinityForm]
  rw [mixed,spatialDet_neg,spatialDet_mul_right _ _ (lowerTimeZero_transpose hc.2.inv_lower),
    spatialDet_mul_right _ _ (lowerTimeZero_transpose low),spatialDet_mul_right _ _ ci,
    spatialDet_mul_left _ _ hc.1.inv_lower,spatialDet_transpose,spatialDet_transpose,cd,det,
    relativeFrame,spatialDet_mul_left _ _ hc.1.inv_lower,hc.2.inv_det]
  ring

def pressure (p : Data ℝ) (b s : ℝ) := 1+1/s+p.j2*b/(s*(p.h+s))

def leftResidue (before : List (Corner ℝ)) (c : Corner ℝ) (after : List (Corner ℝ)) :=
  numerator before (c::after) c.left c.atY 2 2/(2*poleFactors (before++after) c.atY)

def rightResidue (before : List (Corner ℝ)) (c : Corner ℝ) (after : List (Corner ℝ)) :=
  numerator (before++[c]) after c.right c.atY 2 2/(2*poleFactors (before++after) c.atY)

/-- The quantities in the residue list of the original data are precisely
the residues of the corresponding prefix, junction and suffix. -/
theorem selected_corner (p : Data ℝ) (k : ℕ) (hk : k<(cornerEntries p 2 2).length) :
    let c := p.corners[k]'(by simpa [cornerEntries] using hk)
    let before := p.corners.take k
    let after := p.corners.drop (k+1)
    (cornerEntries p 2 2)[k] = (leftResidue before c after,rightResidue before c after) := by
  simp [cornerEntries,leftResidue,rightResidue,poleFactors]

theorem pressure_eq (p : Data ℝ) (b y : ℝ) (hy : y≠0) (ht : y-p.h≠0) :
    y*(y-p.h)*pressure p b (y-p.h)=pressureNumerator p b y := by
  simp only [pressure]
  field_simp [hy,ht]
  unfold pressureNumerator
  ring

theorem chain_mixed_det (p : Data ℝ) (b : ℝ × ℝ) (first : Rod ℝ)
    (mid : List (Corner ℝ)) (c : Corner ℝ) (tail : List (Corner ℝ))
    (hfirst : Axial first.toFrame) (hmid : ∀ s ∈ mid, axialCorner s) (hc : axialCorner c)
    (htail : ∀ s ∈ tail, axialCorner s) (hy : c.atY≠0) (ht : c.atY-p.h≠0) :
    let before := firstSteps p b first++mid
    spatialDet (mixed before c tail c.atY) =
      -spatialDet (relativeFrame c.left.toFrame c.right.toFrame)*
      (poleFactors (before++tail) c.atY)^2*pressure p b.1 (c.atY-p.h) := by
  dsimp only
  have ⟨low,det⟩ := backward_spatial mid c.atY hmid
  rw [mixed_det _ _ _ _ hc htail,backward_append,spatialDet_mul_left _ _ low,det,
    initial_spatial p b first hfirst,←pressure_eq p b.1 c.atY hy ht,poleFactors_append,
    poleFactors_append]
  simp only [firstSteps,poleFactors_cons,poleFactors_nil,mul_one,sub_zero]
  ring

/-- The exact defect, even off the symmetric moduli space, with unrestricted
primitive-vector frames and an arbitrary number of finite axes on either
side of this junction after the horizon. -/
theorem chain_corner_defect (p : Data ℝ) (b : ℝ × ℝ) (first : Rod ℝ)
    (mid : List (Corner ℝ)) (c : Corner ℝ) (tail : List (Corner ℝ))
    (hfirst : Axial first.toFrame) (hmid : ∀ s ∈ mid, axialCorner s) (hc : axialCorner c)
    (htail : ∀ s ∈ tail, axialCorner s) (hy : c.atY≠0) (ht : c.atY-p.h≠0)
    (hd : poleFactors ((firstSteps p b first++mid)++tail) c.atY≠0) :
    let before := firstSteps p b first++mid
    let g := relativeFrame c.left.toFrame c.right.toFrame 2 1
    let B := numerator (before++[c]) tail c.right c.atY
    let W := mixed before c tail c.atY
    (-2*leftResidue before c tail)*(2*rightResidue before c tail) =
      g^2*pressure p b.1 (c.atY-p.h)+g*W 2 2*(B 2 1-B 1 2)/(poleFactors (before++tail) c.atY)^2 := by
  dsimp only
  let before := firstSteps p b first++mid
  let W := mixed before c tail c.atY
  let X := relativeFrame c.left.toFrame c.right.toFrame
  let Y := relativeFrame c.right.toFrame c.left.toFrame
  let P := pressure p b.1 (c.atY-p.h)
  let D := poleFactors (before++tail) c.atY
  let A := numerator before (c::tail) c.left c.atY
  let B := numerator (before++[c]) tail c.right c.atY
  have raw : (-A 2 2)*(B 2 2) = X 2 1*Y 2 1*spatialDet W+X 2 1*W 2 2*(B 2 1-B 1 2) :=
    endpoint_skew_identity before c tail hc
  have det : spatialDet W= -spatialDet X*D^2*P := chain_mixed_det p b first mid c tail hfirst hmid hc htail hy ht
  have co : spatialDet X*Y 2 1= -X 2 1 := relative_cofactor _ _ hc.1 hc.2
  rw [det] at raw
  change (-2*(A 2 2/(2*D)))*(2*(B 2 2/(2*D))) =
    (X 2 1)^2*P+X 2 1*W 2 2*(B 2 1-B 1 2)/D^2
  have nz : D≠0 := hd
  field_simp [nz]
  linear_combination raw - (X 2 1*D^2*P)*co

theorem chain_corner_product (p : Data ℝ) (b : ℝ × ℝ) (first : Rod ℝ)
    (mid : List (Corner ℝ)) (c : Corner ℝ) (tail : List (Corner ℝ))
    (hfirst : Axial first.toFrame) (hmid : ∀ s ∈ mid, axialCorner s) (hc : axialCorner c)
    (htail : ∀ s ∈ tail, axialCorner s) (hy : c.atY≠0) (ht : c.atY-p.h≠0)
    (hd : poleFactors ((firstSteps p b first++mid)++tail) c.atY≠0)
    (hs : let B := numerator ((firstSteps p b first++mid)++[c]) tail c.right c.atY
      B 2 1=B 1 2) :
    let before := firstSteps p b first++mid
    (-2*leftResidue before c tail)*(2*rightResidue before c tail) =
      (relativeFrame c.left.toFrame c.right.toFrame 2 1)^2*pressure p b.1 (c.atY-p.h) := by
  have e := chain_corner_defect p b first mid c tail hfirst hmid hc htail hy ht hd
  dsimp only at e hs ⊢
  simpa only [hs,sub_self,mul_zero,zero_div,add_zero] using e

#print axioms chain_corner_defect
#print axioms chain_corner_product
end
end VacuumBlackHoles.SameSide
