import VacuumBlackHoles.SameSideCornerProducts
import VacuumBlackHoles.SameSideTransport

/-! The physical primitive-vector corner product for arbitrary length chains
from the original global spectral symmetry. -/
namespace VacuumBlackHoles.SameSide
noncomputable section
open Matrix
open scoped Matrix

def axisCross {R : Type*} [CommRing R] (a b : Frame R) : R :=
  a.inv 2 1*b.inv 2 2-a.inv 2 2*b.inv 2 1

theorem axisCross_sq {R : Type*} [CommRing R] (a b : Frame R) (ha : Axial a) (hb : Axial b) :
    (relativeFrame a b 2 1)^2=(axisCross a b)^2 := by
  let T := relativeFrame a b
  have restore : T*b.inv=a.inv := by simp only [T,relativeFrame,Matrix.mul_assoc,hb.basis_inv,Matrix.mul_one]
  have z : T 2 0=0 := (relative_lower _ _ ha hb).2
  have row (j : Fin 3) : a.inv 2 j=T 2 1*b.inv 1 j+T 2 2*b.inv 2 j := by
    have eq := congrArg (fun M : Mat R => M 2 j) restore.symm
    simpa only [Matrix.mul_apply,Fin.sum_univ_three,z,zero_mul,zero_add] using eq
  have det : axisCross a b=T 2 1*spatialDet b.inv := by
    rw [axisCross,row 1,row 2,spatialDet];ring
  rw [det,mul_pow,hb.inv_det,hb.determinant,mul_one]

theorem left_valid (b : ℝ × ℝ) : (leftRod b).toFrame.Valid := by
  simp [Frame.Valid,leftRod]

theorem horizon_valid (p : Data ℝ) : p.horizon.toFrame.Valid := by
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp [Data.horizon]

theorem initial_valid (p : Data ℝ) (b : ℝ × ℝ) (A : Rod ℝ) (h : Axial A.toFrame) :
    ∀ c ∈ firstSteps p b A, validCorner c := by
  intro c hc
  rcases (show c=⟨0,leftRod b,p.horizon⟩ ∨ c=⟨p.h,p.horizon,A⟩ by simpa [firstSteps] using hc) with rfl|rfl
  · exact ⟨left_valid _,horizon_valid _⟩
  · exact ⟨horizon_valid _,h.valid⟩

theorem corner_product_of_global_symmetry (p : Data ℝ) (b : ℝ × ℝ) (first : Rod ℝ)
    (mid : List (Corner ℝ)) (c : Corner ℝ) (tail : List (Corner ℝ))
    (hfirst : Axial first.toFrame) (hmid : ∀ s ∈ mid, axialCorner s) (hc : axialCorner c)
    (htail : ∀ s ∈ tail, axialCorner s) (hy : c.atY≠0) (ht : c.atY-p.h≠0)
    (hd : poleFactors ((firstSteps p b first++mid)++tail) c.atY≠0)
    (sym : ∀ y, (infinityForm*forwardProduct ((firstSteps p b first++mid)++c::tail) y).IsSymm) :
    let before := firstSteps p b first++mid
    (-2*leftResidue before c tail)*(2*rightResidue before c tail) =
      (axisCross c.left.toFrame c.right.toFrame)^2*pressure p b.1 (c.atY-p.h) := by
  let before := firstSteps p b first++mid
  have ok : ∀ k∈before++[c], validCorner k := by
    intro k hk
    rcases List.mem_append.mp hk with left|right
    · rcases List.mem_append.mp left with l|r
      · exact initial_valid p b first hfirst k l
      · exact ⟨(hmid k r).1.valid,(hmid k r).2.valid⟩
    · have eq : k=c := by simpa using right
      subst k
      exact ⟨hc.1.valid,hc.2.valid⟩
  have sy := numerator_symmetric (before++[c]) tail c.right c.atY ok
    (by simpa only [List.append_assoc,List.singleton_append,before] using sym)
  have sk := congrFun (congrFun sy.eq 1) 2
  have ep := chain_corner_product p b first mid c tail hfirst hmid hc htail hy ht hd sk
  simpa only [axisCross_sq _ _ hc.1 hc.2] using ep

#print axioms corner_product_of_global_symmetry
end
end VacuumBlackHoles.SameSide
