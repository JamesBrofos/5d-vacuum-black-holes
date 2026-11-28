import VacuumBlackHoles.RingAdmissibleData
import Mathlib.Tactic.NoncommRing

/-! Reversing a finite axial generator changes the signs of both adapted
potential pairs. Its physical matrix, its jump, and every diagonal residue
are invariant, independently of the complementary field. -/
namespace VacuumBlackHoles.GeneralTransfer.AxialOrientation
noncomputable section
open Matrix SameSide
open scoped Matrix

def signs : Fin 3→ℝ:=![1,1,-1]
def flipMatrix : M:=Matrix.diagonal signs

theorem flip_involutive : flipMatrix*flipMatrix=1 :=by
  ext i j;fin_cases i <;> fin_cases j <;> norm_num [flipMatrix,signs,Matrix.diagonal_mul]

def flip (a : R) : R:=⟨⟨a.basis*flipMatrix,flipMatrix*a.inv⟩,a.length,-a.lower,-a.upper⟩

theorem flip_row (a : R) (j : Fin 3) : (flip a).inv 2 j= -a.inv 2 j :=by simp [flip,flipMatrix,signs,Matrix.diagonal_mul]

private theorem conj_core (p : ℝ×ℝ) (y : ℝ) :
    flipMatrix*core (-p) y*flipMatrix=core p y ∧ flipMatrix*adjCore (-p) y*flipMatrix=adjCore p y :=by
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [Matrix.diagonal_mul,Matrix.mul_diagonal,flipMatrix,signs,core,adjCore]

theorem flip_blocks (a : R) (p : ℝ×ℝ) (y : ℝ) :
    (flip a).block (-p) y=a.block p y ∧ (flip a).adj (-p) y=a.adj p y :=by
  have wrap (A B : M) (eq : flipMatrix*A*flipMatrix=B) :
      (a.basis*flipMatrix)*A*(flipMatrix*a.inv)=a.basis*B*a.inv :=by
    rw [←eq];noncomm_ring
  exact ⟨wrap _ _ (conj_core p y).1,wrap _ _ (conj_core p y).2⟩

theorem flip_jump (a : R) : forwardJump (flip a)=forwardJump a :=by
  have c : flipMatrix*Chain.jumpCore (-a.upper) a.length*flipMatrix=Chain.jumpCore a.upper a.length :=by
    ext i j;fin_cases i <;> fin_cases j <;>
      simp [Matrix.diagonal_mul,Matrix.mul_diagonal,flipMatrix,signs,Chain.jumpCore]
  unfold forwardJump Chain.jump
  change -((a.basis*flipMatrix)*Chain.jumpCore (-a.upper) a.length*(flipMatrix*a.inv))=_
  rw [←c];noncomm_ring

theorem flip_normal (a : R) (h : Chain.NormalAxis a) : Chain.NormalAxis (flip a) :=by
  have signLow : lowerTimeZero flipMatrix:=by simp [lowerTimeZero,flipMatrix,Matrix.diagonal]
  have ub : upperTimeZero (a.basis*flipMatrix):=by simp [upperTimeZero,flipMatrix,Matrix.mul_diagonal,h.frame.basis_upper.1,h.frame.basis_upper.2]
  have ui : upperTimeZero (flipMatrix*a.inv):=by simp [upperTimeZero,flipMatrix,Matrix.diagonal_mul,h.frame.inv_upper.1,h.frame.inv_upper.2]
  have base : (flip a).basis*(flip a).inv=1:=by
    change (a.basis*flipMatrix)*(flipMatrix*a.inv)=_
    rw [Matrix.mul_assoc,←Matrix.mul_assoc flipMatrix flipMatrix,flip_involutive,Matrix.one_mul,h.frame.basis_inv]
  have inv : (flip a).inv*(flip a).basis=1:=by
    change (flipMatrix*a.inv)*(a.basis*flipMatrix)=_
    rw [Matrix.mul_assoc,←Matrix.mul_assoc a.inv a.basis,h.frame.inv_basis,Matrix.one_mul,flip_involutive]
  have det : spatialDet (flip a).basis= -spatialDet a.basis:=by
    simp [flip,spatialDet,flipMatrix,signs,Matrix.mul_diagonal];ring
  refine ⟨⟨lowerTimeZero_mul h.frame.basis_lower signLow,ub,
    lowerTimeZero_mul signLow h.frame.inv_lower,ui,base,inv,
    by rw [det,neg_sq];exact h.frame.determinant⟩,?_,?_,h.positive⟩
  · simp [flip,flipMatrix,signs,Matrix.mul_diagonal,h.time]
  · change -a.lower=(0,0);rw [h.gauge];simp

/-- This change of representation fixes both exterior rods and the horizon.
On a signed finite axis it is exactly the pure generator sign change. -/
def changeRod (a : R) : R:=if a.length≠0 ∧ a.inv 2 0=0 then flip a else a

theorem normal_change (a : R) (h : Chain.NormalAxis a) : changeRod a=flip a :=
  ite_eq_left ⟨h.positive.ne',h.frame.inv_lower.2⟩

theorem length_change (a : R) : (changeRod a).length=a.length:=by unfold changeRod;split <;> rfl

theorem changed_blocks (a : R) (y : ℝ) :
    (changeRod a).block (changeRod a).lower y=a.block a.lower y ∧
    (changeRod a).block (changeRod a).upper y=a.block a.upper y ∧
    (changeRod a).adj (changeRod a).lower y=a.adj a.lower y ∧
    (changeRod a).adj (changeRod a).upper y=a.adj a.upper y :=by
  unfold changeRod;split
  · exact ⟨(flip_blocks a _ y).1,(flip_blocks a _ y).1,(flip_blocks a _ y).2,(flip_blocks a _ y).2⟩
  · exact ⟨rfl,rfl,rfl,rfl⟩

def changeNode (k : K) : K:=⟨k.atY,changeRod k.left,changeRod k.right⟩

theorem products (ks : List K) (y : ℝ) :
    forwardProduct (ks.map changeNode) y=forwardProduct ks y ∧
    backwardProduct (ks.map changeNode) y=backwardProduct ks y :=by
  induction ks with
  | nil => exact ⟨rfl,rfl⟩
  | cons k ks ih =>
    have ef : (changeNode k).forward y=k.forward y:=by
      simp only [Corner.forward,changeNode]
      rw [(changed_blocks _ _).2.2.2,(changed_blocks _ _).1]
    have eb : (changeNode k).backward y=k.backward y:=by
      simp only [Corner.backward,changeNode]
      rw [(changed_blocks _ _).2.2.1,(changed_blocks _ _).2.1]
    simp [forward_cons,backward_cons,ef,eb,ih.1,ih.2]

theorem junction_map (y : ℝ) (a : R) (xs : List R) :
    junctions y (changeRod a) (xs.map changeRod)=(junctions y a xs).map changeNode :=by
  induction xs generalizing y a with
  | nil => rfl
  | cons b xs ih => simp [junctions,length_change,ih,changeNode]

theorem diagonal (l r : List K) (a : R) (y : ℝ) :
    numerator (l.map changeNode) (r.map changeNode) (changeRod a) y 2 2=numerator l r a y 2 2 :=by
  unfold numerator
  rw [(products l y).2,(products r y).1]
  unfold changeRod;split
  · change -(((flipMatrix*a.inv)*_*_*_*(flipMatrix*a.inv)ᵀ) 2 2)=_
    simp only [Matrix.transpose_mul,show flipMatrixᵀ=flipMatrix from Matrix.diagonal_transpose signs]
    have scale (A : M) : (flipMatrix*A*flipMatrix) 2 2=A 2 2:=by
      simp [flipMatrix,signs,Matrix.diagonal_mul,Matrix.mul_diagonal]
    simp only [Matrix.neg_apply]
    congr 1
    rw [show (flipMatrix*a.inv)*backwardProduct l y*infinityForm*(forwardProduct r y)ᵀ*(a.invᵀ*flipMatrix)=
      flipMatrix*(a.inv*backwardProduct l y*infinityForm*(forwardProduct r y)ᵀ*a.invᵀ)*flipMatrix by noncomm_ring,scale]

  · rfl

theorem residues (l : List K) (c : K) (r : List K) :
    leftResidue (l.map changeNode) (changeNode c) (r.map changeNode)=leftResidue l c r ∧
    rightResidue (l.map changeNode) (changeNode c) (r.map changeNode)=rightResidue l c r :=by
  have den : poleFactors (l.map changeNode++r.map changeNode) c.atY=poleFactors (l++r) c.atY:=by
    simp [poleFactors,List.map_map,Function.comp_def,changeNode]
  constructor
  · change numerator _ _ _ c.atY 2 2/(2*poleFactors _ c.atY)=_
    rw [den,show changeNode c::r.map changeNode=(c::r).map changeNode from rfl];exact congrArg (fun v:ℝ=>v/(2*poleFactors (l++r) c.atY)) (diagonal l (c::r) c.left _)
  · change numerator _ _ _ c.atY 2 2/(2*poleFactors _ c.atY)=_
    rw [den,show l.map changeNode++[changeNode c]=(l++[c]).map changeNode by simp];exact congrArg (fun v:ℝ=>v/(2*poleFactors (l++r) c.atY)) (diagonal (l++[c]) r c.right _)

#print axioms residues
end
end VacuumBlackHoles.GeneralTransfer.AxialOrientation
