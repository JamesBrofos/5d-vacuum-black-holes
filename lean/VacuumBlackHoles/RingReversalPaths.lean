import VacuumBlackHoles.RingReversalFrames

/-! On each finite path the rod turns cancel at every interior vertex. -/
namespace VacuumBlackHoles.GeneralTransfer.Reversal
noncomputable section
open SameSide Matrix
open scoped Matrix

inductive Path (Z : ℝ) : Pair → Pair → Type
  | nil (a : Pair) : Path Z a a
  | cons {a b c : Pair} (z : ℝ) (tail : Path Z b c) : Path Z a c

namespace Path
variable {Z : ℝ} {a b c : Pair}

def old : {a b : Pair} → Path Z a b → List K
  | _,_,.nil _ => []
  | a,_,@cons _ _ b _ z p => ⟨z,a.old,b.old⟩ :: p.old

/-- Reflected corners in original order, so each cut can be recovered by
ordinary induction before reversing the list. -/
def back : {a b : Pair} → Path Z a b → List K
  | _,_,.nil _ => []
  | a,_,@cons _ _ b _ z p => ⟨Z-z,b.newRod,a.newRod⟩ :: p.back

def eps : {a b : Pair} → Path Z a b → ℝ
  | _,_,.nil _ => 1
  | _,_,.cons _ p => -p.eps

@[simp] theorem eps_ne (p : Path Z a b) : p.eps≠0 := by
  induction p with
  | nil => exact one_ne_zero
  | cons _ _ ih => exact neg_ne_zero.mpr ih

def append : {a b : Pair} → Path Z a b → Path Z b c → Path Z a c
  | _,_,.nil _,q => q
  | _,_,.cons z t,q => .cons z (append t q)
@[simp] theorem old_append (p : Path Z a b) (q : Path Z b c) : (p.append q).old=p.old++q.old := by
  induction p with
  | nil => rfl
  | cons z t ih => simp [append,old,ih]

@[simp] theorem back_append (p : Path Z a b) (q : Path Z b c) : (p.append q).back=p.back++q.back := by
  induction p with
  | nil => rfl
  | cons z t ih => simp [append,back,ih]

theorem factors (p : Path Z a b) (y : ℝ) :
    poleFactors p.back.reverse (Z-y)=p.eps*poleFactors p.old y := by
  induction p with
  | nil => simp [back,old,eps]
  | @cons a b c z t ih =>
    simp [back,old,eps,poleFactors_append,ih,poleFactors_cons,poleFactors_nil]
    ring

theorem edge_forward (a b : Pair) (z y : ℝ) :
    (⟨Z-z,b.newRod,a.newRod⟩ : K).forward (Z-y)=
      -(swap*b.H*(⟨z,a.old,b.old⟩ : K).backward y*a.H*swap) := by
  unfold Corner.forward Corner.backward
  change b.newRod.adj b.newRod.upper _ * a.newRod.block a.newRod.lower _=_
  rw [show Z-y-(Z-z)= -(y-z) by ring,b.adjUpper,a.blockLower]
  simp only [Matrix.neg_mul,Matrix.mul_assoc,cancel _ _ swap_sq]

theorem edge_backward (a b : Pair) (z y : ℝ) :
    (⟨Z-z,b.newRod,a.newRod⟩ : K).backward (Z-y)=
      -(swap*a.H*(⟨z,a.old,b.old⟩ : K).forward y*b.H*swap) := by
  unfold Corner.forward Corner.backward
  change a.newRod.adj a.newRod.lower _ * b.newRod.block b.newRod.upper _=_
  rw [show Z-y-(Z-z)= -(y-z) by ring,a.adjLower,b.blockUpper]
  simp only [Matrix.neg_mul,Matrix.mul_assoc,cancel _ _ swap_sq]

theorem products (p : Path Z a b) (y : ℝ) :
    forwardProduct p.back.reverse (Z-y) = p.eps • (swap*b.H*backwardProduct p.old y*a.H*swap) ∧
    backwardProduct p.back.reverse (Z-y) = p.eps • (swap*a.H*forwardProduct p.old y*b.H*swap) := by
  induction p with
  | nil a =>
    simp [back,old,eps,Matrix.mul_assoc,cancel _ _ a.sq]
  | @cons a b c z t ih =>
    obtain ⟨f,g⟩ := ih
    simp only [back,old,eps,List.reverse_cons,forward_append,backward_append,forward_cons,
      backward_cons,forward_nil,backward_nil,Matrix.one_mul,Matrix.mul_one,edge_forward,
      edge_backward,f,g]
    constructor <;> simp only [Matrix.smul_mul,Matrix.mul_smul,Matrix.neg_mul,Matrix.mul_neg,
      neg_smul,smul_neg,Matrix.mul_assoc,cancel _ _ swap_sq,
      cancel _ _ b.sq]

/-- Recover the two paths on the sides of any reflected corner, including
the empty exterior prefix/suffix. -/
theorem split (p : Path Z a b) (l : List K) (k : K) (r : List K)
    (cut : p.back=l++k::r) :
    ∃ i j : Pair, ∃ s : Path Z a i, ∃ t : Path Z j b, ∃ z : ℝ,
      k=⟨Z-z,j.newRod,i.newRod⟩ ∧ p.old=s.old++⟨z,i.old,j.old⟩::t.old ∧
      s.back=l ∧ t.back=r := by
  induction p generalizing l with
  | nil a => simp [back] at cut
  | @cons a b c z t ih =>
    cases l with
    | nil =>
      change _::_ = _::_ at cut
      obtain ⟨hk,hr⟩ := List.cons.inj cut
      exact ⟨a,b,.nil a,t,z,hk.symm,rfl,rfl,hr⟩
    | cons k' l =>
      change _::_ = _::_ at cut
      obtain ⟨hk,hr⟩ := List.cons.inj cut
      obtain ⟨i,j,s,u,z',hc,ho,hs,hu⟩ := ih l hr
      exact ⟨i,j,.cons z s,u,z',hc,by simp [old,ho],by simp [back,hk,hs],hu⟩

end Path
end
end VacuumBlackHoles.GeneralTransfer.Reversal
