import VacuumBlackHoles.SplitRingOrder
import VacuumBlackHoles.GeneralTransferFrameChange

/-! Invariance of the eight physical half-residues under independently
changing the orientations and complements on the two finite axes. -/
namespace VacuumBlackHoles.Split
noncomputable section
open SameSide Matrix GeneralTransfer
open scoped Matrix

def Order.finiteList (o : Order) := [o.rod .D,o.rod .H,o.rod .E]
def Order.earlier (o : Order) : FiniteRod → List GeneralTransfer.R
  | .D => [] | .H => [o.rod .D] | .E => [o.rod .D,o.rod .H]
def Order.later (o : Order) : FiniteRod → List GeneralTransfer.R
  | .D => [o.rod .H,o.rod .E] | .H => [o.rod .E] | .E => []

theorem Order.full_cut (o : Order) :
    o.after .L=junctions 0 (o.rod .L) (o.finiteList++[o.rod .R]) := by
  simp [after,node,atY,finiteList,junctions,Corner.hi,Corner.lo]

theorem Order.finite_cut (o : Order) (k : FiniteRod) :
    o.before k.rod=junctions 0 (o.rod .L) (o.earlier k++[o.rod k.rod]) ∧
    o.after k.rod=junctions (o.atY k.hi) (o.rod k.rod) (o.later k++[o.rod .R]) := by
  cases k <;> simp [before,after,node,atY,earlier,later,FiniteRod.hi,FiniteRod.rod,Corner.hi,
    Corner.lo,junctions]

structure Order.Corresponds (o p : Order) : Prop where
  left : o.rod .L=p.rod .L
  right : o.rod .R=p.rod .R
  middle : ∀ k : FiniteRod, FrameChange.Equivalent (o.rod k.rod) (p.rod k.rod)
  rows : ∀ k : FiniteRod, ∃ σ : ℝ, σ^2=1 ∧ ∀ j,(o.rod k.rod).inv 2 j=σ*(p.rod k.rod).inv 2 j

theorem Order.Corresponds.locations {o p : Order} (h : o.Corresponds p) (i : Corner) : o.atY i=p.atY i := by
  have d : (o.rod .D).length=(p.rod .D).length := (h.middle .D).length
  have e : (o.rod .E).length=(p.rod .E).length := (h.middle .E).length
  have H : (o.rod .H).length=(p.rod .H).length := (h.middle .H).length
  cases i <;> simp [Order.atY,d,e,H]

theorem Order.Corresponds.products {o p : Order} (h : o.Corresponds p) (y : ℝ) :
    forwardProduct (o.after .L) y=forwardProduct (p.after .L) y ∧
    backwardProduct (o.before .R) y=backwardProduct (p.before .R) y := by
  have links : List.Forall₂ FrameChange.Equivalent o.finiteList p.finiteList :=
    .cons (h.middle .D) (.cons (h.middle .H) (.cons (h.middle .E) .nil))
  change _ ∧ backwardProduct (o.after .L) y=backwardProduct (p.after .L) y
  rw [o.full_cut,p.full_cut,h.left,h.right]
  exact FrameChange.equal_products links 0 _ _ y

theorem Order.Corresponds.spectral {o p : Order} (h : o.Corresponds p) (y : ℝ) :
    o.spectral y=p.spectral y := congrArg (fun x => C*x) (h.products y).1

private theorem finite_diagonal {o p : Order} (h : o.Corresponds p) (k : FiniteRod) (y : ℝ) :
    o.diagonal k.rod y=p.diagonal k.rod y := by
  have earlier : List.Forall₂ FrameChange.Equivalent (o.earlier k) (p.earlier k) := by
    cases k with
    | D => exact .nil
    | H => exact .cons (h.middle .D) .nil
    | E => exact .cons (h.middle .D) (.cons (h.middle .H) .nil)
  have later : List.Forall₂ FrameChange.Equivalent (o.later k) (p.later k) := by
    cases k with
    | D => exact .cons (h.middle .H) (.cons (h.middle .E) .nil)
    | H => exact .cons (h.middle .E) .nil
    | E => exact .nil
  obtain ⟨σ,unit,row⟩ := h.rows k
  obtain ⟨before,after⟩ := o.finite_cut k
  obtain ⟨before',after'⟩ := p.finite_cut k
  rw [Order.diagonal,Order.diagonal,before,before',after,after',h.left,h.right,h.locations]
  exact FrameChange.equal_diagonal earlier later _ _ _ _ _ _ _ σ unit
    (h.middle k).source.1 (h.middle k).target.1 row

theorem Order.Corresponds.diagonal {o p : Order} (h : o.Corresponds p) (k : Rod) (y : ℝ) :
    o.diagonal k y=p.diagonal k y := by
  cases k with
  | D => exact finite_diagonal h .D y
  | H => exact finite_diagonal h .H y
  | E => exact finite_diagonal h .E y
  | L =>
    change numerator [] (o.after .L) (o.rod .L) y 2 2=numerator [] (p.after .L) (p.rod .L) y 2 2
    simp only [numerator,h.left,(h.products y).1]
  | R =>
    change numerator (o.before .R) [] (o.rod .R) y 2 2=numerator (p.before .R) [] (p.rod .R) y 2 2
    simp only [numerator,h.right,(h.products y).2]

theorem Order.Corresponds.residue {o p : Order} (h : o.Corresponds p) (k : Rod) (i : Corner) :
    o.r k i=p.r k i := by
  have other : o.other i=p.other i := by
    cases i <;> simp [Order.other,Order.before,Order.after,Corner.hi,Corner.lo,poleFactors,Order.node,h.locations]
  rw [Order.r,Order.r,other,h.diagonal,h.locations]

#print axioms Order.Corresponds.residue
end
end VacuumBlackHoles.Split
