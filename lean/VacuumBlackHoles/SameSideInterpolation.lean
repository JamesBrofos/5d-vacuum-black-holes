import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! Simple-pole residue sums and partial fractions at an arbitrary real
terminal point, in the normalization of the original transfer numerators. -/
namespace VacuumBlackHoles.SameSide
noncomputable section
open Polynomial Finset

def nodeProduct (s : Finset ℝ) : ℝ[X] := Lagrange.nodal s id

def nodeResidue (s : Finset ℝ) (f : ℝ → ℝ) (z : ℝ) :=
  f z/∏ x ∈ s.erase z, (z-x)

private theorem nodal_weight (s : Finset ℝ) (z : ℝ) :
    Lagrange.nodalWeight s id z=(∏ x ∈ s.erase z, (z-x))⁻¹ := by
  rw [Lagrange.nodalWeight_eq_eval_nodal_erase_inv,Lagrange.eval_nodal]
  rfl

private theorem basis_coeff (s : Finset ℝ) (z : ℝ) (hz : z∈s) :
    (Lagrange.basis s id z).coeff (s.card-1) =
      (∏ x ∈ s.erase z, (z-x))⁻¹ := by
  rw [←Lagrange.natDegree_basis Function.injective_id.injOn hz]
  exact Lagrange.leadingCoeff_basis Function.injective_id.injOn hz

/-- The sum of all simple-pole residues is the coefficient of degree n-1
when the numerator has degree strictly below the number n of nodes. -/
theorem simple_pole_sum (s : Finset ℝ) (f : ℝ[X]) (hf : f.degree<s.card) :
    (∑ z ∈ s,nodeResidue s (fun x => f.eval x) z)=f.coeff (s.card-1) := by
  have ev := congrArg (fun g : ℝ[X] => g.coeff (s.card-1))
    (Lagrange.eq_interpolate (v:=id) Function.injective_id.injOn hf)
  rw [Lagrange.interpolate_apply,Polynomial.finsetSum_coeff] at ev
  rw [ev]
  apply Finset.sum_congr rfl
  intro z hz
  simp [nodeResidue,basis_coeff s z hz,div_eq_mul_inv]

/-- An optional multiple of the common denominator changes only the
polynomial part of a scalar rational function. -/
theorem simple_pole_quotient (s : Finset ℝ) (f : ℝ[X]) (c y : ℝ)
    (hf : (f-C c*nodeProduct s).degree<s.card) (hy : y∉s) :
    f.eval y/(nodeProduct s).eval y =
      c+∑ z∈s,nodeResidue s (fun x => f.eval x) z/(y-z) := by
  let F := f-C c*nodeProduct s
  have ho (i : ℝ) (hi : i∈s) : y≠id i := by intro e;exact hy (e ▸ hi)
  have nz : (nodeProduct s).eval y≠0 := by
    rw [nodeProduct,Lagrange.eval_nodal]
    exact Finset.prod_ne_zero_iff.mpr (fun i hi => sub_ne_zero.mpr (ho i hi))
  have eq := Lagrange.eq_interpolate (v:=id) Function.injective_id.injOn hf
  change F=Lagrange.interpolate s id (fun z => F.eval z) at eq
  have e := congrArg (Polynomial.eval y) eq
  rw [Lagrange.eval_interpolate_not_at_node _ ho] at e
  have right : (∑ z∈s,Lagrange.nodalWeight s id z*(y-id z)⁻¹*F.eval z)=
      ∑ z∈s,nodeResidue s (fun x => f.eval x) z/(y-z) := by
    apply Finset.sum_congr rfl
    intro z hz
    have zero : (nodeProduct s).eval z=0 := Lagrange.eval_nodal_at_node (v:=id) hz
    simp [F,zero,nodal_weight,nodeResidue,div_eq_mul_inv]
    ring
  rw [right] at e
  change (f-C c*nodeProduct s).eval y=(nodeProduct s).eval y*_ at e
  simp only [eval_sub,eval_mul,eval_C] at e
  apply (div_eq_iff nz).2
  linear_combination e

#print axioms simple_pole_sum
#print axioms simple_pole_quotient
end
end VacuumBlackHoles.SameSide
