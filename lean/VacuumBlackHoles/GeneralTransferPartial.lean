import VacuumBlackHoles.SameSideInterpolation
import Mathlib.Analysis.Polynomial.Basic
import Mathlib.Topology.Algebra.Polynomial

/-! For any raw polynomial numerator and any finite set of distinct simple
poles, the actual residue limits and the first inverse-power coefficient at
infinity determine the exact sum of signed residues. -/
namespace VacuumBlackHoles.GeneralTransfer
noncomputable section
open Polynomial Finset Filter SameSide
open scoped Topology

def fraction (s : Finset ℝ) (f : ℝ[X]) (y : ℝ) := f.eval y/(nodeProduct s).eval y

theorem nodal_nonzero (s : Finset ℝ) {y : ℝ} (hy : y∉s) : (nodeProduct s).eval y≠0 :=
  Lagrange.eval_nodal_not_at_node (v:=id) (fun _ hi eq => hy (eq ▸ hi))

theorem eventually_outside (s : Finset ℝ) : ∀ᶠ y in atTop,y∉s := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    filter_upwards [ih,eventually_gt_atTop a] with y absent gt
    simp [absent,gt.ne']

theorem ordinary_residue (s : Finset ℝ) (f : ℝ[X]) {z : ℝ} (hz : z∈s) :
    Tendsto (fun y => (y-z)*fraction s f y) (𝓝[≠] z)
      (𝓝 (nodeResidue s (fun y => f.eval y) z)) := by
  have nonzero : (nodeProduct (s.erase z)).eval z≠0 := nodal_nonzero _ (notMem_erase _ _)
  have cont := (f.continuousAt.div (nodeProduct (s.erase z)).continuousAt nonzero).continuousWithinAt
    (s:={z}ᶜ)
  have val : f.eval z/(nodeProduct (s.erase z)).eval z=nodeResidue s (fun y => f.eval y) z := by
    rw [nodeProduct,Lagrange.eval_nodal];rfl
  rw [←val]
  apply cont.tendsto.congr'
  filter_upwards [self_mem_nhdsWithin (s:={z}ᶜ)] with y hy
  have factor : (nodeProduct s).eval y=(y-z)*(nodeProduct (s.erase z)).eval y := by
    simp only [nodeProduct,Lagrange.eval_nodal,id_eq,Finset.mul_prod_erase _ _ hz]
  rw [fraction,factor]
  field_simp [sub_ne_zero.mpr (show y≠z from hy)]
  rfl

theorem partial_of_constant (s : Finset ℝ) (f : ℝ[X]) (c : ℝ)
    (constant : Tendsto (fraction s f) atTop (𝓝 c)) {y : ℝ} (hy : y∉s) :
    fraction s f y=c+∑z∈s,nodeResidue s (fun x => f.eval x) z/(y-z) := by
  let D := nodeProduct s
  have monic : D.Monic := Lagrange.nodal_monic
  have small : Tendsto (fun y => (f-C c*D).eval y/D.eval y) atTop (𝓝 0) := by
    have e := constant.sub (tendsto_const_nhds (x:=c))
    rw [sub_self] at e
    apply e.congr'
    filter_upwards [eventually_outside s] with x hx
    simp only [eval_sub,eval_mul,eval_C]
    change f.eval x/D.eval x-c=_
    have nz : D.eval x≠0 := nodal_nonzero s hx
    field_simp [nz]
  have degree := (div_tendsto_atTop_zero_iff_degree_lt _ _ monic.ne_zero).mp small
  rw [show D.degree=(s.card:WithBot ℕ) from Lagrange.degree_nodal ..] at degree
  exact simple_pole_quotient s f c y degree hy

theorem kernel_tendsto (z : ℝ) : Tendsto (fun y : ℝ => y/(y-z)) atTop (𝓝 1) := by
  have H := (X : ℝ[X]).div_tendsto_atTop_leadingCoeff_div_of_degree_eq (X-C z) (by simp)
  simpa using H

theorem sum_of_infinity (s : Finset ℝ) (f : ℝ[X]) (c m : ℝ)
    (constant : Tendsto (fraction s f) atTop (𝓝 c))
    (moment : Tendsto (fun y => y*(fraction s f y-c)) atTop (𝓝 m)) :
    (∑ z∈s,nodeResidue s (fun x => f.eval x) z)=m := by
  let w := nodeResidue s (fun x => f.eval x)
  have lim : Tendsto (fun y : ℝ => ∑z∈s,w z*(y/(y-z))) atTop (𝓝 (∑z∈s,w z)) :=
    tendsto_finsetSum _ (fun z _ => by simpa using (kernel_tendsto z).const_mul (w z))
  apply tendsto_nhds_unique lim
  apply moment.congr'
  filter_upwards [eventually_outside s] with y hy
  rw [partial_of_constant s f c constant hy,add_sub_cancel_left,Finset.mul_sum]
  exact Finset.sum_congr rfl (fun _ _ => by dsimp [w];ring)

#print axioms ordinary_residue
#print axioms sum_of_infinity
end
end VacuumBlackHoles.GeneralTransfer
