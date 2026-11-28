import Mathlib.Geometry.Manifold.Instances.Quotient
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Topology.Homotopy.Lifting

/-! The standard weighted cyclic quotient of the unit sphere in complex two-space. -/

noncomputable section

namespace VacuumBlackHoles.HorizonLens

abbrev Ambient := EuclideanSpace ℂ (Fin 2)
abbrev Sphere := Metric.sphere (0 : Ambient) 1

/-- The weight indexes the action on the common source sphere. -/
def Rotations (p : ℕ) (_q : ℤ) := ↥(rootsOfUnity p ℂ)

instance (p q) : CommGroup (Rotations p q) := inferInstanceAs (CommGroup (rootsOfUnity p ℂ))

instance (p q) [NeZero p] : Finite (Rotations p q) :=
  inferInstanceAs (Finite (rootsOfUnity p ℂ))

instance (p q) [NeZero p] : IsCyclic (Rotations p q) :=
  inferInstanceAs (IsCyclic (rootsOfUnity p ℂ))

theorem card_rotations (p q) [NeZero p] : Nat.card (Rotations p q) = p :=
  Complex.card_rootsOfUnity p

/-- The complex unit specifying the rotation of the first coordinate. -/
def root {p q} (u : Rotations p q) : ℂˣ := u.val

private def phase {p q} (u : Rotations p q) (i : Fin 2) : ℂ :=
  (root u : ℂ) ^ (if i = 0 then (1 : ℤ) else q)

private theorem norm_phase {p q} [NeZero p] (u : Rotations p q) (i : Fin 2) :
    ‖phase u i‖ = 1 := by
  have h : ‖(root u : ℂ)‖ = 1 := Complex.norm_eq_one_of_mem_rootsOfUnity u.property
  rw [phase, norm_zpow, h, one_zpow]

/-- Rotation in the two complex coordinates by u and u^q. -/
def rotate {p q} [NeZero p] (u : Rotations p q) (x : Sphere) : Sphere :=
  ⟨WithLp.toLp 2 (fun i ↦ phase u i * x.val i), by
    have hx := mem_sphere_zero_iff_norm.mp x.property
    rw [mem_sphere_zero_iff_norm, ← hx, EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    simp [norm_phase]⟩

instance {p q} [NeZero p] : MulAction (Rotations p q) Sphere where
  smul := rotate
  one_smul x := by
    apply Subtype.ext
    ext i
    change ((1 : ℂ) ^ _ * x.val i) = x.val i
    simp
  mul_smul u v x := by
    apply Subtype.ext
    ext i
    change (((root u : ℂ) * (root v : ℂ)) ^ _ * x.val i) =
      (root u : ℂ) ^ _ * ((root v : ℂ) ^ _ * x.val i)
    rw [mul_zpow, mul_assoc]

theorem smul_zero_coordinate {p q} [NeZero p] (u : Rotations p q) (x : Sphere) :
    (u • x : Sphere).val 0 = (root u : ℂ) * x.val 0 := by
  change phase u 0 * _ = _
  simp [phase]

theorem smul_one_coordinate {p q} [NeZero p] (u : Rotations p q) (x : Sphere) :
    (u • x : Sphere).val 1 = (root u : ℂ) ^ q * x.val 1 := by
  change phase u 1 * _ = _
  simp [phase]

instance {p q} [NeZero p] : ContinuousConstSMul (Rotations p q) Sphere where
  continuous_const_smul u := by
    apply Continuous.subtype_mk
    apply (PiLp.continuous_toLp 2 _).comp
    apply continuous_pi
    intro i
    exact continuous_const.mul ((PiLp.continuous_apply 2 _ i).comp continuous_subtype_val)

private theorem root_eq_one {p q} (u : Rotations p q) (h : root u = 1) : u = 1 :=
  Subtype.ext h

theorem free {p q} [NeZero p] (hc : p.Coprime q.natAbs) :
    IsCancelSMul (Rotations p q) Sphere := by
  apply isCancelSMul_iff_eq_one_of_smul_eq.mpr
  intro u x h
  by_cases h₀ : x.val 0 = 0
  · have h₁ : x.val 1 ≠ 0 := by
      intro hz
      have hx : x.val = 0 := by
        ext i
        fin_cases i <;> assumption
      have hnorm := mem_sphere_zero_iff_norm.mp x.property
      simp [hx] at hnorm
    have heq := congrArg (fun y : Sphere ↦ y.val 1) h
    rw [smul_one_coordinate] at heq
    have hu : root u ^ q = 1 := by
      apply Units.ext
      simpa using mul_right_cancel₀ h₁ (heq.trans (one_mul _).symm)
    apply root_eq_one
    apply orderOf_eq_one_iff.mp
    have hp : orderOf (root u) ∣ p := orderOf_dvd_of_pow_eq_one u.property
    have hq : orderOf (root u) ∣ q.natAbs :=
      Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr (orderOf_dvd_iff_zpow_eq_one.mpr hu))
    exact Nat.dvd_one.mp (hc ▸ Nat.dvd_gcd hp hq)
  · have heq := congrArg (fun y : Sphere ↦ y.val 0) h
    rw [smul_zero_coordinate] at heq
    exact root_eq_one u (Units.ext (mul_right_cancel₀ h₀ (heq.trans (one_mul _).symm)))

/-- The lens space with weights (1,q), with the orbit-quotient topology. -/
abbrev Space (p : ℕ) (q : ℤ) [NeZero p] := Quotient (MulAction.orbitRel (Rotations p q) Sphere)

def projection (p : ℕ) (q : ℤ) [NeZero p] : Sphere → Space p q := Quotient.mk _

theorem projection_quotientCovering (p q) [NeZero p] (hc : p.Coprime q.natAbs) :
    IsQuotientCoveringMap (projection p q) (Rotations p q) := by
  let := free hc
  exact isQuotientCoveringMap_quotientMk_of_properlyDiscontinuousSMul

theorem projection_covering (p q) [NeZero p] (hc : p.Coprime q.natAbs) :
    IsCoveringMap (projection p q) :=
  (projection_quotientCovering p q hc).isCoveringMap

theorem fiber_card (p q) [NeZero p] (hc : p.Coprime q.natAbs) (x : Space p q) :
    Nat.card ((projection p q) ⁻¹' {x}) = p := by
  have h := projection_quotientCovering p q hc
  obtain ⟨y, hy⟩ := h.surjective x
  exact (Nat.card_congr (h.fiberEquivGroup ⟨y, hy⟩)).trans (card_rotations p q)

theorem ambient_finrank : Module.finrank ℝ Ambient = 4 := by
  rw [← Module.finrank_mul_finrank ℝ ℂ Ambient, Complex.finrank_real_complex]
  norm_num [Ambient]

theorem sphere_pathConnected : PathConnectedSpace Sphere := by
  apply isPathConnected_iff_pathConnectedSpace.mp
  apply isPathConnected_sphere _ _ (by norm_num)
  exact Module.one_lt_rank_of_one_lt_finrank (by norm_num [ambient_finrank])

theorem space_topology (p q) [NeZero p] :
    CompactSpace (Space p q) ∧ PathConnectedSpace (Space p q) ∧ T2Space (Space p q) := by
  let := sphere_pathConnected
  exact ⟨inferInstance, inferInstance, inferInstance⟩

/-- Charts from a covering sheet followed by stereographic projection in real dimension three. -/
@[instance_reducible] def quotientCharts (p q) [NeZero p] (hc : p.Coprime q.natAbs) :
    ChartedSpace (EuclideanSpace ℝ (Fin 3)) (Space p q) := by
  let : Fact (Module.finrank ℝ Ambient = 3 + 1) := ⟨ambient_finrank⟩
  let := free hc
  exact MulAction.instChartedSpaceQuotient

/-- Loops based at any quotient point realize all rotations as endpoints of lifts. -/
theorem fundamentalGroup_surjects (p q) [NeZero p] (hc : p.Coprime q.natAbs)
    (x : Space p q) :
    ∃ f : FundamentalGroup (Space p q) x →* (Rotations p q)ᵐᵒᵖ, Function.Surjective f := by
  let := sphere_pathConnected
  have h := projection_quotientCovering p q hc
  obtain ⟨y, hy⟩ := h.surjective x
  exact ⟨_, h.fundamentalGroupToMulOpposite_surjective ⟨y, hy⟩⟩

theorem not_simplyConnected (p q) [NeZero p] (hp : 2 ≤ p) (hc : p.Coprime q.natAbs) :
    ¬ SimplyConnectedSpace (Space p q) := by
  intro hsc
  obtain ⟨x⟩ := (inferInstance : Nonempty (Space p q))
  obtain ⟨f, hf⟩ := fundamentalGroup_surjects p q hc x
  have : Subsingleton (Rotations p q) := (MulOpposite.unop_surjective.comp hf).subsingleton
  have hcard := card_rotations p q
  rw [Nat.card_of_subsingleton (1 : Rotations p q)] at hcard
  omega

/-- The projection itself gives the degree-one homeomorphism. -/
def indexOneHomeomorph (q : ℤ) : Sphere ≃ₜ Space 1 q := by
  have h := (projection_quotientCovering 1 q (Nat.coprime_one_left _)).isOpenQuotientMap
  apply IsHomeomorph.homeomorph (projection 1 q)
  refine ⟨h.continuous, h.isOpenMap, ?_, h.surjective⟩
  intro x y e
  obtain ⟨g, hg⟩ := (Quotient.eq''.mp e : x ∈ MulAction.orbit (Rotations 1 q) y)
  have trivial : g = 1 := @Subsingleton.elim (rootsOfUnity 1 ℂ) _ g 1
  simpa [trivial] using hg.symm

#print axioms free
#print axioms projection_quotientCovering
#print axioms projection_covering
#print axioms fiber_card
#print axioms space_topology
#print axioms quotientCharts
#print axioms fundamentalGroup_surjects
#print axioms not_simplyConnected
#print axioms indexOneHomeomorph

end VacuumBlackHoles.HorizonLens
