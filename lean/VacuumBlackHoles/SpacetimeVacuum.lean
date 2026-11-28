import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion
import Mathlib.Geometry.Manifold.VectorBundle.Hom
import Mathlib.LinearAlgebra.Trace
import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear
import Mathlib.Tactic

/-! # Five-dimensional Lorentz metrics and the vacuum equation -/

noncomputable section

open Bundle FiberBundle
open scoped Manifold ContDiff

namespace VacuumBlackHoles.Spacetime

/-- The five-dimensional real model of spacetime. -/
abbrev Model := Fin 5 → ℝ

/-- The model without boundary. -/
abbrev I := 𝓘(ℝ, Model)

variable (M : Type*) [TopologicalSpace M] [ChartedSpace Model M]

abbrev Field := (x : M) → TangentSpace I x
abbrev SmoothAt [IsManifold I ∞ M] (X : Field M) (x : M) : Prop :=
  ContMDiffAt I (I.prod I) ∞ (fun p ↦ (⟨p, X p⟩ : TangentBundle I M)) x
abbrev DiffAt [IsManifold I ∞ M] (X : Field M) (x : M) : Prop :=
  MDifferentiableAt I (I.prod I) (fun p ↦ (⟨p, X p⟩ : TangentBundle I M)) x

abbrev Connection [IsManifold I ∞ M] := CovariantDerivative I Model (TangentSpace I : M → Type _)

/-- The Minkowski pairing in an orthonormal basis, with time in slot zero. -/
def minkowski (v w : Model) : ℝ :=
  ∑ i, (if i = 0 then (-1 : ℝ) else 1) * v i * w i

/-- A smooth metric of signature (−,+,+,+,+). Smoothness is tested on local fields.
The individual linear isometries in the signature test need not vary smoothly. -/
structure LorentzMetric [IsManifold I ∞ M] where
  form (x : M) : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ
  smooth_pair {x : M} {Y Z : Field M} :
    SmoothAt M Y x → SmoothAt M Z x →
    ContMDiffAt I 𝓘(ℝ, ℝ) ∞ (fun p ↦ form p (Y p) (Z p)) x
  signature (x : M) : ∃ e : TangentSpace I x ≃ₗ[ℝ] Model,
    ∀ v w, form x v w = minkowski (e v) (e w)

variable {M} [IsManifold I ∞ M]

namespace LorentzMetric

theorem symmetric (g : LorentzMetric M) (x : M) (v w : TangentSpace I x) :
    g.form x v w = g.form x w v := by
  obtain ⟨e, he⟩ := g.signature x
  rw [he, he w v]
  unfold minkowski
  exact Finset.sum_congr rfl fun i _ ↦ by ring

theorem nondegenerate (g : LorentzMetric M) (x : M) (v : TangentSpace I x)
    (hv : ∀ w, g.form x v w = 0) : v = 0 := by
  obtain ⟨e, he⟩ := g.signature x
  apply e.injective
  rw [map_zero]
  ext i
  have h := hv (e.symm (Pi.single i 1))
  rw [he, e.apply_symm_apply] at h
  by_cases hi : i = 0 <;> simpa [minkowski, Pi.single_apply, mul_ite, hi] using h

/-- Lorentzian metric compatibility and torsion-freeness for the given connection. -/
structure IsLeviCivita (g : LorentzMetric M) (cov : Connection M) : Prop where
  torsion : cov.torsion = 0
  compatible {x : M} {Y Z : Field M} (hY : DiffAt M Y x) (hZ : DiffAt M Z x)
      (v : TangentSpace I x) :
    mfderiv I 𝓘(ℝ, ℝ) (fun p ↦ g.form p (Y p) (Z p)) x v =
      g.form x (cov Y x v) (Z x) + g.form x (Y x) (cov Z x v)

/-- The Lorentzian Levi-Civita connection is unique on differentiable fields,
including evaluation in arbitrary tangent directions. -/
theorem IsLeviCivita.unique {g : LorentzMetric M} {cov cov' : Connection M}
    (hc : g.IsLeviCivita cov) (hc' : g.IsLeviCivita cov') {x : M}
    {Y : Field M} (hY : DiffAt M Y x) (v : TangentSpace I x) : cov Y x v = cov' Y x v := by
  let D (X Y Z : Field M) :=
    g.form x (cov Y x (X x) - cov' Y x (X x)) (Z x)
  have swap (X Y Z : Field M) (hX : DiffAt M X x) (hY : DiffAt M Y x) :
      D X Y Z = D Y X Z := by
    have t := (cov.torsion_eq_zero_iff.mp hc.torsion hX hY).trans
      (cov'.torsion_eq_zero_iff.mp hc'.torsion hX hY).symm
    have t' : cov Y x (X x) - cov' Y x (X x) = cov X x (Y x) - cov' X x (Y x) := by
      calc
        _ = (cov Y x (X x) - cov X x (Y x)) + (cov X x (Y x) - cov' Y x (X x)) := by abel
        _ = _ := by rw [t]; abel
    exact congrArg (fun w ↦ g.form x w (Z x)) t'
  have skew (X Y Z : Field M) (hY : DiffAt M Y x) (hZ : DiffAt M Z x) :
      D X Y Z = -D X Z Y := by
    have h := (hc.compatible hY hZ (X x)).symm.trans (hc'.compatible hY hZ (X x))
    rw [g.symmetric x (Y x) (cov Z x (X x)), g.symmetric x (Y x) (cov' Z x (X x))] at h
    simp only [D, map_sub, sub_apply]
    exact (show ∀ a b c d : ℝ, a + b = c + d → a - c = -(b - d) by
      intro a b c d he
      linarith) _ _ _ _ h
  apply sub_eq_zero.mp
  apply g.nondegenerate
  intro w
  let X := extend Model v
  let Z := extend Model w
  have hX : DiffAt M X x := mdifferentiableAt_extend I Model v
  have hZ : DiffAt M Z x := mdifferentiableAt_extend I Model w
  have h : D X Y Z = -D X Y Z := calc
    D X Y Z = D Y X Z := swap X Y Z hX hY
    _ = -D Y Z X := skew Y X Z hX hZ
    _ = -D Z Y X := congrArg Neg.neg (swap Y Z X hY hZ)
    _ = - -D Z X Y := congrArg Neg.neg (skew Z Y X hY hX)
    _ = D Z X Y := neg_neg _
    _ = D X Z Y := swap Z X Y hZ hX
    _ = -D X Y Z := skew X Z Y hZ hY
  have hz : D X Y Z = 0 := by linarith
  simpa [D, X, Z] using hz

end LorentzMetric

/-- Argument order is chosen so that the last slot, X in R(X,Y)Z, can be traced directly. -/
abbrev Curvature (M : Type*) [TopologicalSpace M] [ChartedSpace Model M] :=
  (x : M) → TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] Module.End ℝ (TangentSpace I x)

/-- The curvature tensor represents the commutator of the actual covariant derivatives. -/
def IsCurvature (cov : Connection M) (R : Curvature M) : Prop :=
  ∀ {x : M} {X Y Z : Field M},
    SmoothAt M X x → SmoothAt M Y x → SmoothAt M Z x →
    R x (Y x) (Z x) (X x) =
      cov (fun p ↦ cov Z p (Y p)) x (X x) -
      cov (fun p ↦ cov Z p (X p)) x (Y x) -
      cov Z x (VectorField.mlieBracket I X Y x)

theorem IsCurvature.unique {cov : Connection M} {R S : Curvature M}
    (hR : IsCurvature cov R) (hS : IsCurvature cov S) : R = S := by
  funext x
  apply LinearMap.ext
  intro y
  apply LinearMap.ext
  intro z
  apply LinearMap.ext
  intro v
  have hv := contMDiffAt_extend (k := ∞) I Model v
  have hy := contMDiffAt_extend (k := ∞) I Model y
  have hz := contMDiffAt_extend (k := ∞) I Model z
  simpa using (hR hv hy hz).trans (hS hv hy hz).symm

/-- Intrinsic contraction of the curvature endomorphism. -/
def ricci (R : Curvature M) (x : M) (y z : TangentSpace I x) : ℝ :=
  LinearMap.trace ℝ _ (R x y z)

/-- The vacuum Einstein equation, with a smooth torsion-free metric connection and
curvature realized on all local smooth tests. -/
def LorentzMetric.IsVacuum (g : LorentzMetric M) : Prop :=
  ∃ cov : Connection M, CovariantDerivative.ContMDiffCovariantDerivative cov ∞ ∧ g.IsLeviCivita cov ∧
    ∃ R : Curvature M, IsCurvature cov R ∧ ∀ x y z, ricci R x y z = 0

/-- A flat metric satisfies the vacuum equation. -/
theorem LorentzMetric.isVacuum_of_flat (g : LorentzMetric M) (cov : Connection M)
    (hs : CovariantDerivative.ContMDiffCovariantDerivative cov ∞) (hg : g.IsLeviCivita cov)
    (h : IsCurvature cov 0) : g.IsVacuum := by
  exact ⟨cov, hs, hg, 0, h, fun x y z ↦ by simp [ricci]⟩

private theorem minkowski_bilinear : IsBilinearMap ℝ minkowski := by
  constructor <;> intros <;>
    simp only [minkowski, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      ← Finset.sum_add_distrib, Finset.mul_sum] <;>
    apply Finset.sum_congr rfl <;> intros <;> ring

/-- The constant Lorentz metric on real five-space. -/
def minkowskiMetric : LorentzMetric Model where
  form _ := minkowski_bilinear.toContinuousBilinearMap
  signature _ := ⟨LinearEquiv.refl ℝ _, fun _ _ ↦ rfl⟩
  smooth_pair {x Y Z} hY hZ := by
    have hY' := contMDiffAt_vectorSpace_iff_contDiffAt.mp hY
    have hZ' := contMDiffAt_vectorSpace_iff_contDiffAt.mp hZ
    apply ContDiffAt.contMDiffAt
    exact (minkowski_bilinear.toContinuousBilinearMap.contDiff.contDiffAt.comp x hY').clm_apply hZ'

private theorem flatField_differentiable {x : Model} {Y : Field Model} (h : DiffAt Model Y x) :
    DifferentiableAt ℝ (Y : Model → Model) x :=
  ((contMDiff_snd_tangentBundle_modelSpace Model I (n := 1)).contMDiffAt.mdifferentiableAt
    one_ne_zero |>.comp x h).differentiableAt

/-- The ordinary directional derivative as a connection on real five-space. -/
def flatConnection : Connection Model where
  toFun Y x := fderiv ℝ (Y : Model → Model) x
  isCovariantDerivativeOnUniv := {
    add := fun {Y Z x} hY hZ _ ↦ fderiv_add (flatField_differentiable hY) (flatField_differentiable hZ)
    leibniz := by
      intro Y f x hY hf _
      have h : mfderiv I 𝓘(ℝ, ℝ) f x = fderiv ℝ f x := mfderiv_eq_fderiv
      let Y' : Model → Model := Y
      have hY' : DifferentiableAt ℝ Y' x := flatField_differentiable hY
      exact (fderiv_smul hf.differentiableAt hY').trans
        (congrArg (fun l : Model →L[ℝ] ℝ ↦
          f x • fderiv ℝ Y' x + l.smulRight (Y' x)) h.symm) }

private theorem flatConnection_smooth : CovariantDerivative.ContMDiffCovariantDerivative
    flatConnection ∞ := by
  constructor
  constructor
  intro Y hY x _
  have hf : ContDiff ℝ ∞ (Y : Model → Model) := contMDiff_vectorSpace_iff_contDiff.mp
    (by simpa using contMDiffOn_univ.mp hY)
  rw [contMDiffWithinAt_univ]
  apply (contMDiffAt_hom_bundle _).mpr
  refine ⟨contMDiffAt_id, ?_⟩
  let deriv := fderiv ℝ (Y : Model → Model)
  have he (p : Model) : ContinuousLinearMap.inCoordinates Model (TangentSpace I)
      Model (TangentSpace I) x p x p (flatConnection Y p) = deriv p :=
    inCoordinates_tangent_bundle_core_model_space (I := I) (I' := I) x p x p (deriv p)
  exact (hf.fderiv_right (m := ∞) (by simp)).contDiffAt.contMDiffAt.congr_of_eventuallyEq
    (Filter.Eventually.of_forall he)

private theorem flat_lieBracket (X Y : Field Model) :
    VectorField.mlieBracket I X Y = VectorField.lieBracket ℝ (X : Model → Model) Y := by
  rw [← VectorField.mlieBracketWithin_univ, VectorField.mlieBracketWithin_eq_lieBracketWithin]
  exact VectorField.lieBracketWithin_univ

private theorem flatConnection_leviCivita : minkowskiMetric.IsLeviCivita flatConnection where
  torsion := by
    apply flatConnection.torsion_eq_zero_iff.mpr
    intro X Y x _ _
    rw [flat_lieBracket]
    rfl
  compatible {x Y Z} hY hZ v := by
    rw [mfderiv_eq_fderiv]
    change fderiv ℝ (fun p ↦ minkowski_bilinear.toContinuousBilinearMap (Y p) (Z p)) x v = _
    rw [minkowski_bilinear.toContinuousBilinearMap.fderiv_of_bilinear
      (flatField_differentiable hY) (flatField_differentiable hZ)]
    exact add_comm _ _

private theorem flatConnection_curvature : IsCurvature flatConnection 0 := by
  intro x X Y Z hX hY hZ
  rw [flat_lieBracket]
  have hx := flatField_differentiable (hX.mdifferentiableAt (by simp))
  have hy := flatField_differentiable (hY.mdifferentiableAt (by simp))
  have hz := contMDiffAt_vectorSpace_iff_contDiffAt.mp hZ
  have h := VectorField.fderiv_apply_lieBracket hz (by simp) hy hx
  change 0 = _ - _ - _
  change 0 = _ - _ - fderiv ℝ (Z : Model → Model) x (VectorField.lieBracket ℝ X Y x)
  rw [h]
  exact (sub_self _).symm

/-- Minkowski five-space realizes the smooth Lorentzian vacuum predicate. -/
theorem minkowskiMetric_isVacuum : minkowskiMetric.IsVacuum :=
  minkowskiMetric.isVacuum_of_flat flatConnection flatConnection_smooth
    flatConnection_leviCivita flatConnection_curvature

#print axioms LorentzMetric.symmetric
#print axioms LorentzMetric.nondegenerate
#print axioms LorentzMetric.IsLeviCivita.unique
#print axioms IsCurvature.unique
#print axioms LorentzMetric.isVacuum_of_flat
#print axioms minkowskiMetric_isVacuum

end VacuumBlackHoles.Spacetime
