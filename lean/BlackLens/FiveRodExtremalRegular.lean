import BlackLens.FiveRodExtremalSequences
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! Regularity of the seven recentered chart equations for perturbations
through small positive lengths. -/
namespace BlackLens.FiveRod.Extremal.Chart
noncomputable section
open Filter
open scoped Topology
set_option maxHeartbeats 0

theorem Expr.contDiff_eval (f : Expr) : ContDiff ℝ 1 (fun u : Point ℝ => f.eval u) := by
  induction f with
  | c => exact contDiff_const
  | s => exact contDiff_fst
  | x i => exact (contDiff_apply ℝ ℝ i).comp contDiff_snd
  | a f g hf hg => exact hf.add hg
  | m f g hf hg => exact hf.mul hg
  | p f n hf => exact hf.pow n

def vectorSystem (k : Surface) (a : Point ℝ) : Vec ℝ := fun i => (system k i).eval a

def partialJacobian (k : Surface) (a : Point ℝ) : Vec ℝ→L[ℝ]Vec ℝ :=
  (fderiv ℝ (vectorSystem k) a).comp (ContinuousLinearMap.inr ℝ ℝ (Vec ℝ))

theorem vector_strict (k : Surface) (a : Point ℝ) :
    HasStrictFDerivAt (vectorSystem k) (ContinuousLinearMap.pi (fun i => (system k i).slope a)) a :=
  hasStrictFDerivAt_pi.mpr (fun i => (system k i).strict a)

theorem partial_continuous (k : Surface) : Continuous (partialJacobian k) := by
  have h : ContDiff ℝ 1 (vectorSystem k) := contDiff_pi.mpr (fun i => (system k i).contDiff_eval)
  exact (h.continuous_fderiv (by decide)).clm_comp_const _

theorem eventually_invertible (k : Surface) :
    ∀ᶠ a in 𝓝 (Expr.realPoint ((0:ℚ),secondJet k)), (partialJacobian k a).IsInvertible := by
  apply (partial_continuous k).continuousAt.eventually
  apply ContinuousLinearMap.IsInvertible.eventually_nhds
  unfold partialJacobian
  rw [(vector_strict k _).hasFDerivAt.fderiv]
  exact partial_invertible _ _ (jacobianInverse k) ((system_jacobian k) ▸ jacobian_right k)
    ((system_jacobian k) ▸ jacobian_left k)

theorem partial_strict (k : Surface) (s : ℝ) (y : Vec ℝ) :
    HasStrictFDerivAt (fun v => vectorSystem k (s,v)) (partialJacobian k (s,y)) y := by
  have add : HasStrictFDerivAt (fun v : Vec ℝ => (s,v)) (ContinuousLinearMap.inr ℝ ℝ (Vec ℝ)) y := by
    exact (hasStrictFDerivAt_const (𝕜:=ℝ) (c:=s) y).prodMk (hasStrictFDerivAt_id y)
  have h := (vector_strict k (s,y)).comp y add
  simpa only [partialJacobian,(vector_strict k (s,y)).hasFDerivAt.fderiv] using h

#print axioms eventually_invertible
end
end BlackLens.FiveRod.Extremal.Chart
