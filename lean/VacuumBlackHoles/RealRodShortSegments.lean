import VacuumBlackHoles.RealRodPairing
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.Matrix.Normed

/-! Uniform control on shrinking characteristic segments. The coefficient is measured
after dividing the degenerating row by the **fixed** characteristic radius of the segment.
See `notes/real-rod-short-segments.md`. -/

namespace VacuumBlackHoles.GeneralTransfer.RealRodPairing

open Real Set Filter
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Uniform right-derivative control for a single divided characteristic segment. -/
structure ShortSegment (f : ℝ → E) (s B : ℝ) : Prop where
  continuous : ContinuousOn f (Icc 0 s)
  bound : ∃ df : ℝ → E, ∀ x ∈ Ico 0 s,
    HasDerivWithinAt f (df x) (Ici x) x ∧ ‖df x‖ ≤ B * ‖f x‖

/-- After controlling growth of the solution, a second Grönwall bound on its
increment gives an explicit error linear in the length. -/
theorem ShortSegment.increment {f : ℝ → E} {s B M : ℝ} (seg : ShortSegment f s B)
    (hs : 0 ≤ s) (hle : s ≤ 1) (hB : 0 ≤ B) (hM : ‖f 0‖ ≤ M) :
    ‖f s - f 0‖ ≤ (B * (M * exp B)) * s := by
  obtain ⟨df, hd⟩ := seg.bound
  have derivative := fun x hx => (hd x hx).1
  have grow : ∀ x ∈ Icc 0 s, ‖f x‖ ≤ M * exp B := by
    intro x hx
    have h := norm_le_gronwallBound_of_norm_deriv_right_le seg.continuous derivative hM
      (K := B) (ε := 0) (fun x hx => by simpa using (hd x hx).2) x hx
    rw [gronwallBound_ε0, sub_zero] at h
    exact h.trans (mul_le_mul_of_nonneg_left
      (exp_le_exp.mpr (by nlinarith [mul_nonneg hB (sub_nonneg.mpr (hx.2.trans hle))]))
      ((norm_nonneg _).trans hM))
  have h := norm_le_gronwallBound_of_norm_deriv_right_le
    (seg.continuous.sub (continuousOn_const (c := f 0)))
    (fun x hx => (derivative x hx).sub_const (f 0))
    (K := 0) (δ := 0) (ε := B * (M * exp B)) (by simp)
    (fun x hx => by simpa using ((hd x hx).2.trans
      (mul_le_mul_of_nonneg_left (grow x ⟨hx.1,hx.2.le⟩) hB)))
    s ⟨hs,le_rfl⟩
  simpa [gronwallBound_K0] using h

/-- Edge convergence and a length-independent Grönwall coefficient imply convergence
at the opposite endpoints of the shrinking segments. -/
theorem tendsto_shortSegment {f : ℝ → ℝ → E} {f₀ : E} {B : ℝ} (hB : 0 ≤ B)
    (edge : Tendsto (fun s => f s 0) (𝓝[>] (0 : ℝ)) (𝓝 f₀))
    (segments : ∀ᶠ s in 𝓝[>] (0 : ℝ), ShortSegment (f s) s B) :
    Tendsto (fun s => f s s) (𝓝[>] (0 : ℝ)) (𝓝 f₀) := by
  let M := ‖f₀‖ + 1
  have small : ∀ᶠ s in 𝓝[>] (0 : ℝ), ‖f s 0‖ ≤ M :=
    (edge.norm.eventually_le_const (show ‖f₀‖ < M by dsimp [M]; linarith))
  have hs : ∀ᶠ s in 𝓝[>] (0 : ℝ), s ≤ 1 :=
    ((tendsto_id.mono_left nhdsWithin_le_nhds).eventually_le_const zero_lt_one)
  have error : Tendsto (fun s => ‖f s s - f s 0‖) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    apply squeeze_zero' (Eventually.of_forall (fun s => norm_nonneg _))
    · filter_upwards [segments, small, hs, self_mem_nhdsWithin (s := Ioi (0 : ℝ))]
        with s hseg hs₀ hs₁ hpos
      exact hseg.increment hpos.le hs₁ hB hs₀
    · simpa using (tendsto_const_nhds (x := B * (M * exp B))).mul
        (tendsto_id.mono_left (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0))
  have diff := tendsto_zero_iff_norm_tendsto_zero.mpr error
  simpa using diff.add edge

/-- A bound on the actual linear coefficient implies the derivative estimate. -/
theorem ShortSegment.of_equation {f : ℝ → E} {s B : ℝ} (A : ℝ → E →L[ℝ] E)
    (h : ContinuousOn f (Icc 0 s))
    (ode : ∀ x ∈ Ico 0 s, HasDerivWithinAt f (A x (f x)) (Ici x) x)
    (bound : ∀ x ∈ Ico 0 s, ‖A x‖ ≤ B) : ShortSegment f s B :=
  ⟨h, fun x => A x (f x), fun x hx =>
    ⟨ode x hx, ((A x).le_opNorm _).trans (mul_le_mul_of_nonneg_right (bound x hx) (norm_nonneg _))⟩⟩

open scoped Matrix.Norms.Operator

/-- The positive frame starts on v=0, the negative frame on u=0. The fixed
factor s divides the last row all the way along each respective segment.
Their boundary traces and uniform differential estimates give the exact native
limits used by the singular pairing theorem. -/
theorem ScaledLimits.of_shortSegments {g : ℝ → M} {U V : ℝ → ℝ → M} {H : Block} {b : Column}
    {l r : List K} {a : R} {y B : ℝ} (hB : 0 ≤ B)
    (metric : Tendsto (fun s => scaledGram s (g s)) (𝓝[>] (0 : ℝ)) (𝓝 (gramLimit H)))
    (leftEdge : Tendsto (fun s => scaledFrame s (U s 0)) (𝓝[>] (0 : ℝ))
      (𝓝 (sheet 1 b * (a.inv * backward l y))))
    (rightEdge : Tendsto (fun s => scaledFrame s (V 0 s)) (𝓝[>] (0 : ℝ))
      (𝓝 (sheet (-1) b * (a.inv * forward r y))))
    (left : ∀ᶠ s in 𝓝[>] (0 : ℝ), ShortSegment (fun x => scaledFrame s (U s x)) s B)
    (right : ∀ᶠ s in 𝓝[>] (0 : ℝ), ShortSegment (fun x => scaledFrame s (V x s)) s B) :
    ScaledLimits g (fun s => U s s) (fun s => V s s) H b l r a y :=
  ⟨metric, tendsto_shortSegment hB leftEdge left, tendsto_shortSegment hB rightEdge right⟩

#print axioms tendsto_shortSegment

end VacuumBlackHoles.GeneralTransfer.RealRodPairing
