import BlackLens.FiveRodExtremalReadings
import BlackLens.FiveRodExtremalCalculus
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! Smoothness of the original matrix observables at positive-length data
when the ten physical parameters vary smoothly. -/
namespace BlackLens.FiveRod.Extremal.Chart
noncomputable section
open Matrix
open scoped Matrix
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def originalAt (n : ℝ) (o : Observable) (p : Data) : ℝ :=
  match o with
  | .leftTime => skew n p .LH 0 2
  | .horizon01 => skew n p .HD 0 1
  | .horizon02 => skew n p .HD 0 2
  | .inner02 => skew n p .DE 0 2
  | .leftDifference => skew n p .LH 0 2-skew n p .LH 1 2
  | .innerDifference => skew n p .DE 0 2-skew n p .DE 1 2
  | .innerBalance => innerGap n p
  | .outerBalance => outerGap n p
  | .leftPlus => residue n p .L .LH
  | .horizonMinus => residue n p .H .LH
  | .horizonPlus => residue n p .H .HD
  | .innerMinus => residue n p .D .HD
  | .innerPlus => residue n p .D .DE
  | .outerMinus => residue n p .E .DE
  | .outerPlus => residue n p .E .ER
  | .rightMinus => residue n p .R .ER
  | .leftPivot => polePivot n p .LH 2/other p .LH (endpoint p .LH)
  | .horizonPivot => polePivot n p .HD 0/other p .HD (endpoint p .HD)
  | .innerPivot => polePivot n p .DE 2/other p .DE (endpoint p .DE)
  | .outerPivot => polePivot n p .ER 2/other p .ER (endpoint p .ER)

theorem originalAt_one (o : Observable) (p : Data) : originalAt 1 o p=o.original p := by
  cases o <;> rfl

abbrev Smooth (z : Point ℝ) (f : Point ℝ→ℝ) := ContDiffAt ℝ 1 f z

structure SmoothData (P : Point ℝ→Data) (z : Point ℝ) : Prop where
  d : Smooth z (fun a => (P a).lamD)
  e : Smooth z (fun a => (P a).e)
  j1 : Smooth z (fun a => (P a).j1)
  j2 : Smooth z (fun a => (P a).j2)
  w1 : Smooth z (fun a => (P a).w1)
  w2 : Smooth z (fun a => (P a).w2)
  f0 : Smooth z (fun a => (P a).f0)
  f1 : Smooth z (fun a => (P a).f1)
  g0 : Smooth z (fun a => (P a).g0)
  g1 : Smooth z (fun a => (P a).g1)

namespace SmoothData
variable {P : Point ℝ→Data} {z : Point ℝ}

theorem horizon (h : SmoothData P z) : Smooth z (fun a => (P a).h) :=
  (contDiffAt_const.sub (h.w1.mul h.j1)).sub (h.w2.mul h.j2)

theorem endpoint' (h : SmoothData P z) (i : Corner) : Smooth z (fun a => endpoint (P a) i) := by
  cases i
  · exact contDiffAt_const
  · exact h.horizon
  · exact h.horizon.add h.d
  · exact (h.horizon.add h.d).add h.e

theorem other' (h : SmoothData P z) (i : Corner) : Smooth z (fun a => other (P a) i (endpoint (P a) i)) := by
  have h0 := h.endpoint' .LH
  have h1 := h.endpoint' .HD
  have h2 := h.endpoint' .DE
  have h3 := h.endpoint' .ER
  cases i <;> simp only [other] <;> unfold Smooth at * <;> fun_prop

private def MatSmooth (z : Point ℝ) (M : Point ℝ→Mat) : Prop := ∀ i j, Smooth z (fun x => M x i j)

private theorem MatSmooth.mul {A B : Point ℝ→Mat} (f : MatSmooth z A) (g : MatSmooth z B) :
    MatSmooth z (fun v => A v*B v) := by
  intro i j
  simp only [Matrix.mul_apply]
  apply ContDiffAt.sum
  exact fun k _ => (f i k).mul (g k j)

private theorem MatSmooth.neg {A : Point ℝ→Mat} (f : MatSmooth z A) :
    MatSmooth z (fun v => -A v) := fun i j => (f i j).neg

private theorem MatSmooth.transpose {A : Point ℝ→Mat} (f : MatSmooth z A) :
    MatSmooth z (fun v => (A v)ᵀ) := fun i j => f j i

private theorem constant (A : Mat) : MatSmooth z (fun _ => A) := fun _ _ => contDiffAt_const

private theorem basis' (h : SmoothData P z) (n : ℝ) (r : Rod) :
    MatSmooth z (fun a => basis n (P a) r) := by
  intro i j
  have h1 := h.w1.neg
  have h2 := h.w2.neg
  cases r <;> fin_cases i <;> fin_cases j <;> first
    | exact h1
    | exact h2
    | exact contDiffAt_const

private theorem basisInv' (h : SmoothData P z) (n : ℝ) (r : Rod) :
    MatSmooth z (fun a => basisInv n (P a) r) := by
  intro i j
  cases r <;> fin_cases i <;> fin_cases j <;> first
    | exact h.w1
    | exact h.w2
    | exact contDiffAt_const

private theorem left' (h : SmoothData P z) (i : Corner) :
    Smooth z (fun a => (leftPotential (P a) i).1) ∧
    Smooth z (fun a => (leftPotential (P a) i).2) := by
  cases i
  · exact ⟨(h.w2.sub h.f0).sub h.g0,((h.w2.neg.mul h.j1).sub h.f1).sub h.g1⟩
  · exact ⟨h.j1,h.j2⟩
  · exact ⟨h.f0,h.f1⟩
  · exact ⟨h.g0,h.g1⟩

private theorem right' (h : SmoothData P z) (n : ℝ) (i : Corner) :
    Smooth z (fun a => (rightPotential n (P a) i).1) ∧
    Smooth z (fun a => (rightPotential n (P a) i).2) := by
  cases i
  case ER =>
    exact ⟨(h.w1.neg.add (contDiffAt_const.mul h.f0)).add (contDiffAt_const.mul h.g0),
      ((h.w1.mul h.j2).sub (contDiffAt_const.mul (h.d.add (contDiffAt_const.mul h.f1)))).sub
        (contDiffAt_const.mul (h.e.add (contDiffAt_const.mul h.g1)))⟩
  all_goals exact ⟨contDiffAt_const,contDiffAt_const⟩

private theorem blocks (h : SmoothData P z) (n : ℝ) (r : Rod) (B : Point ℝ→ℝ×ℝ) (t : Point ℝ→ℝ)
    (b1 : Smooth z (fun a => (B a).1)) (b2 : Smooth z (fun a => (B a).2)) (ht : Smooth z t) :
    MatSmooth z (fun a => block n (P a) r (B a) (t a)) ∧
    MatSmooth z (fun a => adj n (P a) r (B a) (t a)) := by
  have m : MatSmooth z (fun a => FourRod.core (B a) (t a)) := by
    intro i j
    fin_cases i <;> fin_cases j <;> first | exact b1 | exact b2 | exact ht | exact contDiffAt_const
  have c : MatSmooth z (fun a => FourRod.adjCore (B a) (t a)) := by
    intro i j
    fin_cases i <;> fin_cases j <;> first | exact b1 | exact b2 | exact ht.neg | exact contDiffAt_const
  exact ⟨((h.basis' n r).mul m).mul (h.basisInv' n r),((h.basis' n r).mul c).mul (h.basisInv' n r)⟩

private theorem cleared' (h : SmoothData P z) (n : ℝ) (c : Corner) (x : Point ℝ→ℝ)
    (hx : Smooth z x) (rev : Bool) : MatSmooth z (fun a => cleared n (P a) c (x a) rev) := by
  have l := h.blocks n (lower c) _ _ (h.left' c).1 (h.left' c).2 (hx.sub (h.endpoint' c))
  have u := h.blocks n (upper c) _ _ (h.right' n c).1 (h.right' n c).2 (hx.sub (h.endpoint' c))
  cases rev
  · exact l.2.mul u.1
  · exact u.2.mul l.1

private theorem spectral' (h : SmoothData P z) (n : ℝ) (c : Corner) :
    MatSmooth z (fun a => spectralNumerator n (P a) (endpoint (P a) c)) := by
  have m (i : Corner) := h.cleared' n i _ (h.endpoint' c) false
  exact (constant FourRod.infinityMatrix).mul ((((m .LH).mul (m .HD)).mul (m .DE)).mul (m .ER))

private theorem numerator' (h : SmoothData P z) (n : ℝ) (r : Rod) (x : Point ℝ→ℝ) (hx : Smooth z x) :
    MatSmooth z (fun a => FiveRod.numerator n (P a) r (x a)) := by
  have f (i : Corner) := h.cleared' n i _ hx false
  have g (i : Corner) := h.cleared' n i _ hx true
  have m := constant (z:=z) FourRod.infinityMatrix
  apply MatSmooth.mul _ (h.basisInv' n r).transpose
  apply MatSmooth.mul (h.basisInv' n r)
  cases r
  · exact m.neg.mul ((((f .LH).mul (f .HD)).mul (f .DE)).mul (f .ER)).transpose
  · exact ((g .LH).mul m).neg.mul (((f .HD).mul (f .DE)).mul (f .ER)).transpose
  · exact (((g .HD).mul (g .LH)).mul m).neg.mul ((f .DE).mul (f .ER)).transpose
  · exact ((((g .DE).mul (g .HD)).mul (g .LH)).mul m).neg.mul (f .ER).transpose
  · exact (((((g .ER).mul (g .DE)).mul (g .HD)).mul (g .LH)).mul m).neg

theorem numerator_entry (h : SmoothData P z) (n : ℝ) (r : Rod) (x : Point ℝ→ℝ) (hx : Smooth z x)
    (i j : Fin 3) : Smooth z (fun a => FiveRod.numerator n (P a) r (x a) i j) :=
  h.numerator' n r x hx i j

theorem original_winding (h : SmoothData P z) (n : ℝ) (o : Observable)
    (hh : 0<(P z).h) (hd : 0<(P z).lamD) (he : 0<(P z).e) :
    Smooth z (fun a => originalAt n o (P a)) := by
  have den (i : Corner) := other_ne (P z) hh hd he i
  have sk (i : Corner) (a b : Fin 3) : Smooth z (fun v => skew n (P v) i a b) :=
    (((h.spectral' n i) a b).sub ((h.spectral' n i) b a)).div (h.other' i) (den i)
  have res (r : Rod) (i : Corner) : Smooth z (fun v => residue n (P v) r i) :=
    ((h.numerator' n r _ (h.endpoint' i)) 2 2).div (contDiffAt_const.mul (h.other' i))
      (mul_ne_zero (by norm_num) (den i))
  have piv (i : Corner) (j : Fin 3) := ((h.spectral' n i) j j).div (h.other' i) (den i)
  cases o
  · exact sk .LH 0 2
  · exact sk .HD 0 1
  · exact sk .HD 0 2
  · exact sk .DE 0 2
  · exact (sk .LH 0 2).sub (sk .LH 1 2)
  · exact (sk .DE 0 2).sub (sk .DE 1 2)
  · exact ((res .D .DE).add (res .E .DE)).neg
  · exact ((res .E .ER).add (res .R .ER)).neg
  · exact res .L .LH
  · exact res .H .LH
  · exact res .H .HD
  · exact res .D .HD
  · exact res .D .DE
  · exact res .E .DE
  · exact res .E .ER
  · exact res .R .ER
  · exact piv .LH 2
  · exact piv .HD 0
  · exact piv .DE 2
  · exact piv .ER 2

theorem original (h : SmoothData P z) (o : Observable)
    (hh : 0<(P z).h) (hd : 0<(P z).lamD) (he : 0<(P z).e) :
    Smooth z (fun a => o.original (P a)) := by
  simpa only [originalAt_one] using h.original_winding 1 o hh hd he

end SmoothData
#print axioms SmoothData.original
end
end BlackLens.FiveRod.Extremal.Chart
