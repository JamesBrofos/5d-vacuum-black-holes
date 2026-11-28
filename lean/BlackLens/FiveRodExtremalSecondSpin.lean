import BlackLens.FiveRodExtremalRegular
import BlackLens.FiveRodExtremalSmooth

/-! A second implicit function theorem at fixed positive length opens the
second spin while preserving the six original symmetry equations and one
original balance equation. -/
namespace BlackLens.FiveRod.Extremal
noncomputable section
open Filter
open scoped Topology
set_option maxHeartbeats 0
set_option maxRecDepth 100000

/-- Hold the physical horizon length fixed as the second angular momentum varies. -/
def Physical.spinning (q : Physical) (j₂ : ℝ) : Data :=
  ⟨⟨q.d,q.f,q.x,q.j,j₂,(1-q.h-q.v*j₂)/q.j,q.v⟩,q.e,q.g,q.t⟩

theorem Physical.spinning_zero (q : Physical) : q.spinning 0=q.data := by
  simp [spinning,Physical.data]

theorem Physical.spinning_h (q : Physical) (j₂ : ℝ) (hj : q.j≠0) : (q.spinning j₂).h=q.h := by
  simp [spinning,Data.h,lamH,hj]
  ring

namespace Chart

abbrev physical (k : Surface) (s : ℝ) (y : Vec ℝ) := physicalInput (input k (s,y))
abbrev spinAt (k : Surface) (s : ℝ) (y : Vec ℝ) (j₂ : ℝ) := (physical k s y).spinning j₂

theorem spin_smooth (k : Surface) (s : ℝ) (z : Point ℝ) (q₂ : Point ℝ→ℝ)
    (hq : Smooth z q₂) (hj : (physical k s z.2).j≠0) :
    SmoothData (fun v => spinAt k s v.2 (q₂ v)) z := by
  dsimp [physical,physicalInput,input,Taylor.shifted] at hj
  constructor <;> dsimp [spinAt,physical,Physical.spinning,physicalInput,input,Taylor.shifted] <;>
    unfold Smooth at * <;> fun_prop (disch := assumption)

theorem smooth_denominator (k : Surface) (s : ℝ) (z : Point ℝ) (o : Observable) :
    Smooth z (fun v => o.den (physical k s v.2)) := by
  cases o <;> dsimp [Observable.den,physical,physicalInput,input,Taylor.shifted] <;> unfold Smooth <;>
    fun_prop

theorem denominator_pos (o : Observable) (q : Physical)
    (hh : 0<q.h) (hd : 0<q.d) (he : 0<q.e) (hj : 0<q.j) : 0<o.den q := by
  cases o <;> dsimp [Observable.den] <;> positivity

/-- The original equations are scaled at fixed s so that their zero-spin
restriction is exactly the recentered system used at the extremal boundary. -/
def perturbedSystem (k : Surface) (s : ℝ) (z : Point ℝ) : Vec ℝ := fun i =>
  let o := k.obs i
  vectorSystem k (s,z.2) i+
    (o.original (spinAt k s z.2 z.1)-o.original (spinAt k s z.2 0))*
    (o.den (physical k s z.2)/s^(numeratorOrder o+2))

theorem perturbed_zero (k : Surface) (s : ℝ) (y : Vec ℝ) :
    perturbedSystem k s (0,y)=vectorSystem k (s,y) := by
  ext i
  simp [perturbedSystem]

theorem perturbed_smooth (k : Surface) {s : ℝ} {y : Vec ℝ} (hs : 0<s)
    (hb : 0<(input k (s,y)).2 6) (hj : 0<(physical k s y).j) :
    ContDiffAt ℝ 1 (perturbedSystem k s) (0,y) := by
  let v₀ : Point ℝ := (0,y)
  have hh : 0<(spinAt k s y 0).h := by rw [Physical.spinning_h _ _ hj.ne']; change 0<3*s^2; positivity
  have hd : 0<(spinAt k s y 0).lamD := by change 0<s^2; positivity
  have he : 0<(spinAt k s y 0).e := by change 0<(input k (s,y)).2 6*s^3; positivity
  have spin := spin_smooth k s v₀ Prod.fst contDiffAt_fst hj.ne'
  have base := spin_smooth k s v₀ (fun _ => 0) contDiffAt_const hj.ne'
  apply contDiffAt_pi.mpr
  intro i
  have h := (system k i).contDiff_eval.contDiffAt.comp v₀
    ((contDiffAt_const (c:=s)).prodMk (contDiffAt_snd : ContDiffAt ℝ 1 Prod.snd v₀))
  exact h.add (((spin.original (k.obs i) hh hd he).sub (base.original (k.obs i) hh hd he)).mul
    ((smooth_denominator k s v₀ (k.obs i)).div_const _))

/-- At positive lengths and positive first spin, vanishing of the perturbed
equations forces the seven unscaled original matrix equations. -/
theorem original_of_perturbed (k : Surface) {s : ℝ} {y : Vec ℝ} {j₂ : ℝ} (hs : 0<s)
    (hb : 0<(input k (s,y)).2 6) (hj : 0<(physical k s y).j)
    (eq : perturbedSystem k s (j₂,y)=0) (i : Fin 7) :
    (k.obs i).original (spinAt k s y j₂)=0 := by
  let u : Point ℝ := (s,y)
  let q := physical k s y
  let o := k.obs i
  have hh : 0<q.h := by change 0<3*s^2; positivity
  have hd : 0<q.d := by change 0<s^2; positivity
  have he : 0<q.e := by change 0<(input k (s,y)).2 6*s^3; positivity
  have dpos := denominator_pos o q hh hd he hj
  have hrow := Taylor.expansion (numerator o) center (firstJet k) u
  change (numerator o).eval (input k u)=((recentered k (k.obs i)).constant:ℝ)+
    s*((recentered k (k.obs i)).linear:ℝ)+s^2*vectorSystem k (s,y) i at hrow
  rw [(centered_rows k i).1,(centered_rows k i).2] at hrow
  simp only [Rat.cast_zero,mul_zero,zero_add] at hrow
  have raw := physical_fraction o q hh hd he hj
  have num := (cleared o (input k u)).1
  change o.num q=s^(numeratorOrder o)*(numerator o).eval (input k u) at num
  rw [num,hrow] at raw
  have d := congrFun eq i
  change vectorSystem k (s,y) i + (o.original (spinAt k s y j₂)-o.original (q.spinning 0))*
    (o.den q/s^(numeratorOrder o+2))=0 at d
  rw [Physical.spinning_zero,raw,pow_add] at d
  field_simp [hs.ne',dpos.ne'] at d
  have e : o.original (spinAt k s y j₂)*o.den q=0 := by linear_combination d
  exact (mul_eq_zero.mp e).resolve_right dpos.ne'

/-- The local curve in the second spin solves the actual equations after the
positive-length substitution. -/
theorem second_ift (k : Surface) {s : ℝ} {y : Vec ℝ} (hs : 0<s)
    (hb : 0<(input k (s,y)).2 6) (hj : 0<(physical k s y).j)
    (invertible : (partialJacobian k (s,y)).IsInvertible) (zero : vectorSystem k (s,y)=0) :
    ∃ curve : ℝ→Vec ℝ, Tendsto curve (𝓝 0) (𝓝 y) ∧
      ∀ᶠ a in 𝓝 0, perturbedSystem k s (a,curve a)=0 := by
  let u : Point ℝ := (0,y)
  have hd := (perturbed_smooth k hs hb hj).hasStrictFDerivAt (by decide)
  have dh := hd.comp y (ContinuousLinearMap.inr ℝ ℝ (Vec ℝ)).hasStrictFDerivAt
  have b : HasStrictFDerivAt (fun v => perturbedSystem k s (0,v)) (partialJacobian k (s,y)) y := by
    simp only [perturbed_zero]
    exact partial_strict k s y
  have same := dh.hasFDerivAt.unique b.hasFDerivAt
  have ok := same ▸ invertible
  let curve := hd.implicitFunctionOfProdDomain ok
  refine ⟨curve,hd.tendsto_implicitFunctionOfProdDomain ok,?_⟩
  have rows := hd.eventually_apply_implicitFunctionOfProdDomain ok
  simpa only [perturbed_zero,zero] using rows

#print axioms second_ift
#print axioms original_of_perturbed
end Chart
end
end BlackLens.FiveRod.Extremal
