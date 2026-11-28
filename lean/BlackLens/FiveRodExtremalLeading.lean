import BlackLens.FiveRodExtremalBranches

/-! Leading coefficients of the eight endpoint residues, four symmetry pivots
and surviving balance gap on each of the two extremal chart branches. -/
namespace BlackLens.FiveRod.Extremal.Chart
noncomputable section
open Filter
open scoped Topology
set_option maxHeartbeats 0
set_option maxRecDepth 100000

inductive Reading where
  | leftPlus | horizonMinus | horizonPlus | innerMinus | innerPlus
  | outerMinus | outerPlus | rightMinus
  | leftPivot | horizonPivot | innerPivot | outerPivot | survivingGap
  deriving DecidableEq

instance : Fintype Reading :=
  ⟨{.leftPlus,.horizonMinus,.horizonPlus,.innerMinus,.innerPlus,.outerMinus,.outerPlus,
    .rightMinus,.leftPivot,.horizonPivot,.innerPivot,.outerPivot,.survivingGap},
    by intro r; cases r <;> decide⟩

namespace Reading
def observable (k : Surface) : Reading→Observable
  | .leftPlus => .leftPlus | .horizonMinus => .horizonMinus | .horizonPlus => .horizonPlus
  | .innerMinus => .innerMinus | .innerPlus => .innerPlus
  | .outerMinus => .outerMinus | .outerPlus => .outerPlus | .rightMinus => .rightMinus
  | .leftPivot => .leftPivot | .horizonPivot => .horizonPivot
  | .innerPivot => .innerPivot | .outerPivot => .outerPivot
  | .survivingGap => k.otherGap

def extra : Reading→ℕ
  | .horizonMinus => 2 | .survivingGap => 1 | _ => 0

def exponent : Reading→ℤ
  | .horizonMinus => 2 | .innerMinus => -2
  | .innerPlus | .outerMinus | .outerPlus | .rightMinus => -1
  | .innerPivot | .outerPivot => 1 | _ => 0

def coefficient : Reading→ℚ
  | .leftPlus => -1/2 | .horizonMinus => -3/2 | .horizonPlus => 1/2
  | .innerMinus => 1/6 | .innerPlus => -1/2
  | .outerMinus => 1/2 | .outerPlus => -1/2 | .rightMinus => 1/2
  | .leftPivot => 1 | .horizonPivot => -1 | .innerPivot => 1/4 | .outerPivot => 1
  | .survivingGap => 15/4

def leadingPolynomial (k : Surface) (r : Reading) : Expr :=
  let t := recentered k (observable k r)
  match r with
  | .horizonMinus => t.tail
  | .survivingGap => .a (.c t.linear) (.m .s t.tail)
  | _ => t.whole

theorem order (k : Surface) (r : Reading) :
    r.exponent=((numeratorOrder (observable k r)+r.extra : ℕ):ℤ)-
      (denominatorOrder (observable k r):ℤ) := by
  cases k <;> cases r <;> decide +kernel

theorem factored_numerator (k : Surface) (r : Reading) (a : Point ℝ) :
    (numerator (observable k r)).eval (Taylor.shifted center (firstJet k) a)=
      a.1^r.extra * (leadingPolynomial k r).eval a := by
  have expand := Taylor.expansion (numerator (observable k r)) center (firstJet k) a
  change _=((recentered k (observable k r)).constant:ℝ)+
    a.1*((recentered k (observable k r)).linear:ℝ)+
    a.1^2*(recentered k (observable k r)).tail.eval a at expand
  cases r
  case horizonMinus =>
    have eq : (recentered k .horizonMinus).constant=0 ∧ (recentered k .horizonMinus).linear=0 := by
      cases k <;> decide +kernel
    simpa only [observable,eq.1,eq.2,Rat.cast_zero,mul_zero,zero_add,extra,leadingPolynomial] using expand
  case survivingGap =>
    have eq : (recentered k k.otherGap).constant=0 := by cases k <;> decide +kernel
    simp only [observable,eq,Rat.cast_zero,zero_add] at expand
    simp only [observable] at ⊢
    rw [expand]
    dsimp [extra,leadingPolynomial,observable,Expr.eval]
    ring
  all_goals
    simp only [extra,pow_zero,one_mul,leadingPolynomial,recentered,Taylor.whole_eval]

theorem leading_at_center (k : Surface) (r : Reading) :
    (leadingPolynomial k r).eval ((0:ℚ),secondJet k) /
      (denominator (observable k r)).eval ((0:ℚ),center)=r.coefficient := by
  cases k <;> cases r <;> decide +kernel

theorem denominator_at_center (k : Surface) (r : Reading) :
    (denominator (observable k r)).eval ((0:ℚ),center)≠0 := by
  cases k <;> cases r <;> decide +kernel

def unit (k : Surface) (r : Reading) (a : Point ℝ) : ℝ :=
  (leadingPolynomial k r).eval a /
    (denominator (observable k r)).eval (Taylor.shifted center (firstJet k) a)

end Reading

theorem shifted_tendsto {ι : Type*} {l : Filter ι} (k : Surface) {s : ι→ℝ} {y : ι→Vec ℝ}
    (hs : Tendsto s l (𝓝 0)) (hy : Tendsto y l (𝓝 (fun i => (secondJet k i:ℝ)))) :
    Tendsto (fun i => Taylor.shifted center (firstJet k) (s i,y i)) l
      (𝓝 (Expr.realPoint ((0:ℚ),center))) := by
  apply Tendsto.prodMk_nhds
  · simpa [Expr.realPoint,Taylor.shifted] using hs
  · apply tendsto_pi_nhds.mpr
    intro j
    have hj := tendsto_pi_nhds.mp hy j
    have hpow := (hs.pow 2).mul hj
    have hlin := hs.mul (tendsto_const_nhds (x:=(firstJet k j:ℝ)))
    simpa [Taylor.shifted,Expr.realPoint] using
      ((tendsto_const_nhds (x:=(center j:ℝ))).add hlin).add hpow

theorem Reading.unit_tendsto {ι : Type*} {l : Filter ι} (k : Surface) (r : Reading)
    {s : ι→ℝ} {y : ι→Vec ℝ} (hs : Tendsto s l (𝓝 0))
    (hy : Tendsto y l (𝓝 (fun i => (secondJet k i:ℝ)))) :
    Tendsto (fun i => Reading.unit k r (s i,y i)) l (𝓝 (r.coefficient:ℝ)) := by
  have raw : Tendsto (fun i => (s i,y i)) l (𝓝 (Expr.realPoint ((0:ℚ),secondJet k))) := by
    simpa [Expr.realPoint] using hs.prodMk_nhds hy
  have n := (Expr.continuous_eval (leadingPolynomial k r)).continuousAt.tendsto.comp raw
  have d := (Expr.continuous_eval (denominator (observable k r))).continuousAt.tendsto.comp
    (shifted_tendsto k hs hy)
  rw [Expr.cast_eval] at n d
  have den : (((denominator (observable k r)).eval ((0:ℚ),center):ℚ):ℝ)≠0 := by
    exact_mod_cast denominator_at_center k r
  have lim := n.div d den
  simpa only [unit,Function.comp_def,Pi.div_def,← Rat.cast_div,leading_at_center] using lim

#print axioms Reading.unit_tendsto
end
end BlackLens.FiveRod.Extremal.Chart
