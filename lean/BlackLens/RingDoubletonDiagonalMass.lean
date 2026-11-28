import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The final two scalar mass comparisons for the small diagonal jump in
`notes/ring-split-diagonal-exclusion.md` and its arbitrary-list extension. -/
namespace BlackLens.RingDoubleton
noncomputable section

private theorem weight_mono {p p' t t' c c' : ℝ} (hp : 0≤p') (pp : p'≤p) (tt : t≤t') (th : t'≤1)
    (cc : c'≤c) (hc : 0≤c') : p'*(1-3*t'/5+c'*(1-t')) ≤ p*(1-3*t/5+c*(1-t)) := by
  have cp := hc.trans cc
  have n : 0≤1-t' := sub_nonneg.mpr th
  have gain := mul_le_mul cc (sub_le_sub_left tt 1) n cp
  have lhs : 0≤1-3*t'/5 + c'*(1-t') := by linarith only [th,mul_nonneg hc n]
  exact mul_le_mul pp (by linarith only [tt,gain]) lhs (hp.trans pp)

private def affine (t : ℝ) := 19/50+17*t/25

private theorem curve {t k c : ℝ} (lo : 9/50≤t) (hi : t<1/2) (kn : 0≤k)
    (left : 1<affine (9/50)*(1-3*(9/50)/5+k*(1-9/50))+c)
    (right : 1<affine (1/2)*(1-3*(1/2)/5+k*(1-1/2))+c) :
    1<affine t*(1-3*t/5+k*(1-t))+c := by
  let f := fun x => affine x*(1-3*x/5+k*(1-x))+c-1
  have identity : (1/2-9/50)*f t=(1/2-t)*f (9/50)+(t-9/50)*f (1/2)+
      (1/2-9/50)*(17/25)*(3/5+k)*(t-9/50)*(1/2-t) := by dsimp only [f,affine];ring
  have p : 0 < (1/2-t)*f (9/50) := mul_pos (sub_pos.mpr hi) (by dsimp only [f]; linarith only [left])
  have n : 0 ≤ (t-9/50)*f (1/2) := mul_nonneg (sub_nonneg.mpr lo) (by dsimp only [f]; linarith only [right])
  have prod : 0 ≤ (1/2-9/50)*(17/25)*(3/5+k)*(t-9/50)*(1/2-t) := by
    have t0 := sub_nonneg.mpr lo
    have t1 := sub_nonneg.mpr hi.le
    positivity
  have goal : 0<f t := by linarith only [identity,p,n,prod]
  dsimp only [f] at goal
  linarith only [goal]

private theorem lower_affine {t p : ℝ} (lo : 9/50≤t) (hi : t<1/2) (pmin : 1/2<p)
    (pressure : p*t+31/200 < p^2*(1-t^2)) : affine t<p := by
  have tn : 0≤t := by linarith
  have one : (3:ℝ)/4≤1-t^2 := by
    have sq := pow_le_pow_left₀ tn hi.le 2
    nlinarith only [sq]
  have fmin : 1/2<affine t := by dsimp [affine];linarith only [lo]
  have neg : (1-t^2)*(affine t)^2-t*affine t-31/200 < 0 := by
    let x := t-9/50
    have xn : 0≤x := sub_nonneg.mpr lo
    have tx : t=9/50+x := by dsimp only [x];ring
    apply neg_pos.mp
    rw [tx]; unfold affine; ring_nf; positivity
  by_contra! pr
  have bound := mul_le_mul one (show 1≤affine t+p by linarith only [pmin,fmin]) zero_le_one (by linarith : 0≤1-t^2)
  have a : 0≤(1-t^2)*(affine t+p)-t := by linarith only [bound,hi]
  have b := mul_nonneg (sub_nonneg.mpr pr) a
  nlinarith only [neg,pressure,b]

/-- The two linear lower estimates already exceed one, in each allowed
interval for the inverse first doubled residue. -/
theorem diagonal_comparisons {t p c : ℝ} (lo : 0<t) (hi : t<1/2) (pmin : 1/2<p)
    (cmin : 3/4≤c) (cscale : 1-1/(2*(1+25*t))≤c)
    (pressure : p*t+31/200<p^2*(1-t^2)) :
    1<p*(1-3*t/5+(1-t))+31/100 ∧
    1<p*(1-3*t/5+(c+1/8)*(1-t))+(13/28)*(31/100) := by
  have atStart {a : ℝ} (a0 : 0≤a) (at' : a≤t) : 1-1/(2*(1+25*a))≤c := by
    have mono := one_div_le_one_div_of_le (show 0<2*(1+25*a) by positivity)
      (show 2*(1+25*a)≤2*(1+25*t) by linarith only [at'])
    linarith only [cscale,mono]
  by_cases early : t≤9/50
  · have simpler (t' k : ℝ) (kt : 0≤k) (kC : k≤c+1/8) (tt : t≤t') (th : t'≤1)
        (constant : 1 < (1/2)*(1-3*t'/5+k*(1-t'))+(13/28)*(31/100)) :
        1<p*(1-3*t/5+(c+1/8)*(1-t))+(13/28)*(31/100) := by
      have m := weight_mono (by norm_num : (0:ℝ)≤1/2) pmin.le tt th kC kt
      linarith only [constant,m]
    constructor
    · have m := weight_mono (by norm_num : (0:ℝ)≤1/2) pmin.le early (by norm_num) (le_refl (1:ℝ)) zero_le_one
      linarith only [m]
    · by_cases a : t≤1/10
      · apply simpler (1/10) (3/4+1/8) (by norm_num) (by linarith only [cmin]) a <;> norm_num
      · by_cases b : t≤7/50
        · have start := atStart (a:=1/10) (by norm_num) (le_of_not_ge a)
          norm_num at start
          apply simpler (7/50) (6/7+1/8) (by norm_num) (by linarith only [start]) b <;> norm_num
        · have start := atStart (a:=7/50) (by norm_num) (le_of_not_ge b)
          norm_num at start
          apply simpler (9/50) (8/9+1/8) (by norm_num) (by linarith only [start]) early <;> norm_num
  · have late := (lt_of_not_ge early).le
    have high := lower_affine late hi pmin pressure
    have fpos : 0≤affine t := by dsimp [affine];linarith only [lo]
    have c9 := atStart (a:=9/50) (by norm_num) late
    norm_num at c9
    constructor
    · have slim := curve (k:=1) (c:=31/100) late hi zero_le_one (by norm_num [affine]) (by norm_num [affine])
      have m := weight_mono fpos high.le (le_refl t) (by linarith : t≤1) (le_refl (1:ℝ)) zero_le_one
      linarith only [slim,m]
    · have slim := curve (k:=9/10+1/8) (c:=(13/28)*(31/100)) late hi (by norm_num) (by norm_num [affine]) (by norm_num [affine])
      have m := weight_mono fpos high.le (le_refl t) (by linarith : t≤1)
        (show 9/10+1/8≤c+1/8 by linarith only [c9]) (by norm_num)
      linarith only [slim,m]

/-- The native diagonal mixed moment requires one of two mass allocations
to exceed the measured first spin. The pressure and both horizon budgets
place them strictly below it. -/
theorem diagonal_mass_impossible {t p c E E₀ V m N : ℝ}
    (lo : 0<t) (hi : t<1/2) (pmin : 1/2<p) (cmin : 3/4≤c)
    (cscale : 1-1/(2*(1+25*t))≤c) (pressure : p*t+31/200<p^2*(1-t^2))
    (opposite : 31/100<E) (initial : p*(1-t)<E₀) (second : p*(1-t)/4<V)
    (mass : p*Real.sqrt (1-t)<m) (vmax : V<1-E₀-E)
    (radical : 15*E/28+N < 1-c*E₀-V/2-13*E/28) (mixed : m<max V (15*E/28+N)) : False := by
  have root : 1-3*t/5≤Real.sqrt (1-t) := by
    apply (sq_le_sq₀ (by linarith) (Real.sqrt_nonneg _)).mp
    rw [Real.sq_sqrt (by linarith)]
    nlinarith only [mul_nonneg lo.le (sub_nonneg.mpr hi.le)]
  have lower := mul_le_mul_of_nonneg_left root (show 0≤p by linarith)
  obtain ⟨a,b⟩ := diagonal_comparisons lo hi pmin cmin cscale pressure
  have cc := mul_lt_mul_of_pos_left initial (show 0<c by linarith)
  rcases lt_max_iff.mp mixed with first|other
  · linarith only [a,lower,mass,initial,first,vmax,opposite]
  · linarith only [b,lower,mass,cc,second,other,radical,opposite]

/-- A positive interior pressure point in the affine-comparison regime. -/
theorem diagonal_pressure_control :
    let t : ℝ := 1/4
    let p : ℝ := 3/4
    let c : ℝ := 19/20
    0<t ∧ t<1/2 ∧ 1/2<p ∧ 3/4≤c ∧ 1-1/(2*(1+25*t))≤c ∧
      p*t+31/200<p^2*(1-t^2) := by norm_num

/-- A smaller pressure permits an allocation below the first linear bound. -/
theorem diagonal_low_pressure_control :
    let t : ℝ := 9/20
    let p : ℝ := 51/100
    let c : ℝ := 1
    0<t ∧ t<1/2 ∧ 1/2<p ∧ 3/4≤c ∧ 1-1/(2*(1+25*t))≤c ∧
      p^2*(1-t^2)<p*t+31/200 ∧ p*(1-3*t/5+(1-t))+31/100<1 := by norm_num

#print axioms diagonal_low_pressure_control
#print axioms diagonal_comparisons
#print axioms diagonal_mass_impossible
#print axioms diagonal_pressure_control
end
end BlackLens.RingDoubleton
