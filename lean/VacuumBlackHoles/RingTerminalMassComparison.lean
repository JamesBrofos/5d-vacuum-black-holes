import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The last ordinary shifted mass is incompatible with the terminal mixed
moment on a one-sided ring with additional axes. This scalar comparison is
uniform in the rod count and does not require a lower cutoff on any length. -/
namespace VacuumBlackHoles.Ring.TerminalMassComparison
noncomputable section

set_option maxRecDepth 12000
set_option maxHeartbeats 0

/-- The numerator of four times the positive-denominator discriminant gap
after adding (L/2)(m²−a) to the two necessary inequalities. -/
private def numerator (L u : ℝ) : ℝ :=
  let N := 1-u
  let A := N+L*(1+u)
  let J := L+(1-L)*u
  (2*N+2*L^2*J*u+L*N)*(2*A-L*J*u*(1+N^2)*A-L*N)-4*A*N

private theorem coordinate {t : ℝ} (hi : t<1) : t=(t/(1-t))/(1+t/(1-t)) := by
  field_simp [(sub_pos.mpr hi).ne']
  ring

/-- Substituting u=Lz gives a polynomial divisible by L². Its quotient has
96 positive Bernstein coefficients on the closed unit square. The following
kernel check computes the positive power coefficients on its orthant chart;
the second calculation includes the side z=1 omitted by that chart. -/
private theorem discriminant_pos {L u : ℝ} (lp : 0<L) (lh : L<1)
    (un : 0≤u) (ul : u≤L) : 0<numerator L u := by
  let x := L/(1-L)
  have xp : 0<x := div_pos lp (sub_pos.mpr lh)
  have x1 : 0<1+x := by linarith
  have lx : L=x/(1+x) := coordinate lh
  by_cases interior : u<L
  · let z := u/L
    have zh : z<1 := (div_lt_one lp).mpr interior
    have zn : 0≤z := div_nonneg un lp.le
    let y := z/(1-z)
    have yn : 0≤y := div_nonneg zn (sub_pos.mpr zh).le
    have y1 : 0<1+y := by linarith
    have zy : z=y/(1+y) := coordinate zh
    have uz : u=L*z := by dsimp [z]; field_simp
    rw [uz,zy,lx]
    unfold numerator
    dsimp only
    field_simp
    ring_nf
    positivity
  · have eq : u=L := le_antisymm ul (le_of_not_gt interior)
    rw [eq,lx]
    unfold numerator
    dsimp only
    field_simp
    ring_nf
    positivity

/-- Necessary upper mass and triangle bounds strictly reverse the native
weighted Cauchy inequality, even if the terminal mixed reading has either sign. -/
theorem weighted_mass_gap {L u m : ℝ} (lp : 0<L) (lh : L<1) (un : 0≤u)
    (ul : u≤L) (mass : m^2≤(1-u)/(1-u+L*(1+u))) :
    L*(L+(1-L)*u)*u*(1+(1-u)^2)/2 <
      (1-m)^2+L^2*(L+(1-L)*u)*u/(1-u)*m^2 := by
  let N := 1-u
  let A := N+L*(1+u)
  let J := L+(1-L)*u
  let a := N/A
  let s := L^2*J*u/N
  let d := L*J*u*(1+N^2)/2
  let U := 1+s+L/2
  let V := 1-d-L*a/2
  have np : 0<N := sub_pos.mpr (ul.trans_lt lh)
  have ap : 0<A := add_pos np (mul_pos lp (by linarith))
  have jp : 0<J := add_pos_of_pos_of_nonneg lp (mul_nonneg (sub_pos.mpr lh).le un)
  have sp : 0≤s := by dsimp only [s]; positivity
  have up : 0<U := by dsimp only [U]; linarith
  have id : 4*A*N*(U*V-1)=numerator L u := by
    change 4*A*N*((1+L^2*J*u/N+L/2)*(1-L*J*u*(1+N^2)/2-L*(N/A)/2)-1)=_
    unfold numerator
    change _=(2*N+2*L^2*J*u+L*N)*(2*A-L*J*u*(1+N^2)*A-L*N)-4*A*N
    field_simp
    ring
  have positive : 0<U*V-1 := by
    apply pos_of_mul_pos_right (a:=4*A*N) _ (by positivity)
    rw [id]
    exact discriminant_pos lp lh un ul
  change d<(1-m)^2+s*m^2
  change m^2≤a at mass
  by_contra! bad
  have extra := mul_nonpos_of_nonneg_of_nonpos (show 0≤L/2 by positivity) (sub_nonpos.mpr mass)
  have full : (1-m)^2+s*m^2-d+L/2*(m^2-a)≤0 := by linarith only [bad,extra]
  have completed : U*((1-m)^2+s*m^2-d+L/2*(m^2-a))=(U*m-1)^2+(U*V-1) := by
    dsimp only [U,V]
    ring
  have eno := mul_nonpos_of_nonneg_of_nonpos up.le full
  rw [completed] at eno
  linarith only [eno,positive,sq_nonneg (U*m-1)]

#print axioms weighted_mass_gap
end
end VacuumBlackHoles.Ring.TerminalMassComparison
