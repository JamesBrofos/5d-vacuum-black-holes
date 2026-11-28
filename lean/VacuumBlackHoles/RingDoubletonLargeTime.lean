import VacuumBlackHoles.RingDoubletonPolynomial
import Mathlib.Analysis.Real.Sqrt

/-! Scalar large-time obstruction for a smaller-pivot doubleton facing an
arbitrary opposite list. All additional ordinary time masses enter through
`R`, the sum used in `https://github.com/JamesBrofos/5d-vacuum-black-holes/blob/research-record/notes/ring-smaller-doubleton-classification.md`. -/
namespace VacuumBlackHoles.RingDoubleton
noncomputable section

/-- Elimination of the shared pressure fraction retains all other opposite
ordinary masses, even when an individual time reading vanishes. -/
theorem coupled_pressures {u v x y B R lam : ℝ} (up : 0<u) (vp : 0<v) (yn : 0≤y)
    (bn : 0≤B) (rn : 0≤R) (lamh : lam<1) (xs : x^2=B+R)
    (p : B+lam*(u+R)<v^2) (q : y^2+(1-lam)*v<u^2) :
    y<u ∧ (v-u^2+y^2)*x^2+u*y^2 < v^3+u^3-u*v := by
  have small : y^2<u^2 := by linarith only [q,mul_pos (sub_pos.mpr lamh) vp]
  have remainder : R*(u^2-y^2) ≤ x^2*(u^2-y^2) :=
    mul_le_mul_of_nonneg_right (by linarith only [xs,bn]) (sub_nonneg.mpr small.le)
  have left := mul_lt_mul_of_pos_left p vp
  have right := mul_lt_mul_of_pos_left q (add_pos_of_pos_of_nonneg up rn)
  have split := congrArg (fun t : ℝ => v*t) xs
  exact ⟨(sq_lt_sq₀ yn up.le).mp small,by nlinarith only [left,right,split,remainder]⟩

private theorem inner_larger {u v x y : ℝ} (up : 0<u) (lt : u<v) (span : u+v<1)
    (xn : 0≤x) (yn : 0≤y) (yc : y<u)
    (press : (v-u^2+y^2)*x^2+u*y^2 < v^3+u^3-u*v)
    (spin : (u-v)^2<(1-u-v)*(x+y)^2) : False := by
  have vp := up.trans lt
  have vl : v<1 := by linarith
  have u1 : u<1 := lt.trans vl
  have uu : u^2<u := by nlinarith only [mul_pos up (sub_pos.mpr u1)]
  have Apos : 0<v-u^2 := by linarith only [lt,uu]
  have xc : x<v := by
    by_contra! bigger
    have xv := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ vp.le bigger 2) Apos.le
    have one := mul_le_mul_of_nonneg_left lt.le (sq_nonneg u)
    have two := mul_le_mul_of_nonneg_left vl.le (mul_nonneg (sq_nonneg u) vp.le)
    have three := mul_lt_mul_of_pos_right (show 2*u<1 by linarith only [lt,span]) (mul_pos up vp)
    nlinarith only [press,xv,one,two,three,mul_nonneg (sq_nonneg y) (sq_nonneg x),mul_nonneg up.le (sq_nonneg y)]
  let r := u/v
  let k := x/v
  let q := y/u
  have rp : 0<r := div_pos up vp
  have rh : r<1 := (div_lt_one vp).mpr lt
  have kn : 0≤k := div_nonneg xn vp.le
  have kh : k<1 := (div_lt_one vp).mpr xc
  have qn : 0≤q := div_nonneg yn up.le
  have qh : q<1 := (div_lt_one up).mpr yc
  have ur : u=r*v := by dsimp only [r]; field_simp
  have xk : x=k*v := by dsimp only [k]; field_simp
  have yq : y=q*u := by dsimp only [q]; field_simp
  let C := (k+r*q)^2
  let D := C-(1-r)^2
  let H := (1+r)*C
  let A := 1-k^2+r^3*(1-q^2)
  let B := k^2*r^2*(1-q^2)
  have v2 := sq_pos_of_pos vp
  have start : v*H<D := by
    apply (mul_lt_mul_iff_left₀ v2).mp
    rw [yq,xk,ur] at spin
    dsimp only [H,D,C]
    linarith only [spin]
  have growth : r<v*A+v^2*B := by
    apply (mul_lt_mul_iff_left₀ v2).mp
    rw [yq,xk,ur] at press
    dsimp only [A,B]
    linarith only [press]
  have cpos : 0<C := by
    by_contra! z
    have eq : C=0 := le_antisymm z (sq_nonneg _)
    dsimp only [H,D] at start; rw [eq] at start
    linarith only [start,sq_nonneg (1-r)]
  have hpos : 0<H := mul_pos (by linarith) cpos
  have qsq : 0≤1-q^2 := by nlinarith only [mul_nonneg (sub_nonneg.mpr qh.le) (show 0≤1+q by linarith)]
  have ksq : 0≤1-k^2 := by nlinarith only [mul_nonneg (sub_nonneg.mpr kh.le) (show 0≤1+k by linarith)]
  have an : 0≤A := add_nonneg ksq (mul_nonneg (pow_nonneg rp.le _) qsq)
  have bn : 0≤B := mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) qsq
  have t1 := mul_le_mul_of_nonneg_right start.le (mul_nonneg hpos.le an)
  have t2 := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (mul_pos vp hpos).le start.le 2) bn
  have gr := mul_lt_mul_of_pos_right growth (sq_pos_of_pos hpos)
  have sign := inner_deficit_nonneg rp.le rh kn kh qn qh
  have form : innerDeficit r k q=r*H^2-D*H*A-D^2*B := by dsimp only [innerDeficit,H,D,C,A,B];ring
  rw [form] at sign
  linarith only [t1,t2,gr,sign]

private theorem terminal_small {u v y B R lam j : ℝ} (up : 0<u) (vp : 0<v) (span : u+v<1)
    (rsmall : v/u<7/10) (bn : 0≤B) (rn : 0≤R) (lamp : 0≤lam)
    (p : B+lam*(u+R)<v^2) (q : y^2+(1-lam)*v<u^2)
    (shift : u-j<u^2/4) (spin : (j-v)^2≤(1-u-v)*y^2) : False := by
  let r := v/u
  have ur : v=r*u := by dsimp only [r]; field_simp
  have rp : 0<r := div_pos vp up
  have uh : u<1 := by linarith
  have hS : 0<1-u-v := by linarith
  have ratio : r<7/10 := rsmall
  have yp : 0<u*(1-r-u/4) := mul_pos up (by linarith only [ratio,uh])
  have below : u*(1-r-u/4)<j-v := by rw [ur]; linarith only [shift]
  have gap := pow_lt_pow_left₀ below yp.le (by decide : 2≠0)
  have lamv : lam*u<v^2 := by linarith only [p,bn,mul_nonneg lamp rn]
  have lamp' := mul_lt_mul_of_pos_right lamv vp
  have ybound : u*y^2 < u^3-u*v+v^3 := by
    linarith only [mul_lt_mul_of_pos_left q up,lamp']
  have yr : y^2 < u*(u*(1+r^3)-r) := by
    apply (mul_lt_mul_iff_right₀ up).mp
    rw [ur] at ybound
    linarith only [ybound]
  have bound := mul_lt_mul_of_pos_left yr hS
  have bad : terminalDeficit u r<0 := by
    apply (mul_lt_mul_iff_right₀ up).mp
    unfold terminalDeficit
    rw [ur] at spin bound gap
    linarith only [bound,spin,gap]
  exact bad.not_ge (terminal_deficit_nonneg up.le uh rp.le rsmall)

private theorem terminal_close {u v x y : ℝ} (vp : 0<v) (vu : v<u) (span : u+v<1) (lower : 7/10≤v/u)
    (press : (v-u^2+y^2)*x^2+u*y^2 < v^3+u^3-u*v)
    (spin : (u-v)^2 < (1-u-v)*(x+y)^2) : False := by
  let r := v/u
  let S := 1-(1+r)*u
  let H := 1-r+r^2
  let A := r-u
  let D := v^3+u^3-u*v
  have up := vp.trans vu
  have rp : 0<r := div_pos vp up
  have rh : r<1 := (div_lt_one up).mpr vu
  have rl : (7:ℝ)/10≤r := lower
  have ur : v=r*u := by dsimp only [r]; field_simp
  have sp : 0<S := by dsimp only [S]; rw [ur] at span; linarith only [span]
  have uh : u<10/17 := by
    have mul := mul_le_mul_of_nonneg_right rl up.le
    rw [ur] at span
    linarith only [span,mul]
  have al : (1:ℝ)/9<A := by dsimp only [A];linarith only [rl,uh]
  have ap : 0<A := by linarith only [al]
  have Hp : (3:ℝ)/4≤H := by dsimp only [H]; nlinarith only [sq_nonneg (r-1/2)]
  have Hpos : 0<H := by linarith
  have ellipse : u*A*x^2+u*y^2<D := by
    change _<v^3+u^3-u*v
    rw [ur] at press ⊢; dsimp only [A]
    linarith only [press,mul_nonneg (sq_nonneg y) (sq_nonneg x)]
  have dpos : 0<D := lt_of_le_of_lt
    (add_nonneg (mul_nonneg (mul_nonneg up.le ap.le) (sq_nonneg _)) (mul_nonneg up.le (sq_nonneg _))) ellipse
  have rc : 0≤r^2+r-1 := by
    have rr := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤7/10) rl 2
    nlinarith only [rr,rl]
  have min : 1+r^3≤2*r := by nlinarith only [mul_nonneg (sub_nonneg.mpr rh.le) rc]
  have ul : 1/2<u := by
    by_contra! bad
    have m := mul_le_mul_of_nonneg_right bad (show 0≤1+r^3 by positivity)
    have n : u*(1+r^3)≤r := by linarith only [m,min]
    have sq := mul_le_mul_of_nonneg_left n (sq_nonneg u)
    dsimp only [D] at dpos; rw [ur] at dpos
    linarith only [dpos,sq]
  have dc : D=u^2*((1-r)^2-H*S) := by rw [show D=v^3+u^3-u*v from rfl,ur]; dsimp only [H,S]; ring
  have cs : A*(x+y)^2≤(1+A)*(A*x^2+y^2) := by nlinarith only [sq_nonneg (A*x-y)]
  have t0 := mul_lt_mul_of_pos_left spin (mul_pos up ap)
  have t1 := mul_le_mul_of_nonneg_left cs (mul_nonneg sp.le up.le)
  have t2 := mul_lt_mul_of_pos_left ellipse (mul_pos sp (show 0<1+A by linarith))
  rw [ur] at t0
  have main : u*A*(1-r)^2 < (1+A)*S*((1-r)^2-H*S) := by
    apply (mul_lt_mul_iff_left₀ (sq_pos_of_pos up)).mp
    rw [dc] at t2
    dsimp only [S] at t1 t2 ⊢
    linarith only [t0,t1,t2]
  have square : 4*H*S*((1-r)^2-H*S) ≤ (1-r)^4 := by
    nlinarith only [sq_nonneg ((1-r)^2-2*H*S)]
  have m := mul_lt_mul_of_pos_left main (show 0<4*H from by positivity)
  have n := mul_le_mul_of_nonneg_left square (show 0≤1+A by linarith)
  have reduced : 4*H*u*A < (1+A)*(1-r)^2 := by
    apply (mul_lt_mul_iff_left₀ (sq_pos_of_pos (sub_pos.mpr rh))).mp
    linarith only [m,n]
  have small := pow_le_pow_left₀ (sub_nonneg.mpr rh.le)
    (show 1-r≤3/10 by linarith only [rl]) 2
  have excess := mul_le_mul_of_nonneg_left small (show 0≤1+A by linarith)
  have grow := mul_le_mul (show (3:ℝ)≤4*H by linarith only [Hp]) ul.le (by norm_num : (0:ℝ)≤1/2) (by positivity : 0≤4*H)
  have strong := mul_le_mul_of_nonneg_right grow ap.le
  linarith only [reduced,excess,strong,al]

/-- The two native pressures, mass balance, and the shared-spin costs have
no solution in the doubleton's large-time regime, including silent nodes. -/
theorem large_time_impossible {u v x y B R lam j : ℝ} (up : 0<u) (vp : 0<v) (span : u+v<1)
    (xn : 0≤x) (yn : 0≤y) (bn : 0≤B) (rn : 0≤R) (lamp : 0≤lam) (lamh : lam<1)
    (xs : x^2=B+R) (p : B+lam*(u+R)<v^2) (q : y^2+(1-lam)*v<u^2)
    (gap : u≠v → (u-v)^2<(1-u-v)*(x+y)^2)
    (shift : u-j<u^2/4) (spin : (j-v)^2≤(1-u-v)*y^2) : False := by
  obtain ⟨small,press⟩ := coupled_pressures up vp yn bn rn lamh xs p q
  rcases lt_trichotomy u v with inner|eq|outer
  · exact inner_larger up inner span xn yn small press (gap inner.ne)
  · subst v
    have ud : 0≤u-u^2 := by nlinarith only [mul_nonneg up.le (show 0≤1-u by linarith only [span,up])]
    have neg := mul_neg_of_pos_of_neg (sq_pos_of_pos up) (show 2*u-1<0 by linarith only [span])
    linarith only [press,neg,mul_nonneg (add_nonneg ud (sq_nonneg y)) (sq_nonneg x),mul_nonneg up.le (sq_nonneg y)]
  · by_cases smallRatio : v/u<7/10
    · exact terminal_small up vp span smallRatio bn rn lamp p q shift spin
    · exact terminal_close vp outer span (le_of_not_gt smallRatio) press (gap outer.ne')

/-- Positive masses on both sides, including a nonempty opposite ordinary
remainder, realize the two pressures and the one-sided shifted estimate.
The common-spin gap inequality fails on these same rational readings. -/
theorem two_pressure_control :
    let u : ℝ := 1/8
    let v : ℝ := 2/3
    let x : ℝ := 1/8
    let y : ℝ := 1/16
    let B : ℝ := 1/128
    let R : ℝ := 1/128
    let lam : ℝ := 127/128
    let j := v
    0<u ∧ 0<v ∧ u+v<1 ∧ 0<x ∧ 0<y ∧ 0<B ∧ 0<R ∧ 0<lam ∧ lam<1 ∧
      x^2=B+R ∧ B+lam*(u+R)<v^2 ∧ y^2+(1-lam)*v<u^2 ∧
      u-j<u^2/4 ∧ (j-v)^2≤(1-u-v)*y^2 ∧
      (1-u-v)*(x+y)^2<(u-v)^2 := by norm_num

#print axioms two_pressure_control
#print axioms coupled_pressures
#print axioms large_time_impossible
end
end VacuumBlackHoles.RingDoubleton
