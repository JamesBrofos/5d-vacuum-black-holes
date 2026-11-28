import VacuumBlackHoles.RingSplitPressureSectors

/-! The small-pressure contradiction using only the left exterior shifted
spin and its complete angular norm. -/

namespace VacuumBlackHoles.SplitPressure

theorem left_shift_cauchy {E L n A N : ℝ} (ep : 0 ≤ E) (ap : 0 ≤ A) (np : 0 ≤ N)
    (shift : (E-L*n)^2 ≤ A*N) : E^2 ≤ (L^2+N)*(n^2+A) := by
  let x := Real.sqrt A
  let y := Real.sqrt N
  have x2 : x^2=A := Real.sq_sqrt ap
  have y2 : y^2=N := Real.sq_sqrt np
  have xp : 0 ≤ x := Real.sqrt_nonneg _
  have yp : 0 ≤ y := Real.sqrt_nonneg _
  have prod : (x*y)^2=A*N := by rw [mul_pow,x2,y2]
  have bound : |E-L*n|≤x*y := by
    apply (sq_le_sq₀ (abs_nonneg _) (mul_nonneg xp yp)).mp
    simpa only [sq_abs,prod] using shift
  have reach : E ≤ L*n+x*y := by linarith only [le_abs_self (E-L*n),bound]
  have left := pow_le_pow_left₀ ep reach 2
  calc
    _ ≤ (L*n+x*y)^2 := left
    _ ≤ (L*n+x*y)^2+(L*x-n*y)^2 := le_add_of_nonneg_right (sq_nonneg _)
    _ = _ := by rw [←x2,←y2];ring

/-- Taking the absolute value of the two physical spin readings can only
decrease the discrepancy from a nonnegative time mass. -/
theorem absolute_shift_discrepancy {E b j : ℝ} (ep : 0 ≤ E) :
    (E - |b| * |j|)^2 ≤ (E-b*j)^2 := by
  rw [←abs_mul]
  have cross := mul_le_mul_of_nonneg_left (le_abs_self (b*j)) ep
  nlinarith only [cross,sq_abs (b*j)]

/-- Pressure alone controls the exterior time-square correction uniformly
up to the limiting endpoint where the opposite mass vanishes. -/
theorem left_pressure_allowance {g x B : ℝ} (gp : 0 < g) (xp : 0 ≤ x) (xs : x < 1/2)
    (bp : 0 < B) (regime : g ≤ 2/5) (price : B*(1-x)=g*((1+x)*g-x)) :
    (15/8)*B ≤ g-x^2 := by
  have x1 : 0 < 1-x := by linarith only [xs]
  have base : 0 < (1+x)*g-x := by
    have pos := mul_pos bp x1
    rw [price] at pos
    exact pos_of_mul_pos_right pos gp.le
  let aff := (1-x)*(g-x^2)-(3/4)*((1+x)*g-x)
  have good : 0 ≤ aff := by
    by_cases small : x ≤ 1/7
    · have w := mul_nonneg (show 0 ≤ 1-7*x by linarith only [small]) base.le
      have cert : 0 ≤ x*(1-x)*(1-x-x^2) := by
        have sq := pow_le_pow_left₀ xp xs.le 2
        apply mul_nonneg (mul_nonneg xp x1.le)
        linarith only [sq,xs]
      dsimp only [aff]
      apply (nonneg_of_mul_nonneg_right (a:=1+x) _ (by positivity))
      nlinarith only [w,cert]
    · have w := mul_nonneg (show 0 ≤ 7*x-1 by linarith only [lt_of_not_ge small]) (sub_nonneg.mpr regime)
      have c1 : 0 ≤ 1-2*x := by linarith only [xs]
      have cert := mul_nonneg c1 (show 0≤2+5*x*(1-2*x) by positivity)
      dsimp only [aff]
      nlinarith only [w,cert]
  have cmp := mul_le_mul_of_nonneg_right regime base.le
  apply (mul_le_mul_iff_right₀ x1).mp
  dsimp only [aff] at good
  nlinarith only [cmp,price,good]

theorem left_mass_allowance {g d p B M h u : ℝ} (gp : 0 < g) (dg : d ≤ g) (pg : g ≤ p)
    (up : 0 < u) (bp : 0 < B) (mp : 0 < M) (ms : M < 1/5) (mb : M < (20/19)*B)
    (hs : h ≤ d*u) (bs : B ≤ g^2) (endPressure : u*(1-M) < (1+u)*M^2)
    (regime : g ≤ 2/5) : M+h+u/p < (15/8)*B := by
  have m2 := pow_lt_pow_left₀ ms mp.le (by decide : (2:ℕ)≠0)
  have den : 19/25 ≤ 1-M-M^2 := by linarith only [ms,m2]
  have width : u < (25/19)*M^2 := by
    nlinarith only [mul_le_mul_of_nonneg_left den up.le,endPressure]
  have cap : u < (3/2)*B^2 := by
    have b2 := pow_lt_pow_left₀ mb mp.le (by decide : (2:ℕ)≠0)
    nlinarith only [width,b2,sq_nonneg B]
  have geom : h+u/p ≤ u*(g+1/g) := by
    have w := mul_le_mul_of_nonneg_right dg up.le
    have frac := div_le_div_of_nonneg_left up.le gp pg
    calc
      _ ≤ g*u+u/g := add_le_add (hs.trans w) frac
      _ = _ := by ring
  have pos : 0 < g+1/g := by positivity
  have cube : g^3+g < 1/2 := by
    have g3 := pow_le_pow_left₀ gp.le regime 3
    linarith only [g3,regime]
  have bSize : B*(g+1/g) < 1/2 := by
    calc
      _ ≤ g^2*(g+1/g) := mul_le_mul_of_nonneg_right bs pos.le
      _ = g^3+g := by field_simp
      _ < _ := cube
  have s := mul_lt_mul_of_pos_right cap pos
  have t := mul_lt_mul_of_pos_left bSize bp
  nlinarith only [mb,geom,s,t,bp]

#print axioms left_shift_cauchy
#print axioms absolute_shift_discrepancy
#print axioms left_pressure_allowance
#print axioms left_mass_allowance

/-- If the shifted time norm carries the stated debit, the left spin
strictly exceeds the entire exterior time mass. -/
theorem shifted_spin_surplus {E E₀ n d L N κ : ℝ}
    (ep : 0 < E) (es : E ≤ 1) (dp : 0 < d) (early : E₀ ≤ E)
    (kp : 0 ≤ κ) (ks : κ ≤ 1) (enough : 1-E+(1-κ) < E₀) (np : 0 ≤ n) (norm : 0 ≤ N)
    (shift : (E-L*n)^2 ≤ d*(E-E₀)*N) (cap : L^2+N ≤ 1-d*κ) : E < n := by
  have tail := sub_nonneg.mpr early
  have a := mul_nonneg dp.le tail
  have s := left_shift_cauchy ep.le a norm shift
  have nonneg := (add_nonneg (sq_nonneg L) norm).trans cap
  have e2 := pow_le_pow_left₀ ep.le es 2
  have debit : E-E₀ < κ*E^2 := by
    have a1 := mul_nonneg (sub_nonneg.mpr es) (sub_nonneg.mpr es)
    have a2 := mul_le_mul_of_nonneg_left e2 (sub_nonneg.mpr ks)
    nlinarith only [enough,a1,a2]
  by_contra! fail
  have n2 := pow_le_pow_left₀ np fail 2
  have charge := mul_le_mul_of_nonneg_right cap (add_nonneg (sq_nonneg n) a)
  have price := mul_le_mul_of_nonneg_left (add_le_add_left n2 (d*(E-E₀))) nonneg
  have rem := mul_nonneg (mul_nonneg (sq_nonneg d) kp) tail
  nlinarith only [s,charge,price,rem,mul_lt_mul_of_pos_left debit dp]

namespace Measurements

/-- The exterior time mass is strictly below its physical spin in the
small sector dictated by the first two native angular readings. -/
theorem left_spin_surplus (m : Measurements) (b : Bounds m) {L N : ℝ} (norm : 0 ≤ N)
    (shift : (m.E-L*m.j2)^2 ≤ m.d*(m.E-m.E0)*N)
    (cap : L^2+N ≤ 1-m.d*(1-m.x^2)+m.u*m.x) : m.E < m.j2 := by
  have f := outer_facts m b
  obtain ⟨regime,ms,_,mb,_⟩ := small_sector_charges m b
  have dp := b.lPos.trans b.lSmall
  have wp := b.hPos.trans b.hLess
  have pp : 0 < m.P := by linarith only [b.pLarge]
  have P1 : 0 < m.P-1 := by linarith only [b.pLarge]
  have gp : 0 < m.g := mul_pos dp P1
  have up : 0 < m.u := div_pos wp dp
  have xp : 0 < m.x := one_div_pos.mpr pp
  have xs : m.x < 1/2 := (div_lt_iff₀ pp).mpr (by linarith only [b.pLarge])
  have ppos : 0 < m.p := mul_pos dp pp
  have ep : 0 < m.E := (mul_pos (add_pos dp b.hPos) P1).trans_le (b.earlyLower.trans b.earlyUpper)
  have es : m.E ≤ 1 := by linarith only [b.energies,b.hPos,f.massPos]
  have bp : 0 < m.B := by linarith only [mb,f.massPos]
  have dg : m.d ≤ m.g := by
    dsimp only [g]
    nlinarith only [mul_nonneg dp.le (sub_nonneg.mpr b.pLarge.le)]
  have pg : m.g ≤ m.p := by dsimp only [g,p]; linarith only [dp]
  have bs : m.B ≤ m.g^2 := by
    dsimp only [B]
    nlinarith only [mul_nonneg dp.le (show 0 ≤ 1-2*m.g by linarith only [regime])]
  have hs : m.h ≤ m.d*m.u := by
    have wu : m.d*m.u=m.W := by dsimp only [u];field_simp
    rw [wu];exact b.hLess.le
  have source : m.B*(1-m.x)=m.g*((1+m.x)*m.g-m.x) := by
    dsimp only [B,g,x];field_simp;ring
  have geom := left_pressure_allowance gp xp.le xs bp regime.le source
  have mass := left_mass_allowance gp dg pg up bp f.massPos ms mb hs bs f.pressureRight regime.le
  let κ := 1-m.x^2-m.u/m.p
  have pos : 0 ≤ κ := by
    dsimp only [κ]
    linarith only [mass,geom,b.hPos,f.massPos,regime]
  have ks : κ ≤ 1 := by
    dsimp only [κ]
    linarith only [sq_nonneg m.x,div_nonneg up.le ppos.le]
  have initial : m.g < m.E0 := by
    dsimp only [g]
    nlinarith only [b.earlyLower,mul_pos b.hPos P1]
  have enough : 1-m.E+(1-κ)<m.E0 := by
    dsimp only [κ]
    linarith only [mass,geom,b.energies,initial]
  have relation : m.d/m.p=m.x := by dsimp only [p,x];field_simp
  have cost : L^2+N ≤ 1-m.d*κ := by
    dsimp only [κ]
    rw [show m.d*(1-m.x^2-m.u/m.p)=m.d*(1-m.x^2)-m.u*(m.d/m.p) by ring,relation]
    linarith only [cap]
  exact shifted_spin_surplus ep es dp b.earlyUpper pos ks enough b.spin2Nonneg norm shift cost

/-- All-count scalar closure using only the two original exterior shifted
rows. Neither a third exterior coefficient nor a horizon ceiling is needed. -/
theorem no_pressure_measurements_left (m : Measurements) (b : Bounds m) {L N : ℝ} (norm : 0 ≤ N)
    (shift : (m.E-L*m.j2)^2 ≤ m.d*(m.E-m.E0)*N)
    (cap : L^2+N ≤ 1-m.d*(1-m.x^2)+m.u*m.x) : False := by
  have f := outer_facts m b
  obtain ⟨_,_,_,mb,charge⟩ := small_sector_charges m b
  have surplus := left_spin_surplus m b norm shift cap
  have bp : 0 < m.B := by linarith only [mb,f.massPos]
  have factor : (15/14 : ℝ)*(20/19) < 65/48 := by norm_num
  have total := mul_lt_mul_of_pos_right factor bp
  linarith only [surplus,mb,charge,f.spinUpper,total]

#print axioms shifted_spin_surplus
#print axioms left_spin_surplus
#print axioms no_pressure_measurements_left

end Measurements

end VacuumBlackHoles.SplitPressure
