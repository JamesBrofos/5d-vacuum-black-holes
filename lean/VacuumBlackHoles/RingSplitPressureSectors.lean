import VacuumBlackHoles.RingSplitPressureSpinScalars

/-! The two scalar pressure ranges for the all-count split-ring exclusion. -/

namespace VacuumBlackHoles.SplitPressure
noncomputable section

/-- Native exterior measurements in increasing left coordinates.
Here `l` is the distance from the second ordinary corner to the horizon,
`W` the distance from the lower horizon endpoint to the right outer corner,
and the three measured spin quantities are absolute values. -/
structure Measurements where
  d : ℝ
  l : ℝ
  h : ℝ
  W : ℝ
  P : ℝ
  r : ℝ
  q : ℝ
  alpha : ℝ
  j : ℝ
  j2 : ℝ
  E : ℝ
  M : ℝ
  E0 : ℝ

namespace Measurements

def x (m : Measurements) : ℝ := 1/m.P
def p (m : Measurements) : ℝ := m.d*m.P
def g (m : Measurements) : ℝ := m.d*(m.P-1)
def G (m : Measurements) : ℝ := m.l*(m.r-1)
def k (m : Measurements) : ℝ := m.W*m.q
def B (m : Measurements) : ℝ := m.g^2+m.d*(2*m.g-1)
def t (m : Measurements) : ℝ := m.l/m.d
def a (m : Measurements) : ℝ := (m.d-m.l)/m.d
def u (m : Measurements) : ℝ := m.W/m.d
def y (m : Measurements) : ℝ := m.W/(m.l+m.W)

/-- Undivided signed moment bounds from the two exteriors and the first
two smaller-side ordinary corners. `secondSpin` is the consequence of the
second finite generator furnished by `second_axis_spin_deficit`. -/
structure Bounds (m : Measurements) : Prop where
  lPos : 0 < m.l
  lSmall : m.l < m.d
  hPos : 0 < m.h
  hLess : m.h < m.W
  WLess : m.W < m.d
  pLarge : 2 < m.P
  rLarge : 1 < m.r
  qLarge : 7 < m.q
  alphaLarge : 1 < m.alpha
  alphaGap : 2 < m.q^2*(m.alpha^2-1)
  spinNonneg : 0 ≤ m.j
  spin2Nonneg : 0 ≤ m.j2
  energies : m.E+m.M=1-m.h
  earlyLower : (m.d+m.h)*(m.P-1) ≤ m.E0
  earlyUpper : m.E0 ≤ m.E
  terminalMass : m.k*m.alpha^2 ≤ m.M
  leftPressure : m.M ≤ (1+m.u)*m.B
  nextPressure : (1-m.a*m.y)*m.B ≤ m.G^2+m.l*(2*m.G-1)
  terminalPressure :
    m.W+m.y*(m.E-m.E0)+m.W/(m.d+m.W)*m.E0 < (m.W-m.h)/m.W*m.k^2
  firstSpin : m.j^2 ≤ (m.E-m.E0)*((m.l+m.h)*(m.P-1)+(m.E-m.E0))
  shiftedSpin : (1+m.q*m.alpha^2)*(m.M-m.alpha*m.j)^2 ≤ (m.W-m.h)*(m.M-m.k*m.alpha^2)
  returnSpin : m.j^2 ≤ m.M*((1-m.x+m.u)*m.g-m.G)
  secondSpin : m.d*(13*m.P/24-2/3) ≤ m.E-m.j2+m.j

/-- The pressure comparison on the larger first-pressure range is
strict even when both right spin-angle comparisons are saturated. -/
theorem large_pressure_return {d l g G x a t u y k q M B : ℝ}
    (dp : 0 < d) (lp : 0 < l) (gp : 0 < g) (Gp : 0 < G) (ap : 0 < a) (ta : t+a=1)
    (tp : 0 < t) (ut : u < t) (uy : u*(1-y)=t*y)
    (yp : 0 < y) (ySmall : y < 1) (yk : y < k) (km : k < M) (gM : g < 1-M)
    (xp : 0 < x) (xs : x < 1/2) (xg : x*g=d*(1-x)) (kq : k=u*d*q) (qLarge : 7 < q)
    (left : B=g^2+d*(2*g-1)) (next : (1-a*y)*B ≤ G^2+l*(2*G-1)) (ld : l=t*d)
    (regime : 2/5 ≤ g) : (1-x+u)*g-G < k-k/q^2 := by
  let θ := 1-a*y
  have ath : a < 1 := by linarith only [ta,tp]
  have ty : θ ≥ 1-y := by
    dsimp only [θ]
    nlinarith only [mul_nonneg (sub_nonneg.mpr ath.le) yp.le]
  have θp : 0 < θ := (sub_pos.mpr ySmall).trans_le ty
  have gth := mul_pos gp θp
  have shape :
      (G-g*θ)*(G+g*θ+2*l) ≥ a*(g^2*θ*y+d*(2*g*θ-(1-y))) := by
    dsimp only [θ]
    rw [left,ld] at next
    rw [ld]
    have at1 : a=1-t := by linarith only [ta]
    rw [at1] at next ⊢
    nlinarith only [next]
  have sg : 1 < 2*g+g*(1-x) := by
    nlinarith only [regime,mul_pos gp (sub_pos.mpr xs)]
  have main : -(g*(1-x)*θ) < 2*g*θ-(1-y) := by
    nlinarith only [mul_lt_mul_of_pos_right sg θp,ty]
  have source : -(a*d*(g*(1-x)*θ)) < (G-g*θ)*(G+g*θ+2*l) := by
    have strict := mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left main dp) ap
    have extra : 0 ≤ a*(g^2*θ*y) := by positivity
    nlinarith only [strict,extra,shape]
  have lift : g*θ-a*(x*g) < G := by
    by_contra! fail
    have L := sub_le_sub_right fail (g*θ)
    have denp : 0 < G+g*θ+2*l := by positivity
    have mul := mul_le_mul_of_nonneg_right L denp.le
    have surplus : 0 ≤ a*(x*g)*(G+2*l) := by positivity
    rw [xg] at surplus mul
    nlinarith only [mul,surplus,source]
  have cap : (1-x+u)*g-G < (u+a*y)*g-t*(x*g) := by
    dsimp only [θ] at lift
    nlinarith only [lift,show (t+a)*(x*g)=x*g by rw [ta,one_mul]]
  have kp := yp.trans yk
  have oneK : 0 < 1-k := by linarith only [gM,gp,km]
  have gsmall : g < 1-k := by linarith only [gM,km]
  have yd := sub_pos.mpr ySmall
  have dist : (u+a*y)*(1-y) ≤ y := by
    have eq := congrArg (fun b : ℝ => b*y) ta
    nlinarith only [uy,eq,mul_nonneg ap.le (sq_nonneg y)]
  have bound : (u+a*y)*g < k := by
    apply (mul_lt_mul_iff_left₀ yd).mp
    have s1 := mul_le_mul_of_nonneg_right dist gp.le
    have s2 := mul_lt_mul_of_pos_right gsmall yp
    nlinarith only [s1,s2,yk]
  have qp : 0 < q := by linarith only [qLarge]
  have qgap : 1 < q*(1-x) := by
    nlinarith only [mul_lt_mul_of_pos_left xs qp,qLarge]
  have order : u < t*(q*(1-x)) := by
    nlinarith only [ut,mul_lt_mul_of_pos_left qgap tp]
  have debit : k/q^2 < t*(x*g) := by
    apply (div_lt_iff₀ (sq_pos_of_pos qp)).mpr
    rw [xg,kq]
    nlinarith only [mul_lt_mul_of_pos_right order (mul_pos dp qp)]
  linarith only [cap,bound,debit]

#print axioms large_pressure_return

/-- In the complementary pressure range every ordinary right time mass
is included in a total below one fifth. -/
theorem small_pressure_mass {g d B M u : ℝ} (gp : 0 < g) (dp : 0 < d) (mp : 0 < M)
    (up : 0 ≤ u) (mh : M < 1/2) (left : B=g^2+d*(2*g-1))
    (lower : M*(1-M) < B) (upper : M ≤ (1+u)*B)
    (endPressure : u*(1-M) < (1+u)*M^2) (regime : g ≤ 2/5) :
    M < 1/5 ∧ u < 1/19 ∧ M < (20/19)*B := by
  have bs : B < 4/25 := by
    have sq := pow_le_pow_left₀ gp.le regime 2
    nlinarith only [left,sq,mul_pos dp (show 0 < 1-2*g by linarith only [regime])]
  have small : M < 1/5 := by
    by_contra! fail
    have cert := mul_nonneg (sub_nonneg.mpr fail) (show 0≤4/5-M by linarith only [mh])
    nlinarith only [lower,bs,cert]
  have m2 := pow_lt_pow_left₀ small mp.le (by decide : (2:ℕ)≠0)
  have width : u < 1/19 := by
    have den : 19/25 ≤ 1-M-M^2 := by linarith only [small,m2]
    have bound := mul_le_mul_of_nonneg_left den up
    nlinarith only [bound,endPressure,m2]
  have bp : 0 < B := (mul_pos mp (show 0 < 1-M by linarith only [mh])).trans lower
  refine ⟨small,width,upper.trans_lt ?_⟩
  exact mul_lt_mul_of_pos_right (by linarith only [width]) bp

/-- Exact comparison of the mass cost forced by the diagonal generator
with the known opposite pressure. -/
theorem second_spin_charge {d P g B : ℝ} (dp : 0 ≤ d) (gp : 0 ≤ g)
    (first : g=d*(P-1)) (left : B=g^2+d*(2*g-1)) (regime : g ≤ 2/5) :
    (65/48)*B ≤ d*(13*P/24-2/3) := by
  have c1 : 0 ≤ 26-65*g := by linarith only [regime]
  have c2 : 0 ≤ 59-130*g := by linarith only [regime]
  nlinarith only [first,left,mul_nonneg gp c1,mul_nonneg dp c2]

/-- The common third exterior time moment bounds the remaining
spin charge in the small-pressure regime. -/
theorem third_moment_contradiction {j n E M B h W : ℝ}
    (mp : 0 < M) (ms : M < 1/5) (mb : M < (20/19)*B)
    (spin : j < (15/14)*M) (charge : (65/48)*B ≤ E-n+j)
    (energies : E+M=1-h) (hs : h < 1/50) (width : W < M/7) (np : 0 ≤ n)
    (third : E^2-n^2 ≤ M*(M+W)) : False := by
  have Ebound : 3/4 < E := by linarith only [energies,hs,ms]
  have Epos : 0 < E := by linarith only [Ebound]
  have m2 := pow_lt_pow_left₀ ms mp.le (by decide : (2:ℕ)≠0)
  have cap : E^2-n^2 < (8/7)*M^2 := by
    nlinarith only [third,mul_lt_mul_of_pos_left width mp]
  have large : 7/10 < n := by
    by_contra! fail
    have n2 := pow_le_pow_left₀ np fail 2
    have e2 := pow_lt_pow_left₀ Ebound (by norm_num : (0:ℝ)≤3/4) (by decide : (2:ℕ)≠0)
    nlinarith only [cap,m2,n2,e2]
  have small : E-n < (8/49)*M := by
    by_contra! fail
    have plus : 7/5 < E+n := by linarith only [Ebound,large]
    have combined := mul_lt_mul_of_pos_left plus (show 0 < 8/49*M by positivity)
    have demand := mul_le_mul_of_nonneg_right fail (add_nonneg Epos.le np)
    have msize := mul_lt_mul_of_pos_left ms mp
    nlinarith only [combined,demand,cap,msize]
  have bp : 0 < B := by linarith only [mp,mb]
  have factor : (20/19 : ℝ)*(15/14+8/49) < 65/48 := by norm_num
  have c := mul_lt_mul_of_pos_right factor bp
  linarith only [charge,spin,small,mb,c]

#print axioms small_pressure_mass
#print axioms second_spin_charge
#print axioms third_moment_contradiction

/-- Consequences of native terminal pressure and the two distinct readings
of the first finite generator. These feed both pressure ranges. -/
structure OuterFacts (m : Measurements) : Prop where
  spinLower : m.k < m.j
  spinSquare : (m.q^2-1)*m.k*m.M ≤ m.q^2*m.j^2
  spinUpper : m.j < (15/14)*m.M
  yLess : m.y < m.k
  kLess : m.k < m.M
  massPos : 0 < m.M
  massHalf : m.M < 1/2
  gLess : m.g < 1-m.M
  pressureLower : m.M*(1-m.M) < m.B
  pressureRight : m.u*(1-m.M) < (1+m.u)*m.M^2
  widthMass : m.W < m.M/7

theorem outer_facts (m : Measurements) (b : Bounds m) : OuterFacts m := by
  have dp := b.lPos.trans b.lSmall
  have wp := b.hPos.trans b.hLess
  have pp : 0 < m.P := by linarith only [b.pLarge]
  have P1 : 0 < m.P-1 := by linarith only [b.pLarge]
  have qp : 0 < m.q := by linarith only [b.qLarge]
  have gp : 0 < m.g := mul_pos dp P1
  have kp : 0 < m.k := mul_pos wp qp
  have yp : 0 < m.y := div_pos wp (add_pos b.lPos wp)
  have up : 0 < m.u := div_pos wp dp
  have us : m.u < 1 := (div_lt_one dp).mpr b.WLess
  have sp := add_pos dp wp
  have xy := add_pos b.lPos wp
  have mp : m.k < m.M := by
    have a2 := one_lt_pow₀ b.alphaLarge (by decide : (2:ℕ)≠0)
    exact (show m.k < m.k*m.alpha^2 by nlinarith only [mul_pos kp (sub_pos.mpr a2)]).trans_le b.terminalMass
  have mpos := kp.trans mp
  have gE : m.g < m.E0 := by
    dsimp only [g]
    nlinarith only [b.earlyLower,mul_pos b.hPos P1]
  have gM : m.g < 1-m.M := by linarith only [gE,b.earlyUpper,b.energies,b.hPos]
  have eqk : (m.W-m.h)*m.q ≤ m.k := by
    dsimp only [k]
    nlinarith only [mul_nonneg b.hPos.le qp.le]
  obtain ⟨jlo,jsq,jhi⟩ := reflected_shift_spin b.qLarge b.alphaLarge b.alphaGap kp b.spinNonneg
    b.terminalMass eqk b.shiftedSpin
  have uv := sub_nonneg.mpr b.earlyUpper
  have term : 0 < (m.l+m.h)*(m.P-1) := mul_pos (add_pos b.lPos b.hPos) P1
  have jleft : m.j < m.E-m.E0+(m.l+m.h)*(m.P-1) := by
    by_contra! fail
    have a := pow_le_pow_left₀ (add_nonneg uv term.le) fail 2
    nlinarith only [a,b.firstSpin,mul_nonneg uv term.le,sq_pos_of_pos term]
  have initial : m.y*(m.l+m.h) ≤ m.W/(m.d+m.W)*(m.d+m.h) := by
    dsimp only [y]
    field_simp
    nlinarith only [mul_nonneg (sub_nonneg.mpr b.lSmall.le) (sub_nonneg.mpr b.hLess.le)]
  have early : m.y*(m.l+m.h)*(m.P-1) ≤ m.W/(m.d+m.W)*m.E0 :=
    (mul_le_mul_of_nonneg_right initial P1.le).trans (by
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_left b.earlyLower (div_nonneg wp.le sp.le))
  have drop : (m.W-m.h)/m.W*m.k^2 < m.k^2 := by
    have one : (m.W-m.h)/m.W < 1 := (div_lt_one wp).mpr (by linarith only [b.hPos])
    simpa only [one_mul] using mul_lt_mul_of_pos_right one (sq_pos_of_pos kp)
  have Wj : m.W+m.y*m.j < m.k^2 := by
    nlinarith only [mul_lt_mul_of_pos_left jleft yp,early,b.terminalPressure,drop]
  have yk : m.y < m.k := by
    apply (mul_lt_mul_iff_right₀ kp).mp
    nlinarith only [Wj,wp,mul_lt_mul_of_pos_left jlo yp]
  have posFrac := div_pos wp sp
  have smaller : m.W/(m.d+m.W) < m.y := by
    dsimp only [y]
    exact div_lt_div_of_pos_left wp xy (by linarith only [b.lSmall])
  have rad : m.W/(m.d+m.W)*(1-m.M) < m.k^2 := by
    have cover : m.W/(m.d+m.W)*m.h < m.W := by
      calc
        _ = m.W*(m.h/(m.d+m.W)) := by ring
        _ < m.W*1 := mul_lt_mul_of_pos_left ((div_lt_one sp).mpr (by linarith only [b.hLess,dp])) wp
        _ = m.W := mul_one _
    have norm := congrArg (fun E : ℝ => m.W/(m.d+m.W)*E) b.energies
    nlinarith only [norm,cover,mul_le_mul_of_nonneg_right smaller.le uv,b.terminalPressure,drop]
  have rad' : m.u*(1-m.M) < (1+m.u)*m.k^2 := by
    dsimp only [u]
    have s : m.W*(1-m.M) < (m.d+m.W)*m.k^2 := by
      have s := (div_lt_iff₀ sp).mp (show m.W*(1-m.M)/(m.d+m.W) < m.k^2 by
        convert rad using 1
        ring)
      linarith only [s]
    field_simp
    linarith only [s]
  have right : m.u*(1-m.M) < (1+m.u)*m.M^2 :=
    rad'.trans (mul_lt_mul_of_pos_left (pow_lt_pow_left₀ mp kp.le (by decide)) (by positivity))
  have frac := smaller.trans (yk.trans mp)
  have mU : (1-m.M)*(1+m.u)<1 := by
    have dist := (div_lt_iff₀ sp).mp frac
    dsimp only [u]
    field_simp
    nlinarith only [dist]
  have lb : m.M*(1-m.M) < m.B := by
    apply (mul_lt_mul_iff_left₀ (show 0 < 1+m.u by positivity)).mp
    nlinarith only [mul_lt_mul_of_pos_left mU mpos,b.leftPressure]
  have half : m.M < 1/2 := by
    by_cases hi : 1/2 ≤ m.g
    · linarith only [gM,hi]
    · have low := lt_of_not_ge hi
      have BB : m.B < m.g^2 := by
        dsimp only [B]
        nlinarith only [mul_pos dp (show 0 < 1-2*m.g by linarith only [low])]
      have bp : 0 < m.B := (mul_pos mpos (by linarith only [gM,gp])).trans lb
      have smo := mul_lt_mul_of_pos_right us bp
      have g2 := pow_lt_pow_left₀ low gp.le (by decide : (2:ℕ)≠0)
      nlinarith only [BB,smo,g2,b.leftPressure]
  have wm : m.W < m.M/7 := by
    change m.W*m.q < m.M at mp
    nlinarith only [mp,mul_lt_mul_of_pos_left b.qLarge wp]
  exact ⟨jlo,jsq,jhi,yk,mp,mpos,half,gM,lb,right,wm⟩

#print axioms outer_facts

/-- All of the larger first-pressure sector is excluded by the ordinary
pressures and the first-generator spin alone. -/
theorem first_pressure_small (m : Measurements) (b : Bounds m) (f : OuterFacts m) : m.g < 2/5 := by
  have dp := b.lPos.trans b.lSmall
  have wp := b.hPos.trans b.hLess
  have pp : 0 < m.P := by linarith only [b.pLarge]
  have gp : 0 < m.g := mul_pos dp (by linarith only [b.pLarge])
  have Gp : 0 < m.G := mul_pos b.lPos (sub_pos.mpr b.rLarge)
  have ap : 0 < m.a := div_pos (sub_pos.mpr b.lSmall) dp
  have tp : 0 < m.t := div_pos b.lPos dp
  have yp : 0 < m.y := div_pos wp (add_pos b.lPos wp)
  have yh := f.yLess.trans (f.kLess.trans f.massHalf)
  have ys : m.y < 1 := by linarith only [yh]
  have xp : 0 < m.x := one_div_pos.mpr pp
  have xs : m.x < 1/2 := (div_lt_iff₀ pp).mpr (by linarith only [b.pLarge])
  have ta : m.t+m.a=1 := by dsimp [t,a]; field_simp; ring
  have uy : m.u*(1-m.y)=m.t*m.y := by
    have dist : 1-m.W/(m.l+m.W)=m.l/(m.l+m.W) := by
      field_simp [(add_pos b.lPos wp).ne']
      abel
    dsimp only [u,y,t]
    rw [dist]
    ring
  have ld : m.l=m.t*m.d := by dsimp [t];field_simp
  have xg : m.x*m.g=m.d*(1-m.x) := by dsimp [x,g];field_simp
  have kq : m.k=m.u*m.d*m.q := by dsimp [k,u];field_simp
  have ut : m.u < m.t := by
    by_contra! deny
    have h1 := mul_le_mul_of_nonneg_right deny (sub_nonneg.mpr ys.le)
    have h2 := mul_lt_mul_of_pos_left (show m.y < 1-m.y by linarith only [yh]) tp
    nlinarith only [uy,h1,h2]
  by_contra! regime
  have cost := large_pressure_return dp b.lPos gp Gp ap ta tp ut uy yp ys f.yLess f.kLess f.gLess
    xp xs xg kq b.qLarge (show m.B=m.g^2+m.d*(2*m.g-1) by rfl) b.nextPressure ld regime
  have upper := b.returnSpin.trans_lt (mul_lt_mul_of_pos_left cost f.massPos)
  have qp : 0 < m.q := by linarith only [b.qLarge]
  have paid := mul_lt_mul_of_pos_left upper (sq_pos_of_pos qp)
  have sub : m.q^2*(m.M*(m.k-m.k/m.q^2))=(m.q^2-1)*m.k*m.M := by field_simp
  rw [sub] at paid
  exact (not_lt_of_ge f.spinSquare) paid

/-- The common necessary estimates on the only remaining small sector.
This conclusion is independent of how the last spin comparison is obtained. -/
theorem small_sector_charges (m : Measurements) (b : Bounds m) :
    m.g < 2/5 ∧ m.M < 1/5 ∧ m.u < 1/19 ∧ m.M < (20/19)*m.B ∧
    (65/48)*m.B ≤ m.E-m.j2+m.j := by
  have f := outer_facts m b
  have regime := first_pressure_small m b f
  have dp := b.lPos.trans b.lSmall
  have gp : 0 < m.g := mul_pos dp (by linarith only [b.pLarge])
  have up : 0 < m.u := div_pos (b.hPos.trans b.hLess) dp
  obtain ⟨small,width,total⟩ := small_pressure_mass gp dp f.massPos up.le f.massHalf rfl
    f.pressureLower b.leftPressure f.pressureRight regime.le
  have price := second_spin_charge dp.le gp.le (show m.g=m.d*(m.P-1) by rfl)
    (show m.B=m.g^2+m.d*(2*m.g-1) by rfl) regime.le
  exact ⟨regime,small,width,total,price.trans b.secondSpin⟩

/-- The all-count scalar contradiction, with the complete third exterior
moment supplied as an inequality by the original data. -/
theorem no_pressure_measurements (m : Measurements) (b : Bounds m) (hSmall : m.h < 1/50)
    (third : m.E^2-m.j2^2 ≤ m.M*(m.M+m.W)) : False := by
  have f := outer_facts m b
  obtain ⟨_,small,_,total,charge⟩ := small_sector_charges m b
  exact third_moment_contradiction f.massPos small total f.spinUpper charge b.energies
    hSmall f.widthMass b.spin2Nonneg third

#print axioms first_pressure_small
#print axioms small_sector_charges
#print axioms no_pressure_measurements

end Measurements
end
end VacuumBlackHoles.SplitPressure
