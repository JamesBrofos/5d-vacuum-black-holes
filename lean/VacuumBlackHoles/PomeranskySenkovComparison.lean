import VacuumBlackHoles.MyersPerryComparison
import VacuumBlackHoles.RingPomeranskySenkovFamily

/-! Direct comparison of the PS Weyl coordinate (7) and asymptotic charges
(12) with both branches of the signed physical interval record.
We use the balanced parameter identification CHT (B.4). -/
namespace VacuumBlackHoles.PublishedGeometry.ComparisonMetrics.PomeranskySenkov
noncomputable section

/-- CHT metric parameters; ν = 0 is the Emparan–Reall boundary. -/
structure Metric where
  k : ℝ
  μ : ℝ
  ν : ℝ
  scale_pos : 0 < k
  inner_nonneg : 0 ≤ ν
  separated : ν < μ
  outer_lt_one : μ < 1

namespace Metric
variable (p : Metric)

def lam := p.μ+p.ν
def n := p.μ*p.ν
def D := 1-p.lam+p.n
def A := (1+p.μ)*(1+p.ν)
def B := 1-p.n
def discriminant := (1+p.n)^2-p.lam^2
def phiFactor := 1+p.lam-6*p.n+p.lam*p.n+p.n^2

private theorem μ_pos : 0 < p.μ := lt_of_le_of_lt p.inner_nonneg p.separated
private theorem ν_lt_one : p.ν < 1 := p.separated.trans p.outer_lt_one
private theorem lam_pos : 0 < p.lam := add_pos_of_pos_of_nonneg p.μ_pos p.inner_nonneg
private theorem n_nonneg : 0 ≤ p.n := mul_nonneg p.μ_pos.le p.inner_nonneg
private theorem D_eq : p.D = (1-p.μ)*(1-p.ν) := by unfold D lam n; ring
private theorem D_pos : 0 < p.D := by
  rw [p.D_eq]
  exact mul_pos (sub_pos.mpr p.outer_lt_one) (sub_pos.mpr p.ν_lt_one)
private theorem A_pos : 0 < p.A :=
  mul_pos (by linarith only [p.μ_pos]) (by linarith only [p.inner_nonneg])
private theorem B_pos : 0 < p.B := by
  unfold B n
  nlinarith only [p.outer_lt_one, mul_nonneg p.μ_pos.le (sub_pos.mpr p.ν_lt_one).le]
private theorem disc_eq : p.discriminant = p.D*p.A := by unfold discriminant D A lam n; ring
private theorem disc_pos : 0 < p.discriminant := p.disc_eq ▸ mul_pos p.D_pos p.A_pos

/-- The sign of the factor in the first physical angular momentum in PS (12). -/
theorem phiFactor_pos : 0 < p.phiFactor := by
  have eq : p.phiFactor = p.B^2 + p.μ*(1-p.ν)^2 + p.ν*(1-p.μ)^2 := by
    unfold phiFactor B n lam
    ring
  rw [eq]
  exact add_pos_of_pos_of_nonneg
    (add_pos_of_pos_of_nonneg (sq_pos_of_pos p.B_pos) (mul_nonneg p.μ_pos.le (sq_nonneg _)))
    (mul_nonneg p.inner_nonneg (sq_nonneg _))

def mass : PositiveMass :=
  ⟨3*Real.pi*p.k^2*p.lam/p.D,
    div_pos (mul_pos (mul_pos (mul_pos (by norm_num) Real.pi_pos)
      (sq_pos_of_pos p.scale_pos)) p.lam_pos) p.D_pos⟩

/-- Physical Weyl coordinate in PS (7). -/
def weyl (x y : ℝ) :=
  p.k^2 * (1-x*y)*(2+(x+y)*p.lam+2*x*y*p.n)/((x-y)^2*p.B)

def lowerNode := p.weyl (-1) (-1/p.μ)
def middleNode := p.weyl 1 (-1/p.μ)
def upperNode := p.weyl 1 (-1)

theorem nodes :
    p.lowerNode = -p.k^2*(p.μ-p.ν)/p.B ∧
    p.middleNode = p.k^2*(p.μ-p.ν)/p.B ∧ p.upperNode = p.k^2 := by
  have hm := p.μ_pos.ne'
  have h₁ : -1 - -1/p.μ ≠ 0 := by
    intro e
    field_simp [hm] at e
    linarith only [e,p.outer_lt_one]
  have h₂ : 1 - -1/p.μ ≠ 0 := by
    intro e
    field_simp [hm] at e
    linarith only [e,p.μ_pos]
  have hb := p.B_pos.ne'
  refine ⟨?_,?_,?_⟩
  · dsimp only [lowerNode,weyl]
    apply (div_eq_div_iff (mul_ne_zero (pow_ne_zero 2 h₁) hb) hb).mpr
    unfold lam n
    field_simp [hm]
    ring
  · dsimp only [middleNode,weyl]
    apply (div_eq_div_iff (mul_ne_zero (pow_ne_zero 2 h₂) hb) hb).mpr
    unfold lam n
    field_simp [hm]
    ring
  · dsimp only [upperNode,weyl]
    field_simp [hb]
    unfold B n
    ring

/-- Original orientation of the two signed asymptotic angular momenta, PS (12). -/
def Jphi :=
  2*Real.pi*p.k^3*p.lam*p.phiFactor*Real.sqrt p.discriminant/(p.B^2*p.D^2)
def Jpsi :=
  4*Real.pi*p.k^3*p.lam*Real.sqrt p.n*Real.sqrt p.discriminant/(p.B^2*p.D)

/-- LT (274). The second velocity is the nonnegative root in the PS marking. -/
def U := 2*p.lam/p.A
def t := 2*(1+p.μ^2)*(1-p.ν)/((1-p.μ^2)*(1+p.ν))
def firstVelocity := Real.sqrt p.U
def secondVelocity := 2*(1+p.μ^2)*Real.sqrt p.n/(p.μ*p.A*p.firstVelocity)

private theorem U_pos : 0 < p.U := div_pos (mul_pos (by norm_num) p.lam_pos) p.A_pos
private theorem U_complement : 1-p.U = p.D/p.A := by
  unfold U
  field_simp [p.A_pos.ne']
  unfold A D lam n
  ring
private theorem U_lt_one : p.U < 1 := by linarith only [p.U_complement,div_pos p.D_pos p.A_pos]
private theorem first_pos : 0 < p.firstVelocity := Real.sqrt_pos.mpr p.U_pos
private theorem first_sq : p.firstVelocity^2 = p.U := Real.sq_sqrt p.U_pos.le
private theorem second_nonneg : 0 ≤ p.secondVelocity := by
  have hμ := p.μ_pos
  have hA := p.A_pos
  have hv := p.first_pos
  unfold secondVelocity
  positivity
private theorem second_pos (hν : 0 < p.ν) : 0 < p.secondVelocity := by
  have hμ := p.μ_pos
  have hA := p.A_pos
  have hv := p.first_pos
  have hn : 0 < p.n := mul_pos hμ hν
  unfold secondVelocity
  positivity

theorem charge_signs :
    0 < p.Jphi ∧ 0 ≤ p.Jpsi ∧ (p.Jpsi = 0 ↔ p.ν = 0) := by
  have hk := p.scale_pos
  have hl := p.lam_pos
  have hF := p.phiFactor_pos
  have hB := p.B_pos
  have hD := p.D_pos
  have hr := p.disc_pos
  have hμ := p.μ_pos
  refine ⟨by unfold Jphi; positivity, by unfold Jpsi; positivity, ?_⟩
  constructor
  · contrapose!
    intro h
    have hn : 0 < p.n := mul_pos hμ (lt_of_le_of_ne p.inner_nonneg (Ne.symm h))
    exact ne_of_gt (by unfold Jpsi; positivity : 0 < p.Jpsi)
  · intro e
    simp [Jpsi,n,e]

/-- These equalities recover the two signed, normalized physical charges.
Positivity chooses the square roots in PS (12) on the whole closed single-spin edge. -/
theorem charges :
    p.firstVelocity * (momentumScale p.mass * p.Jphi) = p.phiFactor/(2*p.B^2) ∧
    p.firstVelocity * (momentumScale p.mass * p.Jpsi) = Real.sqrt p.n*p.D/p.B^2 := by
  have hk := p.scale_pos.ne'
  have hl := p.lam_pos.ne'
  have hD := p.D_pos.ne'
  have hA := p.A_pos.ne'
  have hB := p.B_pos.ne'
  have hp := Real.pi_ne_zero
  have nonneg (J : ℝ) (hJ : 0 ≤ J) :
      0 ≤ p.firstVelocity * (momentumScale p.mass * J) :=
    mul_nonneg p.first_pos.le (mul_nonneg (momentumScale_pos _).le hJ)
  constructor
  · apply (sq_eq_sq₀ (nonneg _ p.charge_signs.1.le)
      (div_nonneg p.phiFactor_pos.le (by positivity))).mp
    simp only [mul_pow,Jphi,div_pow,first_sq,momentumScale_sq,Real.sq_sqrt p.disc_pos.le]
    rw [p.disc_eq]
    dsimp only [mass,U]
    field_simp [hk,hl,hD,hA,hB,hp]
    ring
  · apply (sq_eq_sq₀ (nonneg _ p.charge_signs.2.1)
      (div_nonneg (mul_nonneg (Real.sqrt_nonneg _) p.D_pos.le) (sq_nonneg _))).mp
    simp only [mul_pow,Jpsi,div_pow,first_sq,momentumScale_sq,Real.sq_sqrt p.disc_pos.le,
      Real.sq_sqrt p.n_nonneg]
    rw [p.disc_eq]
    dsimp only [mass,U]
    field_simp [hk,hl,hD,hA,hB,hp]
    ring

/-- Denominator factorizations in the two independent metric shape parameters. -/
private theorem factors :
    p.t+p.U = 2*p.B/((1-p.μ)*(1+p.ν)) ∧
    p.t-1+p.U = (1+p.μ)*(1-p.ν)/((1-p.μ)*(1+p.ν)) ∧
    p.t-2+p.U = 2*(p.μ-p.ν)/((1-p.μ)*(1+p.ν)) ∧
    p.t-2+2*p.U = 4*p.μ*(1-p.ν)/((1-p.μ^2)*(1+p.ν)) ∧
    p.U^2-(p.t-2)*(1-p.U) = 4*p.ν/(1+p.ν)^2 := by
  have h₁ : 1-p.μ ≠ 0 := (sub_pos.mpr p.outer_lt_one).ne'
  have h₂ : 1+p.μ ≠ 0 := by linarith only [p.μ_pos]
  have h₃ : 1+p.ν ≠ 0 := by linarith only [p.inner_nonneg]
  have h₄ : 1-p.μ^2 ≠ 0 := by
    rw [show 1-p.μ^2 = (1-p.μ)*(1+p.μ) by ring]
    exact mul_ne_zero h₁ h₂
  dsimp only [t,U,lam,A,B,n]
  refine ⟨?_,?_,?_,?_,?_⟩ <;> field_simp [h₁,h₂,h₃,h₄] <;> ring

private theorem chart_lower : 0 < p.t-2+p.U := by
  rw [p.factors.2.2.1]
  exact div_pos (mul_pos (by norm_num) (sub_pos.mpr p.separated))
    (mul_pos (sub_pos.mpr p.outer_lt_one) (by linarith only [p.inner_nonneg]))

private theorem chart_gap :
    (1-p.U)*((1-p.U)+1/(1-p.U)-p.t) = 4*p.ν/(1+p.ν)^2 := by
  rw [← p.factors.2.2.2.2]
  field_simp [(sub_pos.mpr p.U_lt_one).ne']
  ring

private theorem chart_upper (hν : 0 < p.ν) : p.t < (1-p.U)+1/(1-p.U) := by
  have gap : 0 < (1-p.U)*((1-p.U)+1/(1-p.U)-p.t) := by
    rw [p.chart_gap]
    positivity
  exact sub_pos.mp ((mul_pos_iff_of_pos_left (sub_pos.mpr p.U_lt_one)).mp gap)

/-- Bounds (270) and the sharp upper-bound equality for the singly spinning edge. -/
theorem chart_range :
    0 < p.U ∧ p.U < 1 ∧ 1-p.U < p.t-1 ∧
      (p.t = (1-p.U)+1/(1-p.U) ↔ p.ν = 0) ∧
      (0 < p.ν → p.t < (1-p.U)+1/(1-p.U)) := by
  refine ⟨p.U_pos,p.U_lt_one,by linarith only [p.chart_lower],?_,p.chart_upper⟩
  constructor
  · intro h
    by_contra hν
    exact (p.chart_upper (lt_of_le_of_ne p.inner_nonneg (Ne.symm hν))).ne h
  · intro hν
    have gap := p.chart_gap
    rw [hν] at gap
    simp only [mul_zero,zero_div] at gap
    rcases mul_eq_zero.mp gap with c | c
    · exact ((sub_pos.mpr p.U_lt_one).ne' c).elim
    · linarith only [c]

private theorem velocity_square :
    p.secondVelocity^2 =
      p.t^2*(p.U^2-(p.t-2)*(1-p.U))/(p.U*(p.t-1+p.U)*(p.t-2+2*p.U)) := by
  have hm := p.μ_pos.ne'
  have hl := p.lam_pos.ne'
  have ha := p.A_pos.ne'
  have h₁ := (sub_pos.mpr p.outer_lt_one).ne'
  have h₂ : 1+p.μ ≠ 0 := by linarith only [p.μ_pos]
  have h₃ : 1+p.ν ≠ 0 := by linarith only [p.inner_nonneg]
  have h₄ : 1-p.μ^2 ≠ 0 := by
    rw [show 1-p.μ^2 = (1-p.μ)*(1+p.μ) by ring]
    exact mul_ne_zero h₁ h₂
  have h₅ := (sub_pos.mpr p.ν_lt_one).ne'
  have lhs : p.secondVelocity^2 = 2*p.ν*(1+p.μ^2)^2/(p.μ*p.lam*p.A) := by
    simp only [secondVelocity,div_pow,mul_pow,p.first_sq,Real.sq_sqrt p.n_nonneg]
    dsimp only [U,n]
    field_simp [ha,hl,hm]
  rw [lhs,p.factors.2.2.2.2,p.factors.2.1,p.factors.2.2.2.1]
  dsimp only [t,U,A]
  field_simp [hl,hm,h₁,h₂,h₃,h₄,h₅]
  ring

def axis := (1-p.U)/(p.U*(p.t+p.U))
def horizon := p.axis*(p.t-2+p.U)

private theorem axis_eq :
    p.axis = p.D*(1-p.μ)*(1+p.ν)/(4*p.lam*p.B) := by
  rw [axis,p.U_complement,p.factors.1,U]
  field_simp [p.A_pos.ne',p.lam_pos.ne',p.B_pos.ne',
    (sub_pos.mpr p.outer_lt_one).ne',(by linarith only [p.inner_nonneg] : 1+p.ν ≠ 0)]
  ring

private theorem horizon_eq :
    p.horizon = p.D*(p.μ-p.ν)/(2*p.lam*p.B) := by
  rw [horizon,p.axis_eq,p.factors.2.2.1]
  field_simp [p.lam_pos.ne',p.B_pos.ne',(sub_pos.mpr p.outer_lt_one).ne',
    (by linarith only [p.inner_nonneg] : 1+p.ν ≠ 0)]
  ring

/-- The two successive differences of the original PS Weyl coordinate. -/
theorem intervals :
    physicalScale p.mass*p.horizon/2 = p.middleNode-p.lowerNode ∧
    physicalScale p.mass*p.axis/2 = p.upperNode-p.middleNode := by
  rw [p.horizon_eq,p.axis_eq,p.nodes.1,p.nodes.2.1,p.nodes.2.2]
  dsimp only [physicalScale,mass]
  constructor <;> field_simp [Real.pi_ne_zero,p.D_pos.ne',p.B_pos.ne',p.lam_pos.ne']
  · ring
  · unfold B n
    ring

private theorem spin_coefficients :
    (1+(p.t-1+2*p.U)*(p.t-1+p.U))/(p.t+p.U)^2 = p.phiFactor/(2*p.B^2) ∧
    (p.t-1+p.U)*(p.t-2+2*p.U)/(p.t*(p.t+p.U)^2) =
      p.μ*p.A*p.D/(2*(1+p.μ^2)*p.B^2) := by
  have hb := p.B_pos.ne'
  have h₁ := (sub_pos.mpr p.outer_lt_one).ne'
  have h₂ : 1+p.μ ≠ 0 := by linarith only [p.μ_pos]
  have h₃ : 1+p.ν ≠ 0 := by linarith only [p.inner_nonneg]
  have h₄ : 1-p.μ^2 ≠ 0 := by
    rw [show 1-p.μ^2 = (1-p.μ)*(1+p.μ) by ring]
    exact mul_ne_zero h₁ h₂
  have h₅ := (sub_pos.mpr p.ν_lt_one).ne'
  have h₆ : 1+p.μ^2 ≠ 0 := by positivity
  rw [show p.t-1+2*p.U = (p.t-1+p.U)+p.U by ring,p.factors.2.1,
    p.factors.2.2.2.1,p.factors.1]
  dsimp only [t,U,A,lam]
  constructor <;> field_simp [hb,h₁,h₂,h₃,h₄,h₅,h₆]
  · unfold phiFactor lam n
    ring
  · unfold D lam n
    ring

/-- Folding the square-root factors in PS (12) gives exactly the two
signed LT (267) charges in the original orientation. -/
private theorem second_spin :
    p.secondVelocity * ((p.t-1+p.U)*(p.t-2+2*p.U)/(p.t*(p.t+p.U)^2)) =
      momentumScale p.mass*p.Jpsi := by
  apply mul_left_cancel₀ p.first_pos.ne'
  rw [p.charges.2,p.spin_coefficients.2,secondVelocity]
  have h₆ : 1+p.μ^2 ≠ 0 := by positivity
  field_simp [p.first_pos.ne',p.A_pos.ne',p.B_pos.ne',p.μ_pos.ne',h₆]

private theorem single_formulas (hν : p.ν = 0) :
    (1-p.U)^2/(p.U*(2-p.U)) = p.axis ∧
    (1-p.U)/(2-p.U) = p.horizon ∧
    1/(2-p.U) = p.phiFactor/(2*p.B^2) := by
  rw [p.axis_eq,p.horizon_eq]
  simp only [U,A,D,B,phiFactor,lam,n,hν,mul_zero,add_zero,sub_zero,mul_one]
  have hm := p.μ_pos.ne'
  have hp : 1+p.μ ≠ 0 := by linarith only [p.μ_pos]
  have den : 2-2*p.μ/(1+p.μ) ≠ 0 := by
    intro eq
    field_simp [hp] at eq
    linarith
  refine ⟨?_,?_,?_⟩ <;> field_simp [hm,hp,den] <;> ring

/-- Physical data read in the asymptotic basis. The Weyl reflection restoring
the standard exterior labels interchanges the two angles. -/
def record (side : RingAxisSide) (rev : Bool) (e f : ℝ) : PhysicalExteriorData :=
  let a := (side.generator rev,p.upperNode-p.middleNode)
  let h := p.middleNode-p.lowerNode
  match side with
  | .right => ⟨[],h,[a],(e*p.Jphi,f*p.Jpsi)⟩
  | .left => ⟨[a],h,[],(f*p.Jpsi,e*p.Jphi)⟩

private theorem unit_ne {e : ℝ} (he : e^2 = 1) : e ≠ 0 := by
  intro h
  simp [h] at he

private theorem signed_quotient {e w Q j : ℝ} (he : e^2 = 1) (hw : w ≠ 0)
    (charge : Q = w*j) : Q/(e*w) = e*j := by
  apply (div_eq_iff (mul_ne_zero (unit_ne he) hw)).mpr
  calc
    Q = w*j := charge
    _ = e^2*(w*j) := by rw [he,one_mul]
    _ = e*j*(e*w) := by ring

private theorem undo_momentum_scale (e J : ℝ) :
    (e*(momentumScale p.mass*J))/momentumScale p.mass = e*J := by
  field_simp [(momentumScale_pos p.mass).ne']

theorem single_physical_data (q : EmparanReallParameter) (e f : ℝ) (he : e^2 = 1)
    (hν : p.ν = 0) (hw : q.ω = e*p.firstVelocity) :
    q.physicalData p.mass = p.record q.side q.reversedGenerator e f := by
  have w : q.ω^2 = p.U := by rw [hw,mul_pow,he,one_mul,p.first_sq]
  obtain ⟨ax,hor,fac⟩ := p.single_formulas hν
  have eq : q.spin = e*(momentumScale p.mass*p.Jphi) := by
    rw [EmparanReallParameter.spin,w,hw]
    rw [show 1/(e*p.firstVelocity*(2-p.U)) = (1/(2-p.U))/(e*p.firstVelocity) by rw [div_div,mul_comm (2-p.U)]]
    exact signed_quotient he p.first_pos.ne' (fac.trans p.charges.1.symm)
  have a : q.axisLength = p.axis := by simpa only [EmparanReallParameter.axisLength,w] using ax
  have h : q.horizonLength = p.horizon := by simpa only [EmparanReallParameter.horizonLength,w] using hor
  have z := p.charge_signs.2.2.mpr hν
  cases side : q.side <;>
    simp only [EmparanReallParameter.physicalData,EmparanReallParameter.angular,
      EmparanReallParameter.generator,record,side,a,h,eq,p.undo_momentum_scale,p.intervals.1,
      p.intervals.2,z,mul_zero]

theorem double_physical_data (q : DoublySpinningRingParameter) (e f : ℝ) (he : e^2 = 1)
    (hw : q.ω = e*p.firstVelocity) (hv : q.ω₂ = f*p.secondVelocity) (ht : q.t = p.t) :
    q.physicalData p.mass = p.record q.side q.reversedGenerator e f := by
  have w : q.ω^2 = p.U := by rw [hw,mul_pow,he,one_mul,p.first_sq]
  have a : q.axisLength = p.axis := by rw [DoublySpinningRingParameter.axisLength,w,ht,axis]
  have h : q.horizonLength = p.horizon := by rw [DoublySpinningRingParameter.horizonLength,a,w,ht,horizon]
  have j₁ : q.spin₁ = e*(momentumScale p.mass*p.Jphi) := by
    rw [DoublySpinningRingParameter.spin₁,w,ht,hw]
    rw [show (1+(p.t-1+2*p.U)*(p.t-1+p.U))/(e*p.firstVelocity*(p.t+p.U)^2) =
      ((1+(p.t-1+2*p.U)*(p.t-1+p.U))/(p.t+p.U)^2)/(e*p.firstVelocity) by rw [div_div,mul_comm ((p.t+p.U)^2)]]
    exact signed_quotient he p.first_pos.ne' (p.spin_coefficients.1.trans p.charges.1.symm)
  have j₂ : q.spin₂ = f*(momentumScale p.mass*p.Jpsi) := by
    rw [DoublySpinningRingParameter.spin₂,ht,hv,w,← p.second_spin]
    ring
  cases side : q.side <;>
    simp only [DoublySpinningRingParameter.physicalData,DoublySpinningRingParameter.angular,
      EmparanReallParameter.generator,record,side,a,h,j₁,j₂,p.undo_momentum_scale,p.intervals.1,
      p.intervals.2]

def singleParameter (side : RingAxisSide) (rev : Bool) (e : ℝ) (he : e^2=1) :
    EmparanReallParameter where
  ω := e*p.firstVelocity
  lower := by rw [mul_pow,he,one_mul,p.first_sq]; exact p.U_pos
  upper := by rw [mul_pow,he,one_mul,p.first_sq]; exact p.U_lt_one
  side := side
  reversedGenerator := rev

def doubleParameter (side : RingAxisSide) (rev : Bool) (e f : ℝ) (he : e^2=1) (hf : f^2=1)
    (hν : 0 < p.ν) : DoublySpinningRingParameter where
  toEmparanReallParameter := p.singleParameter side rev e he
  t := p.t
  ω₂ := f*p.secondVelocity
  inner := by
    change 1-(e*p.firstVelocity)^2 < p.t-1
    rw [mul_pow,he,one_mul,p.first_sq]
    exact p.chart_range.2.2.1
  outer := by
    change p.t < (1-(e*p.firstVelocity)^2)+1/(1-(e*p.firstVelocity)^2)
    rw [mul_pow,he,one_mul,p.first_sq]
    exact p.chart_upper hν
  secondNonzero := mul_ne_zero (unit_ne hf) (p.second_pos hν).ne'
  secondSquare := by
    change (f*p.secondVelocity)^2 = p.t^2*((e*p.firstVelocity)^4-(p.t-2)*(1-(e*p.firstVelocity)^2))/
      ((e*p.firstVelocity)^2*(p.t-1+(e*p.firstVelocity)^2)*(p.t-2+2*(e*p.firstVelocity)^2))
    rw [show (e*p.firstVelocity)^4 = ((e*p.firstVelocity)^2)^2 by ring,
      mul_pow, hf,one_mul,mul_pow,he,one_mul,p.first_sq]
    exact p.velocity_square

/-- The edge uses the repository's single-spin parameter directly. -/
def parameter (side : RingAxisSide) (rev : Bool) (e f : ℝ) (he : e^2=1) (hf : f^2=1) :
    PomeranskySenkovParameter :=
  if h : p.ν = 0 then .single (p.singleParameter side rev e he)
  else .double (p.doubleParameter side rev e f he hf (lt_of_le_of_ne p.inner_nonneg (Ne.symm h)))

/-- Both ordered physical intervals and both signed angular momenta agree on
every regular metric parameter, in either Weyl order and spin orientation. -/
theorem physical_data (side : RingAxisSide) (rev : Bool) (e f : ℝ) (he : e^2=1) (hf : f^2=1) :
    (p.parameter side rev e f he hf).physicalData p.mass = p.record side rev e f := by
  by_cases h : p.ν = 0
  · rw [parameter,dite_eq_left h]
    exact p.single_physical_data (p.singleParameter side rev e he) e f he h rfl
  · have pos := lt_of_le_of_ne p.inner_nonneg (Ne.symm h)
    rw [parameter,dite_eq_right h]
    exact p.double_physical_data (p.doubleParameter side rev e f he hf pos) e f he rfl rfl rfl

end Metric

/-- LT (275) in the variables x = (1-ν)/(1+ν), y = (1-μ)/(1+μ). -/
private def cayley (z : ℝ) := (1-z)/(1+z)

private theorem cayley_factors {z : ℝ} (hz : 0 < z) :
    1+cayley z = 2/(1+z) ∧ 1-cayley z = 2*z/(1+z) ∧
    1+(cayley z)^2 = 2*(1+z^2)/(1+z)^2 ∧ 1-(cayley z)^2 = 4*z/(1+z)^2 := by
  have hn : 1+z ≠ 0 := by linarith
  unfold cayley
  refine ⟨?_,?_,?_,?_⟩ <;> field_simp [hn] <;> ring

private theorem metric_of_cayley (M : PositiveMass) {x y : ℝ}
    (hy : 0 < y) (hxy : y < x) (hx : x ≤ 1) :
    ∃ p : Metric, p.mass = M ∧ 1-p.U = x*y ∧ p.t = x/y+x*y ∧ (p.ν = 0 ↔ x=1) := by
  let μ := cayley y
  let ν := cayley x
  have xpos : 0 < x := hy.trans hxy
  have px : 0 < 1+x := by linarith
  have py : 0 < 1+y := by linarith
  have hn : 0 ≤ ν := div_nonneg (sub_nonneg.mpr hx) px.le
  have sep : ν < μ := by
    apply (div_lt_div_iff₀ px py).mpr
    linarith only [hxy]
  have upper : μ < 1 := by
    apply (div_lt_iff₀ py).mpr
    linarith only [hy]
  have massDen : 0 < (1-μ)*(1-ν) :=
    mul_pos (sub_pos.mpr upper) (sub_pos.mpr (sep.trans upper))
  have sum : 0 < μ+ν := add_pos_of_pos_of_nonneg (lt_of_le_of_lt hn sep) hn
  let kSq := M.val*((1-μ)*(1-ν))/(3*Real.pi*(μ+ν))
  have ks : 0 < kSq := div_pos (mul_pos M.property massDen)
    (mul_pos (mul_pos (by norm_num) Real.pi_pos) sum)
  let p : Metric := ⟨Real.sqrt kSq,μ,ν,Real.sqrt_pos.mpr ks,hn,sep,upper⟩
  have meq : p.mass = M := by
    apply Subtype.ext
    change 3*Real.pi*(Real.sqrt kSq)^2*(μ+ν)/(1-(μ+ν)+μ*ν) = M.val
    rw [Real.sq_sqrt ks.le,show 1-(μ+ν)+μ*ν = (1-μ)*(1-ν) by ring]
    dsimp only [kSq]
    field_simp [sum.ne',massDen.ne',Real.pi_ne_zero,
      (sub_pos.mpr upper).ne',(sub_pos.mpr (sep.trans upper)).ne']
  refine ⟨p,meq,?_,?_,?_⟩
  · rw [p.U_complement,p.D_eq]
    change (1-cayley y)*(1-cayley x)/((1+cayley y)*(1+cayley x)) = x*y
    rw [(cayley_factors hy).2.1,(cayley_factors xpos).2.1,
      (cayley_factors hy).1,(cayley_factors xpos).1]
    field_simp [px.ne',py.ne']
  · change 2*(1+(cayley y)^2)*(1-cayley x)/((1-(cayley y)^2)*(1+cayley x)) = _
    rw [(cayley_factors hy).2.2.1,(cayley_factors xpos).2.1,
      (cayley_factors hy).2.2.2,(cayley_factors xpos).1]
    field_simp [px.ne',py.ne',hy.ne']
    ring
  · change (1-x)/(1+x) = 0 ↔ _
    constructor
    · intro h
      have := (div_eq_zero_iff.mp h).resolve_right px.ne'
      linarith only [this]
    · rintro rfl
      norm_num

private theorem unit_orientation {s w : ℝ} (hw : 0 < w) (eq : s^2 = w^2) :
    ∃ e : ℝ, e^2 = 1 ∧ s = e*w := by
  refine ⟨s/w,?_,?_⟩
  · rw [div_pow,eq,div_self (pow_ne_zero _ hw.ne')]
  · field_simp [hw.ne']

private theorem same_single (a b : EmparanReallParameter)
    (w : a.ω=b.ω) (side : a.side=b.side) (rev : a.reversedGenerator=b.reversedGenerator) :
    a=b := by
  cases a
  cases b
  dsimp at w side rev
  subst_vars
  rfl

private theorem same_double (a b : DoublySpinningRingParameter)
    (base : a.toEmparanReallParameter=b.toEmparanReallParameter)
    (t : a.t=b.t) (v : a.ω₂=b.ω₂) : a=b := by
  cases a
  cases b
  dsimp at base t v
  subst_vars
  rfl

/-- Starting at *any* chart record, including arbitrary signs and order, realize
that very parameter and its specified mass by regular PS metric parameters.
The inequalities at the single-spin edge are handled separately. -/
theorem every_parameter (M : PositiveMass) (q : PomeranskySenkovParameter) :
    ∃ (p : Metric) (side : RingAxisSide) (rev : Bool) (e f : ℝ) (he : e^2=1) (hf : f^2=1),
      p.mass=M ∧ p.parameter side rev e f he hf=q := by
  cases q with
  | single q =>
    let c := 1-q.ω^2
    have lo : 0 < c := sub_pos.mpr q.upper
    have hi : c < 1 := by dsimp [c]; linarith only [q.lower]
    obtain ⟨p,hm,uv,_,edge⟩ := metric_of_cayley M lo hi (le_refl 1)
    have u : q.ω^2 = p.U := by dsimp only [c] at uv; linarith only [uv]
    obtain ⟨e,he,w⟩ := unit_orientation p.first_pos (u.trans p.first_sq.symm)
    have hν := edge.mpr rfl
    refine ⟨p,q.side,q.reversedGenerator,e,1,he,by norm_num,hm,?_⟩
    rw [Metric.parameter,dite_eq_left hν]
    exact congrArg PomeranskySenkovParameter.single (same_single _ _ w.symm rfl rfl)
  | double q =>
    let U := q.ω^2
    let c := 1-U
    let x := Real.sqrt (c*(q.t-c))
    have lo : 0 < c := sub_pos.mpr q.upper
    have tlo : 1 < q.t-c := by
      change 1 < q.t-(1-q.ω^2)
      linarith only [q.inner]
    have thi : q.t-c < 1/c := by
      change q.t-(1-q.ω^2) < 1/(1-q.ω^2)
      linarith only [q.outer]
    have xs : x^2 = c*(q.t-c) := Real.sq_sqrt (mul_pos lo (by linarith only [tlo])).le
    have xpos : 0 < x := Real.sqrt_pos.mpr (mul_pos lo (by linarith only [tlo]))
    have xlo : c < x^2 := by
      rw [xs]
      nlinarith only [mul_pos lo (sub_pos.mpr tlo)]
    have xhi : x < 1 := by
      have := (lt_div_iff₀ lo).mp thi
      nlinarith only [this,xs,sq_nonneg (x-1)]
    let y := c/x
    have ypos : 0 < y := div_pos lo xpos
    have yx : y < x := (div_lt_iff₀ xpos).mpr (by nlinarith only [xlo])
    obtain ⟨p,hm,uv,tv,edge⟩ := metric_of_cayley M ypos yx xhi.le
    have prod : x*y=c := by dsimp only [y]; field_simp [xpos.ne']
    have u : q.ω^2 = p.U := by
      rw [prod] at uv
      dsimp only [c,U] at uv
      linarith only [uv]
    have t : q.t = p.t := by
      rw [tv,prod]
      dsimp only [y]
      field_simp [lo.ne',xpos.ne']
      linarith only [xs]
    have hν : p.ν ≠ 0 := fun h => xhi.ne (edge.mp h)
    have hp := lt_of_le_of_ne p.inner_nonneg (Ne.symm hν)
    obtain ⟨e,he,w⟩ := unit_orientation p.first_pos (u.trans p.first_sq.symm)
    have v2 : q.ω₂^2 = p.secondVelocity^2 := by
      rw [q.secondSquare,show q.ω^4 = (q.ω^2)^2 by ring,u,t,p.velocity_square]
    obtain ⟨f,hf,v⟩ := unit_orientation (p.second_pos hp) v2
    refine ⟨p,q.side,q.reversedGenerator,e,f,he,hf,hm,?_⟩
    rw [Metric.parameter,dite_eq_right hν]
    exact congrArg PomeranskySenkovParameter.double
      (same_double _ _ (same_single _ _ w.symm rfl rfl) t.symm v.symm)


/-- It suffices to identify the physical measurement of actual exteriors with
PS (7), (12) in metric parameters. The parameter change, interval normalization
and signed angular-momentum comparison then supply the existing memberData field. -/
theorem memberData_of_metric_readout {E : Type*} (physical : E → PhysicalExteriorData)
    (ps : PositiveMass → PomeranskySenkovParameter → E)
    (readout : ∀ (p : Metric) (side : RingAxisSide) (rev : Bool) (e f : ℝ)
      (he : e^2=1) (hf : f^2=1),
      physical (ps p.mass (p.parameter side rev e f he hf)) = p.record side rev e f)
    (M : PositiveMass) (q : PomeranskySenkovParameter) : physical (ps M q) = q.physicalData M := by
  obtain ⟨p,side,rev,e,f,he,hf,rfl,rfl⟩ := every_parameter M q
  exact (readout p side rev e f he hf).trans (p.physical_data side rev e f he hf).symm

/-- The native single-spin witness from the independent metric parameter μ=1/7. -/
theorem single_control :
    let p : Metric := ⟨1,1/7,0,by norm_num,by norm_num,by norm_num,by norm_num⟩
    p.horizon=3/7 ∧ p.axis=9/7 ∧ momentumScale p.mass*p.Jphi=8/7 ∧ p.Jpsi=0 := by
  let p : Metric := ⟨1,1/7,0,by norm_num,by norm_num,by norm_num,by norm_num⟩
  change p.horizon=3/7 ∧ p.axis=9/7 ∧ momentumScale p.mass*p.Jphi=8/7 ∧ p.Jpsi=0
  have j := p.charges.1
  norm_num [p,Metric.firstVelocity,Metric.U,Metric.A,Metric.phiFactor,Metric.lam,Metric.B,Metric.n] at j
  refine ⟨?_,?_,by linarith only [j],p.charge_signs.2.2.mpr rfl⟩ <;>
    norm_num [p,Metric.axis,Metric.horizon,Metric.U,Metric.t,Metric.A,Metric.lam]

/-- A two-spin control with rational metric roots and rational normalized
invariants, from the independent open-rod Gram comparison. -/
theorem double_control :
    let p : Metric := ⟨1,7/32,1/14,by norm_num,by norm_num,by norm_num,by norm_num⟩
    p.horizon=55/294 ∧ p.axis=625/1176 ∧
      momentumScale p.mass*p.Jphi=34441/37044 ∧ momentumScale p.mass*p.Jpsi=1300/9261 := by
  let p : Metric := ⟨1,7/32,1/14,by norm_num,by norm_num,by norm_num,by norm_num⟩
  change p.horizon=55/294 ∧ p.axis=625/1176 ∧
    momentumScale p.mass*p.Jphi=34441/37044 ∧ momentumScale p.mass*p.Jpsi=1300/9261
  obtain ⟨j₁,j₂⟩ := p.charges
  norm_num [p,Metric.firstVelocity,Metric.U,Metric.A,Metric.phiFactor,Metric.lam,Metric.D,
    Metric.B,Metric.n] at j₁ j₂
  refine ⟨?_,?_,by linarith only [j₁],by linarith only [j₂]⟩ <;>
    norm_num [p,Metric.axis,Metric.horizon,Metric.U,Metric.t,Metric.A,Metric.lam]

#print axioms Metric.physical_data
#print axioms every_parameter
#print axioms memberData_of_metric_readout
end
end VacuumBlackHoles.PublishedGeometry.ComparisonMetrics.PomeranskySenkov
