import VacuumBlackHoles.RingOneSpinFamily
import VacuumBlackHoles.GeneralTransferRotatingWitness

/-! The outer root and signed physical invariants of Harmark's Myers–Perry
metric, in the units and angular marking of LT (218), (243)–(244). -/
namespace VacuumBlackHoles.PublishedGeometry.ComparisonMetrics
noncomputable section

theorem momentumScale_sq (M : PositiveMass) :
    momentumScale M ^ 2 = 27 * Real.pi / (32 * M.val ^ 3) := by
  rw [momentumScale, div_pow, mul_pow, Real.sq_sqrt M.property.le,
    Real.sq_sqrt (by positivity : 0 ≤ 27 * Real.pi / 32)]
  ring

namespace MyersPerry

/-- Mass-normalized metric rotation and horizon interval in LT's velocity chart. -/
def rotation (u v : ℝ) := u * (1 - v^2) / (1 - u^2*v^2)
def length (u v : ℝ) := (1 - u^2) * (1 - v^2) / (1 - u^2*v^2)
def datum (u v : ℝ) : GeneralTransfer.Data := ⟨rotation u v, rotation v u, u, v, [], []⟩

/-- Harmark (5.12), (5.15), in units of the mass radius. -/
def gap (a b : ℝ) := Real.sqrt ((1 - (a+b)^2) * (1 - (a-b)^2))
def outerRadiusSq (a b : ℝ) := (1 - a^2 - b^2 + gap a b)/2

/-- The squared radius is the larger root. The strictly positive square root
also fixes the sign of the Weyl horizon length, including both single-spin edges. -/
theorem outer_horizon (u v : ℝ) (hu : u^2 < 1) (hv : v^2 < 1) :
    let a := rotation u v
    let b := rotation v u
    let R := outerRadiusSq a b
    0 < length u v ∧ gap a b = length u v ∧ 0 < R ∧
      (R+a^2)*(R+b^2) = R ∧ u*(R+a^2) = a ∧ v*(R+b^2) = b ∧
      (∀ s : ℝ, (s+a^2)*(s+b^2) = s → s ≤ R) := by
  dsimp only
  let a := rotation u v
  let b := rotation v u
  let H := length u v
  have den : 0 < 1-u^2*v^2 := by nlinarith [mul_nonneg (sub_pos.mpr hu).le (sq_nonneg v)]
  have den' : 1-v^2*u^2 ≠ 0 := by rw [mul_comm]; exact den.ne'
  have pos : 0 < H := div_pos (mul_pos (sub_pos.mpr hu) (sub_pos.mpr hv)) den
  have disc : (1-(a+b)^2)*(1-(a-b)^2) = H^2 := by
    dsimp [a,b,H,rotation,length]
    field_simp [den.ne',den']
    ring
  have g : gap a b = H := by rw [gap,disc,Real.sqrt_sq pos.le]
  let R := H/(1-u^2*v^2)
  have r : outerRadiusSq a b = R := by
    rw [outerRadiusSq,g]
    dsimp [a,b,H,R,rotation,length]
    field_simp [den.ne',den']
    ring
  have factor (s : ℝ) :
      (s+a^2)*(s+b^2)-s = (s-R)*(s-(R-H)) := by
    dsimp [a,b,H,R,rotation,length]
    field_simp [den.ne',den']
    ring
  change 0 < H ∧ gap a b = H ∧ 0 < outerRadiusSq a b ∧
    (outerRadiusSq a b+a^2)*(outerRadiusSq a b+b^2) = outerRadiusSq a b ∧
    u*(outerRadiusSq a b+a^2) = a ∧ v*(outerRadiusSq a b+b^2) = b ∧
    (∀ s, (s+a^2)*(s+b^2) = s → s ≤ outerRadiusSq a b)
  rw [r]
  refine ⟨pos,g,?_,?_,?_,?_,?_⟩
  · exact div_pos pos den
  · linarith only [factor R]
  · dsimp [a,b,R,H,rotation,length]
    field_simp [den.ne',den']
    ring
  · dsimp [a,b,R,H,rotation,length]
    field_simp [den.ne',den']
    ring
  · intro s hs
    have z : (s-R)*(s-(R-H)) = 0 := by rw [← factor,hs,sub_self]
    rcases mul_eq_zero.mp z with z | z <;> linarith only [z,pos]

def mass (ρ : ℝ) (hρ : 0 < ρ) : PositiveMass :=
  ⟨3*Real.pi*ρ^2/8, by positivity⟩

/-- Harmark (5.18) with dimensional rotation parameter ρ a. -/
def angularMomentum (ρ a : ℝ) := Real.pi * ρ^3 * a / 4

/-- Difference of the Weyl endpoints in Harmark (5.15). -/
def horizonLength (ρ a b : ℝ) :=
  Real.sqrt ((ρ^2 - (ρ*a+ρ*b)^2) * (ρ^2 - (ρ*a-ρ*b)^2)) / 2

theorem momentum (ρ : ℝ) (hρ : 0 < ρ) (a : ℝ) :
    momentumScale (mass ρ hρ) * angularMomentum ρ a = a := by
  have hp := Real.pi_pos
  have ms := momentumScale_pos (mass ρ hρ)
  have sq : (momentumScale (mass ρ hρ) * (Real.pi * ρ^3/4)) ^ 2 = 1 := by
    rw [mul_pow,momentumScale_sq]
    dsimp [mass]
    field_simp [hp.ne',hρ.ne']
    ring
  have nonneg : 0 ≤ momentumScale (mass ρ hρ) * (Real.pi * ρ^3/4) := by positivity
  have one : momentumScale (mass ρ hρ) * (Real.pi * ρ^3/4) = 1 := by
    rcases sq_eq_one_iff.mp sq with h | h
    · exact h
    · linarith
  unfold angularMomentum
  linear_combination a * one

/-- The physical record from the metric formulas agrees with the native
three-rod datum in the existing normalization, at all signed velocities. -/
theorem physical_data (ρ u v : ℝ) (hρ : 0 < ρ) (hu : u^2 < 1) (hv : v^2 < 1) :
    let d := datum u v
    let M := mass ρ hρ
    let J := (angularMomentum ρ d.j1, angularMomentum ρ d.j2)
    NormalizedMomenta M d J ∧
      threeIntervalData (horizonLength ρ d.j1 d.j2) J =
        threeIntervalData (physicalScale M * d.h / 2) J := by
  dsimp only
  refine ⟨⟨(momentum ρ hρ _).symm,(momentum ρ hρ _).symm⟩,?_⟩
  let a := rotation u v
  let b := rotation v u
  have den : 1-u^2*v^2 ≠ 0 := by nlinarith [mul_nonneg (sub_pos.mpr hu).le (sq_nonneg v)]
  have den' : 1-v^2*u^2 ≠ 0 := by rw [mul_comm]; exact den
  have native : (datum u v).h = length u v := by
    dsimp [datum,GeneralTransfer.Data.h,GeneralTransfer.Data.charges,SameSide.Data.h,rotation,length]
    field_simp [den,den']
    ring
  have scale : physicalScale (mass ρ hρ) = ρ^2 := by
    unfold physicalScale mass
    field_simp [Real.pi_ne_zero]
  have g := (outer_horizon u v hu hv).2.1
  have physical : horizonLength ρ a b = ρ^2*gap a b/2 := by
    unfold horizonLength gap
    rw [show (ρ^2-(ρ*a+ρ*b)^2)*(ρ^2-(ρ*a-ρ*b)^2) =
      (ρ^2)^2*((1-(a+b)^2)*(1-(a-b)^2)) by ring,Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq (sq_nonneg ρ)]
  change threeIntervalData (horizonLength ρ a b) _ = _
  rw [physical,show gap a b = length u v from g,scale,native]


/-- Starting from the two independent signed metric rotations in mass-radius
units recovers a chart point in LT (247). Thus the interval and charge
calculation applies to every subextremal metric, including zero rotation. -/
theorem metric_parameters (a b : ℝ) (subextremal : |a|+|b| < 1) :
    let R := outerRadiusSq a b
    let u := a/(R+a^2)
    let v := b/(R+b^2)
    u^2 < 1 ∧ v^2 < 1 ∧ rotation u v = a ∧ rotation v u = b ∧ length u v = gap a b := by
  let R := outerRadiusSq a b
  let P := R+a^2
  let Q := R+b^2
  let u := a/P
  let v := b/Q
  have plus : (a+b)^2 < 1 :=
    (sq_lt_one_iff_abs_lt_one _).mpr ((abs_add_le _ _).trans_lt subextremal)
  have minus : (a-b)^2 < 1 := by
    apply (sq_lt_one_iff_abs_lt_one _).mpr
    rw [sub_eq_add_neg]
    exact (abs_add_le a (-b)).trans_lt (by simpa using subextremal)
  have disc := mul_pos (sub_pos.mpr plus) (sub_pos.mpr minus)
  have hp : 0 < gap a b := Real.sqrt_pos.mpr disc
  have hsq : (gap a b)^2 = (1-(a+b)^2)*(1-(a-b)^2) := Real.sq_sqrt disc.le
  have rpos : 0 < R := by dsimp only [R,outerRadiusSq]; nlinarith only [plus,minus,hp]
  have pp : 0 < P := add_pos_of_pos_of_nonneg rpos (sq_nonneg _)
  have pq : 0 < Q := add_pos_of_pos_of_nonneg rpos (sq_nonneg _)
  have root : P*Q = R := by dsimp only [P,Q,R,outerRadiusSq]; nlinarith only [hsq]
  have diff : 1 < P+Q := by dsimp only [P,Q,R,outerRadiusSq]; linarith only [hp]
  have up : u*P=a := by dsimp only [u]; field_simp [pp.ne']
  have vq : v*Q=b := by dsimp only [v]; field_simp [pq.ne']
  have us : u^2*P+Q = 1 := by
    dsimp only [u]
    field_simp [pp.ne']
    nlinarith only [root,show P=R+a^2 from rfl]
  have vs : v^2*Q+P = 1 := by
    dsimp only [v]
    field_simp [pq.ne']
    nlinarith only [root,show Q=R+b^2 from rfl]
  have hu : u^2 < 1 := by
    by_contra! h
    nlinarith only [mul_nonneg (sub_nonneg.mpr h) pp.le,us,diff]
  have hv : v^2 < 1 := by
    by_contra! h
    nlinarith only [mul_nonneg (sub_nonneg.mpr h) pq.le,vs,diff]
  have den : 1-u^2*v^2 ≠ 0 := by nlinarith [mul_nonneg (sub_pos.mpr hu).le (sq_nonneg v)]
  have pId : P*(1-u^2*v^2) = 1-v^2 := by linear_combination vs-v^2*us
  have qId : Q*(1-u^2*v^2) = 1-u^2 := by linear_combination us-u^2*vs
  have ae : rotation u v = a := by
    apply (div_eq_iff den).mpr
    rw [← pId,← up]
    ring
  have be : rotation v u = b := by
    rw [rotation,mul_comm (v^2) (u^2)]
    apply (div_eq_iff den).mpr
    rw [← qId,← vq]
    ring
  have h := (outer_horizon u v hu hv).2.1
  rw [ae,be] at h
  exact ⟨hu,hv,ae,be,h.symm⟩

/-- The mixed-sign two-spin control also shares the actual native datum. -/
theorem rotating_control : datum (1/3) (-1/2) = GeneralTransfer.RotatingWitness.point := by
  norm_num [datum,rotation,GeneralTransfer.RotatingWitness.point]

end MyersPerry
#print axioms MyersPerry.outer_horizon
#print axioms MyersPerry.physical_data
#print axioms MyersPerry.metric_parameters
end
end VacuumBlackHoles.PublishedGeometry.ComparisonMetrics
