import VacuumBlackHoles.RingPomeranskySenkovFamily
import VacuumBlackHoles.System
import Mathlib.Tactic.LinearCombination

/-! The inverse of the balanced four-rod parameter chart, from the original
charge and Ernst equations at winding zero. -/

namespace VacuumBlackHoles.PublishedGeometry
noncomputable section

private structure RingEquations (u v j k a h s q z θ : ℝ) : Prop where
  positive : 0 < s
  first : q = 1-u*j
  horizon : v*k = q-h
  square : k^2 = s*z
  angle : θ = q+u^2*z
  denominator : a*s = q^2-u^2*k^2-(1-u^2-u^2*a)*z
  charge₁ : u^2*(a+h) = (1-u^2)*(1-θ)
  charge₂ : k*(s+(1-u^2-u^2*a)+(1-u^2)*q) = v*q*s
  balance : s = 1-q-θ

private theorem ring_equations (p : Params) (moduli : ModuliEquations 0 p)
    (ha : 0 < p.lamD) (hd : 0 < denominator 0 p) (bal : balance 0 p = 0) :
    ∃ s q z θ, RingEquations p.w1 p.w2 p.j1 p.j2 p.lamD (lamH p) s q z θ := by
  let s := denominator 0 p / p.lamD
  let q := 1-p.w1*p.j1
  let z := p.j2^2/s
  let θ := q+p.w1^2*z
  have hs : 0 < s := div_pos hd ha
  have hD : p.lamD*s = denominator 0 p := by dsimp [s]; field_simp
  have hz : p.j2^2 = s*z := by dsimp only [z]; field_simp
  have hH : p.w2*p.j2 = q-lamH p := by dsimp [q,lamH]; ring
  obtain ⟨⟨j₁,j₂⟩,⟨f₀,f₁⟩⟩ := moduli
  simp only [rodFactor, zero_mul, add_zero, zero_add, sub_zero] at j₁ j₂ f₀ f₁
  change p.j2 = -p.f0 + q*(p.w2-p.f0)-p.f1*p.w1 at j₂
  have scaled₀ : s*p.f0 = p.j2*(1-p.w1^2) := by
    apply mul_left_cancel₀ ha.ne'
    linear_combination p.f0*hD + f₀
  have scaled₁ : s*p.f1 = -p.w1*p.lamD*p.j2 := by
    apply mul_left_cancel₀ ha.ne'
    linear_combination p.f1*hD + f₁
  have weighted₀ : p.j2*p.f0 = (1-p.w1^2)*z := by
    apply mul_left_cancel₀ hs.ne'
    linear_combination p.j2*scaled₀ + (1-p.w1^2)*hz
  have weighted₁ : p.j2*p.f1 = -p.w1*p.lamD*z := by
    apply mul_left_cancel₀ hs.ne'
    linear_combination p.j2*scaled₁ - p.w1*p.lamD*hz
  have draw : denominator 0 p =
      q^2-p.w1^2*p.j2^2-p.j2*p.f0-p.w1*(p.j2*p.f1) := by
    dsimp only [denominator,rodFactor,q]
    ring
  have diff : balance 0 p-denominator 0 p =
      p.lamD*(2*q-1)-p.w1*(p.j2*p.f1) := by
    dsimp only [balance,denominator,rodFactor,q]
    ring
  rw [weighted₀,weighted₁] at draw
  rw [bal,←hD,weighted₁] at diff
  have first : 1-q = p.w1^2*(1+p.lamD-p.w2*p.j2+(1-p.w1^2)*z) := by
    dsimp only [q]
    linear_combination p.w1*j₁ + p.w1^2*weighted₀
  rw [hH] at first
  refine ⟨s,q,z,θ,hs,rfl,hH,hz,rfl,?_,?_,?_,?_⟩
  · linear_combination hD + draw
  · dsimp only [θ]
    linear_combination -first
  · linear_combination s*j₂ - (1+q)*scaled₀ - p.w1*scaled₁
  · apply mul_left_cancel₀ ha.ne'
    dsimp only [θ]
    linear_combination -diff

private structure RingCoordinates (u v j k a h s θ : ℝ) : Prop where
  positive : 0 < s
  lower : 0 < u^2
  upper : u^2 < 1
  anglePositive : 0 < θ
  ratio : (2*a+h)*θ = a
  axis : u^2*a = (1-u^2)*θ
  horizon : u^2*h = (1-u^2)*(1-2*θ)
  firstSpin : 1-u*j = (2-u^2)*θ*(1-θ)
  determinant : s = (1-θ)*(1-(2-u^2)*θ)
  secondSpin : k*(1-u^2*θ) = v*θ*s
  square : u^2*k^2 = s*(θ-(1-u*j))

private theorem ring_coordinates {u v j k a h s q z θ : ℝ}
    (r : RingEquations u v j k a h s q z θ) (hh : 0<h) (ha : 0<a) :
    RingCoordinates u v j k a h s θ := by
  have un : u≠0 := by
    intro zero
    have first := r.first
    have angle := r.angle
    have bal := r.balance
    simp only [zero, zero_mul, sub_zero, zero_pow (by decide : 2 ≠ 0), add_zero] at first angle
    linarith only [first,angle,bal,r.positive]
  have lower := sq_pos_of_ne_zero un
  have keep : 1-θ ≠ 0 := by
    intro zero
    have eq := r.charge₁
    rw [zero,mul_zero] at eq
    exact (mul_pos lower (add_pos ha hh)).ne' eq
  have second : z*(s+(1-u^2-u^2*a)+(1-u^2)*q)=q*(q-h) := by
    apply mul_left_cancel₀ r.positive.ne'
    linear_combination -(s+(1-u^2-u^2*a)+(1-u^2)*q)*r.square + k*r.charge₂ + q*s*r.horizon
  have combined : a*s=q*h+(1-u^2)*z*(s+q) := by
    linear_combination r.denominator - second - u^2*r.square
  have factor : (u^2*a-(1-u^2)*θ)*(1-θ) = 0 := by
    linear_combination u^2*combined + q*r.charge₁ - (u^2*a-u^2*(1-u^2)*z)*r.balance -
      (1-u^2)*(1-θ)*r.angle
  have axis := sub_eq_zero.mp ((mul_eq_zero.mp factor).resolve_right keep)
  have total : u^2*(2*a+h) = 1-u^2 := by linear_combination r.charge₁ + axis
  have horizon : u^2*h = (1-u^2)*(1-2*θ) := by linear_combination r.charge₁ - axis
  have cpos : 0<1-u^2 := total ▸ mul_pos lower (by linarith)
  have θpos : 0<θ := pos_of_mul_pos_right (axis ▸ mul_pos lower ha) cpos.le
  have ratio : (2*a+h)*θ=a := by
    apply mul_left_cancel₀ lower.ne'
    linear_combination θ*total - axis
  have square : u^2*k^2=s*(θ-q) := by linear_combination u^2*r.square - s*r.angle
  have b : 1-u^2-u^2*a=u^2*(a+h) := by linear_combination -total
  have det : u^2*(a*s)=u^2*q^2-(u^2*s+(1-u^2-u^2*a))*(θ-q) := by
    linear_combination u^2*r.denominator - u^2*square + (1-u^2-u^2*a)*r.angle
  rw [b] at det
  have dq : a*s=q^2-(s+a+h)*(θ-q) := by
    apply mul_left_cancel₀ lower.ne'
    linear_combination det
  rw [r.balance] at dq
  have qeq : (1+2*a+h)*q=a+(1+h)*θ-θ^2 := by linear_combination -dq
  have qspin : q=(2-u^2)*θ*(1-θ) := by
    linear_combination u^2*qeq - q*total + axis + θ*horizon
  have sform : s=(1-θ)*(1-(2-u^2)*θ) := by linear_combination r.balance - qspin
  have coeff : s+(1-u^2-u^2*a)+(1-u^2)*q=(2-u^2)*(1-θ)*(1-u^2*θ) := by
    linear_combination r.balance - axis - u^2*qspin
  have hθ : 0<1-θ := pos_of_mul_pos_right (r.charge₁ ▸ mul_pos lower (add_pos ha hh)) cpos.le
  have kspin : k*(1-u^2*θ)=v*θ*s := by
    apply mul_left_cancel₀ (mul_pos (by linarith only [cpos] : 0<2-u^2) hθ).ne'
    linear_combination r.charge₂ - k*coeff + v*s*qspin
  exact ⟨r.positive,lower,sub_pos.mp cpos,θpos,ratio,axis,horizon,r.first ▸ qspin,sform,kspin,
    r.first ▸ square⟩

/-- Matching lengths and signed spins in the order with the finite axis on
the right. The side and the sign of its primitive representative are recorded
separately, for transport to either marked Weyl order. -/
def PomeranskySenkovParameter.MatchesNormalized (p : PomeranskySenkovParameter)
    (side : RingAxisSide) (reversed : Bool) (u v j k a h : ℝ) : Prop :=
  match p with
  | .single q => q.side=side ∧ q.reversedGenerator=reversed ∧ q.ω=u ∧ v=0 ∧
      q.axisLength=a ∧ q.horizonLength=h ∧ q.spin=j ∧ k=0
  | .double q => q.side=side ∧ q.reversedGenerator=reversed ∧ q.ω=u ∧ q.ω₂=v ∧
      q.axisLength=a ∧ q.horizonLength=h ∧ q.spin₁=j ∧ q.spin₂=k

private theorem member_of_coordinates {u v j k a h s θ : ℝ}
    (r : RingCoordinates u v j k a h s θ) (hh : 0<h) (ha : 0<a)
    (side : RingAxisSide) (reversed : Bool) :
    ∃ p : PomeranskySenkovParameter, p.MatchesNormalized side reversed u v j k a h := by
  let t := 2-u^2+h/a
  have inner : 1-u^2<t-1 := by dsimp only [t]; linarith only [div_pos hh ha]
  have tpos : 0<t := by linarith only [inner,r.upper]
  have cpos : 0<1-u^2 := sub_pos.mpr r.upper
  have tden : 0<t+u^2 := add_pos tpos r.lower
  have un : u≠0 := by
    intro zero
    have pos := r.lower
    simp [zero] at pos
  have horizon : a*(t-2+u^2)=h := by dsimp only [t]; field_simp; ring
  have inverse : (t+u^2)*θ=1 := by
    dsimp only [t]
    field_simp [ha.ne']
    linear_combination r.ratio
  have θeq : θ=1/(t+u^2) := (eq_div_iff tden.ne').mpr (by simpa only [mul_comm] using inverse)
  have axis : a*u^2*(t+u^2)=1-u^2 := by
    linear_combination (t+u^2)*r.axis + (1-u^2)*inverse
  have spin₁ : u*j*(t+u^2)^2=1+(t-1+2*u^2)*(t-1+u^2) := by
    have formula := r.firstSpin
    rw [θeq] at formula
    field_simp [tden.ne'] at formula
    linear_combination -formula
  have det : s*(t+u^2)^2=(t-1+u^2)*(t-2+2*u^2) := by
    rw [r.determinant,θeq]
    field_simp [tden.ne']
    ring
  have spin₂ : t*k=v*s := by
    have formula := r.secondSpin
    rw [θeq] at formula
    field_simp [tden.ne'] at formula
    linear_combination formula
  by_cases hv : v=0
  · have kz : k=0 := (mul_eq_zero.mp (by simpa [hv] using spin₂ : t*k=0)).resolve_left tpos.ne'
    have diff : s*(θ-(1-u*j))=0 := by simpa [kz] using r.square.symm
    have first := sub_eq_zero.mp ((mul_eq_zero.mp diff).resolve_left r.positive.ne')
    have endAngle : (2-u^2)*θ=1-u^2 := by
      apply mul_left_cancel₀ r.anglePositive.ne'
      linear_combination first + r.firstSpin
    have endAxis : a*(u^2*(2-u^2))=(1-u^2)^2 := by
      linear_combination (2-u^2)*r.axis + (1-u^2)*endAngle
    have endHorizon : h*(2-u^2)=1-u^2 := by
      apply mul_left_cancel₀ r.lower.ne'
      linear_combination (2-u^2)*r.horizon - 2*(1-u^2)*endAngle
    have endSpin : j*(u*(2-u^2))=1 := by linear_combination (2-u^2)*first - endAngle
    have two : 2-u^2≠0 := by linarith only [r.upper]
    let p : EmparanReallParameter := ⟨u,r.lower,r.upper,side,reversed⟩
    exact ⟨.single p,rfl,rfl,rfl,hv,
      (div_eq_iff (mul_ne_zero r.lower.ne' two)).mpr endAxis.symm,
      (div_eq_iff two).mpr endHorizon.symm,
      (div_eq_iff (mul_ne_zero un two)).mpr endSpin.symm,kz⟩
  · have sq : u^2*v^2*s=t^2*(θ-(1-u*j)) := by
      apply mul_left_cancel₀ r.positive.ne'
      linear_combination -u^2*(t*k+v*s)*spin₂ + t^2*r.square
    have delta : (θ-(1-u*j))*(t+u^2)^2=(u^2)^2-(t-2)*(1-u^2) := by
      linear_combination (t+u^2)*inverse + spin₁
    have vel : v^2*(u^2*(t-1+u^2)*(t-2+2*u^2))=t^2*(u^4-(t-2)*(1-u^2)) := by
      linear_combination (t+u^2)^2*sq - u^2*v^2*det + t^2*delta
    have den : 0<u^2*(t-1+u^2)*(t-2+2*u^2) :=
      mul_pos (mul_pos r.lower (by linarith only [inner])) (by linarith only [inner,r.lower])
    have numerator : 0<u^4-(t-2)*(1-u^2) :=
      pos_of_mul_pos_right (vel ▸ mul_pos (sq_pos_of_ne_zero hv) den) (sq_nonneg t)
    have outer : t<(1-u^2)+1/(1-u^2) := calc
      t < ((1-u^2)*(1-u^2)+1)/(1-u^2) := (lt_div_iff₀ cpos).mpr (by nlinarith only [numerator])
      _ = (1-u^2)+1/(1-u^2) := by field_simp
    let p : DoublySpinningRingParameter :=
      { ω := u, lower := r.lower, upper := r.upper, side := side, reversedGenerator := reversed,
        t := t, ω₂ := v, inner := inner, outer := outer, secondNonzero := hv,
        secondSquare := (eq_div_iff den.ne').mpr vel }
    have length : p.axisLength=a :=
      (div_eq_iff (mul_ne_zero r.lower.ne' tden.ne')).mpr (by linear_combination -axis)
    refine ⟨.double p,rfl,rfl,rfl,rfl,length,?_,?_,?_⟩
    · change p.axisLength*(t-2+u^2)=h
      rwa [length]
    · apply (div_eq_iff (mul_ne_zero un (pow_ne_zero 2 tden.ne'))).mpr
      linear_combination -spin₁
    · apply (div_eq_iff (mul_ne_zero tpos.ne' (pow_ne_zero 2 tden.ne'))).mpr
      linear_combination -v*det - (t+u^2)^2*spin₂

/-- The balanced four-rod equations invert to LT (256)–(259) or (266)–(270),
including both independent angular orientations and both Weyl markings. -/
theorem fourRod_chart_inverse (x : Params) (moduli : ModuliEquations 0 x) (hh : 0<lamH x)
    (ha : 0<x.lamD) (hd : 0<denominator 0 x) (bal : balance 0 x=0)
    (side : RingAxisSide) (reversed : Bool) :
    ∃ p : PomeranskySenkovParameter,
      p.MatchesNormalized side reversed x.w1 x.w2 x.j1 x.j2 x.lamD (lamH x) := by
  obtain ⟨s,q,z,θ,r⟩ := ring_equations x moduli ha hd bal
  exact member_of_coordinates (ring_coordinates r hh ha) hh ha side reversed

/-- In the standard Weyl order the first velocity and momentum have the
same nonzero sign. The transverse pair vanishes together at the boundary
and has the same nonzero sign throughout the open chart. -/
theorem fourRod_signed_momenta (x : Params) (moduli : ModuliEquations 0 x) (hh : 0<lamH x)
    (ha : 0<x.lamD) (hd : 0<denominator 0 x) (bal : balance 0 x=0) :
    0<x.w1*x.j1 ∧ ((x.w2=0 ∧ x.j2=0) ∨ 0<x.w2*x.j2) := by
  obtain ⟨s,q,z,θ,r⟩ := ring_equations x moduli ha hd bal
  have c := ring_coordinates r hh ha
  have gap : 0<1-θ :=
    pos_of_mul_pos_right (r.charge₁ ▸ mul_pos c.lower (add_pos ha hh)) (sub_nonneg.mpr c.upper.le)
  have den : 0<1-x.w1^2*θ := by
    linarith only [gap,mul_pos (sub_pos.mpr c.upper) c.anglePositive]
  refine ⟨by linarith only [r.first,r.balance,c.positive,c.anglePositive],?_⟩
  by_cases zero : x.w2=0
  · exact Or.inl ⟨zero,(mul_eq_zero.mp (by simpa [zero] using c.secondSpin)).resolve_right den.ne'⟩
  · have product : (x.w2*x.j2)*(1-x.w1^2*θ)=x.w2^2*θ*s := by
      linear_combination x.w2*c.secondSpin
    exact Or.inr (pos_of_mul_pos_left
      (product.symm ▸ mul_pos (mul_pos (sq_pos_of_ne_zero zero) c.anglePositive) c.positive) den.le)

#print axioms fourRod_chart_inverse
#print axioms fourRod_signed_momenta

end
end VacuumBlackHoles.PublishedGeometry
