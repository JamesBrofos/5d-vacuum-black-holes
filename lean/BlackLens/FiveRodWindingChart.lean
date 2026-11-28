import BlackLens.FiveRodWindingSlice

/-! Homogeneous cleared forms of the common-endpoint equations. -/
namespace BlackLens.FiveRod.Winding
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def spatial (unit n d e Y u x t a b z : ℝ) :=
  let P := n*d+(n-1)*e+(n^2-1)*x+n*(n-2)*t
  b*(-d*e*Y-a*x*Y^2+a*u*e*(P-(n-1)*(d+unit)))+
    a*u*(x*(1-z)+t)*(Y+e)

theorem spatial_scale (l n d e Y u x t a b z : ℝ) :
    spatial l n (l*d) (l*e) (l*Y) (l*u) (l*x) (l*t) a b z =
      l^3*spatial 1 n d e Y u x t a b z := by unfold spatial; ring

theorem spatial_zero (n : ℝ) (c : Axes) (a b z : ℝ) (H : JointAxes n c a b z) :
    spatial 1 n c.d c.e c.Y (c.u n) c.x c.t a b z=0 := by
  have inner := H.innerValue
  have skew := H.spatialSkew
  have q : c.qZ n=c.T n+c.e*(c.P n-(n-1)*(c.d+1)) := by
    unfold Axes.qZ Axes.T Axes.s
    ring
  rw [q] at skew
  have n2 : c.N2=c.e*(c.x*(1-z)+c.t) := by
    unfold Axes.N2
    rw [H.tcoord]
    ring
  rw [n2] at skew
  apply mul_left_cancel₀ H.outer.ne'
  unfold spatial
  unfold Axes.innerLower at inner
  unfold Axes.Z at skew
  unfold Axes.P at skew
  linear_combination a*c.u n*skew + b*c.e*inner

def delta (a b z : ℝ) := b-a*z+a*z^2
def horizonNum (n b z : ℝ) := 1-b+(n-1)*z
def lengthScale (a b z : ℝ) := (1-a^2)*(1-b^2)*delta a b z
def dNum (a b z : ℝ) := a^2*(1-b^2)*delta a b z
def eNum (a b z : ℝ) := (b^2-a^2)*delta a b z
def yNum (n a b z : ℝ) := (b^2-a^2)*horizonNum n b z

theorem delta_pos {a b : ℝ} (ha : 0<a) (hab : a<b) (z : ℝ) : 0<delta a b z := by
  unfold delta
  nlinarith only [mul_nonneg ha.le (sq_nonneg (2*z-1)),hab,ha]

theorem horizon_coord (n : ℝ) (c : Axes) (a b z : ℝ) (H : JointAxes n c a b z) :
    c.Y*delta a b z=c.e*horizonNum n b z := by
  apply mul_left_cancel₀ H.outer.ne'
  have right := H.right
  unfold Axes.N Axes.Z at right
  rw [H.ucoord,H.tcoord] at right
  unfold delta horizonNum
  linear_combination -right

theorem horizonNum_pos (n : ℝ) (c : Axes) (a b z : ℝ) (H : JointAxes n c a b z) :
    0<horizonNum n b z := by
  have pos := mul_pos (add_pos H.horizon H.inner) (delta_pos H.apos H.increasing z)
  exact pos_of_mul_pos_right ((horizon_coord n c a b z H) ▸ pos) H.outer.le

theorem scaled_axes (n : ℝ) (c : Axes) (a b z : ℝ) (H : JointAxes n c a b z) :
    let l := n*lengthScale a b z
    let d := dNum a b z
    let e := eNum a b z
    let Y := yNum n a b z
    let u := a*Y*z
    l*c.d=n*d ∧ l*c.e=n*e ∧ l*c.Y=n*Y ∧ l*c.u n=n*u ∧ l*c.x=u-d ∧ l*c.t=n*e*z := by
  dsimp only
  have al := H.alen
  have bl := H.blen
  unfold Axes.s at bl
  have d : lengthScale a b z*c.d=dNum a b z := by
    unfold lengthScale dNum
    linear_combination -(1-b^2)*delta a b z*al
  have e : lengthScale a b z*c.e=eNum a b z := by
    unfold lengthScale eNum
    linear_combination -(1-a^2)*delta a b z*bl+(1-b^2)*delta a b z*al
  have y : lengthScale a b z*c.Y=yNum n a b z := by
    unfold lengthScale yNum
    linear_combination (1-a^2)*(1-b^2)*horizon_coord n c a b z H -
      (1-a^2)*horizonNum n b z*bl + (1-b^2)*horizonNum n b z*al
  have u : lengthScale a b z*c.u n=a*yNum n a b z*z := by
    rw [H.ucoord,← y]
    ring
  refine ⟨by linear_combination n*d, by linear_combination n*e, by linear_combination n*y,
    by linear_combination n*u, ?_, ?_⟩
  · unfold Axes.u at u
    linear_combination u-d
  · rw [H.tcoord]
    linear_combination n*z*e

end BlackLens.FiveRod.Winding
