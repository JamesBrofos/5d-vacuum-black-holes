import BlackLens.FiveRodWindingChart

/-! Cleared equations for elimination in nonpositive winding. Each is homogeneous
when the original unit of mass receives the same scaling as the lengths. -/
namespace BlackLens.FiveRod.Winding.Negative
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def spatialP (n d e x t : ℝ) := n*d+(n-1)*e+(n^2-1)*x+n*(n-2)*t

def timeNum (unit n d e Y u x t a : ℝ) :=
  a*u*(d+unit)*(spatialP n d e x t+(n-1)*e)+a*x*Y^2+d*e*Y

def atD (unit n d e Y u x t a : ℝ) :=
  let h := Y-d
  let K := timeNum unit n d e Y u x t a
  let L := d*t+(d+t)*x
  (a*u*(h^2+n^3*unit*(t+x))-n*K)*L+unit*a*u*(
    n^2*(2*d^2*t+2*d^2*x+2*d*e*t+2*d*e*x-2*d*t^2+2*e*t*x-2*t^2*x)+
    n*(d^3+2*d^2*e-d^2*t+d*e^2-2*d*e*t-2*d*t*x-d*x^2+e^2*x-2*e*t*x-t*x^2))

def atE (unit n d e Y u x t a b : ℝ) :=
  let s := d+e
  let Z := Y+e
  let K := timeNum unit n d e Y u x t a
  b*((n-1)*e-u)*(a*u*(s+unit)*spatialP n d e x t-K)+a*u*(b*(e-x)*Z^2-e*s*Z)

theorem homogeneousD (L n d e Y u x t a : ℝ) :
    atD L n (L*d) (L*e) (L*Y) (L*u) (L*x) (L*t) a =
    L^5*atD 1 n d e Y u x t a := by unfold atD timeNum spatialP; ring

theorem homogeneousE (L n d e Y u x t a b : ℝ) :
    atE L n (L*d) (L*e) (L*Y) (L*u) (L*x) (L*t) a b =
    L^4*atE 1 n d e Y u x t a b := by unfold atE timeNum spatialP; ring

theorem zero_components (n : ℝ) (c : Axes) (a b z : ℝ) (J : JointAxes n c a b z) :
    atD 1 n c.d c.e c.Y (c.u n) c.x c.t a=0 ∧
    atE 1 n c.d c.e c.Y (c.u n) c.x c.t a b=0 := by
  have k : timeNum 1 n c.d c.e c.Y (c.u n) c.x c.t a=a*c.u n*c.K := by
    have h := J.innerValue
    unfold Axes.innerLower Axes.T Axes.P at h
    unfold timeNum spatialP
    linear_combination -h
  constructor
  · have eq := J.gaugeD
    unfold Axes.lowerD Axes.L at eq
    unfold atD
    rw [k]
    unfold Axes.Y
    linear_combination a*c.u n*eq
  · have eq := J.outerValue
    unfold Axes.outerUpper Axes.qZ Axes.P Axes.s Axes.Z at eq
    unfold atE
    rw [k]
    unfold spatialP
    linear_combination a*c.u n*eq

theorem linearFactor_ne (m : ℝ) (c : Axes) (a b z : ℝ) (hm : 0≤m)
    (J : JointAxes (-1-m) c a b z) : a*(b+m+1)*z-(m+2)*b≠0 := by
  have bp := J.apos.trans J.increasing
  have pos : 0<b+m+1 := by linarith
  have ac : a*(b+m+1)<b*(b+m+1) := mul_lt_mul_of_pos_right J.increasing pos
  have bc : b*(b+m+1)<b*(m+2) := by apply mul_lt_mul_of_pos_left _ bp; linarith [J.bone]
  have pre : 0<a*(b+m+1) := mul_pos J.apos pos
  intro eq
  have z1 : 1<z := by
    by_contra! h
    have := mul_le_mul_of_nonneg_left h pre.le
    nlinarith only [this,eq,ac,bc]
  have posY := horizonNum_pos _ c a b z J
  unfold horizonNum at posY
  have e := mul_pos (show 0<m+2 by linarith) (sub_pos.mpr z1)
  nlinarith only [e,posY,bp,hm]

end BlackLens.FiveRod.Winding.Negative
