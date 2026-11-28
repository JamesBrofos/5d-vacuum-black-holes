import BlackLens.FiveRodOneAxisRows
import BlackLens.FiveRodOneAxesScalar
import BlackLens.FiveRodRotatingSymmetry

/-! Winding-one joint balance with both spins, proved on the original matrix system. -/
namespace BlackLens.FiveRod.OneAxes
noncomputable section
open Matrix CornerSpatial OuterGram
open scoped Matrix

def axesInfinity : Mat := !![0,-1,1; -1,-1,0; 1,0,1]

private def sumAxes (p : Data) := axesPole p .LH+axesPole p .HD+axesPole p .DE+axesPole p .ER

private theorem raw_moment (p : Data) (i j : Fin 3) :
    sumAxes p i j = moment p (fun y => axesNum p y i j) := by
  simp [sumAxes,axesPole,moment,div_eq_mul_inv,mul_comm]

theorem axes_sum (p : Data) (h : SignedCorners 1 p) : sumAxes p=axesInfinity := by
  let c (j : Fin 3) := -(jump 1 p .H 1 j+jump 1 p .H 2 j)
  have hw (y : ℝ) (j : Fin 3) : horizonRow p y j =
      y*((1:Mat) 1 j+(1:Mat) 2 j)+c j := by
    simp [horizonRow,finiteNum,signedJump,poleAt,FiniteRod.lo,endpoint,c];ring
  let k := (leftPotential p .LH).2-(rightPotential 1 p .ER).2
  let b := k+c 2
  let f := (leftPotential p .LH).1*c 0+k*c 1
  have tm (y : ℝ) : timeColumn p y (horizonRow p y)=y^2+b*y+f := by
    simp [timeColumn,hw,b,f,k];ring
  have wh (y : ℝ) : horizonRow p y 1=y+c 1 := by simp [hw]
  have m00 : sumAxes p 0 0=0 := by
    rw [raw_moment]
    convert cubic_moment p h.horizon h.inner h.outer 0 (c 1-2*Z p-b+Y p+p.g1)
      ((Z p)^2-2*Z p*c 1-f+(Y p+p.g1)*b) ((Z p)^2*c 1+(Y p+p.g1)*f) using 1
    apply congrArg (moment p);funext y
    simp [axesNum,tm,wh,eta,zeta,delta,endpoint,Z,Y];ring
  have m01 : sumAxes p 0 1= -1 := by
    rw [raw_moment]
    convert cubic_moment p h.horizon h.inner h.outer (-1) (Y p-b) (Y p*b-f) (Y p*f) using 1
    apply congrArg (moment p);funext y
    simp [axesNum,tm,eta];ring
  have m02 : sumAxes p 0 2=1 := by
    rw [raw_moment]
    convert cubic_moment p h.horizon h.inner h.outer 1 (c 1-Y p-Z p)
      (Y p*Z p-(Y p+Z p)*c 1) (Y p*Z p*c 1) using 1
    apply congrArg (moment p);funext y
    simp [axesNum,wh,eta,delta,endpoint,Z,Y];ring
  have total := total_gram 1 p h.horizon h.inner h.outer
  have m11 : sumAxes p 1 1= -1 := by
    simpa [sumAxes,totalPole,axesPole,gramPole,axesNum,infinityGram] using
      congrFun (congrFun total 2) 2
  have m12 : sumAxes p 1 2=0 := by
    simpa [sumAxes,totalPole,axesPole,gramPole,axesNum,infinityGram] using
      congrFun (congrFun total 2) 1
  have m22 : sumAxes p 2 2=1 := by
    simpa [sumAxes,totalPole,axesPole,gramPole,axesNum,infinityGram] using
      congrFun (congrFun total 1) 1
  ext i j
  fin_cases i <;> fin_cases j <;>
    first | exact m00 | exact m01 | exact m02 | exact m11 | exact m12 | exact m22

def remaining (r u z : ℝ) : Mat :=
  !![r+u*(1-z)^2, u*(1-z)-1,1;
     u*(1-z)-1,u-1-r,r*z;
     1,r*z,1-u-r*z^2]

private theorem on_balance (p : Data) (h : SignedCorners 1 p)
    (hin : residue 1 p .D .DE + residue 1 p .E .DE=0)
    (hout : residue 1 p .E .ER + residue 1 p .R .ER=0) :
    axesPole p .LH+axesPole p .HD =
      remaining (2*residue 1 p .E .DE) (2*residue 1 p .R .ER) (zJump p) := by
  have eq : axesPole p .LH+axesPole p .HD =
      (sumAxes p-axesPole p .ER)-axesPole p .DE := by unfold sumAxes;abel
  rw [eq,axes_sum p h,axes_inner p h,axes_outer p h]
  rw [show residue 1 p .D .DE = -residue 1 p .E .DE by linarith,
    show residue 1 p .E .ER = -residue 1 p .R .ER by linarith]
  ext i j;fin_cases i <;> fin_cases j <;> simp [axesInfinity,remaining,outerSquare]
  all_goals first | (left;ring) | ring

private def pair (M : Mat) (x y : Fin 3 → ℝ) := dotProduct x (M *ᵥ y)

private theorem two_form (c d : ℝ) (H D x y : Fin 3 → ℝ) :
    pair (c • outerSquare H+d • outerSquare D) x y =
      c*dotProduct x H*dotProduct y H + d*dotProduct x D*dotProduct y D := by
  simp [pair,Matrix.mulVec,dotProduct,Fin.sum_univ_three,outerSquare];ring

private theorem two_det (c d : ℝ) (H D : Fin 3 → ℝ) :
    (c • outerSquare H+d • outerSquare D).det = 0 := by
  simp [Matrix.det_fin_three,outerSquare];ring

private theorem evaluated (h d e r u z : ℝ) :
    let A := remaining r u z
    let v₀ : Fin 3 → ℝ := ![-(h+d),h+d+e*z,h+d+e]
    let vₕ : Fin 3 → ℝ := ![-d,d+e*z,d+e]
    pair A v₀ vₕ = d*(h+d)*r*(z*(2-z))+(e^2-(d+e)*(h+d+e)*u)*(1-z^2) ∧
    pair A vₕ vₕ = d^2*r*(z*(2-z))+(e^2-(d+e)^2*u)*(1-z^2) := by
  constructor <;> simp [pair,Matrix.mulVec,dotProduct,Fin.sum_univ_three,remaining] <;> ring

private theorem evaluated_det (r k z : ℝ) :
    (remaining r (1+k*r) z).det = k*r^3*((1-z^2)-k*(z*(2-z)))-
      r*(k*r+1)*(1-z^2)*(k+z^2-1) := by
  simp [remaining, Matrix.det_fin_three];ring

private theorem current_kernels (p : Data) (h : SignedCorners 1 p) :
    axisKernel p (endpoint p .LH) = ![-(p.h+p.lamD),p.h+p.lamD+p.e*zJump p,p.h+p.lamD+p.e] ∧
    axisKernel p (endpoint p .HD) = ![-p.lamD,p.lamD+p.e*zJump p,p.lamD+p.e] := by
  have cg : p.e*zJump p=p.g1 := by unfold zJump;field_simp [h.outer.ne']
  rw [cg]
  constructor <;> ext i <;> fin_cases i <;> simp [axisKernel,zeta,eta,delta,endpoint,Y] <;> ring

/-- No simultaneous balance at winding one; the hypotheses allow unrestricted
angular velocities and angular momenta. -/
theorem winding_one_all_spins (p : Data) (h : SignedCorners 1 p)
    (hl : residue 1 p .L .LH < 0) (hhm : residue 1 p .H .LH < 0)
    (hdm : 0 < residue 1 p .D .HD)
    (hin : residue 1 p .D .DE + residue 1 p .E .DE=0)
    (hout : residue 1 p .E .ER + residue 1 p .R .ER=0) : False := by
  let r := 2*residue 1 p .E .DE
  let u := 2*residue 1 p .R .ER
  let z := zJump p
  let k := (u-1)/r
  let c := 2*residue 1 p .H .LH
  let d := 2*residue 1 p .D .HD
  have rp : 0<r := by dsimp [r];linarith [h.eMinus]
  have up : 0<u := by dsimp [u];linarith [h.rMinus]
  have hp : 1<cornerPressure p (S p) := by
    have sp : 0<S p := add_pos h.inner h.outer
    linarith [signed_corner_pressure_ge 1 p h.horizon h.inner h.outer h.symmetry hl (S p) sp,
      one_div_pos.mpr sp]
  have o := (corner_products_of_spectral_symmetry 1 p h.horizon h.inner h.outer h.symmetry).2
  have oq : -2*residue 1 p .E .ER = u := by dsimp [u];linarith
  rw [oq] at o
  have hu : 1<u := by
    by_contra! bad
    have bound := mul_self_le_mul_self up.le bad
    change u*u=cornerPressure p (S p) at o
    nlinarith
  have ku : u=1+k*r := by dsimp [k];field_simp [rp.ne'];ring
  have lower := complementary_outer_bound p h hl hhm hdm
  rw [oq] at lower
  have kl : p.h+p.lamD < k*(p.h+p.lamD+p.e) := by
    dsimp [k];field_simp [rp.ne']
    change Y p*r < Z p*(u-1) at lower
    unfold Z Y at lower;linarith
  obtain ⟨H,hH,kH⟩ := earlier_column p h .H (by decide)
  obtain ⟨D,hD,kD⟩ := earlier_column p h .D (by decide)
  change axesPole p .LH = c • outerSquare H at hH
  change axesPole p .HD = d • outerSquare D at hD
  have A := on_balance p h hin hout
  rw [hH,hD] at A
  change c • outerSquare H+d • outerSquare D=remaining r u z at A
  obtain ⟨v₀,vₕ⟩ := current_kernels p h
  change dotProduct (axisKernel p (endpoint p .LH)) H = 0 at kH
  change dotProduct (axisKernel p (endpoint p .HD)) D = 0 at kD
  rw [v₀] at kH;rw [vₕ] at kD
  obtain ⟨E0,Eh⟩ := evaluated p.h p.lamD p.e r u z
  have hd : 0<d := by dsimp [d];linarith
  have hc : c<0 := by dsimp [c];linarith
  apply one_axes_scalar_contradiction p.lamD p.e p.h r u z k h.inner h.outer h.horizon rp hu ku kl
  · rw [←E0,←A,two_form]
    change dotProduct ![-(p.h+p.lamD),p.h+p.lamD+p.e*z,p.h+p.lamD+p.e] H=0 at kH
    change dotProduct ![-p.lamD,p.lamD+p.e*z,p.lamD+p.e] D=0 at kD
    rw [kH,kD];ring
  · rw [←Eh,←A,two_form]
    change dotProduct ![-p.lamD,p.lamD+p.e*z,p.lamD+p.e] D=0 at kD
    rw [kD]
    nlinarith [mul_nonpos_of_nonpos_of_nonneg hc.le
      (sq_nonneg (dotProduct ![-p.lamD,p.lamD+p.e*z,p.lamD+p.e] H))]
  · have m := two_signed_minor c d H D hc hd 1 2
    rw [A] at m
    have val : principalMinor (remaining r u z) 1 2= -r*(u-1)*(k+z^2-1) := by
      rw [ku];simp [principalMinor,remaining];ring
    rw [val] at m
    by_contra! bad
    nlinarith [mul_neg_of_pos_of_neg (mul_pos rp (sub_pos.mpr hu)) bad]
  · have d0 := two_det c d H D
    rw [A,ku,evaluated_det] at d0
    linarith

/-- Every integer winding in the same-side five-rod family. -/
theorem all_windings_no_joint_balance (n : ℤ) (p : Data) (h : SignedCorners (n:ℝ) p)
    (hl : residue n p .L .LH < 0) (hhm : residue n p .H .LH < 0)
    (hdm : 0 < residue n p .D .HD)
    (hin : residue n p .D .DE + residue n p .E .DE=0)
    (hout : residue n p .E .ER + residue n p .R .ER=0) : False := by
  by_cases h1 : n=1
  · subst n
    simp only [Int.cast_one] at h hl hhm hdm hin hout
    exact winding_one_all_spins p h hl hhm hdm hin hout
  exact (integer_outer_unbalanced n h1 p h hl hhm hdm).ne hout

theorem rotating_one_axes_witness :
    SignedCorners 1 rationalRotatingWitness ∧ residue 1 rationalRotatingWitness .L .LH < 0 ∧
    residue 1 rationalRotatingWitness .H .LH < 0 ∧ 0 < residue 1 rationalRotatingWitness .D .HD ∧
    0 < rationalRotatingWitness.j1 := by
  obtain ⟨hs,hl,hh,hd⟩ := rotatingWitness_signed_symmetric
  exact ⟨hs,hl,hh,hd,rotatingWitness_lengths_spin.2.2.2.1⟩

#print axioms all_windings_no_joint_balance
#print axioms rotating_one_axes_witness
#print axioms axes_sum
#print axioms winding_one_all_spins
end
end BlackLens.FiveRod.OneAxes
