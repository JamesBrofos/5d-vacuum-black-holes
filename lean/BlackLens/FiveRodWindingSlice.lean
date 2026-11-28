import BlackLens.FiveRodWindingMatrices

/-! The signed corner data on the second-spin-zero slice. The two gauges and
the last two skew entries are taken from the original three-dimensional matrices. -/
namespace BlackLens.FiveRod.Winding
noncomputable section
open Matrix
open scoped Matrix
set_option maxHeartbeats 0
set_option maxRecDepth 100000

structure Axes where
  d : ℝ
  e : ℝ
  h : ℝ
  x : ℝ
  t : ℝ
  K : ℝ

def axes (p : Data) : Axes :=
  ⟨p.lamD,p.e,p.h,p.f1,p.g1,p.j1*(p.f0+p.g0-p.h*p.w2)⟩
namespace Axes
variable (c : Axes)
def s := c.d+c.e
def Y := c.h+c.d
def Z := c.Y+c.e
def u (n : ℝ) := c.d+n*c.x
def P (n : ℝ) := n*c.d+(n-1)*c.e+(n^2-1)*c.x+n*(n-2)*c.t
def L := c.d*c.t+(c.d+c.t)*c.x
def T (n : ℝ) := (c.d+1)*(c.P n+(n-1)*c.e)-c.K
def qZ (n : ℝ) := (c.s+1)*c.P n-c.K
def N (n : ℝ) := c.e^2+c.u n*(c.e-c.t)+(n-1)*c.t*c.e
def N2 := c.x*(c.e-c.t)+c.e*c.t

def innerLower (n : ℝ) := -(c.u n*c.T n+c.x*c.Y^2)
def innerUpper (n : ℝ) := n*c.e^2*(c.d+1)+c.t*(n*c.T n+c.Y^2)
def outerLower (n : ℝ) := (c.s+1)*c.N n
def outerUpper (n : ℝ) := ((n-1)*c.e-c.u n)*c.qZ n+(c.e-c.x)*c.Z^2

def lowerD (n : ℝ) :=
  (c.h^2-n*c.K+n^3*(c.t+c.x))*c.L+
    n^2*(2*c.d^2*c.t+2*c.d^2*c.x+2*c.d*c.e*c.t+2*c.d*c.e*c.x-2*c.d*c.t^2+
      2*c.e*c.t*c.x-2*c.t^2*c.x)+
    n*(c.d^3+2*c.d^2*c.e-c.d^2*c.t+c.d*c.e^2-2*c.d*c.e*c.t-2*c.d*c.t*c.x-
      c.d*c.x^2+c.e^2*c.x-2*c.e*c.t*c.x-c.t*c.x^2)

end Axes
open Axes

private def top (n : ℝ) (p : Data) (a : Rod) (i : Corner) (r c : Fin 3) :=
  numerator n p a (endpoint p i) r c

private def outerSkew (n : ℝ) (p : Data) (r : Fin 3) :=
  let M := spectralNumerator n p (endpoint p .ER)
  M r 2 - M 2 r

local macro "expand_winding" : tactic =>
  `(tactic| (simp [top, outerSkew, numerator, spectralNumerator, adapt, product,
      Winding.forward_eq _ _ (by assumption), Winding.backward_eq _ _ (by assumption),
      Winding.forward, Winding.backward, basisInv, frame, winding, FourRod.basisInv,
      FourRod.infinityMatrix, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.vecMul_apply_eq_sum, Fin.sum_univ_three, rightPotential, endpoint,
      axes, Axes.innerLower, Axes.innerUpper, Axes.outerLower, Axes.outerUpper,
      Axes.lowerD, Axes.T, Axes.qZ, Axes.Y, Axes.Z, Axes.s, Axes.u, Axes.P,
      Axes.N, Axes.N2, Axes.L, Data.h, lamH, *] <;> ring))

theorem matrix_inner (n : ℝ) (p : Data) (hj : p.j2=0) :
    top n p .D .DE 2 2 = (axes p).innerUpper n ∧
    top n p .E .DE 2 2 = -(axes p).innerLower n ∧
    top n p .E .DE 2 1 = -p.g1*(axes p).innerLower n+p.e^2*(axes p).u n*(p.lamD+1) := by
  refine ⟨?_,?_,?_⟩ <;> expand_winding

theorem matrix_outer (n : ℝ) (p : Data) (hj : p.j2=0) :
    top n p .E .ER 2 2 = -(axes p).outerUpper n ∧
    top n p .R .ER 2 2 = (axes p).outerLower n := by
  constructor <;> expand_winding

theorem matrix_lowerD (n : ℝ) (p : Data) (hj : p.j2=0) :
    top n p .D .HD 2 1 = (axes p).lowerD n ∧
    (axes p).L*top n p .D .HD 2 2+p.lamD^2*n*(axes p).s^2 =
      (p.lamD+p.g1)*top n p .D .HD 2 1 := by
  constructor <;> expand_winding

theorem matrix_outerSkew (n : ℝ) (p : Data) (hj : p.j2=0) :
    p.j1*outerSkew n p 0-((axes p).s+1)*outerSkew n p 1 =
      (axes p).s*((axes p).N n*(axes p).qZ n+(axes p).N2*(axes p).Z^2) := by
  expand_winding

/-- The two residue products, retaining the lower gauge and last-pole skew remainders. -/
private theorem products (n : ℝ) (c : Axes) :
    c.innerUpper n*c.innerLower n - c.d*(c.d+1)*(c.e*c.Y)^2 =
      (c.t*c.innerLower n-c.e^2*c.u n*(c.d+1))*(n*c.T n+c.Y^2) ∧
    c.outerUpper n*c.outerLower n-c.s*(c.s+1)*(c.e*c.Z)^2 =
      (c.N n*c.qZ n+c.N2*c.Z^2)*(c.s+1)*((n-1)*c.e-c.u n) := by
  constructor
  · unfold Axes.innerUpper Axes.innerLower Axes.u
    ring
  · unfold Axes.outerUpper Axes.outerLower Axes.N Axes.N2 Axes.u Axes.s
    ring

/-- Necessary scalar equations on the joint locus. All length and residue square
roots have already been selected by the two strict lower residue signs. -/
structure JointAxes (n : ℝ) (c : Axes) (a b z : ℝ) : Prop where
  inner : 0<c.d
  outer : 0<c.e
  horizon : 0<c.h
  apos : 0<a
  increasing : a<b
  bone : b<1
  alen : a^2*(c.d+1)=c.d
  blen : b^2*(c.s+1)=c.s
  tcoord : c.t=c.e*z
  ucoord : c.u n=a*c.Y*z
  right : c.N n=b*c.e*c.Z
  innerValue : a*c.innerLower n=c.d*c.e*c.Y
  outerValue : b*c.outerUpper n=c.e*c.s*c.Z
  gaugeD : c.lowerD n=0
  spatialSkew : b*c.e*c.qZ n+c.N2*c.Z=0

/-- The hypotheses in the winding-one matrix theorem yield the general reduced equations. -/
theorem jointAxes_of_matrices (n : ℝ) (p : Data) (hj : p.j2=0) (hd : 0<p.lamD)
    (he : 0<p.e) (hh : 0<p.h) (hEm : 0<residue n p .E .DE) (hRm : 0<residue n p .R .ER)
    (gD : gaugeEntry n p .HD 1=0) (gE : gaugeEntry n p .DE 1=0)
    (s0 : skew n p .ER 0 2=0) (s1 : skew n p .ER 1 2=0)
    (gaps : innerGap n p=0 ∧ outerGap n p=0) :
    ∃ a b z, JointAxes n (axes p) a b z := by
  let c := axes p
  let r := 2*residue n p .E .DE
  let v := 2*residue n p .R .ER
  let a := r⁻¹
  let b := v⁻¹
  let z := c.t/c.e
  change 0<c.d at hd
  change 0<c.e at he
  change 0<c.h at hh
  have hS : 0<c.s := add_pos hd he
  have hY : 0<c.Y := add_pos hh hd
  have hZ : 0<c.Z := add_pos hY he
  have er : other p .ER (endpoint p .ER)=c.e*c.s*c.Z := by dsimp [c,axes,other,endpoint,Axes.s,Axes.Z,Axes.Y]; ring
  have de : other p .DE (endpoint p .DE)=-(c.d*c.e*c.Y) := by dsimp [c,axes,other,endpoint,Axes.Y]; ring
  have gdt : top n p .D .HD 2 1=0 := by
    simpa [gaugeEntry,entry,upper,top,other_ne p hh hd he] using gD
  have get : top n p .E .DE 2 1=0 := by
    simpa [gaugeEntry,entry,upper,top,other_ne p hh hd he] using gE
  have k0 : outerSkew n p 0=0 := by simpa [skew,outerSkew,other_ne p hh hd he] using s0
  have k1 : outerSkew n p 1=0 := by simpa [skew,outerSkew,other_ne p hh hd he] using s1
  obtain ⟨i,j,g⟩ := matrix_inner n p hj
  obtain ⟨o,q⟩ := matrix_outer n p hj
  have gd := (matrix_lowerD n p hj).1.symm.trans gdt
  have ks := matrix_outerSkew n p hj
  rw [k0,k1,mul_zero,mul_zero,sub_zero] at ks
  have k : c.N n*c.qZ n+c.N2*c.Z^2=0 := (mul_eq_zero.mp ks.symm).resolve_left hS.ne'
  have gg : c.t*c.innerLower n=c.e^2*c.u n*(c.d+1) := by
    change _ = -c.t*c.innerLower n+c.e^2*c.u n*(c.d+1) at g
    linarith only [get,g]
  obtain ⟨gi,go⟩ := gaps
  simp only [innerGap,outerGap,neg_eq_zero] at gi go
  have ri : c.innerUpper n=r*(c.d*c.e*c.Y) := by
    change top n p .D .DE 2 2/(2*other p .DE (endpoint p .DE))+
      top n p .E .DE 2 2/(2*other p .DE (endpoint p .DE))=0 at gi
    rw [de,i,j] at gi
    dsimp only [r]
    change _=2*(top n p .E .DE 2 2/(2*other p .DE (endpoint p .DE)))*_
    rw [de,j]
    field_simp [hd.ne',he.ne',hY.ne'] at gi ⊢
    linarith only [gi]
  have rj : c.innerLower n=r*(c.d*c.e*c.Y) := by
    change _=2*(top n p .E .DE 2 2/(2*other p .DE (endpoint p .DE)))*_
    rw [de,j]
    field_simp [hd.ne',he.ne',hY.ne']
    rfl
  have ro : c.outerUpper n=v*(c.e*c.s*c.Z) := by
    change top n p .E .ER 2 2/(2*other p .ER (endpoint p .ER))+
      top n p .R .ER 2 2/(2*other p .ER (endpoint p .ER))=0 at go
    rw [er,o,q] at go
    change _=2*(top n p .R .ER 2 2/(2*other p .ER (endpoint p .ER)))*_
    rw [er,q]
    field_simp [he.ne',hS.ne',hZ.ne'] at go ⊢
    linarith only [go]
  have rq : c.outerLower n=v*(c.e*c.s*c.Z) := by
    change _=2*(top n p .R .ER 2 2/(2*other p .ER (endpoint p .ER)))*_
    rw [er,q]
    field_simp [he.ne',hS.ne',hZ.ne']
    rfl
  have ⟨ia,ob⟩ := products n c
  rw [gg,sub_self,zero_mul,ri,rj] at ia
  rw [k,zero_mul,zero_mul,ro,rq] at ob
  have ar : r^2*c.d=c.d+1 := by
    apply mul_right_cancel₀ (show c.d*(c.e*c.Y)^2 ≠ 0 by positivity)
    linear_combination ia
  have br : v^2*c.s=c.s+1 := by
    apply mul_right_cancel₀ (show c.s*(c.e*c.Z)^2 ≠ 0 by positivity)
    linear_combination ob
  have hr : 0<r := mul_pos (by norm_num) hEm
  have hv : 0<v := mul_pos (by norm_num) hRm
  have ha : 0<a := inv_pos.mpr hr
  have hb : 0<b := inv_pos.mpr hv
  have ea : r*a=1 := mul_inv_cancel₀ hr.ne'
  have eb : v*b=1 := mul_inv_cancel₀ hv.ne'
  have al : a^2*(c.d+1)=c.d := by rw [← ar]; linear_combination c.d*(r*a+1)*ea
  have bl : b^2*(c.s+1)=c.s := by rw [← br]; linear_combination c.s*(v*b+1)*eb
  have ab : a<b := by
    have id : (b^2-a^2)*((c.d+1)*(c.s+1))=c.e := by
      unfold Axes.s at bl ⊢
      linear_combination (c.d+1)*bl - (c.d+c.e+1)*al
    have dif := pos_of_mul_pos_left (id.symm ▸ he : 0 < (b^2-a^2)*((c.d+1)*(c.s+1)))
      (show 0≤(c.d+1)*(c.s+1) by positivity)
    by_contra! h
    nlinarith only [dif,mul_nonneg (sub_nonneg.mpr h) (add_pos ha hb).le]
  have b1 : b<1 := by
    have id : (1-b^2)*(c.s+1)=1 := by linear_combination -bl
    have dif := pos_of_mul_pos_left (id.symm ▸ (zero_lt_one : (0:ℝ)<1)) (show 0≤c.s+1 by positivity)
    by_contra! h
    nlinarith only [dif,mul_nonneg (sub_nonneg.mpr h) (show 0≤b+1 by positivity)]
  have ht : c.t=c.e*z := by dsimp [z]; field_simp [he.ne']
  have inn : a*c.innerLower n = c.d*c.e*c.Y := by rw [rj]; linear_combination c.d*c.e*c.Y*ea
  have out : b*c.outerUpper n = c.e*c.s*c.Z := by rw [ro]; linear_combination c.e*c.s*c.Z*eb
  have right : c.N n=b*c.e*c.Z := by
    change (c.s+1)*c.N n=_ at rq
    apply mul_left_cancel₀ (show b*(c.s+1)≠0 by positivity)
    linear_combination b*rq + c.e*c.s*c.Z*eb - c.e*c.Z*bl
  have uc : c.u n=a*c.Y*z := by
    apply mul_left_cancel₀ (show c.e^2*(c.d+1) ≠ 0 by positivity)
    rw [ht,rj] at gg
    linear_combination -gg - (c.e^2*z*r*c.Y)*al + (c.d+1)*c.e^2*a*c.Y*z*ea
  refine ⟨a,b,z,hd,he,hh,ha,ab,b1,al,bl,ht,uc,right,inn,out,gd,?_⟩
  rw [right] at k
  apply mul_right_cancel₀ hZ.ne'
  linear_combination k

/-- At positive winding a positive lower D residue gives the strict jump inequality. -/
theorem lowerD_jump_neg (n : ℝ) (p : Data) (hn : 0<n) (hj : p.j2=0)
    (hd : 0<p.lamD) (he : 0<p.e) (hh : 0<p.h)
    (hm : 0<residue n p .D .HD) (gD : gaugeEntry n p .HD 1=0) :
    (axes p).L<0 := by
  have gd : top n p .D .HD 2 1=0 := by simpa [gaugeEntry,entry,upper,top,other_ne p hh hd he] using gD
  have hd0 : 0<other p .HD (endpoint p .HD) := by
    have e : other p .HD (endpoint p .HD)=p.h*p.lamD*(p.lamD+p.e) := by dsimp [other,endpoint]; ring
    rw [e]; positivity
  have pos : 0<top n p .D .HD 2 2 :=
    (div_pos_iff_of_pos_right (mul_pos (by norm_num) hd0)).mp hm
  have h := (matrix_lowerD n p hj).2
  rw [gd,mul_zero] at h
  have hs : 0<(axes p).s := add_pos hd he
  have neg : (axes p).L*top n p .D .HD 2 2<0 := by nlinarith only [h,mul_pos (mul_pos (sq_pos_of_pos hd) hn) (sq_pos_of_pos hs)]
  exact neg_of_mul_neg_left neg pos.le

#print axioms jointAxes_of_matrices
#print axioms lowerD_jump_neg
end
end BlackLens.FiveRod.Winding
