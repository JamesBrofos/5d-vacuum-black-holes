import VacuumBlackHoles.SameSideGlobalCorners
import VacuumBlackHoles.FiveRodOuterMoments

/-! Original normalized five-rod matrices with an arbitrary unimodular inner
axis frame. The terminal smooth axis is oriented as (m,1). Spatial exterior
jumps may take any values, including the asymptotically prescribed ones. -/
namespace VacuumBlackHoles.SameSide.Pair
noncomputable section
open Matrix
open scoped Matrix

abbrev Mat := SameSide.Mat ℝ
abbrev Index := FiveRod.Rod
abbrev Junction := FiveRod.Corner
abbrev RawCorner := SameSide.Corner ℝ
abbrev RawRod := SameSide.Rod ℝ

structure Data extends FiveRod.Data where
  innerFrame : Frame ℝ
  m : ℝ
  leftX : ℝ
  rightX : ℝ

def Data.charges (p : Data) : SameSide.Data ℝ := ⟨p.j1,p.j2,p.w1,p.w2,[]⟩
abbrev Data.h (p : Data) := p.toData.h
abbrev Data.Y (p : Data) := FiveRod.CornerSpatial.Y p.toData
abbrev Data.Z (p : Data) := FiveRod.CornerSpatial.Z p.toData
abbrev Data.atY (p : Data) := FiveRod.endpoint p.toData
def Data.Beta (p : Data) := p.w2-p.innerFrame.inv 2 2*p.f0-p.g0
def Data.alpha (p : Data) := p.w1-p.innerFrame.inv 2 1*p.f0-p.m*p.g0

def swapFrame : Frame ℝ :=
  ⟨!![1,0,0;0,0,1;0,1,0],!![1,0,0;0,0,1;0,1,0]⟩

def Data.rod (p : Data) : Index → RawRod
  | .L => leftRod (p.Beta,p.leftX)
  | .H => p.charges.horizon
  | .D => ⟨p.innerFrame,p.lamD,(0,0),(p.f0,p.f1)⟩
  | .E => finiteRod ⟨p.m,p.e,p.g0,p.g1⟩
  | .R => ⟨swapFrame,0,(-p.alpha,p.rightX),(0,0)⟩

def Data.corner (p : Data) (i : Junction) : RawCorner :=
  ⟨p.atY i,p.rod (FiveRod.lower i),p.rod (FiveRod.upper i)⟩

def Data.prefix (p : Data) : Index → List RawCorner
  | .L => []
  | .H => [p.corner .LH]
  | .D => [p.corner .LH,p.corner .HD]
  | .E => [p.corner .LH,p.corner .HD,p.corner .DE]
  | .R => [p.corner .LH,p.corner .HD,p.corner .DE,p.corner .ER]

def Data.suffix (p : Data) : Index → List RawCorner
  | .L => p.prefix .R
  | .H => [p.corner .HD,p.corner .DE,p.corner .ER]
  | .D => [p.corner .DE,p.corner .ER]
  | .E => [p.corner .ER]
  | .R => []

def Data.num (p : Data) (a : Index) := numerator (p.prefix a) (p.suffix a) (p.rod a)
def Data.other (p : Data) (i : Junction) := FiveRod.other p.toData i (p.atY i)
def Data.pole (p : Data) (a : Index) (i : Junction) := (p.other i)⁻¹ • p.num a (p.atY i)
def Data.r (p : Data) (a : Index) (i : Junction) := p.num a (p.atY i) 2 2/(2*p.other i)
def Data.spectral (p : Data) (y : ℝ) := infinityForm*forwardProduct (p.prefix .R) y

structure Signed (p : Data) : Prop where
  d : 0<p.lamD
  e : 0<p.e
  horizon : 0<p.h
  frame : Axial p.innerFrame
  timeBasis : p.innerFrame.basis 0 0=1
  symmetry : ∀ y, (p.spectral y).IsSymm
  l : p.r .L .LH<0
  hm : p.r .H .LH<0
  dm : 0<p.r .D .HD
  em : 0<p.r .E .DE
  ep : p.r .E .ER<0
  r : 0<p.r .R .ER

theorem swap_axial : Axial swapFrame := by
  exact right_axial (⟨0,0,0,0,[]⟩ : SameSide.Data ℝ)

theorem valid_rods (p : Data) (h : Signed p) (a : Index) : (p.rod a).toFrame.Valid := by
  cases a with
  | L => exact left_valid _
  | H => exact horizon_valid _
  | D => exact h.frame.valid
  | E => exact (finite_axial _).valid
  | R => exact swap_axial.valid

theorem valid_corner (p : Data) (h : Signed p) (i : Junction) : validCorner (p.corner i) :=
  ⟨valid_rods _ h _,valid_rods _ h _⟩

theorem num_symmetric (p : Data) (h : Signed p) (a : Index) (y : ℝ) : (p.num a y).IsSymm := by
  have eq : p.prefix a++p.suffix a=p.prefix .R := by cases a <;> rfl
  apply numerator_symmetric
  · intro c hc
    cases a <;> simp only [Data.prefix,List.mem_nil_iff,List.mem_cons,or_false] at hc <;>
      rcases hc with rfl|rfl|rfl|rfl <;> exact valid_corner _ h _
  · intro z;rw [eq];exact h.symmetry z

theorem other_ne (p : Data) (h : Signed p) (i : Junction) : p.other i≠0 :=
  FiveRod.other_ne p.toData h.horizon h.d h.e i

theorem outer_product (p : Data) (h : Signed p) :
    (-2*p.r .E .ER)*(2*p.r .R .ER)=pressure p.charges p.Beta (p.lamD+p.e) := by
  let D := p.rod .D
  let c := p.corner .ER
  let mid := [p.corner .DE]
  have dAx : Axial D.toFrame := h.frame
  have mAx : ∀ k∈mid, axialCorner k := by
    intro k hk
    have e : k=p.corner .DE := by simpa [mid] using hk
    subst k;exact ⟨h.frame,finite_axial _⟩
  have cc : axialCorner c := ⟨finite_axial _,swap_axial⟩
  have zpos : 0<p.Z := add_pos (add_pos h.horizon h.d) h.e
  have tC : c.atY-p.charges.h = p.lamD+p.e := by
    change (p.h+p.lamD+p.e)-p.h=p.lamD+p.e;ring
  have nz : poleFactors ((firstSteps p.charges (p.Beta,p.leftX) D++mid)++[]) c.atY≠0 := by
    simp only [List.append_nil,firstSteps,mid,List.cons_append,List.nil_append,poleFactors_cons,
      poleFactors_nil,mul_one,sub_zero]
    change p.Z*((p.Z-p.h)*(p.Z-p.Y))≠0
    exact mul_ne_zero zpos.ne' (mul_ne_zero (by change p.h+p.lamD+p.e-p.h≠0;linarith [h.d,h.e])
      (by change p.h+p.lamD+p.e-(p.h+p.lamD)≠0;linarith [h.e]))
  have sym : ∀ y, (infinityForm*forwardProduct
      ((firstSteps p.charges (p.Beta,p.leftX) D++mid)++c::[]) y).IsSymm := h.symmetry
  have eq := corner_product_of_global_symmetry p.charges (p.Beta,p.leftX) D mid c [] dAx mAx cc
    (by simp) zpos.ne' (by rw [tC];exact (add_pos h.d h.e).ne') nz sym
  have cr : axisCross c.left.toFrame c.right.toFrame= -1 := by simp [c,Data.corner,Data.rod,
    FiveRod.lower,FiveRod.upper,axisCross,finiteRod,swapFrame]
  dsimp only at eq
  rw [tC,cr] at eq
  have den : poleFactors ((firstSteps p.charges (p.Beta,p.leftX) D++mid)++[]) c.atY=p.other .ER := by
    simp [firstSteps,mid,c,Data.corner,Data.other,poleFactors,FiveRod.other,FiveRod.endpoint,
      show p.charges.h=p.h from rfl]
    ring
  have ln : numerator (firstSteps p.charges (p.Beta,p.leftX) D++mid) [c] c.left c.atY = p.num .E (p.atY .ER) := rfl
  have rn : numerator ((firstSteps p.charges (p.Beta,p.leftX) D++mid)++[c]) [] c.right c.atY = p.num .R (p.atY .ER) := rfl
  simpa only [leftResidue,rightResidue,den,neg_one_sq,one_mul,Data.r,ln,rn] using eq

#print axioms outer_product
end
end VacuumBlackHoles.SameSide.Pair
