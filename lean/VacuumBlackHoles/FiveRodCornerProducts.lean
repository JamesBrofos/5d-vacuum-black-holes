import VacuumBlackHoles.FiveRodCornerMatrices
import VacuumBlackHoles.FiveRodCornerSymmetry
import VacuumBlackHoles.FiveRodReductionControls
import VacuumBlackHoles.RodData

/-! The two adjacent-residue products and the coupling between the two
positive residues, for the original five-rod matrices (arbitrary spins and winding). -/

namespace VacuumBlackHoles.FiveRod
noncomputable section
open Matrix CornerSpatial
open scoped Matrix

def cornerPressure (p : Data) (s : ℝ) :=
  1+1/s+p.j2*leftTime p/(s*(p.h+s))

def cornerQ (n : ℝ) (p : Data) (s : ℝ) :=
  -pr p (p.h+s) (lambda n p s)/(s*(p.h+s))

def cornerShift (n : ℝ) (p : Data) :=
  p.e*pr p (Z p) (D n)/(S p*Z p)

private def cross (u v : Vec) := u.1*v.2-u.2*v.1

private theorem detColumns (n : ℝ) (p : Data) (y : ℝ) (u v : Vec) :
    pr p y u*qr n p y v-qr n p y u*pr p y v =
    cross u v * (y*((y+1-p.h)*y+p.j2*leftTime p)) := by
  unfold pr qr cross timeTerm leftTime Data.h lamH
  ring

private theorem detBilinear (n : ℝ) (p : Data) (y : ℝ) (u v a b : Vec) :
    bilinear n p y u a * bilinear n p y v b-bilinear n p y u b * bilinear n p y v a =
    (Z p-y)*cross a b*(pr p y u*qr n p y v-qr n p y u*pr p y v) := by
  unfold bilinear cross
  ring

private theorem cross_inner (n : ℝ) (p : Data) :
    cross (sigma n p) (E n) = p.e ∧ cross (D n) (lambda n p p.lamD) = p.lamD := by
  constructor
  · simp [cross, sigma, E]
  · simp [cross, D, lambda]; ring

private theorem cross_outer (n : ℝ) (p : Data) :
    cross (nu n p) (lambda n p (S p)) = p.e^2*S p := by
  unfold cross nu lambda X S
  dsimp
  ring

private theorem gauges (n : ℝ) (p : Data) (hh : 0 < p.h) (hd : 0 < p.lamD)
    (he : 0 < p.e) (hs : SymmetricData n p) :
    bilinear n p (Y p) (lambda n p p.lamD) (sigma n p) = 0 ∧
    qr n p (Z p) (nu n p) = 0 := by
  have symE : top n p .E .DE 2 1 = top n p .E .DE 1 2 :=
    congrFun (congrFun (cornerNumerator_symmetric n p .E .DE hh hd he hs).eq 1) 2
  have symR : top n p .R .ER 2 1 = top n p .R .ER 1 2 :=
    congrFun (congrFun (cornerNumerator_symmetric n p .R .ER hh hd he hs).eq 1) 2
  obtain ⟨_,_,g,z⟩ := inner_entries n p
  obtain ⟨_,_,e,f⟩ := outer_entries n p
  constructor
  · rw [g,z] at symE
    exact neg_eq_zero.mp symE
  · rw [symR,f,sub_self] at e
    exact e.symm

private theorem signed_entries (n : ℝ) (p : Data) :
    -2*residue n p .D .DE = bilinear n p (Y p) (D n) (sigma n p)/(p.lamD*p.e*Y p) ∧
    2*residue n p .E .DE = bilinear n p (Y p) (lambda n p p.lamD) (E n)/(p.lamD*p.e*Y p) ∧
    -2*residue n p .E .ER = qr n p (Z p) (lambda n p (S p))/(p.e*S p*Z p) ∧
    2*residue n p .R .ER = pr p (Z p) (nu n p)/(p.e*S p*Z p) := by
  have inner : other p .DE (endpoint p .DE) = -(p.lamD*p.e*Y p) := by simp [other, endpoint,Y]; ring
  have outer : other p .ER (endpoint p .ER) = p.e*S p*Z p := by simp [other, endpoint,S,Z,Y];ring
  obtain ⟨d,e,_,_⟩ := inner_entries n p
  obtain ⟨f,g,_,_⟩ := outer_entries n p
  unfold top at d e f g
  refine ⟨?_,?_,?_,?_⟩ <;> simp only [residue, entry, inner, outer, d,e,f,g,
    div_eq_mul_inv, _root_.mul_inv_rev, inv_neg] <;> ring

/-- Each incident-axis product is a value of the same rational function;
the hypotheses use the full spectral symmetry (2020 Proposition 1). -/
theorem corner_products_of_spectral_symmetry (n : ℝ) (p : Data)
    (hh : 0 < p.h) (hd : 0 < p.lamD) (he : 0 < p.e) (hs : SymmetricData n p) :
    (-2*residue n p .D .DE)*(2*residue n p .E .DE) = cornerPressure p p.lamD ∧
    (-2*residue n p .E .ER)*(2*residue n p .R .ER) = cornerPressure p (S p) := by
  obtain ⟨d,e,f,g⟩ := signed_entries n p
  obtain ⟨g1,g2⟩ := gauges n p hh hd he hs
  obtain ⟨c1,c2⟩ := cross_inner n p
  have a := detBilinear n p (Y p) (D n) (lambda n p p.lamD) (sigma n p) (E n)
  rw [g1, mul_zero, sub_zero, c1, detColumns, c2] at a
  have b := detColumns n p (Z p) (nu n p) (lambda n p (S p))
  rw [g2, zero_mul, sub_zero, cross_outer] at b
  have hY : 0 < Y p := by unfold Y; positivity
  have hS : 0 < S p := by unfold S; positivity
  have hZ : 0 < Z p := by unfold Z; positivity
  have hZ' : p.h+S p = Z p := by unfold S Z Y; ring
  constructor
  · rw [d,e,div_mul_div_comm,a]
    unfold cornerPressure
    change _ = 1 + 1/p.lamD + p.j2*leftTime p / (p.lamD*Y p)
    field_simp [hd.ne',he.ne',hY.ne']
    unfold Z Y
    ring
  · rw [f,g,div_mul_div_comm,mul_comm (qr _ _ _ _) _, b]
    unfold cornerPressure
    rw [hZ']
    field_simp [hS.ne',he.ne',hZ.ne']
    unfold Z Y S
    ring

/-- Equation (1) in the joint-identity note, using the actual two lower-side
axis residues. Neither winding nor either spin is divided out. -/
theorem corner_coupling_of_spectral_symmetry (n : ℝ) (p : Data)
    (hh : 0 < p.h) (hd : 0 < p.lamD) (he : 0 < p.e) (hs : SymmetricData n p) :
    (2*residue n p .E .DE)*(2*residue n p .R .ER) =
      (2*residue n p .E .DE)*cornerShift n p +
      (2*residue n p .E .DE-cornerQ n p p.lamD)*cornerQ n p (S p) := by
  obtain ⟨_,e,_,g⟩ := signed_entries n p
  obtain ⟨g1,_⟩ := gauges n p hh hd he hs
  have hY : 0 < Y p := by unfold Y; positivity
  have hS : 0 < S p := by unfold S; positivity
  have hZ : 0 < Z p := by unfold Z; positivity
  have hZ' : p.h+S p = Z p := by unfold S Z Y; ring
  have gau : bilinear n p (Y p) (lambda n p p.lamD) (sigma n p) =
      p.e^2*pr p (Y p) (lambda n p p.lamD)+p.g1*bilinear n p (Y p) (lambda n p p.lamD) (E n) := by
    unfold bilinear sigma E Z
    dsimp
    ring
  have gg : p.g1*(2*residue n p .E .DE) = p.e*cornerQ n p p.lamD := by
    rw [e]
    unfold cornerQ
    change _ = p.e*(-pr p (Y p) (lambda n p p.lamD)/(p.lamD*Y p))
    field_simp [hd.ne',he.ne',hY.ne']
    linear_combination g1 - gau
  have remR : pr p (Z p) (nu n p) =
      p.e^2*pr p (Z p) (D n)+(p.g1-p.e)*pr p (Z p) (lambda n p (S p)) := by
    unfold pr nu D lambda S X
    dsimp
    ring
  have outer : 2*residue n p .R .ER = cornerShift n p+(1-p.g1/p.e)*cornerQ n p (S p) := by
    rw [g,remR]
    unfold cornerQ cornerShift
    rw [hZ']
    field_simp [he.ne',hS.ne',hZ.ne']
    ring
  rw [outer]
  field_simp [he.ne']
  linear_combination -(cornerQ n p (S p))*gg

#print axioms corner_products_of_spectral_symmetry
#print axioms corner_coupling_of_spectral_symmetry
end
end VacuumBlackHoles.FiveRod
