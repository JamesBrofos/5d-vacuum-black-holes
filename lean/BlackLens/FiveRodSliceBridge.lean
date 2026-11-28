import BlackLens.FiveRodMatrices
import BlackLens.FiveRodSliceData

/-! The winding-one spatial gauges and last spectral pole, from the five common-endpoint products. -/
namespace BlackLens.FiveRod
noncomputable section

open Matrix
open scoped Matrix
open FiveRodSlice

def spectralNumerator (n : ℝ) (p : Data) (x : ℝ) : Mat :=
  FourRod.infinityMatrix * (cleared n p .LH x false * cleared n p .HD x false *
    cleared n p .DE x false * cleared n p .ER x false)

/-- Antisymmetric entries of the spectral residues in the doubled coordinate. -/
def skew (n : ℝ) (p : Data) (i : Corner) (a b : Fin 3) : ℝ :=
  let R := spectralNumerator n p (endpoint p i)
  (R a b - R b a) / other p i (endpoint p i)

private def forward (p : Data) (i : Corner) (x : ℝ) : Mat :=
  let y := x - endpoint p i
  let u := p.lamD + p.f1
  let fL := -p.j1*p.w2-p.f1-p.g1
  match i with
  | .LH => !![-y^2, -p.w1*y*(y+1), p.f0+p.g0-p.w2*(y^2+y+1);
               0,y,-fL; 0,0,-1]
  | .HD => !![-p.h,(p.w2*(y+1)-p.w1)*(p.h+y),p.w2*y*(p.h+y);
               -p.j1,p.j1*(p.w2*(y+1)-p.w1)+y,p.j1*p.w2*y;
               0,-y*(y+1),-y^2]
  | .DE => !![y,-p.f0,p.f0*y; 0,y-p.f1,p.f1*y; 0,p.f1-y-1,y*(1-p.f1)]
  | .ER => !![y,(p.w1-p.f0)*y-p.g0*u,-p.g0; 0,-u*p.g1-y^2,-p.g1; 0,-u,-1]

private def backward (p : Data) (i : Corner) (x : ℝ) : Mat :=
  let y := x - endpoint p i
  let u := p.lamD+p.f1
  let fL := -p.j1*p.w2-p.f1-p.g1
  match i with
  | .LH => !![-1,-p.w1*(y+1),p.w2-p.f0-p.g0+(p.w1*fL+p.w2*y)*(y+1);
               0,y,-y*fL; 0,0,-y^2]
  | .HD => !![-y*(p.h+y-1),-p.w1*y*(p.h+y),-p.w2*y*(p.h+y);
               -p.j1*y,y*(1-p.j1*p.w1),-p.j1*p.w2*y;
               p.j1*(y+1),(y+1)*(p.j1*p.w1-1),p.j1*p.w2*(y+1)-1]
  | .DE => !![y,-p.f0*y,-p.f0*y; 0,y*(1-p.f1),-p.f1*y; 0,y+1-p.f1,y-p.f1]
  | .ER => !![y,p.w1-p.f0,-p.g0*y+p.g1*(p.f0-p.w1); 0,-1,p.g1; 0,u,-p.g1*u-y^2]

set_option maxHeartbeats 3000000 in
private theorem forward_eq (p : Data) (hj : p.j2 = 0) (i : Corner) (x : ℝ) :
    cleared 1 p i x false = forward p i x := by
  cases i <;> ext r c <;> fin_cases r <;> fin_cases c <;>
    simp [forward, cleared, adj, block, lower, upper, frame, winding, FourRod.block,
      FourRod.adjBlock, FourRod.core, FourRod.adjCore, FourRod.basis, FourRod.basisInv,
      leftPotential, rightPotential, Data.h, lamH, hj] <;> ring_nf
  all_goals simp

set_option maxHeartbeats 3000000 in
private theorem backward_eq (p : Data) (hj : p.j2 = 0) (i : Corner) (x : ℝ) :
    cleared 1 p i x true = backward p i x := by
  cases i <;> ext r c <;> fin_cases r <;> fin_cases c <;>
    simp [backward, cleared, adj, block, lower, upper, frame, winding, FourRod.block,
      FourRod.adjBlock, FourRod.core, FourRod.adjCore, FourRod.basis, FourRod.basisInv,
      leftPotential, rightPotential, Data.h, lamH, hj] <;> ring_nf
  all_goals simp

private def X (p : Data) := p.lamD+p.f1
private def K (p : Data) := p.j1*(p.f0+p.g0-p.h*p.w2)
private def term (p : Data) := cornerTerm p.lamD p.h p.g1 (K p)
private def sumLen (p : Data) := p.lamD+p.e
private def Y (p : Data) := p.lamD+p.h
private def Z (p : Data) := sumLen p+p.h
private def num (p : Data) (a : Rod) (i : Corner) (r c : Fin 3) :=
  numerator 1 p a (endpoint p i) r c

private def dpNum (p : Data) := p.g1*term p-(p.lamD+1)*p.e^2
private def emNum (p : Data) := X p*term p+p.lamD*(Y p)^2
private def epNum (p : Data) := -(X p*term p-X p*p.e*(sumLen p+2*Y p-p.g1)+sumLen p*(Z p)^2)
private def rmNum (p : Data) := (sumLen p+1)*(p.e^2+X p*(p.e-p.g1))
private def gdNum (p : Data) :=
  (p.lamD^2-X p*(p.lamD+p.g1))*(K p-p.h^2)+X p*(2*p.lamD^2+2*p.lamD*p.e+p.e^2-p.g1^2)
    -p.lamD^3+p.lamD^2*p.g1

macro "reduce_slice_entries" : tactic =>
  `(tactic| (simp [num, numerator, spectralNumerator, adapt, product, forward_eq _ (by assumption), backward_eq _ (by assumption),
       forward, backward, basisInv, frame, winding, FourRod.basisInv, FourRod.infinityMatrix,
       Matrix.mul_apply, Matrix.transpose_apply, Matrix.vecMul_apply_eq_sum, Fin.sum_univ_three, endpoint, Y, Z, sumLen,
       dpNum, emNum, epNum, rmNum, gdNum, term, cornerTerm, X, K, Data.h, lamH, *] <;> ring_nf))

set_option maxHeartbeats 6000000 in
private theorem entries_slice (p : Data) (hj : p.j2 = 0) :
    num p .D .DE 2 2 = -dpNum p ∧ num p .E .DE 2 2 = -emNum p ∧
    num p .E .ER 2 2 = epNum p ∧ num p .R .ER 2 2 = rmNum p ∧
    num p .D .HD 2 1 = gdNum p ∧
    num p .E .DE 2 1 = -p.g1*emNum p + X p*(p.lamD+1)*p.e^2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> reduce_slice_entries
private def SN (p : Data) := spectralNumerator 1 p (endpoint p .ER)
private def skewTop (p : Data) (a b : Fin 3) := SN p a b - SN p b a

set_option maxRecDepth 18000 in
set_option maxHeartbeats 12000000 in
private theorem outerCombination (p : Data) (hj : p.j2 = 0) :
    sumLen p * epNum p * rmNum p + (sumLen p+1)*(p.e*sumLen p*Z p)^2 =
    X p*(sumLen p+1)*(p.j1*skewTop p 0 2-(sumLen p+1)*skewTop p 1 2) := by
  unfold skewTop SN
  reduce_slice_entries

/-- The two lower spatial gauges and last-pole skew entries supply the eight scalar
relations used by the winding-one elimination. -/
theorem sliceEquations_of_matrices (p : Data) (hj : p.j2 = 0) (hd : 0 < p.lamD)
    (he : 0 < p.e) (hh : 0 < p.h)
    (hgD : gaugeEntry 1 p .HD 1 = 0) (hgE : gaugeEntry 1 p .DE 1 = 0)
    (hs0 : skew 1 p .ER 0 2 = 0) (hs1 : skew 1 p .ER 1 2 = 0) :
    SliceEquations p.lamD p.e p.h (p.lamD+p.f1) p.g1 (p.j1*(p.f0+p.g0-p.h*p.w2))
      (residue 1 p .D .DE) (residue 1 p .E .DE) (residue 1 p .E .ER) (residue 1 p .R .ER) := by
  obtain ⟨h1,h2,h3,h4,h5,h6⟩ := entries_slice p hj
  have de : other p .DE (endpoint p .DE) = -(p.lamD*p.e*Y p) := by dsimp [other, endpoint, Y]; ring
  have er : other p .ER (endpoint p .ER) = p.e*sumLen p*Z p := by dsimp [other, endpoint, sumLen, Z]; ring
  have hdg : num p .D .HD 2 1 = 0 := by
    simpa [gaugeEntry, entry, upper, num, other_ne p hh hd he] using hgD
  have heg : num p .E .DE 2 1 = 0 := by
    simpa [gaugeEntry, entry, upper, num, other_ne p hh hd he] using hgE
  have s0 : skewTop p 0 2 = 0 := by
    simpa [skew, skewTop, SN, other_ne p hh hd he] using hs0
  have s1 : skewTop p 1 2 = 0 := by
    simpa [skew, skewTop, SN, other_ne p hh hd he] using hs1
  have hT : p.lamD*p.e*Y p ≠ 0 := by unfold Y; positivity
  have hS : p.e*sumLen p*Z p ≠ 0 := by unfold Z sumLen; positivity
  have dp : 2*(p.lamD*p.e*Y p)*residue 1 p .D .DE = dpNum p := by
    change 2*(p.lamD*p.e*Y p) * (num p .D .DE 2 2 / (2*other p .DE (endpoint p .DE))) = _
    rw [de, h1]
    field_simp [hT, show Y p ≠ 0 by unfold Y; positivity,
      show sumLen p ≠ 0 by unfold sumLen; positivity, show Z p ≠ 0 by unfold Z sumLen; positivity]
  have em : 2*(p.lamD*p.e*Y p)*residue 1 p .E .DE = emNum p := by
    change 2*(p.lamD*p.e*Y p) * (num p .E .DE 2 2 / (2*other p .DE (endpoint p .DE))) = _
    rw [de, h2]
    field_simp [hT, show Y p ≠ 0 by unfold Y; positivity,
      show sumLen p ≠ 0 by unfold sumLen; positivity, show Z p ≠ 0 by unfold Z sumLen; positivity]
  have ep : 2*(p.e*sumLen p*Z p)*residue 1 p .E .ER = epNum p := by
    change 2*(p.e*sumLen p*Z p) * (num p .E .ER 2 2 / (2*other p .ER (endpoint p .ER))) = _
    rw [er, h3]
    field_simp [hS, show Y p ≠ 0 by unfold Y; positivity,
      show sumLen p ≠ 0 by unfold sumLen; positivity, show Z p ≠ 0 by unfold Z sumLen; positivity]
  have rm : 2*(p.e*sumLen p*Z p)*residue 1 p .R .ER = rmNum p := by
    change 2*(p.e*sumLen p*Z p) * (num p .R .ER 2 2 / (2*other p .ER (endpoint p .ER))) = _
    rw [er, h4]
    field_simp [hS, show Y p ≠ 0 by unfold Y; positivity,
      show sumLen p ≠ 0 by unfold sumLen; positivity, show Z p ≠ 0 by unfold Z sumLen; positivity]
  have gg : p.g1*emNum p = X p*(p.lamD+1)*p.e^2 := by linarith only [heg,h6]
  have inner : -(p.lamD*dpNum p*emNum p) = (p.lamD+1)*(p.lamD*p.e*Y p)^2 := by
    calc
      _ = -(p.lamD*term p*(p.g1*emNum p))+p.lamD*(p.lamD+1)*p.e^2*emNum p := by unfold dpNum; ring
      _ = _ := by rw [gg]; unfold emNum; ring
  have outer := outerCombination p hj
  rw [s0,s1] at outer
  constructor
  · exact h5.symm.trans hdg
  · change 2 * p.g1 * residue 1 p .E .DE * (p.lamD*Y p) = X p*(p.lamD+1)*p.e
    apply mul_right_cancel₀ he.ne'
    linear_combination p.g1*em + gg
  · change 2*p.lamD*p.e*Y p*residue 1 p .D .DE = dpNum p
    linear_combination dp
  · change 2*p.lamD*p.e*Y p*residue 1 p .E .DE = emNum p
    linear_combination em
  · change -(2*p.e*sumLen p*Z p*residue 1 p .E .ER) =
      X p*term p-X p*p.e*(sumLen p+2*Y p-p.g1)+sumLen p*(Z p)^2
    unfold epNum at ep
    linear_combination -ep
  · change 2*p.e*sumLen p*Z p*residue 1 p .R .ER = rmNum p
    linear_combination rm
  · apply mul_right_cancel₀ (pow_ne_zero 2 hT)
    rw [← dp, ← em] at inner
    linear_combination inner
  · change -(4*residue 1 p .E .ER*residue 1 p .R .ER)*sumLen p = sumLen p+1
    apply mul_right_cancel₀ (pow_ne_zero 2 hS)
    rw [← ep, ← rm] at outer
    linear_combination -outer

#print axioms sliceEquations_of_matrices

end
end BlackLens.FiveRod
