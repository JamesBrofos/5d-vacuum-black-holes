import VacuumBlackHoles.FiveRodSliceBridge

/-! A rational rotating point of the original winding-one five-rod boundary equations. -/
namespace VacuumBlackHoles.FiveRod

noncomputable section
open Matrix

def rationalRotatingWitness : Data where
  lamD := 1258623/2896577
  e := 1252125/2896577
  j1 := 2285360/2896577
  j2 := 0
  w1 := 125/224
  w2 := 891/8480
  f0 := 8037/59360
  f1 := -7600509/23172616
  g0 := -45/1484
  g1 := 298125/2896577

theorem rotatingWitness_lengths_spin :
    0 < rationalRotatingWitness.lamD ∧ 0 < rationalRotatingWitness.e ∧
    rationalRotatingWitness.h = 3242529/5793154 ∧
    0 < rationalRotatingWitness.j1 ∧ rationalRotatingWitness.j2 = 0 := by
  norm_num [rationalRotatingWitness, Data.h, lamH]

set_option maxHeartbeats 0
set_option maxRecDepth 30000

local macro "eval_five_witness" : tactic =>
  `(tactic| (
    simp only [residue, gaugeEntry, entry, numerator, product, adapt, spectralNumerator, skew,
      upper, forward_eq rationalRotatingWitness (by rfl), backward_eq rationalRotatingWitness (by rfl)]
    norm_num [forward, backward, other, FourRod.basisInv, basisInv, FourRod.infinityMatrix,
      endpoint, winding, frame, Data.h, lamH, rationalRotatingWitness,
      Matrix.transpose_apply, Matrix.mul_apply, Matrix.vecMul_apply_eq_sum, Fin.sum_univ_three]))

/-- All twelve independent skew-residue entries vanish on the original spectral matrices. -/
theorem rotatingWitness_symmetry (i : Corner) :
    skew 1 rationalRotatingWitness i 0 1 = 0 ∧ skew 1 rationalRotatingWitness i 0 2 = 0 ∧
    skew 1 rationalRotatingWitness i 1 2 = 0 := by
  cases i <;> eval_five_witness

theorem rotatingWitness_gauges :
    gaugeEntry 1 rationalRotatingWitness .LH 0 = 0 ∧
    gaugeEntry 1 rationalRotatingWitness .LH 1 = 0 ∧
    gaugeEntry 1 rationalRotatingWitness .HD 0 = 0 ∧
    gaugeEntry 1 rationalRotatingWitness .HD 1 = 0 ∧
    gaugeEntry 1 rationalRotatingWitness .DE 0 = 0 ∧
    gaugeEntry 1 rationalRotatingWitness .DE 1 = 0 := by
  eval_five_witness

/-- Both neighbours of all four endpoints, in the order of the rods. -/
theorem rotatingWitness_residues :
    residue 1 rationalRotatingWitness .L .LH = -1325/4312 ∧
    residue 1 rationalRotatingWitness .H .LH = -3242529/10067456 ∧
    residue 1 rationalRotatingWitness .H .HD = 1/2 ∧
    residue 1 rationalRotatingWitness .D .HD = 804399944/314525313 ∧
    residue 1 rationalRotatingWitness .D .DE = -10/9 ∧
    residue 1 rationalRotatingWitness .E .DE = 103880/139847 ∧
    residue 1 rationalRotatingWitness .E .ER = -539/388 ∧
    residue 1 rationalRotatingWitness .R .ER = 70225/181188 := by
  eval_five_witness

theorem rotatingWitness_endpoint_signs :
    residue 1 rationalRotatingWitness .L .LH < 0 ∧ residue 1 rationalRotatingWitness .H .LH < 0 ∧
    0 < residue 1 rationalRotatingWitness .H .HD ∧ 0 < residue 1 rationalRotatingWitness .D .HD ∧
    residue 1 rationalRotatingWitness .D .DE < 0 ∧ 0 < residue 1 rationalRotatingWitness .E .DE ∧
    residue 1 rationalRotatingWitness .E .ER < 0 ∧ 0 < residue 1 rationalRotatingWitness .R .ER := by
  obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩ := rotatingWitness_residues
  rw [h1,h2,h3,h4,h5,h6,h7,h8]
  norm_num

#print axioms rotatingWitness_lengths_spin
#print axioms rotatingWitness_symmetry
#print axioms rotatingWitness_gauges
#print axioms rotatingWitness_residues
#print axioms rotatingWitness_endpoint_signs

end
end VacuumBlackHoles.FiveRod
