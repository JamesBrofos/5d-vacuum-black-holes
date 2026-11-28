import VacuumBlackHoles.FiveRodReductionEndpoints
import VacuumBlackHoles.FiveRodReductionCharges

/-! Positive-length rational controls for the five-rod endpoint and charge
formulas and the two balanced-ring deletions. -/

namespace VacuumBlackHoles.FiveRod
noncomputable section
open Filter Matrix
open scoped Topology Matrix

/-- The positive-length static control in the five-rod reduction note. -/
def reductionWitness : Data := ⟨⟨1,0,-(1/2),0,0,0,0⟩,1,0,0⟩

local macro "witness_entries" : tactic =>
  `(tactic| (norm_num [entry, numerator, adapt, product, cleared, adj, block,
    FourRod.adjBlock, FourRod.block, FourRod.adjCore, FourRod.core, basis, basisInv,
    FourRod.basis, FourRod.basisInv, FourRod.infinityMatrix, lower, upper, leftPotential,
    rightPotential, frame, winding, other, endpoint, Data.h, lamH, reductionWitness] <;>
      norm_num [Matrix.vecMul_apply_eq_sum, Matrix.transpose_apply, Matrix.mul_apply,
        Fin.sum_univ_three]))

theorem reduction_witness_residues :
    residue 2 reductionWitness .L .LH = -1/3 ∧ residue 2 reductionWitness .H .LH = -1/2 ∧
    residue 2 reductionWitness .H .HD = 1/2 ∧ residue 2 reductionWitness .D .HD = 4 ∧
    residue 2 reductionWitness .D .DE = -1 ∧ residue 2 reductionWitness .E .DE = 1/2 ∧
    residue 2 reductionWitness .E .ER = -3/2 ∧ residue 2 reductionWitness .R .ER = 1/4 := by
  unfold residue
  witness_entries

theorem reduction_witness_gauges (a : FiniteRod) :
    gaugeEntry 2 reductionWitness a.lo 0 = 0 ∧ gaugeEntry 2 reductionWitness a.lo 1 = 0 := by
  cases a <;> simp only [FiniteRod.lo, gaugeEntry, upper] <;> witness_entries

theorem reduction_witness_potentials (a : FiniteRod) :
    Tendsto (fun x => adaptedF 2 reductionWitness (upper a.lo) x 2 0 /
      adaptedF 2 reductionWitness (upper a.lo) x 2 2) (𝓝[≠] (endpoint reductionWitness a.lo)) (𝓝 0) ∧
    Tendsto (fun x => adaptedF 2 reductionWitness (upper a.lo) x 2 1 /
      adaptedF 2 reductionWitness (upper a.lo) x 2 2) (𝓝[≠] (endpoint reductionWitness a.lo)) (𝓝 0) := by
  have hh : 0 < reductionWitness.h := by norm_num [reductionWitness, Data.h, lamH]
  have hd : 0 < reductionWitness.lamD := by norm_num [reductionWitness]
  have he : 0 < reductionWitness.e := by norm_num [reductionWitness]
  obtain ⟨_, h, _, d, _, e, _, _⟩ := reduction_witness_residues
  have hp : residue 2 reductionWitness (upper a.lo) a.lo ≠ 0 := by
    cases a <;> simp [FiniteRod.lo, upper, h, d, e]
  exact (lower_limits_iff 2 reductionWitness hh hd he a.lo hp).2 (reduction_witness_gauges a)

local macro "eval_charges" : tactic =>
  `(tactic| norm_num [ChargeEquations, predictedMomentum, firstCoefficient, secondCoefficient,
    jump_formula, FiniteRod.rod, FiniteRod.hi, FiniteRod.length, endpoint, basis, basisInv,
    frame, winding, leftPotential, FourRod.basis, FourRod.basisInv, Data.h, lamH])

theorem reduction_witness_charges :
    HasTimeCharge 2 reductionWitness false 0 ∧ HasTimeCharge 2 reductionWitness true 0 := by
  have he : ChargeEquations 2 reductionWitness := by unfold reductionWitness; eval_charges
  simpa [reductionWitness] using (charge_limits_iff 2 reductionWitness).2 he

/-- At winding zero the angular momentum assigned to the right rod disagrees
with its actual charge. -/
theorem inconsistent_charge_control :
    let p : Data := ⟨⟨1,0,0,1,0,0,0⟩,1,0,0⟩
    ¬ (HasTimeCharge 0 p false (-p.j2/2) ∧ HasTimeCharge 0 p true (-p.j1/2)) := by
  dsimp only
  rw [charge_limits_iff]
  eval_charges

/-- An off-shell rotating rational point tests both signs with nonzero charge
coefficients. The predicted momenta are 1/5 and −2/5, respectively. -/
theorem rotating_charge_control :
    let p : Data := ⟨⟨1/3,1,1/3,3/4,-1/3,0,1/5⟩,2/5,-1,0⟩
    HasTimeCharge 3 p false (-1/10) ∧ HasTimeCharge 3 p true (1/5) := by
  dsimp only
  constructor
  · convert time_charge_limit _ _ false using 1
    eval_charges
  · convert time_charge_limit _ _ true using 1
    eval_charges

/-- The ring is recovered both by deleting D at n=1 and by deleting E at
n=0. The charge theorem is valid when finite endpoints coincide. -/
theorem balanced_ring_charge_controls :
    let delD : Data := ⟨{balancedRing with lamD := 0}, balancedRing.lamD,0,0⟩
    let delE : Data := ⟨balancedRing,0,0,0⟩
    (HasTimeCharge 1 delD false (-delD.j2/2) ∧ HasTimeCharge 1 delD true (-delD.j1/2)) ∧
    (HasTimeCharge 0 delE false (-delE.j2/2) ∧ HasTimeCharge 0 delE true (-delE.j1/2)) := by
  exact ⟨(charge_limits_iff _ _).2 (by unfold balancedRing; eval_charges),
    (charge_limits_iff _ _).2 (by unfold balancedRing; eval_charges)⟩

#print axioms reduction_witness_residues
#print axioms reduction_witness_potentials
#print axioms reduction_witness_charges
#print axioms inconsistent_charge_control
#print axioms rotating_charge_control
#print axioms balanced_ring_charge_controls
end
end VacuumBlackHoles.FiveRod
