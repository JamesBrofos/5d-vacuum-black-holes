import VacuumBlackHoles.FiveRodCornerLimit
import Mathlib.Topology.Algebra.Order.Field

/-! Kinematic witnesses for coalescing the two finite axes and the horizon. -/
namespace VacuumBlackHoles.FiveRod

noncomputable section
open Filter
open scoped Topology

def extremalExteriorData (v : ℝ) : Data :=
  ⟨⟨0, 0, 0, 1, 0, 1, v⟩, 0, 0, 0⟩

/-- These positive-length data meet the collapse hypotheses at every fixed winding. -/
theorem extremalExterior_kinematic_witness (v : ℝ) :
    ∃ p : ℕ → Data, FiniteParameterLimit p (extremalExteriorData v) ∧
      Tendsto (fun i => (p i).h) atTop (𝓝 0) ∧
      ∀ i, 0 < (p i).h ∧ (p i).lamD = (p i).h ∧ (p i).e = (p i).h := by
  let t := fun i : ℕ => 1 / ((i : ℝ) + 1)
  let p := fun i => (⟨⟨t i, 0, 0, 1 - t i, 0, 1, v⟩, t i, 0, 0⟩ : Data)
  have ht : Tendsto t atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hh (i : ℕ) : (p i).h = t i := by simp [p, Data.h, lamH]
  refine ⟨p, ?_, by simpa only [hh] using ht, ?_⟩
  · have hj : Tendsto (fun i => 1 - t i) atTop (𝓝 (1 : ℝ)) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub ht
    exact ⟨ht, ht, hj, tendsto_const_nhds, tendsto_const_nhds, tendsto_const_nhds,
      tendsto_const_nhds, tendsto_const_nhds, tendsto_const_nhds, tendsto_const_nhds⟩
  · intro i
    rw [hh]
    exact ⟨by dsimp [t]; positivity, rfl, rfl⟩

#print axioms extremalExterior_kinematic_witness

end
end VacuumBlackHoles.FiveRod
