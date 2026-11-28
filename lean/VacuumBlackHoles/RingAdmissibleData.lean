import VacuumBlackHoles.PublishedExampleWitnesses
import VacuumBlackHoles.RingRealFrameWitness
import VacuumBlackHoles.TwoSpinRingWitness

/-! The native angular lattice inherited from the geometric interface. -/
namespace VacuumBlackHoles.GeneralTransfer
noncomputable section
open PublishedGeometry

/-- Each native generator has its primitive angular period in the same asymptotic lattice,
and the consecutive axes on each side meet in ordinary smooth corners. -/
def AdmissibleLattice (d : Data) : Prop :=
  ∃ left right : List PrimitiveAxis,
    d.leftAxes.map direction = left.map PrimitiveAxis.vector ∧
    d.rightAxes.map direction = right.map PrimitiveAxis.vector ∧
    (leftExterior :: left).IsChain (fun v w => (v.determinant w).natAbs = 1) ∧
    (right ++ [rightExterior]).IsChain (fun v w => (v.determinant w).natAbs = 1)

theorem published_admissible {Q S : Type*} [TopologicalSpace Q] [TopologicalSpace S]
    {project : S → Q} {gram : Q → M} (i : PublishedGeometricInputs project gram) :
    Signed i.matrixForm.data ∧ i.matrixForm.data.Balanced ∧ AdmissibleLattice i.matrixForm.data := by
  let m := i.matrixForm
  have h : 0 < m.data.h := m.horizonLength ▸ i.orbitRods.rods.horizonPositive
  exact ⟨signed_of_native_metric _ _ h m.normalAxes m.symmetry m.metric,
    balanced_of_native_metric _ _ h m.normalAxes m.metric i.smoothCorners,
    i.orbitRods.rods.leftLabels, i.orbitRods.rods.rightLabels,
    m.leftVectors, m.rightVectors, i.orbitRods.ordinaryLeft, i.orbitRods.ordinaryRight⟩

theorem ring_lattice : AdmissibleLattice TwoSpinRing.data := by
  refine ⟨[],[leftExterior],rfl,?_,by simp,?_⟩
  · change [direction TwoSpinRing.finiteAxis] = [leftExterior.vector]
    suffices direction TwoSpinRing.finiteAxis = leftExterior.vector by rw [this]
    funext j
    fin_cases j <;> norm_num [TwoSpinRing.finiteAxis,leftExterior,direction,PrimitiveAxis.vector]
  · decide

theorem scaled_frame_not_admissible : ¬ AdmissibleLattice RealFrameWitness.point := by
  rintro ⟨_, right, _, hr, _, _⟩
  cases right with
  | nil => simp [RealFrameWitness.point] at hr
  | cons v tail =>
    have he := congrArg (fun l : List General.Vec => (l.headD 0) 1) hr
    change (22:ℝ) / 91 = (v.second:ℝ) at he
    have a : (0:ℝ) < v.second := by linarith
    have b : (v.second:ℝ) < 1 := by linarith
    have ha : (0:ℤ) < v.second := by exact_mod_cast a
    have hb : v.second < 1 := by exact_mod_cast b
    omega

#print axioms published_admissible
#print axioms ring_lattice
#print axioms scaled_frame_not_admissible
end
end VacuumBlackHoles.GeneralTransfer
