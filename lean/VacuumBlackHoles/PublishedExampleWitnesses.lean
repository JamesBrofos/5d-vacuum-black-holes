import VacuumBlackHoles.PublishedSphereExample
import VacuumBlackHoles.PublishedRingExample
import VacuumBlackHoles.PublishedExampleTopology

/-! Inhabitants of the four-field published interface at horizon indices one and zero. -/

namespace VacuumBlackHoles.PublishedExamples
open PublishedGeometry
noncomputable section

/-- The normalized static Tangherlini Gram with its spherical horizon section. -/
def tangherliniInputs : PublishedGeometricInputs sphereProject Tangherlini.gram where
  orbitRods := Tangherlini.sphereOrbit
  matrixForm := Tangherlini.sphereMatrixForm
  smoothCorners := Tangherlini.corners
  horizonTopology := by
    intro p _ q hc ⟨e⟩
    exact (sphere_lens_order hc e).trans Tangherlini.rod_index.symm

/-- The explicit balanced rotating ring boundary Gram with its product section. -/
def balancedRingInputs : PublishedGeometricInputs ringProject PublishedRingExample.gram :=
  PublishedRingExample.inputs (by
    intro p _ q hc ⟨e⟩
    exact (ring_lens_impossible hc e).elim)

#print axioms tangherliniInputs
#print axioms balancedRingInputs

end
end VacuumBlackHoles.PublishedExamples
