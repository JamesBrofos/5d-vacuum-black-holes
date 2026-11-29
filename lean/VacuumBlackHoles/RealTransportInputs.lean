import VacuumBlackHoles.RealTransportMatrixForm

/-! Geometric inputs for the real-transport version of the classification.
See `notes/real-transport-headlines.md` for field-level sources and proof status. -/

namespace VacuumBlackHoles.PublishedGeometry

open GeneralTransfer

/-- Data for a single measured exterior, using real characteristic transports.
The geometric realization of the fields is external to this structure. -/
structure RealTransportInputs {Q S : Type*} [TopologicalSpace Q] [TopologicalSpace S]
    (project : S → Q) (gram : Q → M) where
  /-- Measured Weyl chart and rods, primitive axis kernels and smooth integer junctions.
  Published geometric input from HY, described in `notes/trust-boundary.md`. -/
  orbitRods : OrbitRods project gram
  /-- Positive conversion factor for the chart radius. This is a coordinate choice;
  `notes/real-transport-matrix-form.md` describes the two explicitly checked conventions. -/
  scale : RealTransport.RadialScale
  /-- Native lengths, generators, potentials, and real characteristic equations for this
  Gram. At every cut this includes the geometric determinant behavior, the infinity
  pairing and three divided limits. The general geometric justification is the hand proof
  in `notes/direct-rod-identities.md`, with its infinity and endpoint estimates. -/
  transport : RealTransport.Inputs orbitRods scale
  /-- Elementary-flatness slopes on the two sides of each ordinary axis junction.
  The geometric calculation is LT (27)–(30), (286)–(287), in `notes/trust-boundary.md`. -/
  smoothCorners : SmoothCornerSlopes transport.data (boundaryBlocks orbitRods.chart gram transport.data)
  /-- The lens order of the measured horizon section is the determinant index of its
  two adjacent circles, by HY Proposition 2. See `notes/trust-boundary.md`. -/
  horizonTopology : LensIndexIdentification S orbitRods.rods

/-- Lean derives the matrix-form field from the two transports and their limits on this
measured Gram. The other published hypotheses come from the same record. -/
def RealTransportInputs.published {Q S : Type*} [TopologicalSpace Q] [TopologicalSpace S]
    {project : S → Q} {gram : Q → M} (inputs : RealTransportInputs project gram) :
    PublishedGeometricInputs project gram :=
  inputs.transport.published inputs.smoothCorners inputs.horizonTopology

end VacuumBlackHoles.PublishedGeometry
