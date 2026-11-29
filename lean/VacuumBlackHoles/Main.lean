import VacuumBlackHoles.Nonexistence
import VacuumBlackHoles.CanonicalExteriors
import VacuumBlackHoles.RealTransportInputs

/-!
# Single-horizon classification

Start with `rod_diagrams` for the algebraic classification and `Canonical.exteriors` for its
geometric interpretation. Each proof below links directly to the library theorem it
restates. The geometric hypotheses enter in the final section.
-/

namespace VacuumBlackHoles.Review

open GeneralTransfer PublishedGeometry
open GeneralGram.Indexed (leftRatios rightRatios rodSources upperWeight lowerWeight lastRightSite)

/-- Only the three-rod spherical diagram and the four-rod ring can balance.

* `d` records the two signed momenta, two angular velocities and the ordered finite
  axes on each side of a single horizon, in mass-normalized units.
* `signed` requires positive horizon and finite-axis lengths, normalized axis frames,
  spectral matrix symmetry and the prescribed signs of the endpoint residues.
* `lattice` puts each shrinking circle in the same primitive integer angular lattice.
  At a junction of two axes their generators have determinant of absolute value one.
* `balanced` requires the two incident residues to cancel at every ordinary axis
  junction. This is the matching condition supplied by a smooth corner.

The index is the absolute determinant of the axial generators immediately to either
side of the horizon. The ring has one finite axis in either order and with either
choice of sign for its primitive generator. -/
theorem rod_diagrams (d : Data) (signed : Signed d) (lattice : AdmissibleLattice d)
    (balanced : d.Balanced) :
    (d.leftAxes = [] ∧ d.rightAxes = [] ∧ d.index = 1) ∨ (d.index = 0 ∧ d.FourRodRing) :=
  GeneralTransfer.admissible_balanced_diagram d signed lattice balanced

/-- For signed data, the two products of endpoint residue ratios bound the squared
horizon index. Each product runs from its exterior axis toward the horizon. -/
theorem index_bound (d : Data) (signed : Signed d) :
    d.index ^ 2 ≤ 1 / (leftRatios d * rightRatios d) :=
  GeneralTransfer.index_product_bound d signed

/-- If every ordinary corner balances, both residue products equal one. The resulting
bound on the index uses the signed data and balance alone. -/
theorem balanced_index (d : Data) (signed : Signed d) (balanced : d.Balanced) :
    d.index ≤ 1 :=
  GeneralTransfer.balanced_horizon_index d signed balanced

/-- The balanced bound is strict when `column` supplies a nonzero remaining angular
column in either exterior estimate. On an admissible diagram with a finite axis,
the smooth outer junction supplies that column. -/
theorem strict_index (d : Data) (signed : Signed d) (balanced : d.Balanced)
    (column : (rodSources d).leftOther ≠ 0 ∨ (rodSources d).rightOther ≠ 0) :
    d.index < 1 :=
  GeneralTransfer.balanced_horizon_index_strict d signed balanced column

/-- Theorem S. In signed data with an admissible lattice, `left` counts at least two
finite axes to the left of the horizon and `right` requires at least one to the right.
The ordering hypothesis compares the magnitudes of the doubled residues on the two
exterior axes. With the smaller or equal one on the left, some corner fails to balance. -/
theorem smaller_side_unbalanced (d : Data) (signed : Signed d) (lattice : AdmissibleLattice d)
    (left : 2 ≤ d.leftAxes.length) (right : 0 < d.rightAxes.length)
    (order : upperWeight d 0 ≤ lowerWeight d (lastRightSite d)) : ¬ d.Balanced :=
  GeneralTransfer.smaller_side_split_unbalanced d signed lattice left right order

/-- In either order a split ring cannot balance. Here `ring` says that the two
horizon-neighboring axial directions are parallel. The two length inequalities say
that there is at least one finite axis on each side. -/
theorem split_ring_unbalanced (d : Data) (signed : Signed d) (lattice : AdmissibleLattice d)
    (ring : d.index = 0) (left : 0 < d.leftAxes.length) (right : 0 < d.rightAxes.length) :
    ¬ d.Balanced :=
  GeneralTransfer.admissible_split_ring_unbalanced d signed lattice ring left right

/-- For the original four-rod problem, `winding` is the integer rod parameter and
`nonzero` excludes the balanced-ring case. The hypothesis `admissible` requires the
angular momentum and Ernst equations, positive horizon and finite-axis lengths, and
the six endpoint signs. The balance polynomial is strictly positive. -/
theorem four_rod_positive_balance (winding : ℤ) (nonzero : winding ≠ 0)
    (p : Params) (admissible : Admissible winding p) : 0 < balance winding p :=
  VacuumBlackHoles.positiveBalance_all winding nonzero p admissible

/-- With nonzero winding, no choice of four-rod parameters satisfies those same
admissibility conditions together with the regularity requirement of zero balance. -/
theorem four_rod_no_lens (winding : ℤ) (nonzero : winding ≠ 0) :
    ¬ ∃ p : Params, Admissible winding p ∧ balance winding p = 0 :=
  VacuumBlackHoles.noRegularBlackLens winding nonzero

/-! ## From rods to a physical exterior

`Q` is the orbit space and `S` a horizon cross section, each with its topology.
`project` sends a point of the section to its orbit. At each orbit, `gram` gives the
inner products of the stationary and two axial Killing fields. The four fields of
`PublishedGeometricInputs project gram` give the ordered
Weyl rods and their primitive labels, the necessary spectral matrix form, smoothness
at each ordinary corner, and the relation between lens-space topology and rod index.
-/

variable {Q S : Type*} [TopologicalSpace Q] [TopologicalSpace S]
    {project : S → Q} {gram : Q → GeneralTransfer.M}

/-- The horizon section cannot be a lens space of order at least two. For any
coprime lens presentation, the topology field of `inputs` identifies that order
with the absolute determinant of the adjacent axial generators. The balanced
index bound then excludes a homeomorphism to that lens space. -/
theorem no_lens_horizon (inputs : PublishedGeometricInputs project gram) :
    Spacetime.NoLensTopology S :=
  VacuumBlackHoles.noLens_of_published_inputs inputs

/-- Given the published geometric inputs, `sphere` identifies the horizon section
up to homeomorphism with the three-sphere. Both lists of finite axes must be empty. -/
theorem spherical_diagram (inputs : PublishedGeometricInputs project gram)
    (sphere : Nonempty (S ≃ₜ HorizonLens.Sphere)) :
    inputs.orbitRods.rods.leftAxes = [] ∧ inputs.orbitRods.rods.rightAxes = [] :=
  VacuumBlackHoles.published_spherical_section_no_finite_axes inputs sphere

/-- In the four-rod case of the geometric inputs, `ring` specifies the shape of the
measured diagram. `M` is positive ADM mass, `J` is the ordered pair of physical
angular momenta, and `normalized` identifies their dimensionless values with the
native charges at that mass. Some ring parameter then reproduces every marked
physical interval and both signed momenta. -/
theorem four_rod_data (inputs : PublishedGeometricInputs project gram)
    (M : PositiveMass) (J : ℝ × ℝ) (normalized : NormalizedMomenta M inputs.matrixForm.data J)
    (ring : inputs.orbitRods.rods.FourRodRing) :
    ∃ p : PomeranskySenkovParameter,
      inputs.orbitRods.rods.physicalData (physicalScale M) J = p.physicalData M :=
  PublishedGeometry.published_four_rod_physical_data inputs M J normalized ring

/-- The original marked formulation. For unmarked exteriors use `Canonical.exteriors`.
The measured domain of outer communication is isometric to a Myers–Perry
exterior or to a balanced Pomeransky–Sen'kov exterior, including its singly spinning
Emparan–Reall boundary.

* `S` is the measured horizon section and `Q` the orbit space, each with its
  topology. `project` is the section's orbit map and `gram` is its exterior's
  Killing Gram matrix on `Q`. `inputs` supplies the rod structure, boundary matrix
  form, smooth corners and topology dictionary for this same geometry.
* `E` represents exteriors in the same uniqueness class: five-dimensional analytic,
  stationary, asymptotically flat biaxial vacuum solutions with globally hyperbolic
  exterior and one connected nondegenerate horizon, under the global hypotheses
  of Hollands–Yazadjiev §2. The comparison exteriors also belong to this class.
* `docIsometry` is an equivalence relation on `E`. Its intended geometric meaning is
  isometry of the domains of outer communication. This is the relation in the conclusion.
* `physical` reads off the ordered finite axes with their primitive labels and physical
  lengths, the horizon interval length, and the two signed angular momenta in a common
  angular basis. The mass sets the scale for this comparison.
* `mp` selects the actual Myers–Perry exterior at the specified positive physical
  horizon length and momenta. `ps` selects the actual balanced ring at a positive
  mass and a marked one-spin or two-spin family parameter.
* `uniqueness` supplies rotating exterior uniqueness at equal marked data, static
  uniqueness at zero angular momenta and equal horizon length, and the interval
  and momentum data of each Myers–Perry member.
* `memberData` identifies the data read from each explicit ring metric with the
  formulas at its mass and parameters. The existence of a matching parameter for
  the measured four-rod diagram was proved in `four_rod_data`.
* `x` is the measured exterior and `M` its positive ADM mass. `identified` says its
  physical rods are precisely those supplied by `inputs` after undoing the length
  normalization at `M`. `normalized` identifies both native spins with the physical
  momenta of this same `x`, normalized at this same `M`.

The three-rod branch selects Myers–Perry by horizon length and momenta. The ring
branch returns a parameter, equality of physical data, and exterior isometry. -/
theorem exteriors {E : Type*} (inputs : PublishedGeometricInputs project gram)
    {docIsometry : Setoid E} {physical : E → PhysicalExteriorData}
    {mp : {l : ℝ // 0 < l} → ℝ × ℝ → E}
    {ps : PositiveMass → PomeranskySenkovParameter → E}
    (uniqueness : PublishedExteriorUniqueness docIsometry physical mp)
    (memberData : ∀ M p, physical (ps M p) = p.physicalData M)
    (x : E) (M : PositiveMass)
    (identified : physical x =
      inputs.orbitRods.rods.physicalData (physicalScale M) (physical x).angular)
    (normalized : NormalizedMomenta M inputs.matrixForm.data (physical x).angular) :
    docIsometry.r x (mp (physicalHorizonLength inputs.orbitRods.rods M) (physical x).angular) ∨
      ∃ p : PomeranskySenkovParameter, physical x = p.physicalData M ∧ docIsometry.r x (ps M p) :=
  VacuumBlackHoles.published_single_horizon_exterior_of_member_data inputs uniqueness memberData
    x M identified normalized

namespace Canonical

/-- Classification of unmarked domains of outer communication in the common ordered
and oriented asymptotic angular basis. On each finite axis, `physical` records the
primitive generator whose first nonzero coordinate is positive. The comparison family
uses this same convention for both Weyl orders and all spin signs. Its parameter has
no free finite-generator sign. The geometric input can use arbitrary native signs.

The hypotheses supply exterior uniqueness for this physical measurement, the actual
family members’ canonical records, and identification of the measured rods and
momenta. The conclusion compares the exteriors themselves by `docIsometry`. -/
theorem exteriors {E : Type*} (inputs : PublishedGeometricInputs project gram)
    {docIsometry : Setoid E} {physical : E → CanonicalPhysicalData}
    {mp : {l : ℝ // 0 < l} → ℝ × ℝ → E}
    {ps : PositiveMass → CanonicalRingParameter → E}
    (uniqueness : PublishedExteriorUniqueness docIsometry (fun e => (physical e).val) mp)
    (memberData : ∀ M p, (physical (ps M p)).val = p.val.physicalData M)
    (x : E) (M : PositiveMass)
    (identified : (physical x).val =
      (inputs.orbitRods.rods.physicalData (physicalScale M) (physical x).val.angular).canonical)
    (normalized : NormalizedMomenta M inputs.matrixForm.data (physical x).val.angular) :
    docIsometry.r x (mp (physicalHorizonLength inputs.orbitRods.rods M) (physical x).val.angular) ∨
      ∃ p : CanonicalRingParameter, (physical x).val = p.val.physicalData M ∧ docIsometry.r x (ps M p) :=
  canonical_exteriors inputs uniqueness memberData x M identified normalized

#print axioms exteriors
end Canonical

#print axioms rod_diagrams
#print axioms exteriors

namespace RealTransport

/-- The two possible rod diagrams and their indices, for rods measured on a single
exterior. The characteristic equations, normalized infinity pairing and open-rod
limits in `inputs.transport` give the necessary matrix form on its physical Gram.
The geometric signature and smooth ordinary-corner slopes give the signs and balance. -/
theorem rod_diagrams (inputs : RealTransportInputs project gram) :
    (inputs.transport.data.leftAxes = [] ∧ inputs.transport.data.rightAxes = [] ∧
      inputs.transport.data.index = 1) ∨
      (inputs.transport.data.index = 0 ∧ inputs.transport.data.FourRodRing) := by
  obtain ⟨signed, balanced, lattice⟩ := published_admissible inputs.published
  exact Review.rod_diagrams _ signed lattice balanced

/-- Marked exterior classification from real transport of the measured Gram.
The meanings of exterior isometry, measured intervals, momenta, mass, family
members and uniqueness are those of `Review.exteriors`. The new record supplies
the real equations and both boundary normalizations that yield the rod matrices. -/
theorem exteriors {E : Type*} (inputs : RealTransportInputs project gram)
    {docIsometry : Setoid E} {physical : E → PhysicalExteriorData}
    {mp : {l : ℝ // 0 < l} → ℝ × ℝ → E}
    {ps : PositiveMass → PomeranskySenkovParameter → E}
    (uniqueness : PublishedExteriorUniqueness docIsometry physical mp)
    (memberData : ∀ M p, physical (ps M p) = p.physicalData M)
    (x : E) (M : PositiveMass)
    (identified : physical x =
      inputs.orbitRods.rods.physicalData (physicalScale M) (physical x).angular)
    (normalized : NormalizedMomenta M inputs.transport.data (physical x).angular) :
    docIsometry.r x (mp (physicalHorizonLength inputs.orbitRods.rods M) (physical x).angular) ∨
      ∃ p : PomeranskySenkovParameter, physical x = p.physicalData M ∧ docIsometry.r x (ps M p) :=
  Review.exteriors inputs.published uniqueness memberData x M identified normalized

namespace Canonical

/-- Unmarked exterior classification from real transport, recording the canonical
primitive generators in a common oriented angular basis. The measurement and comparison
hypotheses are exactly those of `Review.Canonical.exteriors`. General existence of the
two normalized transports in `inputs` is supplied by the geometric hand argument. -/
theorem exteriors {E : Type*} (inputs : RealTransportInputs project gram)
    {docIsometry : Setoid E} {physical : E → CanonicalPhysicalData}
    {mp : {l : ℝ // 0 < l} → ℝ × ℝ → E}
    {ps : PositiveMass → CanonicalRingParameter → E}
    (uniqueness : PublishedExteriorUniqueness docIsometry (fun e => (physical e).val) mp)
    (memberData : ∀ M p, (physical (ps M p)).val = p.val.physicalData M)
    (x : E) (M : PositiveMass)
    (identified : (physical x).val =
      (inputs.orbitRods.rods.physicalData (physicalScale M) (physical x).val.angular).canonical)
    (normalized : NormalizedMomenta M inputs.transport.data (physical x).val.angular) :
    docIsometry.r x (mp (physicalHorizonLength inputs.orbitRods.rods M) (physical x).val.angular) ∨
      ∃ p : CanonicalRingParameter, (physical x).val = p.val.physicalData M ∧ docIsometry.r x (ps M p) :=
  Review.Canonical.exteriors inputs.published uniqueness memberData x M identified normalized

#print axioms exteriors
end Canonical

#print axioms rod_diagrams
#print axioms exteriors
end RealTransport

end VacuumBlackHoles.Review
