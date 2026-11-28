import VacuumBlackHoles.BubbleRodDiagram

/-! Identification of the spherical exterior, conditional on published uniqueness
and the physical data of the subextremal Myers–Perry family. -/

namespace VacuumBlackHoles.PublishedGeometry
noncomputable section

/-- In the fixed asymptotic frame the exterior axes are (0,1) and (1,0).
The two ordered lists give every intervening finite axis, in physical Weyl units.
The single horizon separates the lists. Angular momenta have the same orientation
and Komar normalization on both exteriors being compared. -/
structure PhysicalExteriorData where
  left : List (PrimitiveAxis × ℝ)
  horizon : ℝ
  right : List (PrimitiveAxis × ℝ)
  angular : ℝ × ℝ

/-- Undo the doubled mass scaling y = 2(z-z₀)/α, α = 8M/(3π).
The physical Komar angular momenta are supplied in the common axial basis. -/
def RodDiagram.physicalData (r : RodDiagram) (α : ℝ) (J : ℝ × ℝ) : PhysicalExteriorData :=
  let axis := fun a : FiniteAxis => (a.generator, α * a.length / 2)
  ⟨r.leftAxes.map axis, α * r.horizonLength / 2, r.rightAxes.map axis, J⟩

def threeIntervalData (length : ℝ) (J : ℝ × ℝ) : PhysicalExteriorData :=
  ⟨[], length, [], J⟩

/-- E ranges over domains of outer communication in the common regular
five-dimensional analytic stationary, ordinarily asymptotically flat,
biaxial vacuum class, with the end, action, acausal slice, complete stationary
flow, globally hyperbolic exterior and compact connected nondegenerate horizon
of Hollands–Yazadjiev, arXiv:0812.3036v2, §2(a)–(d). The setoid identifies
isometric exteriors. 'physical' records their geometric invariants. 'mp' is
the actual subextremal Myers–Perry comparator indexed by physical interval
length and signed momenta, including Tangherlini at (0,0). These geometric
interpretations and the fields below are external inputs. -/
structure PublishedExteriorUniqueness {E : Type*} (docIsometry : Setoid E)
    (physical : E → PhysicalExteriorData) (mp : {l : ℝ // 0 < l} → ℝ × ℝ → E) : Prop where
  /-- Hollands–Yazadjiev, arXiv:0812.3036v2, §5 Theorem 5, p. 29, and §2,
  p. 5. A stationary field generating the horizon gives a static exterior,
  whose Komar angular momenta vanish. Equal nonzero momentum therefore puts
  both exteriors in the rotating case of the theorem. -/
  rotating : ∀ x y, (physical x).angular ≠ (0, 0) → physical x = physical y → docIsometry.r x y
  /-- LT, arXiv:2008.12761v2, §2.1 p. 10, and §5.5 (242); Hollands–Yazadjiev
  §2 p. 5; Gibbons–Ida–Shiromizu, gr-qc/0203004, static vacuum uniqueness.
  Both zero-momentum solutions are Tangherlini and the physical horizon length
  fixes its scale (Harmark, hep-th/0408141v2, (5.15) with zero spins). -/
  static : ∀ x y, (physical x).angular = (0, 0) → (physical y).angular = (0, 0) →
    (physical x).horizon = (physical y).horizon → docIsometry.r x y
  /-- LT, arXiv:2008.12761v2, §2.1 p. 10 (realization for every length and
  both momenta); Harmark, hep-th/0408141v2, §5.2 (5.15), (5.18) and rod
  endpoints ±α. See the scalar parameter inversion in the accompanying note. -/
  myersPerryData : ∀ l J, physical (mp l J) = threeIntervalData l.val J

end
end VacuumBlackHoles.PublishedGeometry

namespace VacuumBlackHoles
open PublishedGeometry

/-- A regular spherical exterior is isometric to the Myers–Perry member of the
same physical horizon length and both signed momenta. The identification ties
the measured physical intervals to the very rod diagram in the geometric inputs. -/
theorem published_spherical_exterior_myersPerry {Q S E : Type*}
    [TopologicalSpace Q] [TopologicalSpace S] {project : S → Q} {gram : Q → GeneralTransfer.M}
    (inputs : PublishedGeometricInputs project gram) (sphere : Nonempty (S ≃ₜ HorizonLens.Sphere))
    {docIsometry : Setoid E} {physical : E → PhysicalExteriorData}
    {mp : {l : ℝ // 0 < l} → ℝ × ℝ → E}
    (comparison : PublishedExteriorUniqueness docIsometry physical mp)
    (x : E) (α : ℝ) (pos : 0 < α) (J : ℝ × ℝ)
    (identified : physical x = inputs.orbitRods.rods.physicalData α J) :
    docIsometry.r x (mp ⟨α * inputs.orbitRods.rods.horizonLength / 2,
      div_pos (mul_pos pos inputs.orbitRods.rods.horizonPositive) (by norm_num)⟩ J) := by
  let l : {l : ℝ // 0 < l} := ⟨α * inputs.orbitRods.rods.horizonLength / 2,
    div_pos (mul_pos pos inputs.orbitRods.rods.horizonPositive) (by norm_num)⟩
  obtain ⟨left, right⟩ := published_spherical_section_no_finite_axes inputs sphere
  have hx : physical x = threeIntervalData l.val J := by
    simpa [RodDiagram.physicalData, threeIntervalData, left, right, l] using identified
  have hm := comparison.myersPerryData l J
  change docIsometry.r x (mp l J)
  by_cases zero : J = (0, 0)
  · apply comparison.static
    · rw [hx]; exact zero
    · rw [hm]; exact zero
    · rw [hx, hm]
  · apply comparison.rotating x (mp l J)
    · rw [hx]; exact zero
    · exact hx.trans hm.symm

#print axioms published_spherical_exterior_myersPerry
end VacuumBlackHoles
