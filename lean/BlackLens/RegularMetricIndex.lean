import BlackLens.GeometricDataIndex
import BlackLens.RegularAxisChart

/-! From a regular polar metric on each axis at ordinary corners and the
boundary solution on the rods, to the single-horizon index bound. -/
namespace BlackLens.GeneralTransfer
noncomputable section
open SameSide Filter
open scoped Topology

/-- At an ordinary corner the first entry in each adapted axis block is
the same stationary norm. The charts describe the two incident axes with
their own primitive angle of period 2π and unit conical parameter. -/
def RegularPolarCorners (d : Data) (G : RodMetricBlocks) : Prop :=
  ∀ l c r, d.corners = l ++ c :: r → c.atY ≠ d.A → c.atY ≠ d.B →
    G l.length c.atY 0 0 = G (l.length + 1) c.atY 0 0 ∧
    Nonempty (RegularAxisChart.Chart (rodDet G l.length) (fun y => G l.length y 0 0)
      c.atY 1 (-1) (𝓝[<] c.atY)) ∧
    Nonempty (RegularAxisChart.Chart (rodDet G (l.length + 1)) (fun y => G (l.length + 1) y 0 0)
      c.atY 1 1 (𝓝[>] c.atY))

theorem smoothCornerSlopes_of_polar (d : Data) (G : RodMetricBlocks)
    (corners : RegularPolarCorners d G) : SmoothCornerSlopes d G := by
  intro l c r cut ha hb
  obtain ⟨shared, ⟨left⟩, ⟨right⟩⟩ := corners l c r cut ha hb
  have lt : ∀ᶠ y in 𝓝[<] c.atY, y < c.atY := self_mem_nhdsWithin
  have gt : ∀ᶠ y in 𝓝[>] c.atY, c.atY < y := self_mem_nhdsWithin
  refine ⟨shared, ?_, ?_⟩
  · simpa [UnitAxisSlope] using
      RegularAxisChart.physical_slope left (by norm_num) (lt.mono fun _ h => h.ne)
  · simpa [UnitAxisSlope] using
      RegularAxisChart.physical_slope right (by norm_num) (gt.mono fun _ h => h.ne')

/-- For arbitrary rod lists, the native boundary metric formula and its
open-rod signatures, together with regular polar charts at the ordinary
corners, imply the index bound. No residue sign or balance is a premise. -/
theorem regular_metric_horizon_index (d : Data) (G : RodMetricBlocks) (horizon : 0 < d.h)
    (axes : ∀ a ∈ d.axes, SameSide.Chain.NormalAxis a)
    (symmetry : ∀ y, y ∉ d.nodes → (infinityForm * forward d.corners y).IsSymm)
    (metric : NativeMetricBoundary d G) (corners : RegularPolarCorners d G) : d.index ≤ 1 :=
  geometric_horizon_index d G horizon axes symmetry metric (smoothCornerSlopes_of_polar d G corners)

#print axioms smoothCornerSlopes_of_polar
#print axioms regular_metric_horizon_index
end
end BlackLens.GeneralTransfer
