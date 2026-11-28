import VacuumBlackHoles.GeneralTransferRegular

/-! The symmetry of the rational spectral matrix at every regular parameter
is equivalent to the cleared symmetry used in the original-data theorem. -/
namespace VacuumBlackHoles.GeneralTransfer
noncomputable section
open SameSide Matrix Filter
open scoped Topology Matrix

theorem cleared_symmetry_iff_regular (d : Data) :
    (∀ y, (d.spectral y).IsSymm) ↔
    ∀ y, y ∉ d.nodes → (infinityForm * forward d.corners y).IsSymm := by
  have scale (y : ℝ) : infinityForm * forward d.corners y =
      (poleFactors d.corners y)⁻¹ • d.spectral y := by
    rw [forward, Matrix.mul_smul, Data.spectral]
  constructor
  · intro symmetric y _
    rw [scale]
    exact (symmetric y).smul _
  intro regular y
  have near : ∀ᶠ x in 𝓝[≠] y, (d.spectral x).IsSymm := by
    filter_upwards [eventually_away_poles d.nodes y] with x hx
    have nonzero : poleFactors d.corners x ≠ 0 :=
      Chain.poleFactors_ne (by simpa only [Data.nodes, List.mem_toFinset] using hx)
    have symmetric := regular x hx
    rw [scale] at symmetric
    ext i j
    have entry := congrFun (congrFun symmetric.eq i) j
    simpa only [Matrix.transpose_smul, Matrix.smul_apply, smul_eq_mul,
      mul_right_inj' (inv_ne_zero nonzero)] using entry
  have cont : Continuous d.spectral := continuous_const.mul (raw_cont d.corners).1
  ext i j
  exact tendsto_nhds_unique ((cont.matrix_elem j i).continuousAt.continuousWithinAt.tendsto)
    (((cont.matrix_elem i j).continuousAt.continuousWithinAt.tendsto).congr'
      (near.mono fun _ symm => (congrFun (congrFun symm.eq i) j).symm))

#print axioms cleared_symmetry_iff_regular
end
end VacuumBlackHoles.GeneralTransfer
