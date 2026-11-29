import VacuumBlackHoles.TangherliniRealBulk

/-! Transport in each actual adapted rod basis. The same permutation acts on
both sheet frames and conjugates both currents and the physical Gram. -/
namespace VacuumBlackHoles.PublishedExamples.Tangherlini.RealBulk
noncomputable section
open Matrix SameSide GeneralTransfer RealBZConservation RealRodPairing Filter PublishedGeometry.RealTransport
open GeneralGram.Indexed
open scoped Matrix Topology Matrix.Norms.Operator

def conjugate (E : M) (G : M) := E*G*Eᵀ
def inBasis (E : M) (g : Field) : Field := fun u v => conjugate E (g u v)
def frameIn (E : M) (F : Field) : Field := fun u v => E*F u v

private theorem symmetric_conjugate {E A : M} (h : A.IsSymm) : (conjugate E A).IsSymm := by
  simp [Matrix.IsSymm,conjugate,Matrix.transpose_mul,h.eq,Matrix.mul_assoc]

private theorem conjugate_deriv (E : M) {F : ℝ → M} {D : M} {s : ℝ} (h : HasDerivAt F D s) :
    HasDerivAt (fun t => conjugate E (F t)) (conjugate E D) s := (h.const_mul E).mul_const Eᵀ

private theorem conjugate_linear (E A B : M) (x y : ℝ) :
    conjugate E (x • A+y • B) = x • conjugate E A+y • conjugate E B := by
  simp [conjugate,Matrix.mul_add,Matrix.add_mul]

private theorem conjugate_inverse {E : M} (orth : E*Eᵀ=1) (G : M) :
    (conjugate E G)⁻¹=conjugate E G⁻¹ := by
  have ei := Matrix.inv_eq_right_inv orth
  have ti := Matrix.inv_eq_right_inv (mul_eq_one_comm.mp orth)
  rw [conjugate,Matrix.mul_inv_rev,Matrix.mul_inv_rev,ei,ti]
  simp [conjugate,Matrix.mul_assoc]

private theorem change_velocity {E : M} (orth : E*Eᵀ=1) (c : ℝ) (D G L : M) :
    velocity c (conjugate E D) (conjugate E G) * (E*L) = E*(velocity c D G*L) := by
  have rot := mul_eq_one_comm.mp orth
  rw [velocity,velocity,conjugate_inverse orth]
  simp only [conjugate,Matrix.smul_mul,Matrix.mul_smul]
  congr 1
  calc
    _ = E * D * (Eᵀ*E) * G⁻¹ * (Eᵀ*E) * L := by noncomm_ring
    _ = _ := by rw [rot]; simp [Matrix.mul_assoc]

theorem change_basis {G L R P W : Field} (eqs : QuadrantEquations G L R P W) (E : M)
    (orth : E*Eᵀ=1) :
    QuadrantEquations (inBasis E G) (frameIn E L) (frameIn E R) (inBasis E P) (inBasis E W) := by
  intro u v hu hv
  have h := eqs u v hu hv
  have unit := Matrix.isUnit_det_of_right_inverse orth
  refine ⟨?_,symmetric_conjugate h.metricSymmetric,symmetric_conjugate h.timeSymmetric,
    symmetric_conjugate h.spaceSymmetric,?_,?_,?_,?_,?_,?_⟩
  · simpa [inBasis,conjugate,Matrix.det_mul,Matrix.det_transpose] using (unit.mul h.unit).mul unit
  · unfold inBasis
    rw [← conjugate_linear]
    exact conjugate_deriv E h.metricU
  · unfold inBasis
    rw [← conjugate_linear]
    exact conjugate_deriv E h.metricV
  · unfold inBasis frameIn
    rw [change_velocity orth]
    exact h.leftU.const_mul E
  · unfold inBasis frameIn
    rw [change_velocity orth]
    exact h.rightU.const_mul E
  · unfold inBasis frameIn
    rw [change_velocity orth]
    exact h.leftV.const_mul E
  · unfold inBasis frameIn
    rw [change_velocity orth]
    exact h.rightV.const_mul E

theorem pairing_conjugate {E : M} (orth : E*Eᵀ=1) (G L R : M) :
    pairing (conjugate E G) (E*L) (E*R) = pairing G L R := by
  rw [pairing,pairing,conjugate_inverse orth,Matrix.transpose_mul]
  unfold conjugate
  calc
    _ = Rᵀ*(Eᵀ*E)*G⁻¹*(Eᵀ*E)*L := by noncomm_ring
    _ = _ := by rw [mul_eq_one_comm.mp orth]; simp

abbrev datum := Witness.spherical
abbrev rodGram (i : ℕ) (y : ℝ) := bulkGram sphereOrbit doubledRadius datum i y

theorem rodGram_eq (i : ℕ) (y : ℝ) {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    rodGram i y u v = inBasis (rodAt datum i).inv (g y) u v := by
  change conjugate _ (gram (characteristicPoint doubledRadius y u v)) = _
  rw [gram_eq y hu hv]
  rfl

theorem rod_equations (i : ℕ) (y : ℝ) (orth : (rodAt datum i).inv*(rodAt datum i).invᵀ=1) :
    QuadrantEquations (rodGram i y) (frameIn (rodAt datum i).inv (U y)) (frameIn (rodAt datum i).inv (V y))
      (inBasis (rodAt datum i).inv (T y)) (inBasis (rodAt datum i).inv (Z y)) := by
  intro u v hu hv
  have h := change_basis (equations y) _ orth u v hu hv
  have atPoint := rodGram_eq i y hu hv
  refine ⟨atPoint ▸ h.unit,atPoint ▸ h.metricSymmetric,h.timeSymmetric,h.spaceSymmetric,?_,?_,?_,?_,?_,?_⟩
  · apply h.metricU.congr_of_eventuallyEq
    filter_upwards [eventually_gt_nhds hu] with s hs
    exact rodGram_eq i y hs hv
  · apply h.metricV.congr_of_eventuallyEq
    filter_upwards [eventually_gt_nhds hv] with s hs
    exact rodGram_eq i y hu hs
  all_goals rw [atPoint]
  · exact h.leftU
  · exact h.rightU
  · exact h.leftV
  · exact h.rightV

theorem rod_infinity (i : ℕ) (y : ℝ) (orth : (rodAt datum i).inv*(rodAt datum i).invᵀ=1) :
    Tendsto (fun s => pairing (rodGram i y s s)
      (frameIn (rodAt datum i).inv (U y) s s) (frameIn (rodAt datum i).inv (V y) s s))
      atTop (𝓝 infinityForm) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with s hs
  rw [rodGram_eq i y hs hs]
  exact (pairing_conjugate orth _ _ _).trans (pairing_value y hs hs) |>.symm

end
end VacuumBlackHoles.PublishedExamples.Tangherlini.RealBulk
