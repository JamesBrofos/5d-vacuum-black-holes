import VacuumBlackHoles.GeneralHorizonNativeEndpoints
import VacuumBlackHoles.GeneralHorizonNativePoles

/-! The angular horizon inequality for the original signed transfer system.
There is no restriction on the number or position of the finite axes, their
primitive directions, or the two angular momenta. -/
namespace VacuumBlackHoles.GeneralHorizonNative
noncomputable section
open Matrix Polynomial Finset General GeneralTransfer SameSide
open scoped Matrix

/-- The horizon expansion and its endpoint scales are derived from the original
normalized rod matrices with strict physical residue signs. -/
theorem native_expansion (d : D) (h : Signed d) :
    ∃ E : HorizonExpansion, E.A=d.A ∧ E.B=d.B ∧ E.poles=exterior d ∧
      (∀ y∉exterior d,E.angular y=angularValue d h y) ∧
      E.Endpoints (direction d.leftNeighbor) (direction d.rightNeighbor)
        (d.Dplus*d.Hminus) (d.Rminus*d.Hplus) := by
  classical
  let s := exterior d
  let F := reduced d h
  let L := projectedLead d
  have ab := ordered d h
  obtain ⟨ha,hb⟩ := endpoints_outside d h
  obtain ⟨c,angular⟩ := angular_partial d h
  have left := lower_endpoint d h
  have right := upper_endpoint d h
  have detL : L.det= -1/d.h^2 := leading_det d h.horizon.ne'
  have nonzero : L.det≠0 := detL ▸ div_ne_zero (by norm_num) (pow_ne_zero 2 h.horizon.ne')
  obtain ⟨q,poly,_,qfrac⟩ := determinant_partial s ab ha hb F L (reduced_top d h)
    (fun _ hx => zero_at_poles d h hx) (zero_at_endpoint d h ha _ _ left)
    (zero_at_endpoint d h hb _ _ right) nonzero
  have detEq (y : ℝ) (hy : y∉d.nodes) :
      (angularValue d h y).det=(y-d.A)*(d.B-y)*fraction s q y := by
    apply det_from_polynomial d h poly
    exact fun z => hy (node_set d ▸ mem_insert_of_mem (mem_insert_of_mem z))
  let E : HorizonExpansion := {
    A := d.A, B := d.B, poles := s, ordered := ab,
    outside := fun _ hx => exterior_split d h hx,
    constant := c, linear := L, column := angularColumn d h,
    weight := fun x => (physicalPole d h x).weight,
    dual := nodeResidue s (fun u => q.eval u),
    positiveLeft := fun x hx lt => ⟨((physicalPole d h x).positiveLeft hx lt).1,
      (dual_signs d h hx q detEq).1 lt⟩,
    positiveRight := fun x hx gt => ⟨((physicalPole d h x).positiveRight hx gt).1,
      (dual_signs d h hx q detEq).2 gt⟩ }
  have eq (y : ℝ) (hy : y∉s) : E.angular y=angularValue d h y := (angular y hy).symm
  refine ⟨E,rfl,rfl,rfl,eq,⟨mul_pos (adjacent_positive d h).1 h.lowerH,
    mul_pos (adjacent_positive d h).2 h.upperH,?_,?_,?_⟩⟩
  · exact (congrArg Neg.neg (eq d.A ha)).trans left
  · exact (congrArg Neg.neg (eq d.B hb)).trans right
  · intro y hA hB
    change d.A<y at hA
    change y<d.B at hB
    have ext : y∉s := fun z => (exterior_split d h z).elim (fun lt => (hA.asymm lt).elim)
      (fun lt => (hB.asymm lt).elim)
    have no : y∉d.nodes := by
      intro mem;rw [node_set] at mem
      rcases mem_insert.mp mem with e|mem;exact hA.ne' e
      rcases mem_insert.mp mem with e|mem;exact hB.ne e;exact ext mem
    have cc : -L.det=1/(d.B-d.A)^2 := by rw [detL];simp [GeneralTransfer.Data.B,div_eq_mul_inv]
    rw [eq y ext,detEq y no]
    rw [show fraction s q y= -L.det+∑ x∈s,nodeResidue s (fun u => q.eval u) x/(y-x) from qfrac y ext,cc]

theorem native_index_sq_le (d : D) (h : Signed d) :
    (wedge (direction d.leftNeighbor) (direction d.rightNeighbor))^2 ≤
      (d.Dplus*d.Hminus)*(d.Rminus*d.Hplus) := by
  obtain ⟨E,_,_,_,_,ends⟩ := native_expansion d h
  exact ends.index_sq_le

theorem native_common_form (d : D) (h : Signed d)
    (ind : wedge (direction d.leftNeighbor) (direction d.rightNeighbor)≠0) :
    ∃ N : Form, N.IsSymm ∧ N.det=1 ∧ (∀ z : Vec, z≠0 → 0<quad N z) ∧
      quad N (direction d.leftNeighbor)≤Real.sqrt ((d.Dplus*d.Hminus)*(d.Rminus*d.Hplus)) ∧
      quad N (direction d.rightNeighbor)≤Real.sqrt ((d.Dplus*d.Hminus)*(d.Rminus*d.Hplus)) := by
  obtain ⟨E,_,_,_,_,ends⟩ := native_expansion d h
  exact ends.common_form ind

#print axioms native_common_form
#print axioms native_expansion
#print axioms native_index_sq_le
end
end VacuumBlackHoles.GeneralHorizonNative
