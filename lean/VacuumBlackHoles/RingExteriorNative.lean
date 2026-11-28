import VacuumBlackHoles.RingExteriorGram
import VacuumBlackHoles.GeneralCornerPressureMeasure
import VacuumBlackHoles.GeneralExteriorEquality

/-! The ring-saturated left exterior inequality from the original single
horizon signed system. No balance or bound on the numbers of rods is needed. -/

namespace VacuumBlackHoles.GeneralGram.Indexed
noncomputable section
open Matrix SameSide GeneralTransfer RingExterior
open scoped Matrix BigOperators

/-- Sum of the projections of the upper residues at every ordinary node on
the right onto the original left exterior axial row. -/
def farRightAngularWeight (d : GeneralTransfer.Data) : ℝ :=
  ∑ i, (rightSide d).fartherWeight i*((rodSources d).rightAcross i (axisSlot _))^2

private theorem rightAcross_time (d : GeneralTransfer.Data) (h : Signed d)
    (i : Fin d.rightAxes.length) : (rodSources d).rightAcross i 0 = 0 := by
  let z := rightSite d i.castSucc
  have hz : z < d.corners.length := rightSite_lt d _
  have remote : d.firstPart.length+1 < z := by
    dsimp [z, rightSite]
    rw [firstPart_length]
    have hi := i.isLt
    omega
  have order := ordered d h _ _ hz remote
  rw [node_horizon_upper] at order
  have mem : (nodeAt d z).atY ∈ d.nodes := by
    apply List.mem_toFinset.mpr
    unfold nodeAt
    rw [List.getD_eq_getElem _ _ hz]
    exact List.mem_map_of_mem (List.getElem_mem hz)
  have remove := (time_poles_outside d h mem).1 order
  have entry := entry_source d h (a:=0) (b:=0) (x:=z) le_rfl hz 0 0
  have leftEntry : entryResidue d 0 0 0 0 (nodeAt d z).atY = leftTimePole d (nodeAt d z).atY := by
    simp [entryResidue, entryNumerator, beforeAt, between, leftTimePole, leftTimePoly, rodAt, rods]
  rw [leftEntry, remove, lower_outside d z 0 0 (Nat.zero_le _)] at entry
  have positive : 0 < upperWeight d z := right_upper_pos d h i
  change upperCol d z 0 0 = 0
  have prod : upperWeight d z * (upperCol d z 0 0 * upperCol d z 0 0) = 0 := by linarith
  exact mul_self_eq_zero.mp ((mul_eq_zero.mp prod).resolve_left positive.ne')

private theorem left_native_signed (d : GeneralTransfer.Data) (h : Signed d) : Native (leftSide d) := by
  have mom := original_poleMoment d h
  obtain ⟨lb,rb⟩ := exterior_time_bounds d h mom
  obtain ⟨lp,_⟩ := horizon_time_pivots d h lb rb
  apply native_left d h
  rw [left_horizon_col]
  change (d.Hplus * d.leftPivot)^2 = 1
  rw [lp]
  norm_num

private theorem left_ratio_d (d : GeneralTransfer.Data) :
    RingExterior.sideRatio (leftSide d) = d.Dplus*d.Hplus*leftRatios d := by
  change (upperWeight d (leftSite d (Fin.last _))*d.Hplus)*leftRatios d = _
  rw [leftSite_last, (weights_horizon_lower d).1]

/-- Both the weak bound and strictness when the omitted transverse angular
column is nonzero follow from the original signed data. A smooth outer left
junction supplies this nonzero column by unimodularity. -/
theorem remote_exterior_bound (d : GeneralTransfer.Data) (h : Signed d) :
    d.Dplus*d.Hplus*leftRatios d + farRightAngularWeight d ≤ 1 ∧
    ((rodSources d).leftOther ≠ 0 →
      d.Dplus*d.Hplus*leftRatios d + farRightAngularWeight d < 1) := by
  have estimate := side_far_bound (leftSide d) (left_native_signed d h) (rodSources d).leftOther
    (rightSide d).fartherWeight (rodSources d).rightAcross (fun i => (right_upper_pos d h i).le)
    (rightAcross_time d h) ((rodSources d).left_moment (original_poleMoment d h))
  rwa [left_ratio_d] at estimate

theorem remote_exterior_eq_of_left_empty (d : GeneralTransfer.Data) (h : Signed d)
    (empty : d.leftAxes = []) :
    d.Dplus*d.Hplus*leftRatios d + farRightAngularWeight d = 1 := by
  have angular : (rodSources d).leftOther = 0 := by
    funext i
    refine Fin.cases (by rfl) (fun j => ?_) i
    have hz : j.val=0 := by
      have hh := j.isLt
      have length : d.leftAxes.length=0 := by simp [empty]
      omega
    change (rodAt d (leftSite d j)).inv 2 1 = 0
    change (rodAt d j.val).inv 2 1 = 0
    rw [hz]
    rfl
  have mom := (rodSources d).left_moment (original_poleMoment d h)
  change Moment (leftSide d) (Fin.cases 1 (rightSide d).fartherWeight)
    (Fin.cases (rodSources d).leftOther (rodSources d).rightAcross) at mom
  rw [angular] at mom
  have eq {k r : ℕ} (p : Side k) (hn : Native p) (q : Fin r → ℝ) (u : Fin r → Row k)
      (ht : ∀ i, u i 0 = 0) (hm : Moment p (Fin.cases 1 q) (Fin.cases 0 u)) (hk : k=0) :
      sideRatio p + ∑ i, q i*(u i (axisSlot k))^2 = 1 := by
    subst k
    exact empty_side_far_eq p hn q u ht hm
  have result := eq (leftSide d) (left_native_signed d h) (rightSide d).fartherWeight
    (rodSources d).rightAcross (rightAcross_time d h) mom (by simp [empty])
  rwa [left_ratio_d] at result

#print axioms remote_exterior_bound
#print axioms remote_exterior_eq_of_left_empty
end
end VacuumBlackHoles.GeneralGram.Indexed
