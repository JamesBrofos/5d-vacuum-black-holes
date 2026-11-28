import VacuumBlackHoles.RingExteriorTerminal
import VacuumBlackHoles.RingNativeTimeBudget

/-! Identifying the extreme ordinary angular and time columns from the
indexed native source moments on both sides of a split horizon. -/
namespace VacuumBlackHoles.GeneralGram.Indexed
noncomputable section
open Matrix SameSide GeneralTransfer RingExterior Finset
open scoped Matrix BigOperators

theorem initial_mixed_weight (d : GeneralTransfer.Data) (h : Signed d) (finite : 0<d.leftAxes.length) :
    lowerWeight d 0*lowerCol d 0 d.corners.length 2=(rodAt d 1).inv 2 1 := by
  let i : Fin (d.leftAxes.length+1) := ⟨1,by omega⟩
  let s : RawSlot d := Sum.inl i.succ
  let t : RawSlot d := Sum.inr (axisSlot _)
  have posS : position d s=1 := rfl
  have posT : position d t=d.corners.length := by
    change rightSite d 0+1=d.corners.length
    simp [rightSite,corner_count]
  have rowS : nativeRow d s=2 := rfl
  have rowT : nativeRow d t=2 := rfl
  have m := congrArg (fun A : Matrix (RawSlot d) (RawSlot d) ℝ => A s t)
    ((raw_node_sum d).trans (original_poleMoment d h))
  simp only [Matrix.sum_apply] at m
  have hz : 0<d.corners.length := by rw [corner_count]; omega
  have support (x : ℕ) (hx : x∈range d.corners.length) (ne : x≠0) : rawPole d x s t=0 := by
    simp [rawPole,square_entry,allLower,allUpper,posS,posT,rowS,rowT,
      lower_outside d x 1 2 (by omega),upper_outside d x d.corners.length 2 (mem_range.mp hx)]
  rw [sum_eq_single 0 support (fun outside => (outside (mem_range.mpr hz)).elim)] at m
  have value : (rodSources d).infinity s t=(rodAt d 1).inv 2 1 := by
    rw [infinity_entry]
    have hs := spatial_coords d (Spatial.left i)
    have ht := spatial_coords d (Spatial.right (0 : Fin (d.rightAxes.length+1)))
    change mCoord d s=_ ∧ nCoord d s=_ ∧ leftTimeCoord d s=0 ∧ rightTimeCoord d s=0 at hs
    change mCoord d t=_ ∧ nCoord d t=_ ∧ leftTimeCoord d t=0 ∧ rightTimeCoord d t=0 at ht
    rw [hs.1,hs.2.1,hs.2.2.1,hs.2.2.2,ht.1,ht.2.1,posS,posT,rodAt_end]
    simp [GeneralTransfer.Data.right]
  rw [value] at m
  simpa [rawPole,square_entry,allLower,allUpper,posS,posT,rowS,rowT,
    upper_outside d 0 d.corners.length 2 hz,lower_own d h 0 hz] using m

theorem indexed_time_poles (d : GeneralTransfer.Data) (h : Signed d) (i : ℕ) (hi : i<d.corners.length) :
    rightPressureWeight d (nodeAt d i).atY=upperWeight d i*(upperCol d i 0 0)^2 ∧
    leftPressureWeight d (nodeAt d i).atY=lowerWeight d i*(lowerCol d i d.corners.length 0)^2 := by
  have le := entry_source d h (a:=0) (b:=0) le_rfl hi 0 0
  have ri := entry_source d h (a:=d.corners.length) (b:=d.corners.length) le_rfl hi 0 0
  simp only [lower_outside d i 0 0 (Nat.zero_le i),mul_zero,zero_sub] at le
  simp only [upper_outside d i d.corners.length 0 hi,mul_zero,sub_zero] at ri
  constructor
  · simpa [rightPressureWeight,entryResidue,entryNumerator,beforeAt,between,rodAt_left,
      leftTimePoly,leftTimePole,pow_two] using congrArg Neg.neg le
  · simpa [leftPressureWeight,entryResidue,entryNumerator,beforeAt,between,rodAt_end,
      rightTimePoly,rightTimePole,pow_two] using ri

theorem split_locations (d : GeneralTransfer.Data) (h : Signed d) (l : 0<d.leftAxes.length)
    (r : 0<d.rightAxes.length) :
    (nodeAt d 0).atY∈d.nodes ∧ (nodeAt d (lastRightSite d)).atY∈d.nodes ∧
    (nodeAt d 0).atY<d.A ∧ d.B<(nodeAt d (lastRightSite d)).atY := by
  have hz : lastRightSite d<d.corners.length := by rw [lastRightSite,corner_count]; omega
  have h0 : 0<d.corners.length := by rw [corner_count]; omega
  have hi := horizon_index_lt d
  have lo := ordered d h 0 d.firstPart.length (by omega) (by rwa [firstPart_length])
  have gt := ordered d h (d.firstPart.length+1) (lastRightSite d) hz
    (by rw [firstPart_length,lastRightSite]; omega)
  rw [node_horizon_lower] at lo
  rw [node_horizon_upper] at gt
  exact ⟨(node_parts d h _ _ _ (cutAt d 0 h0)).1,(node_parts d h _ _ _ (cutAt d _ hz)).1,lo,gt⟩

theorem split_extreme_columns (d : GeneralTransfer.Data) (h : Signed d) (l : 0<d.leftAxes.length)
    (r : 0<d.rightAxes.length) :
    upperCol d (lastRightSite d) 0 0=0 ∧ lowerCol d 0 d.corners.length 0=0 := by
  obtain ⟨ml,mr,lt,gt⟩ := split_locations d h l r
  have hz : lastRightSite d<d.corners.length := by rw [lastRightSite,corner_count]; omega
  have h0 : 0<d.corners.length := by rw [corner_count]; omega
  have right := (indexed_time_poles d h _ hz).1
  have left := (indexed_time_poles d h 0 h0).2
  rw [rightPressureWeight,(time_poles_outside d h mr).1 gt,neg_zero] at right
  rw [leftPressureWeight,(time_poles_outside d h ml).2 lt] at left
  have pr := right_upper_pos d h (⟨0,r⟩ : Fin d.rightAxes.length)
  have pl := left_lower_pos d h (⟨0,l⟩ : Fin d.leftAxes.length)
  change 0<lowerWeight d 0 at pl
  have endSite : rightSite d (⟨0,r⟩ : Fin d.rightAxes.length).castSucc=lastRightSite d := by
    simp [rightSite,lastRightSite]
  rw [endSite] at pr
  constructor
  · simpa using (mul_eq_zero.mp right.symm |>.resolve_left pr.ne')
  · simpa using (mul_eq_zero.mp left.symm |>.resolve_left pl.ne')

theorem split_extreme_budget (d : GeneralTransfer.Data) (h : Signed d) (l : 0<d.leftAxes.length)
    (r : 0<d.rightAxes.length) :
    (d.B-(nodeAt d 0).atY)*(upperWeight d 0*(upperCol d 0 0 0)^2)+
      ((nodeAt d (lastRightSite d)).atY-d.A)*(lowerWeight d (lastRightSite d)*
        (lowerCol d (lastRightSite d) d.corners.length 0)^2)≤1-d.h := by
  obtain ⟨ml,mr,lt,gt⟩ := split_locations d h l r
  have gap : d.A<d.B := lt_add_of_pos_right _ h.horizon
  have hm₁ : (nodeAt d 0).atY∈leftTimeNodes d := mem_filter.mpr ⟨ml,lt.trans gap⟩
  have hm₂ : (nodeAt d (lastRightSite d)).atY∈rightTimeNodes d := mem_filter.mpr ⟨mr,gap.trans gt⟩
  rw [←total_time_budget d h,←(indexed_time_poles d h 0 (by rw [corner_count]; omega)).1,
    ←(indexed_time_poles d h _ (by rw [lastRightSite,corner_count]; omega)).2]
  apply add_le_add
  · exact single_le_sum (f := fun x => (d.B-x)*rightPressureWeight d x)
      (fun x hx => mul_nonneg ((weight_distances d).1 x hx) ((pressure_weights_nonneg d h).1 x hx)) hm₁
  · exact single_le_sum (f := fun x => (x-d.A)*leftPressureWeight d x)
      (fun x hx => mul_nonneg ((weight_distances d).2 x hx) ((pressure_weights_nonneg d h).2 x hx)) hm₂

#print axioms initial_mixed_weight
#print axioms split_extreme_budget
end
end VacuumBlackHoles.GeneralGram.Indexed
