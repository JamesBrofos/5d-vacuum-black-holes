import VacuumBlackHoles.GeneralGramMixedEntries
import VacuumBlackHoles.GeneralGramPhysicalRows
import VacuumBlackHoles.GeneralGramNativeBounds
import VacuumBlackHoles.GeneralTransferMass

/-! The two quantitative principal-minor estimates from the original
signed transfer problem alone, for arbitrary axial lists on either side
of the single horizon. -/
namespace VacuumBlackHoles.GeneralGram.Indexed
noncomputable section
open Matrix SameSide GeneralTransfer Finset
open scoped Matrix BigOperators

private def PairMoment (d : GeneralTransfer.Data) (s t : RawSlot d) : Prop :=
  (∑ x ∈ range d.corners.length, rawPole d x s t)=(rodSources d).infinity s t

private theorem pair_flip (d : GeneralTransfer.Data) (s t : RawSlot d) (ht : PairMoment d t s) :
    PairMoment d s t := by
  unfold PairMoment at *
  rw [infinity_symm d s t,←ht]
  exact sum_congr rfl fun x _ => rawPole_symm d x s t

private theorem axial_pair (d : GeneralTransfer.Data) (h : Signed d) {s t : RawSlot d}
    (hs : Spatial d s) (ht : Spatial d t) (ord : position d s≤position d t) : PairMoment d s t := by
  obtain ⟨ms,ns,ls,rs⟩ := spatial_coords d hs
  obtain ⟨mt,nt,lt,rt⟩ := spatial_coords d ht
  unfold PairMoment
  rw [←slot_sum d h s t ord,infinity_entry,ms,ns,ls,rs,mt,nt,lt,rt,spatial_row d hs,spatial_row d ht]
  simp only [mul_zero,add_zero,sub_zero]
  exact axial_sum d h _ _ _ _ _ 2 2 (full_path d ord) _ _ _ _
    (axial_left_limit d h (spatial_pos d hs) (spatial_frame d h hs))
    (axial_right_limit d h (spatial_pos d ht) (spatial_frame d h ht))

private theorem time_left_axis (d : GeneralTransfer.Data) (h : Signed d) {t : RawSlot d}
    (ht : Spatial d t) : PairMoment d (leftTime d) t := by
  obtain ⟨ml,nl,ll,rl⟩ := leftTime_coords d
  obtain ⟨_,_,lt,rt⟩ := spatial_coords d ht
  have ord : position d (leftTime d)≤position d t := Nat.zero_le _
  unfold PairMoment
  rw [←slot_sum d h _ _ ord,infinity_entry,ml,nl,ll,rl,lt,rt,leftTime_pos,spatial_row d ht]
  simp only [zero_mul,one_mul,sub_zero,add_zero]
  unfold entryResidue entryNumerator
  rw [rodAt_left]
  exact time_axis_sum d h _ _ _ 2 (full_path d ord) _ _
    (axial_right_limit d h (spatial_pos d ht) (spatial_frame d h ht))

private theorem axis_time_right (d : GeneralTransfer.Data) (h : Signed d) {s : RawSlot d}
    (hs : Spatial d s) : PairMoment d s (rightTime d) := by
  obtain ⟨mr,nr,lr,rr⟩ := rightTime_coords d
  obtain ⟨_,_,ls,rs⟩ := spatial_coords d hs
  have ord : position d s≤position d (rightTime d) := by rw [rightTime_pos];exact spatial_pos d hs
  unfold PairMoment
  rw [←slot_sum d h _ _ ord,infinity_entry,mr,nr,lr,rr,ls,rs,rightTime_pos,spatial_row d hs]
  simp only [mul_zero,zero_mul,sub_zero,add_zero]
  unfold entryResidue entryNumerator
  rw [rodAt_end,List.drop_eq_nil_of_le (le_refl _)]
  have cut := full_path d (spatial_pos d hs)
  rw [List.drop_eq_nil_of_le (le_refl _)] at cut
  exact axis_time_sum d h _ _ _ 2 cut _ _
    (axial_left_limit d h (spatial_pos d hs) (spatial_frame d h hs))

private theorem left_self (d : GeneralTransfer.Data) (h : Signed d) : PairMoment d (leftTime d) (leftTime d) := by
  obtain ⟨m,n,l,r⟩ := leftTime_coords d
  unfold PairMoment
  rw [←slot_sum d h _ _ (le_refl _),infinity_entry,m,n,l,r,leftTime_pos,show nativeRow d (leftTime d)=0 from rfl]
  simpa [entryResidue,entryNumerator,beforeAt,between,rodAt_left] using left_time_sum d h

private theorem right_self (d : GeneralTransfer.Data) (h : Signed d) : PairMoment d (rightTime d) (rightTime d) := by
  obtain ⟨m,n,l,r⟩ := rightTime_coords d
  unfold PairMoment
  rw [←slot_sum d h _ _ (le_refl _),infinity_entry,m,n,l,r,rightTime_pos,show nativeRow d (rightTime d)=0 from rfl]
  simpa [entryResidue,entryNumerator,beforeAt,between,rodAt_end] using right_time_sum d h

private theorem opposite_time (d : GeneralTransfer.Data) : PairMoment d (leftTime d) (rightTime d) := by
  obtain ⟨ml,nl,ll,rl⟩ := leftTime_coords d
  obtain ⟨mr,nr,lr,rr⟩ := rightTime_coords d
  unfold PairMoment
  rw [infinity_entry,ml,nl,ll,rl,mr,nr,lr,rr]
  simp only [mul_zero,zero_mul,sub_zero,add_zero]
  apply sum_eq_zero
  intro x hx
  have z := upper_outside d x d.corners.length (nativeRow d (rightTime d)) (mem_range.mp hx)
  have w := lower_outside d x 0 (nativeRow d (leftTime d)) (Nat.zero_le _)
  simp [rawPole,square_entry,allUpper,allLower,leftTime_pos,rightTime_pos,z,w]

private theorem all_pairs (d : GeneralTransfer.Data) (h : Signed d) (s t : RawSlot d) : PairMoment d s t := by
  rcases row_cases d s with rfl|rfl|hs <;> rcases row_cases d t with rfl|rfl|ht
  · exact left_self d h
  · exact opposite_time d
  · exact time_left_axis d h ht
  · exact pair_flip d _ _ (opposite_time d)
  · exact right_self d h
  · exact pair_flip d _ _ (axis_time_right d h ht)
  · exact pair_flip d _ _ (time_left_axis d h hs)
  · exact axis_time_right d h hs
  · rcases le_total (position d s) (position d t) with st|ts
    · exact axial_pair d h hs ht st
    · exact pair_flip d _ _ (axial_pair d h ht hs ts)

/-- The complete extended Gram moment, including both native exterior
time rows and all spatial rows, follows from the original matrices. -/
theorem original_poleMoment (d : GeneralTransfer.Data) (h : Signed d) : (rodSources d).poleMoment := by
  apply poleMoment_of_raw
  ext s t
  rw [Matrix.sum_apply]
  exact all_pairs d h s t

/-- Each horizon-adjacent product times the full product of corner ratios
on its own side is at most one, even away from balance. -/
theorem principal_bounds (d : GeneralTransfer.Data) (h : Signed d) :
    d.Dplus*d.Hplus*leftRatios d≤1 ∧ d.Rminus*d.Hminus*rightRatios d≤1 :=
  principal_bounds_of_native_moment d h (original_poleMoment d h)

#print axioms original_poleMoment
#print axioms principal_bounds
end
end VacuumBlackHoles.GeneralGram.Indexed
