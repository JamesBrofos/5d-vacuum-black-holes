import VacuumBlackHoles.RingSmallerExteriorOrdering

/-! Reflection exchanges both measured exterior doubled residues. A signed
balanced split ring can therefore be oriented with at least two axes on
its smaller-pivot side. -/
namespace VacuumBlackHoles.GeneralGram.Indexed.SpatialPeriod
noncomputable section
open GeneralTransfer SameSide Spin ProjectedSpin

theorem mirror_terminal_weights (d : GeneralTransfer.Data) (h : Signed d) :
    lowerWeight (Reversal.mirror d) (lastRightSite (Reversal.mirror d))=upperWeight d 0 ∧
    upperWeight (Reversal.mirror d) (lastRightSite (Reversal.mirror d))=lowerWeight d 0 := by
  let m := Reversal.mirror d
  let z := lastRightSite m
  have ht : z < m.corners.length := by dsimp only [z];rw [lastRightSite,corner_count];omega
  have h0 : 0 < d.corners.length := by rw [corner_count];omega
  obtain ⟨pre,c,post,site,loc,up,lo⟩ := Reversal.corresponding_cut d h _ _ _ (cutAt m z ht)
  have pos : (nodeAt m z).atY=d.Z := (outer_positions m).2.trans (mirror_total_length d)
  rw [pos] at loc
  have top : pre.length < d.corners.length := by rw [site];simp
  have active : nodeAt d pre.length=c := by simp [nodeAt,site]
  have eq : pre.length=0 := by
    by_contra ne
    have sep := strictly_ordered d h top h0 ne
    rw [active,(outer_positions d).1] at sep
    exact sep (by linarith only [loc])
  have cut1 : beforeAt d 0=pre := by rw [←eq];simp [beforeAt,site]
  have cut2 : afterAt d 0=post := by rw [←eq];simp [afterAt,site,List.drop_append]
  change lowerWeight m z=upperWeight d 0 ∧ upperWeight m z=lowerWeight d 0
  unfold upperWeight lowerWeight
  rw [cut1,cut2,←eq,active,up,lo]
  constructor <;> ring

/-- Every exclusion for a balanced split ring with smaller left pivot
and at least two left finite generators holds for every populated split ring. -/
theorem orient_smaller_pivot
    (ordered : ∀ d : GeneralTransfer.Data, Signed d → AdmissibleLattice d → d.index=0 →
      2≤d.leftAxes.length → 0 < d.rightAxes.length → upperWeight d 0≤lowerWeight d (lastRightSite d) → ¬d.Balanced)
    (d : GeneralTransfer.Data) (h : Signed d) (lat : AdmissibleLattice d) (ring : d.index=0)
    (left : 0 < d.leftAxes.length) (right : 0 < d.rightAxes.length) : ¬d.Balanced := by
  intro bal
  rcases le_total (upperWeight d 0) (lowerWeight d (lastRightSite d)) with le|ge
  · exact ordered d h lat ring (smaller_side_has_two_axes d h lat bal ring left right le) right le bal
  · let m := Reversal.mirror d
    have mh := Reversal.signed d h
    have ml := Reversal.lattice d lat
    have mb := Reversal.balanced d h bal
    have mr := (reversal_index d).trans ring
    have first : 0 < m.leftAxes.length := by simpa [m,Reversal.mirror] using right
    have last : 0 < m.rightAxes.length := by simpa [m,Reversal.mirror] using left
    have order : upperWeight m 0≤lowerWeight m (lastRightSite m) := by
      rw [(mirror_outer_weights d h).1,(mirror_terminal_weights d h).1];exact ge
    exact ordered m mh ml mr (smaller_side_has_two_axes m mh ml mb mr first last order) last order mb

#print axioms mirror_terminal_weights
#print axioms orient_smaller_pivot
end
end VacuumBlackHoles.GeneralGram.Indexed.SpatialPeriod
