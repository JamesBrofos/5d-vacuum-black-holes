import VacuumBlackHoles.GeneralTimePivot

/-! Physical horizon time pivots from the signed native residues and the
time moment. Either time moment separates its horizon column from zero. -/
namespace VacuumBlackHoles.GeneralTransfer
noncomputable section
open SameSide Matrix
open scoped Matrix

theorem exterior_axial (d : Data) : Axial d.L.toFrame ∧ Axial d.right.toFrame := by
  constructor
  · constructor <;> simp [Data.L,leftRod,lowerTimeZero,upperTimeZero,spatialDet]
  · exact SameSide.right_axial (⟨0,0,0,0,[]⟩ : SameSide.Data ℝ)

private theorem last_axial (a : R) (xs : List R) (ha : Axial a.toFrame)
    (hx : ∀ b∈xs, Axial b.toFrame) : Axial (Chain.lastRod a xs).toFrame := by
  induction xs generalizing a with
  | nil => exact ha
  | cons b xs ih => exact ih b (hx b (.head _)) (fun v hv => hx v (.tail _ hv))

theorem before_horizon_axial (d : Data) (h : Signed d) :
    Axial d.leftNeighbor.toFrame ∧ ∀ c∈d.firstPart,axialCorner c := by
  have ax (b : R) (hb : b∈d.leftAxes) := (h.axes b (List.mem_append_left _ hb)).frame
  exact ⟨last_axial d.L d.leftAxes (exterior_axial d).1 ax,
    Chain.junctions_axial 0 d.L d.leftAxes (exterior_axial d).1 ax⟩

theorem after_horizon_axial (d : Data) (h : Signed d) :
    Axial d.rightNeighbor.toFrame ∧ ∀ c∈d.lastPart,axialCorner c := by
  have ax (b : R) (hb : b∈d.rightAxes) := (h.axes b (List.mem_append_right _ hb)).frame
  cases e : d.rightAxes with
  | nil => simpa [Data.rightNeighbor,Data.lastPart,Data.afterH,e,junctions] using (exterior_axial d).2
  | cons a xs =>
    have head := ax a (e ▸ List.Mem.head _)
    have all (b : R) (hb : b∈xs++[d.right]) : Axial b.toFrame := by
      rcases List.mem_append.mp hb with v|v
      · exact ax b (e ▸ List.Mem.tail _ v)
      · have eq : b=d.right := by simpa using v
        exact eq ▸ (exterior_axial d).2
    simpa [Data.rightNeighbor,Data.lastPart,Data.afterH,e,junctions] using
      And.intro head (Chain.junctions_axial (d.B+a.length) a (xs++[d.right]) head all)

theorem cut_denominators (d : Data) (h : Signed d) (l : List K) (c : K) (r : List K)
    (eq : d.corners=l++c::r) : poleFactors l c.atY ≠ 0 ∧ poleFactors r c.atY ≠ 0 := by
  have nd := nodes_distinct d h
  rw [eq,List.map_append,List.map_cons] at nd
  obtain ⟨_,after,cross⟩ := List.nodup_append.mp nd
  exact ⟨Chain.poleFactors_ne (fun hz => cross _ hz _ (.head _) rfl),
    Chain.poleFactors_ne (List.nodup_cons.mp after).1⟩

theorem upper_pivot_readings (d : Data) (h : Signed d) :
    d.Hplus * d.leftPivot^2 = -d.leftPivot := by
  have cut : d.corners=d.toUpper++d.horizonUpper::d.lastPart := by
    rw [Data.toUpper,corners_horizon,afterH_start,List.append_assoc];rfl
  have valid (c : K) (hc : c∈d.toUpper) := all_valid d h c (cut ▸ List.mem_append_left _ hc)
  have nz := cut_denominators d h _ _ _ cut
  have frame : d.horizonUpper.left.toFrame.Valid := horizon_valid _
  have sym : (numerator d.toUpper (d.horizonUpper::d.lastPart) d.H d.B).IsSymm :=
    numerator_symmetric _ _ _ _ valid (by rw [←cut]; exact h.symmetry)
  have cols := upper_columns [] [] d.toUpper d.horizonUpper d.lastPart d.L d.L frame
    (by simpa using valid) (by simpa [Data.horizonUpper] using nz.1)
    (by simpa [Data.horizonUpper] using sym)
  have entry := congrArg (fun M : GeneralTransfer.M => M 0 0) cols
  have read := upper_time_reading d (after_horizon_axial d h).1 (after_horizon_axial d h).2 nz.2
  rw [read] at entry
  simpa [Data.Hplus,Data.leftPivot,Data.toUpper,Data.horizonUpper,Matrix.vecMulVec,pow_two] using entry.symm

theorem lower_pivot_readings (d : Data) (h : Signed d) :
    d.Hminus * d.rightPivot^2 = d.rightPivot := by
  have cut := corners_horizon d
  have valid (c : K) (hc : c∈d.afterH) := all_valid d h c (cut ▸ List.mem_append_right _ (.tail _ hc))
  have nz := cut_denominators d h _ _ _ cut
  have frame : d.horizonLower.right.toFrame.Valid := horizon_valid _
  have cut' : d.corners=(d.firstPart++[d.horizonLower])++d.afterH := by
    simpa only [List.append_assoc,List.singleton_append] using cut
  have sym : (numerator (d.firstPart++[d.horizonLower]) d.afterH d.H d.A).IsSymm :=
    numerator_symmetric _ _ _ _
      (fun c hc => all_valid d h c (cut' ▸ List.mem_append_left _ hc))
      (by rw [←cut']; exact h.symmetry)
  have cols := lower_columns d.firstPart d.horizonLower d.afterH [] [] d.right d.right frame
    (by simpa using valid) (by simpa [Data.horizonLower] using nz.2)
    (by simpa [Data.horizonLower] using sym)
  have entry := congrArg (fun M : GeneralTransfer.M => M 0 0) cols
  have read := lower_time_reading d (before_horizon_axial d h).1 (before_horizon_axial d h).2 nz.1
  rw [read] at entry
  have neg : -d.rightPivot = -d.Hminus * (d.rightPivot*d.rightPivot) := by
    simpa [Data.Hminus,Data.rightPivot,Data.horizonLower,Matrix.vecMulVec] using entry
  nlinarith only [neg]

/-- The exterior time moment writes 1 as the signed sum of squares with
only one positive term, so the corresponding horizon contribution is ≥1. -/
theorem horizon_time_pivots (d : Data) (h : Signed d)
    (left : 1 ≤ d.Hplus*d.leftPivot^2) (right : 1 ≤ d.Hminus*d.rightPivot^2) :
    d.Hplus*d.leftPivot = -1 ∧ d.Hminus*d.rightPivot = 1 := by
  have l := upper_pivot_readings d h
  have r := lower_pivot_readings d h
  have ln : d.leftPivot ≠ 0 := by intro z; norm_num [z] at left
  have rn : d.rightPivot ≠ 0 := by intro z; norm_num [z] at right
  constructor
  · apply (mul_right_cancel₀ ln)
    nlinarith only [l]
  · apply (mul_right_cancel₀ rn)
    nlinarith only [r]

#print axioms upper_pivot_readings
#print axioms lower_pivot_readings
#print axioms horizon_time_pivots
end
end VacuumBlackHoles.GeneralTransfer
