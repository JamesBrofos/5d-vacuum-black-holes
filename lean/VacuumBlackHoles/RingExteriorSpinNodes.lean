import VacuumBlackHoles.RingExteriorSpinGram

/-! Positions, signs, and physical support of the original two exterior
time columns, including diagrams with an empty finite list on either side. -/
namespace VacuumBlackHoles.GeneralGram.Indexed.Spin
noncomputable section
open Matrix SameSide GeneralTransfer Finset
open scoped Matrix

def End.distance (e : End) (d : GeneralTransfer.Data) (i : ℕ) := match e with
  | .left => (nodeAt d i).atY | .right => d.Z-(nodeAt d i).atY

def End.extent (e : End) (d : GeneralTransfer.Data) := match e with
  | .left => d.B | .right => d.Z-d.A

theorem outer_positions (d : GeneralTransfer.Data) :
    (nodeAt d 0).atY=0 ∧ (nodeAt d (lastRightSite d)).atY=d.Z := by
  constructor
  · cases eq : d.finite <;> simp [nodeAt,GeneralTransfer.Data.corners,eq,junctions]
  · let pre := junctions 0 d.L d.finite
    have cuts : d.corners=pre++[⟨d.Z,Chain.lastRod d.L d.finite,d.right⟩] := by
      rw [GeneralTransfer.Data.corners,Chain.junctions_append]
      rfl
    have count : pre.length=lastRightSite d := by
      have eq := congrArg List.length cuts
      rw [corner_count,List.length_append,List.length_singleton] at eq
      unfold lastRightSite;omega
    simp [nodeAt,cuts,←count]

theorem exceptional_lt (e : End) (d : GeneralTransfer.Data) :
    e.horizon d<d.corners.length ∧ e.outer d<d.corners.length ∧ e.outer d≠e.horizon d := by
  cases e <;> simp only [End.horizon,End.outer,corner_count,lastRightSite,firstPart_length] <;> omega

theorem strictly_ordered (d : GeneralTransfer.Data) (h : Signed d) {i j : ℕ}
    (hi : i<d.corners.length) (hj : j<d.corners.length) (ne : i≠j) :
    (nodeAt d i).atY≠(nodeAt d j).atY := by
  rcases lt_or_gt_of_ne ne with lt|gt
  · exact (ordered d h _ _ hj lt).ne
  · exact (ordered d h _ _ hi gt).ne'

theorem ordinary_weight (e : End) (d : GeneralTransfer.Data) (h : Signed d) (i : ℕ)
    (hi : i<d.corners.length) (ne : i≠e.horizon d) : 0<e.weight d i := by
  have diff := strictly_ordered d h hi (exceptional_lt e d).1 ne
  cases e with
  | left =>
    change (nodeAt d i).atY ≠ (nodeAt d (d.firstPart.length+1)).atY at diff
    rw [node_horizon_upper] at diff
    exact mul_pos_of_neg_of_neg (by norm_num : (-2:ℝ)<0) (h.upperAxis _ _ _ (cutAt d i hi) diff)
  | right =>
    change (nodeAt d i).atY ≠ (nodeAt d d.firstPart.length).atY at diff
    rw [node_horizon_lower] at diff
    exact mul_pos (by norm_num : (0:ℝ)<2) (h.lowerAxis _ _ _ (cutAt d i hi) diff)

theorem node_distances (e : End) (d : GeneralTransfer.Data) (h : Signed d) :
    (∀i,i<d.corners.length → 0≤e.distance d i) ∧
    0<e.extent d ∧ e.distance d (e.horizon d)=e.extent d ∧ e.distance d (e.outer d)=0 ∧
    e.col d (e.outer d) 2=1 := by
  obtain ⟨start,stop⟩ := outer_positions d
  have final : lastRightSite d+1=d.corners.length := by rw [lastRightSite,corner_count]
  have early {i : ℕ} (hi : i<d.corners.length) : 0≤(nodeAt d i).atY := by
    rcases Nat.eq_zero_or_pos i with rfl|pos
    · exact start.ge
    · rw [←start];exact (ordered d h 0 _ hi pos).le
  have late {i : ℕ} (hi : i<d.corners.length) : (nodeAt d i).atY≤d.Z := by
    rw [←stop]
    rcases eq_or_lt_of_le (show i≤lastRightSite d by omega) with eq|lt
    · rw [eq]
    · exact (ordered d h _ _ (by omega) lt).le
  have top := horizon_index_lt d
  have upper : 0≤d.A := by simpa only [node_horizon_lower,GeneralTransfer.Data.horizonLower] using early (i:=d.firstPart.length) (by omega)
  have bound : d.B≤d.Z := by simpa only [node_horizon_upper,GeneralTransfer.Data.horizonUpper] using late top
  have gap : d.A<d.B := lt_add_of_pos_right _ h.horizon
  cases e with
  | left =>
    refine ⟨fun _ hi => early hi,upper.trans_lt gap,?_,start,upper_own d h 0 (by omega)⟩
    change (nodeAt d (d.firstPart.length+1)).atY=d.B
    rw [node_horizon_upper];rfl
  | right =>
    refine ⟨fun _ hi=>sub_nonneg.mpr (late hi),sub_pos.mpr (gap.trans_le bound),?_,?_,?_⟩
    · change d.Z-(nodeAt d d.firstPart.length).atY=d.Z-d.A
      rw [node_horizon_lower];rfl
    · change d.Z-(nodeAt d (lastRightSite d)).atY=0
      rw [stop,sub_self]
    · change lowerCol d (lastRightSite d) d.corners.length 2=1
      rw [←final]
      exact lower_own d h _ (by omega)

theorem remote_mixed_zero (e : End) (d : GeneralTransfer.Data) (h : Signed d) (i : ℕ)
    (hi : i<d.corners.length) (remote : e.extent d<e.distance d i) :
    e.weight d i*e.col d i 0*e.col d i 2=0 := by
  have mem := (node_parts d h _ _ _ (cutAt d i hi)).1
  obtain ⟨u,l⟩ := indexed_time_poles d h i hi
  cases e with
  | left =>
    change d.B<(nodeAt d i).atY at remote
    have nz : i≠End.left.horizon d := by intro eq; rw [eq,End.horizon,node_horizon_upper] at remote;exact lt_irrefl _ remote
    rw [rightPressureWeight,(time_poles_outside d h mem).1 remote,neg_zero] at u
    have weight := ordinary_weight End.left d h i hi nz
    have no : upperCol d i 0 0=0 := by simpa using (mul_eq_zero.mp u.symm).resolve_left weight.ne'
    simp [End.weight,End.col,no]
  | right =>
    change d.Z-d.A<d.Z-(nodeAt d i).atY at remote
    have before : (nodeAt d i).atY<d.A := by linarith only [remote]
    have nz : i≠End.right.horizon d := by intro eq;rw [eq,End.horizon,node_horizon_lower] at before;exact lt_irrefl _ before
    rw [leftPressureWeight,(time_poles_outside d h mem).2 before] at l
    have weight := ordinary_weight End.right d h i hi nz
    have no : lowerCol d i d.corners.length 0=0 := by simpa using (mul_eq_zero.mp l.symm).resolve_left weight.ne'
    simp [End.weight,End.col,no]

#print axioms remote_mixed_zero
end
end VacuumBlackHoles.GeneralGram.Indexed.Spin
