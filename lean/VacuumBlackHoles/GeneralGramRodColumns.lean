import VacuumBlackHoles.GeneralGramIndexing

/-! Native weights and transported axial columns for either side of the
original arbitrary rod list. The only two time-column pivots are isolated
for use with the exterior time moment. -/

namespace VacuumBlackHoles.GeneralGram.Indexed
noncomputable section
open Matrix SameSide GeneralTransfer
open scoped Matrix BigOperators

def beforeAt (d : GeneralTransfer.Data) (i : ℕ) := d.corners.take i
def afterAt (d : GeneralTransfer.Data) (i : ℕ) := d.corners.drop (i+1)

theorem cutAt (d : GeneralTransfer.Data) (i : ℕ) (hi : i<d.corners.length) :
    d.corners=beforeAt d i ++ nodeAt d i::afterAt d i := by
  rw [beforeAt,afterAt,nodeAt,List.getD_eq_getElem _ _ hi,←List.drop_eq_getElem_cons hi,
    List.take_append_drop]

def upperWeight (d : GeneralTransfer.Data) (i : ℕ) :=
  -2*leftResidue (beforeAt d i) (nodeAt d i) (afterAt d i)

def lowerWeight (d : GeneralTransfer.Data) (i : ℕ) :=
  2*rightResidue (beforeAt d i) (nodeAt d i) (afterAt d i)

theorem ordered (d : GeneralTransfer.Data) (h : Signed d) (i j : ℕ)
    (hj : j<d.corners.length) (hij : i<j) : (nodeAt d i).atY<(nodeAt d j).atY := by
  have e := (List.pairwise_iff_getElem.mp (nodes_sorted d h)) i j
    (by simpa using hij.trans hj) (by simpa using hj) hij
  rw [nodeAt,nodeAt,List.getD_eq_getElem _ _ (hij.trans hj),List.getD_eq_getElem _ _ hj]
  simpa only [List.getElem_map] using e

theorem horizon_index_lt (d : GeneralTransfer.Data) : d.firstPart.length+1<d.corners.length := by
  rw [firstPart_length,corner_count]; omega

theorem left_upper_pos (d : GeneralTransfer.Data) (h : Signed d) (i : Fin (d.leftAxes.length+1)) :
    0<upperWeight d (leftSite d i) := by
  have lt : leftSite d i<d.firstPart.length+1 := by rw [firstPart_length];exact i.isLt
  have ord := ordered d h _ _ (horizon_index_lt d) lt
  rw [node_horizon_upper] at ord
  exact mul_pos_of_neg_of_neg (by norm_num)
    (h.upperAxis _ _ _ (cutAt d _ (leftSite_lt d i)) ord.ne)

theorem left_lower_pos (d : GeneralTransfer.Data) (h : Signed d) (i : Fin d.leftAxes.length) :
    0<lowerWeight d (leftSite d i.castSucc) := by
  have lt : leftSite d i.castSucc<d.firstPart.length := by rw [firstPart_length];exact i.isLt
  have ord := ordered d h _ _ (Nat.lt_of_succ_lt (horizon_index_lt d)) lt
  rw [node_horizon_lower] at ord
  exact mul_pos (by norm_num)
    (h.lowerAxis _ _ _ (cutAt d _ (leftSite_lt d i.castSucc)) ord.ne)

theorem right_lower_pos (d : GeneralTransfer.Data) (h : Signed d) (i : Fin (d.rightAxes.length+1)) :
    0<lowerWeight d (rightSite d i) := by
  have lt : d.firstPart.length<rightSite d i := by rw [firstPart_length];unfold rightSite;omega
  have ord := ordered d h _ _ (rightSite_lt d i) lt
  rw [node_horizon_lower] at ord
  exact mul_pos (by norm_num)
    (h.lowerAxis _ _ _ (cutAt d _ (rightSite_lt d i)) ord.ne')

theorem right_upper_pos (d : GeneralTransfer.Data) (h : Signed d) (i : Fin d.rightAxes.length) :
    0<upperWeight d (rightSite d i.castSucc) := by
  have lt : d.firstPart.length+1<rightSite d i.castSucc := by
    rw [firstPart_length]; unfold rightSite; simp; omega
  have ord := ordered d h _ _ (rightSite_lt d i.castSucc) lt
  rw [node_horizon_upper] at ord
  exact mul_pos_of_neg_of_neg (by norm_num)
    (h.upperAxis _ _ _ (cutAt d _ (rightSite_lt d i.castSucc)) ord.ne')

def leftSide (d : GeneralTransfer.Data) : Side d.leftAxes.length where
  nearerWeight i := upperWeight d (leftSite d i)
  fartherWeight i := lowerWeight d (leftSite d i.castSucc)
  H := d.Hplus
  toward i j := upperCol d (leftSite d i) (leftPos d j) (localRow j)
  away i j := lowerCol d (leftSite d i.castSucc) (leftPos d j) (localRow j)
  axisCoord := Fin.cases 0 fun i => (rodAt d (leftSite d i)).inv 2 2
  horizonCol j := upperCol d (d.firstPart.length+1) (leftPos d j) (localRow j)

def rightSide (d : GeneralTransfer.Data) : Side d.rightAxes.length where
  nearerWeight i := lowerWeight d (rightSite d i)
  fartherWeight i := upperWeight d (rightSite d i.castSucc)
  H := d.Hminus
  toward i j := lowerCol d (rightSite d i) (rightPos d j) (localRow j)
  away i j := upperCol d (rightSite d i.castSucc) (rightPos d j) (localRow j)
  axisCoord := Fin.cases 0 fun i => (rodAt d (rightSite d i+1)).inv 2 1
  horizonCol j := lowerCol d d.firstPart.length (rightPos d j) (localRow j)

def rodSources (d : GeneralTransfer.Data) : Sources d.leftAxes.length d.rightAxes.length where
  left := leftSide d
  right := rightSide d
  leftOther := Fin.cases 0 fun i => (rodAt d (leftSite d i)).inv 2 1
  rightOther := Fin.cases 0 fun i => (rodAt d (rightSite d i+1)).inv 2 2
  leftAcross i j := lowerCol d (leftSite d i.castSucc) (rightPos d j) (localRow j)
  rightAcross i j := upperCol d (rightSite d i.castSucc) (leftPos d j) (localRow j)

theorem native_left (d : GeneralTransfer.Data) (h : Signed d)
    (time : (d.Hplus * (leftSide d).horizonCol 0)^2=1) : Native (leftSide d) := by
  refine ⟨left_upper_pos d h,left_lower_pos d h,h.upperH,?_,?_,?_,?_,rfl,rfl,time⟩
  · intro i
    exact upper_own d h _ (leftSite_lt d i)
  · intro i j
    refine Fin.cases (fun hj => (Fin.not_lt_zero _ hj).elim) (fun t ht => ?_) j
    exact upper_outside d _ _ _ (Fin.succ_lt_succ_iff.mp ht)
  · intro i
    exact lower_own d h _ (leftSite_lt d i.castSucc)
  · intro i j
    refine Fin.cases (fun _ => ?_) (fun a ha => ?_) j
    · exact lower_outside d (leftSite d i.castSucc) 0 0 (Nat.zero_le _)
    · apply lower_outside
      change a.val ≤ i.val
      exact Nat.le_of_lt_succ (Fin.succ_lt_succ_iff.mp ha)

theorem native_right (d : GeneralTransfer.Data) (h : Signed d)
    (time : (d.Hminus * (rightSide d).horizonCol 0)^2=1) : Native (rightSide d) := by
  refine ⟨right_lower_pos d h,right_upper_pos d h,h.lowerH,?_,?_,?_,?_,rfl,?_,time⟩
  · intro i
    exact lower_own d h _ (rightSite_lt d i)
  · intro i j
    refine Fin.cases (fun hj => (Fin.not_lt_zero _ hj).elim) (fun a ha => ?_) j
    apply lower_outside
    change rightSite d a+1 ≤ rightSite d i
    unfold rightSite
    have t := Fin.succ_lt_succ_iff.mp ha
    change i.val<a.val at t
    omega
  · intro i
    change upperCol d (rightSite d i.castSucc) (rightSite d i.succ+1) 2=1
    have e : rightSite d i.succ+1=rightSite d i.castSucc := by
      unfold rightSite; simp;omega
    rw [e]
    exact upper_own d h _ (rightSite_lt d i.castSucc)
  · intro i j
    refine Fin.cases (fun _ => ?_) (fun a ha => ?_) j
    · apply upper_outside
      change rightSite d i.castSucc<d.leftAxes.length+d.rightAxes.length+2
      unfold rightSite;omega
    · apply upper_outside
      change rightSite d i.castSucc<rightSite d a+1
      have t := Fin.succ_lt_succ_iff.mp ha
      change a.val < i.val+1 at t
      unfold rightSite; simp;omega
  · change (rodAt d (rightSite d 0+1)).inv 2 1=1
    have e : rightSite d 0+1=d.leftAxes.length+d.rightAxes.length+2 := by simp [rightSite]
    rw [e,rodAt_right]
    rfl

end
end VacuumBlackHoles.GeneralGram.Indexed
