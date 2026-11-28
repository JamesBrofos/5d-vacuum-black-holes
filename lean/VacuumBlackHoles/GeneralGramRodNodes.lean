import VacuumBlackHoles.GeneralGramBoundary

/-! Node-by-node identification of the Gram pole columns with projections
of the original common-endpoint matrices. The vanishing of a mixed
residue between separated rods is encoded by the support of each column. -/

namespace VacuumBlackHoles.GeneralGram.Indexed
noncomputable section
open Matrix SameSide GeneralTransfer
open scoped Matrix BigOperators

abbrev RawSlot (d : GeneralTransfer.Data) := Slot d.leftAxes.length d.rightAxes.length

def position (d : GeneralTransfer.Data) : RawSlot d → ℕ := Sum.elim (leftPos d) (rightPos d)
def nativeRow (d : GeneralTransfer.Data) : RawSlot d → Fin 3 := Sum.elim localRow localRow

def allUpper (d : GeneralTransfer.Data) (c : ℕ) (s : RawSlot d) :=
  upperCol d c (position d s) (nativeRow d s)

def allLower (d : GeneralTransfer.Data) (c : ℕ) (s : RawSlot d) :=
  lowerCol d c (position d s) (nativeRow d s)

/-- Across all physical nodes the two multipliers are simply twice the
original incident residues (the upper weight was defined with a minus). -/
def rawPole (d : GeneralTransfer.Data) (c : ℕ) : Matrix (RawSlot d) (RawSlot d) ℝ :=
  square (lowerWeight d c) (allLower d c) - square (upperWeight d c) (allUpper d c)

private theorem leftPos_le (d : GeneralTransfer.Data) (j : Fin (d.leftAxes.length+2)) :
    leftPos d j≤d.firstPart.length := by
  rw [firstPart_length]
  refine Fin.cases (Nat.zero_le _) (fun i => ?_) j
  exact Nat.le_of_lt_succ i.isLt

private theorem rightPos_gt (d : GeneralTransfer.Data) (j : Fin (d.rightAxes.length+2)) :
    d.firstPart.length+1<rightPos d j := by
  rw [firstPart_length]
  refine Fin.cases (by change _ < d.leftAxes.length+d.rightAxes.length+2; omega) (fun i => ?_) j
  change _ < rightSite d i+1
  unfold rightSite;omega

private theorem upper_left (d : GeneralTransfer.Data) (i : Fin (d.leftAxes.length+1)) :
    allUpper d (leftSite d i) = Sum.elim ((leftSide d).toward i) 0 := by
  funext a
  cases a with
  | inl j => rfl
  | inr j =>
    apply upper_outside
    have le : leftSite d i≤d.firstPart.length := by rw [firstPart_length]; exact Nat.le_of_lt_succ i.isLt
    exact lt_trans (Nat.lt_succ_of_le le) (rightPos_gt d j)

private theorem lower_right (d : GeneralTransfer.Data) (i : Fin (d.rightAxes.length+1)) :
    allLower d (rightSite d i) = Sum.elim (0 : Row d.leftAxes.length) ((rightSide d).toward i) := by
  funext a
  cases a with
  | inr j => rfl
  | inl j =>
    apply lower_outside
    apply (leftPos_le d j).trans
    rw [firstPart_length]; unfold rightSite;omega

theorem left_node_eq (d : GeneralTransfer.Data) (i : Fin d.leftAxes.length) :
    rawPole d (leftSite d i.castSucc)=(rodSources d).leftNode i := by
  have across : allLower d (leftSite d i.castSucc) =
      Sum.elim ((leftSide d).away i) ((rodSources d).leftAcross i) := by
    funext a;cases a <;> rfl
  rw [rawPole,upper_left,across]
  rfl

theorem right_node_eq (d : GeneralTransfer.Data) (i : Fin d.rightAxes.length) :
    rawPole d (rightSite d i.castSucc)=(rodSources d).rightNode i := by
  have across : allUpper d (rightSite d i.castSucc) =
      Sum.elim ((rodSources d).rightAcross i) ((rightSide d).away i) := by
    funext a;cases a <;> rfl
  rw [rawPole,lower_right,across]
  rfl

private theorem square_neg {ι : Type*} (q : ℝ) (x : ι → ℝ) :
    square (-q) x= -square q x := by
  ext i j;simp [square_entry]

theorem horizon_lower_eq (d : GeneralTransfer.Data) :
    rawPole d d.firstPart.length=(rodSources d).horizonLower := by
  have before : allUpper d d.firstPart.length=
      Sum.elim ((leftSide d).toward (Fin.last _)) 0 := by
    simpa only [leftSite_last] using upper_left d (Fin.last _)
  have after : allLower d d.firstPart.length=Sum.elim (0 : Row d.leftAxes.length) (rightSide d).horizonCol := by
    funext a
    cases a with
    | inl j => exact lower_outside d _ _ _ (leftPos_le d j)
    | inr j => rfl
  rw [rawPole,before,after,(weights_horizon_lower d).1,(weights_horizon_lower d).2,square_neg]
  change _ = -square (upperWeight d (leftSite d (Fin.last _))) _ - square d.Hminus _
  rw [leftSite_last,(weights_horizon_lower d).1]
  simp only [sub_eq_add_neg]
  exact add_comm _ _

theorem horizon_upper_eq (d : GeneralTransfer.Data) :
    rawPole d (d.firstPart.length+1)=(rodSources d).horizonUpper := by
  have after : allLower d (d.firstPart.length+1)=
      Sum.elim (0 : Row d.leftAxes.length) ((rightSide d).toward (Fin.last _)) := by
    simpa only [rightSite_last] using lower_right d (Fin.last _)
  have before : allUpper d (d.firstPart.length+1)=Sum.elim (leftSide d).horizonCol 0 := by
    funext a
    cases a with
    | inl j => rfl
    | inr j => exact upper_outside d _ _ _ (rightPos_gt d j)
  rw [rawPole,before,after,(weights_horizon_upper d).1,(weights_horizon_upper d).2,square_neg]
  change _=square d.Hplus _ + square (lowerWeight d (rightSite d (Fin.last _))) _
  rw [rightSite_last,(weights_horizon_upper d).2]
  rw [sub_neg_eq_add]
  exact add_comm _ _

end
end VacuumBlackHoles.GeneralGram.Indexed
